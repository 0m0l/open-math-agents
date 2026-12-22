import OMAStatements.S_oeis_a047802
import Mathlib

/-! Root assembly of the HB-Ev reduction tree. Ey: @A4 (R1), @DC-net (R1.H1, R1.H2.R1, R1.H2.R1.H1,
  R1.H2.R1.H2,R1.H2.R1.H3.R1.H2),@DE (R1.H2.R1.H3.R1),@Ez (R1.H2.R1.H3.R1.H1). -/

section
namespace A47R_R1
open OMA.S_oeis_a047802
lemma bX (B:Finset ℕ) (C:ℝ) :
    ∃ S:Finset ℕ,(∀ p ∈ S,p.Prime ∧ p ∉ B) ∧ C < ∑ p ∈ S,(1:ℝ) / p:=by
  classical
  obtain ⟨T,hT⟩:∃ T:Finset ℕ,
      C + B.card < ∑ p ∈ T,Set.indicator {p:ℕ | p.Prime} (fun p => (1:ℝ) / p) p:=by
    by_contra! h
    exact not_summable_one_div_on_primes (summable_of_sum_le
      (fun p => Set.indicator_nonneg (fun p _ => by positivity) p) h)
  let U:Finset ℕ:=T.filter Nat.Prime
  have pF:∀ p ∈ U,p.Prime:=fun p hp => (Finset.mem_filter.mp hp).2
  have HA:C + B.card < ∑ p ∈ U,(1:ℝ) / p:=by
    simpa [U,Finset.sum_filter,Set.indicator_apply] using hT
  let S:=U.filter (fun p => p ∉ B)
  let D:=U.filter (fun p => p ∈ B)
  have A6:D ⊆ B:=fun p hp => (Finset.mem_filter.mp hp).2
  have HC:(∑ p ∈ D,(1:ℝ) / p) <= B.card:=by
    calc
      _ <= ∑ p ∈ D,(1:ℝ):=by
        apply Finset.sum_le_sum
        intro p hp
        have pG:=pF p (Finset.mem_filter.mp hp).1
        have DF:(1:ℝ) <= p:=by exact_mod_cast pG.one_le
        simpa using one_div_le_one_div_of_le (by norm_num:(0:ℝ) < 1) DF
      _ = D.card:=by simp
      _ <= B.card:=by exact_mod_cast Finset.card_le_card A6
  have EB:(∑ p ∈ D,(1:ℝ) / p) + (∑ p ∈ S,(1:ℝ) / p) =
      ∑ p ∈ U,(1:ℝ) / p :=
    Finset.sum_filter_add_sum_filter_not U (fun p => p ∈ B) (fun p => (1:ℝ) / p)
  refine ⟨S,?_,by linarith⟩
  intro p hp
  exact ⟨pF p (Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2⟩
lemma bW (S:Finset ℕ) (dy:∀ p ∈ S,p.Prime)
    (hsum:2 < ∑ p ∈ S,(1:ℝ) / p) :
    0 < ∏ p ∈ S,p ∧ 2 * (∏ p ∈ S,p) < ArithmeticFunction.sigma 1 (∏ p ∈ S,p):=by
  let N:=∏ p ∈ S,p
  have pY:0 < N:=Finset.prod_pos (fun p hp => (dy p hp).pos)
  have hdiv:∀ p ∈ S,p ∣ N:=fun p hp => Finset.dvd_prod_of_mem id hp
  have ml:S ⊆ N.divisors:=by
    intro p hp
    exact Nat.mem_divisors.mpr ⟨hdiv p hp,ne_of_gt pY⟩
  have hbound:(∑ p ∈ S,N / p) <= ArithmeticFunction.sigma 1 N:=by
    rw [ArithmeticFunction.sigma_eq_sum_div 1 N]
    simp only [pow_one]
    exact Finset.sum_le_sum_of_subset ml
  have uX:((∑ p ∈ S,N / p:ℕ) : ℝ) =
      (N:ℝ) * (∑ p ∈ S,(1:ℝ) / p):=by
    rw [Nat.cast_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Nat.cast_div_charZero (hdiv p hp)]
    ring
  have pZ:(N:ℝ) * (∑ p ∈ S,(1:ℝ) / p) <= ArithmeticFunction.sigma 1 N:=by
    rw [<- uX]
    exact_mod_cast hbound
  have yJ:(0:ℝ) < N:=by exact_mod_cast pY
  have jv:(2:ℝ) * N < (N:ℝ) * (∑ p ∈ S,(1:ℝ) / p):=by
    simpa only [mul_comm (N:ℝ) 2] using mul_lt_mul_of_pos_left hsum yJ
  have fl:2 * N < ArithmeticFunction.sigma 1 N:=by
    exact_mod_cast lt_of_lt_of_le jv pZ
  exact ⟨pY,fl⟩
lemma dz (n:ℕ) :
    ∃ x:ℕ,0 < x ∧ 2 * x < ArithmeticFunction.sigma 1 x ∧
      ∀ k < n,¬Nat.nth Nat.Prime k ∣ x:=by
  classical
  let B:=(Finset.range n).image (Nat.nth Nat.Prime)
  obtain ⟨S,hS,hsum⟩:=bX B 2
  have dy:∀ p ∈ S,p.Prime:=fun p hp => (hS p hp).1
  obtain ⟨a8,fl⟩:=bW S dy hsum
  refine ⟨∏ p ∈ S,p,a8,fl,?_⟩
  intro k hk hdiv
  have pH:(Nat.nth Nat.Prime k).Prime:=Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k
  obtain ⟨p,hp,ED⟩:=(pH.prime.dvd_finsetProd_iff id).mp hdiv
  have heq:=(Nat.prime_dvd_prime_iff_eq pH (dy p hp)).mp ED
  apply (hS p hp).2
  rw [<- heq]
  exact Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr hk,rfl⟩
lemma mn (n:ℕ) :
    0 < OMA.S_oeis_a047802.a n ∧
      2 * OMA.S_oeis_a047802.a n < ArithmeticFunction.sigma 1 (OMA.S_oeis_a047802.a n) ∧
      ∀ k < n,¬Nat.nth Nat.Prime k ∣ OMA.S_oeis_a047802.a n:=by
  exact Nat.sInf_mem (dz n)
lemma fq (n x:ℕ) (hx:0 < x) (ha:2 * x < ArithmeticFunction.sigma 1 x)
    (cJ:∀ k < n,¬Nat.nth Nat.Prime k ∣ x) : OMA.S_oeis_a047802.a n <= x:=by
  exact Nat.sInf_le ⟨hx,ha,cJ⟩
lemma bH {p:ℕ} (hp:p.Prime) (a:ℕ) :
    ArithmeticFunction.sigma 1 (p ^ (a + 1)) =
      p * ArithmeticFunction.sigma 1 (p ^ a) + 1:=by
  simp only [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  rw [Finset.sum_range_succ']
  simp [pow_succ',Finset.mul_sum,add_comm]
lemma eH {p q a b:ℕ} (hp:p.Prime) (hq:q.Prime)
    (hpq:p <= q) (hab:a <= b) :
    p * ArithmeticFunction.sigma 1 (p ^ a) <=
      q * ArithmeticFunction.sigma 1 (q ^ b):=by
  apply Nat.mul_le_mul hpq
  simp only [ArithmeticFunction.sigma_one_apply_prime_pow hp,ArithmeticFunction.sigma_one_apply_prime_pow hq]
  calc
    (∑ i ∈ Finset.range (a + 1),p ^ i) <= ∑ i ∈ Finset.range (a + 1),q ^ i:=by
      apply Finset.sum_le_sum
      intro i _
      exact Nat.pow_le_pow_left hpq i
    _ <= ∑ i ∈ Finset.range (b + 1),q ^ i :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
lemma kp {p q c a b:ℕ} (hp:p.Prime) (hq:q.Prime)
    (hpq:p < q) (hab:a <= b) (pI:c.Coprime p) (pJ:c.Coprime q) :
    p * ArithmeticFunction.sigma 1 (c * p ^ a * q ^ (b + 1)) <=
      q * ArithmeticFunction.sigma 1 (c * p ^ (a + 1) * q ^ b):=by
  have yK:p.Coprime q:=hp.coprime_iff_not_dvd.mpr (by
    intro h
    have:=(Nat.prime_dvd_prime_iff_eq hp hq).mp h
    omega)
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
      ((pJ.mul_left (yK.pow_left a)).pow_right (b + 1)),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (pI.pow_right a),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
      ((pJ.mul_left (yK.pow_left (a + 1))).pow_right b),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (pI.pow_right (a + 1)),
    bH hp,bH hq]
  have h:=eH hp hq hpq.le hab
  nlinarith [Nat.mul_le_mul_left (ArithmeticFunction.sigma 1 c) h]
lemma gj {p q c a b:ℕ} (hp:p.Prime) (hq:q.Prime)
    (hpq:p < q) (hab:a <= b) (pI:c.Coprime p) (pJ:c.Coprime q)
    (hσ:2 * (c * p ^ a * q ^ (b + 1)) <
      ArithmeticFunction.sigma 1 (c * p ^ a * q ^ (b + 1))) :
    2 * (c * p ^ (a + 1) * q ^ b) <
      ArithmeticFunction.sigma 1 (c * p ^ (a + 1) * q ^ b):=by
  have da:(c * p ^ (a + 1) * q ^ b) * q = (c * p ^ a * q ^ (b + 1)) * p:=by
    simp only [pow_succ]
    ring
  have h:=kp hp hq hpq hab pI pJ
  have Ew:=Nat.mul_lt_mul_of_pos_left hσ hp.pos
  by_contra hc
  have hc':=Nat.mul_le_mul_left q (show ArithmeticFunction.sigma 1
    (c * p ^ (a + 1) * q ^ b) <= 2 * (c * p ^ (a + 1) * q ^ b) by omega)
  nlinarith
lemma dm (S:Set ℕ) (m:ℕ) (hm:0 < m)
    (hσ:2 * m < ArithmeticFunction.sigma 1 m)
    (hS:∀ r:ℕ,r.Prime -> r ∣ m -> r ∈ S)
    (i3:∀ u:ℕ,0 < u -> 2 * u < ArithmeticFunction.sigma 1 u ->
      (∀ r:ℕ,r.Prime -> r ∣ u -> r ∈ S) -> m <= u)
    {p q:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p < q) (EE : p ∈ S) :
    m.factorization q <= m.factorization p:=by
  by_contra EG
  let a:=m.factorization p
  let b:=m.factorization q - 1
  let u:=ordCompl[p] m
  let c:=ordCompl[q] u
  have hu:0 < u:=Nat.ordCompl_pos p hm.ne'
  have hc:0 < c:=Nat.ordCompl_pos q hu.ne'
  have hb:m.factorization q = b + 1:=by dsimp [b]; omega
  have yL:u.factorization q = m.factorization q:=by
    dsimp [u]
    rw [Nat.factorization_ordCompl]
    exact Finsupp.erase_ne (by omega)
  have EH:p ^ a * u = m:=Nat.ordProj_mul_ordCompl_eq_self m p
  have sN:q ^ (b + 1) * c = u:=by
    simpa only [c,yL,hb] using Nat.ordProj_mul_ordCompl_eq_self u q
  have sO:c * p ^ a * q ^ (b + 1) = m:=by
    rw [<- EH,<- sN]
    ring
  have pI:c.Coprime p :=
    (Nat.Coprime.of_dvd_right (Nat.ordCompl_dvd u q) (Nat.coprime_ordCompl hp hm.ne')).symm
  have pJ:c.Coprime q:=(Nat.coprime_ordCompl hq hu.ne').symm
  let v:=c * p ^ (a + 1) * q ^ b
  have hv:0 < v:=Nat.mul_pos (Nat.mul_pos hc (pow_pos hp.pos _)) (pow_pos hq.pos _)
  have da:v * q = m * p:=by
    rw [<- sO]
    dsimp [v]
    simp only [pow_succ]
    ring
  have EI:2 * v < ArithmeticFunction.sigma 1 v:=by
    apply gj hp hq hpq (by dsimp [a,b]; omega) pI pJ
    rwa [sO]
  have EK:∀ r:ℕ,r.Prime -> r ∣ v -> r ∈ S:=by
    intro r hr EO
    have yM:r ∣ m * p:=by rw [<- da]; exact dvd_mul_of_dvd_left EO q
    rcases hr.dvd_mul.mp yM with ER | sP
    · exact hS r hr ER
    · have heq:=(Nat.prime_dvd_prime_iff_eq hr hp).mp sP
      simpa only [heq] using EE
  have hle:=i3 v hv EI EK
  nlinarith [Nat.mul_le_mul_right q hle]
lemma fe (S:Set ℕ) (m r:ℕ) (hm:0 < m)
    (hσ:2 * m < ArithmeticFunction.sigma 1 m)
    (hS:∀ p:ℕ,p.Prime -> p ∣ m -> p ∈ S)
    (i3:∀ u:ℕ,0 < u -> 2 * u < ArithmeticFunction.sigma 1 u ->
      (∀ p:ℕ,p.Prime -> p ∣ u -> p ∈ S) -> m <= u)
    (hr:r.Prime) (EU:r ∈ S) (ft:∀ p:ℕ,p.Prime -> p ∈ S -> r <= p)
    {p:ℕ} (hp:p.Prime) (mo:p ^ 3 ∣ m) : r ^ 3 ∣ m:=by
  have A7:p ∣ m:=dvd_trans (dvd_pow_self p (by decide:3 ≠ 0)) mo
  have sP:=ft p hp (hS p hp A7)
  rcases sP.eq_or_lt with heq | bG
  · simpa only [heq] using mo
  · apply (hr.pow_dvd_iff_le_factorization hm.ne').mpr
    exact ((hp.pow_dvd_iff_le_factorization hm.ne').mp mo).trans
      (dm S m hm hσ hS i3 hr hp bG EU)
lemma aY (n m:ℕ) :
    (∀ k < n,¬ Nat.nth Nat.Prime k ∣ m) ↔
      ∀ r:ℕ,r.Prime -> r ∣ m -> Nat.nth Nat.Prime n <= r:=by
  constructor
  · intro h r hr yM
    by_contra bG
    have yN:Nat.count Nat.Prime r < n:=by
      apply (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp
      simpa only [Nat.nth_count hr] using (show r < Nat.nth Nat.Prime n by omega)
    apply h _ yN
    simpa only [Nat.nth_count hr] using yM
  · intro h k hk EW
    have sQ:=h _ (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k) EW
    change Nat.nth Nat.Prime n <= Nat.nth Nat.Prime k at sQ
    have bG:=(Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr hk
    change Nat.nth Nat.Prime k < Nat.nth Nat.Prime n at bG
    omega
lemma bY (n m:ℕ) (hm:0 < m)
    (hσ:2 * m < ArithmeticFunction.sigma 1 m)
    (cJ:∀ k < n,¬ Nat.nth Nat.Prime k ∣ m)
    (i3:∀ u:ℕ,0 < u -> 2 * u < ArithmeticFunction.sigma 1 u ->
      (∀ k < n,¬ Nat.nth Nat.Prime k ∣ u) -> m <= u)
    {p:ℕ} (hp:p.Prime) (mo:p ^ 3 ∣ m) : (Nat.nth Nat.Prime n) ^ 3 ∣ m:=by
  apply fe {r | Nat.nth Nat.Prime n <= r} m (Nat.nth Nat.Prime n) hm hσ
    ((aY n m).mp cJ)
    (fun u hu EX EY => i3 u hu EX ((aY n u).mpr EY))
    (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n)
    (by change Nat.nth Nat.Prime n <= Nat.nth Nat.Prime n; exact le_rfl)
    (fun _ _ hr => hr) hp mo
lemma I_pos {n:ℕ} (hn:0 < n) : 0 < ((ArithmeticFunction.sigma 1 n:ℚ) / ((n:ℕ) : ℚ)):=by
  exact div_pos (by exact_mod_cast ArithmeticFunction.sigma_pos 1 n hn.ne') (by exact_mod_cast hn)
lemma bE {n:ℕ} (hn:0 < n) :
    2 * n < ArithmeticFunction.sigma 1 n ↔ (2:ℚ) < ((ArithmeticFunction.sigma 1 n:ℚ) / ((n:ℕ) : ℚ)):=by
  rw [lt_div_iff₀ (by exact_mod_cast hn:(0:ℚ) < n)]
  norm_cast
lemma dq (p e:ℕ) : 0 < (1 + 1 / ∑ i ∈ Finset.range e,(p:ℚ) ^ (i + 1)):=by
  have:(0:ℚ) <= 1 / ∑ i ∈ Finset.range e,(p:ℚ) ^ (i + 1):=by positivity
  linarith
lemma eI {p e f:ℕ} (hp:0 < p) (he:0 < e) (EZ:e <= f) : (1 + 1 / ∑ i ∈ Finset.range f,(p:ℚ) ^ (i + 1)) <= (1 + 1 / ∑ i ∈ Finset.range e,(p:ℚ) ^ (i + 1)):=by
  have a8:(0:ℚ) < ∑ i ∈ Finset.range e,(p:ℚ) ^ (i + 1):=by
    have h:=Finset.single_le_sum (f:=fun i:ℕ => (p:ℚ) ^ (i + 1))
      (fun i _ => by positivity) (Finset.mem_range.mpr he:0 ∈ Finset.range e)
    have gx:(0:ℚ) < p:=by exact_mod_cast hp
    simp only [zero_add,pow_one] at h
    exact gx.trans_le h
  have hsum:(∑ i ∈ Finset.range e,(p:ℚ) ^ (i + 1)) <=
      ∑ i ∈ Finset.range f,(p:ℚ) ^ (i + 1):=by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono EZ) (fun _ _ _ => by positivity)
  linarith [one_div_le_one_div_of_le a8 hsum]
lemma I_mul {m n:ℕ} (h:m.Coprime n) : ((ArithmeticFunction.sigma 1 (m * n) : ℚ) / (((m * n) : ℕ) : ℚ)) = ((ArithmeticFunction.sigma 1 m:ℚ) / ((m:ℕ) : ℚ)) * ((ArithmeticFunction.sigma 1 n:ℚ) / ((n:ℕ) : ℚ)):=by
  simp only [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h,Nat.cast_mul]
  ring
lemma lV {p:ℕ} (hp:p.Prime) (e:ℕ) :
    (∑ i ∈ Finset.range (e + 1),(p:ℚ) ^ (i + 1)) =
      (p:ℚ) * ArithmeticFunction.sigma 1 (p ^ e):=by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  push_cast
  simp only [pow_succ',Finset.mul_sum]
lemma a3 {p:ℕ} (hp:p.Prime) (e:ℕ) :
    ((ArithmeticFunction.sigma 1 (p ^ (e + 1)) : ℚ) / (((p ^ (e + 1)) : ℕ) : ℚ)) = ((ArithmeticFunction.sigma 1 (p ^ e) : ℚ) / (((p ^ e) : ℕ) : ℚ)) * (1 + 1 / ∑ i ∈ Finset.range (e + 1),(p:ℚ) ^ (i + 1)):=by
  have kX:(p:ℚ) ≠ 0:=by exact_mod_cast hp.ne_zero
  have Jx:(ArithmeticFunction.sigma 1 (p ^ e) : ℚ) ≠ 0:=by
    exact_mod_cast (ArithmeticFunction.sigma_pos 1 (p ^ e) (pow_ne_zero _ hp.ne_zero)).ne'
  rw [lV hp,bH hp]
  push_cast
  simp only [pow_succ]
  field_simp
lemma kq {p:ℕ} (hp:p.Prime) : ((ArithmeticFunction.sigma 1 p:ℚ) / ((p:ℕ) : ℚ)) = 1 + 1 / (p:ℚ):=by
  simpa [] using a3 hp 0
lemma aZ {p q:ℕ} (hp:p.Prime) (hq:q.Prime) (dY:p ≠ q) : p.Coprime q:=by
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  exact dY ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
lemma i4 {y N:ℕ} (hN:0 < N)
    (hab:2 * N < ArithmeticFunction.sigma 1 N)
    (ha:∀ p:ℕ,p.Prime -> p ∣ N -> y <= p)
    (i3:∀ M:ℕ,0 < M -> 2 * M < ArithmeticFunction.sigma 1 M ->
      (∀ p:ℕ,p.Prime -> p ∣ M -> y <= p) -> N <= M) : (0 < N ∧ 2 < ((ArithmeticFunction.sigma 1 N:ℚ) / ((N:ℕ) : ℚ)) ∧ (∀ p:ℕ,p.Prime -> p ∣ N -> y <= p) ∧ ∀ M:ℕ,0 < M -> 2 < ((ArithmeticFunction.sigma 1 M:ℚ) / ((M:ℕ) : ℚ)) -> (∀ p:ℕ,p.Prime -> p ∣ M -> y <= p) -> N <= M) :=
  ⟨hN,(bE hN).mp hab,ha,fun M hM hI yO => i3 M hM ((bE hM).mpr hI) yO⟩
lemma gy {y N M t f:ℕ} (hN:(0 < N ∧ 2 < ((ArithmeticFunction.sigma 1 N:ℚ) / ((N:ℕ) : ℚ)) ∧ (∀ p:ℕ,p.Prime -> p ∣ N -> y <= p) ∧ ∀ M:ℕ,0 < M -> 2 < ((ArithmeticFunction.sigma 1 M:ℚ) / ((M:ℕ) : ℚ)) -> (∀ p:ℕ,p.Prime -> p ∣ M -> y <= p) -> N <= M)) (hM:0 < M)
    (da:M * t = N * f) (mb:f < t) (hI:((ArithmeticFunction.sigma 1 N:ℚ) / ((N:ℕ) : ℚ)) < ((ArithmeticFunction.sigma 1 M:ℚ) / ((M:ℕ) : ℚ)))
    (hf:∀ p:ℕ,p.Prime -> p ∣ f -> y <= p) : False:=by
  have dA:∀ p:ℕ,p.Prime -> p ∣ M -> y <= p:=by
    intro p hp dZ
    have jx:p ∣ N * f:=by rw [<- da]; exact dvd_mul_of_dvd_left dZ t
    exact (hp.dvd_mul.mp jx).elim (hN.2.2.1 p hp) (hf p hp)
  have hle:=hN.2.2.2 M hM (hN.2.1.trans hI) dA
  nlinarith [Nat.mul_le_mul_right t hle,hN.1]
lemma eJ {y Q r c:ℕ} (hy:y.Prime) (hQ:Q.Prime) (hr:r.Prime)
    (dn:y < Q) (CZ:Q < r) (hc:0 < c)
    (fw:c.Coprime y) (fx:c.Coprime Q) (yP:c.Coprime r) (a b:ℕ) :
    ((ArithmeticFunction.sigma 1 (c * y ^ (a + 2) * Q ^ (b + 1) * r) : ℚ) / (((c * y ^ (a + 2) * Q ^ (b + 1) * r) : ℕ) : ℚ)) /
        ((ArithmeticFunction.sigma 1 (c * y ^ (a + 3) * Q ^ (b + 2)) : ℚ) / (((c * y ^ (a + 3) * Q ^ (b + 2)) : ℕ) : ℚ)) =
      (1 + 1 / (r:ℚ)) / ((1 + 1 / ∑ i ∈ Finset.range (a + 3),(y:ℚ) ^ (i + 1)) * (1 + 1 / ∑ i ∈ Finset.range (b + 2),(Q:ℚ) ^ (i + 1))):=by
  have mq:=aZ hy hQ (by omega)
  have DG:=aZ hy hr (by omega)
  have DH:=aZ hQ hr (by omega)
  let K:=((ArithmeticFunction.sigma 1 c:ℚ) / ((c:ℕ) : ℚ)) * ((ArithmeticFunction.sigma 1 (y ^ (a + 2)) : ℚ) / (((y ^ (a + 2)) : ℕ) : ℚ)) * ((ArithmeticFunction.sigma 1 (Q ^ (b + 1)) : ℚ) / (((Q ^ (b + 1)) : ℕ) : ℚ))
  have hK:0 < K:=mul_pos (mul_pos (I_pos hc) (I_pos (pow_pos hy.pos _)))
    (I_pos (pow_pos hQ.pos _))
  have hN:((ArithmeticFunction.sigma 1 (c * y ^ (a + 3) * Q ^ (b + 2)) : ℚ) / (((c * y ^ (a + 3) * Q ^ (b + 2)) : ℕ) : ℚ)) = K * (1 + 1 / ∑ i ∈ Finset.range (a + 3),(y:ℚ) ^ (i + 1)) * (1 + 1 / ∑ i ∈ Finset.range (b + 2),(Q:ℚ) ^ (i + 1)):=by
    rw [I_mul ((fx.mul_left (mq.pow_left (a + 3))).pow_right (b + 2)),
      I_mul (fw.pow_right (a + 3)),a3 hy (a + 2),a3 hQ (b + 1)]
    dsimp [K]
    ring
  have hM:((ArithmeticFunction.sigma 1 (c * y ^ (a + 2) * Q ^ (b + 1) * r) : ℚ) / (((c * y ^ (a + 2) * Q ^ (b + 1) * r) : ℕ) : ℚ)) = K * (1 + 1 / (r:ℚ)):=by
    rw [I_mul ((yP.mul_left (DG.pow_left (a + 2))).mul_left (DH.pow_left (b + 1))),
      I_mul ((fx.mul_left (mq.pow_left (a + 2))).pow_right (b + 1)),
      I_mul (fw.pow_right (a + 2)),kq hr]
  rw [hN,hM]
  field_simp [hK.ne',(dq y (a + 3)).ne',(dq Q (b + 2)).ne']
lemma c0 {y Q r c N:ℕ} (hy:y.Prime) (hQ:Q.Prime)
    (hr:r.Prime) (dn:y < Q) (CZ:Q < r) (hc:0 < c)
    (fw:c.Coprime y) (fx:c.Coprime Q) (yP:c.Coprime r) (a b:ℕ)
    (cb:N = c * y ^ (a + 3) * Q ^ (b + 2)) (hN:(0 < N ∧ 2 < ((ArithmeticFunction.sigma 1 N:ℚ) / ((N:ℕ) : ℚ)) ∧ (∀ p:ℕ,p.Prime -> p ∣ N -> y <= p) ∧ ∀ M:ℕ,0 < M -> 2 < ((ArithmeticFunction.sigma 1 M:ℚ) / ((M:ℕ) : ℚ)) -> (∀ p:ℕ,p.Prime -> p ∣ M -> y <= p) -> N <= M))
    (p3:(1 + 1 / ∑ i ∈ Finset.range 3,(y:ℚ) ^ (i + 1)) * (1 + 1 / ∑ i ∈ Finset.range 2,(Q:ℚ) ^ (i + 1)) < 1 + 1 / (r:ℚ)) (mb:r < y * Q) : False:=by
  let M:=c * y ^ (a + 2) * Q ^ (b + 1) * r
  have hM:0 < M:=Nat.mul_pos
    (Nat.mul_pos (Nat.mul_pos hc (pow_pos hy.pos _)) (pow_pos hQ.pos _)) hr.pos
  have da:M * (y * Q) = N * r:=by
    rw [cb]
    dsimp [M]
    simp only [pow_succ]
    ring
  have hbound:(1 + 1 / ∑ i ∈ Finset.range (a + 3),(y:ℚ) ^ (i + 1)) * (1 + 1 / ∑ i ∈ Finset.range (b + 2),(Q:ℚ) ^ (i + 1)) <= (1 + 1 / ∑ i ∈ Finset.range 3,(y:ℚ) ^ (i + 1)) * (1 + 1 / ∑ i ∈ Finset.range 2,(Q:ℚ) ^ (i + 1)) :=
    mul_le_mul (eI hy.pos (by decide) (by omega))
      (eI hQ.pos (by decide) (by omega)) (dq Q (b + 2)).le (dq y 3).le
  have mr:((ArithmeticFunction.sigma 1 M:ℚ) / ((M:ℕ) : ℚ)) / ((ArithmeticFunction.sigma 1 N:ℚ) / ((N:ℕ) : ℚ)) =
      (1 + 1 / (r:ℚ)) / ((1 + 1 / ∑ i ∈ Finset.range (a + 3),(y:ℚ) ^ (i + 1)) * (1 + 1 / ∑ i ∈ Finset.range (b + 2),(Q:ℚ) ^ (i + 1))):=by
    rw [cb]
    exact eJ hy hQ hr dn CZ hc fw fx yP a b
  have uY:0 < (1 + 1 / ∑ i ∈ Finset.range (a + 3),(y:ℚ) ^ (i + 1)) * (1 + 1 / ∑ i ∈ Finset.range (b + 2),(Q:ℚ) ^ (i + 1)):=mul_pos (dq _ _) (dq _ _)
  have p4:1 < ((ArithmeticFunction.sigma 1 M:ℚ) / ((M:ℕ) : ℚ)) / ((ArithmeticFunction.sigma 1 N:ℚ) / ((N:ℕ) : ℚ)):=by
    rw [mr,lt_div_iff₀ uY]
    simpa only [one_mul] using hbound.trans_lt p3
  have hI:((ArithmeticFunction.sigma 1 N:ℚ) / ((N:ℕ) : ℚ)) < ((ArithmeticFunction.sigma 1 M:ℚ) / ((M:ℕ) : ℚ)):=by simpa only [one_mul] using (lt_div_iff₀ (I_pos hN.1)).mp p4
  apply gy hN hM da mb hI
  intro p hp dZ
  have heq:=(Nat.prime_dvd_prime_iff_eq hp hr).mp dZ
  omega
lemma eo {y Q Q1 Z c:ℕ} (hy:y.Prime) (hQ:Q.Prime)
    (bZ:Q1.Prime) (hZ:Z.Prime) (dn:y < Q) (dB:Q < Q1) (kr:Q1 < Z)
    (hc:0 < c) (fw:c.Coprime y) (fx:c.Coprime Q)
    (kt:c.Coprime Q1) (sR:c.Coprime Z) (a:ℕ) :
    ((ArithmeticFunction.sigma 1 (c * y ^ (a + 2) * Q ^ 2 * Q1 ^ 2) : ℚ) / (((c * y ^ (a + 2) * Q ^ 2 * Q1 ^ 2) : ℕ) : ℚ)) / ((ArithmeticFunction.sigma 1 (c * y ^ (a + 3) * Q * Q1 * Z) : ℚ) / (((c * y ^ (a + 3) * Q * Q1 * Z) : ℕ) : ℚ)) =
      ((1 + 1 / ∑ i ∈ Finset.range 2,(Q:ℚ) ^ (i + 1)) * (1 + 1 / ∑ i ∈ Finset.range 2,(Q1:ℚ) ^ (i + 1))) / ((1 + 1 / ∑ i ∈ Finset.range (a + 3),(y:ℚ) ^ (i + 1)) * (1 + 1 / (Z:ℚ))):=by
  have mq:=aZ hy hQ (by omega)
  have wq:=aZ hy bZ (by omega)
  have DJ:=aZ hy hZ (by omega)
  have wt:=aZ hQ bZ (by omega)
  have DK:=aZ hQ hZ (by omega)
  have A8:=aZ bZ hZ (by omega)
  let K:=((ArithmeticFunction.sigma 1 c:ℚ) / ((c:ℕ) : ℚ)) * ((ArithmeticFunction.sigma 1 (y ^ (a + 2)) : ℚ) / (((y ^ (a + 2)) : ℕ) : ℚ)) * ((ArithmeticFunction.sigma 1 Q:ℚ) / ((Q:ℕ) : ℚ)) * ((ArithmeticFunction.sigma 1 Q1:ℚ) / ((Q1:ℕ) : ℚ))
  have hK:0 < K:=mul_pos (mul_pos (mul_pos (I_pos hc)
    (I_pos (pow_pos hy.pos _))) (I_pos hQ.pos)) (I_pos bZ.pos)
  have hN:((ArithmeticFunction.sigma 1 (c * y ^ (a + 3) * Q * Q1 * Z) : ℚ) / (((c * y ^ (a + 3) * Q * Q1 * Z) : ℕ) : ℚ)) = K * (1 + 1 / ∑ i ∈ Finset.range (a + 3),(y:ℚ) ^ (i + 1)) * (1 + 1 / (Z:ℚ)):=by
    rw [I_mul (((sR.mul_left (DJ.pow_left (a + 3))).mul_left DK).mul_left A8),
      I_mul ((kt.mul_left (wq.pow_left (a + 3))).mul_left wt),
      I_mul (fx.mul_left (mq.pow_left (a + 3))),I_mul (fw.pow_right (a + 3)),
      a3 hy (a + 2),kq hZ]
    dsimp [K]
    ring
  have hM:((ArithmeticFunction.sigma 1 (c * y ^ (a + 2) * Q ^ 2 * Q1 ^ 2) : ℚ) / (((c * y ^ (a + 2) * Q ^ 2 * Q1 ^ 2) : ℕ) : ℚ)) = K * (1 + 1 / ∑ i ∈ Finset.range 2,(Q:ℚ) ^ (i + 1)) * (1 + 1 / ∑ i ∈ Finset.range 2,(Q1:ℚ) ^ (i + 1)):=by
    rw [I_mul (((kt.mul_left (wq.pow_left (a + 2))).mul_left (wt.pow_left 2)).pow_right 2),
      I_mul ((fx.mul_left (mq.pow_left (a + 2))).pow_right 2),
      I_mul (fw.pow_right (a + 2)),a3 hQ 1,a3 bZ 1]
    simp only [pow_one]
    dsimp [K]
    ring
  have mc:(0:ℚ) < 1 + 1 / (Z:ℚ):=by positivity
  rw [hN,hM]
  field_simp [hK.ne',(dq y (a + 3)).ne',mc.ne']
lemma cX {y Q Q1 Z c N:ℕ} (hy:y.Prime) (hQ:Q.Prime)
    (bZ:Q1.Prime) (hZ:Z.Prime) (dn:y < Q) (dB:Q < Q1) (kr:Q1 < Z)
    (hc:0 < c) (fw:c.Coprime y) (fx:c.Coprime Q)
    (kt:c.Coprime Q1) (sR:c.Coprime Z) (a:ℕ)
    (cb:N = c * y ^ (a + 3) * Q * Q1 * Z) (hN:(0 < N ∧ 2 < ((ArithmeticFunction.sigma 1 N:ℚ) / ((N:ℕ) : ℚ)) ∧ (∀ p:ℕ,p.Prime -> p ∣ N -> y <= p) ∧ ∀ M:ℕ,0 < M -> 2 < ((ArithmeticFunction.sigma 1 M:ℚ) / ((M:ℕ) : ℚ)) -> (∀ p:ℕ,p.Prime -> p ∣ M -> y <= p) -> N <= M))
    (p3:(1 + 1 / ∑ i ∈ Finset.range 3,(y:ℚ) ^ (i + 1)) * (1 + 1 / (Z:ℚ)) < (1 + 1 / ∑ i ∈ Finset.range 2,(Q:ℚ) ^ (i + 1)) * (1 + 1 / ∑ i ∈ Finset.range 2,(Q1:ℚ) ^ (i + 1)))
    (mb:Q * Q1 < y * Z) : False:=by
  let M:=c * y ^ (a + 2) * Q ^ 2 * Q1 ^ 2
  have hM:0 < M:=Nat.mul_pos
    (Nat.mul_pos (Nat.mul_pos hc (pow_pos hy.pos _)) (pow_pos hQ.pos _)) (pow_pos bZ.pos _)
  have da:M * (y * Z) = N * (Q * Q1):=by
    rw [cb]
    dsimp [M]
    simp only [pow_succ]
    ring
  have mc:(0:ℚ) < 1 + 1 / (Z:ℚ):=by positivity
  have hbound:(1 + 1 / ∑ i ∈ Finset.range (a + 3),(y:ℚ) ^ (i + 1)) * (1 + 1 / (Z:ℚ)) <= (1 + 1 / ∑ i ∈ Finset.range 3,(y:ℚ) ^ (i + 1)) * (1 + 1 / (Z:ℚ)) :=
    mul_le_mul_of_nonneg_right (eI hy.pos (by decide) (by omega)) mc.le
  have mr:((ArithmeticFunction.sigma 1 M:ℚ) / ((M:ℕ) : ℚ)) / ((ArithmeticFunction.sigma 1 N:ℚ) / ((N:ℕ) : ℚ)) =
      ((1 + 1 / ∑ i ∈ Finset.range 2,(Q:ℚ) ^ (i + 1)) * (1 + 1 / ∑ i ∈ Finset.range 2,(Q1:ℚ) ^ (i + 1))) / ((1 + 1 / ∑ i ∈ Finset.range (a + 3),(y:ℚ) ^ (i + 1)) * (1 + 1 / (Z:ℚ))):=by
    rw [cb]
    exact eo hy hQ bZ hZ dn dB kr hc fw fx kt sR a
  have uY:0 < (1 + 1 / ∑ i ∈ Finset.range (a + 3),(y:ℚ) ^ (i + 1)) * (1 + 1 / (Z:ℚ)):=mul_pos (dq _ _) mc
  have p4:1 < ((ArithmeticFunction.sigma 1 M:ℚ) / ((M:ℕ) : ℚ)) / ((ArithmeticFunction.sigma 1 N:ℚ) / ((N:ℕ) : ℚ)):=by
    rw [mr,lt_div_iff₀ uY]
    simpa only [one_mul] using hbound.trans_lt p3
  have hI:((ArithmeticFunction.sigma 1 N:ℚ) / ((N:ℕ) : ℚ)) < ((ArithmeticFunction.sigma 1 M:ℚ) / ((M:ℕ) : ℚ)):=by simpa only [one_mul] using (lt_div_iff₀ (I_pos hN.1)).mp p4
  apply gy hN hM da mb hI
  intro p hp dZ
  rcases hp.dvd_mul.mp dZ with E0 | DL
  · have heq:=(Nat.prime_dvd_prime_iff_eq hp hQ).mp E0
    omega
  · have heq:=(Nat.prime_dvd_prime_iff_eq hp bZ).mp DL
    omega
lemma cB (n:ℕ) : (0 < (a n) ∧ 2 < ((ArithmeticFunction.sigma 1 (a n) : ℚ) / (((a n) : ℕ) : ℚ)) ∧ (∀ p:ℕ,p.Prime -> p ∣ (a n) -> (Nat.nth Nat.Prime n) <= p) ∧ ∀ M:ℕ,0 < M -> 2 < ((ArithmeticFunction.sigma 1 M:ℚ) / ((M:ℕ) : ℚ)) -> (∀ p:ℕ,p.Prime -> p ∣ M -> (Nat.nth Nat.Prime n) <= p) -> (a n) <= M):=by
  obtain ⟨a8,hab,cJ⟩:=mn n
  apply i4 a8 hab ((aY n _).mp cJ)
  intro M hM yO dA
  exact fq n M hM yO
    ((aY n M).mpr dA)
lemma ordered {y N p q:ℕ} (hN:(0 < N ∧ 2 < ((ArithmeticFunction.sigma 1 N:ℚ) / ((N:ℕ) : ℚ)) ∧ (∀ p:ℕ,p.Prime -> p ∣ N -> y <= p) ∧ ∀ M:ℕ,0 < M -> 2 < ((ArithmeticFunction.sigma 1 M:ℚ) / ((M:ℕ) : ℚ)) -> (∀ p:ℕ,p.Prime -> p ∣ M -> y <= p) -> N <= M)) (hp:p.Prime)
    (hq:q.Prime) (hpq:p < q) (hyp:y <= p) :
    N.factorization q <= N.factorization p:=by
  apply dm {r | y <= r} N hN.1
    ((bE hN.1).mpr hN.2.1) hN.2.2.1 _ hp hq hpq hyp
  intro M hM hab dA
  exact hN.2.2.2 M hM ((bE hM).mp hab) dA
lemma bS {y N p Z:ℕ} (hN:(0 < N ∧ 2 < ((ArithmeticFunction.sigma 1 N:ℚ) / ((N:ℕ) : ℚ)) ∧ (∀ p:ℕ,p.Prime -> p ∣ N -> y <= p) ∧ ∀ M:ℕ,0 < M -> 2 < ((ArithmeticFunction.sigma 1 M:ℚ) / ((M:ℕ) : ℚ)) -> (∀ p:ℕ,p.Prime -> p ∣ M -> y <= p) -> N <= M))
    (hp:p.Prime) (hZ:Z.Prime) (cK:Z ∣ N) (hyp:y <= p) (E1:p <= Z) :
    p ∣ N:=by
  rcases E1.eq_or_lt with heq | bG
  · simpa only [heq] using cK
  · apply (hp.dvd_iff_one_le_factorization hN.1.ne').mpr
    exact ((hZ.dvd_iff_one_le_factorization hN.1.ne').mp cK).trans
      (ordered hN hp hZ bG hyp)
lemma cL {y N:ℕ} (hN:(0 < N ∧ 2 < ((ArithmeticFunction.sigma 1 N:ℚ) / ((N:ℕ) : ℚ)) ∧ (∀ p:ℕ,p.Prime -> p ∣ N -> y <= p) ∧ ∀ M:ℕ,0 < M -> 2 < ((ArithmeticFunction.sigma 1 M:ℚ) / ((M:ℕ) : ℚ)) -> (∀ p:ℕ,p.Prime -> p ∣ M -> y <= p) -> N <= M)) :
    ∃ Z:ℕ,Z.Prime ∧ Z ∣ N ∧ ∀ p,p.Prime -> p ∣ N -> p <= Z:=by
  have DM:N ≠ 1:=by
    intro heq
    have hab:=(bE hN.1).mpr hN.2.1
    simp [heq] at hab
  obtain ⟨p,hp,dZ⟩:=Nat.exists_prime_and_dvd DM
  have dY:N.primeFactors.Nonempty:=⟨p,hp.mem_primeFactors dZ hN.1.ne'⟩
  have aD:=N.primeFactors.max'_mem dY
  refine ⟨N.primeFactors.max' dY,Nat.prime_of_mem_primeFactors aD,
    Nat.dvd_of_mem_primeFactors aD,?_⟩
  intro q hq fy
  exact N.primeFactors.le_max' q (hq.mem_primeFactors fy hN.1.ne')
lemma dC {N p q:ℕ} (hN:0 < N) (hp:p.Prime)
    (hq:q.Prime) (hpq:p ≠ q) :
    ∃ c:ℕ,0 < c ∧ N = c * p ^ N.factorization p * q ^ N.factorization q ∧
      c.Coprime p ∧ c.Coprime q ∧ c ∣ N ∧
      ∀ r,r ≠ p -> r ≠ q -> c.factorization r = N.factorization r:=by
  let u:=ordCompl[p] N
  let c:=ordCompl[q] u
  have hu:0 < u:=Nat.ordCompl_pos p hN.ne'
  have hc:0 < c:=Nat.ordCompl_pos q hu.ne'
  have yL:u.factorization q = N.factorization q:=by
    dsimp [u]
    rw [Nat.factorization_ordCompl]
    exact Finsupp.erase_ne hpq.symm
  have wu:p ^ N.factorization p * u = N:=Nat.ordProj_mul_ordCompl_eq_self N p
  have sN:q ^ N.factorization q * c = u:=by
    simpa only [c,yL] using Nat.ordProj_mul_ordCompl_eq_self u q
  refine ⟨c,hc,?_,?_,(Nat.coprime_ordCompl hq hu.ne').symm,
    dvd_trans (Nat.ordCompl_dvd u q) (Nat.ordCompl_dvd N p),?_⟩
  · calc
      N = p ^ N.factorization p * u:=wu.symm
      _ = c * p ^ N.factorization p * q ^ N.factorization q:=by rw [<- sN]; ring
  · exact (Nat.Coprime.of_dvd_right (Nat.ordCompl_dvd u q)
      (Nat.coprime_ordCompl hp hN.ne')).symm
  · intro r sP E3
    dsimp [c,u]
    rw [Nat.factorization_ordCompl,Nat.factorization_ordCompl,
      Finsupp.erase_ne E3,Finsupp.erase_ne sP]
lemma cY {y Q Q1 Z r N:ℕ}
    (hN:(0 < N ∧ 2 < ((ArithmeticFunction.sigma 1 N:ℚ) / ((N:ℕ) : ℚ)) ∧ (∀ p:ℕ,p.Prime -> p ∣ N -> y <= p) ∧ ∀ M:ℕ,0 < M -> 2 < ((ArithmeticFunction.sigma 1 M:ℚ) / ((M:ℕ) : ℚ)) -> (∀ p:ℕ,p.Prime -> p ∣ M -> y <= p) -> N <= M)) (hy:y.Prime) (hQ:Q.Prime)
    (bZ:Q1.Prime) (hZ:Z.Prime) (hr:r.Prime)
    (dn:y < Q) (dB:Q < Q1) (kr:Q1 < Z) (C2:Z < r)
    (cK:Z ∣ N) (cM:∀ p,p.Prime -> p ∣ N -> p <= Z)
    (dD:(1 + 1 / ∑ i ∈ Finset.range 3,(y:ℚ) ^ (i + 1)) * (1 + 1 / ∑ i ∈ Finset.range 2,(Q:ℚ) ^ (i + 1)) < 1 + 1 / (r:ℚ)) (dE : r < y * Q)
    (dF:(1 + 1 / ∑ i ∈ Finset.range 3,(y:ℚ) ^ (i + 1)) * (1 + 1 / (Z:ℚ)) < (1 + 1 / ∑ i ∈ Finset.range 2,(Q:ℚ) ^ (i + 1)) * (1 + 1 / ∑ i ∈ Finset.range 2,(Q1:ℚ) ^ (i + 1)))
    (dG:Q * Q1 < y * Z) : ¬ y ^ 3 ∣ N:=by
  intro E4
  have C4:3 <= N.factorization y:=(hy.pow_dvd_iff_le_factorization hN.1.ne').mp E4
  have E5:Q ∣ N:=bS hN hQ hZ cK (by omega) (by omega)
  have Jy:1 <= N.factorization Q:=(hQ.dvd_iff_one_le_factorization hN.1.ne').mp E5
  have DN:¬r ∣ N:=by intro hd; have:=cM r hr hd; omega
  obtain ⟨u,hu,wu,C5,C6,E9,hval⟩:=dC hN.1 hy hQ (by omega)
  by_cases DP:2 <= N.factorization Q
  · have Fa:u.Coprime r:=(hr.coprime_iff_not_dvd.mpr
      (fun hd => DN (dvd_trans hd E9))).symm
    have cb:N = u * y ^ ((N.factorization y - 3) + 3) *
        Q ^ ((N.factorization Q - 2) + 2):=by
      simpa only [Nat.sub_add_cancel C4,Nat.sub_add_cancel DP] using wu
    exact c0 hy hQ hr dn (by omega) hu C5 C6 Fa
      (N.factorization y - 3) (N.factorization Q - 2) cb hN dD dE
  · have A9:N.factorization Q = 1:=by omega
    have DQ:N.factorization Q1 = 1:=by
      have uZ:=(bZ.dvd_iff_one_le_factorization hN.1.ne').mp
        (bS hN bZ hZ cK (by omega) (by omega))
      have Ba:=ordered hN hQ bZ dB (by omega)
      omega
    have Fb:N.factorization Z = 1:=by
      have uZ:=(hZ.dvd_iff_one_le_factorization hN.1.ne').mp cK
      have Ba:=ordered hN hQ hZ (by omega) (by omega)
      omega
    have DR:u.factorization Q1 = 1:=(hval Q1 (by omega) (by omega)).trans DQ
    have Fc:u.factorization Z = 1:=(hval Z (by omega) (by omega)).trans Fb
    obtain ⟨c,hc,sN,kt,sR,C7,_⟩:=dC hu bZ hZ (by omega)
    have fw:c.Coprime y:=C5.of_dvd_left C7
    have fx:c.Coprime Q:=C6.of_dvd_left C7
    have cb:N = c * y ^ ((N.factorization y - 3) + 3) * Q * Q1 * Z:=by
      rw [Nat.sub_add_cancel C4]
      calc
        N = u * y ^ N.factorization y * Q ^ N.factorization Q:=wu
        _ = c * y ^ N.factorization y * Q * Q1 * Z:=by
          rw [sN,DR,Fc,A9]
          simp only [pow_one]
          ring
    exact cX hy hQ bZ hZ dn dB kr hc fw fx kt sR
      (N.factorization y - 3) cb hN dF dG
lemma dT (n Q Q1 Z r:ℕ)
    (hQ:Q.Prime) (bZ:Q1.Prime) (hZ:Z.Prime) (hr:r.Prime)
    (dn:Nat.nth Nat.Prime n < Q) (dB:Q < Q1) (kr:Q1 < Z) (C2:Z < r)
    (cK:Z ∣ a n) (cM:∀ p,p.Prime -> p ∣ a n -> p <= Z)
    (dD:(1 + 1 / ∑ i ∈ Finset.range 3,((Nat.nth Nat.Prime n) : ℚ) ^ (i + 1)) * (1 + 1 / ∑ i ∈ Finset.range 2,(Q:ℚ) ^ (i + 1)) < 1 + 1 / (r:ℚ))
    (dE : r < Nat.nth Nat.Prime n * Q)
    (dF:(1 + 1 / ∑ i ∈ Finset.range 3,((Nat.nth Nat.Prime n) : ℚ) ^ (i + 1)) * (1 + 1 / (Z:ℚ)) < (1 + 1 / ∑ i ∈ Finset.range 2,(Q:ℚ) ^ (i + 1)) * (1 + 1 / ∑ i ∈ Finset.range 2,(Q1:ℚ) ^ (i + 1)))
    (dG:Q * Q1 < Nat.nth Nat.Prime n * Z) :
    ∀ p:ℕ,p.Prime -> ¬p ^ 3 ∣ a n:=by
  have wV:=cY (cB n)
    (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n) hQ bZ hZ hr
    dn dB kr C2 cK cM dD dE dF dG
  obtain ⟨a8,hab,cJ⟩:=mn n
  intro p hp mo
  apply wV
  exact bY n (a n) a8 hab cJ
    (fq n) hp mo
lemma bg {y x p:ℕ} : p ∈ ((Finset.Icc y x).filter Nat.Prime) ↔ y <= p ∧ p <= x ∧ p.Prime:=by
  simp [and_assoc]
lemma bT {p:ℕ} (hp:p.Prime) :
    (1:ℚ) <= (p:ℚ) / ((p:ℚ) - 1):=by
  have sU:(1:ℚ) < p:=by exact_mod_cast hp.one_lt
  exact (le_div_iff₀ (by linarith)).mpr (by linarith)
lemma eK {p:ℕ} (hp:p.Prime) (e:ℕ) :
    ((ArithmeticFunction.sigma 1 (p ^ e) : ℚ) / (((p ^ e) : ℕ) : ℚ)) < (p:ℚ) / ((p:ℚ) - 1):=by
  have sU:(1:ℚ) < p:=by exact_mod_cast hp.one_lt
  have kX:(0:ℚ) < p:=by linarith
  have hs:(ArithmeticFunction.sigma 1 (p ^ e) : ℚ) =
      ∑ i ∈ Finset.range (e + 1),(p:ℚ) ^ i:=by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
    norm_cast
  rw [Nat.cast_pow,div_lt_div_iff₀ (pow_pos kX _) (by linarith),hs]
  have Bb:=geom_sum_mul (p:ℚ) (e + 1)
  rw [pow_succ] at Bb
  linarith
lemma jy {N:ℕ} (hN:0 < N) :
    ((ArithmeticFunction.sigma 1 N:ℚ) / ((N:ℕ) : ℚ)) = ∏ p ∈ N.primeFactors,((ArithmeticFunction.sigma 1 (p ^ N.factorization p) : ℚ) / (((p ^ N.factorization p) : ℕ) : ℚ)):=by
  have hs:ArithmeticFunction.sigma 1 N =
      ∏ p ∈ N.primeFactors,ArithmeticFunction.sigma 1 (p ^ N.factorization p):=by
    rw [ArithmeticFunction.isMultiplicative_sigma.multiplicative_factorization _ hN.ne']
    rfl
  have hn:(N:ℚ) = ∏ p ∈ N.primeFactors,(p:ℚ) ^ N.factorization p:=by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hN.ne'
  simp only [hs,Nat.cast_prod,Nat.cast_pow]
  rw [hn,Finset.prod_div_distrib]
lemma dU {N:ℕ} (hN:0 < N) :
    ((ArithmeticFunction.sigma 1 N:ℚ) / ((N:ℕ) : ℚ)) <= ∏ p ∈ N.primeFactors,(p:ℚ) / ((p:ℚ) - 1):=by
  rw [jy hN]
  apply Finset.prod_le_prod
  · intro p hp
    exact (I_pos (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)).le
  · intro p hp
    exact (eK (Nat.prime_of_mem_primeFactors hp) _).le
lemma mw {S T:Finset ℕ} (C8:S ⊆ T) (hT:∀ p ∈ T,p.Prime) :
    (∏ p ∈ S,(p:ℚ) / ((p:ℚ) - 1)) <= ∏ p ∈ T,(p:ℚ) / ((p:ℚ) - 1):=by
  apply Finset.prod_le_prod_of_subset_of_one_le C8
  · intro p hp
    exact zero_le_one.trans (bT (hT p (C8 hp)))
  · intro p hp _
    exact bT (hT p hp)
lemma eL (S:Finset ℕ) (hS:∀ p ∈ S,p.Prime) :
    ((ArithmeticFunction.sigma 1 (∏ p ∈ S,p) : ℚ) / (((∏ p ∈ S,p) : ℕ) : ℚ)) = ∏ p ∈ S,(1 + 1 / (p:ℚ)):=by
  have hs:=(ArithmeticFunction.isMultiplicative_sigma (k:=1)).map_prod_of_prime S hS
  calc
    ((ArithmeticFunction.sigma 1 (∏ p ∈ S,p) : ℚ) / (((∏ p ∈ S,p) : ℕ) : ℚ)) = (∏ p ∈ S,(ArithmeticFunction.sigma 1 p:ℚ)) /
        (∏ p ∈ S,(p:ℚ)):=by simp only [hs,Nat.cast_prod]
    _ = ∏ p ∈ S,((ArithmeticFunction.sigma 1 p:ℚ) / ((p:ℕ) : ℚ)):=by simp only [Finset.prod_div_distrib]
    _ = ∏ p ∈ S,(1 + 1 / (p:ℚ)):=by
      apply Finset.prod_congr rfl
      intro p hp
      exact kq (hS p hp)
lemma ch {y N x:ℕ} (hN:(0 < N ∧ 2 < ((ArithmeticFunction.sigma 1 N:ℚ) / ((N:ℕ) : ℚ)) ∧ (∀ p:ℕ,p.Prime -> p ∣ N -> y <= p) ∧ ∀ M:ℕ,0 < M -> 2 < ((ArithmeticFunction.sigma 1 M:ℚ) / ((M:ℕ) : ℚ)) -> (∀ p:ℕ,p.Prime -> p ∣ M -> y <= p) -> N <= M))
    (hF:(∏ p ∈ ((Finset.Icc y x).filter Nat.Prime),(p:ℚ) / ((p:ℚ) - 1)) <= 2) : ∃ p:ℕ,p.Prime ∧ p ∣ N ∧ x < p:=by
  by_contra Bc
  have ml:N.primeFactors ⊆ ((Finset.Icc y x).filter Nat.Prime):=by
    intro p hp
    have dv:=Nat.prime_of_mem_primeFactors hp
    have dZ:=Nat.dvd_of_mem_primeFactors hp
    exact bg.mpr ⟨hN.2.2.1 p dv dZ,
      by by_contra h; exact Bc ⟨p,dv,dZ,by omega⟩,dv⟩
  have hbound:((ArithmeticFunction.sigma 1 N:ℚ) / ((N:ℕ) : ℚ)) <= (∏ p ∈ ((Finset.Icc y x).filter Nat.Prime),(p:ℚ) / ((p:ℚ) - 1)):=(dU hN.1).trans
    (mw ml (fun p hp => (bg.mp hp).2.2))
  exact (not_lt_of_ge (hbound.trans hF)) hN.2.1
lemma bU {y N x Z:ℕ} (hN:(0 < N ∧ 2 < ((ArithmeticFunction.sigma 1 N:ℚ) / ((N:ℕ) : ℚ)) ∧ (∀ p:ℕ,p.Prime -> p ∣ N -> y <= p) ∧ ∀ M:ℕ,0 < M -> 2 < ((ArithmeticFunction.sigma 1 M:ℚ) / ((M:ℕ) : ℚ)) -> (∀ p:ℕ,p.Prime -> p ∣ M -> y <= p) -> N <= M))
    (cM:∀ p,p.Prime -> p ∣ N -> p <= Z) (hF:(∏ p ∈ ((Finset.Icc y x).filter Nat.Prime),(p:ℚ) / ((p:ℚ) - 1)) <= 2) : x < Z:=by
  obtain ⟨p,hp,dZ,yQ⟩:=ch hN hF
  exact yQ.trans_le (cM p hp dZ)
lemma bV {y N x:ℕ} (hN:(0 < N ∧ 2 < ((ArithmeticFunction.sigma 1 N:ℚ) / ((N:ℕ) : ℚ)) ∧ (∀ p:ℕ,p.Prime -> p ∣ N -> y <= p) ∧ ∀ M:ℕ,0 < M -> 2 < ((ArithmeticFunction.sigma 1 M:ℚ) / ((M:ℕ) : ℚ)) -> (∀ p:ℕ,p.Prime -> p ∣ M -> y <= p) -> N <= M))
    (hH:2 < (∏ p ∈ ((Finset.Icc y x).filter Nat.Prime),(1 + 1 / (p:ℚ)))) : ∀ Z,Z.Prime -> Z ∣ N -> Z <= x:=by
  intro Z hZ cK
  by_contra hnot
  have Fd:x < Z:=by omega
  let S:=((Finset.Icc y x).filter Nat.Prime)
  let D:=∏ p ∈ S,p
  have hS:∀ p ∈ S,p.Prime:=fun p hp => (bg.mp hp).2.2
  have Bd:0 < D:=Finset.prod_pos (fun p hp => (hS p hp).pos)
  have ml:S ⊆ N.primeFactors:=by
    intro p hp
    obtain ⟨hyp,pK,dv⟩:=bg.mp hp
    exact dv.mem_primeFactors (bS hN dv hZ cK
      hyp (pK.trans Fd.le)) hN.1.ne'
  have C9:D ∣ N:=dvd_trans (Finset.prod_dvd_prod_of_subset S N.primeFactors id ml)
    (Nat.prod_primeFactors_dvd N)
  have Fe:2 < ((ArithmeticFunction.sigma 1 D:ℚ) / ((D:ℕ) : ℚ)):=by
    rw [eL S hS]
    exact hH
  have Ff:N <= D:=hN.2.2.2 D Bd Fe
    (fun p hp dZ => hN.2.2.1 p hp (dvd_trans dZ C9))
  have DS:N = D:=le_antisymm Ff (Nat.le_of_dvd hN.1 C9)
  have Fh:Z ∣ ∏ p ∈ S,p:=by simpa only [DS] using cK
  obtain ⟨p,hp,Fi⟩:=(hZ.prime.dvd_finsetProd_iff id).mp Fh
  have heq:=(Nat.prime_dvd_prime_iff_eq hZ (hS p hp)).mp Fi
  have pK:=(bg.mp hp).2.1
  omega
lemma fA (n Z x0 x1:ℕ)
    (hZ:Z.Prime) (cK:Z ∣ a n)
    (cM:∀ p,p.Prime -> p ∣ a n -> p <= Z)
    (hF:(∏ p ∈ ((Finset.Icc (Nat.nth Nat.Prime n) x0).filter Nat.Prime),(p:ℚ) / ((p:ℚ) - 1)) <= 2)
    (hH:2 < (∏ p ∈ ((Finset.Icc (Nat.nth Nat.Prime n) x1).filter Nat.Prime),(1 + 1 / (p:ℚ)))) : x0 < Z ∧ Z <= x1:=by
  exact ⟨bU (cB n) cM hF,
    bV (cB n) hH Z hZ cK⟩
lemma cC (n x0 x1 Q Q1 R:ℕ)
    (hQ:Q.Prime) (bZ:Q1.Prime) (hR:R.Prime)
    (dn:Nat.nth Nat.Prime n < Q) (dB:Q < Q1) (i5:Q1 < x0 + 1)
    (hF:(∏ p ∈ ((Finset.Icc (Nat.nth Nat.Prime n) x0).filter Nat.Prime),(p:ℚ) / ((p:ℚ) - 1)) <= 2)
    (hH:2 < (∏ p ∈ ((Finset.Icc (Nat.nth Nat.Prime n) x1).filter Nat.Prime),(1 + 1 / (p:ℚ)))) (u3:x1 < R)
    (dD:(1 + 1 / ∑ i ∈ Finset.range 3,((Nat.nth Nat.Prime n) : ℚ) ^ (i + 1)) * (1 + 1 / ∑ i ∈ Finset.range 2,(Q:ℚ) ^ (i + 1)) <
      1 + 1 / (R:ℚ))
    (dE : R < Nat.nth Nat.Prime n * Q)
    (dF:(1 + 1 / ∑ i ∈ Finset.range 3,((Nat.nth Nat.Prime n) : ℚ) ^ (i + 1)) * (1 + 1 / ((x0 + 1:ℕ) : ℚ)) <
      (1 + 1 / ∑ i ∈ Finset.range 2,(Q:ℚ) ^ (i + 1)) * (1 + 1 / ∑ i ∈ Finset.range 2,(Q1:ℚ) ^ (i + 1)))
    (dG:Q * Q1 < Nat.nth Nat.Prime n * (x0 + 1)) :
    ∀ p:ℕ,p.Prime -> ¬p ^ 3 ∣ a n:=by
  obtain ⟨Z,hZ,cK,cM⟩:=cL (cB n)
  obtain ⟨Ex,wW⟩:=fA n Z x0 x1 hZ cK cM hF hH
  have mA:x0 + 1 <= Z:=by omega
  have hinv:1 / (Z:ℚ) <= 1 / ((x0 + 1:ℕ) : ℚ) :=
    one_div_le_one_div_of_le (by exact_mod_cast Nat.succ_pos x0) (by exact_mod_cast mA)
  have hsum:1 + 1 / (Z:ℚ) <= 1 + 1 / ((x0 + 1:ℕ) : ℚ):=by linarith
  have wX:(1 + 1 / ∑ i ∈ Finset.range 3,((Nat.nth Nat.Prime n) : ℚ) ^ (i + 1)) * (1 + 1 / (Z:ℚ)) <
      (1 + 1 / ∑ i ∈ Finset.range 2,(Q:ℚ) ^ (i + 1)) * (1 + 1 / ∑ i ∈ Finset.range 2,(Q1:ℚ) ^ (i + 1)):=by
    exact (mul_le_mul_of_nonneg_left hsum
      (dq (Nat.nth Nat.Prime n) 3).le).trans_lt dF
  exact dT n Q Q1 Z R hQ bZ hZ hR dn dB
    (i5.trans_le mA) (wW.trans_lt u3) cK cM dD dE wX
    (dG.trans_le (Nat.mul_le_mul_left _ mA))
def H1:Prop:=∀ n:ℕ,n ≠ 1 -> Nat.nth Nat.Prime n < 29 ->
  ∀ p:ℕ,p.Prime -> ¬p ^ 3 ∣ a n
def H2:Prop:=∀ y:ℕ,y.Prime -> 29 <= y ->
  let T:ℚ:=1 + 1 / ((y:ℚ) + (y:ℚ) ^ 2 + (y:ℚ) ^ 3)
  let U:ℕ -> ℚ:=fun q => 1 + 1 / ((q:ℚ) + (q:ℚ) ^ 2)
  ∃ x0 x1 Q Q1 R:ℕ,Q.Prime ∧ Q1.Prime ∧ R.Prime ∧
    y < Q ∧ Q < Q1 ∧ Q1 < x0 + 1 ∧
    (∏ p ∈ (Finset.Icc y x0).filter Nat.Prime,(p:ℚ) / ((p:ℚ) - 1)) <= 2 ∧
    2 < (∏ p ∈ (Finset.Icc y x1).filter Nat.Prime,(1 + 1 / (p:ℚ))) ∧
    x1 < R ∧ T * U Q < 1 + 1 / (R:ℚ) ∧ R < y * Q ∧
    T * (1 + 1 / ((x0 + 1:ℕ) : ℚ)) < U Q * U Q1 ∧ Q * Q1 < y * (x0 + 1)
lemma main:H1 -> H2 -> type_of% @OMA.S_oeis_a047802.main:=by
  intro ft jv n hn
  by_cases hy:Nat.nth Nat.Prime n < 29
  · exact ft n hn hy
  · have sQ:29 <= Nat.nth Nat.Prime n:=by omega
    obtain ⟨x0,x1,Q,Q1,R,hQ,bZ,hR,dn,dB,i5,
      hF,hH,u3,dD,dE,dF,dG⟩ :=
      jv _ (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n) sQ
    apply cC n x0 x1 Q Q1 R hQ bZ hR
      dn dB i5 hF hH u3 _ dE _ dG
    · simpa [Finset.sum_range_succ] using dD
    · simpa [Finset.sum_range_succ] using dF
end A47R_R1
end

section
namespace jz
open OMA.S_oeis_a047802 A47R_R1
private def gA:List ℕ:=[2,3,5,7,11,13,17,19,23,29,31]
private lemma ku:gA = (List.range' 0 32).filter (fun p => decide p.Prime):=by
  decide +kernel
private def gB:List ℕ:=[37,41,43,47,53,59,61]
private lemma kv:gB = (List.range' 32 32).filter (fun p => decide p.Prime):=by
  decide +kernel
private def gC:List ℕ:=[67,71,73,79,83,89]
private lemma kx:gC = (List.range' 64 32).filter (fun p => decide p.Prime):=by
  decide +kernel
private def gD:List ℕ:=[97,101,103,107,109,113,127]
private lemma ky:gD = (List.range' 96 32).filter (fun p => decide p.Prime):=by
  decide +kernel
private def gE : List ℕ:=[131,137,139,149,151,157]
private lemma kz:gE = (List.range' 128 32).filter (fun p => decide p.Prime):=by
  decide +kernel
private def gF:List ℕ:=[163,167,173,179,181,191]
private lemma kA:gF = (List.range' 160 32).filter (fun p => decide p.Prime):=by
  decide +kernel
private def gG:List ℕ:=[193,197,199,211,223]
private lemma kB:gG = (List.range' 192 32).filter (fun p => decide p.Prime):=by
  decide +kernel
private def gH:List ℕ:=[227,229,233,239,241,251]
private lemma kC:gH = (List.range' 224 32).filter (fun p => decide p.Prime):=by
  decide +kernel
private def gI:List ℕ:=[257,263,269,271,277,281,283]
private lemma kD:gI = (List.range' 256 32).filter (fun p => decide p.Prime):=by
  decide +kernel
private def gJ:List ℕ:=[293,307,311,313,317]
private lemma kE : gJ = (List.range' 288 32).filter (fun p => decide p.Prime):=by
  decide +kernel
private def fB:List ℕ:=[331,337,347,349]
private lemma jA:fB = (List.range' 320 32).filter (fun p => decide p.Prime):=by
  decide +kernel
private def fC:List ℕ:=[353,359,367,373,379,383]
private lemma jB:fC = (List.range' 352 32).filter (fun p => decide p.Prime):=by
  decide +kernel
private def fD:List ℕ:=[389,397,401,409]
private lemma jC:fD = (List.range' 384 32).filter (fun p => decide p.Prime):=by
  decide +kernel
private def fE : List ℕ:=[419,421,431,433,439,443]
private lemma jD:fE = (List.range' 416 32).filter (fun p => decide p.Prime):=by
  decide +kernel
private def fF:List ℕ:=[449,457,461,463,467,479]
private lemma jE : fF = (List.range' 448 32).filter (fun p => decide p.Prime):=by
  decide +kernel
private def fG:List ℕ:=[487,491,499,503,509]
private lemma jF:fG = (List.range' 480 32).filter (fun p => decide p.Prime):=by
  decide +kernel
private def fH:List ℕ:=[521,523,541]
private lemma jG:fH = (List.range' 512 32).filter (fun p => decide p.Prime):=by
  decide +kernel
private def fI:List ℕ:=[547,557,563,569,571]
private lemma jH:fI = (List.range' 544 32).filter (fun p => decide p.Prime):=by
  decide +kernel
private def fJ:List ℕ:=[577,587,593,599,601,607]
private lemma jI:fJ = (List.range' 576 32).filter (fun p => decide p.Prime):=by
  decide +kernel
private def fK:List ℕ:=[613,617,619,631]
private lemma jJ:fK = (List.range' 608 32).filter (fun p => decide p.Prime):=by
  decide +kernel
private def fL:List ℕ:=[641,643,647,653,659,661]
private lemma jK:fL = (List.range' 640 32).filter (fun p => decide p.Prime):=by
  decide +kernel
private def fM:List ℕ:=[673,677,683,691,701]
private lemma jL:fM = (List.range' 672 32).filter (fun p => decide p.Prime):=by
  decide +kernel
private def fN:List ℕ:=[709,719,727,733]
private lemma jM:fN = (List.range' 704 30).filter (fun p => decide p.Prime):=by
  decide +kernel
private def eM:List ℕ :=
  gA ++ gB ++ gC ++ gD ++ gE ++ gF ++ gG ++ gH ++ gI ++ gJ ++ fB ++ fC ++ fD ++ fE ++ fF ++ fG ++ fH ++ fI ++ fJ ++ fK ++ fL ++ fM ++ fN
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma fa:eM = (List.range 734).filter (fun p => decide p.Prime):=by
  unfold eM
  rw [ku,kv,kx,ky,kz,kA,kB,kC,kD,kE,jA,jB,jC,jD,jE,jF,jG,jH,jI,jJ,jK,jL,jM]
  simp only [<- List.filter_append,List.range_eq_range']
  apply congrArg (List.filter (fun p:ℕ => decide p.Prime))
  decide +kernel
private def primes (y z:ℕ) : List ℕ :=
  if z < 734 then eM.filter (fun p => decide (y <= p ∧ p <= z))
  else (List.range' y (z + 1 - y)).filter (fun p => decide p.Prime)
private lemma bI {y z p:ℕ} : p ∈ primes y z ↔ y <= p ∧ p <= z ∧ p.Prime:=by
  unfold primes
  split
  · rename_i hz
    rw [fa]
    simp only [List.mem_filter,List.mem_range,decide_eq_true_eq]
    constructor
    · rintro ⟨⟨_,hp⟩,h⟩
      exact ⟨h.1,h.2,hp⟩
    · rintro ⟨h₁,h₂,hp⟩
      exact ⟨⟨h₂.trans_lt hz,hp⟩,h₁,h₂⟩
  · simp only [List.mem_filter,List.mem_range',decide_eq_true_eq]
    constructor
    · rintro ⟨⟨j,hj,rfl⟩,hp⟩
      simp only [one_mul] at hp ⊢
      exact ⟨by omega,by omega,hp⟩
    · rintro ⟨hy,hz,hp⟩
      exact ⟨⟨p - y,by omega,by omega⟩,hp⟩
private lemma fb (y z:ℕ) : (primes y z).Pairwise (· < ·):=by
  unfold primes
  split
  · rw [fa]
    exact (List.Pairwise.filter _ List.pairwise_lt_range).filter _
  · exact List.Pairwise.filter _ (List.pairwise_lt_range')
private lemma br (y z:ℕ) : (primes y z).Nodup :=
  (fb y z).imp fun h => ne_of_lt h
private def number (L:List ℕ) (e:ℕ -> ℕ) : ℕ:=(L.map fun p => p ^ e p).prod
private def eN (p k:ℕ) : ℕ:=((List.range (k + 1)).map fun j => p ^ j).sum
private def weight (L:List ℕ) (e:ℕ -> ℕ) : ℕ:=(L.map fun p => eN p (e p)).prod
private lemma dH {L:List ℕ} (hL:∀ p ∈ L,p.Prime)
    {e:ℕ -> ℕ} {p:ℕ} (hp:p.Prime) (hd:p ∣ number L e) : p ∈ L:=by
  induction L with
  | nil => exact False.elim (hp.not_dvd_one hd)
  | cons q L ih =>
    change p ∣ q ^ e q * number L e at hd
    rcases hp.dvd_mul.mp hd with h | h
    · have hq:=hL q (by simp)
      have eq:=(Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h)
      exact List.mem_cons.mpr (Or.inl eq)
    · exact List.mem_cons.mpr (Or.inr (ih (fun r hr => hL r (by simp [hr])) h))
private lemma eO {L:List ℕ} (hL:∀ p ∈ L,p.Prime) (e:ℕ -> ℕ) :
    0 < number L e:=by
  induction L with
  | nil => simp [number]
  | cons p L ih =>
    change 0 < p ^ e p * number L e
    exact Nat.mul_pos (pow_pos (hL p (by simp)).pos _) (ih (fun q hq => hL q (by simp [hq])))
private lemma fO {L:List ℕ} (hd:L.Nodup) (hL:∀ p ∈ L,p.Prime)
    (e:ℕ -> ℕ) : ArithmeticFunction.sigma 1 (number L e) = weight L e:=by
  induction L with
  | nil => simp [number,weight]
  | cons p L ih =>
    obtain ⟨Fj,Fk⟩:=List.nodup_cons.mp hd
    have hp:=hL p (by simp)
    have gx:∀ q ∈ L,q.Prime:=fun q hq => hL q (by simp [hq])
    have hc:p.Coprime (number L e):=hp.coprime_iff_not_dvd.mpr
      (fun h => Fj (dH gx hp h))
    change ArithmeticFunction.sigma 1 (p ^ e p * number L e) = eN p (e p) * weight L e
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left _),
      ih Fk gx,ArithmeticFunction.sigma_one_apply_prime_pow hp]
    rw [<- List.toFinset_range,List.sum_toFinset _ List.nodup_range]
    rfl
private lemma fP {L:List ℕ} {e f:ℕ -> ℕ} (h:∀ p ∈ L,e p = f p) :
    number L e = number L f:=by
  unfold number
  congr 1
  exact List.map_congr_left fun p hp => congrArg (p ^ ·) (h p hp)
private lemma nP (L:List ℕ) (e:ℕ -> ℕ) :
    number L (fun p => e p + 1) = number L (fun _ => 1) * number L e:=by
  induction L with
  | nil => rfl
  | cons p L ih =>
    change p ^ (e p + 1) * number L (fun p => e p + 1) = (p ^ 1 * number L (fun _ => 1)) * (p ^ e p * number L e)
    rw [ih,pow_succ,pow_one]
    ring
private lemma cZ {p:ℕ} {L:List ℕ} (hp:p ∈ L)
    (hL:∀ q ∈ L,q.Prime) (e:ℕ -> ℕ) : p ^ e p <= number L e:=by
  induction L with
  | nil => simp at hp
  | cons q L ih =>
    change p ^ e p <= q ^ e q * number L e
    have gx:∀ r ∈ L,r.Prime:=fun r hr => hL r (by simp [hr])
    rcases List.mem_cons.mp hp with rfl | hm
    · simpa only [Nat.mul_one] using Nat.mul_le_mul_left (p ^ e p) (eO gx e)
    · exact (ih hm gx).trans (Nat.le_mul_of_pos_left _ (pow_pos (hL q (by simp)).pos _))
private def search (y:ℕ) : List ℕ -> ℕ -> ℕ -> List (ℕ × ℕ)
  | [],_,_ => [(1,1)]
  | L@(_ :: _),_,0 => if y ∈ L then [] else [(1,weight L (fun _ => 1))]
  | p :: ps,cN,top + 1 => (List.range (top + 2)).flatMap fun e =>
      if p ^ e <= cN ∧ (p = y -> 2 <= e) then
        (search y ps (cN / p ^ e) e).map fun t => (p ^ e * t.1,eN p (e + 1) * t.2)
      else []
private lemma jN (y:ℕ) (L:List ℕ) (e:ℕ -> ℕ) (cN top:ℕ)
    (hL:∀ p ∈ L,p.Prime)
    (hb:number L e <= cN)
    (hm:∀ p ∈ L,e p <= top)
    (ho:L.Pairwise fun p q => e q <= e p)
    (hy:∀ p ∈ L,p = y -> 2 <= e p) :
    (number L e,weight L (fun p => e p + 1)) ∈ search y L cN top:=by
  induction L generalizing cN top with
  | nil => simp [number,weight,search]
  | cons p ps ih =>
    cases top with
    | zero =>
      have hn:y ∉ p :: ps:=by
        intro h
        have:=hy y h rfl
        have:=hm y h
        omega
      have he:∀ q ∈ p :: ps,e q = 0:=fun q hq => Nat.eq_zero_of_le_zero (hm q hq)
      have yR:number (p :: ps) e = 1:=by
        rw [fP (f:=fun _ => 0) he]
        simp [number]
      have hs:weight (p :: ps) (fun q => e q + 1) = weight (p :: ps) (fun _ => 1):=by
        unfold weight
        congr 1
        exact List.map_congr_left fun q hq => by simp only [he q hq,Nat.zero_add]
      simp [search,hn,yR,hs]
    | succ top =>
      change (p ^ e p * number ps e,eN p (e p + 1) * weight ps (fun q => e q + 1)) ∈
        (List.range (top + 2)).flatMap _
      apply List.mem_flatMap.mpr
      refine ⟨e p,List.mem_range.mpr (by have:=hm p (by simp); omega),?_⟩
      have wv:=cZ (List.mem_cons_self (a:=p) (l:=ps)) hL e |>.trans hb
      have Fm:p.Prime:=hL p (by simp)
      have pG:0 < p ^ e p:=pow_pos Fm.pos _
      rw [if_pos ⟨wv,hy p (by simp)⟩]
      apply List.mem_map.mpr
      refine ⟨(number ps e,weight ps (fun q => e q + 1)),?_,rfl⟩
      exact ih _ _ (fun q hq => hL q (by simp [hq])) (Nat.le_div_iff_mul_le pG |>.mpr
        (by simpa only [number,List.map_cons,List.prod_cons,Nat.mul_comm] using hb))
        (List.pairwise_cons.mp ho).1 (List.pairwise_cons.mp ho).2 (fun q hq => hy q (by simp [hq]))
private def start (i:ℕ) : ℕ:=[2,3,5,7,11,13,17,19,23].getD i 0
private def low (i:ℕ) : ℕ:=[2,0,22,60,126,198,336,478,676].getD i 0
private def high (i:ℕ) : ℕ:=[5,0,31,73,149,233,367,521,733].getD i 0
private def i6 (i:ℕ) : ℕ:=[3,0,29,67,137,227,349,499,709].getD i 0
private def p5 (i:ℕ) : ℕ:=[2,0,5,11,13,17,23,29,31].getD i 0
private def profile (i p:ℕ) : ℕ:=if p <= p5 i then 2 else 1
private def bound (i:ℕ) : ℕ:=number (primes (start i) (i6 i)) (profile i)
private def cap (i z:ℕ) : ℕ:=bound i / number (primes (start i) z) (fun _ => 1)
private def eP (y z:ℕ) : Prop :=
  number (primes y z) (fun _ => 1) <= 2 * ((primes y z).map (fun p => p - 1)).prod
private def bJ (y z:ℕ) : Prop :=
  2 * number (primes y z) (fun _ => 1) < ((primes y z).map (fun p => p + 1)).prod
private def cert (i:ℕ) : Prop :=
  2 * bound i < weight (primes (start i) (i6 i)) (profile i) ∧
  eP (start i) (low i) ∧ bJ (start i) (high i) ∧
  (primes (low i + 1) (high i)).all (fun z =>
    let L:=primes (start i) z
    let B:=number L (fun _ => 1)
    let cN:=bound i / B
    (search (start i) L cN (Nat.log 2 cN)).all (fun t => decide (t.2 <= 2 * (B * t.1)))) = true
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma mB (i:Fin 9) (dY:i.val ≠ 1) : cert i.val:=by
  fin_cases i <;> first | exact (dY rfl).elim | (unfold cert eP bJ; decide +kernel)
private lemma mC (i:Fin 9) : Nat.nth Nat.Prime i.val = start i.val:=by
  have p:(start i.val).Prime:=by fin_cases i <;> decide +kernel
  have h:Nat.count Nat.Prime (start i.val) = i.val:=by fin_cases i <;> decide +kernel
  simpa only [h] using Nat.nth_count p
private lemma Be:Nat.nth Nat.Prime 9 = 29:=by
  have h:Nat.count Nat.Prime 29 = 9:=by decide +kernel
  simpa only [h] using Nat.nth_count (by decide:Nat.Prime 29)
private lemma d2 (y z:ℕ) :
    (primes y z).toFinset = (Finset.Icc y z).filter Nat.Prime:=by
  ext p
  simp only [List.mem_toFinset,bI,Finset.mem_filter,Finset.mem_Icc,and_assoc]
private lemma kF {y z:ℕ} (h:eP y z) :
    (∏ p ∈ ((Finset.Icc y z).filter Nat.Prime),(p:ℚ) / ((p:ℚ) - 1)) <= 2:=by
  let P:=(Finset.Icc y z).filter Nat.Prime
  have jO (p:ℕ) (hp:p ∈ P) : p.Prime:=(Finset.mem_filter.mp hp).2
  have a8:(0:ℚ) < ∏ p ∈ P,((p:ℚ) - 1):=by
    apply Finset.prod_pos
    intro p hp
    have:=(jO p hp).two_le
    exact sub_pos.mpr (by exact_mod_cast (show 1 < p by omega))
  change (∏ p ∈ P,(p:ℚ) / ((p:ℚ) - 1)) <= 2
  rw [Finset.prod_div_distrib]
  apply (div_le_iff₀ a8).mpr
  have hn:(∏ p ∈ P,p) <= 2 * ∏ p ∈ P,(p - 1):=by
    dsimp only [P]
    rw [<- d2,List.prod_toFinset _ (br _ _),List.prod_toFinset _ (br _ _)]
    simpa [eP,number] using h
  have hd:(∏ p ∈ P,(↑(p - 1) : ℚ)) = ∏ p ∈ P,((p:ℚ) - 1):=by
    apply Finset.prod_congr rfl
    intro p hp
    exact_mod_cast (Nat.cast_sub (R:=ℚ) (jO p hp).one_le:((p - 1:ℕ) : ℚ) = (p:ℚ) - 1)
  have hc:(↑(∏ p ∈ P,p) : ℚ) <= (↑(2 * ∏ p ∈ P,(p - 1)) : ℚ):=by exact_mod_cast hn
  push_cast at hc
  rw [hd] at hc
  exact hc
private lemma ej {y z:ℕ} (h:bJ y z) :
    2 < (∏ p ∈ ((Finset.Icc y z).filter Nat.Prime),(1 + 1 / (p:ℚ))):=by
  let P:=(Finset.Icc y z).filter Nat.Prime
  have jO (p:ℕ) (hp:p ∈ P) : p.Prime:=(Finset.mem_filter.mp hp).2
  have kX (p:ℕ) (hp:p ∈ P) : (0:ℚ) < p:=by exact_mod_cast (jO p hp).pos
  change 2 < (∏ p ∈ P,(1 + 1 / (p:ℚ)))
  have he:(∏ p ∈ P,(1 + 1 / (p:ℚ))) = ∏ p ∈ P,((p:ℚ) + 1) / p:=by
    apply Finset.prod_congr rfl
    intro p hp
    field_simp [ne_of_gt (kX p hp)]
  rw [he,Finset.prod_div_distrib]
  apply (lt_div_iff₀ (Finset.prod_pos kX)).mpr
  have hn:2 * (∏ p ∈ P,p) < ∏ p ∈ P,(p + 1):=by
    dsimp only [P]
    rw [<- d2,List.prod_toFinset _ (br _ _),List.prod_toFinset _ (br _ _)]
    simpa [bJ,number] using h
  have hc:(↑(2 * (∏ p ∈ P,p)) : ℚ) < (↑(∏ p ∈ P,(p + 1)) : ℚ):=by exact_mod_cast hn
  push_cast at hc
  exact hc
private lemma nQ (n:ℕ) (dY:n ≠ 1) (bG:Nat.nth Nat.Prime n < 29)
    (p:ℕ) (hp:p.Prime) (Bf:p ^ 3 ∣ a n) : False:=by
  have hn:n < 9:=(Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp (Be.symm ▸ bG)
  let i:Fin 9:=⟨n,hn⟩
  have hs:Nat.nth Nat.Prime n = start n:=mC i
  have wx:=mB i dY
  change cert n at wx
  obtain ⟨Da,kY,pL,Bg⟩:=wx
  have kG:∀ q ∈ primes (start n) (i6 n),q.Prime:=fun _ h => (bI.mp h).2.2
  have wy:0 < bound n:=eO kG _
  rw [<- fO (br _ _) kG] at Da
  have hN:=cB n
  rw [hs] at hN
  have Fn:a n <= bound n:=hN.2.2.2 _ wy ((bE wy).mp Da)
    (fun q hq fy => (bI.mp (dH kG hq fy)).1)
  obtain ⟨a8,hab,cJ⟩:=mn n
  have sV:=bY n (a n) a8 hab cJ (fq n) hp Bf
  rw [hs] at sV
  obtain ⟨Z,hZ,cK,cM⟩:=cL hN
  have DT:low n < Z:=bU hN cM (kF kY)
  have DU:Z <= high n:=bV hN (ej pL) Z hZ cK
  let L:=primes (start n) Z
  have hL:∀ q ∈ L,q.Prime:=fun _ h => (bI.mp h).2.2
  have yS:L.toFinset = (a n).primeFactors:=by
    ext q
    rw [List.mem_toFinset,bI]
    constructor
    · rintro ⟨DV,DW,hq⟩
      exact hq.mem_primeFactors (bS hN hq hZ cK DV DW) a8.ne'
    · intro hq
      have yT:=Nat.prime_of_mem_primeFactors hq
      have Db:=Nat.dvd_of_mem_primeFactors hq
      exact ⟨hN.2.2.1 _ yT Db,cM _ yT Db,yT⟩
  have aM:number L (a n).factorization = a n:=by
    unfold number
    rw [<- List.prod_toFinset _ (br _ _:L.Nodup),yS,
      <- Nat.prod_factorization_eq_prod_primeFactors,Nat.prod_factorization_pow_eq_self a8.ne']
  let e (q:ℕ):=(a n).factorization q - 1
  have Bh (q:ℕ) (hq:q ∈ L) : e q + 1 = (a n).factorization q:=by
    have Fo:q ∈ (a n).primeFactors:=yS ▸ List.mem_toFinset.mpr hq
    have fy:=Nat.dvd_of_mem_primeFactors Fo
    exact Nat.sub_add_cancel (((hL q hq).dvd_iff_one_le_factorization a8.ne').mp fy)
  have yU:number L (fun q => e q + 1) = a n:=(fP Bh).trans aM
  have mD:number L (fun _ => 1) * number L e = a n:=(nP L e).symm.trans yU
  have pM:number L e <= cap n Z:=by
    apply (Nat.le_div_iff_mul_le (eO hL _)).mpr
    rw [Nat.mul_comm,mD]
    exact Fn
  have DX:∀ q ∈ L,e q <= Nat.log 2 (cap n Z):=by
    intro q hq
    apply Nat.le_log_of_pow_le (by decide:1 < 2)
    exact (Nat.pow_le_pow_left (hL q hq).two_le _).trans ((cZ hq hL e).trans pM)
  have DY:L.Pairwise fun r s => e s <= e r:=by
    apply List.Pairwise.imp_of_mem (l:=L) _ (fb _ _)
    intro r s hr wz DZ
    exact Nat.sub_le_sub_right (ordered hN (hL r hr) (hL s wz) DZ (bI.mp hr).1) 1
  have hy:∀ q ∈ L,q = start n -> 2 <= e q:=by
    intro q hq heq
    have hf:=((hL q hq).pow_dvd_iff_le_factorization (n:=a n) a8.ne').mp (heq.symm ▸ sV)
    dsimp [e]
    omega
  have aD:=jN (start n) L e (cap n Z) (Nat.log 2 (cap n Z)) hL pM DX DY hy
  have wY:Z ∈ primes (low n + 1) (high n):=bI.mpr ⟨DT,DU,hZ⟩
  have Bi:=List.all_eq_true.mp Bg Z wY
  have u4:=(List.all_eq_true.mp Bi) _ aD
  have yV:=of_decide_eq_true u4
  change weight L (fun q => e q + 1) <= 2 * (number L (fun _ => 1) * number L e) at yV
  rw [<- fO (br _ _) hL,yU,mD] at yV
  exact (not_lt_of_ge yV) hab
end jz
lemma u5:A47R_R1.H1:=by
  intro n hn hy p hp bad
  exact jz.nQ n hn hy p hp bad
end

section
namespace bP
private lemma kH {m n:ℕ} (h:50*n <= 51*m) :
    (n:ℚ) <= (51/50:ℚ)*(m:ℚ):=by
  have h':(50:ℚ)*(n:ℚ) <= 51*(m:ℚ):=by exact_mod_cast h
  linarith
set_option maxHeartbeats 1500000 in
private lemma tail {y:ℕ} (hy:3000 <= y)
    (products:∀ y:ℕ,3000 <= y ->
  let x0:=85 * (y*y) / 100
  let x1:=(116 * (y*y) + 99) / 100
  (∏ p ∈ (Finset.Icc y x0).filter Nat.Prime,(p:ℚ) / ((p:ℚ) - 1)) <= 2 ∧
    2 < (∏ p ∈ (Finset.Icc y x1).filter Nat.Prime,(1 + 1 / (p:ℚ))))
    (gaps:∀ x:ℕ,3570 <= x -> ∃ p:ℕ,p.Prime ∧ x < p ∧ 50*p <= 51*x) :
    let T:ℚ:=1 + 1 / ((y:ℚ) + (y:ℚ) ^ 2 + (y:ℚ) ^ 3)
    let U:ℕ -> ℚ:=fun q => 1 + 1 / ((q:ℚ) + (q:ℚ) ^ 2)
    ∃ x0 x1 Q Q1 R:ℕ,Q.Prime ∧ Q1.Prime ∧ R.Prime ∧
      y < Q ∧ Q < Q1 ∧ Q1 < x0 + 1 ∧
      (∏ p ∈ (Finset.Icc y x0).filter Nat.Prime,(p:ℚ) / ((p:ℚ) - 1)) <= 2 ∧
      2 < (∏ p ∈ (Finset.Icc y x1).filter Nat.Prime,(1 + 1 / (p:ℚ))) ∧
      x1 < R ∧ T * U Q < 1 + 1 / (R:ℚ) ∧ R < y * Q ∧
      T * (1 + 1 / ((x0 + 1:ℕ) : ℚ)) < U Q * U Q1 ∧ Q * Q1 < y * (x0 + 1):=by
  let a:=119*y/100
  let x0:=85 * (y*y) / 100
  let x1:=(116 * (y*y) + 99) / 100
  let Y:ℚ:=y
  let S:=Y^2
  have hY:(3000:ℚ) <= Y:=by dsimp [Y]; exact_mod_cast hy
  have y0:0 < Y:=by linarith
  have s0:0 < S:=by dsimp [S]; positivity
  have sy:3000*Y <= S:=by
    dsimp [S]
    nlinarith only [mul_nonneg y0.le (sub_nonneg.mpr hY)]
  have kJ:9000000 <= S:=by linarith only [sy,hY]
  have ha:3570 <= a:=by dsimp [a]; omega
  obtain ⟨Q,hQ,Fp,Fq⟩:=gaps a ha
  obtain ⟨Q1,bZ,Dc,D1⟩:=gaps Q (by omega)
  have yW:116*(y*y) <= 100*x1 ∧ 100*x1 <= 116*(y*y)+99:=by
    dsimp [x1]
    omega
  have Bj:(116/100:ℚ)*S <= (x1:ℚ):=by
    have e:(116:ℚ)*Y*Y <= 100*(x1:ℚ):=by
      simpa only [mul_assoc] using (show (116:ℚ)*((y:ℚ)*(y:ℚ)) <= 100*(x1:ℚ) by exact_mod_cast yW.1)
    simpa [S,pow_two] using (show (116/100:ℚ)*(Y*Y) <= (x1:ℚ) by linarith only [e])
  have Bk:(x1:ℚ) <= (116/100:ℚ)*S+1:=by
    have e:(100:ℚ)*(x1:ℚ) <= 116*(Y*Y)+99:=by dsimp [Y]; exact_mod_cast yW.2
    simpa [S,pow_two] using (show (x1:ℚ) <= (116/100:ℚ)*(Y*Y)+1 by linarith only [e])
  have Bl:3570 <= x1:=by
    exact_mod_cast (show (3570:ℚ) <= (x1:ℚ) by linarith only [Bj,kJ])
  obtain ⟨R,hR,Fs,Ft⟩:=gaps x1 Bl
  let q:ℚ:=Q
  let q1:ℚ:=Q1
  let r:ℚ:=R
  let z:ℚ:=(x0 + 1:ℕ)
  have qA:(119/100:ℚ)*Y < q:=by
    have e:119*y < 100*Q:=by dsimp [a] at Fp; omega
    have e':(119:ℚ)*Y < 100*q:=by dsimp [Y,q]; exact_mod_cast e
    linarith only [e']
  have aB:(a:ℚ) <= (119/100:ℚ)*Y:=by
    have e:100*a <= 119*y:=by dsimp [a]; omega
    have e':(100:ℚ)*(a:ℚ) <= 119*Y:=by dsimp [Y]; exact_mod_cast e
    linarith only [e']
  have yX:q1 <= (1239/1000:ℚ)*Y:=by
    linarith only [kH D1,kH Fq,aB,hY]
  have rB:r < (119/100:ℚ)*S:=by
    linarith only [kH Ft,Bk,kJ]
  have zA:(85/100:ℚ)*S < z:=by
    have e:85*(y*y) < 100*(x0+1):=by dsimp [x0]; omega
    have e':(85:ℚ)*(Y*Y) < 100*z:=by dsimp [Y,z]; exact_mod_cast e
    simpa [S,pow_two] using (show (85/100:ℚ)*(Y*Y) < z by linarith only [e'])
  have qQ:q <= q1:=by dsimp [q,q1]; exact_mod_cast Dc.le
  have u6:0 < q:=by linarith only [qA,hY]
  have p7:0 < q1:=u6.trans_le qQ
  have rpos:0 < r:=by
    dsimp [r]
    exact_mod_cast (show 0 < R by omega)
  have HI:0 < z:=by linarith only [zA,s0]
  have qS:(14161/10000:ℚ)*S <= q^2:=by
    have e:=mul_self_le_mul_self (by positivity:0 <= (119/100:ℚ)*Y) qA.le
    dsimp [S]
    nlinarith only [e]
  have Fv:q1^2 <= (1535121/1000000:ℚ)*S:=by
    have e:=mul_self_le_mul_self p7.le yX
    dsimp [S]
    nlinarith only [e]
  have kK:q1+q1^2 < (154/100:ℚ)*S:=by
    linarith only [yX,Fv,sy,s0]
  have mixed:q*q1 < (154/100:ℚ)*S:=by
    have e:=mul_le_mul_of_nonneg_right qQ p7.le
    linarith only [show q*q1 <= q1^2 by simpa [pow_two] using e,kK,p7]
  have Dd:r < Y*q:=by
    have e:=mul_lt_mul_of_pos_left qA y0
    have e':(119/100:ℚ)*S < Y*q:=by simpa [S,pow_two,mul_left_comm,mul_comm,mul_assoc] using e
    exact rB.trans e'
  have qz:q1 < z:=by linarith only [yX,zA,sy,hY]
  have pN:q*q1 < Y*z:=by
    have e:=mul_lt_mul_of_pos_left zA y0
    have f:=mul_le_mul_of_nonneg_right hY s0.le
    nlinarith only [mixed,e,f,s0]
  have dn:y < Q:=by
    have H:Y < q:=by linarith only [qA,hY]
    dsimp [Y,q] at H
    exact_mod_cast H
  have Fx:Q1 < x0+1:=by dsimp [q1,z] at qz; exact_mod_cast qz
  have Fy:R < y*Q:=by dsimp [r,Y,q] at Dd; exact_mod_cast Dd
  have D3:Q*Q1 < y*(x0+1):=by dsimp [q,q1,Y,z] at pN; exact_mod_cast pN
  obtain ⟨u7,sW⟩:=products y hy
  refine ⟨x0,x1,Q,Q1,R,hQ,bZ,hR,dn,Dc,Fx,u7,sW,Fs,?_,Fy,?_,D3⟩
  · change (1+1/(Y+Y^2+Y^3))*(1+1/(q+q^2)) < 1+1/r
    have p8:(3000:ℚ)*S <= Y+Y^2+Y^3:=by
      have e:=mul_le_mul_of_nonneg_right hY s0.le
      dsimp [S] at e
      nlinarith only [e,y0,sq_nonneg Y]
    have ht:=one_div_le_one_div_of_le (by positivity:0 < (3000:ℚ)*S) p8
    have Bp:(100/71:ℚ)*S <= q+q^2:=by linarith only [qS,u6,s0]
    have hu:=one_div_le_one_div_of_le (by positivity:0 < (100/71:ℚ)*S) Bp
    have A:(1+1/(Y+Y^2+Y^3))*(1+1/(q+q^2)) <=
        (1+1/(3000*S))*(1+1/((100/71:ℚ)*S)) :=
      mul_le_mul (add_le_add le_rfl ht) (add_le_add le_rfl hu) (by positivity) (by positivity)
    have B:(1+1/(3000*S))*(1+1/((100/71:ℚ)*S)) < 1+1/((119/100:ℚ)*S):=by
      field_simp [s0.ne']
      nlinarith only [kJ,s0,mul_nonneg (sub_nonneg.mpr kJ) s0.le]
    exact A.trans_lt (B.trans_le (add_le_add le_rfl (one_div_le_one_div_of_le rpos rB.le)))
  · change (1+1/(Y+Y^2+Y^3))*(1+1/z) < (1+1/(q+q^2))*(1+1/(q1+q1^2))
    have p8:(3000:ℚ)*S <= Y+Y^2+Y^3:=by
      have e:=mul_le_mul_of_nonneg_right hY s0.le
      dsimp [S] at e
      nlinarith only [e,y0,sq_nonneg Y]
    have ht:=one_div_le_one_div_of_le (by positivity:0 < (3000:ℚ)*S) p8
    have U:=one_div_le_one_div_of_le (by positivity:0 < (85/100:ℚ)*S) zA.le
    have A:(1+1/(Y+Y^2+Y^3))*(1+1/z) <=
        (1+1/(3000*S))*(1+1/((85/100:ℚ)*S)) :=
      mul_le_mul (add_le_add le_rfl ht) (add_le_add le_rfl U) (by positivity) (by positivity)
    have B:(1+1/(3000*S))*(1+1/((85/100:ℚ)*S)) < (1+1/((154/100:ℚ)*S))^2:=by
      field_simp [s0.ne']
      nlinarith only [kJ,s0,mul_nonneg (sub_nonneg.mpr kJ) s0.le]
    have yY:q+q^2 <= (154/100:ℚ)*S:=by
      have e:=mul_self_le_mul_self u6.le qQ
      nlinarith only [qQ,e,kK]
    have L:=one_div_le_one_div_of_le (by positivity:0 < q+q^2) yY
    have L1:=one_div_le_one_div_of_le (by positivity:0 < q1+q1^2) kK.le
    have C:(1+1/((154/100:ℚ)*S))^2 <= (1+1/(q+q^2))*(1+1/(q1+q1^2)):=by
      rw [pow_two]
      exact mul_le_mul (add_le_add le_rfl L) (add_le_add le_rfl L1) (by positivity) (by positivity)
    exact A.trans_lt (B.trans_le C)
def H1:Prop:=∀ y:ℕ,y.Prime -> 29 <= y -> y < 3000 ->
  let T:ℚ:=1 + 1 / ((y:ℚ) + (y:ℚ) ^ 2 + (y:ℚ) ^ 3)
  let U:ℕ -> ℚ:=fun q => 1 + 1 / ((q:ℚ) + (q:ℚ) ^ 2)
  ∃ x0 x1 Q Q1 R:ℕ,Q.Prime ∧ Q1.Prime ∧ R.Prime ∧
    y < Q ∧ Q < Q1 ∧ Q1 < x0 + 1 ∧
    (∏ p ∈ (Finset.Icc y x0).filter Nat.Prime,(p:ℚ) / ((p:ℚ) - 1)) <= 2 ∧
    2 < (∏ p ∈ (Finset.Icc y x1).filter Nat.Prime,(1 + 1 / (p:ℚ))) ∧
    x1 < R ∧ T * U Q < 1 + 1 / (R:ℚ) ∧ R < y * Q ∧
    T * (1 + 1 / ((x0 + 1:ℕ) : ℚ)) < U Q * U Q1 ∧ Q * Q1 < y * (x0 + 1)
def H2:Prop:=∀ y:ℕ,3000 <= y ->
  let x0:=85 * (y*y) / 100
  let x1:=(116 * (y*y) + 99) / 100
  (∏ p ∈ (Finset.Icc y x0).filter Nat.Prime,(p:ℚ) / ((p:ℚ) - 1)) <= 2 ∧
    2 < (∏ p ∈ (Finset.Icc y x1).filter Nat.Prime,(1 + 1 / (p:ℚ)))
def H3:Prop:=∀ x:ℕ,3570 <= x -> ∃ p:ℕ,p.Prime ∧ x < p ∧ 50*p <= 51*x
lemma main:H1 -> H2 -> H3 -> A47R_R1.H2:=by
  intro finite products gaps y hp hy
  by_cases h:y < 3000
  · exact finite y hp hy h
  · exact tail (by omega) products gaps
end bP
end

section
namespace A047802Blocks
def c3 (p:ℕ -> Bool) : ℕ -> Bool
  | 0 => true
  | n + 1 => p n && c3 p n
lemma di (p:ℕ -> Bool) (n:ℕ) :
    c3 p n = true ↔ ∀ x < n,p x = true:=by
  induction n with
  | zero => simp [c3]
  | succ n ih =>
    simp only [c3,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨h1,h2⟩ x hx
      rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | h
      · exact h2 x h
      · exact h ▸ h1
    · intro h
      exact ⟨h n (Nat.lt_succ_self n),fun x hx => h x (Nat.lt_succ_of_lt hx)⟩
def mE (p:ℕ) : ℕ -> ℕ
  | 0 => 1
  | j + 1 => mE p j ||| (mE p j <<< (p * 2 ^ j))
lemma gK (p:ℕ) (hp:0 < p) (j i:ℕ) :
    (mE p j).testBit i = decide (p ∣ i ∧ i < p * 2 ^ j):=by
  induction j generalizing i with
  | zero =>
    show (2 ^ 0).testBit i = _
    rw [Nat.testBit_two_pow,decide_eq_decide]
    constructor
    · rintro rfl
      exact ⟨dvd_zero p,by simpa using hp⟩
    · rintro ⟨⟨k,rfl⟩,h⟩
      have:k = 0:=by
        by_contra hk
        have:p * 1 <= p * k:=Nat.mul_le_mul_left p (Nat.pos_of_ne_zero hk)
        simp at h
        omega
      simp [this]
  | succ j ih =>
    rw [mE,Nat.testBit_or,Nat.testBit_shiftLeft,ih,ih,Bool.eq_iff_iff]
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,ge_iff_le]
    have h2:p * 2 ^ (j + 1) = 2 * (p * 2 ^ j):=by rw [pow_succ]; ring
    have hd:p ∣ p * 2 ^ j:=⟨2 ^ j,rfl⟩
    rw [h2]
    generalize p * 2 ^ j = s at hd ⊢
    constructor
    · rintro (⟨h1,h3⟩ | ⟨h1,h3,h4⟩)
      · exact ⟨h1,by omega⟩
      · refine ⟨?_,by omega⟩
        have:p ∣ (i - s) + s:=dvd_add h3 hd
        rwa [Nat.sub_add_cancel h1] at this
    · rintro ⟨h1,h3⟩
      by_cases h:i < s
      · left; exact ⟨h1,h⟩
      · right; exact ⟨by omega,Nat.dvd_sub h1 hd,by omega⟩
def pj (N p:ℕ) : ℕ:=Nat.log2 (N / p) + 1
def pm (N p:ℕ) : ℕ:=mE p (pj N p) <<< (2 * p)
lemma qa (N p:ℕ) (hp:0 < p) (i:ℕ) :
    (pm N p).testBit i = decide (2 * p <= i ∧ p ∣ i ∧ i < 2 * p + p * 2 ^ pj N p):=by
  rw [pm,Nat.testBit_shiftLeft,gK p hp,Bool.eq_iff_iff]
  simp only [Bool.and_eq_true,decide_eq_true_eq,ge_iff_le]
  have hd:p ∣ 2 * p:=⟨2,by ring⟩
  generalize p * 2 ^ pj N p = T
  generalize 2 * p = u at hd ⊢
  constructor
  · rintro ⟨h1,h2,h3⟩
    refine ⟨h1,?_,by omega⟩
    have:p ∣ (i - u) + u:=dvd_add h2 hd
    rwa [Nat.sub_add_cancel h1] at this
  · rintro ⟨h1,h2,h3⟩
    exact ⟨h1,Nat.dvd_sub h2 hd,by omega⟩
def cm (N:ℕ) : List ℕ -> ℕ
  | [] => 0
  | p :: L => pm N p ||| cm N L
lemma eQ (N:ℕ) (L:List ℕ) (hL:∀ p ∈ L,0 < p) (i:ℕ) :
    (cm N L).testBit i = true ↔
      ∃ p ∈ L,2 * p <= i ∧ p ∣ i ∧ i < 2 * p + p * 2 ^ pj N p:=by
  induction L with
  | nil => simp [cm]
  | cons p L ih =>
    rw [cm,Nat.testBit_or,Bool.or_eq_true,qa N p (hL p (by simp)),
      ih (fun q hq => hL q (by simp [hq]))]
    simp
def aT {α:Type} (m:ℕ) (f:ℕ -> α) : α :=
  match m + 1 with
  | 0 => f m
  | k + 1 => f k
lemma aL {α:Type} (m:ℕ) (f:ℕ -> α) : aT m f = f m:=rfl
def aU (N B:ℕ) (L:List ℕ) : Bool :=
  decide (N <= (B + 1) ^ 2) &&
  L.all (fun p => decide (2 <= p) && decide (N <= p * 2 ^ pj N p)) &&
  aT (cm N L) fun m => c3 (fun d => decide (d < 2) || m.testBit d || L.contains d) (B + 1)
lemma cO (N B:ℕ) (L:List ℕ) (h:aU N B L = true) (i:ℕ) (h2:2 <= i)
    (hi:i < N) : (cm N L).testBit i = false ↔ i.Prime:=by
  simp only [aU,aL,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,di,
    Bool.or_eq_true,List.contains_iff_mem] at h
  obtain ⟨⟨hB,hL⟩,hA⟩:=h
  have a8:∀ p ∈ L,0 < p:=fun p hp => by have:=(hL p hp).1; omega
  have sound:∀ k,(cm N L).testBit k = true -> ¬ k.Prime:=by
    intro k hk fQ
    obtain ⟨p,hp,h1,h3,-⟩:=(eQ N L a8 k).1 hk
    have:=(hL p hp).1
    rcases (Nat.dvd_prime fQ).1 h3 with h | h <;> omega
  constructor
  · intro hf
    by_contra De
    have hq:=Nat.minFac_prime (show i ≠ 1 by omega)
    have fy:=Nat.minFac_dvd i
    have sX:=Nat.minFac_sq_le_self (show 0 < i by omega) De
    generalize i.minFac = q at hq fy sX
    have Fz:q < B + 1:=by
      by_contra hc
      have:(B + 1) ^ 2 <= q ^ 2:=Nat.pow_le_pow_left (by omega) 2
      omega
    have Df:q ∈ L:=by
      rcases hA q Fz with (h | h) | h
      · have:=hq.two_le; omega
      · exact absurd hq (sound q h)
      · exact h
    have dY:q ≠ i:=fun e => De (e ▸ hq)
    obtain ⟨m,hm⟩:=fy
    have yZ:2 * q <= i:=by
      rcases m with _ | _ | m
      · simp at hm; omega
      · simp at hm; omega
      · rw [hm]; nlinarith [hq.two_le]
    have hN:=(hL q Df).2
    have:(cm N L).testBit i = true :=
      (eQ N L a8 i).2 ⟨q,Df,yZ,⟨m,hm⟩,by omega⟩
    rw [hf] at this
    cases this
  · intro fQ
    by_contra hc
    exact sound i (by simpa using hc) fQ
open scoped BigOperators
def kL (n:ℕ) : ℕ :=
  let a:=n - ((n >>> 1) &&& 0x55)
  let b:=(a &&& 0x33) + ((a >>> 2) &&& 0x33)
  (b + (b >>> 4)) &&& 0x0f
def asNat (b:Bool) : ℕ:=if b then 1 else 0
private lemma lW (m:ℕ) (hm:m < 256) :
    kL m = ∑ i ∈ Finset.range 8,asNat (m.testBit i):=by
  have check:∀ x:Fin 256,
      kL x.val = ∑ i ∈ Finset.range 8,asNat (x.val.testBit i):=by decide +kernel
  exact check ⟨m,hm⟩
def pop:ℕ -> ℕ -> ℕ
  | 0,m => kL (m%256)
  | k+1,m =>
    let t:=8 * 2^k
    aT (m % 2^t) fun a => aT (m >>> t) fun b => pop k a + pop k b
lemma sY (k m:ℕ) :
    pop k m = ∑ i ∈ Finset.range (8*2^k),asNat (m.testBit i):=by
  induction k generalizing m with
  | zero =>
    have h:m%256<256:=Nat.mod_lt _ (by decide)
    simp only [pop,pow_zero,mul_one]
    rw [lW _ h]
    apply Finset.sum_congr rfl
    intro i hi
    have hl:=Finset.mem_range.mp hi
    change asNat ((m%2^8).testBit i) = _
    rw [Nat.testBit_mod_two_pow]
    simp [hl]
  | succ k ih =>
    simp only [pop,aL,ih]
    rw [show 8*2^(k+1)=8*2^k+8*2^k by rw [pow_succ]; ring,Finset.sum_range_add]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      rw [Nat.testBit_mod_two_pow]
      simp [Finset.mem_range.mp hi]
    · apply Finset.sum_congr rfl
      intro i _
      rw [Nat.testBit_shiftRight]
def bj (m lo len:ℕ) : ℕ:=(2^len-1) ^^^ ((m >>> lo) % 2^len)
lemma fh {N B:ℕ} {L:List ℕ} (ok:aU N B L = true)
    {lo len:ℕ} (hl:2 <= lo) (he:lo+len <= N) (i:ℕ) :
    (bj (cm N L) lo len).testBit i = decide (i < len ∧ (lo+i).Prime):=by
  by_cases hi:i < len
  · have hs:=cO N B L ok (lo+i) (by omega) (by omega)
    cases e:(cm N L).testBit (lo+i) with
    | false => simp [bj,hi,e,hs.mp e]
    | true =>
      have hn:¬ (lo+i).Prime:=by
        intro hp
        have q:=hs.mpr hp
        simp [e] at q
      simp [bj,hi,e,hn]
  · simp [bj,hi]
def cP (m lo len depth:ℕ) : ℕ:=pop depth (bj m lo len)
lemma i7 {N B:ℕ} {L:List ℕ} (ok:aU N B L = true)
    {lo len depth:ℕ} (hl:2 <= lo) (he:lo+len <= N) (u9:len <= 8*2^depth) :
    cP (cm N L) lo len depth = ((Finset.range len).filter (fun i => (lo+i).Prime)).card:=by
  simp only [cP,sY,fh ok hl he]
  have sub:Finset.range len ⊆ Finset.range (8*2^depth):=Finset.range_mono u9
  rw [<- Finset.sum_subset sub (fun i _ h => by
    have h':¬ i<len:=fun h' => h (Finset.mem_range.mpr h')
    simp [asNat,h'])]
  calc
    _ = ∑ i ∈ Finset.range len,if (lo+i).Prime then 1 else 0:=by
      apply Finset.sum_congr rfl
      intro i hi
      simp [asNat,Finset.mem_range.mp hi]
    _ = _:=by simp
end A047802Blocks
namespace A047802Blocks
open scoped BigOperators
def aX (a p:ℕ) : ℕ:=max (2*p) (((a+p-1)/p)*p)
private lemma i8 (a:ℕ) {p:ℕ} (hp:0 < p) :
    a <= aX a p:=by
  have h:=(Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self ((a+p-1)/p))
  rw [Nat.succ_mul] at h
  exact (by omega:a <= ((a+p-1)/p)*p).trans (le_max_right _ _)
private lemma gk (a p:ℕ) : p ∣ aX a p:=by
  unfold aX
  rcases le_total (2*p) (((a+p-1)/p)*p) with h|h
  · rw [max_eq_right h]; exact dvd_mul_left _ _
  · rw [max_eq_left h]; exact dvd_mul_left _ _
private lemma dI {a p x:ℕ} (hp:0 < p) (FA:a <= x) (pK:2*p <= x)
    (hd:p ∣ x) : aX a p <= x:=by
  apply max_le pK
  obtain ⟨k,rfl⟩:=hd
  have Bq:a+p-1 < (k+1)*p:=by rw [Nat.add_mul,one_mul]; rw [Nat.mul_comm p k] at FA; omega
  have hq:=(Nat.div_lt_iff_lt_mul hp).mpr Bq
  rw [Nat.mul_comm p k]
  exact Nat.mul_le_mul_right p (by omega)
private lemma fR (N:ℕ) {p:ℕ} (hp:0 < p) : N <= p*2^pj N p:=by
  have h:N/p < 2^(Nat.log2 (N/p)+1):=Nat.lt_log2_self
  have t:=(Nat.div_lt_iff_lt_mul hp).mp h
  rw [Nat.mul_comm] at t
  exact t.le
def pO (a len p:ℕ) : ℕ :=
  let off:=aX a p - a
  if len≤off then 0 else ((mE p (pj len p)) <<< off) % 2^len
private lemma nS (a len:ℕ) {p:ℕ} (hp:0 < p) (i:ℕ) (hi:i<len) :
    (pO a len p).testBit i = decide (2*p <= a+i ∧ p ∣ a+i):=by
  have wA:=i8 a hp
  have Jz:2*p≤aX a p:=le_max_left _ _
  have aC:=gk a p
  let off:=aX a p - a
  have he:a+off=aX a p:=by dsimp [off]; omega
  change (if len≤off then 0 else ((mE p (pj len p)) <<< off) % 2^len).testBit i = _
  by_cases hn:len≤off
  · rw [if_pos hn]
    simp only [Nat.zero_testBit,Bool.false_eq,decide_eq_false_iff_not]
    rintro ⟨a8,hd⟩
    have hb:=dI hp (by omega:a≤a+i) a8 hd
    omega
  · rw [if_neg hn,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and,
      Nat.testBit_shiftLeft,gK p hp,Bool.eq_iff_iff]
    simp only [Bool.and_eq_true,decide_eq_true_eq,ge_iff_le]
    have hlen:=fR len hp
    constructor
    · rintro ⟨hle,hd,hs⟩
      have addEq:i-off + aX a p = a+i:=by omega
      exact ⟨by omega,addEq ▸ dvd_add hd aC⟩
    · rintro ⟨a8,hd⟩
      have hb:=dI hp (by omega:a≤a+i) a8 hd
      have Br:(a+i)-aX a p = i-off:=by omega
      exact ⟨by omega,Br ▸ Nat.dvd_sub hd aC,by omega⟩
def c4 (a len:ℕ) : List ℕ -> ℕ
  | [] => 0
  | p :: ps => pO a len p ||| c4 a len ps
lemma nT (a len:ℕ) (ps:List ℕ) (bQ:∀ p ∈ ps,0<p) (i:ℕ) (hi:i<len) :
    (c4 a len ps).testBit i = true ↔ ∃ p ∈ ps,2*p <= a+i ∧ p ∣ a+i:=by
  induction ps with
  | nil => simp [c4]
  | cons p ps ih =>
    rw [c4,Nat.testBit_or,Bool.or_eq_true,nS a len (bQ p (by simp)) i hi,
      ih (fun q hq => bQ q (by simp [hq]))]
    simp
lemma bt {N:ℕ} {ps:List ℕ} (bQ:∀ p ∈ ps,0<p) {x:ℕ} (hx:x<N) :
    (cm N ps).testBit x = true ↔ ∃ p ∈ ps,2*p <= x ∧ p ∣ x:=by
  rw [eQ N ps bQ]
  constructor
  · rintro ⟨p,hp,h2,hd,-⟩; exact ⟨p,hp,h2,hd⟩
  · rintro ⟨p,hp,h2,hd⟩; have h:=fR N (bQ p hp); exact ⟨p,hp,h2,hd,by omega⟩
def cQ:List ℕ -> ℕ
  | [] => 0
  | p :: ps => 2^p ||| cQ ps
lemma kM (ps:List ℕ) (i:ℕ) :
    (cQ ps).testBit i = true ↔ i ∈ ps:=by
  induction ps with
  | nil => simp [cQ]
  | cons p ps ih =>
    simp only [cQ,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,
      decide_eq_true_eq,List.mem_cons,ih]
    rw [eq_comm]
def jQ (N B:ℕ) (L:List ℕ) : Bool :=
  decide (N <= (B+1)^2) &&
  L.all (fun p => decide (2≤p) && decide (N≤p*2^pj N p)) &&
  aT (cm N L) fun m => aT (cQ L) fun u =>
    c3 (fun d => decide (d<2) || m.testBit d || u.testBit d) (B+1)
lemma i9 {N B:ℕ} {L:List ℕ} (h:jQ N B L = true) :
    aU N B L = true:=by
  simpa only [aU,jQ,aL,Bool.and_eq_true,di,Bool.or_eq_true,
    List.contains_iff_mem,kM] using h
lemma gn {N B:ℕ} {ps:List ℕ} (hN:N <= (B+1)^2)
    (wA:B+1 <= N) (hs:aU (B+1) B ps = true) : aU N B ps = true:=by
  simp only [aU,aL,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    di,Bool.or_eq_true,List.contains_iff_mem] at hs ⊢
  have bQ:∀ p ∈ ps,0<p:=fun p hp => by have h:=(hs.1.2 p hp).1; omega
  refine ⟨⟨hN,fun p hp => ⟨(hs.1.2 p hp).1,fR N (bQ p hp)⟩⟩,?_⟩
  intro x hx
  rcases hs.2 x hx with (small|marked)|listed
  · exact Or.inl (Or.inl small)
  · obtain ⟨p,hp,h2,hd⟩:=(bt bQ hx).mp marked
    apply Or.inl; apply Or.inr
    exact (bt bQ (hx.trans_le wA)).mpr ⟨p,hp,h2,hd⟩
  · exact Or.inr listed
end A047802Blocks
namespace A047802Blocks
open scoped BigOperators
def bk (z:ℚ) (n:ℕ) : ℚ:=∑ i ∈ Finset.range n,z^(i+1)/(i+1:ℕ)
def bm (z:ℚ) (n:ℕ) : ℚ:=|z|^(n+1)/(1-|z|)
lemma cD (z:ℚ) (n:ℕ) (hz : |(z:ℝ)| < 1) :
    -(bk z n:ℝ) - (bm z n:ℝ) <= Real.log (1-(z:ℝ)) ∧
      Real.log (1-(z:ℝ)) <= -(bk z n:ℝ) + (bm z n:ℝ):=by
  have t:=Real.abs_log_sub_add_sum_range_le hz n
  have h : |(bk z n:ℝ) + Real.log (1-(z:ℝ))| <= (bm z n:ℝ):=by
    simpa [bk,bm,Rat.cast_sum] using t
  obtain ⟨hl,hu⟩:=abs_le.mp h
  exact ⟨by linarith,by linarith⟩
def aI:ℚ:=2^80
def dr (q:ℚ) : ℤ:=Int.ceil (aI*q)
def cR (q:ℚ) : ℤ:=Int.floor (aI*q)
lemma cj:0 < (aI:ℝ):=by norm_num [aI]
lemma ja (q:ℚ) : (q:ℝ) <= (dr q:ℤ) / (aI:ℝ):=by
  have hr:aI*q <= (dr q:ℤ):=Int.le_ceil _
  have em:(aI:ℝ)*(q:ℝ) <= (dr q:ℤ):=by exact_mod_cast hr
  exact (le_div_iff₀ cj).mpr (by simpa [mul_comm] using em)
lemma dJ (q:ℚ) : (cR q:ℤ) / (aI:ℝ) <= (q:ℝ):=by
  have hr:((cR q:ℤ) : ℚ) <= aI*q:=Int.floor_le _
  have em:((cR q:ℤ) : ℝ) <= (aI:ℝ)*(q:ℝ):=by exact_mod_cast hr
  exact (div_le_iff₀ cj).mpr (by simpa [mul_comm] using em)
def bK (p n:ℕ) : ℤ :=
  let z:ℚ:=1/p
  dr (bk z n + bm z n)
def cS (p n:ℕ) : ℤ :=
  let z:ℚ:=1/p
  cR (bk z n - bm z n)
def ck (p n:ℕ) : ℤ :=
  let z:ℚ:=-(1/p)
  cR (-bk z n - bm z n)
private lemma cE {p:ℕ} (hp:2 <= p) : |(1:ℝ)/p| < 1:=by
  have fQ:(2:ℝ) <= p:=by exact_mod_cast hp
  rw [abs_of_nonneg (by positivity)]
  exact (div_lt_iff₀ (by linarith:0 < (p:ℝ))).mpr (by linarith)
private lemma gL {p:ℕ} (hp:2 <= p) :
    Real.log ((p:ℝ)/((p:ℝ)-1)) = -Real.log (1-(1:ℝ)/p):=by
  have fQ:(2:ℝ) <= p:=by exact_mod_cast hp
  have hn:(p:ℝ) ≠ 0:=by linarith
  have hs:(p:ℝ)-1 ≠ 0:=by linarith
  rw [show (1:ℝ)-1/p=((p:ℝ)-1)/p by field_simp [hn] <;> ring,
    Real.log_div hn hs,Real.log_div hs hn]
  ring
lemma dK {p:ℕ} (hp:2 <= p) (n:ℕ) :
    Real.log ((p:ℝ)/((p:ℝ)-1)) <= (bK p n:ℤ) / (aI:ℝ):=by
  have hz : |(((1:ℚ)/p:ℚ):ℝ)| < 1:=by
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_natCast] using cE hp
  have e:=(cD ((1:ℚ)/p) n hz).1
  have f:=ja (bk ((1:ℚ)/p) n + bm ((1:ℚ)/p) n)
  rw [gL hp]
  change -Real.log (1-(1:ℝ)/p) <= _
  push_cast at e f
  unfold bK
  linarith only [e,f]
lemma eu {p:ℕ} (hp:2 <= p) (n:ℕ) :
    (cS p n:ℤ) / (aI:ℝ) <= Real.log ((p:ℝ)/((p:ℝ)-1)):=by
  have hz : |(((1:ℚ)/p:ℚ):ℝ)| < 1:=by
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_natCast] using cE hp
  have e:=(cD ((1:ℚ)/p) n hz).2
  have f:=dJ (bk ((1:ℚ)/p) n - bm ((1:ℚ)/p) n)
  rw [gL hp]
  push_cast at e f
  unfold cS
  linarith only [e,f]
lemma jb {p:ℕ} (hp:2 <= p) (n:ℕ) :
    (ck p n:ℤ) / (aI:ℝ) <= Real.log (1+(1:ℝ)/p):=by
  have hz : |((-(1/p):ℚ):ℝ)| < 1:=by
    simpa only [Rat.cast_neg,Rat.cast_div,Rat.cast_one,Rat.cast_natCast,abs_neg] using cE hp
  have e:=(cD (-(1/p):ℚ) n hz).1
  have f:=dJ (-bk (-(1/p):ℚ) n - bm (-(1/p):ℚ) n)
  unfold ck
  apply f.trans
  simpa only [Rat.cast_neg,Rat.cast_div,Rat.cast_one,Rat.cast_natCast,Rat.cast_sub,sub_neg_eq_add] using e
lemma qb {a p:ℕ} (ha:2 <= a) (FB:a <= p) (n:ℕ) :
    Real.log ((p:ℝ)/((p:ℝ)-1)) <= (bK a n:ℤ) / (aI:ℝ):=by
  have JA:(2:ℝ) <= a:=by exact_mod_cast ha
  have fQ:(a:ℝ) <= p:=by exact_mod_cast FB
  have sZ:0 < (p:ℝ)-1:=by linarith
  have FC:0 < (a:ℝ)-1:=by linarith
  apply le_trans _ (dK ha n)
  apply Real.log_le_log (div_pos (by linarith) sZ)
  apply (div_le_div_iff₀ sZ FC).mpr
  nlinarith only [fQ]
lemma qc {b p:ℕ} (hp:2 <= p) (wv:p <= b) (n:ℕ) :
    (ck b n:ℤ) / (aI:ℝ) <= Real.log (1+(1:ℝ)/p):=by
  have fQ:(2:ℝ) <= p:=by exact_mod_cast hp
  have FD:(p:ℝ) <= b:=by exact_mod_cast wv
  apply (jb (hp.trans wv) n).trans
  apply Real.log_le_log (by positivity)
  exact add_le_add le_rfl (one_div_le_one_div_of_le (by linarith) FD)
end A047802Blocks
namespace A047802Blocks
open scoped BigOperators
structure aJ where
  low:ℕ
  span:ℕ
  depth:ℕ
  primes:ℕ
  mf:ℤ
  mg:ℤ
structure Witness where
  y:ℕ
  x0:ℕ
  x1:ℕ
  Q:ℕ
  Q1:ℕ
  R:ℕ
  gb:ℕ
  wB:ℕ
  wC:ℕ
def cn (n:ℕ) (f:Unit -> ℤ) : ℤ :=
  if n=0 then 0 else (n:ℤ)*f ()
lemma lX (n:ℕ) (f:Unit -> ℤ) : cn n f = (n:ℤ)*f ():=by
  by_cases e:n=0 <;> simp [cn,e]
def bL (m N:ℕ) (b:aJ) : Bool:=decide (
  2 <= b.low ∧ 0 < b.span ∧ b.low+b.span <= N ∧ b.span <= 8*2^b.depth ∧
  b.primes = cP m b.low b.span b.depth ∧
  b.mf = cn b.primes (fun _ => bK b.low 12) ∧
  b.mg = cn b.primes (fun _ => ck (b.low+b.span-1) 12))
def bB (N B:ℕ) (ps:List ℕ) (bs:List aJ) : Bool :=
  aU N B ps && aT (cm N ps) (fun m => bs.all (bL m N))
def d3 (N B:ℕ) (ps:List ℕ) (cq:List (List aJ)) : Bool :=
  aU N B ps && aT (cm N ps) (fun m => cq.all (fun pack => pack.all (bL m N)))
lemma pP {N B:ℕ} {ps:List ℕ} {cq:List (List aJ)}
    (ok:d3 N B ps cq = true) : bB N B ps cq.flatten = true:=by
  simpa only [bB,d3,aL,List.all_flatten] using ok
noncomputable def kN (p:ℕ) : ℝ:=Real.log (1+1/(p:ℝ))
noncomputable def jc (p:ℕ) : ℝ:=Real.log ((p:ℝ)/((p:ℝ)-1))
noncomputable def bn (f:ℕ -> ℝ) (low span:ℕ) : ℝ :=
    ∑ i ∈ (Finset.range span).filter (fun i => (low+i).Prime),f (low+i)
lemma gM (f:ℕ -> ℝ) (low a b:ℕ) :
    bn f low (a+b) = bn f low a + bn f (low+a) b:=by
  simp [bn,Finset.sum_filter,Finset.sum_range_add,Nat.add_assoc]
lemma nU {N B:ℕ} {ps:List ℕ} (hs:aU N B ps = true) {b:aJ}
    (ok:bL (cm N ps) N b = true) :
    bn jc b.low b.span <= (b.mf:ℝ)/(aI:ℝ) ∧
      (b.mg:ℝ)/(aI:ℝ) <= bn kN b.low b.span:=by
  obtain ⟨hl,_,he,u9,y3,hu,hd⟩:=of_decide_eq_true ok
  simp only [lX] at hu hd
  have e:=y3.trans (i7 hs hl he u9)
  rcases b with ⟨low,span,depth,primes,high,down⟩
  dsimp only at *
  let C:=(Finset.range span).filter (fun i => (low+i).Prime)
  have nV:(high:ℝ)/(aI:ℝ) =
      C.card • ((bK low 12:ℝ)/(aI:ℝ)):=by
    rw [hu,nsmul_eq_mul,← e]
    push_cast
    ring
  have qd:(down:ℝ)/(aI:ℝ) =
      C.card • ((ck (low+span-1) 12:ℝ)/(aI:ℝ)):=by
    rw [hd,nsmul_eq_mul,← e]
    push_cast
    ring
  constructor
  · rw [nV,← Finset.sum_const]
    exact Finset.sum_le_sum (fun i _ => qb hl (by omega:low≤low+i) 12)
  · rw [qd,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro i hi
    have wD:=Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    exact qc (by omega:2≤low+i) (by omega:low+i≤low+span-1) 12
def consecutive:ℕ -> List aJ -> Bool
  | _,[] => true
  | start,b::bs => b.low == start && consecutive (start+b.span) bs
def bC (bs:List aJ) : ℕ:=(bs.map (·.span)).sum
def s4 (bs:List aJ) : ℤ:=(bs.map (·.mf)).sum
def jR (bs:List aJ) : ℤ:=(bs.map (·.mg)).sum
lemma jS {N B:ℕ} {ps:List ℕ} (hs:aU N B ps = true)
    {bs:List aJ} {start:ℕ} (ct:consecutive start bs = true)
    (Dg:∀ b ∈ bs,bL (cm N ps) N b = true) :
    bn jc start (bC bs) <= (s4 bs:ℝ)/(aI:ℝ) ∧
      (jR bs:ℝ)/(aI:ℝ) <= bn kN start (bC bs):=by
  induction bs generalizing start with
  | nil => simp [bn,bC,s4,jR]
  | cons b bs ih =>
    simp only [consecutive,Bool.and_eq_true,beq_iff_eq] at ct
    obtain ⟨u0,d0⟩:=nU hs (Dg b (by simp))
    obtain ⟨u1,d1⟩:=ih ct.2 (fun p hp => Dg p (by simp [hp]))
    simp only [bC,s4,jR,List.map_cons,List.sum_cons,Int.cast_add,add_div]
    change bn jc start (b.span+bC bs) <= _ ∧
      _ <= bn kN start (b.span+bC bs)
    rw [gM,gM]
    exact ⟨add_le_add (by simpa only [ct.1] using u0) u1,
      add_le_add (by simpa only [ct.1] using d0) d1⟩
lemma fS {f:ℕ -> ℝ} {a b k:ℕ} (h:a+k=b+1)
    (hp:∀ p:ℕ,a <= p -> 0 < f p) :
    Real.log (∏ p ∈ (Finset.Icc a b).filter Nat.Prime,f p) =
      bn (fun p => Real.log (f p)) a k:=by
  rw [Real.log_prod (fun p x => (hp p (Finset.mem_Icc.mp (Finset.mem_filter.mp x).1).1).ne')]
  have eq:Finset.Icc a b = Finset.Ico a (a+k):=by
    ext x; simp only [Finset.mem_Icc,Finset.mem_Ico]; omega
  rw [eq,Finset.sum_filter,Finset.sum_Ico_eq_sum_range]
  simp [bn,Finset.sum_filter,Nat.add_comm]
def cr (m N p:ℕ) : Bool:=decide (2≤p ∧ p<N) && !(m.testBit p)
lemma cF {N B p:ℕ} {ps:List ℕ} (hs:aU N B ps = true)
    (hc:cr (cm N ps) N p = true) : p.Prime:=by
  simp only [cr,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true] at hc
  have D4:(cm N ps).testBit p = false:=by
    cases e:(cm N ps).testBit p with
    | false => rfl
    | true => exfalso; simpa [e] using hc.2
  exact (cO N B ps hs p hc.1.1 hc.1.2).1 D4
def tau (y:ℕ) : ℚ:=1+1/((y:ℚ)+(y:ℚ)^2+(y:ℚ)^3)
def dw (q:ℕ) : ℚ:=1+1/((q:ℚ)+(q:ℚ)^2)
def al (pr:ℕ -> Bool) (bs:List aJ) (aE aF:ℤ) (w:Witness) : Bool :=
  let b0:=(bs.drop w.gb).take w.wB
  let b1:=(bs.drop w.gb).take w.wC
  pr w.Q && pr w.Q1 && pr w.R &&
  consecutive w.y b0 && consecutive w.y b1 &&
  decide (29 <= w.y ∧ w.y+bC b0=w.x0+1 ∧ w.y+bC b1=w.x1+1 ∧
    s4 b0 <= aE ∧ aF < jR b1 ∧
    w.y < w.Q ∧ w.Q < w.Q1 ∧ w.Q1 < w.x0+1 ∧ w.x1 < w.R ∧
    tau w.y * dw w.Q < 1+1/(w.R:ℚ) ∧ w.R < w.y*w.Q ∧
    tau w.y * (1+1/((w.x0+1:ℕ):ℚ)) < dw w.Q * dw w.Q1 ∧
    w.Q*w.Q1 < w.y*(w.x0+1))
def eR (m N:ℕ) (bs:List aJ) (aE aF:ℤ) (w:Witness) : Bool :=
  al (cr m N) bs aE aF w
end A047802Blocks
namespace A047802Blocks
lemma lY {N a span lo len:ℕ} {ps:List ℕ} (bQ:∀ p ∈ ps,0<p)
    (ha:a <= lo) (he:lo+len <= a+span) (hN:a+span <= N) :
    bj (c4 a span ps) (lo-a) len = bj (cm N ps) lo len:=by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [bj,Nat.testBit_xor,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases hi:i<len
  · simp only [hi,decide_true,Bool.true_and]
    have hp:(lo-a)+i < span:=by omega
    have hl:lo+i<N:=by omega
    have e:(c4 a span ps).testBit ((lo-a)+i) = (cm N ps).testBit (lo+i) :=
      Bool.eq_iff_iff.mpr (((nT a span ps bQ _ hp).trans (by
        have e:a+(lo-a+i) = lo+i:=by omega
        rw [e])).trans (bt bQ hl).symm)
    rw [e]
  · simp [hi]
def jT (m N a len:ℕ) (b:aJ) : Bool:=decide (
  a <= b.low ∧ b.low+b.span <= a+len ∧ a+len <= N ∧
  2 <= b.low ∧ 0 < b.span ∧ b.span <= 8*2^b.depth ∧
  b.primes = cP m (b.low-a) b.span b.depth ∧
  b.mf = cn b.primes (fun _ => bK b.low 12) ∧
  b.mg = cn b.primes (fun _ => ck (b.low+b.span-1) 12))
structure ak where
  low:ℕ
  span:ℕ
  blocks:List aJ
def ai (N:ℕ) (ps:List ℕ) (pack:ak) : Bool :=
  aT (c4 pack.low pack.span ps) fun m =>
    pack.blocks.all (jT m N pack.low pack.span)
lemma eS {N a span:ℕ} {ps:List ℕ} (bQ:∀ p ∈ ps,0<p)
    {ks:List aJ} (ok:ai N ps ⟨a,span,ks⟩ = true) :
    ∀ b ∈ ks,bL (cm N ps) N b = true:=by
  intro b hb
  simp only [ai,aL,List.all_eq_true] at ok
  obtain ⟨ha,he,hn,h0,h1,h2,hc,h3,h4⟩:=of_decide_eq_true (ok b hb)
  exact decide_eq_true ⟨h0,h1,he.trans hn,h2,
    (by simpa only [cP,lY bQ ha he hn] using hc),h3,h4⟩
lemma fj {N B:ℕ} {ps:List ℕ} {cq:List ak}
    (hs:aU N B ps = true) (bQ:∀ p ∈ ps,0<p)
    (ok:cq.all (ai N ps) = true) :
    bB N B ps (cq.flatMap ak.blocks) = true:=by
  simp only [bB,Bool.and_eq_true,aL,List.all_eq_true] at ok ⊢
  refine ⟨hs,fun b hb => ?_⟩
  obtain ⟨p,hp,hb⟩:=List.mem_flatMap.mp hb
  cases p
  exact eS bQ (ok _ hp) _ hb
def av (ps:List ℕ) (N q:ℕ) : Bool:=decide (2≤q ∧ q<N) &&
  ps.all (fun d => decide (q < 2*d) || decide (¬ d ∣ q))
lemma lZ {ps:List ℕ} (bQ:∀ p ∈ ps,0<p) (N q:ℕ) :
    av ps N q = cr (cm N ps) N q:=by
  apply Bool.eq_iff_iff.mpr
  simp only [av,cr,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true,
    Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨hN,y4⟩
    refine ⟨hN,?_⟩
    have ez:¬ (cm N ps).testBit q = true:=by
      intro ht
      obtain ⟨p,hp,h2,hd⟩:=(bt bQ hN.2).mp ht
      exact (y4 p hp).elim (fun h => (Nat.not_lt_of_ge h2) h) (fun h => h hd)
    cases ee:(cm N ps).testBit q <;> simp_all
  · rintro ⟨hN,hm⟩
    refine ⟨hN,fun p hp => ?_⟩
    by_cases h:q<2*p
    · exact Or.inl h
    · refine Or.inr fun hd => ?_
      have ht:=(bt bQ hN.2).mpr ⟨p,hp,by omega,hd⟩
      simp [ht] at hm
end A047802Blocks
namespace A047802Blocks
open scoped BigOperators
def aE : ℤ:=cS 2 64
def aF:ℤ:=bK 2 64
lemma nW:(aE:ℝ)/(aI:ℝ) <= Real.log 2:=by
  have h:=eu (p:=2) (by decide) 64
  norm_num at h ⊢
  exact h
lemma nX:Real.log 2 <= (aF:ℝ)/(aI:ℝ):=by
  have h:=dK (p:=2) (by decide) 64
  norm_num at h ⊢
  exact h
private lemma gN {a p:ℕ} (a2:2 <= a) (hp:a≤p) :
    0 < (p:ℝ)/((p:ℝ)-1):=by
  have h:(2:ℝ) <= p:=by exact_mod_cast a2.trans hp
  exact div_pos (by linarith) (by linarith)
private lemma gO {a p:ℕ} (a2:2 <= a) (hp:a≤p) :
    0 < 1+1/(p:ℝ):=by
  have h:(2:ℝ) <= p:=by exact_mod_cast a2.trans hp
  have h':(0:ℝ)<p:=by linarith
  positivity
def fT (y:ℕ) : Prop :=
  ∃ x0 x1 Q Q1 R:ℕ,Q.Prime ∧ Q1.Prime ∧ R.Prime ∧
    y<Q ∧ Q<Q1 ∧ Q1<x0+1 ∧
    (∏ p ∈ (Finset.Icc y x0).filter Nat.Prime,(p:ℚ)/((p:ℚ)-1)) <= 2 ∧
    2 < (∏ p ∈ (Finset.Icc y x1).filter Nat.Prime,(1+1/(p:ℚ))) ∧
    x1<R ∧ tau y * dw Q < 1+1/(R:ℚ) ∧ R<y*Q ∧
    tau y * (1+1/((x0+1:ℕ):ℚ)) < dw Q * dw Q1 ∧ Q*Q1<y*(x0+1)
lemma kO {N B:ℕ} {ps:List ℕ} {bs:List aJ}
    (eT:bB N B ps bs = true) {w:Witness}
    (ok:eR (cm N ps) N bs aE aF w = true) : fT w.y:=by
  let b0:=(bs.drop w.gb).take w.wB
  let b1:=(bs.drop w.gb).take w.wC
  simp only [eR,al,Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok with ⟨⟨⟨⟨⟨hq,y5⟩,hr⟩,FE⟩,FF⟩,hy,e0,e1,u,l,yq,FH,FJ,xr,FK,FL,FM,pq⟩
  simp only [bB,Bool.and_eq_true,aL,List.all_eq_true] at eT
  have single {n k:ℕ} {b:aJ} (h:b ∈ (bs.drop n).take k) :
      bL (cm N ps) N b = true :=
    eT.2 b (List.mem_of_mem_drop (List.mem_of_mem_take h))
  have uu:=(jS eT.1 FE (fun _ x => single x)).1
  have ll:=(jS eT.1 FF (fun _ x => single x)).2
  have wE : 2 <= w.y:=by omega
  have u':(s4 b0:ℝ) <= (aE:ℝ):=by dsimp [b0]; exact_mod_cast u
  have l':(aF:ℝ) < (jR b1:ℝ):=by dsimp [b1]; exact_mod_cast l
  have y6:=(div_le_div_of_nonneg_right u' cj.le).trans nW
  have y7:=nX.trans_lt ((div_lt_div_iff_of_pos_right cj).mpr l')
  have D6:=fS (k:=bC b0) e0 (fun _ x => gN wE x)
  have D7:=fS (k:=bC b1) e1 (fun _ x => gO wE x)
  have p0:0 < ∏ p ∈ (Finset.Icc w.y w.x0).filter Nat.Prime,(p:ℝ)/((p:ℝ)-1) :=
    Finset.prod_pos (fun p hp => gN wE (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1)
  have p1:0 < ∏ p ∈ (Finset.Icc w.y w.x1).filter Nat.Prime,(1+1/(p:ℝ)) :=
    Finset.prod_pos (fun p hp => gO wE (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1)
  have FN:=(Real.log_le_log_iff p0 (by norm_num:(0:ℝ)<2)).mp (D6.le.trans (uu.trans y6))
  have FO:=(Real.log_lt_log_iff (by norm_num:(0:ℝ)<2) p1).mp (y7.trans_le (ll.trans D7.ge))
  refine ⟨w.x0,w.x1,w.Q,w.Q1,w.R,cF eT.1 hq,cF eT.1 y5,
    cF eT.1 hr,yq,FH,FJ,?_,?_,xr,FK,FL,FM,pq⟩
  · apply (Rat.cast_le (K:=ℝ)).mp
    push_cast
    exact FN
  · apply (Rat.cast_lt (K:=ℝ)).mp
    push_cast
    exact FO
def coverage (m:ℕ) (ws:List Witness) : Bool :=
  (List.range 3000).all fun y => decide (y<29) || m.testBit y || ws.any (fun w => w.y == y)
def bO (N:ℕ) (ps:List ℕ) (bs:List aJ) (ws:List Witness) : Bool :=
  aT (cm N ps) (fun m => ws.all (eR m N bs aE aF) && coverage m ws)
def dL (N:ℕ) (ps:List ℕ) (bs:List aJ)
    (cq:List (List Witness)) : Bool :=
  aT (cm N ps) (fun m =>
    cq.all (fun pack => pack.all (eR m N bs aE aF)) && coverage m cq.flatten)
lemma nY {N:ℕ} {ps:List ℕ} {bs:List aJ} {cq:List (List Witness)}
    (ok:dL N ps bs cq = true) : bO N ps bs cq.flatten = true:=by
  simpa only [bO,dL,aL,List.all_flatten] using ok
lemma kP {N B y:ℕ} {ps:List ℕ} {bs:List aJ} {ws:List Witness}
    (hN:3000 <= N) (hg:bB N B ps bs = true) (hw:bO N ps bs ws = true)
    (hy:y.Prime) (hl:29 <= y) (hu:y<3000) : fT y:=by
  have hs:aU N B ps = true:=((by simpa only [bB,Bool.and_eq_true] using hg) :
    aU N B ps = true ∧ aT (cm N ps) (fun m => bs.all (bL m N)) = true).1
  simp only [bO,aL,Bool.and_eq_true] at hw
  have a:=(List.all_eq_true.mp hw.2) y (List.mem_range.mpr hu)
  have b:=(cO N B ps hs y (by omega) (by omega)).2 hy
  have any:∃ w ∈ ws,w.y=y:=by simpa [Nat.not_lt.mpr hl,b] using a
  obtain ⟨w,hm,he⟩:=any
  exact he ▸ kO hg ((List.all_eq_true.mp hw.1) w hm)
end A047802Blocks
namespace A047802Blocks
def d4 (N:ℕ) (ps:List ℕ) (bs:List aJ) (ws:List Witness) : Bool :=
  ws.all (al (av ps N) bs aE aF)
lemma gq {N:ℕ} {ps:List ℕ} {ws:List Witness} (hN:3000≤N)
    (bQ:∀ p ∈ ps,0<p) (h:coverage (cm 3000 ps) ws = true) : coverage (cm N ps) ws = true:=by
  simp only [coverage,List.all_eq_true] at h ⊢
  intro x hx
  have y8:=List.mem_range.mp hx
  have e:(cm 3000 ps).testBit x = (cm N ps).testBit x:=by
    apply Bool.eq_iff_iff.mpr
    exact (bt bQ y8).trans (bt bQ (y8.trans_le hN)).symm
  rw [<- e]
  exact h x hx
lemma nZ {N:ℕ} {ps:List ℕ} {bs:List aJ} {ws:List Witness}
    (hN:3000≤N) (bQ:∀ p ∈ ps,0<p)
    (h:d4 N ps bs ws = true) (hc:coverage (cm 3000 ps) ws = true) :
    bO N ps bs ws = true:=by
  simp only [bO,aL,Bool.and_eq_true]
  constructor
  · change ws.all (al (cr (cm N ps) N) bs aE aF) = true
    simpa only [d4,funext (lZ bQ N)] using h
  · exact gq hN bQ hc
end A047802Blocks
namespace A047802Blocks
set_option maxRecDepth 8192 in
private def mF:List Witness:=[
⟨29,936,991,37,41,997,0,298,315⟩,
⟨31,1192,1249,41,43,1259,2,370,387⟩,
⟨37,1510,1579,43,47,1583,4,456,475⟩,
⟨41,1870,1949,53,59,1951,6,546,567⟩,
⟨43,2266,2341,59,61,2347,8,644,667⟩,
⟨47,2706,2791,61,67,2797,10,758,783⟩,
⟨53,3249,3382,67,71,3389,12,833,835⟩,
⟨59,3737,3889,67,71,3907,14,838,840⟩]
set_option maxRecDepth 8192 in
private def mG:List Witness:=[
⟨61,4296,4560,79,83,4561,16,843,846⟩,
⟨67,4938,5241,79,83,5261,18,848,851⟩,
⟨71,5675,5905,89,97,5923,20,853,855⟩,
⟨73,6268,6787,97,101,6791,22,856,860⟩,
⟨79,7204,7647,97,101,7649,24,861,864⟩,
⟨83,8117,8615,107,109,8623,26,865,868⟩,
⟨89,8964,9514,107,109,9521,28,868,871⟩,
⟨97,9900,10509,109,113,10513,30,871,874⟩]
set_option maxRecDepth 8192 in
private def mH:List Witness:=[
⟨101,10935,11606,127,131,11617,32,874,877⟩,
⟨103,12076,12817,127,131,12821,34,877,880⟩,
⟨107,13074,14154,137,139,14159,36,879,883⟩,
⟨109,14438,15323,149,151,15329,38,882,885⟩,
⟨113,15630,16920,151,157,16921,40,884,888⟩,
⟨127,17259,18318,149,151,18329,42,887,890⟩,
⟨131,18318,19830,157,163,19841,44,888,892⟩,
⟨137,19830,21466,157,163,21467,46,890,894⟩]
set_option maxRecDepth 8192 in
private def mI:List Witness:=[
⟨139,21466,23237,173,179,23251,48,892,896⟩,
⟨149,22781,24661,167,173,24671,50,893,897⟩,
⟨151,24661,26697,179,181,26699,52,895,899⟩,
⟨157,26173,28332,181,191,28349,54,896,900⟩,
⟨163,28332,30670,191,193,30671,56,898,902⟩,
⟨167,30068,32549,197,199,32561,58,899,903⟩,
⟨173,31910,34544,211,223,34549,60,900,904⟩,
⟨179,33866,36659,211,223,36671,62,901,905⟩]
set_option maxRecDepth 8192 in
private def mJ:List Witness:=[
⟨181,35940,38904,223,227,38917,64,902,906⟩,
⟨191,38141,41287,223,227,41299,66,903,907⟩,
⟨193,40477,43816,229,233,43853,68,904,908⟩,
⟨197,42113,46499,239,241,46507,70,904,909⟩,
⟨199,44693,49347,251,257,49363,72,905,910⟩,
⟨211,47430,51341,251,257,51343,74,906,910⟩,
⟨223,49347,54485,251,257,54493,76,906,911⟩,
⟨227,52368,57821,257,263,57829,78,907,912⟩]
set_option maxRecDepth 8192 in
private def mK:List Witness:=[
⟨229,54485,60158,263,269,60161,80,907,912⟩,
⟨233,57821,62590,269,271,62591,82,908,912⟩,
⟨239,60158,66422,281,283,66431,84,908,913⟩,
⟨241,62590,69107,293,307,69109,86,908,913⟩,
⟨251,66422,73339,293,307,73351,88,909,914⟩,
⟨257,69107,76303,307,311,76333,90,909,914⟩,
⟨263,71900,79387,307,311,79393,92,909,914⟩,
⟨269,74806,82595,311,313,82601,94,909,914⟩]
set_option maxRecDepth 8192 in
private def mL:List Witness:=[
⟨271,77830,85932,331,337,85933,96,909,914⟩,
⟨277,80975,91194,331,337,91199,98,909,915⟩,
⟨281,84247,94879,347,349,94889,100,909,915⟩,
⟨283,87651,98713,349,353,98717,102,909,915⟩,
⟨293,91194,102702,353,359,102761,104,909,915⟩,
⟨307,94879,106853,349,353,106859,106,909,915⟩,
⟨311,98713,111171,359,367,111187,108,909,915⟩,
⟨313,102702,115663,373,379,115679,110,909,915⟩]
set_option maxRecDepth 8192 in
private def mM:List Witness:=[
⟨317,106853,120337,383,389,120349,112,909,915⟩,
⟨331,111171,122744,373,379,122753,114,909,914⟩,
⟨337,115663,127704,379,383,127709,116,909,914⟩,
⟨347,117977,132865,383,389,132887,118,908,914⟩,
⟨349,122744,138234,397,401,138239,120,908,914⟩,
⟨353,127704,140999,401,409,141023,122,908,913⟩,
⟨359,130259,146697,409,419,146701,124,907,913⟩,
⟨367,135523,152624,419,421,152629,126,907,913⟩]
set_option maxRecDepth 8192 in
private def mN:List Witness:=[
⟨373,140999,158791,431,433,158803,128,907,913⟩,
⟨379,143820,161967,431,433,161969,130,906,912⟩,
⟨383,149631,168512,443,449,168523,132,906,912⟩,
⟨389,152624,171883,443,449,171889,134,905,911⟩,
⟨397,158791,178828,457,461,178831,136,905,911⟩,
⟨401,161967,186054,467,479,186071,138,904,911⟩,
⟨409,168512,189776,467,479,189797,140,904,910⟩,
⟨419,171883,197444,479,487,197453,142,903,910⟩]
set_option maxRecDepth 8192 in
private def mO:List Witness:=[
⟨421,178828,201393,479,487,201401,144,903,909⟩,
⟨431,182405,209530,487,491,209533,146,902,909⟩,
⟨433,189776,213721,499,503,213727,148,902,908⟩,
⟨439,193572,222356,509,521,222361,150,901,908⟩,
⟨443,201393,226804,521,523,226813,152,901,907⟩,
⟨449,205421,231341,521,523,231347,154,900,906⟩,
⟨457,209530,240688,541,547,240701,156,899,906⟩,
⟨461,217996,245502,541,547,245513,158,899,905⟩]
set_option maxRecDepth 8192 in
private def kZ:List Witness:=[
⟨463,222356,250413,541,547,250423,160,898,904⟩,
⟨467,226804,260531,563,569,260539,162,897,904⟩,
⟨479,235968,265742,557,563,265747,164,897,903⟩,
⟨487,240688,276479,569,571,276487,166,896,903⟩,
⟨491,245502,282009,577,587,282011,168,895,902⟩,
⟨499,250413,287650,577,587,287669,170,894,901⟩,
⟨503,260531,293404,587,593,293413,172,894,900⟩,
⟨509,265742,305259,601,607,305267,174,893,900⟩]
set_option maxRecDepth 8192 in
private def k0:List Witness:=[
⟨521,271057,311365,599,601,311371,176,892,899⟩,
⟨523,276479,317593,613,617,317599,178,891,898⟩,
⟨541,287650,323945,599,601,323951,180,891,897⟩,
⟨547,293404,337033,617,619,337039,182,890,897⟩,
⟨557,299273,343774,619,631,343787,184,889,896⟩,
⟨563,305259,350650,631,641,350657,186,888,895⟩,
⟨569,311365,357664,631,641,357667,188,887,894⟩,
⟨571,317593,364818,641,643,364829,190,886,893⟩]
set_option maxRecDepth 8192 in
private def k1:List Witness:=[
⟨577,323945,372115,647,653,372121,192,885,892⟩,
⟨587,330424,387150,661,673,387151,194,884,892⟩,
⟨593,343774,394894,673,677,394897,196,884,891⟩,
⟨599,350650,402792,673,677,402797,198,883,890⟩,
⟨601,357664,410848,691,701,410857,200,882,889⟩,
⟨607,364818,419065,691,701,419087,202,881,888⟩,
⟨613,372115,427447,701,709,427451,204,880,887⟩,
⟨617,379558,435996,709,719,435997,206,879,886⟩]
set_option maxRecDepth 8192 in
private def k3:List Witness:=[
⟨619,387150,444716,719,727,444739,208,878,885⟩,
⟨631,394894,453611,719,727,453617,210,877,884⟩,
⟨641,402792,462684,727,733,462697,212,876,883⟩,
⟨643,410848,471938,739,743,471943,214,875,882⟩,
⟨647,419065,481377,751,757,481379,216,874,881⟩,
⟨653,427447,500826,769,773,500831,218,873,881⟩,
⟨659,435996,510843,787,797,510847,220,872,880⟩,
⟨661,444716,521060,797,809,521063,222,871,879⟩]
set_option maxRecDepth 8192 in
private def k4:List Witness:=[
⟨673,453611,531482,797,809,531497,224,870,878⟩,
⟨677,462684,542112,809,811,542117,226,869,877⟩,
⟨683,471938,552955,811,821,552971,228,868,876⟩,
⟨691,481377,564015,821,823,564017,230,867,875⟩,
⟨701,491005,575296,821,823,575303,232,866,874⟩,
⟨709,500826,575296,821,823,575303,234,865,872⟩,
⟨719,510843,586802,821,823,586811,236,864,871⟩,
⟨727,521060,598539,827,829,598541,238,863,870⟩]
set_option maxRecDepth 8192 in
private def k5:List Witness:=[
⟨733,531482,610510,839,853,610523,240,862,869⟩,
⟨739,531482,622721,853,857,622723,242,860,868⟩,
⟨743,542112,635176,857,859,635197,244,859,867⟩,
⟨751,552955,647880,863,877,647891,246,858,866⟩,
⟨757,564015,660838,877,881,660851,248,857,865⟩,
⟨761,575296,674055,887,907,674057,250,856,864⟩,
⟨769,586802,687537,907,911,687541,252,855,863⟩,
⟨773,598539,701288,911,919,701291,254,854,862⟩]
set_option maxRecDepth 8192 in
private def k6:List Witness:=[
⟨787,610510,715314,911,919,715339,256,853,861⟩,
⟨797,610510,715314,907,911,715339,258,851,859⟩,
⟨809,622721,729621,907,911,729637,260,850,858⟩,
⟨811,635176,744214,919,929,744221,262,849,857⟩,
⟨821,647880,759099,929,937,759103,264,848,856⟩,
⟨823,660838,774282,941,947,774283,266,847,855⟩,
⟨827,674055,789768,967,971,789793,268,846,854⟩,
⟨829,674055,805564,977,983,805573,270,844,853⟩]
set_option maxRecDepth 8192 in
private def k7:List Witness:=[
⟨839,687537,805564,967,971,805573,272,843,851⟩,
⟨853,701288,821676,967,971,821677,274,842,850⟩,
⟨857,715314,838110,983,991,838133,276,841,849⟩,
⟨859,729621,854873,997,1009,854881,278,840,848⟩,
⟨863,729621,871971,1013,1019,871973,280,838,847⟩,
⟨877,744214,871971,997,1009,871973,282,837,845⟩,
⟨881,759099,889411,1013,1019,889429,284,836,844⟩,
⟨883,774282,907200,1031,1033,907211,286,835,843⟩]
set_option maxRecDepth 8192 in
private def k8:List Witness:=[
⟨887,774282,925345,1049,1051,925349,288,833,842⟩,
⟨907,789768,943852,1049,1051,943871,290,832,841⟩,
⟨911,805564,943852,1039,1049,943871,292,831,839⟩,
⟨919,821676,962730,1049,1051,962737,294,830,838⟩,
⟨929,821676,981985,1061,1063,982021,296,828,837⟩,
⟨937,838110,1001625,1069,1087,1001629,298,827,836⟩,
⟨941,854873,1001625,1069,1087,1001629,300,826,834⟩,
⟨947,871971,1021658,1087,1091,1021661,302,825,833⟩]
set_option maxRecDepth 8192 in
private def k9:List Witness:=[
⟨953,871971,1042092,1097,1103,1042099,304,823,832⟩,
⟨967,889411,1062934,1103,1109,1062947,306,822,831⟩,
⟨971,907200,1062934,1097,1103,1062947,308,821,829⟩,
⟨977,925345,1084193,1117,1123,1084217,310,820,828⟩,
⟨983,925345,1105877,1129,1151,1105879,312,818,827⟩,
⟨991,943852,1127995,1151,1153,1128031,314,817,826⟩,
⟨997,962730,1127995,1151,1153,1128031,316,816,824⟩,
⟨1009,962730,1150555,1151,1153,1150561,318,814,823⟩]
set_option maxRecDepth 8192 in
private def la:List Witness:=[
⟨1013,981985,1173567,1163,1171,1173581,320,813,822⟩,
⟨1019,1001625,1173567,1153,1163,1173581,322,812,820⟩,
⟨1021,1001625,1197039,1181,1187,1197041,324,810,819⟩,
⟨1031,1021658,1220980,1187,1193,1220981,326,809,818⟩,
⟨1033,1042092,1220980,1187,1193,1220981,328,808,816⟩,
⟨1039,1042092,1245400,1201,1213,1245401,330,806,815⟩,
⟨1049,1062934,1270309,1213,1217,1270319,332,805,814⟩,
⟨1051,1084193,1295716,1237,1249,1295717,334,804,813⟩]
set_option maxRecDepth 8192 in
private def lb:List Witness:=[
⟨1061,1084193,1295716,1223,1229,1295717,336,802,811⟩,
⟨1063,1105877,1321631,1249,1259,1321633,338,801,810⟩,
⟨1069,1127995,1348064,1277,1279,1348073,340,800,809⟩,
⟨1087,1127995,1348064,1249,1259,1348073,342,798,807⟩,
⟨1091,1150555,1375026,1277,1279,1375037,344,797,806⟩,
⟨1093,1173567,1402527,1289,1291,1402529,346,796,805⟩,
⟨1097,1173567,1402527,1279,1283,1402529,348,794,803⟩,
⟨1103,1197039,1430578,1297,1301,1430587,350,793,802⟩]
set_option maxRecDepth 8192 in
private def ld:List Witness:=[
⟨1109,1220980,1459190,1319,1321,1459207,352,792,801⟩,
⟨1117,1220980,1459190,1307,1319,1459207,354,790,799⟩,
⟨1123,1245400,1488374,1327,1361,1488379,356,789,798⟩,
⟨1129,1245400,1518142,1361,1367,1518149,358,787,797⟩,
⟨1151,1270309,1518142,1319,1321,1518149,360,786,795⟩,
⟨1153,1295716,1548505,1361,1367,1548517,362,785,794⟩,
⟨1163,1295716,1548505,1361,1367,1548517,364,783,792⟩,
⟨1171,1321631,1579476,1361,1367,1579511,366,782,791⟩]
set_option maxRecDepth 8192 in
private def lf:List Witness:=[
⟨1181,1321631,1611066,1367,1373,1611079,368,780,790⟩,
⟨1187,1348064,1611066,1361,1367,1611079,370,779,788⟩,
⟨1193,1375026,1643288,1381,1399,1643293,372,778,787⟩,
⟨1201,1375026,1676154,1399,1409,1676167,374,776,786⟩,
⟨1213,1402527,1676154,1399,1409,1676167,376,775,784⟩,
⟨1217,1402527,1709678,1409,1423,1709689,378,773,783⟩,
⟨1223,1430578,1709678,1399,1409,1709689,380,772,781⟩,
⟨1229,1459190,1743872,1423,1427,1743881,382,771,780⟩]
set_option maxRecDepth 8192 in
private def lg:List Witness:=[
⟨1231,1459190,1778750,1447,1451,1778753,384,769,779⟩,
⟨1237,1488374,1778750,1439,1447,1778753,386,768,777⟩,
⟨1249,1488374,1814326,1453,1459,1814339,388,766,776⟩,
⟨1259,1518142,1814326,1447,1451,1814339,390,765,774⟩,
⟨1277,1518142,1850613,1451,1453,1850633,392,763,773⟩,
⟨1279,1548505,1850613,1447,1451,1850633,394,762,771⟩,
⟨1283,1579476,1887626,1481,1483,1887637,396,761,770⟩,
⟨1289,1579476,1925379,1499,1511,1925381,398,759,769⟩]
set_option maxRecDepth 8192 in
private def lh:List Witness:=[
⟨1291,1611066,1925379,1493,1499,1925381,400,758,767⟩,
⟨1297,1611066,1963887,1523,1531,1963889,402,756,766⟩,
⟨1301,1643288,1963887,1511,1523,1963889,404,755,764⟩,
⟨1303,1643288,2003165,1543,1549,2003191,406,753,763⟩,
⟨1307,1676154,2003165,1543,1549,2003191,408,752,761⟩,
⟨1319,1676154,2043229,1553,1559,2043257,410,750,760⟩,
⟨1321,1709678,2084094,1579,1583,2084101,412,749,759⟩,
⟨1327,1743872,2084094,1571,1579,2084101,414,748,757⟩]
set_option maxRecDepth 8192 in
private def lj:List Witness:=[
⟨1361,1743872,2125776,1567,1571,2125793,416,746,756⟩,
⟨1367,1778750,2125776,1559,1567,2125793,418,745,754⟩,
⟨1373,1778750,2168292,1583,1597,2168293,420,743,753⟩,
⟨1381,1814326,2168292,1571,1579,2168293,422,742,751⟩,
⟨1399,1814326,2211658,1583,1597,2211667,424,740,750⟩,
⟨1409,1850613,2211658,1571,1579,2211667,426,739,748⟩,
⟨1423,1850613,2255892,1597,1601,2255899,428,737,747⟩,
⟨1427,1887626,2255892,1583,1597,2255899,430,736,745⟩]
set_option maxRecDepth 8192 in
private def lk:List Witness:=[
⟨1429,1887626,2301010,1613,1619,2301011,432,734,744⟩,
⟨1433,1925379,2301010,1607,1609,2301011,434,733,742⟩,
⟨1439,1925379,2347031,1637,1657,2347043,436,731,741⟩,
⟨1447,1963887,2393972,1657,1663,2393987,438,730,740⟩,
⟨1451,1963887,2393972,1657,1663,2393987,440,728,738⟩,
⟨1453,2003165,2441852,1693,1697,2441867,442,727,737⟩,
⟨1459,2003165,2441852,1693,1697,2441867,444,725,735⟩,
⟨1471,2043229,2490690,1697,1699,2490701,446,724,734⟩]
set_option maxRecDepth 8192 in
private def ln:List Witness:=[
⟨1481,2043229,2490690,1693,1697,2490701,448,722,732⟩,
⟨1483,2084094,2540504,1721,1723,2540513,450,721,731⟩,
⟨1487,2084094,2540504,1709,1721,2540513,452,719,729⟩,
⟨1489,2125776,2591315,1741,1747,2591333,454,718,728⟩,
⟨1493,2125776,2591315,1741,1747,2591333,456,716,726⟩,
⟨1499,2168292,2643142,1777,1783,2643161,458,715,725⟩,
⟨1511,2168292,2643142,1753,1759,2643161,460,713,723⟩,
⟨1523,2211658,2696005,1777,1783,2696009,462,712,722⟩]
set_option maxRecDepth 8192 in
private def lq:List Witness:=[
⟨1531,2211658,2696005,1777,1783,2696009,464,710,720⟩,
⟨1543,2255892,2749926,1783,1787,2749991,466,709,719⟩,
⟨1549,2255892,2749926,1777,1783,2749991,468,707,717⟩,
⟨1553,2301010,2804925,1811,1823,2804927,470,706,716⟩,
⟨1559,2301010,2804925,1801,1811,2804927,472,704,714⟩,
⟨1567,2347031,2861024,1831,1847,2861041,474,703,713⟩,
⟨1571,2347031,2861024,1823,1831,2861041,476,701,711⟩,
⟨1579,2347031,2918245,1861,1867,2918249,478,699,710⟩]
set_option maxRecDepth 8192 in
private def lr:List Witness:=[
⟨1583,2393972,2918245,1847,1861,2918249,480,698,708⟩,
⟨1597,2393972,2918245,1831,1847,2918249,482,696,706⟩,
⟨1601,2441852,2976610,1861,1867,2976619,484,695,705⟩,
⟨1607,2441852,2976610,1861,1867,2976619,486,693,703⟩,
⟨1609,2490690,3036143,1889,1901,3036151,488,692,702⟩,
⟨1613,2490690,3036143,1889,1901,3036151,490,690,700⟩,
⟨1619,2540504,3096866,1913,1931,3096889,492,689,699⟩,
⟨1621,2540504,3096866,1913,1931,3096889,494,687,697⟩]
set_option maxRecDepth 8192 in
private def lu:List Witness:=[
⟨1627,2591315,3158804,1949,1951,3158819,496,686,696⟩,
⟨1637,2591315,3158804,1931,1933,3158819,498,684,694⟩,
⟨1657,2643142,3221981,1949,1951,3221983,500,683,693⟩,
⟨1663,2643142,3221981,1949,1951,3221983,502,681,691⟩,
⟨1667,2643142,3286421,1973,1979,3286427,504,679,690⟩,
⟨1669,2696005,3286421,1973,1979,3286427,506,678,688⟩,
⟨1693,2696005,3352150,1987,1993,3352169,508,676,687⟩,
⟨1697,2749926,3352150,1979,1987,3352169,510,675,685⟩]
set_option maxRecDepth 8192 in
private def lx:List Witness:=[
⟨1699,2749926,3352150,1979,1987,3352169,512,673,683⟩,
⟨1709,2804925,3419194,2003,2011,3419197,514,672,682⟩,
⟨1721,2804925,3419194,1987,1993,3419197,516,670,680⟩,
⟨1723,2804925,3487578,2027,2029,3487597,518,668,679⟩,
⟨1733,2861024,3487578,2017,2027,3487597,520,667,677⟩,
⟨1741,2861024,3557330,2053,2063,3557339,522,665,676⟩,
⟨1747,2918245,3557330,2039,2053,3557339,524,664,674⟩,
⟨1753,2918245,3628477,2081,2083,3628481,526,662,673⟩]
set_option maxRecDepth 8192 in
private def ly:List Witness:=[
⟨1759,2976610,3628477,2063,2069,3628481,528,661,671⟩,
⟨1777,2976610,3628477,2053,2063,3628481,530,659,669⟩,
⟨1783,2976610,3701047,2081,2083,3701063,532,657,668⟩,
⟨1787,3036143,3701047,2081,2083,3701063,534,656,666⟩,
⟨1789,3036143,3775068,2111,2113,3775081,536,654,665⟩,
⟨1801,3096866,3775068,2099,2111,3775081,538,653,663⟩,
⟨1811,3096866,3850570,2129,2131,3850571,540,651,662⟩,
⟨1823,3158804,3850570,2113,2129,3850571,542,650,660⟩]
set_option maxRecDepth 8192 in
private def lz:List Witness:=[
⟨1831,3158804,3850570,2111,2113,3850571,544,648,658⟩,
⟨1847,3158804,3927582,2129,2131,3927593,546,646,657⟩,
⟨1861,3221981,3927582,2111,2113,3927593,548,645,655⟩,
⟨1867,3221981,4006134,2153,2161,4006141,550,643,654⟩,
⟨1871,3286421,4006134,2143,2153,4006141,552,642,652⟩,
⟨1873,3286421,4086257,2203,2207,4086287,554,640,651⟩,
⟨1877,3286421,4086257,2179,2203,4086287,556,638,649⟩,
⟨1879,3352150,4086257,2179,2203,4086287,558,637,647⟩]
set_option maxRecDepth 8192 in
private def lA:List Witness:=[
⟨1889,3352150,4167983,2207,2213,4168001,560,635,646⟩,
⟨1901,3419194,4167983,2203,2207,4168001,562,634,644⟩,
⟨1907,3419194,4251343,2237,2239,4251347,564,632,643⟩,
⟨1913,3419194,4251343,2237,2239,4251347,566,630,641⟩,
⟨1931,3487578,4251343,2203,2207,4251347,568,629,639⟩,
⟨1933,3487578,4336370,2251,2267,4336379,570,627,638⟩,
⟨1949,3557330,4336370,2237,2239,4336379,572,626,636⟩,
⟨1951,3557330,4423098,2269,2273,4423117,574,624,635⟩]
set_option maxRecDepth 8192 in
private def lB:List Witness:=[
⟨1973,3557330,4423098,2243,2251,4423117,576,622,633⟩,
⟨1979,3628477,4423098,2237,2239,4423117,578,621,631⟩,
⟨1987,3628477,4511560,2273,2281,4511581,580,619,630⟩,
⟨1993,3628477,4511560,2267,2269,4511581,582,617,628⟩,
⟨1997,3701047,4601792,2309,2311,4601809,584,616,627⟩,
⟨1999,3701047,4601792,2309,2311,4601809,586,614,625⟩,
⟨2003,3775068,4601792,2309,2311,4601809,588,613,623⟩,
⟨2011,3775068,4693828,2339,2341,4693831,590,611,622⟩]
set_option maxRecDepth 8192 in
private def lC:List Witness:=[
⟨2017,3775068,4693828,2333,2339,4693831,592,609,620⟩,
⟨2027,3850570,4787705,2371,2377,4787719,594,608,619⟩,
⟨2029,3850570,4787705,2371,2377,4787719,596,606,617⟩,
⟨2039,3850570,4787705,2351,2357,4787719,598,604,615⟩,
⟨2053,3927582,4883460,2381,2383,4883503,600,603,614⟩,
⟨2063,3927582,4883460,2371,2377,4883503,602,601,612⟩,
⟨2069,4006134,4981130,2411,2417,4981157,604,600,611⟩,
⟨2081,4006134,4981130,2399,2411,4981157,606,598,609⟩]
set_option maxRecDepth 8192 in
private def lD:List Witness:=[
⟨2083,4006134,4981130,2393,2399,4981157,608,596,607⟩,
⟨2087,4086257,5080753,2437,2441,5080793,610,595,606⟩,
⟨2089,4086257,5080753,2437,2441,5080793,612,593,604⟩,
⟨2099,4086257,5080753,2423,2437,5080793,614,591,602⟩,
⟨2111,4167983,5182369,2459,2467,5182379,616,590,601⟩,
⟨2113,4167983,5182369,2459,2467,5182379,618,588,599⟩,
⟨2129,4251343,5286017,2503,2521,5286019,620,587,598⟩,
⟨2131,4251343,5286017,2503,2521,5286019,622,585,596⟩]
set_option maxRecDepth 8192 in
private def lE : List Witness:=[
⟨2137,4251343,5286017,2477,2503,5286019,624,583,594⟩,
⟨2141,4336370,5391738,2521,2531,5391761,626,582,593⟩,
⟨2143,4336370,5391738,2521,2531,5391761,628,580,591⟩,
⟨2153,4336370,5391738,2521,2531,5391761,630,578,589⟩,
⟨2161,4423098,5499573,2549,2551,5499581,632,577,588⟩,
⟨2179,4423098,5499573,2531,2539,5499581,634,575,586⟩,
⟨2203,4423098,5499573,2503,2521,5499581,636,573,584⟩,
⟨2207,4511560,5609565,2543,2549,5609587,638,572,583⟩]
set_option maxRecDepth 8192 in
private def lF:List Witness:=[
⟨2213,4511560,5609565,2539,2543,5609587,640,570,581⟩,
⟨2221,4511560,5721757,2579,2591,5721767,642,568,580⟩,
⟨2237,4601792,5721757,2579,2591,5721767,644,567,578⟩,
⟨2239,4601792,5721757,2557,2579,5721767,646,565,576⟩,
⟨2243,4601792,5836193,2609,2617,5836217,648,563,575⟩,
⟨2251,4693828,5836193,2593,2609,5836217,650,562,573⟩,
⟨2267,4693828,5836193,2579,2591,5836217,652,560,571⟩,
⟨2269,4693828,5952917,2633,2647,5952949,654,558,570⟩]
set_option maxRecDepth 8192 in
private def lG:List Witness:=[
⟨2273,4787705,5952917,2621,2633,5952949,656,557,568⟩,
⟨2281,4787705,5952917,2617,2621,5952949,658,555,566⟩,
⟨2287,4787705,6071976,2657,2659,6071983,660,553,565⟩,
⟨2293,4883460,6071976,2657,2659,6071983,662,552,563⟩,
⟨2297,4883460,6071976,2647,2657,6071983,664,550,561⟩,
⟨2309,4883460,6193416,2683,2687,6193427,666,548,560⟩,
⟨2311,4981130,6193416,2683,2687,6193427,668,547,558⟩,
⟨2333,4981130,6193416,2657,2659,6193427,670,545,556⟩]
set_option maxRecDepth 8192 in
private def lH:List Witness:=[
⟨2339,4981130,6317285,2707,2711,6317293,672,543,555⟩,
⟨2341,5080753,6317285,2699,2707,6317293,674,542,553⟩,
⟨2347,5080753,6317285,2693,2699,6317293,676,540,551⟩,
⟨2351,5080753,6443631,2741,2749,6443639,678,538,550⟩,
⟨2357,5182369,6443631,2741,2749,6443639,680,537,548⟩,
⟨2371,5182369,6443631,2719,2729,6443639,682,535,546⟩,
⟨2377,5182369,6572504,2767,2777,6572513,684,533,545⟩,
⟨2381,5286017,6572504,2767,2777,6572513,686,532,543⟩]
set_option maxRecDepth 8192 in
private def lI:List Witness:=[
⟨2383,5286017,6572504,2767,2777,6572513,688,530,541⟩,
⟨2389,5286017,6703955,2819,2833,6703973,690,528,540⟩,
⟨2393,5391738,6703955,2803,2819,6703973,692,527,538⟩,
⟨2399,5391738,6703955,2797,2801,6703973,694,525,536⟩,
⟨2411,5391738,6838035,2837,2843,6838037,696,523,535⟩,
⟨2417,5499573,6838035,2833,2837,6838037,698,522,533⟩,
⟨2423,5499573,6838035,2833,2837,6838037,700,520,531⟩,
⟨2437,5499573,6974796,2879,2887,6974809,702,518,530⟩]
set_option maxRecDepth 8192 in
private def lJ:List Witness:=[
⟨2441,5609565,6974796,2861,2879,6974809,704,517,528⟩,
⟨2447,5609565,6974796,2851,2857,6974809,706,515,526⟩,
⟨2459,5609565,7114292,2897,2903,7114297,708,513,525⟩,
⟨2467,5721757,7114292,2887,2897,7114297,710,512,523⟩,
⟨2473,5721757,7114292,2879,2887,7114297,712,510,521⟩,
⟨2477,5721757,7256578,2939,2953,7256581,714,508,520⟩,
⟨2503,5836193,7256578,2903,2909,7256581,716,507,518⟩,
⟨2521,5836193,7256578,2879,2887,7256581,718,505,516⟩]
set_option maxRecDepth 8192 in
private def lK:List Witness:=[
⟨2531,5836193,7401710,2927,2939,7401721,720,503,515⟩,
⟨2539,5952917,7401710,2917,2927,7401721,722,502,513⟩,
⟨2543,5952917,7401710,2917,2927,7401721,724,500,511⟩,
⟨2549,5952917,7549745,2963,2969,7549753,726,498,510⟩,
⟨2551,5952917,7549745,2963,2969,7549753,728,496,508⟩,
⟨2557,6071976,7549745,2953,2957,7549753,730,495,506⟩,
⟨2579,6071976,7700740,2999,3001,7700753,732,493,505⟩,
⟨2591,6071976,7700740,2999,3001,7700753,734,491,503⟩]
set_option maxRecDepth 8192 in
private def lL:List Witness:=[
⟨2593,6193416,7700740,2971,2999,7700753,736,490,501⟩,
⟨2609,6193416,7854755,3011,3019,7854757,738,488,500⟩,
⟨2617,6193416,7854755,3011,3019,7854757,740,486,498⟩,
⟨2621,6317285,7854755,2999,3001,7854757,742,485,496⟩,
⟨2633,6317285,8011851,3049,3061,8011891,744,483,495⟩,
⟨2647,6317285,8011851,3037,3041,8011891,746,481,493⟩,
⟨2657,6317285,8011851,3019,3023,8011891,748,479,491⟩,
⟨2659,6443631,8011851,3019,3023,8011891,750,478,489⟩]
set_option maxRecDepth 8192 in
private def lM:List Witness:=[
⟨2663,6443631,8172089,3079,3083,8172091,752,476,488⟩,
⟨2671,6443631,8172089,3061,3067,8172091,754,474,486⟩,
⟨2677,6572504,8172089,3061,3067,8172091,756,473,484⟩,
⟨2683,6572504,8335531,3109,3119,8335543,758,471,483⟩,
⟨2687,6572504,8335531,3109,3119,8335543,760,469,481⟩,
⟨2689,6703955,8335531,3109,3119,8335543,762,468,479⟩,
⟨2693,6703955,8502242,3163,3167,8502251,764,466,478⟩,
⟨2699,6703955,8502242,3163,3167,8502251,766,464,476⟩]
set_option maxRecDepth 8192 in
private def lN:List Witness:=[
⟨2707,6703955,8502242,3163,3167,8502251,768,462,474⟩,
⟨2711,6838035,8502242,3137,3163,8502251,770,461,472⟩,
⟨2713,6838035,8672287,3203,3209,8672297,772,459,471⟩,
⟨2719,6838035,8672287,3191,3203,8672297,774,457,469⟩,
⟨2729,6974796,8672287,3181,3187,8672297,776,456,467⟩,
⟨2731,6974796,8845733,3251,3253,8845789,778,454,466⟩,
⟨2741,6974796,8845733,3229,3251,8845789,780,452,464⟩,
⟨2749,6974796,8845733,3221,3229,8845789,782,450,462⟩]
set_option maxRecDepth 8192 in
private def lO:List Witness:=[
⟨2753,7114292,9022648,3299,3301,9022679,784,449,461⟩,
⟨2767,7114292,9022648,3271,3299,9022679,786,447,459⟩,
⟨2777,7114292,9022648,3251,3253,9022679,788,445,457⟩,
⟨2789,7256578,9022648,3251,3253,9022679,790,444,455⟩,
⟨2791,7256578,9203101,3299,3301,9203111,792,442,454⟩,
⟨2797,7256578,9203101,3299,3301,9203111,794,440,452⟩,
⟨2801,7256578,9203101,3299,3301,9203111,796,438,450⟩,
⟨2803,7401710,9387164,3359,3361,9387199,798,437,449⟩]
set_option maxRecDepth 8192 in
private def lP:List Witness:=[
⟨2819,7401710,9387164,3331,3343,9387199,800,435,447⟩,
⟨2833,7401710,9387164,3319,3323,9387199,802,433,445⟩,
⟨2837,7549745,9387164,3313,3319,9387199,804,432,443⟩,
⟨2843,7549745,9574908,3371,3373,9574909,806,430,442⟩,
⟨2851,7549745,9574908,3359,3361,9574909,808,428,440⟩,
⟨2857,7549745,9574908,3359,3361,9574909,810,426,438⟩,
⟨2861,7700740,9766407,3433,3449,9766423,812,425,437⟩,
⟨2879,7700740,9766407,3407,3413,9766423,814,423,435⟩]
set_option maxRecDepth 8192 in
private def lQ:List Witness:=[
⟨2887,7700740,9766407,3389,3391,9766423,816,421,433⟩,
⟨2897,7700740,9766407,3373,3389,9766423,818,419,431⟩,
⟨2903,7854755,9961736,3433,3449,9961739,820,418,430⟩,
⟨2909,7854755,9961736,3433,3449,9961739,822,416,428⟩,
⟨2917,7854755,9961736,3433,3449,9961739,824,414,426⟩,
⟨2927,8011851,10160971,3491,3499,10160981,826,413,425⟩,
⟨2939,8011851,10160971,3461,3463,10160981,828,411,423⟩,
⟨2953,8011851,10160971,3449,3457,10160981,830,409,421⟩]
set_option maxRecDepth 8192 in
private def lR:List Witness:=[
⟨2957,8011851,10160971,3449,3457,10160981,832,407,419⟩,
⟨2963,8172089,10364191,3499,3511,10364197,834,406,418⟩,
⟨2969,8172089,10364191,3491,3499,10364197,836,404,416⟩,
⟨2971,8172089,10364191,3491,3499,10364197,838,402,414⟩,
⟨2999,8172089,10571475,3527,3529,10571497,840,400,413⟩]
def ew:List (List Witness):=[mF,mG,mH,mI,mJ,mK,mL,mM,mN,mO,kZ,k0,k1,k3,k4,k5,k6,k7,k8,k9,la,lb,ld,lf,lg,lh,lj,lk,ln,lq,lr,lu,lx,ly,lz,lA,lB,lC,lD,lE,lF,lG,lH,lI,lJ,lK,lL,lM,lN,lO,lP,lQ,lR]
def dc:List Witness:=ew.flatten
def ao:ℕ:=10571498
def d5:ℕ:=3251
def ag:List ℕ:=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251]
set_option maxRecDepth 8192 in
private def jU:ak:=⟨29,129,[
⟨29,1,0,1,42422802564198784041427,40984461145730778888805⟩,
⟨30,1,0,0,0,0⟩,
⟨31,1,0,1,39640463431302711955683,38381821131651586405715⟩,
⟨32,5,0,0,0,0⟩,
⟨37,1,0,1,33123327326966321656727,32239932461487322875561⟩,
⟨38,3,0,0,0,0⟩,
⟨41,1,0,1,29851536914241378476978,29132152293421518930676⟩,
⟨42,1,0,0,0,0⟩,
⟨43,1,0,1,28446625867558832718495,27792622162339378198467⟩,
⟨44,3,0,0,0,0⟩,
⟨47,1,0,1,25999406773553821062146,25452009970171636890848⟩,
⟨48,5,0,0,0,0⟩,
⟨53,1,0,1,23027854717126080688488,22597402222062188093760⟩,
⟨54,5,0,0,0,0⟩,
⟨59,1,0,1,20665901859739549070745,20318559285991229948870⟩,
⟨60,1,0,0,0,0⟩,
⟨61,1,0,1,19982699909024920246300,19657763522277791662147⟩,
⟨62,5,0,0,0,0⟩,
⟨67,1,0,1,18179678218191421561917,17910339725462189482984⟩,
⟨68,3,0,0,0,0⟩,
⟨71,1,0,1,17148171483585278715706,16908329042640950845108⟩,
⟨72,1,0,0,0,0⟩,
⟨73,1,0,1,16675103264042683417692,16448224062923638234325⟩,
⟨74,5,0,0,0,0⟩,
⟨79,1,0,1,15400537179071157967456,15206814589182282215151⟩,
⟨80,3,0,0,0,0⟩,
⟨83,1,0,1,14653825716409367471442,14478326577012151460672⟩,
⟨84,5,0,0,0,0⟩,
⟨89,1,0,1,13660324096642183788297,13507691583389168243010⟩,
⟨90,7,0,0,0,0⟩,
⟨97,1,0,1,12527840810440006977290,12399347870996660869750⟩,
⟨98,3,0,0,0,0⟩,
⟨101,1,0,1,12029211882102956942275,11910695552454130670967⟩,
⟨102,1,0,0,0,0⟩,
⟨103,1,0,1,11794491792128717512180,11680533568015053060993⟩,
⟨104,3,0,0,0,0⟩,
⟨107,1,0,1,11351499548397703911783,11245902673664484182028⟩,
⟨108,1,0,0,0,0⟩,
⟨109,1,0,1,11142252326825611647655,11040495176846369708600⟩,
⟨110,3,0,0,0,0⟩,
⟨113,1,0,1,10746078041905492889320,10651397709820082835525⟩,
⟨114,13,1,0,0,0⟩,
⟨127,1,0,1,9556775614837687149302,9481819740453713811864⟩,
⟨128,3,0,0,0,0⟩,
⟨131,1,0,1,9263844714539757098531,9193396544617159652417⟩,
⟨132,5,0,0,0,0⟩,
⟨137,1,0,1,8856639022838872253432,8792226532767709148967⟩,
⟨138,1,0,0,0,0⟩,
⟨139,1,0,1,8728744199168716082699,8666172018330512309515⟩,
⟨140,9,1,0,0,0⟩,
⟨149,1,0,1,8140945374142678404981,8086490482594333330565⟩,
⟨150,1,0,0,0,0⟩,
⟨151,1,0,1,8032759252130828001362,7979737352619483144128⟩,
⟨152,5,0,0,0,0⟩,
⟨157,1,0,1,7724791903728743869379,7675745275342414098076⟩]⟩
set_option maxRecDepth 8192 in
private def jV:ak:=⟨158,155,[
⟨158,5,0,0,0,0⟩,
⟨163,1,0,1,7439566983303487577261,7394064760003062298832⟩,
⟨164,3,0,0,0,0⟩,
⟨167,1,0,1,7260837559616823144101,7217489017395328316572⟩,
⟨168,5,0,0,0,0⟩,
⟨173,1,0,1,7008285247926155371129,6967891448713795839801⟩,
⟨174,5,0,0,0,0⟩,
⟨179,1,0,1,6772711380866300593638,6734980202522867649373⟩,
⟨180,1,0,0,0,0⟩,
⟨181,1,0,1,6697667101403696039749,6660765167070932585851⟩,
⟨182,9,1,0,0,0⟩,
⟨191,1,0,1,6346081867105185395016,6312942907395468440954⟩,
⟨192,1,0,0,0,0⟩,
⟨193,1,0,1,6280148250900866340966,6247692559539140636324⟩,
⟨194,3,0,0,0,0⟩,
⟨197,1,0,1,6152307525395531645711,6121156467774610463151⟩,
⟨198,1,0,0,0,0⟩,
⟨199,1,0,1,6090319276715644335761,6059791232380879095899⟩,
⟨200,11,1,0,0,0⟩,
⟨211,1,0,1,5743126333601382113394,5715971970562659353610⟩,
⟨212,11,1,0,0,0⟩,
⟨223,1,0,1,5433383616146097422809,5409073093615649733381⟩,
⟨224,3,0,0,0,0⟩,
⟨227,1,0,1,5337429507070036095011,5313968202750046740515⟩,
⟨228,1,0,0,0,0⟩,
⟨229,1,0,1,5290712250002503574717,5267658964476025695787⟩,
⟨230,3,0,0,0,0⟩,
⟨233,1,0,1,5199688960450439052849,5177420417026899784161⟩,
⟨234,5,0,0,0,0⟩,
⟨239,1,0,1,5068878787058347955129,5047714304610793992443⟩,
⟨240,1,0,0,0,0⟩,
⟨241,1,0,1,5026725826939199712759,5005911167636258211836⟩,
⟨242,9,1,0,0,0⟩,
⟨251,1,0,1,4826057585194597856387,4806868438764966163906⟩,
⟨252,5,0,0,0,0⟩,
⟨257,1,0,1,4713167059881247789124,4694863452386183967539⟩,
⟨258,5,0,0,0,0⟩,
⟨263,1,0,1,4605437263465216781085,4587959281151942871333⟩,
⟨264,5,0,0,0,0⟩,
⟨269,1,0,1,4502522223637911280036,4485815238202019189357⟩,
⟨270,1,0,0,0,0⟩,
⟨271,1,0,1,4469231779884286061401,4452770483737972952194⟩,
⟨272,5,0,0,0,0⟩,
⟨277,1,0,1,4372250044674068783388,4356494154494647299311⟩,
⟨278,3,0,0,0,0⟩,
⟨281,1,0,1,4309900534893899177960,4294590021160693491763⟩,
⟨282,1,0,0,0,0⟩,
⟨283,1,0,1,4279387900785828708368,4264293026744857337614⟩,
⟨284,9,1,0,0,0⟩,
⟨293,1,0,1,4133083750879606347047,4119001666514378082302⟩,
⟨294,13,1,0,0,0⟩,
⟨307,1,0,1,3944296548182485679634,3931469544891972083671⟩,
⟨308,3,0,0,0,0⟩,
⟨311,1,0,1,3893484265911444861228,3880985097486701416739⟩,
⟨312,1,0,0,0,0⟩]⟩
set_option maxRecDepth 8192 in
private def jW:ak:=⟨313,167,[
⟨313,1,0,1,3868565923945322065081,3856225979783421804298⟩,
⟨314,3,0,0,0,0⟩,
⟨317,1,0,1,3819674013655576049471,3807643524399346671518⟩,
⟨318,13,1,0,0,0⟩,
⟨331,1,0,1,3657872138949597123121,3646837817094338868158⟩,
⟨332,5,0,0,0,0⟩,
⟨337,1,0,1,3592649953418704505340,3582005049069149478174⟩,
⟨338,9,1,0,0,0⟩,
⟨347,1,0,1,3488965826009279512080,3478925622704516327722⟩,
⟨348,1,0,0,0,0⟩,
⟨349,1,0,1,3468943039049861438669,3459017580454688020134⟩,
⟨350,3,0,0,0,0⟩,
⟨353,1,0,1,3429579093305712169978,3419877300734409912447⟩,
⟨354,5,0,0,0,0⟩,
⟨359,1,0,1,3372180204960677288045,3362799997562190361328⟩,
⟨360,7,0,0,0,0⟩,
⟨367,1,0,1,3298571813455198047092,3289596096748722122609⟩,
⟨368,5,0,0,0,0⟩,
⟨373,1,0,1,3245440391045053681055,3236751115881303379995⟩,
⟨374,5,0,0,0,0⟩,
⟨379,1,0,1,3193993455291832123819,3185577125498915001378⟩,
⟨380,3,0,0,0,0⟩,
⟨383,1,0,1,3160592178293115968601,3152350729102352472353⟩,
⟨384,5,0,0,0,0⟩,
⟨389,1,0,1,3111779889555669977916,3103790715454216249750⟩,
⟨390,7,0,0,0,0⟩,
⟨397,1,0,1,3048994856063779285715,3041324420651865050046⟩,
⟨398,3,0,0,0,0⟩,
⟨401,1,0,1,3018542940556567585891,3011024768538330544363⟩,
⟨402,7,0,0,0,0⟩,
⟨409,1,0,1,2959428208894480369824,2952201270789810492675⟩,
⟨410,9,1,0,0,0⟩,
⟨419,1,0,1,2888713010338157327668,2881826917967618978794⟩,
⟨420,1,0,0,0,0⟩,
⟨421,1,0,1,2874973577569160554715,2868152756032221558678⟩,
⟨422,9,1,0,0,0⟩,
⟨431,1,0,1,2808191319874253460633,2801683338793143382353⟩,
⟨432,1,0,0,0,0⟩,
⟨433,1,0,1,2795205452462549851758,2788757452613932495875⟩,
⟨434,5,0,0,0,0⟩,
⟨439,1,0,1,2756958594189760443231,2750685645439537495334⟩,
⟨440,3,0,0,0,0⟩,
⟨443,1,0,1,2732036913271633044446,2725876734622536389022⟩,
⟨444,5,0,0,0,0⟩,
⟨449,1,0,1,2695487893976959220759,2689491252998305358596⟩,
⟨450,7,0,0,0,0⟩,
⟨457,1,0,1,2648250390029769921019,2642461859972733653698⟩,
⟨458,3,0,0,0,0⟩,
⟨461,1,0,1,2625247111154486083270,2619558597248218877285⟩,
⟨462,1,0,0,0,0⟩,
⟨463,1,0,1,2613894682349817939804,2608255207242156033053⟩,
⟨464,3,0,0,0,0⟩,
⟨467,1,0,1,2591481848970458737816,2585938568056441046345⟩,
⟨468,11,1,0,0,0⟩,
⟨479,1,0,1,2526491660641145355588,2521222643969648636856⟩]⟩
set_option maxRecDepth 8192 in
private def jX:ak:=⟨480,179,[
⟨480,7,0,0,0,0⟩,
⟨487,1,0,1,2484946033432636123491,2479848704657455523153⟩,
⟨488,3,0,0,0,0⟩,
⟨491,1,0,1,2464681423753253380674,2459666809051457248026⟩,
⟨492,7,0,0,0,0⟩,
⟨499,1,0,1,2425127833538460872550,2420272719514126567830⟩,
⟨500,3,0,0,0,0⟩,
⟨503,1,0,1,2405823320577929485868,2401045118187036678038⟩,
⟨504,5,0,0,0,0⟩,
⟨509,1,0,1,2377436006353184504051,2372769789406651939596⟩,
⟨510,11,1,0,0,0⟩,
⟨521,1,0,1,2322624767478717704998,2318171025978772057640⟩,
⟨522,1,0,0,0,0⟩,
⟨523,1,0,1,2313734332308821451296,2309314588773445884596⟩,
⟨524,17,2,0,0,0⟩,
⟨541,1,0,1,2236681155341812303574,2232550624542473757826⟩,
⟨542,5,0,0,0,0⟩,
⟨547,1,0,1,2212124715337014540141,2208084302649488101284⟩,
⟨548,9,1,0,0,0⟩,
⟨557,1,0,1,2172374025009501712277,2168477387895653697479⟩,
⟨558,5,0,0,0,0⟩,
⟨563,1,0,1,2149202023137770641174,2145387998022922850589⟩,
⟨564,5,0,0,0,0⟩,
⟨569,1,0,1,2126519140421472384845,2122785127718824624295⟩,
⟨570,1,0,0,0,0⟩,
⟨571,1,0,1,2119064205342472602971,2115356304576722406647⟩,
⟨572,5,0,0,0,0⟩,
⟨577,1,0,1,2097009753232245432126,2093378565696136213252⟩,
⟨578,9,1,0,0,0⟩,
⟨587,1,0,1,2061255093759259714624,2057746572755118367678⟩,
⟨588,5,0,0,0,0⟩,
⟨593,1,0,1,2040381614494831764120,2036943733145656539766⟩,
⟨594,5,0,0,0,0⟩,
⟨599,1,0,1,2019926651400452786836,2016557297624146979778⟩,
⟨600,1,0,0,0,0⟩,
⟨601,1,0,1,2013199165683365377246,2009852199608801800062⟩,
⟨602,5,0,0,0,0⟩,
⟨607,1,0,1,1993282924142653663161,1990001798504700540054⟩,
⟨608,5,0,0,0,0⟩,
⟨613,1,0,1,1973756878617188126141,1970539669565297553493⟩,
⟨614,3,0,0,0,0⟩,
⟨617,1,0,1,1960950664524976308366,1957775034529283440508⟩,
⟨618,1,0,0,0,0⟩,
⟨619,1,0,1,1954609673351939496402,1951454531264967286624⟩,
⟨620,11,1,0,0,0⟩,
⟨631,1,0,1,1917408521869955757952,1914372244239162988063⟩,
⟨632,9,1,0,0,0⟩,
⟨641,1,0,1,1887472389051443151235,1884530108218901266385⟩,
⟨642,1,0,0,0,0⟩,
⟨643,1,0,1,1881596986242755338354,1878672980424339698853⟩,
⟨644,3,0,0,0,0⟩,
⟨647,1,0,1,1869955236891574995599,1867067273986819826776⟩,
⟨648,5,0,0,0,0⟩,
⟨653,1,0,1,1852760239445119908396,1849925104077004161998⟩,
⟨654,5,0,0,0,0⟩]⟩
set_option maxRecDepth 8192 in
private def jY:ak:=⟨659,195,[
⟨659,1,0,1,1835878590653822277937,1833094846461727161203⟩,
⟨660,1,0,0,0,0⟩,
⟨661,1,0,1,1830319531477171026239,1827552607472426096882⟩,
⟨662,11,1,0,0,0⟩,
⟨673,1,0,1,1797659542562036639127,1794990410856667866213⟩,
⟨674,3,0,0,0,0⟩,
⟨677,1,0,1,1787030361783461449591,1784392677634177456213⟩,
⟨678,5,0,0,0,0⟩,
⟨683,1,0,1,1771320199110729257927,1768728654368222010422⟩,
⟨684,7,0,0,0,0⟩,
⟨691,1,0,1,1750798017249213078897,1748266132031670014713⟩,
⟨692,9,1,0,0,0⟩,
⟨701,1,0,1,1725804460986326563794,1723344296986462814413⟩,
⟨702,7,0,0,0,0⟩,
⟨709,1,0,1,1706317601003077504388,1703912642347201599386⟩,
⟨710,9,1,0,0,0⟩,
⟨719,1,0,1,1682569262022305104964,1680230735539885256364⟩,
⟨720,7,0,0,0,0⟩,
⟨727,1,0,1,1664041308312260201358,1661753965586910499646⟩,
⟨728,5,0,0,0,0⟩,
⟨733,1,0,1,1650410931569574031532,1648160881885624015559⟩,
⟨734,5,0,0,0,0⟩,
⟨739,1,0,1,1637002037015793489588,1634788375709149686689⟩,
⟨740,3,0,0,0,0⟩,
⟨743,1,0,1,1628183168149842757459,1625993277552159836944⟩,
⟨744,7,0,0,0,0⟩,
⟨751,1,0,1,1610827446337423928272,1608683962741904162095⟩,
⟨752,5,0,0,0,0⟩,
⟨757,1,0,1,1598051547455770669295,1595941907836061454523⟩,
⟨758,3,0,0,0,0⟩,
⟨761,1,0,1,1589646277190494775950,1587558756856445248155⟩,
⟨762,7,0,0,0,0⟩,
⟨769,1,0,1,1573098230573422751423,1571053917807157643666⟩,
⟨770,3,0,0,0,0⟩,
⟨773,1,0,1,1564952735836522186249,1562929525530043229448⟩,
⟨774,13,1,0,0,0⟩,
⟨787,1,0,1,1537095972634602275804,1535144104207946913462⟩,
⟨788,9,1,0,0,0⟩,
⟨797,1,0,1,1517797838560366137939,1515894643279423142283⟩,
⟨798,11,1,0,0,0⟩,
⟨809,1,0,1,1495270221069185898298,1493423067762685759075⟩,
⟨810,1,0,0,0,0⟩,
⟨811,1,0,1,1491580472516667642603,1489742418480622145987⟩,
⟨812,9,1,0,0,0⟩,
⟨821,1,0,1,1473401546933975383491,1471607996220606007442⟩,
⟨822,1,0,0,0,0⟩,
⟨823,1,0,1,1469818806726390372699,1468033962563454886049⟩,
⟨824,3,0,0,0,0⟩,
⟨827,1,0,1,1462705344336978742077,1460937724155022814592⟩,
⟨828,1,0,0,0,0⟩,
⟨829,1,0,1,1459174371011875636296,1457415269475201295246⟩,
⟨830,9,1,0,0,0⟩,
⟨839,1,0,1,1441772168042300350575,1440054749925318628220⟩,
⟨840,13,1,0,0,0⟩,
⟨853,1,0,1,1418094965672552089535,1416433459767089441053⟩]⟩
set_option maxRecDepth 8192 in
private def jZ:ak:=⟨854,185,[
⟨854,3,0,0,0,0⟩,
⟨857,1,0,1,1411472220600238930217,1409826188482786425459⟩,
⟨858,1,0,0,0,0⟩,
⟨859,1,0,1,1408183991036682652221,1406545614877379331145⟩,
⟨860,3,0,0,0,0⟩,
⟨863,1,0,1,1401653281205888821802,1400030057587254560551⟩,
⟨864,13,1,0,0,0⟩,
⟨877,1,0,1,1379265203363868303241,1377693390825892139989⟩,
⟨878,3,0,0,0,0⟩,
⟨881,1,0,1,1372999374854841714721,1371441802909844776065⟩,
⟨882,1,0,0,0,0⟩,
⟨883,1,0,1,1369887760874072883781,1368337236761411487728⟩,
⟨884,3,0,0,0,0⟩,
⟨887,1,0,1,1363706652912188155037,1362170081710348233985⟩,
⟨888,19,2,0,0,0⟩,
⟨907,1,0,1,1333619351585751284611,1332149798283685119002⟩,
⟨908,3,0,0,0,0⟩,
⟨911,1,0,1,1327760506466400908394,1326303829809281611495⟩,
⟨912,7,0,0,0,0⟩,
⟨919,1,0,1,1316195905312989805575,1314764479358762997176⟩,
⟨920,9,1,0,0,0⟩,
⟨929,1,0,1,1302020394692096228499,1300619619387096330544⟩,
⟨930,7,0,0,0,0⟩,
⟨937,1,0,1,1290897954600800539964,1289520996521308212083⟩,
⟨938,3,0,0,0,0⟩,
⟨941,1,0,1,1285407691130928644967,1284042414516011932896⟩,
⟨942,5,0,0,0,0⟩,
⟨947,1,0,1,1277259304880331592594,1275911273701306466899⟩,
⟨948,5,0,0,0,0⟩,
⟨953,1,0,1,1269213575492855539587,1267882465048926913822⟩,
⟨954,13,1,0,0,0⟩,
⟨967,1,0,1,1250828688529012750269,1249535842109005719500⟩,
⟨968,3,0,0,0,0⟩,
⟨971,1,0,1,1245673288589497697829,1244391071905323924529⟩,
⟨972,5,0,0,0,0⟩,
⟨977,1,0,1,1238019380712461564691,1236752864500934365926⟩,
⟨978,5,0,0,0,0⟩,
⟨983,1,0,1,1230458955704085158874,1229207853347372089153⟩,
⟨984,7,0,0,0,0⟩,
⟨991,1,0,1,1220520870570642870485,1219289886125259082059⟩,
⟨992,5,0,0,0,0⟩,
⟨997,1,0,1,1213172023148408648100,1211955810390052224450⟩,
⟨998,11,1,0,0,0⟩,
⟨1009,1,0,1,1198736657082209738857,1197549201061183183125⟩,
⟨1010,3,0,0,0,0⟩,
⟨1013,1,0,1,1194000906554385300927,1192822809760715718547⟩,
⟨1014,5,0,0,0,0⟩,
⟨1019,1,0,1,1186967026737246136549,1185802762669405803048⟩,
⟨1020,1,0,0,0,0⟩,
⟨1021,1,0,1,1184640780354329025094,1183481073090830799647⟩,
⟨1022,9,1,0,0,0⟩,
⟨1031,1,0,1,1173144992220500533778,1172007672612091078922⟩,
⟨1032,1,0,0,0,0⟩,
⟨1033,1,0,1,1170872556044602457318,1169739636123138850831⟩,
⟨1034,5,0,0,0,0⟩]⟩
set_option maxRecDepth 8192 in
private def j0:ak:=⟨1039,193,[
⟨1039,1,0,1,1164107764109032612256,1162987891147273464908⟩,
⟨1040,9,1,0,0,0⟩,
⟨1049,1,0,1,1153005160947919948949,1151906537474362173962⟩,
⟨1050,1,0,0,0,0⟩,
⟨1051,1,0,1,1150810005621409213842,1149715559421525444331⟩,
⟨1052,9,1,0,0,0⟩,
⟨1061,1,0,1,1139958424508961925745,1138884511561996219183⟩,
⟨1062,1,0,0,0,0⟩,
⟨1063,1,0,1,1137812620098672887202,1136742744416638646356⟩,
⟨1064,5,0,0,0,0⟩,
⟨1069,1,0,1,1131423404637738846500,1130365505086945214483⟩,
⟨1070,17,2,0,0,0⟩,
⟨1087,1,0,1,1112679157805687451256,1111656004412875522590⟩,
⟨1088,3,0,0,0,0⟩,
⟨1091,1,0,1,1108597803146223706639,1107582138502793271306⟩,
⟨1092,1,0,0,0,0⟩,
⟨1093,1,0,1,1106568333200060986400,1105556382136953553741⟩,
⟨1094,3,0,0,0,0⟩,
⟨1097,1,0,1,1102531603653775982385,1101527018910012996881⟩,
⟨1098,5,0,0,0,0⟩,
⟨1103,1,0,1,1096531430836125205635,1095537745669849696923⟩,
⟨1104,5,0,0,0,0⟩,
⟨1109,1,0,1,1090596212541289960583,1089613250522122492053⟩,
⟨1110,7,0,0,0,0⟩,
⟨1117,1,0,1,1082781818568122716647,1081812886162626718334⟩,
⟨1118,5,0,0,0,0⟩,
⟨1123,1,0,1,1076994119883878343905,1076035513509020672764⟩,
⟨1124,5,0,0,0,0⟩,
⟨1129,1,0,1,1071267965194244601729,1070319520656655617868⟩,
⟨1130,21,2,0,0,0⟩,
⟨1151,1,0,1,1050783047131890923187,1049870512890233642278⟩,
⟨1152,1,0,0,0,0⟩,
⟨1153,1,0,1,1048959562222395989545,1048050191009849442581⟩,
⟨1154,9,1,0,0,0⟩,
⟨1163,1,0,1,1039936253042610326047,1039042452972880264875⟩,
⟨1164,7,0,0,0,0⟩,
⟨1171,1,0,1,1032828614392567706974,1031946985079828852809⟩,
⟨1172,9,1,0,0,0⟩,
⟨1181,1,0,1,1024079535710293779250,1023212773409802274822⟩,
⟨1182,5,0,0,0,0⟩,
⟨1187,1,0,1,1018900877519352155948,1018042855626304383819⟩,
⟨1188,5,0,0,0,0⟩,
⟨1193,1,0,1,1013774331621300882529,1012924918592153352136⟩,
⟨1194,7,0,0,0,0⟩,
⟨1201,1,0,1,1007018650160230719353,1006180515523134657892⟩,
⟨1202,11,1,0,0,0⟩,
⟨1213,1,0,1,997052278878814104724,996230645263839558436⟩,
⟨1214,3,0,0,0,0⟩,
⟨1217,1,0,1,993773849314146923548,992957607867660319201⟩,
⟨1218,5,0,0,0,0⟩,
⟨1223,1,0,1,988896431103532532846,988088178924333785074⟩,
⟨1224,5,0,0,0,0⟩,
⟨1229,1,0,1,984066655569572930759,983266275932232252106⟩,
⟨1230,1,0,0,0,0⟩,
⟨1231,1,0,1,982467197196589419791,981669416193577481016⟩]⟩
set_option maxRecDepth 8192 in
private def j1:ak:=⟨1232,219,[
⟨1232,5,0,0,0,0⟩,
⟨1237,1,0,1,977699866968259346439,976909806383680149963⟩,
⟨1238,11,1,0,0,0⟩,
⟨1249,1,0,1,968302670601282014205,967527718401193186943⟩,
⟨1250,9,1,0,0,0⟩,
⟨1259,1,0,1,960608568313602244203,959845877825885898393⟩,
⟨1260,17,2,0,0,0⟩,
⟨1277,1,0,1,947062970185221170237,946321629232625648015⟩,
⟨1278,1,0,0,0,0⟩,
⟨1279,1,0,1,945581447984474505278,944842423721647740184⟩,
⟨1280,3,0,0,0,0⟩,
⟨1283,1,0,1,942632265781124017205,941897842437777249181⟩,
⟨1284,5,0,0,0,0⟩,
⟨1289,1,0,1,938242825219396221717,937515223110596080119⟩,
⟨1290,1,0,0,0,0⟩,
⟨1291,1,0,1,936788748630185103760,936063399158816916850⟩,
⟨1292,5,0,0,0,0⟩,
⟨1297,1,0,1,932453435826184735318,931734781854566672054⟩,
⟨1298,3,0,0,0,0⟩,
⟨1301,1,0,1,929585451119209942249,928871209442207800077⟩,
⟨1302,1,0,0,0,0⟩,
⟨1303,1,0,1,928158064489631508068,927446013737373721559⟩,
⟨1304,3,0,0,0,0⟩,
⟨1307,1,0,1,925316401557355650518,924608702519648511481⟩,
⟨1308,11,1,0,0,0⟩,
⟨1319,1,0,1,916894863530725159957,916199982931002001246⟩,
⟨1320,1,0,0,0,0⟩,
⟨1321,1,0,1,915506154782167785926,914813376695003240313⟩,
⟨1322,5,0,0,0,0⟩,
⟨1327,1,0,1,911365154065871789968,910678626577893339017⟩,
⟨1328,33,3,0,0,0⟩,
⟨1361,1,0,1,888589396576626667497,887936741801378723883⟩,
⟨1362,5,0,0,0,0⟩,
⟨1367,1,0,1,884687796242655181522,884040858125566828901⟩,
⟨1368,5,0,0,0,0⟩,
⟨1373,1,0,1,880820308265877549434,880179012025533903086⟩,
⟨1374,7,0,0,0,0⟩,
⟨1381,1,0,1,875715952536672319144,875082064712540759752⟩,
⟨1382,17,2,0,0,0⟩,
⟨1399,1,0,1,864444670092856881312,863826988961253524642⟩,
⟨1400,9,1,0,0,0⟩,
⟨1409,1,0,1,858307327224733446524,857698382634981693692⟩,
⟨1410,13,1,0,0,0⟩,
⟨1423,1,0,1,849860013638939903232,849262992154174068909⟩,
⟨1424,3,0,0,0,0⟩,
⟨1427,1,0,1,847476949963247617938,846883270790356479071⟩,
⟨1428,1,0,0,0,0⟩,
⟨1429,1,0,1,846290422809968910517,845698404277714210703⟩,
⟨1430,3,0,0,0,0⟩,
⟨1433,1,0,1,843927307999102970074,843338589912970686856⟩,
⟨1434,5,0,0,0,0⟩,
⟨1439,1,0,1,840407277233246500596,839823458306638755769⟩,
⟨1440,7,0,0,0,0⟩,
⟨1447,1,0,1,835759327869337145643,835181946595159181347⟩,
⟨1448,3,0,0,0,0⟩]⟩
set_option maxRecDepth 8192 in
private def j2:ak:=⟨1451,171,[
⟨1451,1,0,1,833454579453848828650,832880377149054728000⟩,
⟨1452,1,0,0,0,0⟩,
⟨1453,1,0,1,832306965484360981660,831734342827899219698⟩,
⟨1454,5,0,0,0,0⟩,
⟨1459,1,0,1,828883007866960213007,828315085240894605036⟩,
⟨1460,11,1,0,0,0⟩,
⟨1471,1,0,1,822118916153801132380,821560221638371436572⟩,
⟨1472,9,1,0,0,0⟩,
⟨1481,1,0,1,816565934195821941373,816014759038060757055⟩,
⟨1482,1,0,0,0,0⟩,
⟨1483,1,0,1,815464327455639201188,814914637944865762412⟩,
⟨1484,3,0,0,0,0⟩,
⟨1487,1,0,1,813270006866212952156,812723270685946884789⟩,
⟨1488,1,0,0,0,0⟩,
⟨1489,1,0,1,812177269119375138322,811632000686913010228⟩,
⟨1490,3,0,0,0,0⟩,
⟨1493,1,0,1,810000579457818114157,809458228845162243523⟩,
⟨1494,5,0,0,0,0⟩,
⟨1499,1,0,1,806757333653217946549,806219316051702215186⟩,
⟨1500,11,1,0,0,0⟩,
⟨1511,1,0,1,800348138874103303442,799818632954632715489⟩,
⟨1512,11,1,0,0,0⟩,
⟨1523,1,0,1,794039975747810343716,793518781108634904439⟩,
⟨1524,7,0,0,0,0⟩,
⟨1531,1,0,1,789889488809460129167,789373726782064766697⟩,
⟨1532,11,1,0,0,0⟩,
⟨1543,1,0,1,783744481008952679407,783236710010665872435⟩,
⟨1544,5,0,0,0,0⟩,
⟨1549,1,0,1,780707692366045259746,780203847418269910580⟩,
⟨1550,3,0,0,0,0⟩,
⟨1553,1,0,1,778696207029051029057,778194954205862684503⟩,
⟨1554,5,0,0,0,0⟩,
⟨1559,1,0,1,775698338845934479854,775200936863234085330⟩,
⟨1560,7,0,0,0,0⟩,
⟨1567,1,0,1,771736904352909732746,771244568176375146701⟩,
⟨1568,3,0,0,0,0⟩,
⟨1571,1,0,1,769771321528158298314,769281489282854930838⟩,
⟨1572,7,0,0,0,0⟩,
⟨1579,1,0,1,765870041208112092204,765385159858071995637⟩,
⟨1580,3,0,0,0,0⟩,
⟨1583,1,0,1,763934192633722446351,763451758630926773192⟩,
⟨1584,13,1,0,0,0⟩,
⟨1597,1,0,1,757235113774144516052,756761101152396021775⟩,
⟨1598,3,0,0,0,0⟩,
⟨1601,1,0,1,755342617271540997958,754870970274119358679⟩,
⟨1602,5,0,0,0,0⟩,
⟨1607,1,0,1,752521542888191621580,752053411260546522643⟩,
⟨1608,1,0,0,0,0⟩,
⟨1609,1,0,1,751585861705233294823,751118893137308029749⟩,
⟨1610,3,0,0,0,0⟩,
⟨1613,1,0,1,749721462548790939706,749256807134746744744⟩,
⟨1614,5,0,0,0,0⟩,
⟨1619,1,0,1,746942142769965808931,746480924992719950144⟩,
⟨1620,1,0,0,0,0⟩,
⟨1621,1,0,1,746020276444503627211,745560196072164015392⟩]⟩
set_option maxRecDepth 8192 in
private def j3:ak:=⟨1622,245,[
⟨1622,5,0,0,0,0⟩,
⟨1627,1,0,1,743268280169566766004,742811586881116793305⟩,
⟨1628,9,1,0,0,0⟩,
⟨1637,1,0,1,738726463325282307202,738275332632606934980⟩,
⟨1638,19,2,0,0,0⟩,
⟨1657,1,0,1,729807338562604511379,729367032449271124916⟩,
⟨1658,5,0,0,0,0⟩,
⟨1663,1,0,1,727173447256798140674,726736312606322246712⟩,
⟨1664,3,0,0,0,0⟩,
⟨1667,1,0,1,725428056339430162307,724993016999199475749⟩,
⟨1668,1,0,0,0,0⟩,
⟨1669,1,0,1,724558499132602977594,724124501802581015349⟩,
⟨1670,23,2,0,0,0⟩,
⟨1693,1,0,1,714284109177970245239,713862329342895009634⟩,
⟨1694,3,0,0,0,0⟩,
⟨1697,1,0,1,712599973249671160166,712180179426708750921⟩,
⟨1698,1,0,0,0,0⟩,
⟨1699,1,0,1,711760879915032020058,711342073842070194801⟩,
⟨1700,9,1,0,0,0⟩,
⟨1709,1,0,1,707594880964639308273,707180961736016170279⟩,
⟨1710,11,1,0,0,0⟩,
⟨1721,1,0,1,702659606886557414139,702251439795988343772⟩,
⟨1722,1,0,0,0,0⟩,
⟨1723,1,0,1,701843746629512139851,701436526562195562869⟩,
⟨1724,9,1,0,0,0⟩,
⟨1733,1,0,1,697792700247326040948,697390166218505752672⟩,
⟨1734,7,0,0,0,0⟩,
⟨1741,1,0,1,694585379414338915407,694186536223069452210⟩,
⟨1742,5,0,0,0,0⟩,
⟨1747,1,0,1,692199171281162918954,691803063007016683780⟩,
⟨1748,5,0,0,0,0⟩,
⟨1753,1,0,1,689829302377622861861,689435900986245441380⟩,
⟨1754,5,0,0,0,0⟩,
⟨1759,1,0,1,687475605455401818736,687084883294289772782⟩,
⟨1760,17,2,0,0,0⟩,
⟨1777,1,0,1,680509907985632205177,680127061322401139149⟩,
⟨1778,5,0,0,0,0⟩,
⟨1783,1,0,1,678219271428855908637,677838997076753210286⟩,
⟨1784,3,0,0,0,0⟩,
⟨1787,1,0,1,676700728340390901798,676322154486601513239⟩,
⟨1788,1,0,0,0,0⟩,
⟨1789,1,0,1,675944003975147482529,675566276096318198663⟩,
⟨1790,11,1,0,0,0⟩,
⟨1801,1,0,1,671438961783468242687,671066250711431276744⟩,
⟨1802,9,1,0,0,0⟩,
⟨1811,1,0,1,667730378541171303965,667361772185960657648⟩,
⟨1812,11,1,0,0,0⟩,
⟨1823,1,0,1,663333799695689093376,662970030113592518120⟩,
⟨1824,7,0,0,0,0⟩,
⟨1831,1,0,1,660434771745893534144,660074173982000939770⟩,
⟨1832,15,1,0,0,0⟩,
⟨1847,1,0,1,654712076448451276091,654357699123186759152⟩,
⟨1848,13,1,0,0,0⟩,
⟨1861,1,0,1,649785460209114628195,649436394675152455888⟩,
⟨1862,5,0,0,0,0⟩]⟩
set_option maxRecDepth 8192 in
private def gP:ak:=⟨1867,203,[
⟨1867,1,0,1,647696677488476776189,647349851941783594205⟩,
⟨1868,3,0,0,0,0⟩,
⟨1871,1,0,1,646311600325418602339,645966256146370614578⟩,
⟨1872,1,0,0,0,0⟩,
⟨1873,1,0,1,645621280826285173765,645276673774515366199⟩,
⟨1874,3,0,0,0,0⟩,
⟨1877,1,0,1,644245056341516201015,643901916481697112017⟩,
⟨1878,1,0,0,0,0⟩,
⟨1879,1,0,1,643559141955797791194,643216732180683435241⟩,
⟨1880,9,1,0,0,0⟩,
⟨1889,1,0,1,640151362384123533810,639812568315705453907⟩,
⟨1890,11,1,0,0,0⟩,
⟨1901,1,0,1,636109364644474178189,635774834329473492099⟩,
⟨1902,5,0,0,0,0⟩,
⟨1907,1,0,1,634107446803849358078,633775018245077555745⟩,
⟨1908,5,0,0,0,0⟩,
⟨1913,1,0,1,632118090017203436812,631787743469621491918⟩,
⟨1914,17,2,0,0,0⟩,
⟨1931,1,0,1,626224214787189136813,625899998249383977049⟩,
⟨1932,1,0,0,0,0⟩,
⟨1933,1,0,1,625576117252649472108,625252571276363278161⟩,
⟨1934,15,1,0,0,0⟩,
⟨1949,1,0,1,620439233333096361200,620120977749332120617⟩,
⟨1950,1,0,0,0,0⟩,
⟨1951,1,0,1,619803048497897732226,619485445077129309111⟩,
⟨1952,21,2,0,0,0⟩,
⟨1973,1,0,1,612890162488086250478,612579602473532285097⟩,
⟨1974,5,0,0,0,0⟩,
⟨1979,1,0,1,611031511423270797404,610722831687266985844⟩,
⟨1980,7,0,0,0,0⟩,
⟨1987,1,0,1,608570775305345562224,608264576160193921497⟩,
⟨1988,5,0,0,0,0⟩,
⟨1993,1,0,1,606738190710437760722,606433832437970887378⟩,
⟨1994,3,0,0,0,0⟩,
⟨1997,1,0,1,605522586971684186929,605219446740259245003⟩,
⟨1998,1,0,0,0,0⟩,
⟨1999,1,0,1,604916609876610544422,604614075925572591476⟩,
⟨2000,3,0,0,0,0⟩,
⟨2003,1,0,1,603708287010106200271,603406960176024309508⟩,
⟨2004,7,0,0,0,0⟩,
⟨2011,1,0,1,601306065425615634226,601007131252013577774⟩,
⟨2012,5,0,0,0,0⟩,
⟨2017,1,0,1,599516907706473136117,599219749375736602740⟩,
⟨2018,9,1,0,0,0⟩,
⟨2027,1,0,1,596558521661086329790,596264288099629388757⟩,
⟨2028,1,0,0,0,0⟩,
⟨2029,1,0,1,595970344637831646394,595676690846868738037⟩,
⟨2030,9,1,0,0,0⟩,
⟨2039,1,0,1,593046771576268112689,592755991093137690360⟩,
⟨2040,13,1,0,0,0⟩,
⟨2053,1,0,1,589001629002982605844,588714800830453620281⟩,
⟨2054,9,1,0,0,0⟩,
⟨2063,1,0,1,586145863416868215280,585861809195222863642⟩,
⟨2064,5,0,0,0,0⟩,
⟨2069,1,0,1,584445657800386560505,584163248677144408865⟩]⟩
set_option maxRecDepth 8192 in
private def gQ:ak:=⟨2070,217,[
⟨2070,11,1,0,0,0⟩,
⟨2081,1,0,1,581074666132790045231,580795504620183389684⟩,
⟨2082,1,0,0,0,0⟩,
⟨2083,1,0,1,580516611209885216217,580237985515859053865⟩,
⟨2084,3,0,0,0,0⟩,
⟨2087,1,0,1,579403710882148901819,579126152207634969943⟩,
⟨2088,1,0,0,0,0⟩,
⟨2089,1,0,1,578848859330286879518,578571831868486272823⟩,
⟨2090,9,1,0,0,0⟩,
⟨2099,1,0,1,576090465804957378074,575816071669404795888⟩,
⟨2100,11,1,0,0,0⟩,
⟨2111,1,0,1,572814898001559405763,572543614591936010351⟩,
⟨2112,1,0,0,0,0⟩,
⟨2113,1,0,1,572272588018691150339,572001817917259321515⟩,
⟨2114,15,1,0,0,0⟩,
⟨2129,1,0,1,567970797205247301107,567704081629720269108⟩,
⟨2130,1,0,0,0,0⟩,
⟨2131,1,0,1,567437616432592884191,567171401261467654404⟩,
⟨2132,5,0,0,0,0⟩,
⟨2137,1,0,1,565844063508145235458,565579341129593611041⟩,
⟨2138,3,0,0,0,0⟩,
⟨2141,1,0,1,564786658071825279185,564522923923516955271⟩,
⟨2142,1,0,0,0,0⟩,
⟨2143,1,0,1,564259435968125951015,563996193861085527164⟩,
⟨2144,9,1,0,0,0⟩,
⟨2153,1,0,1,561638021536939260246,561377219102889567783⟩,
⟨2154,7,0,0,0,0⟩,
⟨2161,1,0,1,559558362044680958424,559299487012522566477⟩,
⟨2162,17,2,0,0,0⟩,
⟨2179,1,0,1,554934973992355440308,554680358257798282751⟩,
⟨2180,23,2,0,0,0⟩,
⟨2203,1,0,1,548888009254139555839,548638910988607664213⟩,
⟨2204,3,0,0,0,0⟩,
⟨2207,1,0,1,547892970907325851432,547644774762523845492⟩,
⟨2208,5,0,0,0,0⟩,
⟨2213,1,0,1,546407159410140916341,546160307285450966344⟩,
⟨2214,7,0,0,0,0⟩,
⟨2221,1,0,1,544438567911241056366,544193490897375590147⟩,
⟨2222,15,1,0,0,0⟩,
⟨2237,1,0,1,540543635034925087037,540302051279379159036⟩,
⟨2238,1,0,0,0,0⟩,
⟨2239,1,0,1,540060683368164349440,539819531012138869265⟩,
⟨2240,3,0,0,0,0⟩,
⟨2243,1,0,1,539097364391516751278,538857071375137634050⟩,
⟨2244,7,0,0,0,0⟩,
⟨2251,1,0,1,537180999558232282714,536942411498172957063⟩,
⟨2252,15,1,0,0,0⟩,
⟨2267,1,0,1,533388854721357071813,533153622583753854365⟩,
⟨2268,1,0,0,0,0⟩,
⟨2269,1,0,1,532918597836187256682,532683780204513128000⟩,
⟨2270,3,0,0,0,0⟩,
⟨2273,1,0,1,531980567270642178345,531746575370739829417⟩,
⟨2274,7,0,0,0,0⟩,
⟨2281,1,0,1,530114377981103638183,529882024531636813881⟩,
⟨2282,5,0,0,0,0⟩]⟩
set_option maxRecDepth 8192 in
private def gR:ak:=⟨2287,191,[
⟨2287,1,0,1,528723305875519777723,528492169996735207790⟩,
⟨2288,5,0,0,0,0⟩,
⟨2293,1,0,1,527339515281850051035,527109587428353581362⟩,
⟨2294,3,0,0,0,0⟩,
⟨2297,1,0,1,526421005319800981564,526191877562697631156⟩,
⟨2298,11,1,0,0,0⟩,
⟨2309,1,0,1,523684573757350992396,523457821390983970567⟩,
⟨2310,1,0,0,0,0⟩,
⟨2311,1,0,1,523231265304536438488,523004905243264811801⟩,
⟨2312,21,2,0,0,0⟩,
⟨2333,1,0,1,518296179263374282952,518074068187680810161⟩,
⟨2334,5,0,0,0,0⟩,
⟨2339,1,0,1,516966362213778723859,516745389194774950628⟩,
⟨2340,1,0,0,0,0⟩,
⟨2341,1,0,1,516524605001260682003,516304009391307024971⟩,
⟨2342,5,0,0,0,0⟩,
⟨2347,1,0,1,515203851656305226658,514984382490281204928⟩,
⟨2348,3,0,0,0,0⟩,
⟨2351,1,0,1,514327095447478903093,514108372457492447477⟩,
⟨2352,5,0,0,0,0⟩,
⟨2357,1,0,1,513017542014241884414,512799931173350346594⟩,
⟨2358,13,1,0,0,0⟩,
⟨2371,1,0,1,509987697761191282139,509772649178910961587⟩,
⟨2372,5,0,0,0,0⟩,
⟨2377,1,0,1,508700120956234133755,508486156650888754028⟩,
⟨2378,3,0,0,0,0⟩,
⟨2381,1,0,1,507845342319930341678,507632096316467459949⟩,
⟨2382,1,0,0,0,0⟩,
⟨2383,1,0,1,507419029323298688410,507206141115112126970⟩,
⟨2384,5,0,0,0,0⟩,
⟨2389,1,0,1,506144373989408920523,505932553780676182932⟩,
⟨2390,3,0,0,0,0⟩,
⟨2393,1,0,1,505298155575634048358,505087042907875902580⟩,
⟨2394,5,0,0,0,0⟩,
⟨2399,1,0,1,504034120127896262431,503824062143015521574⟩,
⟨2400,11,1,0,0,0⟩,
⟨2411,1,0,1,501524927173961707806,501316954981736709690⟩,
⟨2412,5,0,0,0,0⟩,
⟨2417,1,0,1,500279675922550170554,500072734995893553925⟩,
⟨2418,5,0,0,0,0⟩,
⟨2423,1,0,1,499040593098653637748,498834675785980756090⟩,
⟨2424,13,1,0,0,0⟩,
⟨2437,1,0,1,496173132191576229451,495969573977786304141⟩,
⟨2438,3,0,0,0,0⟩,
⟨2441,1,0,1,495359900237325402455,495157008607552571610⟩,
⟨2442,5,0,0,0,0⟩,
⟨2447,1,0,1,494145038400297982734,493943140524035802340⟩,
⟨2448,11,1,0,0,0⟩,
⟨2459,1,0,1,491733104040031775469,491533171892200476637⟩,
⟨2460,7,0,0,0,0⟩,
⟨2467,1,0,1,490138186164391149375,489939548596170668864⟩,
⟨2468,5,0,0,0,0⟩,
⟨2473,1,0,1,488948770917774302136,488751096050485044303⟩,
⟨2474,3,0,0,0,0⟩,
⟨2477,1,0,1,488159029291744367741,487961992342178469407⟩]⟩
set_option maxRecDepth 8192 in
private def gS:ak:=⟨2478,233,[
⟨2478,25,2,0,0,0⟩,
⟨2503,1,0,1,483087247033546756842,482894282280248396313⟩,
⟨2504,17,2,0,0,0⟩,
⟨2521,1,0,1,479637308261259684902,479447089216708070947⟩,
⟨2522,9,1,0,0,0⟩,
⟨2531,1,0,1,477741883164362278813,477553164264266870539⟩,
⟨2532,7,0,0,0,0⟩,
⟨2539,1,0,1,476236295153993402150,476048763629101077429⟩,
⟨2540,3,0,0,0,0⟩,
⟨2543,1,0,1,475487054159000629844,475300112123847860827⟩,
⟨2544,5,0,0,0,0⟩,
⟨2549,1,0,1,474367602560707428600,474181539562187538750⟩,
⟨2550,1,0,0,0,0⟩,
⟨2551,1,0,1,473995622466828341637,473809851103079962866⟩,
⟨2552,5,0,0,0,0⟩,
⟨2557,1,0,1,472883174273043697326,472698273711430807951⟩,
⟨2558,21,2,0,0,0⟩,
⟨2579,1,0,1,468848491280637593746,468666731829958486373⟩,
⟨2580,11,1,0,0,0⟩,
⟨2591,1,0,1,466676639500894445520,466496559759013463277⟩,
⟨2592,1,0,0,0,0⟩,
⟨2593,1,0,1,466316618940757230821,466136816885427504496⟩,
⟨2594,15,1,0,0,0⟩,
⟨2609,1,0,1,463456329085909420774,463278725583157369911⟩,
⟨2610,7,0,0,0,0⟩,
⟨2617,1,0,1,462039302247351070220,461862782929876690808⟩,
⟨2618,3,0,0,0,0⟩,
⟨2621,1,0,1,461334033308644881493,461158052364719994693⟩,
⟨2622,11,1,0,0,0⟩,
⟨2633,1,0,1,459231086097572273726,459056705578439670079⟩,
⟨2634,13,1,0,0,0⟩,
⟨2647,1,0,1,456801750991294828268,456629210193615804067⟩,
⟨2648,9,1,0,0,0⟩,
⟨2657,1,0,1,455082188552747592092,454910944075120323368⟩,
⟨2658,1,0,0,0,0⟩,
⟨2659,1,0,1,454739828425391258075,454568841458238451168⟩,
⟨2660,3,0,0,0,0⟩,
⟨2663,1,0,1,454056651202292991300,453886177516589379866⟩,
⟨2664,7,0,0,0,0⟩,
⟨2671,1,0,1,452696436525402046975,452526982493173300108⟩,
⟨2672,5,0,0,0,0⟩,
⟨2677,1,0,1,451681611686090659072,451512916402359996831⟩,
⟨2678,5,0,0,0,0⟩,
⟨2683,1,0,1,450671326603907240103,450503384983994305447⟩,
⟨2684,3,0,0,0,0⟩,
⟨2687,1,0,1,450000310282271069709,449832868302487552493⟩,
⟨2688,1,0,0,0,0⟩,
⟨2689,1,0,1,449665550884344784458,449498357888900605540⟩,
⟨2690,3,0,0,0,0⟩,
⟨2693,1,0,1,448997524052434207222,448830827362488374410⟩,
⟨2694,5,0,0,0,0⟩,
⟨2699,1,0,1,447999197127830656757,447833240762809042863⟩,
⟨2700,7,0,0,0,0⟩,
⟨2707,1,0,1,446674979999181476653,446510003086842932664⟩,
⟨2708,3,0,0,0,0⟩]⟩
set_option maxRecDepth 8192 in
private def gT:ak:=⟨2711,207,[
⟨2711,1,0,1,446015802740166901275,445851312305775347289⟩,
⟨2712,1,0,0,0,0⟩,
⟨2713,1,0,1,445686943154657513273,445522695152724643873⟩,
⟨2714,5,0,0,0,0⟩,
⟨2719,1,0,1,444703267701539200226,444539743789891812008⟩,
⟨2720,9,1,0,0,0⟩,
⟨2729,1,0,1,443073422447093403476,442911094756175344984⟩,
⟨2730,1,0,0,0,0⟩,
⟨2731,1,0,1,442748885964870077687,442586795942590431779⟩,
⟨2732,9,1,0,0,0⟩,
⟨2741,1,0,1,441133308895692262976,440972399423257536506⟩,
⟨2742,7,0,0,0,0⟩,
⟨2749,1,0,1,439849311606574682584,439689337312591953465⟩,
⟨2750,3,0,0,0,0⟩,
⟨2753,1,0,1,439210111866280893149,439050602107238581620⟩,
⟨2754,13,1,0,0,0⟩,
⟨2767,1,0,1,436987468923800977955,436829569202596032386⟩,
⟨2768,9,1,0,0,0⟩,
⟨2777,1,0,1,435413590017305406469,435256825445054888200⟩,
⟨2778,11,1,0,0,0⟩,
⟨2789,1,0,1,433539835958692305364,433384417480382113748⟩,
⟨2790,1,0,0,0,0⟩,
⟨2791,1,0,1,433229110393208493880,433073914577460385746⟩,
⟨2792,5,0,0,0,0⟩,
⟨2797,1,0,1,432299600392201510032,432145069700655371280⟩,
⟨2798,3,0,0,0,0⟩,
⟨2801,1,0,1,431682139782188250692,431528050134160081169⟩,
⟨2802,1,0,0,0,0⟩,
⟨2803,1,0,1,431374070451985923946,431220200617992307987⟩,
⟨2804,15,1,0,0,0⟩,
⟨2819,1,0,1,428925255382817506104,428773127252164187588⟩,
⟨2820,13,1,0,0,0⟩,
⟨2833,1,0,1,426805236424154506987,426654608139246906944⟩,
⟨2834,3,0,0,0,0⟩,
⟨2837,1,0,1,426203360527420317643,426053156696811852208⟩,
⟨2838,5,0,0,0,0⟩,
⟨2843,1,0,1,425303722808521630361,425154152303307327063⟩,
⟨2844,7,0,0,0,0⟩,
⟨2851,1,0,1,424110097180611857423,423961364897295933965⟩,
⟨2852,5,0,0,0,0⟩,
⟨2857,1,0,1,423219265521198152086,423071157288770758431⟩,
⟨2858,3,0,0,0,0⟩,
⟨2861,1,0,1,422627453916027460592,422479759538071871597⟩,
⟨2862,17,2,0,0,0⟩,
⟨2879,1,0,1,419984655818410874533,419838802488227881236⟩,
⟨2880,7,0,0,0,0⟩,
⟨2887,1,0,1,418820658827643532892,418675612709132307219⟩,
⟨2888,9,1,0,0,0⟩,
⟨2897,1,0,1,417374704513256584816,417230658020486830262⟩,
⟨2898,5,0,0,0,0⟩,
⟨2903,1,0,1,416511914409320742689,416368462739733985312⟩,
⟨2904,5,0,0,0,0⟩,
⟨2909,1,0,1,415652684037739667671,415509823514549183665⟩,
⟨2910,7,0,0,0,0⟩,
⟨2917,1,0,1,414512542931089173221,414370464935871039786⟩]⟩
set_option maxRecDepth 8192 in
private def gU:ak:=⟨2918,3605,[
⟨2918,9,1,0,0,0⟩,
⟨2927,1,0,1,413096132368944983307,412955023525083722407⟩,
⟨2928,11,1,0,0,0⟩,
⟨2939,1,0,1,411409164975953525163,411269206080592806958⟩,
⟨2940,13,1,0,0,0⟩,
⟨2953,1,0,1,409458367881949501726,409319732914721982968⟩,
⟨2954,3,0,0,0,0⟩,
⟨2957,1,0,1,408904390712060008243,408766130560410007617⟩,
⟨2958,5,0,0,0,0⟩,
⟨2963,1,0,1,408076229905001455518,407938529133059301537⟩,
⟨2964,5,0,0,0,0⟩,
⟨2969,1,0,1,407251416893114611659,407114272112986030200⟩,
⟨2970,1,0,0,0,0⟩,
⟨2971,1,0,1,406977219670702266457,406840259473039849143⟩,
⟨2972,27,2,0,0,0⟩,
⟨2999,1,0,1,403176865372549311047,403042450679152904139⟩,
⟨3000,61,3,7,2821297154754070328980,2765064797448597136675⟩,
⟨3061,62,3,8,3160074054226968156208,3097327987054788209688⟩,
⟨3123,63,3,5,1935829991909242631060,1897544858801854931655⟩,
⟨3186,64,3,7,2656562802322596904324,2604240899857851070509⟩,
⟨3250,66,4,9,3348309728388665662092,3281656600517074503642⟩,
⟨3316,67,4,10,3646285111685638337390,3574060098802370152160⟩,
⟨3383,68,4,6,2144436059281422091302,2102175037953221915034⟩,
⟨3451,70,4,9,3153262556929832872560,3090564536198848314723⟩,
⟨3521,71,4,11,3777356655354147940228,3702682472970629027880⟩,
⟨3592,72,4,9,3029467477885060113729,2969928331947148498632⟩,
⟨3664,74,4,10,3299920368830164998490,3234584152044505705520⟩,
⟨3738,75,4,8,2587667321635604564424,2536762390128627385216⟩,
⟨3813,77,4,10,3170952987660784231530,3108177982450094171740⟩,
⟨3890,78,4,10,3108177982450094171750,3047072025241831046250⟩,
⟨3968,80,4,8,2437657620193464837008,2389476616705024674448⟩,
⟨4048,81,4,10,2986845770881280843070,2928244702737701298960⟩,
⟨4129,83,4,9,2635420232463931169073,2583481521465332179290⟩,
⟨4212,85,4,13,3731695531005479814543,3657869364817146051573⟩,
⟨4297,86,4,8,2250996532195166800976,2206824095580112259664⟩,
⟨4383,88,4,10,2758530119475140324590,2704229559681260411660⟩,
⟨4471,90,4,10,2704229559681260411670,2650862459069203928410⟩,
⟨4561,92,4,12,3181034950883044714104,3118132163616556228752⟩,
⟨4653,94,4,10,2598443469680463523970,2546983722924927023850⟩,
⟨4747,95,4,11,2801682095217419726246,2746707438405052935560⟩,
⟨4842,97,4,10,2497006762186411759610,2447961574861543579340⟩,
⟨4939,99,4,14,3427146204806161011090,3359793852145811398878⟩,
⟨5038,101,4,11,2639838026685994670558,2587950580467230378741⟩,
⟨5139,103,4,12,2823218815055160413184,2767740127707560269032⟩,
⟨5242,105,4,9,2075805095780670201783,2035038325680506834595⟩,
⟨5347,107,4,15,3391730542800844724340,3325183340062453227870⟩,
⟨5454,110,4,13,2881825561387459464167,2824846894455356580823⟩,
⟨5564,112,4,13,2824846894455356580836,2769101523328143923907⟩,
⟨5676,114,4,12,2556093713841363622080,2505762133421396408760⟩,
⟨5790,116,4,18,3758643200132094613158,3684813276616753671648⟩,
⟨5906,119,4,8,1637694789607446076296,1605345933956814850976⟩,
⟨6025,121,4,16,3210691867913629701968,3147475902125786521264⟩,
⟨6146,123,4,13,2557324170477201548540,2507144562227026701057⟩,
⟨6269,126,4,19,3664288206331808255410,3592085482757077175557⟩,
⟨6395,128,4,10,1890571306714251145040,1853470022204178938240⟩]⟩
set_option maxRecDepth 8192 in
private def gV:ak:=⟨6523,12919,[
⟨6523,131,5,14,2594858031085850513550,2543768168101726030780⟩,
⟨6654,134,5,16,2907163620687686892336,2849769893012454307312⟩,
⟨6788,136,5,17,3027880511325732701536,2968403115357447944811⟩,
⟨6924,139,5,17,2968403115357447944828,2909980738801380804374⟩,
⟨7063,142,5,12,2054104050918621744276,2013617858097960353892⟩,
⟨7205,145,5,17,2852625298972110501364,2796345188809503627236⟩,
⟨7350,148,5,13,2138381614971973362017,2096170147154214724034⟩,
⟨7498,150,5,21,3386121006941423784999,3319704772550689204983⟩,
⟨7648,153,5,17,2687380053969605546908,2634669439342999745760⟩,
⟨7801,157,5,18,2789649994598470319058,2734610717147469818220⟩,
⟨7958,160,5,16,2430765081908862060656,2382853481773473373952⟩,
⟨8118,163,5,17,2531781824384315459841,2481944201247086198502⟩,
⟨8281,166,5,18,2627940918967503033726,2576293704905119159986⟩,
⟨8447,169,5,16,2290038848804550364448,2245117884690377342304⟩,
⟨8616,173,5,23,3227356959242417429585,3163827033183837793693⟩,
⟨8789,176,5,19,2613596244804039916548,2562283517931480133639⟩,
⟨8965,180,5,19,2562283517931480133658,2511847623770385009430⟩,
⟨9145,183,5,21,2776252636798846589391,2721784211870710851018⟩,
⟨9328,187,5,24,3110610527852240972616,3049473928998907472136⟩,
⟨9515,191,5,19,2414166860457468415460,2366657111225443111612⟩,
⟨9706,195,5,23,2864900713588694293027,2808473700800528069721⟩,
⟨9901,199,5,20,2442151044174372234560,2394031032431931551460⟩,
⟨10100,203,5,23,2753135687296721284202,2698888024553927301989⟩,
⟨10303,207,5,22,2581545066964626114968,2530697754563831680014⟩,
⟨10510,211,5,21,2415666038447293876398,2368121097925960138524⟩,
⟨10721,215,5,21,2368121097925960138545,2321562089488230055740⟩,
⟨10936,219,5,23,2542663240868061489643,2492742289637304764060⟩,
⟨11155,224,5,23,2492742289637304764083,2443669540715674760882⟩,
⟨11379,228,5,23,2443669540715674760905,2395665693218203145338⟩,
⟨11607,233,5,25,2603984449150220810175,2552738334248354784125⟩,
⟨11840,237,5,25,2552738334248354784150,2502641121818001030075⟩,
⟨12077,242,5,25,2502641121818001030100,2453476113728394897575⟩,
⟨12319,247,5,29,2846032291924938081216,2790087842690531430394⟩,
⟨12566,252,5,27,2597667991470494780049,2546596227513302441397⟩,
⟨12818,257,6,29,2735232985106880400048,2681467649693311175773⟩,
⟨13075,262,6,27,2496538846266186267126,2447493506158901510925⟩,
⟨13337,267,6,25,2266197690887871769400,2221718344835939064025⟩,
⟨13604,273,6,30,2666062013803126876860,2613611112610135297620⟩,
⟨13877,278,6,28,2439370371769459611140,2391460169083268322116⟩,
⟨14155,284,6,27,2306050877330294453496,2260691702229650554395⟩,
⟨14439,289,6,30,2511879669144056171580,2462588667619966804170⟩,
⟨14728,295,6,33,2708847534381963484620,2655653324148064240275⟩,
⟨15023,301,6,34,2736127667304066186984,2682381824092727449322⟩,
⟨15324,307,6,32,2524594657969625834688,2475008876290811947968⟩,
⟨15631,313,6,36,2784384985827163441500,2729722427346212398296⟩,
⟨15944,319,6,31,2350594312437016231897,2304485805986920624763⟩,
⟨16263,326,6,30,2230147554180890927220,2186320318257949038900⟩,
⟨16589,332,6,31,2259197662199880673561,2214869561712817003163⟩,
⟨16921,339,6,36,2572106587795529423064,2521586924204149867176⟩,
⟨17260,346,6,38,2661675086659935970946,2609365320934196606856⟩,
⟨17606,353,6,34,2334695287151649595642,2288803512404610147960⟩,
⟨17959,360,6,42,2827345515323341947522,2771781774513395496510⟩,
⟨18319,367,6,33,2177828537117667890148,2135054028888959196480⟩,
⟨18686,374,6,31,2005656815016901063391,1966300292066985266714⟩,
⟨19060,382,6,40,2537161667183206795800,2487309764948521484440⟩]⟩
set_option maxRecDepth 8192 in
private def gW:ak:=⟨19442,38380,[
⟨19442,389,6,39,2425127020824808447368,2377555128461798368824⟩,
⟨19831,397,6,43,2621406936509162304131,2569957248993537234174⟩,
⟨20228,405,6,39,2330891458389487258941,2285137863768329668332⟩,
⟨20633,413,6,42,2460917699442816565938,2412624287062204871544⟩,
⟨21046,421,6,39,2240293980843475952187,2196357439428730175325⟩,
⟨21467,430,6,50,2815842871062474583800,2760545794589888691450⟩,
⟨21897,438,6,44,2429280299239102048520,2381639887704221517340⟩,
⟨22335,447,6,45,2435768066970226551870,2387975413883782053015⟩,
⟨22782,456,6,47,2494107654500839033196,2445164648979292806481⟩,
⟨23238,465,6,45,2341115089448259070080,2295186663462830429355⟩,
⟨23703,475,6,53,2703219848078444727960,2650111403110725542005⟩,
⟨24178,484,6,40,2000084077819415503440,1960830962885914634440⟩,
⟨24662,494,6,46,2254955607318801829652,2210673121567700946056⟩,
⟨25156,504,6,50,2402905566921414071850,2355708060889027366850⟩,
⟨25660,514,7,50,2355708060889027366900,2309446233330829382150⟩,
⟨26174,524,7,51,2355635157997445969844,2309400386086885635021⟩,
⟨26698,534,7,53,2399965107109900758016,2352902647550654774210⟩,
⟨27232,545,7,51,2264113868397799877121,2219689910788092955326⟩,
⟨27777,556,7,54,2350259905540333717458,2304138154626914380506⟩,
⟨28333,567,7,60,2560153505141015978400,2509924018897048652400⟩,
⟨28900,579,7,57,2384427817952196219837,2337594237313365763092⟩,
⟨29479,590,7,48,1968500410369150116336,1929874764183472773696⟩,
⟨30069,602,7,57,2291726282467873918821,2246744321877321314499⟩,
⟨30671,614,7,66,2601493425331635206328,2550435650285578707102⟩,
⟨31285,626,7,54,2086720077506382578592,2045784123236316590874⟩,
⟨31911,639,7,65,2462517926117788489080,2414174665697834805610⟩,
⟨32550,652,7,66,2451315814400878418070,2403177690784974339258⟩,
⟨33202,665,7,69,2512413040366109536566,2463079490336177933127⟩,
⟨33867,678,7,64,2284595469297324459776,2239756038175088270016⟩,
⟨34545,691,7,63,2204759850078602515860,2161522516803613490898⟩,
⟨35236,705,7,63,2161522516803613490961,2119122623242167898824⟩,
⟨35941,719,7,69,2320943825455707698781,2275423329793964475429⟩,
⟨36660,734,7,73,2407331928622600097266,2360078217795271508439⟩,
⟨37394,748,7,66,2133769347595724925504,2091923602877077673154⟩,
⟨38142,763,7,73,2313794288030707123410,2268415860291916625668⟩,
⟨38905,779,7,74,2299490050158929182258,2254350313259076946908⟩,
⟨39684,794,7,70,2132493539569397112010,2090662896110881574650⟩,
⟨40478,810,7,81,2419195636928305822176,2371734578106496985481⟩,
⟨41288,826,7,80,2342453904302713072160,2296509802645579698880⟩,
⟨42114,843,7,87,2497454410377067922619,2448443106659587910085⟩,
⟨42957,860,7,74,2082583791871373624744,2041708275543816252138⟩,
⟨43817,877,7,81,2234842842149312384178,2190989548656296240886⟩,
⟨44694,894,7,80,2163940294969181472560,2121504043280469748720⟩,
⟨45588,912,7,81,2148022843821475620660,2105893426651017888069⟩,
⟨46500,931,7,84,2183889479489944476600,2141022524565217201524⟩,
⟨47431,949,7,86,2191999251340579515932,2149001550048259043754⟩,
⟨48380,968,7,94,2348908670982980815360,2302832505145426728330⟩,
⟨49348,987,7,96,2351828941425116658816,2305712358061006205568⟩,
⟨50335,1007,7,85,2041516150366515911265,2001474336949487445235⟩,
⟨51342,1027,8,100,2354675690528808759200,2308498085015541811300⟩,
⟨52369,1048,8,96,2216158161614920138944,2172678454904269754016⟩,
⟨53417,1069,8,95,2150046387665683610840,2107862694966801460400⟩,
⟨54486,1090,8,95,2107862694966801460495,2066521270460696549360⟩,
⟨55576,1112,8,111,2414566958117234915679,2367202045966107845574⟩,
⟨56688,1134,8,110,2345875901407854621850,2299868390839459696080⟩]⟩
set_option maxRecDepth 8192 in
private def gX:ak:=⟨57822,114062,[
⟨57822,1157,8,102,2132605235142044445558,2090769239699997731742⟩,
⟨58979,1180,8,113,2316244353785291604886,2270811566438636137484⟩,
⟨60159,1204,8,100,2009567757910297466900,1970137819745585053100⟩,
⟨61363,1228,8,109,2147450223522687707988,2105318128802256126558⟩,
⟨62591,1252,8,121,2337096271422687993823,2291264035342615138234⟩,
⟨63843,1277,8,103,1950414840002391398765,1912167007159972088953⟩,
⟨65120,1303,8,117,2172073202307929460384,2129463975273186468384⟩,
⟨66423,1329,8,124,2256867802853633522172,2212597531197618939512⟩,
⟨67752,1356,8,115,2052005774901017564985,2011742130132159547355⟩,
⟨69108,1383,8,123,2151689408750048907294,2109473983233105065190⟩,
⟨70491,1410,8,132,2263825738103820070092,2219431133186881759068⟩,
⟨71901,1439,8,126,2118547899860205315600,2076979707712805265468⟩,
⟨73340,1467,8,133,2192367469252405558127,2149373837983865718379⟩,
⟨74807,1497,8,134,2165534543532616588576,2123048874962209525682⟩,
⟨76304,1527,8,139,2202267116565277045436,2159059609391500329839⟩,
⟨77831,1557,8,130,2019264382884136999260,1979661238255139032620⟩,
⟨79388,1588,8,145,2208083688823039690375,2164781246751783506990⟩,
⟨80976,1620,8,150,2239428875950120869450,2195505480860452377450⟩,
⟨82596,1652,8,140,2049138448803088885760,2008957117398560698460⟩,
⟨84248,1685,8,145,2080705585877080723550,2039906250209169247095⟩,
⟨85933,1719,8,153,2152452801944847550536,2110239418641375696021⟩,
⟨87652,1754,8,145,1999900102633983502910,1960665102772745889740⟩,
⟨89406,1789,8,163,2204058012082466069319,2160820099887154467924⟩,
⟨91195,1824,8,165,2187333229947119553585,2144441807149491493545⟩,
⟨93019,1861,8,163,2118448573123437051362,2076896575119058472799⟩,
⟨94880,1898,8,168,2140605059018416094832,2098623519899406242400⟩,
⟨96778,1936,8,160,1998689066570863088160,1959490152208105857440⟩,
⟨98714,1975,8,172,2106451913623713796920,2065133962422971792528⟩,
⟨100689,2014,8,186,2233226261689957868850,2189432608262676597924⟩,
⟨102703,2055,9,167,1965780890214338666045,1927218689613403827816⟩,
⟨104758,2096,9,182,2100322164728380219718,2059122997107894330340⟩,
⟨106854,2138,9,182,2059122997107894330522,2018730810855947503588⟩,
⟨108992,2180,9,184,2040914665920298575240,2000893671584818260240⟩,
⟨111172,2224,9,195,2120512314994780221645,2078923192070059843755⟩,
⟨113396,2268,9,184,1961650601748159032240,1923185367989706227992⟩,
⟨115664,2314,9,204,2132227255814674296456,2090405943530426636856⟩,
⟨117978,2360,9,197,2018676327821049252455,1979087038250358025119⟩,
⟨120338,2407,9,213,2139825071813838880164,2097863444629619163900⟩,
⟨122745,2455,9,208,2048617823863665662608,2008447082306077096736⟩,
⟨125200,2505,9,211,2037415069070107055073,1997449956266147145214⟩,
⟨127705,2555,9,221,2092115830970703882175,2051079622876989570190⟩,
⟨130260,2606,9,221,2051079622876989570411,2010850116366507890981⟩,
⟨132866,2658,9,221,2010850116366507891202,1971411645478793476049⟩,
⟨135524,2711,9,236,2105217865760159549320,2063931170802489293124⟩,
⟨138235,2765,9,237,2072676641865211705620,2032031455784368617387⟩,
⟨141000,2821,9,232,1989161593847989532864,1950144730074808062904⟩,
⟨143821,2877,9,237,1992173711326420305876,1953103626508813027512⟩,
⟨146698,2934,9,254,2093199667228854468558,2052155850761762761470⟩,
⟨149632,2993,9,256,2068314558248075854336,2027754455034756722432⟩,
⟨152625,3053,9,255,2019833539194777204240,1980222472758044303295⟩,
⟨155678,3114,9,254,1972456894433502953340,1933775788900102653178⟩,
⟨158792,3176,9,262,1994682112959948406296,1955568646426221288526⟩,
⟨161968,3240,9,261,1948104643958945635014,1909898999260818053175⟩,
⟨165208,3305,9,267,1953804723381756399492,1915485164827850998431⟩,
⟨168513,3371,9,284,2037444894423631773896,1997486278621991732180⟩]⟩
set_option maxRecDepth 8192 in
private def gY:ak:=⟨171884,247182,[
⟨171884,3438,9,276,1941219059505879289296,1903152358464548006544⟩,
⟨175322,3507,9,296,2041061949657631195720,2001034748973808478656⟩,
⟨178829,3577,9,297,2007795001504125399489,1968421831723517949207⟩,
⟨182406,3649,9,315,2087720124555246310080,2046774644953628829750⟩,
⟨186055,3722,9,306,1988295369383525149206,1949299838509681074312⟩,
⟨189777,3796,9,311,1981151143060492856883,1942300326239449494816⟩,
⟨193573,3872,9,316,1973527019587350612412,1934825021710097928728⟩,
⟨197445,3949,9,313,1916456429731837505667,1878877826445026182886⟩,
⟨201394,4028,9,327,1962917090247679111521,1924427301985256764530⟩,
⟨205422,4109,10,347,2042129277641847392677,2002082080685497246362⟩,
⟨209531,4191,10,342,1973233635718847430474,1934539249953596079888⟩,
⟨213722,4275,10,338,1911913059895659283970,1874419667427968769264⟩,
⟨217997,4360,10,365,2024151416009492902085,1984461547830098838500⟩,
⟨222357,4448,10,359,1951840262112343789459,1913561544159639519513⟩,
⟨226805,4537,10,378,2014836389115163617024,1975322023134808818078⟩,
⟨231342,4627,10,359,1876033350014276100068,1839247057307655098188⟩,
⟨235969,4720,10,371,1900726067579777274543,1863452051417797713236⟩,
⟨240689,4814,10,395,1983998814851833145215,1945095055033813369375⟩,
⟨245503,4911,10,401,1974640802705213066526,1935915011235858044576⟩,
⟨250414,5009,10,404,1950398165933383167508,1912149599682620123156⟩,
⟨255423,5109,10,400,1893217425428336756000,1856091596779834136400⟩,
⟨260532,5211,10,414,1921054802667128331588,1883384439150858755166⟩,
⟨265743,5315,10,443,2015312334646933402710,1975795313134254387490⟩,
⟨271058,5422,10,430,1917814863764626155330,1880204870288239291720⟩,
⟨276480,5530,10,443,1937048273343465131215,1899064173688623590979⟩,
⟨282010,5641,10,434,1860482734494046588436,1823997544635860115102⟩,
⟨287651,5754,10,452,1899647212385734498208,1862392943756286448964⟩,
⟨293405,5869,10,448,1845911590271717542784,1809711742562765457920⟩,
⟨299274,5986,10,490,1979372218428024720090,1940557629203015964610⟩,
⟨305260,6106,10,477,1889073447203752276230,1852027973416045739844⟩,
⟨311366,6228,10,499,1937446454370244914927,1899453181466869931209⟩,
⟨317594,6352,10,511,1945131414287716503212,1906990817355283749558⟩,
⟨323946,6479,10,524,1955505260849645176196,1917161498250127327440⟩,
⟨330425,6609,10,520,1902526677652798111720,1865219410533577095920⟩,
⟨337034,6741,10,522,1872393331343321623734,1835677974484091781576⟩,
⟨343775,6876,10,538,1891943966039159729442,1854844327765428271880⟩,
⟨350651,7014,10,555,1913454650389986414855,1875930739244616870165⟩,
⟨357665,7154,10,551,1862410517700511523904,1825889110908788211806⟩,
⟨364819,7297,10,550,1822575337567755928850,1786835541084545520250⟩,
⟨372116,7443,10,586,1903792049228261227616,1866459400315320256944⟩,
⟨379559,7592,10,587,1869644484616199643635,1832980859159892265768⟩,
⟨387151,7744,10,617,1926659608350346726305,1888877233546237803895⟩,
⟨394895,7898,10,596,1824588057039801833856,1788811332114399035348⟩,
⟨402793,8056,10,618,1854841280615266114452,1818471179819835473520⟩,
⟨410849,8217,11,640,1883206399813421850240,1846280651959490375680⟩]⟩
set_option maxRecDepth 8192 in
private def gZ:ak:=⟨419066,241773,[
⟨419066,8382,11,642,1852050278996863783746,1815732636623084513280⟩,
⟨427448,8549,11,685,1937347127861079271085,1899359711457280081175⟩,
⟨435997,8720,11,677,1877177408257779000612,1840369718414875115550⟩,
⟨444717,8895,11,654,1777846079532242726754,1742983778030953106604⟩,
⟨453612,9073,11,679,1809611598292075167933,1774126065426122432045⟩,
⟨462685,9254,11,727,1899542930139603841812,1862295767054741768254⟩,
⟨471939,9439,11,731,1872542236199472122593,1835824844614905628335⟩,
⟨481378,9628,11,730,1833313456318578808780,1797364486383521865820⟩,
⟨491006,9821,11,756,1861380207816359631660,1824879313752294059064⟩,
⟨500827,10017,11,754,1820051590700039313630,1784362662908936844162⟩,
⟨510844,10217,11,786,1860091582289687480244,1823618743346291232912⟩,
⟨521061,10422,11,795,1844499873995294568435,1808330521877792268645⟩,
⟨531483,10630,11,796,1810605151465059932672,1775101943625202685272⟩,
⟨542113,10843,11,812,1810782384703096207396,1775274439855189852908⟩,
⟨552956,11060,11,826,1805882619852693127060,1770470362963332187374⟩,
⟨564016,11281,11,857,1836916587239195744900,1800896454975822150183⟩,
⟨575297,11506,11,877,1842924376912247405440,1806788389283083102802⟩,
⟨586803,11737,11,886,1825330117337299463922,1789536490371664028266⟩,
⟨598540,11971,11,900,1817813590670990548800,1782169573911357002400⟩,
⟨610511,12211,11,925,1831674284297783586725,1795756824108003813400⟩,
⟨622722,12455,11,912,1770519160634053490448,1735801540971319844928⟩,
⟨635177,12704,11,939,1787190402381654972855,1752146182233239253030⟩,
⟨647881,12958,11,969,1808125293486697377099,1772670810200675669331⟩]⟩
set_option maxRecDepth 8192 in
private def g0:ak:=⟨660839,246362,[
⟨660839,13217,11,979,1790964626611415357300,1755847074021262399045⟩,
⟨674056,13482,11,1015,1820413462851462038840,1784716770952951554565⟩,
⟨687538,13751,11,1006,1768891696136619965432,1734206927010100725984⟩,
⟨701289,14026,11,1062,1830743296704499972230,1794845792208805051140⟩,
⟨715315,14307,11,1063,1796535854160037448673,1761307946997932461383⟩,
⟨729622,14593,11,1064,1762964868867168523088,1728395606468510057624⟩,
⟨744215,14885,11,1084,1760884245687842954528,1726355488921343701000⟩,
⟨759100,15183,11,1146,1825095378509095832646,1789306860581967965280⟩,
⟨774283,15486,11,1139,1778377412044381774659,1743506494043819926004⟩,
⟨789769,15796,11,1177,1801674401658978098549,1766346071216645298457⟩,
⟨805565,16112,11,1169,1754340320520185518498,1719940004526934796053⟩,
⟨821677,16434,12,1212,1783205547892767300456,1748239752840591289992⟩,
⟨838111,16763,12,1212,1748239752840591291204,1713958958106781455264⟩,
⟨854874,17098,12,1266,1790323466141242016418,1755218017598382836010⟩,
⟨871972,17440,12,1289,1787105864679554089454,1752063450364000426744⟩,
⟨889412,17789,12,1281,1741189511184084211257,1707047091493552723593⟩]⟩
set_option maxRecDepth 8192 in
private def g1:ak:=⟨907201,243355,[
⟨907201,18145,12,1339,1784337279867187430606,1749348402801057555198⟩,
⟨925346,18507,12,1343,1754574238208977071269,1720170657748534708870⟩,
⟨943853,18878,12,1343,1720170657748534710213,1686440157180636697440⟩,
⟨962731,19255,12,1385,1739180653533270162185,1705078394911540040490⟩,
⟨981986,19640,12,1415,1742011500938504808125,1707853918210790730960⟩,
⟨1001626,20033,12,1476,1781478716098323053700,1746546923214885522960⟩,
⟨1021659,20434,12,1461,1728797462613108232521,1694898123206057773281⟩,
⟨1042093,20842,12,1467,1701858690447150414474,1668488676747995109123⟩,
⟨1062935,21259,12,1549,1761751165836840099730,1727206531475417762832⟩,
⟨1084194,21684,12,1570,1750622501237189083330,1716296368083352030050⟩,
⟨1105878,22118,12,1588,1735973651284307660008,1701934273273392370164⟩,
⟨1127996,22560,12,1606,1721225719695886743724,1687476063780683917334⟩]⟩
set_option maxRecDepth 8192 in
private def g3:ak:=⟨1150556,224471,[
⟨1150556,23012,12,1675,1759976592050215170750,1725465938563079149000⟩,
⟨1173568,23472,12,1709,1760490321793613294629,1725969966506135689889⟩,
⟨1197040,23941,12,1690,1706781300992024177180,1673314713174237843190⟩,
⟨1220981,24420,12,1707,1690146873010901775864,1657006219350548578494⟩,
⟨1245401,24909,12,1802,1749223905840473662286,1714924061376911904394⟩,
⟨1270310,25407,12,1797,1710165670529584181706,1676631962198209605771⟩,
⟨1295717,25915,12,1828,1705555496326281114432,1672112384016004130028⟩,
⟨1321632,26433,12,1873,1713274887998892636196,1679680801725959162785⟩,
⟨1348065,26962,12,1895,1699410101052158364670,1666087474074007487755⟩]⟩
set_option maxRecDepth 8192 in
private def g4:ak:=⟨1375027,236040,[
⟨1375027,27501,12,1976,1737302822570046859920,1703237490572276442992⟩,
⟨1402528,28051,12,1942,1673930772617085453506,1641108084381042671818⟩,
⟨1430579,28612,12,2045,1728149347352848747600,1694263566759798270275⟩,
⟨1459191,29184,12,2054,1701719983435024768384,1668352711960962602822⟩,
⟨1488375,29768,12,2130,1730083386794961221220,1696159613329613817780⟩,
⟨1518143,30363,12,2093,1666695807839850575151,1634015339599056507639⟩,
⟨1548506,30971,12,2163,1688664682060563416412,1655552676995530007268⟩,
⟨1579477,31590,12,2206,1688464727439731484422,1655357093000169503772⟩]⟩
set_option maxRecDepth 8192 in
private def g5:ak:=⟨1611067,239547,[
⟨1611067,32222,12,2240,1680870302955747821120,1647911389836205217920⟩,
⟨1643289,32866,13,2311,1700144295496192082049,1666807904121899794538⟩,
⟨1676155,33524,13,2336,1684839144971336185824,1651802204110219705792⟩,
⟨1709679,34194,13,2354,1664530132052849825742,1631891883938140580162⟩,
⟨1743873,34878,13,2420,1677645861992480972680,1644750336524138521700⟩,
⟨1778751,35576,13,2479,1684849621588156777394,1651812453174630690030⟩,
⟨1814327,36287,13,2514,1675133726212594417494,1642287549783491633400⟩]⟩
set_option maxRecDepth 8192 in
private def g6:ak:=⟨1850614,233481,[
⟨1850614,37013,13,2595,1695201349120191247095,1661961464251554042000⟩,
⟨1887627,37753,13,2606,1669006387606762944206,1636280372734722919620⟩,
⟨1925380,38508,13,2679,1682116315639417770009,1649133298494777086898⟩,
⟨1963888,39278,13,2691,1656520233762390872733,1624039242180955426710⟩,
⟨2003166,40064,13,2784,1680165459023329585824,1647220481990493384096⟩,
⟨2043230,40865,13,2783,1646628807966789905060,1614341651008424779925⟩]⟩
set_option maxRecDepth 8192 in
private def g7:ak:=⟨2084095,216916,[
⟨2084095,41682,13,2859,1658427157827195994884,1625908894127999131179⟩,
⟨2125777,42516,13,2928,1665149087795306563296,1632498751820474849376⟩,
⟨2168293,43366,13,2975,1658703479052565807925,1626179771132651385175⟩,
⟨2211659,44234,13,2997,1638205302213296205138,1606083038702022795750⟩,
⟨2255893,45118,13,3107,1665031698781176121357,1632383911999841791440⟩]⟩
set_option maxRecDepth 8192 in
private def g8:ak:=⟨2301011,239494,[
⟨2301011,46021,13,3089,1622926908325558835969,1591104276525324014121⟩,
⟨2347032,46941,13,3210,1653429824424179376900,1621009381253550770220⟩,
⟨2393973,47880,13,3244,1638178951023837604052,1606057433374829907868⟩,
⟨2441853,48838,13,3318,1642693762002985710564,1610483466123708858738⟩,
⟨2490691,49814,13,3376,1638635377225328848192,1606505151641747057376⟩]⟩
set_option maxRecDepth 8192 in
private def g9:ak:=⟨2540505,209422,[
⟨2540505,50811,13,3467,1649808459935407896809,1617458706438475498795⟩,
⟨2591316,51827,13,3495,1630521539948794889070,1598550112055320272360⟩,
⟨2643143,52863,13,3587,1640629256635889507723,1608459966034091755791⟩,
⟨2696006,53921,13,3622,1624154445769579133668,1592307764823618054970⟩]⟩
set_option maxRecDepth 8192 in
private def hC:ak:=⟨2749927,226684,[
⟨2749927,54999,13,3711,1631434046179029987696,1599444875305934641905⟩,
⟨2804926,56099,13,3808,1641251976600646491648,1609070289713546584736⟩,
⟨2861025,57221,13,3814,1611605589539775916152,1580005203815183056940⟩,
⟨2918246,58365,13,3907,1618531812088599952377,1586795846226572340152⟩]⟩
set_option maxRecDepth 8192 in
private def hJ:ak:=⟨2976611,245371,[
⟨2976611,59533,13,3982,1617256478032815734334,1585545154142252133556⟩,
⟨3036144,60723,13,4086,1626955675496042750874,1595054516862582780948⟩,
⟨3096867,61938,13,4132,1613011567223737657308,1581383554014719639164⟩,
⟨3158805,63177,13,4272,1634963829320155449216,1602905262303255710016⟩]⟩
set_option maxRecDepth 8192 in
private def hO:ak:=⟨3221982,197213,[
⟨3221982,64440,13,4299,1613035983764442021471,1581407649178089578547⟩,
⟨3286422,65729,14,4364,1605318209121466140856,1573841113875490028752⟩,
⟨3352151,67044,14,4467,1610987226324888629223,1579398784192764408351⟩]⟩
set_option maxRecDepth 8192 in
private def hU:ak:=⟨3419195,209283,[
⟨3419195,68384,14,4496,1589652324542348063584,1558482621964612409264⟩,
⟨3487579,69752,14,4569,1583787166315906165140,1552732328306092746633⟩,
⟨3557331,71147,14,4772,1621719997959438522376,1589921395737205735004⟩]⟩
set_option maxRecDepth 8192 in
private def hV:ak:=⟨3628478,222093,[
⟨3628478,72570,14,4794,1597251293202884391552,1565932449997620272478⟩,
⟨3701048,74021,14,4880,1594023853981724437440,1562768463597263164400⟩,
⟨3775069,75502,14,5011,1604719830140550356816,1573254478028370296047⟩]⟩
set_option maxRecDepth 8192 in
private def hX:ak:=⟨3850571,235687,[
⟨3850571,77012,14,5067,1590836248287717484626,1559643146385176915028⟩,
⟨3927583,78552,14,5117,1575033349132218334345,1544150207380228893865⟩,
⟨4006135,80123,14,5322,1606012781645022122412,1574522215496475336288⟩]⟩
set_option maxRecDepth 8192 in
private def ia:ak:=⟨4086258,165086,[
⟨4086258,81726,14,5358,1585172873098480811790,1554090735122923153740⟩,
⟨4167984,83360,14,5454,1581935585920198378074,1550917120712127333372⟩]⟩
set_option maxRecDepth 8192 in
private def ib:ak:=⟨4251344,171755,[
⟨4251344,85027,14,5521,1569969457911927949699,1539185696907678261058⟩,
⟨4336371,86728,14,5669,1580446244479193641231,1549456895747486060616⟩]⟩
set_option maxRecDepth 8192 in
private def ic:ak:=⟨4423099,178694,[
⟨4423099,88462,14,5836,1595101507070440762540,1563824996533018836236⟩,
⟨4511561,90232,14,5854,1568648308722462697308,1537890234734414255604⟩]⟩
set_option maxRecDepth 8192 in
private def ie:ak:=⟨4601793,185913,[
⟨4601793,92036,14,6002,1576770958127084796254,1545853831116120188724⟩,
⟨4693829,93877,14,6094,1569549024795340964122,1538773415518472670262⟩]⟩
set_option maxRecDepth 8192 in
private def ig:ak:=⟨4787706,193425,[
⟨4787706,95755,14,6228,1572609260231218875672,1541773503555508803924⟩,
⟨4883461,97670,14,6402,1584848100475653083268,1553772401099084225928⟩]⟩
set_option maxRecDepth 8192 in
private def ij:ak:=⟨4981131,201239,[
⟨4981131,99623,14,6445,1564208548123023723425,1533537674562702201525⟩,
⟨5080754,101616,14,6548,1558045724288064244808,1527495534009417193760⟩]⟩
set_option maxRecDepth 8192 in
private def il:ak:=⟨5182370,209369,[
⟨5182370,103648,14,6708,1564819798737808579668,1534136880548533309152⟩,
⟨5286018,105721,14,6858,1568442266965092647610,1537688311648858828530⟩]⟩
set_option maxRecDepth 8192 in
private def iq:ak:=⟨5391739,217827,[
⟨5391739,107835,14,6928,1553383584587823565408,1522925019238341663600⟩,
⟨5499574,109992,14,7040,1547545054191386455040,1517200890173581521920⟩]⟩
set_option maxRecDepth 8192 in
private def iu:ak:=⟨5609566,226628,[
⟨5609566,112192,14,7213,1554484377957676643237,1524004108332158855118⟩,
⟨5721758,114436,14,7290,1540273111013647318230,1510071457533179501070⟩]⟩
set_option maxRecDepth 8192 in
private def iw:ak:=⟨5836194,235783,[
⟨5836194,116724,14,7554,1564757172867714404136,1534075626173037041436⟩,
⟨5952918,119059,14,7593,1541995794219204436455,1511760420735142841613⟩]⟩
set_option maxRecDepth 8192 in
private def ix:ak:=⟨6071977,245309,[
⟨6071977,121440,14,7745,1542023503041443614790,1511787633354760378250⟩,
⟨6193417,123869,14,7974,1556487358085327219874,1525967836281433399392⟩]⟩
set_option maxRecDepth 8192 in
private def iy:ak:=⟨6317286,126346,[
⟨6317286,126346,14,7988,1528646987235526719092,1498673449448758390832⟩]⟩
set_option maxRecDepth 8192 in
private def iz:ak:=⟨6443632,128873,[
⟨6443632,128873,14,8230,1544076425759048775950,1513800332191239621020⟩]⟩
set_option maxRecDepth 8192 in
private def iA:ak:=⟨6572505,131451,[
⟨6572505,131451,15,8357,1537160313016061917575,1507019710157603927977⟩]⟩
set_option maxRecDepth 8192 in
private def iB:ak:=⟨6703956,134080,[
⟨6703956,134080,15,8552,1542184104495372605424,1511945003699429040880⟩]⟩
set_option maxRecDepth 8192 in
private def iC:ak:=⟨6838036,136761,[
⟨6838036,136761,15,8756,1548011044479911220396,1517657823643415421836⟩]⟩
set_option maxRecDepth 8192 in
private def iD:ak:=⟨6974797,139496,[
⟨6974797,139496,15,8882,1539497120785840093024,1509310887880580388138⟩]⟩
set_option maxRecDepth 8192 in
private def iE : ak:=⟨7114293,142286,[
⟨7114293,142286,15,8963,1523075150650038515930,1493210901143829481517⟩]⟩
set_option maxRecDepth 8192 in
private def iF:ak:=⟨7256579,145132,[
⟨7256579,145132,15,9171,1527863123328133466160,1497904935850406601486⟩]⟩
set_option maxRecDepth 8192 in
private def iG:ak:=⟨7401711,148035,[
⟨7401711,148035,15,9330,1523874501306759751110,1493994452793740751690⟩]⟩
set_option maxRecDepth 8192 in
private def iH:ak:=⟨7549746,150995,[
⟨7549746,150995,15,9552,1529542873857000187488,1499551819589162116800⟩]⟩
set_option maxRecDepth 8192 in
private def iI:ak:=⟨7700741,154015,[
⟨7700741,154015,15,9685,1520431257613173701185,1490618843956084864840⟩]⟩
set_option maxRecDepth 8192 in
private def iJ:ak:=⟨7854756,157096,[
⟨7854756,157096,15,9880,1520631303901509402200,1490814838217177606120⟩]⟩
set_option maxRecDepth 8192 in
private def iK:ak:=⟨8011852,160238,[
⟨8011852,160238,15,10039,1514806696443547174800,1485104428079413153521⟩]⟩
set_option maxRecDepth 8192 in
private def iL:ak:=⟨8172090,163442,[
⟨8172090,163442,15,10263,1518241532560914164520,1488472053246389154339⟩]⟩
set_option maxRecDepth 8192 in
private def iM:ak:=⟨8335532,166711,[
⟨8335532,166711,15,10434,1513272669158416110636,1483600591474432222638⟩]⟩
set_option maxRecDepth 8192 in
private def iN:ak:=⟨8502243,170045,[
⟨8502243,170045,15,10728,1525404173407869369024,1495494261787994929368⟩]⟩
set_option maxRecDepth 8192 in
private def iO:ak:=⟨8672288,173446,[
⟨8672288,173446,15,10854,1513058791708323739728,1483390930339151527770⟩]⟩
set_option maxRecDepth 8192 in
private def iP:ak:=⟨8845734,176915,[
⟨8845734,176915,15,11013,1505121090457442039328,1475608858243333389978⟩]⟩
set_option maxRecDepth 8192 in
private def iQ:ak:=⟨9022649,180453,[
⟨9022649,180453,15,11252,1507631968850811534364,1478070552878702984524⟩]⟩
set_option maxRecDepth 8192 in
private def iR:ak:=⟨9203102,184063,[
⟨9203102,184063,15,11500,1510648005519470712000,1481027303353238204500⟩]⟩
set_option maxRecDepth 8192 in
private def iS:ak:=⟨9387165,187744,[
⟨9387165,187744,15,11640,1499057200959277637760,1469663813530363906920⟩]⟩
set_option maxRecDepth 8192 in
private def iT:ak:=⟨9574909,191499,[
⟨9574909,191499,15,11931,1506405408868623016524,1476867922398502547082⟩]⟩
set_option maxRecDepth 8192 in
private def iU:ak:=⟨9766408,195329,[
⟨9766408,195329,15,12068,1493826342092459046364,1464535504538727470584⟩]⟩
set_option maxRecDepth 8192 in
private def iV:ak:=⟨9961737,199235,[
⟨9961737,199235,15,12361,1500093086808353531079,1470679457791653413745⟩]⟩
set_option maxRecDepth 8192 in
private def iW:ak:=⟨10160972,203220,[
⟨10160972,203220,15,12536,1491500500192230996656,1462255311925585608304⟩]⟩
set_option maxRecDepth 8192 in
private def iX:ak:=⟨10364192,207284,[
⟨10364192,207284,15,12902,1504947194835984818130,1475438402583249341876⟩]⟩
def s5:List ak:=[jU,jV,jW,jX,jY,jZ,j0,j1,j2,j3,gP,gQ,gR,gS,gT,gU,gV,gW,gX,gY,gZ,g0,g1,g3,g4,g5,g6,g7,g8,g9,hC,hJ,hO,hU,hV,hX,ia,ib,ic,ie,ig,ij,il,iq,iu,iw,ix,iy,iz,iA,iB,iC,iD,iE,iF,iG,iH,iI,iJ,iK,iL,iM,iN,iO,iP,iQ,iR,iS,iT,iU,iV,iW,iX]
def aq:List aJ:=s5.flatMap ak.blocks
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 24000 in
private lemma wF:aU (d5+1) d5 ag = true :=
  i9 (by decide +kernel)
private lemma y9:aU ao d5 ag = true :=
  gn (by decide) (by decide) wF
private lemma Dh:∀ p ∈ ag,0<p:=by
  have t:=wF
  simp only [aU,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at t
  intro p hp
  have h:=(t.1.2 p hp).1
  omega
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def qe:ai ao ag jU = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def qf:ai ao ag jV = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def qg:ai ao ag jW = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def qh:ai ao ag jX = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def qi:ai ao ag jY = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def qj:ai ao ag jZ = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def qm:ai ao ag j0 = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def qn:ai ao ag j1 = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def qo:ai ao ag j2 = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def qs:ai ao ag j3 = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def n0:ai ao ag gP = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def n3:ai ao ag gQ = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def n4:ai ao ag gR = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def n5:ai ao ag gS = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def n6:ai ao ag gT = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def n7:ai ao ag gU = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def n8:ai ao ag gV = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def n9:ai ao ag gW = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def oa:ai ao ag gX = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def ob:ai ao ag gY = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def oc:ai ao ag gZ = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def od:ai ao ag g0 = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def oe:ai ao ag g1 = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def og:ai ao ag g3 = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def oi:ai ao ag g4 = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def oj:ai ao ag g5 = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def om:ai ao ag g6 = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def oo:ai ao ag g7 = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def oq:ai ao ag g8 = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def os:ai ao ag g9 = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def ot:ai ao ag hC = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def ou:ai ao ag hJ = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def ov:ai ao ag hO = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def ow:ai ao ag hU = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def ox:ai ao ag hV = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def oy:ai ao ag hX = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def oz:ai ao ag ia = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def oA:ai ao ag ib = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def oB:ai ao ag ic = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def oC:ai ao ag ie = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def oD:ai ao ag ig = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def oF:ai ao ag ij = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def oG:ai ao ag il = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def oH:ai ao ag iq = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def oI:ai ao ag iu = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def oJ:ai ao ag iw = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def oK:ai ao ag ix = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def oL:ai ao ag iy = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def oM:ai ao ag iz = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def oN:ai ao ag iA = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def oO:ai ao ag iB = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def oP:ai ao ag iC = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def oQ:ai ao ag iD = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def oR:ai ao ag iE = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def oS:ai ao ag iF = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def oT:ai ao ag iG = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def oU:ai ao ag iH = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def oV:ai ao ag iI = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def oW:ai ao ag iJ = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def oX:ai ao ag iK = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def oY:ai ao ag iL = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def oZ:ai ao ag iM = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def o0:ai ao ag iN = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def o1:ai ao ag iO = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def o2:ai ao ag iP = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def o3:ai ao ag iQ = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def o4:ai ao ag iR = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def o5:ai ao ag iS = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def o6:ai ao ag iT = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def o7:ai ao ag iU = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def o8:ai ao ag iV = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def o9:ai ao ag iW = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def pa:ai ao ag iX = true:=by decide +kernel
set_option maxRecDepth 8192 in
private lemma Bt:bB ao d5 ag aq = true:=by
  apply fj y9 Dh
  simp only [s5,List.all_cons,List.all_nil,Bool.true_and,
    qe,qf,qg,qh,qi,qj,qm,qn,qo,qs,n0,n3,n4,n5,n6,n7,n8,n9,oa,ob,oc,od,oe,og,oi,oj,om,oo,oq,os,ot,ou,ov,ow,ox,oy,oz,oA,oB,oC,oD,oF,oG,oH,oI,oJ,oK,oL,oM,oN,oO,oP,oQ,oR,oS,oT,oU,oV,oW,oX,oY,oZ,o0,o1,o2,o3,o4,o5,o6,o7,o8,o9,pa]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def s6 :
    mF.all (al (av ag ao) aq aE aF) = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def s7 :
    mG.all (al (av ag ao) aq aE aF) = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def s8 :
    mH.all (al (av ag ao) aq aE aF) = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def s9 :
    mI.all (al (av ag ao) aq aE aF) = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def tf :
    mJ.all (al (av ag ao) aq aE aF) = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def tg :
    mK.all (al (av ag ao) aq aE aF) = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def ti :
    mL.all (al (av ag ao) aq aE aF) = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def tj :
    mM.all (al (av ag ao) aq aE aF) = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def tk :
    mN.all (al (av ag ao) aq aE aF) = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def tn :
    mO.all (al (av ag ao) aq aE aF) = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def qt :
    kZ.all (al (av ag ao) aq aE aF) = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def qu :
    k0.all (al (av ag ao) aq aE aF) = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def qv :
    k1.all (al (av ag ao) aq aE aF) = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def qw :
    k3.all (al (av ag ao) aq aE aF) = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def qx :
    k4.all (al (av ag ao) aq aE aF) = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def qy :
    k5.all (al (av ag ao) aq aE aF) = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def qB :
    k6.all (al (av ag ao) aq aE aF) = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def qC :
    k7.all (al (av ag ao) aq aE aF) = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def qD :
    k8.all (al (av ag ao) aq aE aF) = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def qE :
    k9.all (al (av ag ao) aq aE aF) = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def qF :
    la.all (al (av ag ao) aq aE aF) = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def qG :
    lb.all (al (av ag ao) aq aE aF) = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def qH :
    ld.all (al (av ag ao) aq aE aF) = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def qI :
    lf.all (al (av ag ao) aq aE aF) = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def qJ :
    lg.all (al (av ag ao) aq aE aF) = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def qK :
    lh.all (al (av ag ao) aq aE aF) = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def qL :
    lj.all (al (av ag ao) aq aE aF) = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def qM :
    lk.all (al (av ag ao) aq aE aF) = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def qN :
    ln.all (al (av ag ao) aq aE aF) = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def qO :
    lq.all (al (av ag ao) aq aE aF) = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def qP :
    lr.all (al (av ag ao) aq aE aF) = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def qR :
    lu.all (al (av ag ao) aq aE aF) = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def qT :
    lx.all (al (av ag ao) aq aE aF) = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def qU :
    ly.all (al (av ag ao) aq aE aF) = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def qV :
    lz.all (al (av ag ao) aq aE aF) = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def qW :
    lA.all (al (av ag ao) aq aE aF) = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def qX :
    lB.all (al (av ag ao) aq aE aF) = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def qY :
    lC.all (al (av ag ao) aq aE aF) = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def qZ :
    lD.all (al (av ag ao) aq aE aF) = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def q0 :
    lE.all (al (av ag ao) aq aE aF) = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def q2 :
    lF.all (al (av ag ao) aq aE aF) = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def q3 :
    lG.all (al (av ag ao) aq aE aF) = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def q4 :
    lH.all (al (av ag ao) aq aE aF) = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def q5 :
    lI.all (al (av ag ao) aq aE aF) = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def q6 :
    lJ.all (al (av ag ao) aq aE aF) = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def q7 :
    lK.all (al (av ag ao) aq aE aF) = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def q8 :
    lL.all (al (av ag ao) aq aE aF) = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def q9 :
    lM.all (al (av ag ao) aq aE aF) = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def ra :
    lN.all (al (av ag ao) aq aE aF) = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def rb :
    lO.all (al (av ag ao) aq aE aF) = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def rg :
    lP.all (al (av ag ao) aq aE aF) = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def rh :
    lQ.all (al (av ag ao) aq aE aF) = true:=by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def rj :
    lR.all (al (av ag ao) aq aE aF) = true:=by decide +kernel
set_option maxRecDepth 8192 in
private lemma rk:d4 ao ag aq dc = true:=by
  simp only [d4,dc,ew,List.all_flatten,List.all_cons,
    List.all_nil,Bool.true_and,s6,s7,s8,s9,tf,tg,ti,tj,tk,tn,qt,qu,qv,qw,qx,qy,qB,qC,qD,qE,qF,qG,qH,qI,qJ,qK,qL,qM,qN,qO,qP,qR,qT,qU,qV,qW,qX,qY,qZ,q0,q2,q3,q4,q5,q6,q7,q8,q9,ra,rb,rg,rh,rj]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private lemma tq:coverage (cm 3000 ag) dc = true:=by
  have h:aT (cm 3000 ag) (fun m => coverage m dc) = true:=by decide +kernel
  simpa only [aL] using h
private lemma Bu:bO ao ag aq dc = true :=
  nZ (by decide) Dh rk tq
end A047802Blocks
lemma mP:bP.H1:=by
  intro y hp hy small
  exact A047802Blocks.kP (by decide) A047802Blocks.Bt A047802Blocks.Bu hp hy small
end

section
namespace Mert
open Finset Real
noncomputable def M (x:ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊,ArithmeticFunction.vonMangoldt n / (n:ℝ)
noncomputable def P (x:ℝ) : ℝ :=
  ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime,log (p:ℝ) / (p:ℝ)
noncomputable def H (x:ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊,1 / (n:ℝ)
noncomputable def S (x:ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊,log (n:ℝ) / (n:ℝ)
end Mert
namespace Mert
open Finset Real
lemma iY (a b:ℕ -> ℝ) (N:ℕ)
    (h:∀ n ≥ N,a n <= b n)
    (ha:∀ n ≥ N,a n <= a (n+1)) (hb:∀ n ≥ N,b (n+1) <= b n) :
    ∃ c:ℝ,∀ n ≥ N,a n <= c ∧ c <= b n:=by
  have nest (i j:ℕ) (hi:N <= i) (hij:i <= j) :
      a i <= a j ∧ b j <= b i:=by
    induction j,hij using Nat.le_induction with
    | base => exact ⟨le_rfl,le_rfl⟩
    | succ j hj ih =>
      exact ⟨ih.1.trans (ha j (hi.trans hj)),(hb j (hi.trans hj)).trans ih.2⟩
  have zc (i j:ℕ) (hi:N <= i) (hj:N <= j) : a i <= b j:=by
    rcases le_total i j with hij | FQ
    · exact (nest i j hi hij).1.trans (h j hj)
    · exact (h i hi).trans (nest j i hj FQ).2
  refine ⟨sSup (a '' Set.Ici N),?_⟩
  intro n hn
  have up:∀ x ∈ a '' Set.Ici N,x <= b n:=by
    rintro _ ⟨i,hi,rfl⟩
    exact zc i n hi hn
  have mem:a n ∈ a '' Set.Ici N:=⟨n,hn,rfl⟩
  exact ⟨le_csSup ⟨b n,up⟩ mem,csSup_le ⟨a n,mem⟩ up⟩
lemma dM {x:ℝ} (hx:0 < x) :
    2 / (2*x+1) <= log (x+1) - log x ∧
    log (x+1) - log x <= 1 / (2*x) + 1 / (2*(x+1)):=by
  have hp:0 < x+1:=by positivity
  rw [<- log_div hp.ne' hx.ne']
  constructor
  · have hh:=Real.hasSum_log_one_add_inv hx
    have Di:=hh.summable.sum_le_tsum ({0} : Finset ℕ) (fun _ _ => by positivity)
    rw [hh.tsum_eq] at Di
    rw [show (x+1)/x = 1 + x⁻¹ by field_simp]
    simpa [div_eq_mul_inv] using Di
  · have D8:1 <= (x+1)/x:=(le_div_iff₀ hx).mpr (by linarith)
    have hh:=Real.self_le_sinh_iff.mpr (Real.log_nonneg D8)
    rw [Real.sinh_eq,Real.exp_neg,Real.exp_log (by linarith)] at hh
    apply hh.trans
    rw [inv_div]
    field_simp
    linarith
lemma mQ (n:ℕ) : H (n+1) = H n + 1 / ((n:ℝ)+1):=by
  unfold H
  rw [<- Nat.cast_succ,Nat.floor_natCast,Nat.floor_natCast,sum_Icc_succ_top (by omega)]
lemma j4:∃ c:ℝ,∀ n:ℕ,1 <= n ->
    1 / (2*(n:ℝ)+1) <= H n - log n - c ∧ H n - log n - c <= 1 / (2*(n:ℝ)):=by
  let a (n:ℕ):=H n - log n - 1 / (2*(n:ℝ))
  let b (n:ℕ):=H n - log n - 1 / (2*(n:ℝ)+1)
  have interval (n:ℕ) (hn:1 <= n) : a n <= b n:=by
    have hp:(0:ℝ) < n:=by exact_mod_cast hn
    exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (by linarith)) _
  have low (n:ℕ) (hn:1 <= n) : a n <= a (n+1):=by
    have hp:(0:ℝ) < n:=by exact_mod_cast hn
    dsimp [a]
    rw [Nat.cast_succ,mQ]
    have eq:1 / (2*((n:ℝ)+1)) = 1 / ((n:ℝ)+1) / 2:=by field_simp
    linarith only [(dM hp).2,eq]
  have high (n:ℕ) (hn:1 <= n) : b (n+1) <= b n:=by
    have hp:(0:ℝ) < n:=by exact_mod_cast hn
    dsimp [b]
    rw [Nat.cast_succ,mQ]
    have hq:1 / ((n:ℝ)+1) <= 1 / (2*(n:ℝ)+1) + 1 / (2*((n:ℝ)+1)+1):=by
      field_simp
      linarith
    have eq:2 / (2*(n:ℝ)+1) = 2 * (1 / (2*(n:ℝ)+1)):=by ring
    linarith only [(dM hp).1,hq,eq]
  obtain ⟨c,hc⟩:=iY a b 1 interval low high
  refine ⟨c,?_⟩
  intro n hn
  obtain ⟨hl,hu⟩:=hc n hn
  dsimp [a,b] at hl hu
  constructor <;> linarith
lemma D9:∃ c:ℝ,∀ t:ℝ,83 <= t -> |H t - Real.log t - c| <= 0.51 / t:=by
  obtain ⟨c,hc⟩:=j4
  refine ⟨c,?_⟩
  intro t ht
  let n:=⌊t⌋₊
  have hn:83 <= n:=Nat.le_floor (by norm_num; exact ht)
  have cz:(83:ℝ) <= n:=by exact_mod_cast hn
  have hp:(0:ℝ) < n:=by linarith
  have tp:0 < t:=by linarith
  have hl:(n:ℝ) <= t:=Nat.floor_le tp.le
  have hu:t <= (n:ℝ) + 1:=(Nat.lt_floor_add_one t).le
  have heq:H t = H n:=by unfold H; rw [Nat.floor_natCast]
  rw [heq,abs_le]
  constructor
  · have hm:=(hc (n+1) (by omega)).1
    rw [Nat.cast_succ,mQ] at hm
    have hr:1 / ((n:ℝ)+1) - 1 / (2*((n:ℝ)+1)+1) <= 0.51 / ((n:ℝ)+1):=by
      field_simp
      linarith
    have FR:=hr.trans (div_le_div_of_nonneg_left (by norm_num) tp hu)
    linarith only [hm,FR,Real.log_le_log tp hu]
  · have hm:=(hc n (by omega)).2
    have hr:1 / (2*(n:ℝ)) <= 0.51 / t:=by
      rw [div_le_div_iff₀ (by positivity) tp]
      linarith
    linarith only [hm,hr,Real.log_le_log hp hl]
lemma mR (n:ℕ) : S (n+1) = S n + log ((n:ℝ)+1) / ((n:ℝ)+1):=by
  unfold S
  rw [<- Nat.cast_succ,Nat.floor_natCast,Nat.floor_natCast,sum_Icc_succ_top (by omega)]
lemma cT {x:ℝ} (hx:3 <= x) :
    log (x+1) / (x+1) <= (log (x+1))^2 / 2 - (log x)^2 / 2 ∧
    (log (x+1))^2 / 2 - (log x)^2 / 2 <= log x / x:=by
  have bG:x < x+1:=by linarith
  have hp:0 < x:=by linarith
  have he:exp 1 <= x:=by linarith [Real.exp_one_lt_d9]
  have deriv (u:ℝ) (hu:x <= u) :
      HasDerivAt (fun t => (log t)^2 / 2) (log u / u) u:=by
    have h:=((Real.hasDerivAt_log (hp.trans_le hu).ne').pow 2).div_const 2
    convert h using 1
    all_goals first | rfl | (norm_num; rw [div_eq_mul_inv]; ring)
  obtain ⟨v,hv,h⟩:=exists_hasDerivAt_eq_slope (fun t => (log t)^2 / 2)
    (fun t => log t / t) bG (fun u hu => (deriv u hu.1).continuousAt.continuousWithinAt)
    (fun u hu => deriv u hu.1.le)
  rw [show x+1-x=1 by ring,div_one] at h
  rw [<- h]
  have tu:=he.trans hv.1.le
  exact ⟨Real.log_div_self_antitoneOn tu (tu.trans hv.2.le) hv.2.le,
    Real.log_div_self_antitoneOn he tu hv.1.le⟩
lemma j5:∃ c:ℝ,∀ n:ℕ,3 <= n ->
    0 <= S n - (log n)^2 / 2 - c ∧ S n - (log n)^2 / 2 - c <= log n / n:=by
  let a (n:ℕ):=S n - (log n)^2 / 2 - log n / n
  let b (n:ℕ):=S n - (log n)^2 / 2
  have interval (n:ℕ) (hn:3 <= n) : a n <= b n:=by
    have hp:(3:ℝ) <= n:=by exact_mod_cast hn
    exact sub_le_self _ (div_nonneg (Real.log_nonneg (by linarith)) (by positivity))
  have low (n:ℕ) (hn:3 <= n) : a n <= a (n+1):=by
    have hp:(3:ℝ) <= n:=by exact_mod_cast hn
    dsimp [a]
    rw [Nat.cast_succ,mR]
    linarith only [(cT hp).2]
  have high (n:ℕ) (hn:3 <= n) : b (n+1) <= b n:=by
    have hp:(3:ℝ) <= n:=by exact_mod_cast hn
    dsimp [b]
    rw [Nat.cast_succ,mR]
    linarith only [(cT hp).1]
  obtain ⟨c,hc⟩:=iY a b 3 interval low high
  refine ⟨c,?_⟩
  intro n hn
  obtain ⟨hl,hu⟩:=hc n hn
  dsimp [a,b] at hl hu
  constructor <;> linarith
lemma Ea:∃ c:ℝ,∀ t:ℝ,500 <= t ->
    |S t - (Real.log t)^2 / 2 - c| <= 1.002 * Real.log t / t:=by
  obtain ⟨c,hc⟩:=j5
  refine ⟨c,?_⟩
  intro t ht
  let n:=⌊t⌋₊
  have hn:500 <= n:=Nat.le_floor (by norm_num; exact ht)
  have cz:(500:ℝ) <= n:=by exact_mod_cast hn
  have hp:(0:ℝ) < n:=by linarith
  have tp:0 < t:=by linarith
  have hl:(n:ℝ) <= t:=Nat.floor_le tp.le
  have hu:t <= (n:ℝ) + 1:=(Nat.lt_floor_add_one t).le
  have heq:S t = S n:=by unfold S; rw [Nat.floor_natCast]
  have Bv:0 <= log n:=Real.log_nonneg (by linarith)
  have wG:0 <= log t:=Real.log_nonneg (by linarith)
  have kY:=Real.log_le_log hp hl
  have pL:=Real.log_le_log tp hu
  have tail:log n / n <= 1.002 * log t / t:=by
    rw [div_le_div_iff₀ hp tp]
    calc
      _ <= log t * t:=mul_le_mul_of_nonneg_right kY tp.le
      _ <= log t * (1.002 * n):=mul_le_mul_of_nonneg_left (by linarith) wG
      _ = _:=by ring
  rw [heq,abs_le]
  constructor
  · have hm:=(hc (n+1) (by omega)).1
    rw [Nat.cast_succ,mR] at hm
    have step:=cT (show (3:ℝ) <= n by linarith)
    have sX:=pow_le_pow_left₀ wG pL 2
    linarith only [hm,step.1,step.2,sX,tail]
  · have hm:=(hc n (by omega)).2
    have sX:=pow_le_pow_left₀ Bv kY 2
    linarith only [hm,sX,tail]
end Mert
namespace Mert
open Finset Real
open ArithmeticFunction (vonMangoldt vonMangoldt_sum vonMangoldt_nonneg)
lemma eU (f:ℕ -> ℝ) (n N:ℕ) (h:n <= N) :
    (∑ i ∈ Icc 1 n,log (i:ℝ) * f i) =
      ∑ m ∈ Icc 1 N,vonMangoldt m * ∑ k ∈ Icc 1 (n/m),f (m*k):=by
  induction n with
  | zero => simp
  | succ n ih =>
    have hd:(n+1).divisors = (Icc 1 N).filter (· ∣ n+1):=by
      ext m
      rw [mem_filter,mem_Icc]
      constructor
      · intro hm
        have tv:=Nat.dvd_of_mem_divisors hm
        exact ⟨⟨Nat.pos_of_mem_divisors hm,(Nat.le_of_dvd (Nat.succ_pos n) tv).trans h⟩,tv⟩
      · exact fun hm => Nat.mem_divisors.mpr ⟨hm.2,Nat.succ_ne_zero n⟩
    rw [sum_Icc_succ_top (Nat.succ_pos _),ih (Nat.le_of_succ_le h),
      <- vonMangoldt_sum,hd,sum_mul,sum_filter,<- sum_add_distrib]
    refine sum_congr rfl fun m _ => ?_
    by_cases hm:m ∣ n+1
    · have hmul:=Nat.mul_div_cancel' hm
      rw [Nat.succ_div_of_dvd hm] at hmul
      rw [if_pos hm,Nat.succ_div_of_dvd hm,sum_Icc_succ_top (Nat.succ_pos _),hmul,mul_add]
    · rw [if_neg hm,add_zero,Nat.succ_div_of_not_dvd hm]
lemma Dj (x:ℝ) :
    S x = ∑ m ∈ Icc 1 ⌊x⌋₊,(vonMangoldt m / (m:ℝ)) * H (x/m):=by
  have h:=eU (fun k => 1 / (k:ℝ)) ⌊x⌋₊ ⌊x⌋₊ le_rfl
  unfold S H
  simp only [mul_one_div] at h
  rw [h]
  refine sum_congr rfl fun m _ => ?_
  rw [Nat.floor_div_natCast,mul_sum,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Nat.cast_mul]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring
lemma dj (n N:ℕ) (hn:n <= N) :
    log (Nat.factorial n) = ∑ m ∈ Icc 1 N,vonMangoldt m * ((n / m:ℕ) : ℝ):=by
  have h:=eU (fun _ => 1) n N hn
  simp only [mul_one,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul] at h
  rw [<- h]
  clear h hn
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (Nat.succ_pos _),Nat.factorial_succ,Nat.cast_mul,
      Real.log_mul (by positivity) (by exact_mod_cast (Nat.factorial_pos n).ne'),ih,add_comm]
lemma fc {n N:ℕ} (h:n <= N) :
    Chebyshev.psi n = ∑ m ∈ Icc 1 N,if m <= n then vonMangoldt m else 0:=by
  rw [Chebyshev.psi,Nat.floor_natCast,<- sum_filter]
  congr 1
  ext i
  simp only [mem_Ioc,mem_filter,mem_Icc]
  omega
lemma rl {n h:ℕ} (hh:h <= n-h) :
    Chebyshev.psi n - Chebyshev.psi (↑(n-h:ℕ)) <= log (n.choose h):=by
  have ha:h <= n:=by omega
  have hc:log (n.choose h) = log (Nat.factorial n) -
      log (Nat.factorial h) - log (Nat.factorial (n-h)):=by
    have hu:(0:ℝ) < n.choose h:=by exact_mod_cast Nat.choose_pos ha
    have hv:(0:ℝ) < Nat.factorial h:=by exact_mod_cast Nat.factorial_pos h
    have hw:(0:ℝ) < Nat.factorial (n-h):=by exact_mod_cast Nat.factorial_pos _
    have eq:=congrArg (fun i:ℕ => log i) (Nat.choose_mul_factorial_mul_factorial ha)
    rw [Nat.cast_mul,Nat.cast_mul,log_mul (mul_pos hu hv).ne' hw.ne',
      log_mul hu.ne' hv.ne'] at eq
    linarith
  rw [hc,dj n n le_rfl,dj h n ha,dj (n-h) n (by omega),
    fc (le_refl n),fc (Nat.sub_le n h),<- sum_sub_distrib,
    <- sum_sub_distrib,<- sum_sub_distrib]
  refine sum_le_sum fun m hm => ?_
  obtain ⟨zd,Dk⟩:=mem_Icc.mp hm
  rw [if_pos Dk]
  have wH:0 <= vonMangoldt m:=vonMangoldt_nonneg
  by_cases wI:m <= n-h
  · have hdiv:((h/m:ℕ):ℝ) + (( (n-h)/m:ℕ):ℝ) <= ((n/m:ℕ):ℝ):=by
      exact_mod_cast (show h/m + (n-h)/m <= n/m from
        Nat.div_add_div_le_add_div.trans_eq (by rw [Nat.add_sub_of_le ha]))
    rw [if_pos wI]
    linarith only [mul_le_mul_of_nonneg_left hdiv wH]
  · have hdiv:(1:ℝ) <= ((n/m:ℕ):ℝ):=by exact_mod_cast Nat.div_pos Dk zd
    rw [if_neg wI,Nat.div_eq_of_lt (by omega:h < m),
      Nat.div_eq_of_lt (by omega:n-h < m),Nat.cast_zero]
    linarith only [mul_le_mul_of_nonneg_left hdiv wH]
lemma l0 (n:ℕ) : Chebyshev.psi n <= 1.42 * (n:ℝ):=by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h:n < 2
    · rw [Chebyshev.psi_eq_zero_of_lt_two (by exact_mod_cast h)]
      positivity
    let j:=n/2
    have hj:j <= n-j:=by dsimp [j]; omega
    have tw:j <= n:=by omega
    have bG:n-j < n:=by dsimp [j]; omega
    have choose:n.choose j <= 2 ^ (2*j):=by
      have hh:=Nat.choose_succ_le_two_pow (n-1) j
      rw [Nat.sub_add_cancel (by omega:1 <= n)] at hh
      exact hh.trans (Nat.pow_le_pow_right (by decide) (by dsimp [j]; omega))
    have Eb:(0:ℝ) < n.choose j:=by exact_mod_cast Nat.choose_pos tw
    have dN:=Real.log_le_log Eb (show (n.choose j:ℝ) <= (2:ℝ)^(2*j) by
      exact_mod_cast choose)
    rw [Real.log_pow,Nat.cast_mul,Nat.cast_ofNat] at dN
    have step:=rl hj
    have pQ:=ih (n-j) bG
    rw [Nat.cast_sub tw] at pQ step
    have h2:log 2 <= 0.71:=by linarith [Real.log_two_lt_d9]
    linarith only [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) j),dN,pQ,step]
lemma tA (x:ℝ) (hx:0 <= x) : Chebyshev.psi x <= 1.42 * x:=by
  rw [Chebyshev.psi_eq_psi_coe_floor x]
  exact (l0 ⌊x⌋₊).trans (mul_le_mul_of_nonneg_left (Nat.floor_le hx) (by norm_num))
end Mert
namespace Mert
structure Coeff where
  d:ℕ
  p:ℕ
  m:ℕ
structure Cut where
  t:ℕ
  p:ℕ
  m:ℕ
def AA:List Coeff:=[
  ⟨1,9999999999999,0⟩,
  ⟨2,0,5000000000000⟩,
  ⟨3,0,3333333333333⟩,
  ⟨5,0,2000000000000⟩,
  ⟨6,1666666666667,0⟩,
  ⟨7,0,1428571428571⟩,
  ⟨10,1000000000000,0⟩,
  ⟨11,0,909090909091⟩,
  ⟨13,0,769230769231⟩,
  ⟨14,714285714286,0⟩,
  ⟨15,666666666667,0⟩,
  ⟨17,0,588235294118⟩,
  ⟨19,0,526315789474⟩,
  ⟨21,476190476190,0⟩,
  ⟨22,454545454545,0⟩,
  ⟨23,0,434782608696⟩,
  ⟨26,384615384615,0⟩,
  ⟨29,0,344827586207⟩,
  ⟨30,0,333333333333⟩,
  ⟨31,0,322580645161⟩,
  ⟨33,303030303030,0⟩,
  ⟨34,294117647059,0⟩,
  ⟨35,285714285714,0⟩,
  ⟨37,0,270270270270⟩,
  ⟨38,263157894737,0⟩,
  ⟨39,256410256410,0⟩,
  ⟨41,0,243902439024⟩,
  ⟨42,0,238095238095⟩,
  ⟨43,0,232558139535⟩,
  ⟨46,217391304348,0⟩,
  ⟨47,0,212765957447⟩,
  ⟨51,196078431373,0⟩,
  ⟨53,0,188679245283⟩,
  ⟨55,181818181818,0⟩,
  ⟨57,172022981140,0⟩,
  ⟨58,172471684889,0⟩,
  ⟨59,0,166133801858⟩,
  ⟨60,0,3247634269⟩,
  ⟨61,0,160686791961⟩,
  ⟨62,161290322581,0⟩,
  ⟨65,150844552477,0⟩,
  ⟨66,0,151470351495⟩,
  ⟨67,0,146296929994⟩,
  ⟨69,142137315241,0⟩,
  ⟨70,0,142857142857⟩,
  ⟨71,0,138054849431⟩,
  ⟨73,0,136986301370⟩,
  ⟨74,135135135135,0⟩,
  ⟨77,127330313327,0⟩,
  ⟨78,0,128172978629⟩,
  ⟨79,0,124074611514⟩,
  ⟨82,121724928059,0⟩,
  ⟨83,0,120255636258⟩,
  ⟨85,115343504284,0⟩,
  ⟨86,118582624307,0⟩,
  ⟨87,114540638755,0⟩,
  ⟨88,0,3412004226⟩,
  ⟨89,0,108545656355⟩,
  ⟨91,109890109890,0⟩,
  ⟨93,100662066550,0⟩,
  ⟨94,106455239936,0⟩,
  ⟨95,42845586362,0⟩,
  ⟨97,0,99993325873⟩,
  ⟨98,0,358462563⟩,
  ⟨101,0,94083544786⟩,
  ⟨102,0,101674909164⟩,
  ⟨103,0,31908910946⟩,
  ⟨105,0,95238095238⟩,
  ⟨106,48955410837,0⟩,
  ⟨107,0,48073732121⟩,
  ⟨109,0,91743119266⟩,
  ⟨110,0,90909090909⟩,
  ⟨111,90090090090,0⟩,
  ⟨113,0,88495575221⟩,
  ⟨114,0,86011490570⟩,
  ⟨115,86956521739,0⟩,
  ⟨116,0,28945893⟩,
  ⟨118,75614673610,0⟩,
  ⟨119,45370337259,0⟩,
  ⟨120,47739320640,0⟩,
  ⟨122,80343395980,0⟩,
  ⟨123,27160634197,0⟩,
  ⟨124,5776858874,0⟩,
  ⟨126,0,231118685⟩,
  ⟨127,0,30145718858⟩,
  ⟨129,2895911982,0⟩,
  ⟨130,0,74852631445⟩,
  ⟨131,0,2282054793⟩,
  ⟨132,0,22400010⟩,
  ⟨133,22745945448,0⟩,
  ⟨134,72286555795,0⟩,
  ⟨135,0,9054668262⟩,
  ⟨136,0,8451988002⟩,
  ⟨137,0,2978439714⟩,
  ⟨138,0,77620244304⟩,
  ⟨139,0,64594530433⟩,
  ⟨141,70921985816,0⟩,
  ⟨142,69027424716,0⟩,
  ⟨143,24641783275,0⟩,
  ⟨144,45288286655,0⟩,
  ⟨145,2519963665,0⟩,
  ⟨146,69830980623,0⟩,
  ⟨149,0,2006370321⟩,
  ⟨151,0,66225165563⟩,
  ⟨152,0,10536733808⟩,
  ⟨154,0,53128422856⟩,
  ⟨155,3034442241,0⟩,
  ⟨156,0,324520623⟩,
  ⟨157,0,1904134891⟩,
  ⟨158,34404853840,0⟩,
  ⟨159,40361273472,0⟩,
  ⟨160,21111058906,0⟩,
  ⟨161,31649353326,0⟩,
  ⟨163,0,1834044036⟩,
  ⟨165,0,68262517391⟩,
  ⟨166,9807295957,0⟩,
  ⟨167,0,1790114837⟩,
  ⟨169,0,19202557393⟩,
  ⟨170,0,38469194749⟩,
  ⟨172,0,41646548⟩,
  ⟨173,0,57775060479⟩,
  ⟨174,0,57289616639⟩,
  ⟨175,9365493458,0⟩,
  ⟨176,1653089721,0⟩,
  ⟨177,53629630658,0⟩,
  ⟨180,0,17789239320⟩,
  ⟨181,0,36477465163⟩,
  ⟨182,0,54994545333⟩,
  ⟨183,53464888305,0⟩,
  ⟨185,3627728000,0⟩,
  ⟨187,436859643,0⟩,
  ⟨190,0,28025271681⟩,
  ⟨191,0,3142198766⟩,
  ⟨192,0,41601174523⟩,
  ⟨193,0,138747007⟩,
  ⟨195,0,528542138⟩,
  ⟨197,0,50510149530⟩,
  ⟨198,0,56766923⟩,
  ⟨199,0,50292671529⟩,
  ⟨200,0,41003155⟩,
  ⟨201,48725046148,0⟩,
  ⟨202,47001575182,0⟩,
  ⟨203,49221280623,0⟩,
  ⟨204,1778431941,0⟩,
  ⟨205,48741455675,0⟩,
  ⟨207,16769673826,0⟩,
  ⟨209,47464028908,0⟩,
  ⟨210,496939046,0⟩,
  ⟨212,22655602960,0⟩,
  ⟨213,45982121351,0⟩,
  ⟨215,29753550387,0⟩,
  ⟨217,2545694863,0⟩,
  ⟨218,45713515435,0⟩,
  ⟨221,25003629058,0⟩,
  ⟨222,0,44405156612⟩,
  ⟨223,0,26635902345⟩,
  ⟨224,0,15236950659⟩,
  ⟨225,0,312173778⟩,
  ⟨226,44092940960,0⟩,
  ⟨227,0,11296320156⟩,
  ⟨228,0,582705614⟩,
  ⟨230,0,39944964302⟩,
  ⟨231,0,18181652775⟩,
  ⟨235,23142263390,0⟩,
  ⟨238,0,16403921465⟩,
  ⟨239,0,35197203886⟩,
  ⟨240,0,11166528024⟩,
  ⟨242,0,36333162⟩,
  ⟨243,0,36035349⟩,
  ⟨244,0,35741183⟩,
  ⟨245,0,35450604⟩,
  ⟨246,0,13540050169⟩,
  ⟨247,16596753632,0⟩,
  ⟨248,20931167095,0⟩,
  ⟨252,0,61771563⟩,
  ⟨255,0,11520614530⟩,
  ⟨257,0,11116598050⟩,
  ⟨258,0,2247782122⟩,
  ⟨261,0,878255148⟩,
  ⟨263,0,162820838⟩,
  ⟨264,0,7712025192⟩,
  ⟨266,0,5636234671⟩,
  ⟨267,33556589778,0⟩,
  ⟨268,305011650,0⟩,
  ⟨271,0,5901459977⟩,
  ⟨273,0,20259886179⟩,
  ⟨275,0,36140192398⟩,
  ⟨276,4259925080,0⟩,
  ⟨278,2149271860,0⟩,
  ⟨279,0,3554479997⟩,
  ⟨281,0,125202793⟩,
  ⟨282,0,53880501560⟩,
  ⟨283,0,17199061609⟩,
  ⟨284,0,128034997⟩,
  ⟨285,0,13725878698⟩,
  ⟨286,0,12447145295⟩,
  ⟨287,11825525565,0⟩,
  ⟨290,0,1394360909⟩,
  ⟨293,0,1830889060⟩,
  ⟨295,32873109387,0⟩,
  ⟨298,886878538,0⟩,
  ⟨299,33329284808,0⟩,
  ⟨300,534763258,0⟩,
  ⟨301,33108587790,0⟩,
  ⟨302,14927321323,0⟩,
  ⟨303,26187308909,0⟩,
  ⟨313,0,32006220866⟩,
  ⟨317,0,17192588437⟩,
  ⟨318,0,5154724538⟩,
  ⟨319,20590025627,0⟩,
  ⟨323,0,20462662193⟩,
  ⟨324,0,107321478⟩,
  ⟨328,16202610428,0⟩,
  ⟨330,4210567447,0⟩,
  ⟨331,0,16921540139⟩,
  ⟨332,25034603481,0⟩,
  ⟨334,9950201923,0⟩,
  ⟨335,29118481459,0⟩,
  ⟨336,10167446885,0⟩,
  ⟨339,0,17294425⟩,
  ⟨342,270048563,0⟩,
  ⟨343,268478513,0⟩,
  ⟨346,12366901122,0⟩,
  ⟨354,0,5959522084⟩,
  ⟨359,4727084387,0⟩,
  ⟨362,13416593665,0⟩,
  ⟨367,0,22203008786⟩,
  ⟨368,0,76316371⟩,
  ⟨369,0,9252116940⟩,
  ⟨370,0,2294081714⟩,
  ⟨383,0,11472826639⟩,
  ⟨385,0,4805306372⟩,
  ⟨387,23959893941,0⟩,
  ⟨391,25507834747,0⟩,
  ⟨392,22346903,0⟩,
  ⟨394,25338875402,0⟩,
  ⟨401,0,7123940578⟩,
  ⟨402,0,24139187716⟩,
  ⟨406,0,19557304735⟩,
  ⟨407,0,59697668⟩,
  ⟨413,0,3170000155⟩,
  ⟨415,21827981597,0⟩,
  ⟨416,6269936578,0⟩,
  ⟨426,0,22644560019⟩,
  ⟨429,0,16797403963⟩,
  ⟨431,0,3809313558⟩,
  ⟨432,0,6605259408⟩,
  ⟨433,0,23149834254⟩,
  ⟨434,0,1327739919⟩,
  ⟨435,0,814250579⟩,
  ⟨439,0,1876223152⟩,
  ⟨440,0,7808653399⟩,
  ⟨444,0,386818592⟩,
  ⟨445,17015397193,0⟩,
  ⟨448,5504021485,0⟩,
  ⟨450,44891368,0⟩,
  ⟨461,0,14303877691⟩,
  ⟨463,0,16236636063⟩,
  ⟨464,0,104593674⟩,
  ⟨467,0,21362893076⟩,
  ⟨469,9109656683,0⟩,
  ⟨471,533200551,0⟩,
  ⟨472,1761974973,0⟩,
  ⟨473,21040993698,0⟩,
  ⟨474,9110585767,0⟩,
  ⟨481,3541149500,0⟩,
  ⟨491,0,14098263814⟩,
  ⟨492,0,75457071⟩,
  ⟨503,0,1199569363⟩,
  ⟨505,12669514065,0⟩,
  ⟨511,19397297421,0⟩,
  ⟨513,293928169,0⟩,
  ⟨514,5473046745,0⟩,
  ⟨515,6242136509,0⟩,
  ⟨525,0,2715070473⟩,
  ⟨531,0,27618298525⟩,
  ⟨543,12114436740,0⟩,
  ⟨544,2544164427,0⟩,
  ⟨551,12555599558,0⟩,
  ⟨553,7802030132,0⟩,
  ⟨556,14156552890,0⟩,
  ⟨566,8537810719,0⟩,
  ⟨567,5729865983,0⟩,
  ⟨568,2990472872,0⟩,
  ⟨569,10202129,0⟩,
  ⟨570,16265824083,0⟩,
  ⟨573,999213626,0⟩,
  ⟨595,0,18687746531⟩,
  ⟨596,0,7131023992⟩,
  ⟨599,0,9637445561⟩,
  ⟨600,0,50685417975⟩]
def TT:List Cut:=[
  ⟨1,10000000,10000000⟩,
  ⟨57,198100000000,0⟩,
  ⟨88,141330000000,0⟩,
  ⟨93,305860000000,0⟩,
  ⟨95,5998880000000,0⟩,
  ⟨96,69210000000,0⟩,
  ⟨129,2987670000000,0⟩,
  ⟨175,0,1648320000000⟩,
  ⟨217,7004230000000,0⟩,
  ⟨218,111240000000,0⟩,
  ⟨219,10122450000000,0⟩,
  ⟨220,122450000000,0⟩,
  ⟨221,4616890000000,0⟩,
  ⟨241,0,488290000000⟩,
  ⟨271,0,4847690000000⟩,
  ⟨273,0,3378850000000⟩,
  ⟨330,10000000,0⟩,
  ⟨442,0,1228350000000⟩,
  ⟨443,0,10048730000000⟩,
  ⟨444,0,18990000000⟩,
  ⟨449,0,907910000000⟩,
  ⟨546,4246610000000,0⟩,
  ⟨550,574370000000,0⟩,
  ⟨551,3153700000000,0⟩,
  ⟨553,5368360000000,0⟩,
  ⟨554,81260000000,0⟩,
  ⟨656,0,5073020000000⟩,
  ⟨659,0,102540000000⟩,
  ⟨803,10000000,0⟩,
  ⟨927,390940000000,0⟩,
  ⟨928,97610000000,0⟩,
  ⟨990,4597790000000,0⟩,
  ⟨1049,0,8002550000000⟩,
  ⟨1051,0,377060000000⟩,
  ⟨1053,0,25770000000⟩,
  ⟨1054,0,34300000000⟩,
  ⟨1055,0,34300000000⟩,
  ⟨1105,0,3363070000000⟩,
  ⟨1273,889220000000,0⟩,
  ⟨1274,84260000000,0⟩,
  ⟨1391,4392360000000,0⟩,
  ⟨1392,91840000000,0⟩,
  ⟨1393,10055370000000,0⟩,
  ⟨1394,65700000000,0⟩,
  ⟨1395,1207770000000,0⟩,
  ⟨1396,47980000000,0⟩,
  ⟨1397,3879220000000,0⟩,
  ⟨1398,50720000000,0⟩,
  ⟨1403,8389140000000,0⟩,
  ⟨1404,104660000000,0⟩,
  ⟨1405,91760000000,0⟩,
  ⟨1406,56570000000,0⟩,
  ⟨1415,868690000000,0⟩,
  ⟨1417,2775280000000,0⟩,
  ⟨1418,58710000000,0⟩,
  ⟨1511,0,10000000⟩,
  ⟨2383,0,10000000⟩,
  ⟨2651,10000000,0⟩,
  ⟨3361,0,1674540000000⟩,
  ⟨3371,0,994580000000⟩,
  ⟨3373,0,9992830000000⟩,
  ⟨3374,0,15480000000⟩,
  ⟨3540,0,8040450000000⟩,
  ⟨3541,0,10019850000000⟩,
  ⟨3542,0,6739950000000⟩,
  ⟨3543,0,21750000000⟩,
  ⟨3544,0,21750000000⟩,
  ⟨3545,0,21750000000⟩,
  ⟨3546,0,54780000000⟩,
  ⟨3547,0,10024570000000⟩,
  ⟨3548,0,24580000000⟩,
  ⟨3549,0,1248740000000⟩,
  ⟨3550,0,24930000000⟩,
  ⟨5634,9991150000000,0⟩,
  ⟨9605,1939670000000,0⟩,
  ⟨9606,9910000000,0⟩,
  ⟨9607,9920000000,0⟩,
  ⟨9608,9910000000,0⟩,
  ⟨9609,9910000000,0⟩,
  ⟨9612,260290000000,0⟩,
  ⟨28259,4500840000000,0⟩,
  ⟨28260,3448390000000,0⟩,
  ⟨28268,431320000000,0⟩,
  ⟨28269,3670000000,0⟩,
  ⟨28270,47500000000,0⟩,
  ⟨28271,3680000000,0⟩,
  ⟨50001,748035600000000,763499700000000⟩]
noncomputable def Coeff.b (c:Coeff) : ℝ:=((c.p:ℝ) - c.m) / 10000000000000
noncomputable def G (x:ℝ) : ℝ:=(AA.map fun c => c.b * H (x / c.d)).sum
noncomputable def C:ℝ:=-(AA.map fun c => c.b * Real.log (c.d:ℝ)).sum
noncomputable def E (v:Cut -> ℕ) (x:ℝ) : ℝ :=
  (TT.map fun z => if (z.t:ℝ) <= x then (v z:ℝ) / 10000000000000 else 0).sum
end Mert
namespace Mert
noncomputable def Q:ℝ:=(AA.map fun c => c.b * Real.log (c.d:ℝ)^2 / 2).sum
noncomputable def err (x:ℝ) : ℝ:=(AA.map fun c => ((c.d:ℝ) * |c.b|) * (Real.log x - Real.log c.d)).sum
end Mert
namespace Mert
set_option maxRecDepth 4096 in
lemma fU:∀ c ∈ AA,1 <= c.d ∧ c.d <= 600:=by decide +kernel
set_option maxRecDepth 4096 in
lemma d6:∀ z ∈ TT,1 <= z.t ∧ z.t <= 50001:=by decide +kernel
set_option maxRecDepth 4096 in
lemma vb:(AA.map Coeff.p).sum = (AA.map Coeff.m).sum:=by decide +kernel
set_option maxRecDepth 4096 in
lemma fW:(AA.map fun c => c.d * (c.p + c.m)).sum <= 1669600000000000 :=
  by decide +kernel
set_option maxRecDepth 4096 in
lemma c5:(TT.map Cut.p).sum = 852000000000000 ∧
    (TT.map Cut.m).sum = 852000000000000:=by decide +kernel
lemma mS:(AA.map Coeff.b).sum = 0:=by
  have h (A:List Coeff) : (A.map Coeff.b).sum =
      ((A.map Coeff.p).sum - ((A.map Coeff.m).sum:ℝ)) / 10000000000000:=by
    induction A with
    | nil => simp
    | cons c A ih =>
      simp only [List.map_cons,List.sum_cons,Nat.cast_add,ih,Coeff.b]
      ring
  rw [h,vb,sub_self,zero_div]
lemma wZ:(AA.map fun c => (c.d:ℝ) * |c.b|).sum <= 166.96:=by
  have h (A:List Coeff) : (A.map fun c => (c.d:ℝ) * |c.b|).sum <=
      (↑((A.map fun c => c.d * (c.p + c.m)).sum:ℕ) : ℝ) / 10000000000000:=by
    induction A with
    | nil => simp
    | cons c A ih =>
      simp only [List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul]
      rw [add_div]
      apply add_le_add _ ih
      rw [Coeff.b,abs_div,abs_of_pos (show (0:ℝ)<10000000000000 by norm_num),
          mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply div_le_div_of_nonneg_right _ (by norm_num)
      simpa only [Nat.abs_cast] using abs_sub ((c.p:ℝ)) c.m
  refine (h AA).trans ?_
  rw [div_le_iff₀ (by norm_num)]
  rw [show (166.96:ℝ) * 10000000000000 = 1669600000000000 by norm_num]
  exact_mod_cast fW
lemma eV (T:List Cut) (v:Cut -> ℕ) (ht:∀ z ∈ T,1 <= z.t) :
    (T.map (fun z => ((v z:ℝ) / 10000000000000) / z.t)).sum <=
      (↑((T.map fun z => v z / z.t + 1).sum:ℕ) : ℝ) / 10000000000000:=by
  induction T with
  | nil => simp
  | cons z T ih =>
    have hz:=ht z (by simp)
    have bG:v z < (v z / z.t + 1) * z.t:=by
      rw [Nat.add_mul,one_mul,Nat.mul_comm (v z / z.t)]
      have hl:=Nat.mod_lt (v z) hz
      have he:=Nat.mod_add_div (v z) z.t
      omega
    have hr:(v z:ℝ) <= (↑(v z / z.t + 1:ℕ):ℝ) * z.t:=by exact_mod_cast bG.le
    simp only [List.map_cons,List.sum_cons,Nat.cast_add]
    rw [add_div]
    refine add_le_add ?_ (ih fun t th => ht t (by simp [th]))
    rw [div_right_comm]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [div_le_iff₀ (show (0:ℝ)<z.t by exact_mod_cast hz)]
    simpa only [Nat.cast_add] using hr
set_option maxRecDepth 4096 in
lemma Bw:(TT.map fun z => ((z.p:ℝ) / 10000000000000) / z.t).sum <= 0.0267:=by
  refine (eV TT Cut.p (fun z hz => (d6 z hz).1)).trans ?_
  rw [div_le_iff₀ (by norm_num)]
  rw [show (0.0267:ℝ) * 10000000000000 = 267000000000 by norm_num]
  exact_mod_cast (show (TT.map fun z => z.p / z.t + 1).sum <= 267000000000 by decide +kernel)
set_option maxRecDepth 4096 in
lemma Bx:(TT.map fun z => ((z.m:ℝ) / 10000000000000) / z.t).sum <= 0.0118:=by
  refine (eV TT Cut.m (fun z hz => (d6 z hz).1)).trans ?_
  rw [div_le_iff₀ (by norm_num)]
  rw [show (0.0118:ℝ) * 10000000000000 = 118000000000 by norm_num]
  exact_mod_cast (show (TT.map fun z => z.m / z.t + 1).sum <= 118000000000 by decide +kernel)
def bu (v:Cut -> ℕ) (k:ℕ) : ℕ :=
  (TT.map fun z => if z.t <= k then v z else 0).sum
lemma rn (v:Cut -> ℕ) {x:ℝ} (hx:0 <= x) :
    E v x = (bu v ⌊x⌋₊:ℝ) / 10000000000000:=by
  unfold E bu
  suffices h:∀ T:List Cut,(T.map fun z => if (z.t:ℝ) <= x then
      (v z:ℝ)/10000000000000 else 0).sum =
      (↑((T.map fun z => if z.t <= ⌊x⌋₊ then v z else 0).sum:ℕ):ℝ)/10000000000000 from h TT
  intro T
  induction T with
  | nil => simp
  | cons z T ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,Nat.le_floor_iff hx,ih]
    rw [add_div]
    split <;> simp_all only [Nat.cast_zero,zero_div]
lemma Bz {x:ℝ} (hx:50001 <= x) : E Cut.p x = 85.2 ∧ E Cut.m x = 85.2:=by
  have ey:0 <= x:=by linarith
  have he (v:Cut -> ℕ) : bu v ⌊x⌋₊ = (TT.map v).sum:=by
    unfold bu
    congr 1
    apply List.map_congr_left
    intro z hz
    rw [if_pos ((d6 z hz).2.trans ((Nat.le_floor_iff ey).mpr (by norm_cast)))]
  rw [rn Cut.p ey,rn Cut.m ey,he,he,c5.1,c5.2]
  norm_num
end Mert
namespace Mert
open Finset Chebyshev ArithmeticFunction
private lemma mT (x t h:ℝ) (hx:0 <= x) (ht:1 <= t) :
    (∑ m ∈ Icc 1 ⌊x⌋₊,vonMangoldt m * (if t <= x / m then h else 0)) =
      psi (x / t) * h:=by
  have Dl:0 < t:=by linarith
  have hf:(Icc 1 ⌊x⌋₊).filter (fun m:ℕ => t <= x / (m:ℝ)) = Icc 1 ⌊x / t⌋₊:=by
    ext m
    simp only [mem_filter,mem_Icc]
    by_cases hm:0 < m
    · have wI:(0:ℝ) < m:=by exact_mod_cast hm
      have FT:x / t <= x:=div_le_self hx ht
      rw [le_div_iff₀ wI,mul_comm t,<- le_div_iff₀ Dl,
        <- Nat.le_floor_iff (div_nonneg hx Dl.le)]
      have:=Nat.floor_mono FT
      omega
    · omega
  unfold psi
  rw [<- Icc_add_one_left_eq_Ioc,zero_add,<- hf,Finset.sum_mul,Finset.sum_filter]
  simp only [mul_ite,mul_zero]
private lemma l1 (v:Cut -> ℕ) (x:ℝ) (hx:0 <= x)
    (vd:∀ y:ℝ,0 <= y -> psi y <= 1.42 * y)
    (T:List Cut) (hb:∀ z ∈ T,1 <= z.t) :
    (∑ m ∈ Icc 1 ⌊x⌋₊,vonMangoldt m *
      (T.map fun z => if (z.t:ℝ) <= x / m then (v z:ℝ) / 10000000000000 else 0).sum)
      <= 1.42 * x * (T.map fun z => ((v z:ℝ) / 10000000000000) / z.t).sum:=by
  induction T with
  | nil => simp
  | cons z T ih =>
    have ht:(1:ℝ) <= z.t:=by exact_mod_cast hb z List.mem_cons_self
    simp only [List.map_cons,List.sum_cons,mul_add,Finset.sum_add_distrib]
    refine add_le_add ?_ (ih (fun u hu => hb u (List.mem_cons_of_mem _ hu)))
    rw [mT _ _ _ hx ht]
    have h:=vd (x / z.t) (div_nonneg hx (Nat.cast_nonneg _))
    exact (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq (by ring)
lemma ve (v:Cut -> ℕ) (x:ℝ) (hx:1 <= x)
    (hb:∀ z ∈ TT,1 <= z.t ∧ z.t <= 50001)
    (vd:∀ x:ℝ,0 <= x -> Chebyshev.psi x <= 1.42 * x) :
    (∑ m ∈ Finset.Icc 1 ⌊x⌋₊,ArithmeticFunction.vonMangoldt m * E v (x/m)) <=
      1.42 * x * (TT.map fun z => ((v z:ℝ) / 10000000000000) / z.t).sum :=
  l1 v x (zero_le_one.trans hx) vd TT (fun z hz => (hb z hz).1)
end Mert
namespace Mert
open Real Finset
private lemma eA {α:Type} (l:List α) (f g h:α -> ℝ)
    (hh:∀ a ∈ l,|f a - g a| <= h a) :
    |(l.map f).sum - (l.map g).sum| <= (l.map h).sum:=by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.forall_mem_cons] at hh
    simp only [List.map_cons,List.sum_cons]
    rw [add_sub_add_comm]
    exact (abs_add_le ..).trans (add_le_add hh.1 (ih hh.2))
private lemma j6 {α:Type} (l:List α) (f g h:α -> ℝ) (u v:ℝ) :
    (l.map fun c => f c * u - g c * v + h c).sum =
      (l.map f).sum * u - (l.map g).sum * v + (l.map h).sum:=by
  induction l with
  | nil => simp
  | cons c t ih => simp only [List.map_cons,List.sum_cons,ih]; ring
private lemma lS {α:Type} (l:List α) (f:α -> ℝ) (v:ℝ) :
    (l.map fun c => v * f c).sum = v * (l.map f).sum:=by
  induction l with
  | nil => simp
  | cons c t ih => simp only [List.map_cons,List.sum_cons,ih,mul_add]
private lemma pb {x:ℝ} (hx:50001 <= x) :
    x * |C - G x| <= 85.2:=by
  obtain ⟨a,ha⟩:=D9
  let f:=fun c:Coeff => c.b * H (x / c.d)
  let g:=fun c:Coeff => c.b * (log x + a) - c.b * log c.d * 1 + (0:ℝ)
  let h:=fun c:Coeff => 0.51 / x * ((c.d:ℝ) * |c.b|)
  have hp:0 < x:=by linarith
  have he : |(AA.map f).sum - (AA.map g).sum| <= (AA.map h).sum:=by
    apply eA
    intro c hc
    obtain ⟨mU,ze⟩:=fU c hc
    have hd:(0:ℝ) < c.d:=by exact_mod_cast mU
    have mV:(c.d:ℝ) <= 600:=by exact_mod_cast ze
    have he:=ha (x / c.d) ((le_div_iff₀ hd).mpr (by linarith))
    rw [log_div hp.ne' hd.ne'] at he
    change |c.b * H (x / c.d) - (c.b * (log x + a) - c.b * log c.d * 1 + 0)| <=
      0.51 / x * (c.d * |c.b|)
    rw [show c.b * H (x / c.d) - (c.b * (log x + a) - c.b * log c.d * 1 + 0) =
      c.b * (H (x / c.d) - (log x - log c.d) - a) by ring,abs_mul]
    refine (mul_le_mul_of_nonneg_left he (abs_nonneg c.b)).trans_eq ?_
    field_simp
  have eg:(AA.map g).sum = C:=by
    unfold g
    rw [j6 AA Coeff.b (fun c => c.b * log c.d) (fun _ => 0),mS]
    simp [C]
  have eh:(AA.map h).sum <= 0.51 / x * 166.96:=by
    rw [show (AA.map h).sum = _ from lS AA (fun c => (c.d:ℝ) * |c.b|) (0.51 / x)]
    exact mul_le_mul_of_nonneg_left wZ (by positivity)
  rw [eg,abs_sub_comm] at he
  refine (mul_le_mul_of_nonneg_left (he.trans eh) hp.le).trans ?_
  rw [<- mul_assoc,mul_div_cancel₀ _ hp.ne']
  norm_num
lemma df
    (ro:∀ {y:ℝ},1 <= y -> y < 50001 ->
      y * (C - G y) <= E Cut.p y ∧ y * (G y - C) <= E Cut.m y)
    {x:ℝ} (hx:1 <= x) :
    x * (C - G x) <= E Cut.p x ∧ x * (G x - C) <= E Cut.m x:=by
  rcases lt_or_ge x 50001 with h | h
  · exact ro hx h
  obtain ⟨e,f⟩:=Bz h
  rw [e,f]
  have hs:=pb h
  have hp:0 <= x:=by linarith
  rw [<- abs_of_nonneg hp,<- abs_mul,abs_of_nonneg hp] at hs
  constructor <;> linarith only [(abs_le.mp hs).1,(abs_le.mp hs).2]
private lemma rr {y z:ℝ} (hy:500 <= y) (hz:y <= z) :
    log z / z <= log y / y:=by
  have j7:0 < y:=by linarith
  have zf:0 < z:=by linarith
  have FU:1 <= log y:=by
    have:=log_le_log (exp_pos 1) (show exp 1 <= y by linarith [exp_one_lt_d9])
    simpa using this
  have hl:=log_le_sub_one_of_pos (div_pos zf j7)
  rw [log_div zf.ne' j7.ne',le_sub_iff_add_le,le_div_iff₀'] at hl
  · rw [div_le_div_iff₀ zf j7]
    nlinarith only [hl,mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr FU)]
  · exact j7
noncomputable def combined (x:ℝ) : ℝ:=(AA.map fun c => c.b * S (x / c.d)).sum
lemma gu {x:ℝ} (hx:300000 <= x) :
    |combined x - (C * log x + Q)| <= 1.002 / 300000 * err 300000:=by
  obtain ⟨a,ha⟩:=Ea
  let f:=fun c:Coeff => c.b * S (x / c.d)
  let g:=fun c:Coeff => c.b * ((log x)^2/2 + a) -
    (c.b * log (c.d:ℝ)) * log x + c.b * log (c.d:ℝ)^2 / 2
  let h:=fun c:Coeff => 1.002 / 300000 *
    (((c.d:ℝ) * |c.b|) * (log 300000 - log c.d))
  have hp:0 < x:=by linarith
  have he : |(AA.map f).sum - (AA.map g).sum| <= (AA.map h).sum:=by
    apply eA
    intro c hc
    obtain ⟨mU,ze⟩:=fU c hc
    have hd:(0:ℝ) < c.d:=by exact_mod_cast mU
    have mV:(c.d:ℝ) <= 600:=by exact_mod_cast ze
    have Dm:500 <= 300000 / (c.d:ℝ):=(le_div_iff₀ hd).mpr (by linarith)
    have zg:300000 / (c.d:ℝ) <= x / c.d:=div_le_div_of_nonneg_right hx hd.le
    have hh:=ha (x / c.d) (Dm.trans zg)
    rw [mul_div_assoc] at hh
    have hi:=hh.trans (mul_le_mul_of_nonneg_left (rr Dm zg) (by norm_num))
    rw [log_div hp.ne' hd.ne',log_div (by norm_num:(300000:ℝ) ≠ 0) hd.ne'] at hi
    have eq:f c - g c = c.b * (S (x/c.d) - (log x - log c.d)^2/2 - a):=by
      unfold f g
      ring
    rw [eq,abs_mul]
    refine (mul_le_mul_of_nonneg_left hi (abs_nonneg c.b)).trans_eq ?_
    unfold h
    field_simp
  have eg:(AA.map g).sum = C * log x + Q:=by
    unfold g
    rw [j6 AA Coeff.b (fun c => c.b * log c.d)
       (fun c => c.b * log (c.d:ℝ)^2/2),mS]
    simp [C,Q]
  rw [eg] at he
  refine he.trans_eq ?_
  exact lS AA (fun c => ((c.d:ℝ) * |c.b|) * (log 300000 - log c.d)) _
end Mert
namespace Mert
open Finset Real
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
private lemma pc (x:ℝ) (A:List Coeff) :
    (A.map fun c => c.b * S (x/c.d)).sum =
    ∑ m ∈ Icc 1 ⌊x⌋₊,vonMangoldt m / (m:ℝ) *
      (A.map fun c => c.b * H (x/m/c.d)).sum:=by
  induction A with
  | nil => simp
  | cons c A ih =>
    have he:S (x/c.d) = ∑ m ∈ Icc 1 ⌊x⌋₊,vonMangoldt m / (m:ℝ) * H (x/m/c.d):=by
      have hw:=eU (fun k => 1 / (k:ℝ)) ⌊x / c.d⌋₊ ⌊x⌋₊ (by
        rw [Nat.floor_div_natCast]
        exact Nat.div_le_self _ _)
      unfold S H
      simp only [mul_one_div] at hw
      rw [hw]
      refine sum_congr rfl fun m _ => ?_
      rw [Nat.floor_div_natCast,Nat.floor_div_natCast,Nat.floor_div_natCast,
        Nat.div_right_comm ⌊x⌋₊ m c.d,mul_sum,mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [Nat.cast_mul]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    simp only [List.map_cons,List.sum_cons,mul_add,sum_add_distrib,ih,he]
    rw [add_left_inj,mul_sum]
    exact sum_congr rfl fun m _ => mul_left_comm _ _ _
private lemma eB (x:ℝ) (hx:1 <= x) (v:Cut -> ℕ)
    (u:ℝ) (h:(TT.map fun z => ((v z:ℝ) / 10000000000000) / z.t).sum <= u)
    (f:ℝ -> ℝ) (hf:∀ t:ℝ,1 <= t -> t * f t <= E v t) :
    (∑ m ∈ Icc 1 ⌊x⌋₊,vonMangoldt m / (m:ℝ) * f (x/m)) <= 1.42 * u:=by
  have hp:0 < x:=by linarith
  apply le_of_mul_le_mul_left _ hp
  rw [mul_sum]
  calc
    _ <= ∑ m ∈ Icc 1 ⌊x⌋₊,vonMangoldt m * E v (x/m):=by
      refine sum_le_sum fun m hm => ?_
      obtain ⟨hl,hu⟩:=mem_Icc.mp hm
      have zd:(0:ℝ) < m:=by exact_mod_cast hl
      rw [show x * (vonMangoldt m / (m:ℝ) * f (x/m)) =
        vonMangoldt m * (x / m * f (x/m)) by ring]
      exact mul_le_mul_of_nonneg_left (hf _ ((one_le_div zd).mpr
        (Nat.le_floor_iff hp.le |>.mp hu))) vonMangoldt_nonneg
    _ <= _:=(ve v x hx d6 tA).trans
      ((mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring))
lemma rt
    (hc:(0.999999999 <= C ∧ C <= 1.000000001) ∧
      (-0.00233 <= Q + C * 0.57722 ∧ Q + C * 0.57722 <= -0.00232) ∧
      1.002 / 300000 * err 300000 <= 0.00436)
    (ro:∀ {y:ℝ},1 <= y -> y < 50001 ->
      y * (C - G y) <= E Cut.p y ∧ y * (G y - C) <= E Cut.m y)
    (x:ℝ) (hx:300000 <= x) :
    -0.024 <= M x - log x + 0.57722 ∧ M x - log x + 0.57722 <= 0.040:=by
  have Dn:1 <= x:=by linarith only [hx]
  have hi:=eB x Dn Cut.p _ Bw (fun t => C - G t)
    (fun _ ht => (df ro ht).1)
  have lo:=eB x Dn Cut.m _ Bx (fun t => G t - C)
    (fun _ ht => (df ro ht).2)
  have he:combined x = ∑ m ∈ Icc 1 ⌊x⌋₊,vonMangoldt m / (m:ℝ) * G (x/m) :=
    pc x AA
  simp only [mul_sub,sum_sub_distrib,<- he,<- sum_mul] at hi lo
  change M x * C - combined x <= _ at hi
  change combined x - M x * C <= _ at lo
  obtain ⟨⟨mU,_⟩,⟨y5,FV⟩,zh⟩:=hc
  obtain ⟨ha,hb⟩:=abs_le.mp ((gu hx).trans zh)
  have hp:0 < C:=by linarith only [mU]
  constructor
  · apply le_of_mul_le_mul_left _ hp
    linarith only [mU,y5,ha,lo]
  · apply le_of_mul_le_mul_left _ hp
    linarith only [mU,FV,hb,hi]
end Mert
namespace Mert
open Finset Real ArithmeticFunction
private lemma vf (p:ℕ) (hp:Nat.Prime p) (S:Finset ℕ)
    (hs:∀ n ∈ S,IsPrimePow n ∧ n.minFac = p)
    (D:ℝ) (hd:0 < D) (hl:∀ n ∈ S,D <= n) :
    (∑ n ∈ S,vonMangoldt n / (n:ℝ)) <=
      (p:ℝ) / (p - 1:ℝ) * (log (p:ℝ) / D):=by
  have sU:(1:ℝ) < p:=by exact_mod_cast hp.one_lt
  have dN:=Real.log_nonneg sU.le
  have kX:0 < (p:ℝ):=by linarith
  have pR:0 < (p:ℝ) - 1:=by linarith
  induction S using Finset.induction_on_min generalizing D with
  | empty => rw [sum_empty]; positivity
  | insert a S hm ih =>
    have ha:=mem_insert_self a S
    obtain ⟨Dp,sZ⟩:=hs a ha
    have Dq:=hl a ha
    have wz:∀ n ∈ S,IsPrimePow n ∧ n.minFac = p :=
      fun n hn => hs n (mem_insert_of_mem hn)
    have mh:∀ n ∈ S,D * p <= (n:ℝ):=by
      intro n hn
      obtain ⟨FW,FX⟩:=wz n hn
      have ea:=Dp.minFac_pow_factorization_eq
      have en:=FW.minFac_pow_factorization_eq
      rw [sZ] at ea
      rw [FX] at en
      have bG:p ^ a.factorization p < p ^ n.factorization p:=by
        rw [ea,en]; exact hm n hn
      have hle:=Nat.pow_le_pow_right hp.pos
        (Nat.succ_le_of_lt ((Nat.pow_lt_pow_iff_right hp.one_lt).mp bG))
      rw [pow_succ,ea,en] at hle
      exact (mul_le_mul_of_nonneg_right Dq kX.le).trans (by exact_mod_cast hle)
    have BA:=ih wz (D * p) (mul_pos hd kX) mh
    rw [sum_insert (fun h => (hm a h).false),vonMangoldt_apply,if_pos Dp,sZ]
    refine (add_le_add (div_le_div_of_nonneg_left dN hd Dq) BA).trans_eq ?_
    field_simp
    ring
private lemma jd (N:ℕ) : Chebyshev.theta (N:ℝ) <= 1.4 * (N:ℝ):=by
  have h4:Real.log 4 <= (1.4:ℝ):=by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  exact (Chebyshev.theta_le_log4_mul_x (by positivity)).trans
    (mul_le_mul_of_nonneg_right h4 (by positivity))
private noncomputable def a1 (p:ℕ) : ℝ :=
  log (p:ℝ) / (max 547 (p:ℝ))^2
private noncomputable def a7 (N:ℕ) : ℝ :=
  ∑ p ∈ Nat.primesLE N,a1 p
private lemma je (N:ℕ) (hn:547 <= N) :
    a7 (N + 1) - Chebyshev.theta ((N + 1:ℕ) : ℝ) / ((N:ℝ)+1)^2 =
    a7 N - Chebyshev.theta (N:ℝ) / ((N:ℝ)+1)^2:=by
  rw [a7,a7,Chebyshev.theta_eq_sum_primesLE_log,
    Chebyshev.theta_eq_sum_primesLE_log,Nat.primesLE_succ]
  split
  · have hnot:N + 1 ∉ Nat.primesLE N:=fun h => by
      have:=(Nat.mem_primesLE.mp h).1; omega
    have hle:(547:ℝ) <= ((N + 1:ℕ) : ℝ):=by exact_mod_cast (show 547 <= N+1 by omega)
    rw [sum_insert hnot,sum_insert hnot,a1,max_eq_right hle,Nat.cast_add,Nat.cast_one]
    ring
  · rfl
private lemma xb (t b:ℝ) (ht:0 < t) (hb:b <= 1.4*t) :
    b / t^2 - b / (t+1)^2 + 2.8 / (t+1) <= 2.8 / t:=by
  have JC:0 < t+1:=by linarith
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hb (show 0 <= 2*t+1 by linarith)]
private lemma ru (N:ℕ) (hn:547 <= N) :
    a7 N - Chebyshev.theta (N:ℝ) / (N:ℝ)^2 + 2.8 / N <= 2.8 / 547:=by
  induction N,hn using Nat.le_induction with
  | base =>
    have he:a7 547 = Chebyshev.theta (547:ℕ) / ((547:ℕ) : ℝ)^2:=by
      rw [a7,Chebyshev.theta_eq_sum_primesLE_log,Finset.sum_div]
      refine sum_congr rfl ?_
      intro p hp
      have hle:(p:ℝ) <= 547:=by exact_mod_cast (Nat.mem_primesLE.mp hp).1
      rw [a1,max_eq_left hle]; norm_num
    rw [he]; norm_num
  | succ N hn ih =>
    have ht:(0:ℝ) < N:=by exact_mod_cast (show 0 < N by omega)
    have mh:=je N hn
    rw [Nat.cast_add,Nat.cast_one] at mh ⊢
    linarith only [ih,mh,xb (N:ℝ) _ ht (jd N)]
private lemma j8 (N:ℕ) (hn:547 <= N) : a7 N <= 2.8/547:=by
  have ht:(0:ℝ) < N:=by exact_mod_cast (show 0 < N by omega)
  have he:Chebyshev.theta (N:ℝ) / (N:ℝ)^2 <= 2.8 / (N:ℝ):=by
    field_simp
    nlinarith [jd N]
  linarith only [ru N hn,he]
private lemma tB (p:ℕ) (hp:Nat.Prime p) :
    (p:ℝ) / (p - 1:ℝ) * a1 p <=
      1.1 * a1 p + if p <= 10 then a1 p else 0:=by
  have JE : (2:ℝ) <= p:=by exact_mod_cast hp.two_le
  have pR:0 < (p:ℝ) - 1:=by linarith
  have hw:0 <= a1 p:=div_nonneg (Real.log_nonneg (by linarith)) (sq_nonneg _)
  by_cases hs:p <= 10
  · rw [if_pos hs]
    have h:(p:ℝ) / (p - 1:ℝ) <= 2.1:=(div_le_iff₀ pR).mpr (by linarith)
    linarith only [mul_le_mul_of_nonneg_right h hw]
  · have HY:(11:ℝ) <= p:=by exact_mod_cast (show 11 <= p by omega)
    rw [if_neg hs,add_zero]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ pR).mpr (by linarith)) hw
private lemma vg (N:ℕ) (hn:547 <= N) :
    (∑ p ∈ Nat.primesLE N,if p <= 10 then a1 p else 0) <= 14 / (547:ℝ)^2:=by
  have hs:(Nat.primesLE N).filter (· <= 10) = Nat.primesLE 10:=by
    ext p; simp only [mem_filter,Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans (by omega),h.2⟩,h.1⟩⟩
  rw [<- sum_filter,hs]
  calc
    _ = Chebyshev.theta (10:ℕ) / (547:ℝ)^2:=by
      rw [Chebyshev.theta_eq_sum_primesLE_log,Finset.sum_div]
      refine sum_congr rfl ?_
      intro p hp
      have hle:(p:ℝ) <= 547:=by
        have:=(Nat.mem_primesLE.mp hp).1
        exact_mod_cast (show p <= 547 by omega)
      rw [a1,max_eq_left hle]
    _ <= _:=by
      have h:=jd 10
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      norm_num at h ⊢
      exact h
private lemma l2 (N:ℕ) (hn:300000 <= N) (S:Finset ℕ)
    (hs:∀ n ∈ S,(300000 < n ∧ n <= N) ∧ ¬ n.Prime ∧ IsPrimePow n) :
    (∑ n ∈ S,vonMangoldt n / (n:ℝ)) <= 0.006:=by
  have hm:∀ n ∈ S,Nat.minFac n ∈ Nat.primesLE N:=by
    intro n ha
    obtain ⟨⟨hl,hu⟩,_⟩:=hs n ha
    exact Nat.mem_primesLE.mpr ⟨(Nat.minFac_le (by omega:0 < n)).trans hu,
      Nat.minFac_prime (by omega)⟩
  have cz:547 <= N:=by omega
  rw [<- Finset.sum_fiberwise_of_maps_to hm]
  calc
    _ <= ∑ p ∈ Nat.primesLE N,
        (1.1 * a1 p + if p <= 10 then a1 p else 0):=by
      refine sum_le_sum ?_
      intro p hp
      have dy:=(Nat.mem_primesLE.mp hp).2
      refine le_trans ?_ (tB p dy)
      unfold a1
      apply vf p dy
      · intro n hn
        obtain ⟨ha,hp⟩:=mem_filter.mp hn
        exact ⟨(hs n ha).2.2,hp⟩
      · positivity
      · intro n hn
        obtain ⟨ha,hp⟩:=mem_filter.mp hn
        obtain ⟨⟨hl,_⟩,hnot,_⟩:=hs n ha
        rcases le_total (p:ℝ) 547 with hle | sQ
        · rw [max_eq_left hle]
          exact_mod_cast (show 547^2 <= n by omega)
        · rw [max_eq_right sQ,<- hp]
          exact_mod_cast Nat.minFac_sq_le_self (by omega:0 < n) hnot
    _ <= _:=by
      rw [sum_add_distrib,<- mul_sum]
      have h:=j8 N cz
      unfold a7 at h
      linarith only [h,vg N cz]
private lemma tC (x:ℝ) :
    M x - P x = ∑ n ∈ Ioc 0 ⌊x⌋₊,
      if ¬ n.Prime ∧ IsPrimePow n then vonMangoldt n / (n:ℝ) else 0:=by
  have he:Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊:=by
    ext n; rw [mem_Icc,mem_Ioc]; omega
  rw [M,P,he,sum_filter,<- sum_sub_distrib]
  refine sum_congr rfl ?_
  intro n _
  by_cases hp:n.Prime
  · simp [hp,vonMangoldt_apply_prime hp]
  · by_cases pG:IsPrimePow n
    · simp [hp,pG]
    · simp [hp,pG,vonMangoldt_apply]
lemma xc (x:ℝ) (hx:300000 <= x) :
    0 <= (M x - P x) - (M 300000 - P 300000) ∧
    (M x - P x) - (M 300000 - P 300000) <= 0.006:=by
  have zi:⌊(300000:ℝ)⌋₊ = 300000:=by norm_num
  have hN:=Nat.floor_mono hx
  rw [zi] at hN
  rw [tC x,tC 300000,zi,<- sum_Ioc_consecutive _ (Nat.zero_le 300000) hN,
    add_sub_cancel_left,<- sum_filter]
  refine ⟨sum_nonneg (fun _ _ => div_nonneg vonMangoldt_nonneg (by positivity)),
    l2 _ hN _ ?_⟩
  intro n hn
  obtain ⟨hi,hp⟩:=mem_filter.mp hn
  exact ⟨mem_Ioc.mp hi,hp⟩
end Mert
namespace Mert
open Finset Real
private lemma cI {u v:ℝ} (hu:0 < u) (hv:0 < v) :
    (v-u)/v <= log v - log u ∧ log v - log u <= (v-u)/u:=by
  constructor
  · have h:=Real.log_le_sub_one_of_pos (div_pos hu hv)
    rw [Real.log_div hu.ne' hv.ne'] at h
    rw [sub_div,div_self hv.ne']
    linarith only [h]
  · have h:=Real.log_le_sub_one_of_pos (div_pos hv hu)
    rw [Real.log_div hv.ne' hu.ne'] at h
    rw [sub_div,div_self hu.ne']
    exact h
private lemma eW {n:ℝ} (hn:2999 <= n) :
    0 < log n ∧ log n <= log (n+1) ∧ log (n+1) - log n <= 0.00034:=by
  have cz:0 < n:=by linarith
  refine ⟨log_pos (by linarith),log_le_log cz (by linarith),?_⟩
  apply (cI cz (show 0 < n+1 by linarith)).2.trans
  rw [div_le_iff₀ cz]
  linarith
private lemma rz {u v p c:ℝ} (q:ℝ)
    (hu:0 < u) (zj:u <= v) (hd:v-u <= 0.00034)
    (hp : -0.030 <= p-u+c ∧ p-u+c <= 0.040) :
    log v + (q-v+c+0.03034)/v <= log u + (p-u+c+0.03034)/u + (q-p)/v ∧
    log u + (p-u+c-0.040)/u + (q-p)/v <= log v + (q-v+c-0.040)/v:=by
  obtain ⟨h₁,h₂⟩:=cI hu (hu.trans_le zj)
  constructor
  · have h:=div_le_div_of_nonneg_left
      (show 0 <= p-u+c+0.03034-(v-u) by linarith [hp.1]) hu zj
    simp only [div_eq_mul_inv] at h₂ h ⊢
    linarith only [h₂,h]
  · have h:=div_le_div_of_nonneg_left
      (show 0 <= -(p-u+c-0.040) by linarith [hp.2]) hu zj
    simp only [div_eq_mul_inv] at h₁ h ⊢
    linarith only [h₁,h]
private lemma iZ (n:ℕ) (hn:2999 <= n) :
    (if (n+1).Prime then (1:ℝ)/(↑(n+1:ℕ)) else 0) =
      (P (↑(n+1:ℕ)) - P n) / log (↑(n+1:ℕ)):=by
  have hl:0 < log (↑(n+1:ℕ)):=log_pos (by exact_mod_cast (show 1 < n+1 by omega))
  simp only [P,Nat.floor_natCast,Finset.sum_filter]
  rw [Finset.sum_Icc_succ_top (show 1 <= n+1 by omega),add_sub_cancel_left]
  by_cases h:(n+1).Prime
  · rw [if_pos h,if_pos h,div_right_comm,div_self hl.ne']
  · simp [h]
private lemma range_log (c:ℝ)
    (hp:∀ t:ℝ,2999 <= t -> -0.030 <= P t - log t + c ∧ P t - log t + c <= 0.040)
    {y n:ℕ} (hy:3000 <= y) (hn:y <= n) :
    log (log n) - log (log y) + (P n-log n+c+0.03034)/log n - 0.07034/log y <=
        (∑ p ∈ (Icc y n).filter Nat.Prime,(1:ℝ)/p) ∧
    (∑ p ∈ (Icc y n).filter Nat.Prime,(1:ℝ)/p) <=
        log (log n) - log (log y) + (P n-log n+c-0.040)/log n + 0.07034/log y:=by
  rw [Finset.sum_filter]
  induction n,hn using Nat.le_induction with
  | base =>
    have gx:=hp (↑(y-1:ℕ)) (by exact_mod_cast (show 2999 <= y-1 by omega))
    have step:=eW (n:=↑(y-1:ℕ)) (by exact_mod_cast (show 2999 <= y-1 by omega))
    rw [<- Nat.cast_add_one,Nat.sub_add_cancel (by omega:1 <= y)] at step
    have d:=iZ (y-1) (by omega)
    rw [Nat.sub_add_cancel (by omega:1 <= y)] at d
    rw [Icc_self,sum_singleton,d,sub_self,zero_add,zero_add,<- sub_div,<- add_div]
    constructor <;> apply (div_le_div_iff_of_pos_right (step.1.trans_le step.2.1)).2 <;>
      linarith only [gx.1,gx.2,step.2.1,step.2.2]
  | succ n h ih =>
    have cz:2999 <= (n:ℝ):=by exact_mod_cast (show 2999 <= n by omega)
    have step:=eW cz
    rw [<- Nat.cast_add_one] at step
    have r:=rz (P (↑(n+1:ℕ))) step.1 step.2.1 step.2.2 (hp n cz)
    rw [Finset.sum_Icc_succ_top (show y <= n+1 by omega),iZ n (by omega)]
    constructor
    · linarith only [r.1,ih.1]
    · linarith only [r.2,ih.2]
private lemma l3 {t:ℝ} (ht:1 < t) (b:Prop) [Decidable b] :
    (if b then log (t/(t-1)) else 0) <=
      (if b then 1/t else 0) + 1/(t-1) - 1/t ∧
    (if b then 1/t else 0) - 1/t + 1/(t+1) <=
      (if b then log (1+1/t) else 0):=by
  have h:0 < t:=by linarith
  have h':0 < t-1:=by linarith
  by_cases hb:b
  · simp only [if_pos hb,add_sub_cancel_left,sub_self,zero_add]
    constructor
    · rw [Real.log_div h.ne' h'.ne']
      simpa using (cI h' h).2
    · rw [show 1+1/t = (t+1)/t by rw [add_div,div_self h.ne'],
        Real.log_div (by positivity) h.ne']
      simpa using (cI h (show 0 < t+1 by positivity)).1
  · simp only [if_neg hb]
    have hu:=one_div_le_one_div_of_le h' (show t-1 <= t by linarith)
    have hl:=one_div_le_one_div_of_le h (show t <= t+1 by linarith)
    constructor <;> linarith only [hu,hl]
private lemma i0 {y n:ℕ} (hy:3000 <= y) (hn:y-1 <= n) :
    (∑ p ∈ (Icc y n).filter Nat.Prime,log ((p:ℝ)/(p-1:ℝ))) <=
        (∑ p ∈ (Icc y n).filter Nat.Prime,(1:ℝ)/p) + 1/((y:ℝ)-1) - 1/(n:ℝ) ∧
    (∑ p ∈ (Icc y n).filter Nat.Prime,(1:ℝ)/p) - 1/(y:ℝ) + 1/((n:ℝ)+1) <=
        (∑ p ∈ (Icc y n).filter Nat.Prime,log (1+1/(p:ℝ))):=by
  simp only [Finset.sum_filter]
  induction n,hn using Nat.le_induction with
  | base =>
    simp [Finset.Icc_eq_empty_of_lt (by omega:y-1 < y),Nat.cast_pred (by omega:0 < y)]
  | succ n h ih =>
    have step:=l3 (t:=↑(n+1:ℕ))
      (by exact_mod_cast (show 1 < n+1 by omega)) (n+1).Prime
    simp only [Nat.cast_add_one,add_sub_cancel_right] at step
    simp only [Finset.sum_Icc_succ_top (show y <= n+1 by omega),Nat.cast_add_one,add_sub_cancel_right]
    constructor
    · linarith only [step.1,ih.1]
    · linarith only [step.2,ih.2]
private lemma j9 {t:ℝ} (ht:3000 <= t) :
    7 <= log t ∧ log t <= 0.0029 * (t-1):=by
  have lo:=Real.log_le_log (by norm_num:(0:ℝ) < 2^11)
    (show (2:ℝ)^11 <= t by linarith)
  have hi:=Real.log_le_log (by norm_num:(0:ℝ) < 3000)
    (by norm_num:(3000:ℝ) <= 2^12)
  rw [Real.log_pow] at lo hi
  norm_num at lo hi
  have hs:=(cI (by norm_num:(0:ℝ) < 3000) (show 0 < t by linarith)).2
  constructor
  · linarith only [lo,Real.log_two_gt_d9]
  · linarith only [hi,hs,Real.log_two_lt_d9,ht]
private lemma jf {y z:ℝ} (hy:3000 <= y) (hz:y <= z)
    (hb:z <= 0.85 * y^2) :
    log (log z) - log (log y) + 0.07034 / log y + 1 / (y-1) <= log 2:=by
  have y0:0 < y:=by linarith
  have z0:=y0.trans_le hz
  obtain ⟨hl,hu⟩:=j9 hy
  have hL:0 < log y:=by linarith
  have hZ:=hL.trans_le (Real.log_le_log y0 hz)
  have h:=Real.log_le_log z0 hb
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at h
  norm_num at h
  have h':log z - 2*log y <= -0.15:=by
    linarith only [h,Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ) < 0.85)]
  have he:=(cI (by positivity:0 < 2*log y) hZ).2
  rw [Real.log_mul (by norm_num) hL.ne'] at he
  have hD:(log z-2*log y)/(2*log y) <= -0.075/log y:=by
    rw [div_le_div_iff₀ (by positivity) hL]
    nlinarith only [mul_le_mul_of_nonneg_right h' hL.le]
  have hR:1/(y-1) <= 0.0029/log y:=by
    rw [div_le_div_iff₀ (by linarith) hL]
    linarith only [hu]
  simp only [div_eq_mul_inv] at he hD hR ⊢
  linarith only [he,hD,hR,inv_pos.mpr hL]
private lemma jg {y z:ℝ} (hy:3000 <= y)
    (hb:1.16 * y^2 <= z) :
    log 2 < log (log z) - log (log y) - 0.07034 / log y - 1/y:=by
  have y0:0 < y:=by linarith
  obtain ⟨hl,hu⟩:=j9 hy
  have hL:0 < log y:=by linarith
  have h:=Real.log_le_log (by positivity:0 < 1.16 * y^2) hb
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at h
  norm_num at h
  have hc:(0.148:ℝ) <= log 1.16:=by
    have:=Real.le_log_one_add_of_nonneg (by norm_num:(0:ℝ) <= 0.16)
    rw [show (1:ℝ)+0.16 = 1.16 by norm_num] at this
    linarith only [this]
  have h':(2*log y) * (1 + 0.074 / log y) <= log z:=by
    rw [mul_add,mul_one,mul_assoc,mul_div_cancel₀ _ hL.ne']
    linarith only [h,hc]
  have he:=Real.log_le_log (by positivity) h'
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) hL.ne'] at he
  have hD:0.0735 / log y <= log (1 + 0.074/log y):=by
    refine le_trans ?_ (Real.le_log_one_add_of_nonneg (by positivity))
    field_simp
    linarith only [hl]
  have hR:1/y <= 0.0029/log y:=by
    rw [div_le_div_iff₀ y0 hL]
    linarith only [hu]
  simp only [div_eq_mul_inv] at he hD hR ⊢
  linarith only [he,hD,hR,inv_pos.mpr hL]
private lemma l4 (c:ℝ)
    (hp:∀ t:ℝ,2999 <= t -> -0.030 <= P t - log t + c ∧ P t - log t + c <= 0.040)
    {y n:ℕ} (hy:3000 <= y) (hn:y <= n) (hb:(n:ℝ) <= 0.85 * (y:ℝ)^2) :
    (∏ p ∈ (Icc y n).filter Nat.Prime,(p:ℚ)/((p:ℚ)-1)) <= 2:=by
  have tD:3000 <= (y:ℝ):=by exact_mod_cast hy
  have cz:2999 <= (n:ℝ):=by exact_mod_cast (show 2999 <= n by omega)
  have he:=(range_log c hp hy hn).2
  have hf:=(i0 (n:=n) hy (by omega)).1
  have hw:=jf tD (by exact_mod_cast hn) hb
  have hL:0 < log n:=(eW cz).1
  have ha:(P n-log n+c-0.040)/log n <= 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith only [(hp n cz).2]) hL.le
  have h0:∀ p ∈ (Icc y n).filter Nat.Prime,0 < (p:ℝ)/(p-1:ℝ):=by
    intro p h
    have h1:1 < (p:ℝ):=by exact_mod_cast (mem_filter.mp h).2.one_lt
    exact div_pos (by linarith) (by linarith)
  apply (Rat.cast_le (K:=ℝ)).mp
  push_cast
  apply (Real.log_le_log_iff (Finset.prod_pos h0) (by norm_num)).mp
  rw [Real.log_prod (fun p h => (h0 p h).ne')]
  linarith only [he,hf,hw,ha,show 0 <= 1/(n:ℝ) by positivity]
private lemma l5 (c:ℝ)
    (hp:∀ t:ℝ,2999 <= t -> -0.030 <= P t - log t + c ∧ P t - log t + c <= 0.040)
    {y n:ℕ} (hy:3000 <= y) (hn:y <= n) (hb:1.16 * (y:ℝ)^2 <= (n:ℝ)) :
    2 < (∏ p ∈ (Icc y n).filter Nat.Prime,(1+1/(p:ℚ))):=by
  have tD:3000 <= (y:ℝ):=by exact_mod_cast hy
  have cz:2999 <= (n:ℝ):=by exact_mod_cast (show 2999 <= n by omega)
  have he:=(range_log c hp hy hn).1
  have hf:=(i0 (n:=n) hy (by omega)).2
  have hw:=jg tD hb
  have hL:0 < log n:=(eW cz).1
  have ha:0 <= (P n-log n+c+0.03034)/log n :=
    div_nonneg (by linarith only [(hp n cz).1]) hL.le
  have h0:∀ p ∈ (Icc y n).filter Nat.Prime,0 < 1+1/(p:ℝ):=by
    intro p _
    positivity
  apply (Rat.cast_lt (K:=ℝ)).mp
  push_cast
  apply (Real.log_lt_log_iff (by norm_num) (Finset.prod_pos h0)).mp
  rw [Real.log_prod (fun p h => (h0 p h).ne')]
  linarith only [he,hf,hw,ha,show 0 <= 1/((n:ℝ)+1) by positivity]
lemma products (c:ℝ)
    (hp:∀ t:ℝ,2999 <= t -> -0.030 <= P t - Real.log t + c ∧ P t - Real.log t + c <= 0.040) :
    ∀ y:ℕ,3000 <= y ->
    let x0:=85 * (y*y) / 100
    let x1:=(116 * (y*y) + 99) / 100
    (∏ p ∈ (Finset.Icc y x0).filter Nat.Prime,(p:ℚ) / ((p:ℚ) - 1)) <= 2 ∧
      2 < (∏ p ∈ (Finset.Icc y x1).filter Nat.Prime,(1 + 1 / (p:ℚ))):=by
  intro y hy x0 x1
  have jv:3000*y <= y*y:=Nat.mul_le_mul_right y hy
  have lo:y <= x0:=by dsimp [x0]; omega
  have hi:y <= x1:=by dsimp [x1]; omega
  constructor
  · apply l4 c hp hy lo
    have h:100*(x0:ℝ) <= 85*((y:ℝ)*y):=by
      exact_mod_cast (show 100*x0 <= 85*(y*y) by dsimp [x0]; omega)
    nlinarith only [h]
  · apply l5 c hp hy hi
    have h:116*((y:ℝ)*y) <= 100*(x1:ℝ):=by
      exact_mod_cast (show 116*(y*y) <= 100*x1 by dsimp [x1]; omega)
    nlinarith only [h]
end Mert
namespace Mert
open Real
lemma ka
    (hm:∀ x:ℝ,300000 <= x ->
      -0.024 <= M x - log x + 0.57722 ∧ M x - log x + 0.57722 <= 0.040)
    (hw:∀ n:ℕ,2999 <= n -> n <= 300000 ->
      -(3:ℝ)/1000 <= P n - Real.log ((n:ℝ)+1) + 133/100 ∧
        P n - Real.log (n:ℝ) + 133/100 <= 24/1000)
    (zk:(750:ℝ)/1000 <= M 300000 - P 300000 ∧ M 300000 - P 300000 <= 756/1000)
    (t:ℝ) (ht:2999 <= t) :
    -0.030 <= P t - log t + (0.57722 + (M 300000 - P 300000)) ∧
      P t - log t + (0.57722 + (M 300000 - P 300000)) <= 0.040:=by
  rcases le_or_gt 300000 t with hl | hl
  · obtain ⟨FY,FZ⟩:=hm t hl
    obtain ⟨F0,F1⟩:=xc t hl
    constructor <;> linarith only [FY,FZ,F0,F1]
  · have hp:(0:ℝ) < t:=by linarith
    have le:2999 <= ⌊t⌋₊:=Nat.le_floor (by norm_num; exact ht)
    have a8:(0:ℝ) < ⌊t⌋₊:=by exact_mod_cast (show 0 < ⌊t⌋₊ by omega)
    have low:=Nat.floor_le hp.le
    have up:=Nat.lt_floor_add_one t
    have hf:⌊t⌋₊ <= 300000:=by exact_mod_cast low.trans hl.le
    obtain ⟨h1,h2⟩:=hw _ le hf
    have eq:P (⌊t⌋₊:ℝ) = P t:=by simp [P]
    rw [eq] at h1 h2
    constructor
    · linarith only [h1,log_le_log hp up.le,zk.1]
    · linarith only [h2,log_le_log a8 low,zk.2]
end Mert
namespace MWindow
def scale:ℕ:=10000000000
def d7 (u v:ℕ) : ℕ -> ℕ
  | 0 => 0
  | i+1 => d7 u v i + 720720 / (i+1) * u^(i+1) * v^(15-i)
def eX (n:ℕ) : ℕ :=
  let k:=n.log2 + 1
  let v:=2^k
  k * 6931471803 - ((scale * d7 (v-n) v 16) / (720720 * v^16) + 152589)
def eY (n:ℕ) : ℕ:=eX n + 305300
end MWindow
namespace MWindow
def a4:ℕ:=100000000000000000000
def c6 (u v:ℕ) : ℕ -> ℕ
  | 0 => 0
  | i+1 => c6 u v i + 5624043567677125526551547131200 / (i+1) * u^(i+1) * v^(71-i)
def d9 (n:ℕ) : ℕ :=
  let k:=n.log2 + 1
  let v:=2^k
  k * 69314718055994530940 -
    (a4 * c6 (v-n) v 72 / (5624043567677125526551547131200 * v^72) + 2)
def cU (n:ℕ) : ℕ:=d9 n + 50
end MWindow
namespace MWindow
lemma pd (l t u v:ℕ) (s:ℕ -> ℕ) (hl:0 < l) (hv:0 < v)
    (hd:∀ i < t,i + 1 ∣ l)
    (hs:s 0 = 0)
    (hr:∀ i,s (i+1) = s i + l / (i+1) * u^(i+1) * v^(t-1-i)) :
    (s t:ℝ) / ((l * v^t:ℕ) : ℝ) =
      ∑ i ∈ Finset.range t,((u:ℝ) / v) ^ (i + 1) / (i + 1):=by
  have step (i:ℕ) (hi:i < t) :
      ((l / (i+1) * u^(i+1) * v^(t-1-i) : ℕ) : ℝ) / ((l * v^t:ℕ) : ℝ) =
        ((u:ℝ) / v) ^ (i+1) / (i+1):=by
    have hc:((l / (i+1) : ℕ) : ℝ) = (l:ℝ) / (i+1):=by
      apply (eq_div_iff (by positivity:(i:ℝ) + 1 ≠ 0)).2
      exact_mod_cast Nat.div_mul_cancel (hd i hi)
    push_cast
    rw [hc,div_pow]
    have he:(v:ℝ) ^ t = (v:ℝ) ^ (t-1-i) * (v:ℝ) ^ (i+1):=by
      rw [<- pow_add,show t-1-i+(i+1) = t by omega]
    rw [he]
    field_simp
  suffices ∀ j ≤ t,(s j:ℝ) / ((l * v^t:ℕ) : ℝ) =
      ∑ i ∈ Finset.range j,((u:ℝ) / v) ^ (i + 1) / (i + 1) from this t le_rfl
  intro j hj
  induction j with
  | zero => simp [hs]
  | succ j ih =>
    rw [hr,Nat.cast_add,add_div,ih (by omega),step j hj,Finset.sum_range_succ]
private lemma fX (a d:ℕ) (hd:0 < d) :
    ((a / d:ℕ) : ℝ) <= (a:ℝ) / d ∧
      (a:ℝ) / d <= ((a / d:ℕ) : ℝ) + 1:=by
  constructor
  · apply (le_div_iff₀ (by positivity:0 < (d:ℝ))).2
    exact_mod_cast Nat.div_mul_le_self a d
  · apply (div_le_iff₀ (by positivity:0 < (d:ℝ))).2
    rw [mul_comm]
    exact_mod_cast (Nat.lt_mul_div_succ a hd).le
private lemma jh (n k t v:ℕ) (hn:0 < n)
    (hk:v = 2^k) (hv:n <= v) (kb:v <= 2*n) :
    |(∑ i ∈ Finset.range t,(((v-n:ℕ) : ℝ) / v)^(i+1) / (i+1)) +
      (Real.log (n:ℝ) - (k:ℝ) * Real.log 2)| <= (1/2:ℝ)^t:=by
  let z:=((v-n:ℕ) : ℝ) / v
  have vp:0 < v:=hn.trans_le hv
  have h0:0 <= z:=by unfold z; positivity
  have h1:z <= 1/2:=by
    unfold z
    rw [div_le_iff₀ (by positivity:(0:ℝ) < v),Nat.cast_sub hv]
    have hc:(v:ℝ) <= 2*n:=by exact_mod_cast kb
    linarith
  have he : |z| < 1:=by rw [abs_of_nonneg h0]; linarith
  have F2:1 - z = (n:ℝ) / v:=by
    unfold z
    rw [Nat.cast_sub hv]
    field_simp
    ring
  have BF:Real.log (v:ℝ) = (k:ℝ) * Real.log 2:=by
    rw [hk,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  have hb:=Real.abs_log_sub_add_sum_range_le he t
  rw [F2,Real.log_div (by positivity) (by positivity),BF,abs_of_nonneg h0] at hb
  refine hb.trans ?_
  apply (div_le_iff₀ (by linarith:0 < 1-z)).2
  calc
    z ^ (t+1) <= (1/2:ℝ) ^ (t+1):=pow_le_pow_left₀ h0 h1 _
    _ <= _:=by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
lemma fY (n k t v l S err:ℕ) (s:ℕ -> ℕ)
    (hn:0 < n) (hk:v = 2^k) (hv:n <= v) (kb:v <= 2*n)
    (hl:0 < l) (hd:∀ i < t,i + 1 ∣ l)
    (hs:s 0 = 0)
    (hr:∀ i,s (i+1) = s i + l / (i+1) * (v-n)^(i+1) * v^(t-1-i))
    (he:(S:ℝ) * (1/2:ℝ)^t <= err) :
    let q:=S * s t / (l * v^t)
    (q:ℝ) - err <= (S:ℝ) * ((k:ℝ) * Real.log 2 - Real.log (n:ℝ)) ∧
    (S:ℝ) * ((k:ℝ) * Real.log 2 - Real.log (n:ℝ)) <= (q:ℝ) + (err:ℝ) + 1:=by
  dsimp only
  have vp:=hn.trans_le hv
  have ha:=jh n k t v hn hk hv kb
  rw [<- pd l t (v-n) v s hl vp hd hs hr] at ha
  have hb:=(mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg S)).trans he
  rw [<- abs_of_nonneg (Nat.cast_nonneg S:(0:ℝ) <= S),<- abs_mul] at hb
  obtain ⟨F3,F4⟩:=abs_le.mp hb
  obtain ⟨kY,pL⟩:=fX (S * s t) (l * v^t) (by positivity)
  rw [Nat.cast_mul,mul_div_assoc] at kY pL
  constructor
  · linarith only [kY,F4]
  · linarith only [pL,F3]
lemma cV (n k S l u q err width:ℕ)
    (hn:1 <= n)
    (hl:(l:ℝ) <= (S:ℝ) * Real.log 2)
    (hu:(S:ℝ) * Real.log 2 <= u)
    (hw:k * u + 2 * err + 1 <= k * l + width)
    (hq:(q:ℝ) - err <= (S:ℝ) * ((k:ℝ) * Real.log 2 - Real.log (n:ℝ)) ∧
      (S:ℝ) * ((k:ℝ) * Real.log 2 - Real.log (n:ℝ)) <= (q:ℝ) + (err:ℝ) + 1) :
    let a:=k * l - (q + (err + 1))
    (a:ℝ) <= (S:ℝ) * Real.log (n:ℝ) ∧
      (S:ℝ) * Real.log (n:ℝ) <= ((a + width:ℕ) : ℝ):=by
  dsimp only
  have F5:=mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg k)
  have F6:=mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg k)
  have zl:(k:ℝ) * u + 2 * err + 1 <= (k:ℝ) * l + width:=by exact_mod_cast hw
  constructor
  · by_cases h:q + (err + 1) <= k * l
    · rw [Nat.cast_sub h]
      push_cast
      linarith only [hq.2,F5]
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hn))
  · have hh:(k:ℝ) * l <= ((k * l - (q + (err + 1)) : ℕ) : ℝ) + (q + ((err:ℝ) + 1)):=by
      exact_mod_cast (show k * l <= k * l - (q + (err+1)) + (q + (err+1)) by omega)
    rw [Nat.cast_add]
    linarith only [zl,F6,hq.1,hh]
lemma ek (n:ℕ) (h:2 <= n) (hu:n <= 300001) :
    (eX n:ℝ) <= (scale:ℝ) * Real.log (n:ℝ) ∧
      (scale:ℝ) * Real.log (n:ℝ) <= (eY n:ℝ):=by
  let k:=n.log2 + 1
  let v:ℕ:=2^k
  have hn:n ≠ 0:=by omega
  have hv:n <= v:=Nat.lt_log2_self.le
  have kb:v <= 2 * n:=by
    unfold v k
    rw [pow_succ,mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.log2_self_le hn)
  have hk:k <= 19:=(Nat.log2_lt hn).mpr (show n < 2^19 by omega)
  have hl:(6931471803:ℕ) <= (scale:ℝ) * Real.log 2:=by
    norm_num [scale]
    linarith only [Real.log_two_gt_d9]
  have zm:(scale:ℝ) * Real.log 2 <= (6931471808:ℕ):=by
    norm_num [scale]
    linarith only [Real.log_two_lt_d9]
  have hd:∀ i < 16,i + 1 ∣ 720720:=by decide
  have he:(scale:ℝ) * (1/2:ℝ)^16 <= (152588:ℕ):=by norm_num [scale]
  have hq:=fY n k 16 v 720720 scale 152588 (d7 (v-n) v)
    (by omega) rfl hv kb (by decide) hd rfl (fun i => d7.eq_2 _ _ i) he
  exact cV n k scale 6931471803 6931471808 _ 152588 305300
    (by omega) hl zm (by omega) hq
end MWindow
namespace MWindow
private lemma kc (n k v:ℕ) (hn:0 < n) (hk:v = 2^k)
    (hv:n <= v) (kb:v <= 2*n) :
    let q:ℕ:=a4 * c6 (v-n) v 72 / (5624043567677125526551547131200 * v^72)
    (q:ℝ) - (1:ℕ) <= (a4:ℝ) * ((k:ℝ) * Real.log 2 - Real.log (n:ℝ)) ∧
    (a4:ℝ) * ((k:ℝ) * Real.log 2 - Real.log (n:ℝ)) <= (q:ℝ) + (1:ℕ) + 1:=by
  have hd:∀ i < 72,i + 1 ∣ 5624043567677125526551547131200:=by decide
  exact fY n k 72 v 5624043567677125526551547131200 a4 1 (c6 (v-n) v)
    hn hk hv kb (by decide) hd rfl (fun i => c6.eq_2 _ _ i) (by norm_num [a4])
private lemma mW :
    (69314718055994530940:ℕ) <= (a4:ℝ) * Real.log 2 ∧
    (a4:ℝ) * Real.log 2 <= (69314718055994530943:ℕ):=by
  have hq:a4 * c6 (2-1) 2 72 / (5624043567677125526551547131200 * 2^72) =
      69314718055994530941:=by decide +kernel
  have h0:=kc 1 1 2 (by decide) rfl (by decide) (by decide)
  dsimp only at h0
  rw [hq] at h0
  norm_num at h0 ⊢
  exact h0
lemma dt (n:ℕ) (h:1 <= n) (hu:n <= 600) :
    (d9 n:ℝ) <= (a4:ℝ) * Real.log (n:ℝ) ∧
      (a4:ℝ) * Real.log (n:ℝ) <= (cU n:ℝ):=by
  let k:=n.log2 + 1
  let v:ℕ:=2^k
  have hn:n ≠ 0:=by omega
  have hv:n <= v:=Nat.lt_log2_self.le
  have kb:v <= 2 * n:=by
    unfold v k
    rw [pow_succ,mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.log2_self_le hn)
  have hk:k <= 10:=(Nat.log2_lt hn).mpr (show n < 2^10 by omega)
  exact cV n k a4 69314718055994530940 69314718055994530943 _ 1 50
    h mW.1 mW.2 (by omega) (kc n k v h rfl hv kb)
end MWindow
namespace Mert
open MWindow
def mX (c:Coeff) : ℤ:=(c.m:ℤ) * d9 c.d - (c.p:ℤ) * cU c.d
def kd (c:Coeff) : ℤ:=(c.m:ℤ) * cU c.d - (c.p:ℤ) * d9 c.d
def mY (c:Coeff) : ℤ:=(c.p:ℤ) * (d9 c.d:ℤ)^2 - (c.m:ℤ) * (cU c.d:ℤ)^2
def ke (c:Coeff) : ℤ:=(c.p:ℤ) * (cU c.d:ℤ)^2 - (c.m:ℤ) * (d9 c.d:ℤ)^2
def gd (c:Coeff) : ℤ :=
  (c.d:ℤ) * ((c.p:ℤ) + c.m) * ((cU 500:ℤ) + cU 600 - d9 c.d)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma fZ :
    (AA.map mX).sum = 999999999999437803205378429514886 ∧
    (AA.map kd).sum = 999999999999437805363171514264786 ∧
    (AA.map mY).sum = -115909387767659936306543509219632336350747308585104942 ∧
    (AA.map ke).sum = -115909387767659935388865422180950724679498827211544942 ∧
    (AA.map gd).sum = 1302367170457511101283778140903773405:=by
  decide +kernel
end Mert
namespace Mert
open MWindow
private lemma kQ (c:Coeff) (hl:1 <= c.d) (hu:c.d <= 600) :
    (10^33:ℝ) * ((c.d:ℝ) * |c.b| * (Real.log 300000 - Real.log c.d)) <= (gd c:ℝ):=by
  have hd:(1:ℝ) <= c.d:=by exact_mod_cast hl
  have mV:(c.d:ℝ) <= 600:=by exact_mod_cast hu
  have h0:=Real.log_le_log (x:=(c.d:ℝ)) (y:=300000) (by linarith) (by linarith)
  have he:Real.log 300000 = Real.log 500 + Real.log 600:=by
    rw [<- Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have ha:=(dt 500 (by decide) (by decide)).2
  have hb:=(dt 600 (by decide) (by decide)).2
  have hc:=(dt c.d hl hu).1
  norm_num only [Nat.cast_ofNat] at ha hb
  have h1:(a4:ℝ) * (Real.log 300000 - Real.log c.d) <=
      (cU 500:ℝ) + cU 600 - d9 c.d:=by
    rw [he,mul_sub,mul_add]
    exact sub_le_sub (add_le_add ha hb) hc
  have h2 : |(c.p:ℝ) - c.m| <= (c.p:ℝ) + c.m:=by
    rw [abs_le]
    constructor <;> linarith only [Nat.cast_nonneg (α:=ℝ) c.p,Nat.cast_nonneg (α:=ℝ) c.m]
  have h3:=mul_le_mul h2 h1 (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h0)) (by positivity)
  have h4:=mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg c.d)
  unfold gd Coeff.b
  rw [abs_div,abs_of_pos (by norm_num:(0:ℝ) < 10000000000000)]
  push_cast
  generalize (cU 500:ℝ) = aa,(cU 600:ℝ) = bb at h4 ⊢
  simp only [a4,Nat.cast_ofNat] at h4
  linarith only [h4]
private lemma eC (p m:ℕ) {l u x:ℝ} (hl:l <= x) (hu:x <= u) :
    (p:ℝ) * l - (m:ℝ) * u <= ((p:ℝ) - m) * x ∧
    ((p:ℝ) - m) * x <= (p:ℝ) * u - (m:ℝ) * l:=by
  rw [sub_mul]
  exact ⟨sub_le_sub (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)),
    sub_le_sub (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))⟩
private lemma mZ (c:Coeff) (hl:1 <= c.d) (hu:c.d <= 600) :
    (mX c:ℝ) <= -(10^33:ℝ) * (c.b * Real.log (c.d:ℝ)) ∧
    -(10^33:ℝ) * (c.b * Real.log (c.d:ℝ)) <= (kd c:ℝ) ∧
    (mY c:ℝ) <= (2*10^53:ℝ) * (c.b * Real.log (c.d:ℝ)^2 / 2) ∧
    (2*10^53:ℝ) * (c.b * Real.log (c.d:ℝ)^2 / 2) <= (ke c:ℝ) ∧
    (10^33:ℝ) * ((c.d:ℝ) * |c.b| * (Real.log 300000 - Real.log c.d)) <= (gd c:ℝ):=by
  obtain ⟨ha,hb⟩:=dt c.d hl hu
  have hc:=eC c.m c.p ha hb
  have hq:=eC c.p c.m (pow_le_pow_left₀ (Nat.cast_nonneg _) ha 2)
    (pow_le_pow_left₀ ((Nat.cast_nonneg _).trans ha) hb 2)
  refine ⟨?_,?_,?_,?_,kQ c hl hu⟩
  all_goals
    unfold Coeff.b
    simp only [mX,kd,mY,ke,Int.cast_sub,Int.cast_mul,Int.cast_pow,
      Int.cast_natCast]
    norm_num [a4] at hc hq
  · linarith only [hc.1]
  · linarith only [hc.2]
  · linarith only [hq.1]
  · linarith only [hq.2]
private lemma lT (a:List Coeff) (f:Coeff -> ℤ) (g:Coeff -> ℝ) (s:ℝ)
    (h:∀ c ∈ a,(f c:ℝ) <= s * g c) :
    ((a.map f).sum:ℝ) <= s * (a.map g).sum:=by
  induction a with
  | nil => simp
  | cons c a ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Int.cast_add,mul_add]
    exact add_le_add (h c (List.mem_cons_self ..)) (ih fun z hz => h z (List.mem_cons_of_mem _ hz))
private lemma f0 (a:List Coeff) (f:Coeff -> ℤ) (g:Coeff -> ℝ) (s:ℝ)
    (h:∀ c ∈ a,s * g c <= (f c:ℝ)) :
    s * (a.map g).sum <= ((a.map f).sum:ℝ):=by
  induction a with
  | nil => simp
  | cons c a ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Int.cast_add,mul_add]
    exact add_le_add (h c (List.mem_cons_self ..)) (ih fun z hz => h z (List.mem_cons_of_mem _ hz))
private lemma pe (a:List Coeff) (ha:∀ c ∈ a,1 <= c.d ∧ c.d <= 600) :
    ((a.map mX).sum:ℝ) <= -(10^33:ℝ) * (a.map fun c => c.b * Real.log (c.d:ℝ)).sum ∧
    -(10^33:ℝ) * (a.map fun c => c.b * Real.log (c.d:ℝ)).sum <= ((a.map kd).sum:ℝ) ∧
    ((a.map mY).sum:ℝ) <=
      (2*10^53:ℝ) * (a.map fun c => c.b * Real.log (c.d:ℝ)^2 / 2).sum ∧
    (2*10^53:ℝ) * (a.map fun c => c.b * Real.log (c.d:ℝ)^2 / 2).sum <=
      ((a.map ke).sum:ℝ) ∧
    (10^33:ℝ) * (a.map fun c => ((c.d:ℝ) * |c.b|) * (Real.log 300000 - Real.log c.d)).sum <=
      ((a.map gd).sum:ℝ):=by
  have hp:=fun c h => mZ c (ha c h).1 (ha c h).2
  exact ⟨lT _ _ _ _ (fun c h => (hp c h).1),f0 _ _ _ _ (fun c h => (hp c h).2.1),
    lT _ _ _ _ (fun c h => (hp c h).2.2.1),f0 _ _ _ _ (fun c h => (hp c h).2.2.2.1),
    f0 _ _ _ _ (fun c h => (hp c h).2.2.2.2)⟩
set_option maxRecDepth 8192 in
private lemma vh:∀ c ∈ AA,1 <= c.d ∧ c.d <= 600:=by
  have h:AA.all (fun c => decide (1 <= c.d ∧ c.d <= 600)) = true:=by decide +kernel
  exact fun c hc => of_decide_eq_true (List.all_eq_true.mp h c hc)
private lemma gw (x y z:ℝ)
    (h:(999999999999437803205378429514886:ℤ) <= -(10^33:ℝ) * x ∧
      -(10^33:ℝ) * x <= (999999999999437805363171514264786:ℤ) ∧
      (-115909387767659936306543509219632336350747308585104942:ℤ) <= (2*10^53:ℝ) * y ∧
      (2*10^53:ℝ) * y <= (-115909387767659935388865422180950724679498827211544942:ℤ) ∧
      (10^33:ℝ) * z <= (1302367170457511101283778140903773405:ℤ)) :
    (0.999999999 <= -x ∧ -x <= 1.000000001) ∧
    (-0.00233 <= y + -x * 0.57722 ∧ y + -x * 0.57722 <= -0.00232) ∧
    1.002 / 300000 * z <= 0.00436:=by
  norm_num at h
  obtain ⟨hl,hu,hg,hh,he⟩:=h
  exact ⟨⟨by linarith only [hl],by linarith only [hu]⟩,
    ⟨by linarith only [hl,hg],by linarith only [hu,hh]⟩,by linarith only [he]⟩
private lemma rA (a:List Coeff) (ha:∀ c ∈ a,1 <= c.d ∧ c.d <= 600)
    (hv:(a.map mX).sum = 999999999999437803205378429514886 ∧
    (a.map kd).sum = 999999999999437805363171514264786 ∧
    (a.map mY).sum = -115909387767659936306543509219632336350747308585104942 ∧
    (a.map ke).sum = -115909387767659935388865422180950724679498827211544942 ∧
    (a.map gd).sum = 1302367170457511101283778140903773405) :
    let x:=-(a.map fun c => c.b * Real.log (c.d:ℝ)).sum
    let y:=(a.map fun c => c.b * Real.log (c.d:ℝ)^2 / 2).sum
    let z:=(a.map fun c => ((c.d:ℝ) * |c.b|) * (Real.log 300000 - Real.log c.d)).sum
    (0.999999999 <= x ∧ x <= 1.000000001) ∧
    (-0.00233 <= y + x * 0.57722 ∧ y + x * 0.57722 <= -0.00232) ∧
    1.002 / 300000 * z <= 0.00436:=by
  obtain ⟨l,u,g,h,e⟩:=hv
  have Dr:=pe a ha
  rw [l,u,g,h,e] at Dr
  exact gw _ _ _ Dr
lemma constants :
    (0.999999999 <= C ∧ C <= 1.000000001) ∧
    (-0.00233 <= Q + C * 0.57722 ∧ Q + C * 0.57722 <= -0.00232) ∧
    1.002 / 300000 * err 300000 <= 0.00436 :=
  rA AA vh fZ
end Mert
namespace MWindow
open A047802Blocks
def sep:ℕ:=1099511627776
def cost (p:ℕ) :=
  aT (eX p) (fun u => u / p + sep * ((u + 305300 + p-1) / p))
def word (k:ℕ):=1 <<< k
lemma pT (k:ℕ) : word k = 2^k:=by simp [word,Nat.shiftLeft_eq]
def dx:ℕ -> ℕ -> ℕ -> ℕ
  | 0,lo,m => if m % 2 = 0 then cost lo else 0
  | k+1,lo,m =>
    let w:=2^k
    aT (m % word w) fun a =>
    aT (m >>> w) fun b =>
    dx k lo a + dx k (lo+w) b
def block (d k m:ℕ) :=
  aT ((m >>> k) % word (2^d)) fun w => dx d k w
def ps:List ℕ:=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547]
def endpoint (x a y b:ℕ) : Bool :=
  decide (y < 2999) ||
  (decide (eY (y+1) <= a%sep + 13330000000) &&
    decide (b/sep + 13060000000 <= eX (x+1)))
def chain (m t z:ℕ) : List ℕ -> ℕ -> ℕ -> Bool
  | [],x,a => decide (x = t) && decide (a = z)
  | d :: ds,x,a =>
    aT (x+2^d) fun y =>
    aT (a + block d (x+1) m) fun b =>
    endpoint x a y b && chain m t z ds y b
def strip (x a y b:ℕ) (D:List ℕ) : Bool :=
  aT (cm 300001 ps) fun m => chain m y b D x a
end MWindow
namespace MWindow
open Mert A047802Blocks Finset
def dg:Prop:=∀ n:ℕ,2 <= n -> n <= 300001 ->
   (eX n:ℝ) <= scale * Real.log (n:ℝ) ∧ scale * Real.log (n:ℝ) <= eY n
lemma Ds:0 < (scale:ℝ):=by norm_num [scale]
def Valid (c:ℕ) (x:ℝ) : Prop :=
  (↑(c%sep) : ℝ) <= scale * x ∧ scale * x <= (↑(c/sep) : ℝ)
lemma Valid.zero:Valid 0 0:=by simp [Valid]
lemma Valid.add {a b:ℕ} {u v:ℝ} (ha:Valid a u) (hb:Valid b v) :
    Valid (a+b) (u+v):=by
  have hl:(a+b)%sep <= a%sep + b%sep:=by
    rw [Nat.add_mod]
    exact Nat.mod_le _ _
  have hu:a/sep + b/sep <= (a+b)/sep:=by
    rw [Nat.le_div_iff_mul_le (by decide:0 < sep),add_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
  unfold Valid
  rw [mul_add]
  exact ⟨le_trans (by exact_mod_cast hl:(↑((a+b)%sep):ℝ) <= ↑(a%sep) + ↑(b%sep))
      (add_le_add ha.1 hb.1),
    le_trans (add_le_add ha.2 hb.2) (by exact_mod_cast hu)⟩
lemma kR (p d l u:ℕ) (hd:0 < d)
    (h0:(l:ℝ) <= scale * Real.log (p:ℝ)) (h1:scale * Real.log (p:ℝ) <= (u:ℝ)) :
    Valid (l/d + sep * ((u+d-1)/d)) (Real.log (p:ℝ) / d):=by
  have hdiv:u <= ((u+d-1)/d) * d:=by
    have:=Nat.mod_add_div (u+d-1) d
    have:=Nat.mod_lt (u+d-1) hd
    rw [mul_comm]
    omega
  unfold Valid
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by decide:0 < sep),← mul_div_assoc]
  have mV:0 < (d:ℝ):=by exact_mod_cast hd
  refine ⟨(le_div_iff₀ mV).mpr ?_,(div_le_iff₀ mV).mpr ?_⟩
  · refine le_trans ?_ h0
    exact_mod_cast (Nat.mul_le_mul_right d (Nat.mod_le (l / d) sep)).trans (Nat.div_mul_le_self _ _)
  · refine h1.trans ?_
    exact_mod_cast hdiv.trans (Nat.mul_le_mul_right d (Nat.le_add_left _ _))
lemma kg (hl:dg) (p d:ℕ) (hp:2 <= p) (hu:p <= 300001)
    (hd:0 < d) :
    Valid (eX p/d + sep * ((eY p+d-1)/d)) (Real.log (p:ℝ) / d):=by
  obtain ⟨h0,h1⟩:=hl p hp hu
  exact kR p d (eX p) (eY p) hd h0 h1
lemma rC (hl:dg) (p:ℕ) (hp:2 <= p) (hu:p <= 300001) :
    Valid (cost p) (Real.log (p:ℝ) / p):=by
  rw [cost,aL]
  exact kg hl p p hp hu (by omega)
lemma mj (x:ℕ) :
    P x = ∑ n ∈ Icc 1 x,if n.Prime then Real.log (n:ℝ) / n else 0:=by
  simp [P,Finset.sum_filter]
lemma BG (x:ℕ) :
    P ((x+1:ℕ):ℝ) - P x = if (x+1).Prime then Real.log ((x+1:ℕ):ℝ) / (x+1:ℕ) else 0:=by
  have he:Icc 1 (x+1) = insert (x+1) (Icc 1 x):=by
    ext j
    simp only [mem_Icc,mem_insert]
    omega
  rw [mj,mj,he,sum_insert (by simp),add_sub_cancel_right]
lemma tE {x y:ℕ} (h:x <= y) : P x <= P y:=by
  rw [mj,mj]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro j hj
    exact mem_Icc.mpr ⟨(mem_Icc.mp hj).1,(mem_Icc.mp hj).2.trans h⟩
  · intro j _ _
    split
    · exact div_nonneg (Real.log_natCast_nonneg _) (by positivity)
    · exact le_rfl
end MWindow
namespace MWindow
open Mert A047802Blocks
lemma l6 (hl:dg) (d x m:ℕ)
    (hx:1 <= x) (hu:x + 2^d <= 300000)
    (hm:∀ i < 2^d,m.testBit i = false ↔ Nat.Prime (x+i+1)) :
    Valid (dx d (x+1) m) (P ((x+2^d:ℕ):ℝ) - P x):=by
  induction d generalizing x m with
  | zero =>
    simp only [pow_zero,dx] at *
    rw [BG]
    have hb:=hm 0 (by decide)
    simp only [Nat.testBit_eq_decide_div_mod_eq,pow_zero,Nat.div_one,decide_eq_false_iff_not,
      add_zero] at hb
    have hh:m%2 = 0 ↔ (x+1).Prime:=by
      have:=Nat.mod_lt m (by decide:0 < 2)
      rw [<- hb]
      omega
    simp only [hh]
    by_cases h:(x+1).Prime
    · rw [if_pos h,if_pos h]
      exact rC hl _ (by omega) (by omega)
    rw [if_neg h,if_neg h]
    exact Valid.zero
  | succ k ih =>
    have hp:0 < (2:ℕ)^k:=by positivity
    rw [pow_succ,mul_two] at hu hm ⊢
    have left:=ih x (m % 2^(2^k)) hx (by omega) (by
      intro i hi
      rw [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
      exact hm _ (by omega))
    have right:=ih (x+2^k) (m >>> 2^k) (by omega) (by omega) (by
      intro i hi
      rw [Nat.testBit_shiftRight,add_assoc x]
      exact hm _ (by omega))
    simp only [dx,aL,pT]
    rw [add_right_comm x 1 (2^k),<- add_assoc]
    have sum:=left.add right
    rw [show ∀ a b c:ℝ,a-b+(c-a) = c-b by intros; ring] at sum
    exact sum
lemma pg (hl:dg) (d x m:ℕ)
    (hx:1 <= x) (hu:x + 2^d <= 300000)
    (hm:∀ i,2 <= i -> i <= 300000 -> (m.testBit i = false ↔ Nat.Prime i)) :
    Valid (block d (x+1) m) (P ((x+2^d:ℕ):ℝ) - P x):=by
  rw [block,aL,pT]
  apply l6 hl _ _ _ hx hu
  intro i hi
  rw [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and,Nat.testBit_shiftRight,
    add_right_comm x 1 i]
  exact hm _ (by omega) (by omega)
end MWindow
namespace MWindow
open Mert A047802Blocks
def Goal (n:ℕ) : Prop :=
  -(3:ℝ)/1000 <= P n - Real.log ((n:ℝ)+1) + 133/100 ∧
  P n - Real.log (n:ℝ) + 133/100 <= 24/1000
lemma kS (hl:dg) {x a y b:ℕ} (hx:1 <= x) (zg:x < y)
    (hy:y <= 300000)
    (hv:Valid a (P x)) (hw:Valid b (P y))
    (ok:endpoint x a y b = true) :
    ∀ n:ℕ,2999 <= n -> x < n -> n <= y -> Goal n:=by
  intro n hn Dt Du
  simp only [endpoint,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨uZ,zm⟩:=ok.resolve_left (by omega)
  have Ed:(eY (y+1):ℝ) <= (↑(a%sep):ℝ) + 13330000000:=by exact_mod_cast uZ
  have Ee:(↑(b/sep):ℝ) + 13060000000 <= (eX (x+1):ℝ):=by exact_mod_cast zm
  have hi:=(hl (y+1) (by omega) (by omega)).2
  have lo:=(hl (x+1) (by omega) (by omega)).1
  have za:=hv.1
  have zb:=hw.2
  have BH:=Real.log_le_log (show 0 < (n:ℝ)+1 by positivity)
    (show (n:ℝ)+1 <= ((y+1:ℕ):ℝ) by exact_mod_cast Nat.add_le_add_right Du 1)
  have BJ:=Real.log_le_log (show 0 < ((x+1:ℕ):ℝ) by positivity)
    (show ((x+1:ℕ):ℝ) <= n by exact_mod_cast Dt)
  norm_num only [scale,Nat.cast_ofNat] at hi lo za zb
  constructor
  · linarith only [hi,Ed,za,BH,tE Dt.le]
  · linarith only [lo,Ee,zb,BJ,tE Du]
end MWindow
namespace MWindow
open Mert A047802Blocks
def Cert (x a y b:ℕ) : Prop :=
  Valid a (P x) -> Valid b (P y) ∧ (∀ n:ℕ,2999 <= n -> x < n -> n <= y -> Goal n)
lemma Cert.join {x a y b t z:ℕ} (h:Cert x a y b) (h':Cert y b t z) : Cert x a t z:=by
  intro hv
  obtain ⟨hb,w⟩:=h hv
  obtain ⟨hz,w'⟩:=h' hb
  refine ⟨hz,?_⟩
  intro n hn hl hu
  by_cases hy:n <= y
  · exact w n hn hl hy
  exact w' n hn (by omega) hu
lemma chain_mono {m t z x a:ℕ} {D:List ℕ}
    (h:chain m t z D x a = true) : x <= t:=by
  induction D generalizing x a with
  | nil =>
    simp only [chain,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.1.le
  | cons d D ih =>
    rw [chain,aL,aL,Bool.and_eq_true] at h
    exact (Nat.le_add_right _ _).trans (ih h.2)
lemma ph {m t z x a:ℕ} {D:List ℕ}
    (hm:∀ i,2 <= i -> i <= 300000 -> (m.testBit i = false ↔ Nat.Prime i))
    (hx:1 <= x) (ht:t <= 300000) (h:chain m t z D x a = true) : Cert x a t z:=by
  induction D generalizing x a with
  | nil =>
    simp only [chain,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨rfl,rfl⟩:=h
    exact fun hv => ⟨hv,fun n _ h1 h2 => False.elim (Nat.not_lt_of_ge h2 h1)⟩
  | cons d D ih =>
    rw [chain,aL,aL,Bool.and_eq_true] at h
    have hu:=(chain_mono h.2).trans ht
    have hp:x < x+2^d:=Nat.lt_add_of_pos_right (by positivity)
    apply Cert.join _ (ih (hx.trans hp.le) h.2)
    intro hv
    have hw:=hv.add (pg ek d x m hx hu hm)
    rw [add_sub_cancel] at hw
    exact ⟨hw,kS ek hx hp hu hv hw h.1⟩
set_option maxRecDepth 8192 in
lemma l7:aU 300001 547 ps = true:=by decide +kernel
lemma aj {x a t z:ℕ} {D:List ℕ}
    (hx:1 <= x) (ht:t <= 300000) (h:strip x a t z D = true) : Cert x a t z:=by
  rw [strip,aL] at h
  exact ph (fun i h2 hi => cO _ _ _ l7 i h2 (by omega)) hx ht h
lemma pk:Valid 0 (P 1):=by
  rw [show P 1 = 0 by simp [P,Finset.sum_filter]]
  exact Valid.zero
end MWindow
namespace MWindow
open Finset Mert ArithmeticFunction A047802Blocks
private lemma l8 (t b:ℕ) (ht:t = 300000) (hb:b = 547) :
    M t - P t =
      ∑ v ∈ ((Icc 2 b ×ˢ Icc 2 18:Finset (ℕ × ℕ)).filter
        fun v => v.1.Prime ∧ v.1 ^ v.2 <= t),
        Real.log (v.1:ℝ) / (↑(v.1^v.2) : ℝ):=by
  trans ∑ n ∈ (Icc 1 t:Finset ℕ) with ¬ n.Prime ∧ IsPrimePow n,
    vonMangoldt n / (n:ℝ)
  · rw [M,P,Nat.floor_natCast,
      Finset.sum_filter,Finset.sum_filter,<- Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro n _
    by_cases h:n.Prime
    · simp [h,vonMangoldt_apply_prime h]
    · by_cases hp:IsPrimePow n
      · simp [h,hp]
      · simp [h,hp,vonMangoldt_apply]
  symm
  refine Finset.sum_bij (fun v _ => v.1 ^ v.2) ?_ ?_ ?_ ?_
  · rintro ⟨p,k⟩ h
    simp only [mem_filter,mem_product,mem_Icc] at h ⊢
    obtain ⟨⟨⟨hl,_⟩,⟨hk,_⟩⟩,hp,hu⟩:=h
    refine ⟨⟨Nat.one_le_pow _ _ (by omega),hu⟩,?_,hp.isPrimePow.pow (by omega)⟩
    intro he
    have:=(he.pow_eq_iff.mp (rfl:p ^ k = p ^ k)).2
    omega
  · rintro ⟨p,k⟩ hp ⟨q,j⟩ hq h
    simp only [mem_filter,mem_product,mem_Icc,Prod.mk.injEq] at hp hq h ⊢
    exact hp.2.1.pow_inj' hq.2.1 (by omega) (by omega) h
  · intro n hn
    simp only [mem_filter,mem_Icc] at hn
    obtain ⟨⟨_,hu⟩,hn,p,k,hp,hk,rfl⟩:=hn
    have h:=hp.nat_prime
    have k2:2 <= k:=by
      by_contra hb
      obtain rfl:k = 1:=by omega
      exact hn (by simpa using h)
    have Ef:p <= b:=by
      by_contra hb
      have:=(Nat.pow_le_pow_left (by omega:548 <= p) 2).trans
        ((Nat.pow_le_pow_right h.pos k2).trans hu)
      norm_num [ht] at this
    have Eg:k <= 18:=by
      by_contra hb
      have:=(Nat.pow_le_pow_left h.two_le 19).trans
        ((Nat.pow_le_pow_right h.pos (by omega:19 <= k)).trans hu)
      norm_num [ht] at this
    refine ⟨(p,k),?_,rfl⟩
    simp only [mem_filter,mem_product,mem_Icc]
    exact ⟨⟨⟨h.two_le,Ef⟩,k2,Eg⟩,h,hu⟩
  · rintro ⟨p,k⟩ h
    simp only [mem_filter,mem_product,mem_Icc] at h
    change Real.log (p:ℝ) / (↑(p^k):ℝ) = vonMangoldt (p^k) / _
    rw [vonMangoldt_apply_pow (by omega:k ≠ 0),vonMangoldt_apply_prime h.2.1]
private def bD (f:ℕ -> ℕ) : ℕ -> ℕ
  | 0 => 0
  | n+1 => bD f n + f (n+2)
private lemma kh (f:ℕ -> ℕ) (g:ℕ -> ℝ) (n:ℕ)
    (h:∀ i,2 <= i -> i <= n+1 -> Valid (f i) (g i)) :
    Valid (bD f n) (∑ i ∈ Icc 2 (n+1),g i):=by
  induction n with
  | zero =>
    rw [Icc_eq_empty_of_lt (by decide:0+1 < 2),Finset.sum_empty,bD]
    exact Valid.zero
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (show 2 <= n+1+1 by omega),bD]
    exact (ih (fun i hl hu => h i hl (by omega))).add (h (n+2) (by omega) le_rfl)
private def eD:List ℕ:=[2,3,5,7,11,13,17,19,23]
private def i1:ℕ:=cm 548 eD
private lemma m0 (p:ℕ) (hl:2 <= p) (hu:p < 548) :
    i1.testBit p = false ↔ p.Prime :=
  cO 548 23 eD (by decide +kernel) p hl hu
private def eZ (p:ℕ) : ℕ :=
  if i1.testBit p = false then
    bD (fun k => aT (p^k) fun d =>
      if d <= 300000 then eX p / d + sep * ((eY p + d - 1) / d) else 0) 17
  else 0
private lemma m1:Valid (bD eZ 546) (M 300000 - P 300000):=by
  have h:=l8 300000 547 rfl rfl
  norm_num only [Nat.cast_ofNat] at h
  rw [h,sum_filter,sum_product]
  apply kh
  intro p hl hu
  simp only [eZ,m0 p hl (by omega)]
  by_cases hp:p.Prime
  · rw [if_pos hp]
    apply kh
    intro k _ _
    rw [aL]
    simp only [hp,true_and]
    by_cases h:p^k <= 300000
    · rw [if_pos h,if_pos h]
      exact kg ek p (p^k) hl (by omega) (pow_pos hp.pos _)
    · rw [if_neg h,if_neg h]
      exact Valid.zero
  · simp only [hp,false_and,if_false,Finset.sum_const_zero]
    exact Valid.zero
private lemma pl:bD eZ 546 = 8283858329597924738686:=by
  decide +kernel
lemma offset:(750:ℝ)/1000 <= M 300000 - P 300000 ∧ M 300000 - P 300000 <= 756/1000:=by
  have h:=m1
  rw [pl] at h
  norm_num [Valid,sep,scale] at h
  constructor <;> linarith only [h.1,h.2]
end MWindow
namespace MWindow
open Mert
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma Eh:strip 1 0 4277 77535767892433879027087 [11,9,8,7,5,4,2,3,3,3,3,3,3,3,3,4,3,4,4,5,5,5,5,5,5,5,4,4,5,5,4,5,5,4,4,4,4,4,4,4,4,4,3,4,3,3,4,3,3,4,4,4,4,4,5,4,4,5,4,4,4,5,4,3,3,4,4,4,4,4,4,4,4,4,5,5,4,3,4,3] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma Ei:strip 4277 77535767892433879027087 7909 84184089713570936617116 [3,3,5,4,4,5,5,5,5,5,5,5,5,5,5,5,5,5,5,6,5,5,5,5,5,5,5,5,5,6,6,6,5,5,5,5,5,5,6,5,5,6,6,5,5,5,5,6,6,6,6,6,6,5,5,5,6,6,6,6,6,6,6,6,6,5,6,6,6,6,6,6,6,6,6,6,6,6,6,6] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma Ej:strip 7909 84184089713570936617116 12389 89050203162474767720746 [6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,7,6,6,7,7,6,6,7,7,7,7,7,7,6,6,7,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma Ek:strip 12389 89050203162474767720746 16805 92410400921785943463384 [6,6,6,6,7,7,6,7,7,7,7,7,6,6,7,7,7,7,6,6,6,6,6,6,6,6,6,7,7,6,7,7,7,7,7,7,7,7,7,7,7,7,7] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma El:strip 16805 92410400921785943463384 21221 94968114700071262445752 [7,7,7,7,6,7,7,7,7,7,7,7,7,7,7,7,7,7,6,6,6,6,6,6,6,7,7,6,6,6,6,7,7,7,7,7,7,7,6,7,7] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma Em:strip 21221 94968114700071262445752 25637 97039595698618176822144 [7,7,6,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,8,7,7,7,7,7,7,7,7,7,7] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma En:strip 25637 97039595698618176822144 30053 98766374898035141814171 [7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,6,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma Eo:strip 30053 98766374898035141814171 34533 100323371985803595891331 [7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,6,6,7,6,6,7,7,7,7,7,7,7,7,7,7,8,8,7,7,7] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma Ep:strip 34533 100323371985803595891331 39013 101638852719961623636401 [8,8,7,8,7,8,7,7,7,7,7,7,7,7,7,8,7,7,7,8,8,7,7,7,7,7,7,7] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma Er:strip 39013 101638852719961623636401 43365 102817022515686836830212 [7,7,7,8,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,8,8,8,8,8] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma BK:strip 43365 102817022515686836830212 47845 103877909862386053888179 [8,8,7,8,8,7,8,8,8,8,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma BL:strip 47845 103877909862386053888179 52197 104841343403332140105974 [7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,8,8,8,7,7,7,7,7,7,8,8] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma BM:strip 52197 104841343403332140105974 56549 105720939259626044018407 [8,7,8,7,7,8,7,7,7,8,8,7,7,7,8,8,7,7,7,7,7,7,8,7,8] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma BN:strip 56549 105720939259626044018407 60901 106546156738669771519646 [8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma BO:strip 60901 106546156738669771519646 65381 107302763935676214310499 [8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,7,8] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma BP:strip 65381 107302763935676214310499 69861 108019584626032872018064 [8,8,8,8,8,8,7,8,8,8,8,8,8,8,8,8,7,8,7] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma BQ:strip 69861 108019584626032872018064 74213 108697684834641386066005 [7,7,7,7,7,7,7,7,7,8,7,8,8,8,8,8,8,8,8,8,8,8] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma BR:strip 74213 108697684834641386066005 78565 109320968215946938324027 [8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma BT:strip 78565 109320968215946938324027 82917 109927194755723041808963 [8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma BU:strip 82917 109927194755723041808963 87269 110471389108956362035810 [8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma BV:strip 87269 110471389108956362035810 91621 111009631891510432328248 [8,8,8,8,8,7,7,7,7,8,8,8,8,8,8,8,8,8,8] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma BW:strip 91621 111009631891510432328248 95973 111537033645545272545051 [8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma BX:strip 95973 111537033645545272545051 100325 112008306862601794405384 [8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma BY:strip 100325 112008306862601794405384 104677 112472646207489833615095 [8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma BZ:strip 104677 112472646207489833615095 109029 112920731612721933789295 [8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma B0:strip 109029 112920731612721933789295 113381 113352621519540134531091 [8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma B1:strip 113381 113352621519540134531091 117733 113757364186300870015410 [8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma B2:strip 117733 113757364186300870015410 122085 114162634643931705898597 [8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma B3:strip 122085 114162634643931705898597 126437 114546713136439000439363 [8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma B4:strip 126437 114546713136439000439363 130789 114922826050932608709335 [8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma B5:strip 130789 114922826050932608709335 135141 115272107042213853982113 [8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma B6:strip 135141 115272107042213853982113 139493 115631248096431724363307 [8,8,8,8,8,8,9,9,9,9,9,8] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma B7:strip 139493 115631248096431724363307 143845 115968233765950004500303 [9,9,8,9,9,9,9,9,8,8] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma B8:strip 143845 115968233765950004500303 148197 116286969122445395552888 [9,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma B9:strip 148197 116286969122445395552888 152549 116619088517326367226643 [8,8,8,8,8,8,9,9,8,9,9,9] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma Ca:strip 152549 116619088517326367226643 156645 116903832070527288185738 [9,9,9,9,9,9,9,9] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma Cc:strip 156645 116903832070527288185738 160741 117187589999514837286478 [9,9,9,9,9,8,8,9,9] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma Cd:strip 160741 117187589999514837286478 165093 117475143201848426108052 [9,9,9,8,8,9,8,8,8,9,9] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma Ce:strip 165093 117475143201848426108052 169445 117748722853841108647662 [8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma Cf:strip 169445 117748722853841108647662 173797 118032953262766322825265 [8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma Cg:strip 173797 118032953262766322825265 178149 118300887673516812241576 [8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma Ch:strip 178149 118300887673516812241576 182501 118571063490397571577892 [8,8,8,8,8,8,8,9,9,8,8,8,8,8,8] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma Ci:strip 182501 118571063490397571577892 186853 118837478062717659263752 [8,8,8,8,9,8,8,8,8,8,8,8,9,9] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma Cj:strip 186853 118837478062717659263752 190949 119075789807225557445872 [9,9,9,9,9,9,9,9] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma Ck:strip 190949 119075789807225557445872 195045 119306706748897446070118 [9,9,9,9,9,9,9,9] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma Cl:strip 195045 119306706748897446070118 199141 119537279411488445160093 [9,9,9,9,9,9,9,9] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma Cm:strip 199141 119537279411488445160093 203493 119771382348630515297260 [9,9,9,9,8,8,8,9,9,9] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma Cn:strip 203493 119771382348630515297260 207589 119991204167944529464485 [9,8,8,8,8,8,8,8,8,8,9,8,8,8] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma Cp:strip 207589 119991204167944529464485 211685 120214208672099213908100 [9,9,9,9,9,9,9,9] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma Cq:strip 211685 120214208672099213908100 215781 120416234861632796869288 [9,9,9,9,9,9,9,9] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma Cr:strip 215781 120416234861632796869288 219877 120624026895640000557328 [9,9,9,8,9,8,8,8,9,9] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma Ct:strip 219877 120624026895640000557328 223973 120826526517288318250278 [9,9,9,9,9,9,9,9] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma Cu:strip 223973 120826526517288318250278 228069 121023273939402315928924 [9,9,9,9,9,9,9,9] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma Cv:strip 228069 121023273939402315928924 232165 121229204933431274500103 [9,9,9,9,9,9,9,9] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma Cw:strip 232165 121229204933431274500103 236261 121409713270291424410545 [9,9,9,9,9,9,9,9] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma Cx:strip 236261 121409713270291424410545 240613 121607260753140885651008 [9,9,9,8,8,8,9,8,8,9,9] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma Cy:strip 240613 121607260753140885651008 244965 121810539757009483303716 [8,8,8,9,9,9,9,9,9,9] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma Cz:strip 244965 121810539757009483303716 249061 121995672747528202798260 [9,9,9,9,9,9,9,9] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma CA:strip 249061 121995672747528202798260 253157 122172073241876768542294 [9,9,9,9,9,9,9,9] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma CB:strip 253157 122172073241876768542294 257253 122345887836609407415576 [9,9,9,9,9,9,9,9] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma CD:strip 257253 122345887836609407415576 261349 122517177622791181963745 [9,9,9,9,9,9,9,9] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma CF:strip 261349 122517177622791181963745 265445 122687023220241080722403 [9,9,9,9,8,9,9,8,9] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma CH:strip 265445 122687023220241080722403 269541 122864240153650317394433 [9,9,9,9,9,9,9,9] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma CJ:strip 269541 122864240153650317394433 273637 123026858476452884465590 [9,9,9,9,9,9,9,9] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma CK:strip 273637 123026858476452884465590 277733 123190237367732268604284 [9,9,9,9,9,9,9,9] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma CL:strip 277733 123190237367732268604284 281829 123352372818013264850334 [9,9,9,9,9,9,9,9] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma CM:strip 281829 123352372818013264850334 285925 123510920603634266600925 [9,9,9,9,9,9,9,9] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma CQ:strip 285925 123510920603634266600925 290021 123661122099842906155584 [9,9,9,9,9,9,9,9] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma CS:strip 290021 123661122099842906155584 294373 123822626511813418859121 [9,9,9,9,9,9,9,9,8] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma CT:strip 294373 123822626511813418859121 298725 123979125200285895398100 [9,9,9,8,8,8,8,9,8,8,8,8,8] = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma CV:strip 298725 123979125200285895398100 300000 124023119797419927215689 [8,8,8,8,7,6,5,4,3,1,0] = true:=by exact of_decide_eq_true rfl
lemma w0:Cert 1 0 4277 77535767892433879027087:=aj (by decide) (by decide) Eh
lemma w1:Cert 4277 77535767892433879027087 7909 84184089713570936617116:=aj (by decide) (by decide) Ei
lemma w2:Cert 7909 84184089713570936617116 12389 89050203162474767720746:=aj (by decide) (by decide) Ej
lemma w3:Cert 12389 89050203162474767720746 16805 92410400921785943463384:=aj (by decide) (by decide) Ek
lemma w4:Cert 16805 92410400921785943463384 21221 94968114700071262445752:=aj (by decide) (by decide) El
lemma w5:Cert 21221 94968114700071262445752 25637 97039595698618176822144:=aj (by decide) (by decide) Em
lemma w6:Cert 25637 97039595698618176822144 30053 98766374898035141814171:=aj (by decide) (by decide) En
lemma w7:Cert 30053 98766374898035141814171 34533 100323371985803595891331:=aj (by decide) (by decide) Eo
lemma w8:Cert 34533 100323371985803595891331 39013 101638852719961623636401:=aj (by decide) (by decide) Ep
lemma w9:Cert 39013 101638852719961623636401 43365 102817022515686836830212:=aj (by decide) (by decide) Er
lemma Ga:Cert 43365 102817022515686836830212 47845 103877909862386053888179:=aj (by decide) (by decide) BK
lemma Gb:Cert 47845 103877909862386053888179 52197 104841343403332140105974:=aj (by decide) (by decide) BL
lemma Gc:Cert 52197 104841343403332140105974 56549 105720939259626044018407:=aj (by decide) (by decide) BM
lemma Gd:Cert 56549 105720939259626044018407 60901 106546156738669771519646:=aj (by decide) (by decide) BN
lemma Ge:Cert 60901 106546156738669771519646 65381 107302763935676214310499:=aj (by decide) (by decide) BO
lemma Gf:Cert 65381 107302763935676214310499 69861 108019584626032872018064:=aj (by decide) (by decide) BP
lemma Gg:Cert 69861 108019584626032872018064 74213 108697684834641386066005:=aj (by decide) (by decide) BQ
lemma Gh:Cert 74213 108697684834641386066005 78565 109320968215946938324027:=aj (by decide) (by decide) BR
lemma Gi:Cert 78565 109320968215946938324027 82917 109927194755723041808963:=aj (by decide) (by decide) BT
lemma Gj:Cert 82917 109927194755723041808963 87269 110471389108956362035810:=aj (by decide) (by decide) BU
lemma Gk:Cert 87269 110471389108956362035810 91621 111009631891510432328248:=aj (by decide) (by decide) BV
lemma Gl:Cert 91621 111009631891510432328248 95973 111537033645545272545051:=aj (by decide) (by decide) BW
lemma Gm:Cert 95973 111537033645545272545051 100325 112008306862601794405384:=aj (by decide) (by decide) BX
lemma Gn:Cert 100325 112008306862601794405384 104677 112472646207489833615095:=aj (by decide) (by decide) BY
lemma Gp:Cert 104677 112472646207489833615095 109029 112920731612721933789295:=aj (by decide) (by decide) BZ
lemma Gq:Cert 109029 112920731612721933789295 113381 113352621519540134531091:=aj (by decide) (by decide) B0
lemma Gr:Cert 113381 113352621519540134531091 117733 113757364186300870015410:=aj (by decide) (by decide) B1
lemma Gs:Cert 117733 113757364186300870015410 122085 114162634643931705898597:=aj (by decide) (by decide) B2
lemma Gt:Cert 122085 114162634643931705898597 126437 114546713136439000439363:=aj (by decide) (by decide) B3
lemma Gu:Cert 126437 114546713136439000439363 130789 114922826050932608709335:=aj (by decide) (by decide) B4
lemma Gv:Cert 130789 114922826050932608709335 135141 115272107042213853982113:=aj (by decide) (by decide) B5
lemma Gw:Cert 135141 115272107042213853982113 139493 115631248096431724363307:=aj (by decide) (by decide) B6
lemma Gx:Cert 139493 115631248096431724363307 143845 115968233765950004500303:=aj (by decide) (by decide) B7
lemma Gy:Cert 143845 115968233765950004500303 148197 116286969122445395552888:=aj (by decide) (by decide) B8
lemma Gz:Cert 148197 116286969122445395552888 152549 116619088517326367226643:=aj (by decide) (by decide) B9
lemma GA:Cert 152549 116619088517326367226643 156645 116903832070527288185738:=aj (by decide) (by decide) Ca
lemma GB:Cert 156645 116903832070527288185738 160741 117187589999514837286478:=aj (by decide) (by decide) Cc
lemma GC:Cert 160741 117187589999514837286478 165093 117475143201848426108052:=aj (by decide) (by decide) Cd
lemma GD:Cert 165093 117475143201848426108052 169445 117748722853841108647662:=aj (by decide) (by decide) Ce
lemma GF:Cert 169445 117748722853841108647662 173797 118032953262766322825265:=aj (by decide) (by decide) Cf
lemma GG:Cert 173797 118032953262766322825265 178149 118300887673516812241576:=aj (by decide) (by decide) Cg
lemma GH:Cert 178149 118300887673516812241576 182501 118571063490397571577892:=aj (by decide) (by decide) Ch
lemma GI:Cert 182501 118571063490397571577892 186853 118837478062717659263752:=aj (by decide) (by decide) Ci
lemma GJ:Cert 186853 118837478062717659263752 190949 119075789807225557445872:=aj (by decide) (by decide) Cj
lemma GK:Cert 190949 119075789807225557445872 195045 119306706748897446070118:=aj (by decide) (by decide) Ck
lemma GN:Cert 195045 119306706748897446070118 199141 119537279411488445160093:=aj (by decide) (by decide) Cl
lemma GO:Cert 199141 119537279411488445160093 203493 119771382348630515297260:=aj (by decide) (by decide) Cm
lemma GQ:Cert 203493 119771382348630515297260 207589 119991204167944529464485:=aj (by decide) (by decide) Cn
lemma GS:Cert 207589 119991204167944529464485 211685 120214208672099213908100:=aj (by decide) (by decide) Cp
lemma GU:Cert 211685 120214208672099213908100 215781 120416234861632796869288:=aj (by decide) (by decide) Cq
lemma GV:Cert 215781 120416234861632796869288 219877 120624026895640000557328:=aj (by decide) (by decide) Cr
lemma GW:Cert 219877 120624026895640000557328 223973 120826526517288318250278:=aj (by decide) (by decide) Ct
lemma GX:Cert 223973 120826526517288318250278 228069 121023273939402315928924:=aj (by decide) (by decide) Cu
lemma GY:Cert 228069 121023273939402315928924 232165 121229204933431274500103:=aj (by decide) (by decide) Cv
lemma GZ:Cert 232165 121229204933431274500103 236261 121409713270291424410545:=aj (by decide) (by decide) Cw
lemma G0:Cert 236261 121409713270291424410545 240613 121607260753140885651008:=aj (by decide) (by decide) Cx
lemma G1:Cert 240613 121607260753140885651008 244965 121810539757009483303716:=aj (by decide) (by decide) Cy
lemma G3:Cert 244965 121810539757009483303716 249061 121995672747528202798260:=aj (by decide) (by decide) Cz
lemma G4:Cert 249061 121995672747528202798260 253157 122172073241876768542294:=aj (by decide) (by decide) CA
lemma G5:Cert 253157 122172073241876768542294 257253 122345887836609407415576:=aj (by decide) (by decide) CB
lemma G6:Cert 257253 122345887836609407415576 261349 122517177622791181963745:=aj (by decide) (by decide) CD
lemma G7:Cert 261349 122517177622791181963745 265445 122687023220241080722403:=aj (by decide) (by decide) CF
lemma G8:Cert 265445 122687023220241080722403 269541 122864240153650317394433:=aj (by decide) (by decide) CH
lemma G9:Cert 269541 122864240153650317394433 273637 123026858476452884465590:=aj (by decide) (by decide) CJ
lemma Ha:Cert 273637 123026858476452884465590 277733 123190237367732268604284:=aj (by decide) (by decide) CK
lemma Hb:Cert 277733 123190237367732268604284 281829 123352372818013264850334:=aj (by decide) (by decide) CL
lemma Hc:Cert 281829 123352372818013264850334 285925 123510920603634266600925:=aj (by decide) (by decide) CM
lemma Hd:Cert 285925 123510920603634266600925 290021 123661122099842906155584:=aj (by decide) (by decide) CQ
lemma He:Cert 290021 123661122099842906155584 294373 123822626511813418859121:=aj (by decide) (by decide) CS
lemma Hf:Cert 294373 123822626511813418859121 298725 123979125200285895398100:=aj (by decide) (by decide) CT
lemma Hg:Cert 298725 123979125200285895398100 300000 124023119797419927215689:=aj (by decide) (by decide) CV
lemma whole:Cert 1 0 300000 124023119797419927215689 :=
  (Cert.join (Cert.join (Cert.join (Cert.join (Cert.join (Cert.join w0 w1) (Cert.join w2 w3)) (Cert.join (Cert.join w4 w5) (Cert.join w6 w7))) (Cert.join (Cert.join (Cert.join w8 w9) (Cert.join Ga Gb)) (Cert.join (Cert.join Gc Gd) (Cert.join Ge (Cert.join Gf Gg))))) (Cert.join (Cert.join (Cert.join (Cert.join Gh Gi) (Cert.join Gj Gk)) (Cert.join (Cert.join Gl Gm) (Cert.join Gn (Cert.join Gp Gq)))) (Cert.join (Cert.join (Cert.join Gr Gs) (Cert.join Gt Gu)) (Cert.join (Cert.join Gv Gw) (Cert.join Gx (Cert.join Gy Gz)))))) (Cert.join (Cert.join (Cert.join (Cert.join (Cert.join GA GB) (Cert.join GC GD)) (Cert.join (Cert.join GF GG) (Cert.join GH (Cert.join GI GJ)))) (Cert.join (Cert.join (Cert.join GK GN) (Cert.join GO GQ)) (Cert.join (Cert.join GS GU) (Cert.join GV (Cert.join GW GX))))) (Cert.join (Cert.join (Cert.join (Cert.join GY GZ) (Cert.join G0 G1)) (Cert.join (Cert.join G3 G4) (Cert.join G5 (Cert.join G6 G7)))) (Cert.join (Cert.join (Cert.join G8 G9) (Cert.join Ha Hb)) (Cert.join (Cert.join Hc Hd) (Cert.join He (Cert.join Hf Hg)))))))
lemma window (n:ℕ) (hl:2999 <= n) (hu:n <= 300000) :
    -(3:ℝ)/1000 <= P n - Real.log ((n:ℝ)+1) + 133/100 ∧
    P n - Real.log (n:ℝ) + 133/100 <= 24/1000 :=
  (whole (by simpa only [Nat.cast_one] using pk)).2 n hl (by omega) hu
end MWindow
namespace Mert
def mask (n:ℕ):=(1 <<< (56*n)) - 1
def series (L d:ℕ):=mask ((L / d + 1)*d) / mask d
def base (L s d:ℕ):=series L d <<< (56*(d-1-s%d))
def f1 (L s:ℕ) (A:List Coeff) (v:Coeff -> ℕ) :=
  (A.map (fun c => v c * c.d * base L s c.d)).sum % (1 <<< (56*L))
def before (L s:ℕ) (T:List Cut) (v:Cut -> ℕ) :=
  ((T.map (fun z => if z.t <= s+L then (v z) <<< (56*(z.t-(s+1))) else 0)).sum * series L 1)
    % (1 <<< (56*L))
def hold {α:Type} (m:ℕ) (f:ℕ -> α) : α :=
  match m + 1 with
  | 0 => f m
  | k + 1 => f k
def wide:ℕ:=2^72
def aR (p m:ℕ):=m + wide * p
def wJ (k jp jm ep em g:ℕ) : ℕ :=
  let p:=(g / wide) + jp/k
  let m:=(g % wide) + jm/k
  if (k+1)*(10000000010000 + m + k) <= (k+1)*p + ep ∧
     (k+1)*(p + k) <= (k+1)*(9999999990000 + m) + em then aR p m
  else 0
def walk:ℕ -> ℕ -> ℕ -> ℕ -> ℕ -> ℕ -> ℕ -> ℕ
  | 0,s,jp,jm,ep,em,g => wJ (s+1) jp jm ep em g
  | n+1,s,jp,jm,ep,em,g =>
    let w:=2^n
    hold (walk n s (jp &&& mask w) (jm &&& mask w) (ep &&& mask w) (em &&& mask w) g) fun h =>
      if h = 0 then 0
      else walk n (s+w) (jp >>> (56*w)) (jm >>> (56*w)) (ep >>> (56*w)) (em >>> (56*w)) h
def verify (n s gp gm:ℕ) (A:List Coeff) (T:List Cut) : ℕ :=
  let L:=2^n
  hold (f1 L s A Coeff.p) fun jp =>
  hold (f1 L s A Coeff.m) fun jm =>
  hold (before L s T Cut.p) fun ep =>
  hold (before L s T Cut.m) fun em =>
  walk n s jp jm ep em (aR gp gm)
end Mert
namespace Mert
open Finset
def ay:ℕ:=2^56
lemma f2:0 < ay:=by decide
lemma f3:1 < ay:=by decide
def pack (L:ℕ) (f:ℕ -> ℕ):=∑ i ∈ range L,f i * ay^i
lemma cu {L:ℕ} {f g:ℕ -> ℕ} (h:∀ i < L,f i = g i) :
    pack L f = pack L g :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]
lemma a9 (L:ℕ) (f g:ℕ -> ℕ) :
    pack L (fun i => f i + g i) = pack L f + pack L g:=by
  simp only [pack,add_mul,sum_add_distrib]
lemma cG (L c:ℕ) (f:ℕ -> ℕ) :
    pack L (fun i => c * f i) = c * pack L f:=by
  simp only [pack,mul_assoc,mul_sum]
lemma bh (L R:ℕ) (f:ℕ -> ℕ) :
    pack (L+R) f = pack L f + ay ^ L * pack R (fun i => f (L+i)):=by
  simp only [pack,sum_range_add,mul_sum,pow_add]
  congr 1
  apply sum_congr rfl
  intros
  ring
lemma cv {L:ℕ} {f:ℕ -> ℕ} (h:∀ i < L,f i < ay) :
    pack L f < ay^L:=by
  induction L with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,sum_range_succ,pow_succ]
    have hn:=ih (fun i hi => h i (by omega))
    change pack n f + _ < _
    have ht:=Nat.mul_le_mul_right (ay ^ n) (show f n + 1 <= ay from h n (by omega))
    rw [add_mul,one_mul,mul_comm ay] at ht
    omega
lemma dO {L R:ℕ} {f:ℕ -> ℕ} (ki:L <= R) (h:∀ i < L,f i < ay) :
    pack R f % (ay^L) = pack L f:=by
  obtain ⟨v,rfl⟩:=Nat.exists_eq_add_of_le ki
  rw [bh,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (cv h)]
lemma dP {L R:ℕ} {f:ℕ -> ℕ} (h:∀ i < L,f i < ay) :
    pack (L+R) f / (ay^L) = pack R (fun i => f (L+i)):=by
  rw [bh,Nat.add_mul_div_left _ _ (pow_pos f2 _),
    Nat.div_eq_of_lt (cv h),zero_add]
lemma kj {L i:ℕ} {f:ℕ -> ℕ} (hi:i < L) (h:∀ j < L,f j < ay) :
    (pack L f / ay^i) % ay = f i:=by
  obtain ⟨r,hr⟩:=Nat.exists_eq_add_of_le (show i + 1 <= L from hi)
  rw [add_assoc,add_comm 1] at hr
  subst L
  rw [dP (fun j hj => h j (by omega))]
  have hh:=dO (f:=fun j => f (i+j)) (L:=1) (R:=r+1)
    (by omega) (fun j hj => h _ (by omega))
  simpa [pack] using hh
lemma c7 (n:ℕ) : mask n = ay^n-1:=by
  simp [mask,ay,Nat.shiftLeft_eq,pow_mul]
lemma eE {d:ℕ} (hd:0 < d) (n:ℕ) :
    mask (n*d) / mask d = ∑ j ∈ range n,ay^(d*j):=by
  have hp:=one_lt_pow₀ f3 hd.ne'
  rw [c7,c7,mul_comm n d,pow_mul]
  have h:=geom_sum_mul_add (ay^d-1) n
  rw [Nat.sub_add_cancel hp.le] at h
  simp_rw [pow_mul]
  rw [<- h,Nat.add_sub_cancel,Nat.mul_div_cancel _ (by omega)]
lemma e3 (L:ℕ) : mask L / mask 1 = pack L (fun _ => 1):=by
  simpa [pack] using eE (d:=1) (by decide) L
lemma cW {L:ℕ} {R:ℕ} (ki:L <= R) (f:ℕ -> ℕ) :
    pack R f ≡ pack L f [MOD ay^L]:=by
  obtain ⟨v,rfl⟩:=Nat.exists_eq_add_of_le ki
  rw [bh]
  exact Nat.add_mul_mod_self_left _ _ _
lemma du (L:ℕ) : series L 1 ≡ pack L (fun _ => 1) [MOD ay^L]:=by
  simp only [series,Nat.div_one,mul_one,e3]
  exact cW (by omega) _
lemma eb (L t:ℕ) : ay^t * series L 1 ≡
    pack L (fun i => if t <= i then 1 else 0) [MOD ay^L]:=by
  let f:=fun i => if t <= i then (1:ℕ) else 0
  have h0:pack t f = 0:=by
    apply sum_eq_zero
    intro i hi
    simp [f,not_le.mpr (mem_range.mp hi)]
  have he:pack (t+L) f = ay^t * pack L (fun _ => 1):=by
    rw [bh,h0,zero_add]
    simp [f]
  apply ((du L).mul_left (ay^t)).trans
  rw [<- he]
  exact cW (by omega) f
lemma f4 {I:Type} (s:Finset I) {n:ℕ} (f g:I -> ℕ)
    (h:∀ i ∈ s,f i ≡ g i [MOD n]) :
    ∑ i ∈ s,f i ≡ ∑ i ∈ s,g i [MOD n]:=by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))
lemma kT (L t:ℕ) :
    ay^t ≡ pack L (fun i => if i = t then 1 else 0) [MOD ay^L]:=by
  by_cases ht:t < L
  · simp [pack,ht,Nat.ModEq]
  · have h:ay^L ∣ ay^t:=pow_dvd_pow ay (by omega)
    simp [pack,ht,Nat.ModEq,Nat.mod_eq_zero_of_dvd h]
lemma tG (L s d:ℕ) (hd:0 < d) :
    base L s d ≡ pack L (fun i => if d ∣ s+i+1 then 1 else 0) [MOD ay^L]:=by
  let W:=range (L/d+1)
  let t (j:ℕ):=d*j + (d-1-s%d)
  let f (j i:ℕ):=if i = t j then (1:ℕ) else 0
  have ht (j:ℕ) : s + t j + 1 = d * (s/d + 1 + j):=by
    have:=Nat.mod_lt s hd
    have:=Nat.div_add_mod s d
    unfold t
    rw [mul_add,mul_add,mul_one]
    omega
  have hg:base L s d = ∑ j ∈ W,ay^(t j):=by
    rw [base,Nat.shiftLeft_eq,series,eE hd,sum_mul]
    simp only [W,t,pow_add,ay,pow_mul]
  have hp:pack L (fun i => if d ∣ s+i+1 then 1 else 0) =
      (∑ j ∈ W,pack L (f j)):=by
    trans pack L (fun i => ∑ j ∈ W,f j i)
    · apply cu
      intro i hi
      by_cases hv:d ∣ s+i+1
      · rw [if_pos hv]
        obtain ⟨q,hq⟩:=hv
        have hle:s/d+1 <= q:=by
          by_contra! h
          have hh:=Nat.mul_le_mul_left d (show q <= s/d by omega)
          have:=Nat.div_add_mod s d
          omega
        obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le hle
        have he:i = t j:=by have:=ht j; omega
        have hj:j ∈ W:=by
          have h1:j <= L/d:=(Nat.le_div_iff_mul_le hd).mpr (by
            rw [mul_comm]
            unfold t at he
            omega)
          exact mem_range.mpr (by omega)
        rw [sum_eq_single_of_mem j hj]
        · simp [f,he]
        · intro b _ hb
          have hh:i ≠ t b:=by
            intro eq
            apply hb
            have hh:d*b = d*j:=by unfold t at eq he; omega
            exact Nat.eq_of_mul_eq_mul_left hd hh
          simp [f,hh]
      · rw [if_neg hv]
        symm
        apply sum_eq_zero
        intro j _
        have hh:i ≠ t j:=fun eq => hv ⟨_,eq.symm ▸ ht j⟩
        simp [f,hh]
    simp only [pack,sum_mul]
    rw [sum_comm]
  rw [hg,hp]
  exact f4 W _ _ (fun j _ => kT L (t j))
lemma e4 (L:ℕ) (f:ℕ -> ℕ) (h:∀ i < L,f i < ay) :
    (pack (L+L) f &&& mask L) = pack L f:=by
  rw [c7,ay,←pow_mul,Nat.and_two_pow_sub_one_eq_mod,pow_mul]
  exact dO (by omega) h
lemma e5 (L:ℕ) (f:ℕ -> ℕ) (h:∀ i < L,f i < ay) :
    (pack (L+L) f >>> (56*L)) = pack L (fun i => f (L+i)):=by
  rw [Nat.shiftRight_eq_div_pow,pow_mul]
  exact dP h
end Mert
namespace Mert
open Finset
def jump (A:List Coeff) (v:Coeff -> ℕ) (k:ℕ) : ℕ :=
  (A.map fun c => if c.d ∣ k then v c * c.d else 0).sum
lemma pU (A:List Coeff) (v:Coeff -> ℕ) (hv:∀ c,v c <= c.p + c.m) (k:ℕ) :
    jump A v k <= (A.map fun c => c.d * (c.p + c.m)).sum:=by
  induction A with
  | nil => simp [jump]
  | cons c A ih =>
    simp only [jump,List.map_cons,List.sum_cons]
    apply Nat.add_le_add _ ih
    split
    · rw [mul_comm]
      exact Nat.mul_le_mul_left c.d (hv c)
    · exact Nat.zero_le _
lemma kU (v:Coeff -> ℕ) (hv:∀ c,v c <= c.p + c.m) (k:ℕ) :
    jump AA v k < ay:=by
  exact lt_of_le_of_lt (pU AA v hv k) (lt_of_le_of_lt fW (by decide))
lemma f5 (L s:ℕ) (A:List Coeff) (v:Coeff -> ℕ)
    (hd:∀ c ∈ A,1 <= c.d) :
    (A.map (fun c => v c * c.d * base L s c.d)).sum ≡
      pack L (fun i => jump A v (s+i+1)) [MOD ay^L]:=by
  induction A with
  | nil => simp [jump,pack,Nat.ModEq]
  | cons c A ih =>
    simp only [List.forall_mem_cons] at hd
    simp only [List.map_cons,List.sum_cons,jump]
    rw [a9]
    refine Nat.ModEq.add ?_ (ih hd.2)
    have h:=(tG L s c.d hd.1).mul_left (v c * c.d)
    rw [<- cG] at h
    simpa only [mul_ite,mul_zero,mul_one] using h
lemma cH (L s:ℕ) (v:Coeff -> ℕ) (hv:∀ c,v c <= c.p + c.m) :
    f1 L s AA v = pack L (fun i => jump AA v (s+i+1)):=by
  have h:=f5 L s AA v (fun c hc => (fU c hc).1)
  unfold Nat.ModEq at h
  rw [Nat.mod_eq_of_lt (cv (f:=fun i => jump AA v (s+i+1)) (L:=L)
    (fun _ _ => kU v hv _))] at h
  simpa only [f1,Nat.shiftLeft_eq,one_mul,ay,pow_mul] using h
lemma el (L s:ℕ) (z:Cut) (v:Cut -> ℕ) :
    (if z.t <= s+L then v z <<< (56*(z.t-(s+1))) else 0) * series L 1 ≡
      pack L (fun i => if z.t <= s+i+1 then v z else 0) [MOD ay^L]:=by
  split
  · rw [Nat.shiftLeft_eq,mul_assoc]
    have he:pack L (fun i => if z.t <= s+i+1 then v z else 0) =
        v z * pack L (fun i => if z.t-(s+1) <= i then 1 else 0):=by
      rw [<- cG]
      apply cu
      intro i _
      simp [show z.t-(s+1) <= i ↔ z.t <= s+i+1 by omega]
    rw [he]
    simpa only [ay,pow_mul] using (eb L (z.t-(s+1))).mul_left (v z)
  · have he:pack L (fun i => if z.t <= s+i+1 then v z else 0) = 0:=by
      apply sum_eq_zero
      intro i hi
      have:=mem_range.mp hi
      dsimp only
      rw [if_neg (by omega),zero_mul]
    rw [he,zero_mul]
lemma dQ (L s:ℕ) (T:List Cut) (v:Cut -> ℕ) :
    (T.map (fun z => if z.t <= s+L then (v z) <<< (56*(z.t-(s+1))) else 0)).sum * series L 1 ≡
      pack L (fun i => (T.map fun z => if z.t <= s+i+1 then v z else 0).sum) [MOD ay^L]:=by
  induction T with
  | nil => simp [pack,Nat.ModEq]
  | cons z T ih =>
    simp only [List.map_cons,List.sum_cons,add_mul]
    rw [a9]
    exact (el L s z v).add ih
lemma f6 (v:Cut -> ℕ) (hv:(TT.map v).sum = 852000000000000) (k:ℕ) :
    bu v k < ay:=by
  refine lt_of_le_of_lt ?_ (show (TT.map v).sum < ay by rw [hv]; decide)
  unfold bu
  suffices hh:∀ T:List Cut,(T.map fun z => if z.t <= k then v z else 0).sum <=
      (T.map v).sum from hh TT
  intro T
  induction T with
  | nil => simp
  | cons z T ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (by split <;> omega) ih
lemma c9 (L s:ℕ) (v:Cut -> ℕ) (hv:(TT.map v).sum = 852000000000000) :
    before L s TT v = pack L (fun i => bu v (s+i+1)):=by
  have h:=dQ L s TT v
  unfold Nat.ModEq at h
  change _ = (pack L (fun i => bu v (s+i+1))) % ay^L at h
  rw [Nat.mod_eq_of_lt (cv (f:=fun i => bu v (s+i+1)) (L:=L)
    (fun _ _ => f6 v hv _))] at h
  simpa only [before,Nat.shiftLeft_eq,one_mul,ay,pow_mul] using h
def a6 (v:Coeff -> ℕ) (k:ℕ) : ℕ :=
  ∑ i ∈ range k,jump AA v (i+1) / (i+1)
lemma f7 (v:Coeff -> ℕ) (k:ℕ) :
    a6 v (k+1) = a6 v k + jump AA v (k+1) / (k+1) :=
  sum_range_succ _ k
lemma rD (v:Coeff -> ℕ) (hv:∀ c,v c <= c.p + c.m)
    (k:ℕ) (hk:k <= 51200) : a6 v k < wide:=by
  calc
    _ <= ∑ _ ∈ range k,1669600000000000 :=
      sum_le_sum fun i _ =>
        (Nat.div_le_self _ _).trans ((pU AA v hv _).trans fW)
    _ = k * 1669600000000000:=by rw [sum_const,card_range,smul_eq_mul]
    _ <= 51200 * 1669600000000000:=Nat.mul_le_mul_right _ hk
    _ < wide:=by decide
end Mert
namespace Mert
def Good (k:ℕ) : Prop :=
  (k+1)*(10000000010000 + a6 Coeff.m k + k) <= (k+1)*a6 Coeff.p k + bu Cut.p k ∧
  (k+1)*(a6 Coeff.p k + k) <= (k+1)*(9999999990000 + a6 Coeff.m k) + bu Cut.m k
def state (k:ℕ) : ℕ:=aR (a6 Coeff.p k) (a6 Coeff.m k)
def dk (n s g:ℕ) : ℕ :=
  walk n s
    (pack (2^n) (fun i => jump AA Coeff.p (s+i+1)))
    (pack (2^n) (fun i => jump AA Coeff.m (s+i+1)))
    (pack (2^n) (fun i => bu Cut.p (s+i+1)))
    (pack (2^n) (fun i => bu Cut.m (s+i+1))) g
lemma gf {α:Type} (m:ℕ) (f:ℕ -> α) : hold m f = f m:=rfl
lemma tH (n s a b:ℕ) :
    verify n s a b AA TT = dk n s (aR a b):=by
  simp only [verify,gf,dk]
  rw [cH _ _ _ (fun c => Nat.le_add_right _ _),
      cH _ _ _ (fun c => Nat.le_add_left _ _),
      c9 _ _ _ c5.1,c9 _ _ _ c5.2]
lemma vi (f:ℕ -> ℕ) : pack 1 f = f 0:=by simp [pack]
lemma tI (s:ℕ) (hs:s <= 51200) (hn:dk 0 s (state s) ≠ 0) :
    dk 0 s (state s) = state (s+1) ∧ Good (s+1):=by
  have hw:0 < wide:=by decide
  have hm:=rD Coeff.m (fun c => Nat.le_add_left _ _) s hs
  have hp:state s / wide = a6 Coeff.p s:=by
    rw [state,aR,Nat.add_mul_div_left _ _ hw,Nat.div_eq_of_lt hm,zero_add]
  have hq:state s % wide = a6 Coeff.m s:=by
    rw [state,aR,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hm]
  simp only [dk,pow_zero,vi,add_zero,walk,wJ,hp,hq,←f7] at hn ⊢
  split at hn
  · rename_i h
    rw [if_pos h]
    exact ⟨rfl,h⟩
  · exact (hn rfl).elim
lemma tJ (n s g:ℕ) :
    dk (n+1) s g =
      if dk n s g = 0 then 0 else dk n (s+2^n) (dk n s g):=by
  have h1 (i:ℕ) (_:i < 2^n) : jump AA Coeff.p (s+i+1) < ay :=
    kU _ (fun c => Nat.le_add_right _ _) _
  have h2 (i:ℕ) (_:i < 2^n) : jump AA Coeff.m (s+i+1) < ay :=
    kU _ (fun c => Nat.le_add_left _ _) _
  have h3 (i:ℕ) (_:i < 2^n) : bu Cut.p (s+i+1) < ay :=
    f6 _ c5.1 _
  have h4 (i:ℕ) (_:i < 2^n) : bu Cut.m (s+i+1) < ay :=
    f6 _ c5.2 _
  unfold dk
  rw [show (2:ℕ)^(n+1)=2^n+2^n by rw [pow_succ,mul_two],walk]
  simp only [gf,e4 _ _ h1,e4 _ _ h2,e4 _ _ h3,e4 _ _ h4,
    e5 _ _ h1,e5 _ _ h2,e5 _ _ h3,e5 _ _ h4,←add_assoc]
lemma tK (n s:ℕ) (hs:s+2^n <= 51200) (hn:dk n s (state s) ≠ 0) :
    dk n s (state s) = state (s+2^n) ∧ ∀ k:ℕ,s < k -> k <= s+2^n -> Good k:=by
  induction n generalizing s with
  | zero =>
    rw [pow_zero]
    obtain ⟨he,hg⟩:=tI s (by omega) hn
    exact ⟨he,fun k hk Dv => (show k=s+1 by omega).symm ▸ hg⟩
  | succ n ih =>
    rw [tJ] at hn ⊢
    rw [pow_succ,mul_two] at hs ⊢
    split at hn
    · contradiction
    · rename_i dY
      rw [if_neg dY]
      obtain ⟨hl,gl⟩:=ih s ((Nat.add_le_add_left (Nat.le_add_right _ _) _).trans hs) dY
      rw [hl] at hn ⊢
      obtain ⟨hr,gr⟩:=ih (s+2^n) (by omega) hn
      rw [hr,add_assoc s]
      refine ⟨rfl,?_⟩
      intro k hk he
      by_cases h:k <= s+2^n
      · exact gl k hk h
      · exact gr k (by omega) (by omega)
def aN (s a b:ℕ) : Prop :=
  state s = aR a b ∧ ∀ k:ℕ,1 <= k -> k <= s -> Good k
lemma initial:aN 0 0 0:=by
  refine ⟨?_,fun k hk hz => by omega⟩
  simp [state,a6]
lemma advance {n s a b c d:ℕ} (h:aN s a b)
    (hv:verify n s a b AA TT = aR c d) (hs:s+2^n <= 51200)
    (hp:aR c d ≠ 0) : aN (s+2^n) c d:=by
  rw [tH,←h.1] at hv
  obtain ⟨he,hg⟩:=tK n s hs (hv ▸ hp)
  refine ⟨he.symm.trans hv,?_⟩
  intro k hk Dv
  by_cases hb:k <= s
  · exact h.2 k hk hb
  · exact hg k (by omega) Dv
end Mert
namespace Mert
open Finset
noncomputable def hsum (A:List Coeff) (v:Coeff -> ℕ) (k:ℕ) : ℝ :=
  (A.map fun c => (v c:ℝ) * H ((k:ℝ) / c.d)).sum
lemma CW (k d:ℕ) :
    H (↑(k+1:ℕ) / d) = H ((k:ℝ) / d) +
      (if d ∣ k+1 then (d:ℝ) / ↑(k+1:ℕ) else 0):=by
  simp only [H,Nat.floor_div_natCast,Nat.floor_natCast]
  by_cases hv:d ∣ k+1
  · rw [if_pos hv,Nat.succ_div_of_dvd hv,sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le _))]
    congr 1
    have hk:(0:ℝ) < ↑(k+1:ℕ):=by positivity
    have hm:(0:ℝ) < ↑(k/d+1:ℕ):=by positivity
    rw [div_eq_div_iff hm.ne' hk.ne',one_mul]
    exact_mod_cast (show k+1 = d * (k/d+1) by
      rw [←Nat.succ_div_of_dvd hv,Nat.mul_div_cancel' hv])
  · rw [if_neg hv,Nat.succ_div_of_not_dvd hv,add_zero]
lemma tL (A:List Coeff) (v:Coeff -> ℕ) (k:ℕ) :
    hsum A v (k+1) = hsum A v k + (jump A v (k+1):ℝ) / ↑(k+1:ℕ):=by
  induction A with
  | nil => simp [hsum,jump]
  | cons c A ih =>
    unfold hsum jump at *
    simp only [List.map_cons,List.sum_cons,ih,CW k c.d]
    split <;> simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_zero] <;> ring
lemma rE (u n:ℕ) (hn:0 < n) :
    (↑(u/n):ℝ) <= (u:ℝ)/n ∧ (u:ℝ)/n <= (↑(u/n):ℝ) + 1:=by
  have cz:0 < (n:ℝ):=by exact_mod_cast hn
  rw [le_div_iff₀ cz,div_le_iff₀ cz]
  constructor
  · exact_mod_cast Nat.div_mul_le_self u n
  · have hh:u <= (u/n+1)*n:=by
      rw [add_mul,one_mul,mul_comm (u/n)]
      have:=Nat.mod_lt u hn
      have:=Nat.div_add_mod u n
      omega
    exact_mod_cast hh
lemma i2 (v:Coeff -> ℕ) (k:ℕ) :
    (a6 v k:ℝ) <= hsum AA v k ∧ hsum AA v k <= (a6 v k:ℝ) + k:=by
  induction k with
  | zero =>
    have h0 (A:List Coeff) : hsum A v 0 = 0:=by
      simp [hsum,H]
    simp [a6,h0]
  | succ k ih =>
    rw [f7,tL,Nat.cast_add]
    obtain ⟨hl,hu⟩:=rE (jump AA v (k+1)) (k+1) (by omega)
    refine ⟨add_le_add ih.1 hl,?_⟩
    refine (add_le_add ih.2 hu).trans_eq ?_
    rw [Nat.cast_add,Nat.cast_one]
    ring
lemma xd (x:ℝ) :
    G x = (hsum AA Coeff.p ⌊x⌋₊ - hsum AA Coeff.m ⌊x⌋₊) / 10000000000000:=by
  suffices hh:∀ A:List Coeff,(A.map fun c => c.b * H (x / c.d)).sum =
      (hsum A Coeff.p ⌊x⌋₊ - hsum A Coeff.m ⌊x⌋₊) / 10000000000000 from hh AA
  intro A
  induction A with
  | nil => simp [hsum]
  | cons c A ih =>
    have he:H (x/c.d) = H ((⌊x⌋₊:ℝ)/c.d):=by
      simp only [H,Nat.floor_div_natCast,Nat.floor_natCast]
    unfold hsum at *
    simp only [List.map_cons,List.sum_cons,ih,he]
    rw [Coeff.b]
    ring
end Mert
namespace Mert
lemma dh {x y:ℝ} (hx:0 <= x) {k e:ℕ} (ht:x <= (k:ℝ)+1)
    (hy:((k:ℝ)+1) * y <= e) : x * (y / 10000000000000) <= (e:ℝ) / 10000000000000:=by
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  by_cases h:0 <= y
  · exact (mul_le_mul_of_nonneg_right ht h).trans hy
  · exact (mul_nonpos_of_nonneg_of_nonpos hx (not_le.mp h).le).trans (Nat.cast_nonneg _)
lemma kk {x c p m:ℝ} (hx:0 <= x)
    (hl:0.999999999 <= c) (hu:c <= 1.000000001)
    {k gp gm ep em:ℕ} (ht:x <= (k:ℝ)+1)
    (hp:(gp:ℝ) <= p ∧ p <= (gp:ℝ) + k)
    (hm:(gm:ℝ) <= m ∧ m <= (gm:ℝ) + k)
    (hn:(k+1)*(10000000010000 + gm + k) <= (k+1)*gp + ep ∧
          (k+1)*(gp + k) <= (k+1)*(9999999990000 + gm) + em) :
    x * (c - (p-m)/10000000000000) <= (ep:ℝ)/10000000000000 ∧
    x * ((p-m)/10000000000000 - c) <= (em:ℝ)/10000000000000:=by
  have yR:((k:ℝ)+1)*(10000000010000 + gm + k) <= ((k:ℝ)+1)*gp + ep:=by
    exact_mod_cast hn.1
  have Hh:((k:ℝ)+1)*(gp + k) <= ((k:ℝ)+1)*(9999999990000 + gm) + em:=by
    exact_mod_cast hn.2
  constructor
  · rw [show c - (p-m)/10000000000000 = (10000000000000*c + m - p)/10000000000000 by ring]
    apply dh hx ht
    calc
      _ <= ((k:ℝ)+1)*(10000000010000 + gm + k - gp) :=
        mul_le_mul_of_nonneg_left (by linarith only [hu,hp.1,hm.2]) (by positivity)
      _ <= _:=by linarith only [yR]
  · rw [show (p-m)/10000000000000-c = (p-(10000000000000*c+m))/10000000000000 by ring]
    apply dh hx ht
    calc
      _ <= ((k:ℝ)+1)*(gp + k - (9999999990000 + gm)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hl,hp.2,hm.1]) (by positivity)
      _ <= _:=by linarith only [Hh]
lemma fk (hc:∀ k:ℕ,1 <= k -> k <= 50000 -> Good k)
    (hl:0.999999999 <= C) (hu:C <= 1.000000001) {x:ℝ}
    (hx:1 <= x) (hk:x < 50001) :
    x * (C - G x) <= E Cut.p x ∧ x * (G x - C) <= E Cut.m x:=by
  have ey:0 <= x:=by linarith
  have Hi:1 <= ⌊x⌋₊:=(Nat.le_floor_iff ey).mpr (by simpa using hx)
  have Hj:⌊x⌋₊ <= 50000:=by
    have hh:⌊x⌋₊ < 50001:=(Nat.floor_lt ey).mpr (by norm_cast)
    omega
  rw [xd,rn _ ey,rn _ ey]
  exact kk ey hl hu (Nat.lt_floor_add_one x).le
    (i2 Coeff.p _) (i2 Coeff.m _) (hc _ Hi Hj)
end Mert
namespace Mert
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma xe:verify 11 0 0 0 AA TT = aR 136104040021688 126107435712250:=by exact of_decide_eq_true rfl
lemma rF:aN 2048 136104040021688 126107435712250 :=
  @advance 11 0 0 0 136104040021688 126107435712250 initial xe (by decide) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma xg:verify 11 2048 136104040021688 126107435712250 AA TT = aR 151067094342389 141060085364188:=by exact of_decide_eq_true rfl
lemma rG:aN 4096 151067094342389 141060085364188 :=
  @advance 11 2048 136104040021688 126107435712250 151067094342389 141060085364188 rF xg (by decide) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma xh:verify 11 4096 151067094342389 141060085364188 AA TT = aR 159801038712812 149804959097474:=by exact of_decide_eq_true rfl
lemma rH:aN 6144 159801038712812 149804959097474 :=
  @advance 11 4096 151067094342389 141060085364188 159801038712812 149804959097474 rG xh (by decide) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma xi:verify 11 6144 159801038712812 149804959097474 AA TT = aR 166016029506127 156016627232760:=by exact of_decide_eq_true rfl
lemma rI:aN 8192 166016029506127 156016627232760 :=
  @advance 11 6144 159801038712812 149804959097474 166016029506127 156016627232760 rH xi (by decide) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma xj:verify 11 8192 166016029506127 156016627232760 AA TT = aR 170822496884507 160825178381700:=by exact of_decide_eq_true rfl
lemma rJ:aN 10240 170822496884507 160825178381700 :=
  @advance 11 8192 166016029506127 156016627232760 170822496884507 160825178381700 rI xj (by decide) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma xk:verify 11 10240 170822496884507 160825178381700 AA TT = aR 174759819724036 164760656113108:=by exact of_decide_eq_true rfl
lemma rK:aN 12288 174759819724036 164760656113108 :=
  @advance 11 10240 170822496884507 160825178381700 174759819724036 164760656113108 rJ xk (by decide) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma xl:verify 11 12288 174759819724036 164760656113108 AA TT = aR 178082702002628 168082217474454:=by exact of_decide_eq_true rfl
lemma rL:aN 14336 178082702002628 168082217474454 :=
  @advance 11 12288 174759819724036 164760656113108 178082702002628 168082217474454 rK xl (by decide) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma xm:verify 11 14336 178082702002628 168082217474454 AA TT = aR 180966982031568 170967585364058:=by exact of_decide_eq_true rfl
lemma rM:aN 16384 180966982031568 170967585364058 :=
  @advance 11 14336 178082702002628 168082217474454 180966982031568 170967585364058 rL xm (by decide) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma xo:verify 11 16384 180966982031568 170967585364058 AA TT = aR 183507719619256 173508018163534:=by exact of_decide_eq_true rfl
lemma rN:aN 18432 183507719619256 173508018163534 :=
  @advance 11 16384 180966982031568 170967585364058 183507719619256 173508018163534 rM xo (by decide) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma xp:verify 11 18432 183507719619256 173508018163534 AA TT = aR 185780215054172 175780265602643:=by exact of_decide_eq_true rfl
lemma rO:aN 20480 185780215054172 175780265602643 :=
  @advance 11 18432 183507719619256 173508018163534 185780215054172 175780265602643 rN xp (by decide) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma vj:verify 11 20480 185780215054172 175780265602643 AA TT = aR 187834817328623 177836745975596:=by exact of_decide_eq_true rfl
lemma m2:aN 22528 187834817328623 177836745975596 :=
  @advance 11 20480 185780215054172 175780265602643 187834817328623 177836745975596 rO vj (by decide) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma vk:verify 11 22528 187834817328623 177836745975596 AA TT = aR 189716341191508 179715653684482:=by exact of_decide_eq_true rfl
lemma m3:aN 24576 189716341191508 179715653684482 :=
  @advance 11 22528 187834817328623 177836745975596 189716341191508 179715653684482 m2 vk (by decide) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma vl:verify 11 24576 189716341191508 179715653684482 AA TT = aR 191441710493024 181442640406607:=by exact of_decide_eq_true rfl
lemma m4:aN 26624 191441710493024 181442640406607 :=
  @advance 11 24576 189716341191508 179715653684482 191441710493024 181442640406607 m3 vl (by decide) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma vm:verify 11 26624 191441710493024 181442640406607 AA TT = aR 193041461367364 183039169652955:=by exact of_decide_eq_true rfl
lemma m5:aN 28672 193041461367364 183039169652955 :=
  @advance 11 26624 191441710493024 181442640406607 193041461367364 183039169652955 m4 vm (by decide) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma vn:verify 11 28672 193041461367364 183039169652955 AA TT = aR 194528688010403 184528959359878:=by exact of_decide_eq_true rfl
lemma m6:aN 30720 194528688010403 184528959359878 :=
  @advance 11 28672 193041461367364 183039169652955 194528688010403 184528959359878 m5 vn (by decide) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma vo:verify 11 30720 194528688010403 184528959359878 AA TT = aR 195921327873780 185922383435303:=by exact of_decide_eq_true rfl
lemma m7:aN 32768 195921327873780 185922383435303 :=
  @advance 11 30720 194528688010403 184528959359878 195921327873780 185922383435303 m6 vo (by decide) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma vq:verify 11 32768 195921327873780 185922383435303 AA TT = aR 197230044513904 187230670350723:=by exact of_decide_eq_true rfl
lemma m8:aN 34816 197230044513904 187230670350723 :=
  @advance 11 32768 195921327873780 185922383435303 197230044513904 187230670350723 m7 vq (by decide) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma vr:verify 11 34816 197230044513904 187230670350723 AA TT = aR 198464238817474 188464488318526:=by exact of_decide_eq_true rfl
lemma m9:aN 36864 198464238817474 188464488318526 :=
  @advance 11 34816 197230044513904 187230670350723 198464238817474 188464488318526 m8 vr (by decide) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma vt:verify 11 36864 198464238817474 188464488318526 AA TT = aR 199628641737282 189628662971184:=by exact of_decide_eq_true rfl
lemma nc:aN 38912 199628641737282 189628662971184 :=
  @advance 11 36864 198464238817474 188464488318526 199628641737282 189628662971184 m9 vt (by decide) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma vu:verify 11 38912 199628641737282 189628662971184 AA TT = aR 200736490166404 190737174949984:=by exact of_decide_eq_true rfl
lemma ng:aN 40960 200736490166404 190737174949984 :=
  @advance 11 38912 199628641737282 189628662971184 200736490166404 190737174949984 nc vu (by decide) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma vv:verify 11 40960 200736490166404 190737174949984 AA TT = aR 201788571464517 191788798669367:=by exact of_decide_eq_true rfl
lemma nh:aN 43008 201788571464517 191788798669367 :=
  @advance 11 40960 200736490166404 190737174949984 201788571464517 191788798669367 ng vv (by decide) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma vw:verify 11 43008 201788571464517 191788798669367 AA TT = aR 202793412314248 192793097399843:=by exact of_decide_eq_true rfl
lemma nj:aN 45056 202793412314248 192793097399843 :=
  @advance 11 43008 201788571464517 191788798669367 202793412314248 192793097399843 nh vw (by decide) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma vx:verify 11 45056 202793412314248 192793097399843 AA TT = aR 203753152971369 193752984902860:=by exact of_decide_eq_true rfl
lemma nk:aN 47104 203753152971369 193752984902860 :=
  @advance 11 45056 202793412314248 192793097399843 203753152971369 193752984902860 nj vx (by decide) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma vy:verify 11 47104 203753152971369 193752984902860 AA TT = aR 204671073440362 194671193887786:=by exact of_decide_eq_true rfl
lemma nn:aN 49152 204671073440362 194671193887786 :=
  @advance 11 47104 203753152971369 193752984902860 204671073440362 194671193887786 nk vy (by decide) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma vz:verify 11 49152 204671073440362 194671193887786 AA TT = aR 205551821916142 195552106636228:=by exact of_decide_eq_true rfl
lemma np:aN 51200 205551821916142 195552106636228 :=
  @advance 11 49152 204671073440362 194671193887786 205551821916142 195552106636228 nn vz (by decide) (by decide)
lemma checked (k:ℕ) (hk:1 <= k) (hle:k <= 50000) : Good k :=
  np.2 k hk (hle.trans (by decide))
end Mert
namespace Mert
lemma envelope (hl:0.999999999 <= C) (hu:C <= 1.000000001) {x:ℝ}
    (hx:1 <= x) (hk:x < 50001) :
    x * (C - G x) <= E Cut.p x ∧ x * (G x - C) <= E Cut.m x :=
  fk checked hl hu hx hk
end Mert
lemma nq:bP.H2:=by
  have he:=Mert.constants
  have hm:=Mert.rt he (Mert.envelope he.1.1 he.1.2)
  exact Mert.products _ (Mert.ka hm MWindow.window MWindow.offset)
end

section
namespace bz
namespace af
private def e6:List Bool -> ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * e6 bs
private def nt {p:ℕ} (a acc:ZMod p) : List Bool -> ZMod p
  | [] => acc
  | b :: bs => nt (a * a) (if b then acc * a else acc) bs
lemma f8 {p:ℕ} (a:ZMod p) (k:ℕ) : (a * a) ^ k = a ^ (2 * k):=by
  rw [<- pow_two,pow_mul]
lemma pV {p:ℕ} (a acc:ZMod p) (bs:List Bool) :
    nt a acc bs = acc * a ^ e6 bs:=by
  induction bs generalizing a acc with
  | nil => simp [nt,e6]
  | cons b bs ih =>
    rw [nt,ih,e6]
    cases b with
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte,f8]
      rw [show (0:ℕ) + 2 * e6 bs = 2 * e6 bs by omega]
    | true =>
      simp only [↓reduceIte,f8]
      rw [pow_add,pow_one,mul_assoc]
lemma pow_eq_one {p e:ℕ} {a:ZMod p} {bs:List Bool} (hb:e6 bs = e)
    (wK:nt a 1 bs = 1) : a ^ e = 1:=by
  rw [<- hb]
  rw [pV] at wK
  simpa using wK
lemma ah {p e:ℕ} {a:ZMod p} {bs:List Bool} (hb:e6 bs = e)
    (wK:nt a 1 bs ≠ 1) : a ^ e ≠ 1:=by
  rw [<- hb]
  have hz:nt a 1 bs = a ^ e6 bs:=by rw [pV]; simp
  rwa [hz] at wK
lemma aw {q:ℕ} (hq:q.Prime) :
    ∀ l:List ℕ,(∀ m ∈ l,m.Prime) -> q ∣ l.prod -> q ∈ l:=by
  intro l
  induction l with
  | nil => intro _ h; exact absurd h (Nat.Prime.not_dvd_one hq)
  | cons m l ih =>
    intro fQ aC
    rw [List.prod_cons] at aC
    rcases hq.dvd_mul.mp aC with h | h
    · exact List.mem_cons.mpr
        (Or.inl (((fQ m List.mem_cons_self).dvd_iff_eq hq.ne_one).mp h).symm)
    · exact List.mem_cons_of_mem m
        (ih (fun x hx => fQ x (List.mem_cons_of_mem m hx)) h)
end af
private lemma bf {x lo p:ℕ} (kY:lo <= x) (hi:x < p) (hp:p.Prime)
    (Ie:50 * p <= 51 * lo) :
    ∃ q:ℕ,q.Prime ∧ x < q ∧ 50 * q <= 51 * x :=
  ⟨p,hp,hi,by omega⟩
private def tM:List Bool :=
[
  false,false,true,false,true,true,false,false,false,true,true,true]
private def nw:List Bool :=
[
  false,true,false,true,true,false,false,false,true,true,true]
private def nx:List Bool :=
[
  false,false,true,true,true,true,false,true,false,false,true]
private def rP:List Bool :=
[
  false,false,true,false,false,true]
private lemma rQ:Nat.Prime 3637:=by
  have aM:3637 - 1 = (([2,2,3,3,101] : List ℕ)).prod:=by norm_num [List.prod]
  refine lucas_primality _ (2:ZMod 3637)
    (af.pow_eq_one (bs:=tM) (by decide) (by decide +kernel)) ?_
  intro q hq aC
  rw [aM] at aC
  have aW:∀ m ∈ ([2,2,3,3,101] : List ℕ),m.Prime:=by
    intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact (by norm_num) | exact (by norm_num) | exact (by norm_num) | norm_num
  have aD:q ∈ ([2,2,3,3,101] : List ℕ):=af.aw hq _ aW aC
  simp only [List.mem_cons,List.not_mem_nil,or_false] at aD
  rcases aD with rfl | rfl | rfl | rfl | rfl
  · exact af.ah (bs:=nw) (by decide) (by decide +kernel)
  · exact af.ah (bs:=nw) (by decide) (by decide +kernel)
  · exact af.ah (bs:=nx) (by decide) (by decide +kernel)
  · exact af.ah (bs:=nx) (by decide) (by decide +kernel)
  · exact af.ah (bs:=rP) (by decide) (by decide +kernel)
private def tN:List Bool :=
[
  false,false,true,true,true,true,true,false,false,true,true,true]
private def nA:List Bool :=
[
  false,true,true,true,true,true,false,false,true,true,true]
private def nB:List Bool :=
[
  false,false,true,false,true,false,true,true,false,false,true]
private def rR:List Bool :=
[
  false,false,true,false,false,true]
private lemma rS:Nat.Prime 3709:=by
  have aM:3709 - 1 = (([2,2,3,3,103] : List ℕ)).prod:=by norm_num [List.prod]
  refine lucas_primality _ (2:ZMod 3709)
    (af.pow_eq_one (bs:=tN) (by decide) (by decide +kernel)) ?_
  intro q hq aC
  rw [aM] at aC
  have aW:∀ m ∈ ([2,2,3,3,103] : List ℕ),m.Prime:=by
    intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact (by norm_num) | exact (by norm_num) | exact (by norm_num) | norm_num
  have aD:q ∈ ([2,2,3,3,103] : List ℕ):=af.aw hq _ aW aC
  simp only [List.mem_cons,List.not_mem_nil,or_false] at aD
  rcases aD with rfl | rfl | rfl | rfl | rfl
  · exact af.ah (bs:=nA) (by decide) (by decide +kernel)
  · exact af.ah (bs:=nA) (by decide) (by decide +kernel)
  · exact af.ah (bs:=nB) (by decide) (by decide +kernel)
  · exact af.ah (bs:=nB) (by decide) (by decide +kernel)
  · exact af.ah (bs:=rR) (by decide) (by decide +kernel)
private def tO:List Bool :=
[
  false,true,false,false,false,false,true,true,false,true,true,true]
private def vA:List Bool :=
[
  true,false,false,false,false,true,true,false,true,true,true]
private def pn:List Bool :=
[
  false,true]
private lemma rT:Nat.Prime 3779:=by
  have aM:3779 - 1 = (([2,1889] : List ℕ)).prod:=by norm_num [List.prod]
  refine lucas_primality _ (2:ZMod 3779)
    (af.pow_eq_one (bs:=tO) (by decide) (by decide +kernel)) ?_
  intro q hq aC
  rw [aM] at aC
  have aW:∀ m ∈ ([2,1889] : List ℕ),m.Prime:=by
    intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl
    all_goals first | exact (by norm_num) | exact (by norm_num) | norm_num
  have aD:q ∈ ([2,1889] : List ℕ):=af.aw hq _ aW aC
  simp only [List.mem_cons,List.not_mem_nil,or_false] at aD
  rcases aD with rfl | rfl
  · exact af.ah (bs:=vA) (by decide) (by decide +kernel)
  · exact af.ah (bs:=pn) (by decide) (by decide +kernel)
private def tP:List Bool :=
[
  false,false,true,true,false,false,false,false,true,true,true,true]
private def nC:List Bool :=
[
  false,true,true,false,false,false,false,true,true,true,true]
private def nD:List Bool :=
[
  false,false,true,false,false,false,false,false,true,false,true]
private def rU:List Bool :=
[
  false,false,true,false,false,true]
private lemma rV:Nat.Prime 3853:=by
  have aM:3853 - 1 = (([2,2,3,3,107] : List ℕ)).prod:=by norm_num [List.prod]
  refine lucas_primality _ (2:ZMod 3853)
    (af.pow_eq_one (bs:=tP) (by decide) (by decide +kernel)) ?_
  intro q hq aC
  rw [aM] at aC
  have aW:∀ m ∈ ([2,2,3,3,107] : List ℕ),m.Prime:=by
    intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact (by norm_num) | exact (by norm_num) | exact (by norm_num) | norm_num
  have aD:q ∈ ([2,2,3,3,107] : List ℕ):=af.aw hq _ aW aC
  simp only [List.mem_cons,List.not_mem_nil,or_false] at aD
  rcases aD with rfl | rfl | rfl | rfl | rfl
  · exact af.ah (bs:=nC) (by decide) (by decide +kernel)
  · exact af.ah (bs:=nC) (by decide) (by decide +kernel)
  · exact af.ah (bs:=nD) (by decide) (by decide +kernel)
  · exact af.ah (bs:=nD) (by decide) (by decide +kernel)
  · exact af.ah (bs:=rU) (by decide) (by decide +kernel)
private def tQ:List Bool :=
[
  false,false,false,true,true,false,true,false,true,true,true,true]
private def ji:List Bool :=
[
  false,false,true,true,false,true,false,true,true,true,true]
private def rW:List Bool :=
[
  false,false,false,true]
private lemma rX:Nat.Prime 3929:=by
  have aM:3929 - 1 = (([2,2,2,491] : List ℕ)).prod:=by norm_num [List.prod]
  refine lucas_primality _ (3:ZMod 3929)
    (af.pow_eq_one (bs:=tQ) (by decide) (by decide +kernel)) ?_
  intro q hq aC
  rw [aM] at aC
  have aW:∀ m ∈ ([2,2,2,491] : List ℕ),m.Prime:=by
    intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    all_goals first | exact (by norm_num) | exact (by norm_num) | norm_num
  have aD:q ∈ ([2,2,2,491] : List ℕ):=af.aw hq _ aW aC
  simp only [List.mem_cons,List.not_mem_nil,or_false] at aD
  rcases aD with rfl | rfl | rfl | rfl
  · exact af.ah (bs:=ji) (by decide) (by decide +kernel)
  · exact af.ah (bs:=ji) (by decide) (by decide +kernel)
  · exact af.ah (bs:=ji) (by decide) (by decide +kernel)
  · exact af.ah (bs:=rW) (by decide) (by decide +kernel)
private def tR:List Bool :=
[
  false,true,true,false,false,true,false,true,true,true,true,true]
private def vB:List Bool :=
[
  true,true,false,false,true,false,true,true,true,true,true]
private def po:List Bool :=
[
  false,true]
private lemma rY:Nat.Prime 4007:=by
  have aM:4007 - 1 = (([2,2003] : List ℕ)).prod:=by norm_num [List.prod]
  refine lucas_primality _ (5:ZMod 4007)
    (af.pow_eq_one (bs:=tR) (by decide) (by decide +kernel)) ?_
  intro q hq aC
  rw [aM] at aC
  have aW:∀ m ∈ ([2,2003] : List ℕ),m.Prime:=by
    intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl
    all_goals first | exact (by norm_num) | exact (by norm_num) | norm_num
  have aD:q ∈ ([2,2003] : List ℕ):=af.aw hq _ aW aC
  simp only [List.mem_cons,List.not_mem_nil,or_false] at aD
  rcases aD with rfl | rfl
  · exact af.ah (bs:=vB) (by decide) (by decide +kernel)
  · exact af.ah (bs:=po) (by decide) (by decide +kernel)
private def tS:List Bool :=
[
  false,true,true,true,false,true,true,true,true,true,true,true]
private def vC:List Bool :=
[
  true,true,true,false,true,true,true,true,true,true,true]
private def pv:List Bool :=
[
  false,true]
private lemma rZ:Nat.Prime 4079:=by
  have aM:4079 - 1 = (([2,2039] : List ℕ)).prod:=by norm_num [List.prod]
  refine lucas_primality _ (11:ZMod 4079)
    (af.pow_eq_one (bs:=tS) (by decide) (by decide +kernel)) ?_
  intro q hq aC
  rw [aM] at aC
  have aW:∀ m ∈ ([2,2039] : List ℕ),m.Prime:=by
    intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl
    all_goals first | exact (by norm_num) | exact (by norm_num) | norm_num
  have aD:q ∈ ([2,2039] : List ℕ):=af.aw hq _ aW aC
  simp only [List.mem_cons,List.not_mem_nil,or_false] at aD
  rcases aD with rfl | rfl
  · exact af.ah (bs:=vC) (by decide) (by decide +kernel)
  · exact af.ah (bs:=pv) (by decide) (by decide +kernel)
private def tT:List Bool :=
[
  false,true,true,true,true,true,false,false,false,false,false,false,true]
private def vD:List Bool :=
[
  true,true,true,true,true,false,false,false,false,false,false,true]
private def jj:List Bool :=
[
  false,true,false,true,false,true,true,false,true,false,true]
private def vE : List Bool :=
[
  false,true,false,false,true,false,true,false,false,true]
private def tU:List Bool :=
[
  false,true,false,true,true,true,true,false,true]
private lemma r0:Nat.Prime 4159:=by
  have aM:4159 - 1 = (([2,3,3,3,7,11] : List ℕ)).prod:=by norm_num [List.prod]
  refine lucas_primality _ (3:ZMod 4159)
    (af.pow_eq_one (bs:=tT) (by decide) (by decide +kernel)) ?_
  intro q hq aC
  rw [aM] at aC
  have aW:∀ m ∈ ([2,3,3,3,7,11] : List ℕ),m.Prime:=by
    intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact (by norm_num) | exact (by norm_num) | exact (by norm_num) | exact (by norm_num) | norm_num
  have aD:q ∈ ([2,3,3,3,7,11] : List ℕ):=af.aw hq _ aW aC
  simp only [List.mem_cons,List.not_mem_nil,or_false] at aD
  rcases aD with rfl | rfl | rfl | rfl | rfl | rfl
  · exact af.ah (bs:=vD) (by decide) (by decide +kernel)
  · exact af.ah (bs:=jj) (by decide) (by decide +kernel)
  · exact af.ah (bs:=jj) (by decide) (by decide +kernel)
  · exact af.ah (bs:=jj) (by decide) (by decide +kernel)
  · exact af.ah (bs:=vE) (by decide) (by decide +kernel)
  · exact af.ah (bs:=tU) (by decide) (by decide +kernel)
private def tV:List Bool :=
[
  false,false,false,false,true,false,false,true,false,false,false,false,true]
private def e7:List Bool :=
[
  false,false,false,true,false,false,true,false,false,false,false,true]
private def vF:List Bool :=
[
  false,false,false,false,true,false,true,false,true,true]
private def tW:List Bool :=
[
  false,false,false,false,true,false,true]
private lemma r2:Nat.Prime 4241:=by
  have aM:4241 - 1 = (([2,2,2,2,5,53] : List ℕ)).prod:=by norm_num [List.prod]
  refine lucas_primality _ (3:ZMod 4241)
    (af.pow_eq_one (bs:=tV) (by decide) (by decide +kernel)) ?_
  intro q hq aC
  rw [aM] at aC
  have aW:∀ m ∈ ([2,2,2,2,5,53] : List ℕ),m.Prime:=by
    intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact (by norm_num) | exact (by norm_num) | exact (by norm_num) | norm_num
  have aD:q ∈ ([2,2,2,2,5,53] : List ℕ):=af.aw hq _ aW aC
  simp only [List.mem_cons,List.not_mem_nil,or_false] at aD
  rcases aD with rfl | rfl | rfl | rfl | rfl | rfl
  · exact af.ah (bs:=e7) (by decide) (by decide +kernel)
  · exact af.ah (bs:=e7) (by decide) (by decide +kernel)
  · exact af.ah (bs:=e7) (by decide) (by decide +kernel)
  · exact af.ah (bs:=e7) (by decide) (by decide +kernel)
  · exact af.ah (bs:=vF) (by decide) (by decide +kernel)
  · exact af.ah (bs:=tW) (by decide) (by decide +kernel)
private def tX:List Bool :=
[
  false,false,false,true,false,false,true,true,false,false,false,false,true]
private def jk:List Bool :=
[
  false,false,true,false,false,true,true,false,false,false,false,true]
private def vG:List Bool :=
[
  false,false,false,true,true,false,false,true,true,false,true]
private def r3:List Bool :=
[
  false,false,false,true,true]
private lemma r4:Nat.Prime 4297:=by
  have aM:4297 - 1 = (([2,2,2,3,179] : List ℕ)).prod:=by norm_num [List.prod]
  refine lucas_primality _ (5:ZMod 4297)
    (af.pow_eq_one (bs:=tX) (by decide) (by decide +kernel)) ?_
  intro q hq aC
  rw [aM] at aC
  have aW:∀ m ∈ ([2,2,2,3,179] : List ℕ),m.Prime:=by
    intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact (by norm_num) | exact (by norm_num) | exact (by norm_num) | norm_num
  have aD:q ∈ ([2,2,2,3,179] : List ℕ):=af.aw hq _ aW aC
  simp only [List.mem_cons,List.not_mem_nil,or_false] at aD
  rcases aD with rfl | rfl | rfl | rfl | rfl
  · exact af.ah (bs:=jk) (by decide) (by decide +kernel)
  · exact af.ah (bs:=jk) (by decide) (by decide +kernel)
  · exact af.ah (bs:=jk) (by decide) (by decide +kernel)
  · exact af.ah (bs:=vG) (by decide) (by decide +kernel)
  · exact af.ah (bs:=r3) (by decide) (by decide +kernel)
private def tY:List Bool :=
[
  false,false,true,false,true,false,false,false,true,false,false,false,true]
private def nE : List Bool :=
[
  false,true,false,true,false,false,false,true,false,false,false,true]
private def pw:List Bool :=
[
  false,false,true]
private lemma r5:Nat.Prime 4373:=by
  have aM:4373 - 1 = (([2,2,1093] : List ℕ)).prod:=by norm_num [List.prod]
  refine lucas_primality _ (2:ZMod 4373)
    (af.pow_eq_one (bs:=tY) (by decide) (by decide +kernel)) ?_
  intro q hq aC
  rw [aM] at aC
  have aW:∀ m ∈ ([2,2,1093] : List ℕ),m.Prime:=by
    intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl
    all_goals first | exact (by norm_num) | exact (by norm_num) | norm_num
  have aD:q ∈ ([2,2,1093] : List ℕ):=af.aw hq _ aW aC
  simp only [List.mem_cons,List.not_mem_nil,or_false] at aD
  rcases aD with rfl | rfl | rfl
  · exact af.ah (bs:=nE) (by decide) (by decide +kernel)
  · exact af.ah (bs:=nE) (by decide) (by decide +kernel)
  · exact af.ah (bs:=pw) (by decide) (by decide +kernel)
private def tZ:List Bool :=
[
  false,false,false,true,false,true,true,false,true,false,false,false,true]
private def jl:List Bool :=
[
  false,false,true,false,true,true,false,true,false,false,false,true]
private def r6:List Bool :=
[
  false,false,false,true]
private lemma r7:Nat.Prime 4457:=by
  have aM:4457 - 1 = (([2,2,2,557] : List ℕ)).prod:=by norm_num [List.prod]
  refine lucas_primality _ (3:ZMod 4457)
    (af.pow_eq_one (bs:=tZ) (by decide) (by decide +kernel)) ?_
  intro q hq aC
  rw [aM] at aC
  have aW:∀ m ∈ ([2,2,2,557] : List ℕ),m.Prime:=by
    intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    all_goals first | exact (by norm_num) | exact (by norm_num) | norm_num
  have aD:q ∈ ([2,2,2,557] : List ℕ):=af.aw hq _ aW aC
  simp only [List.mem_cons,List.not_mem_nil,or_false] at aD
  rcases aD with rfl | rfl | rfl | rfl
  · exact af.ah (bs:=jl) (by decide) (by decide +kernel)
  · exact af.ah (bs:=jl) (by decide) (by decide +kernel)
  · exact af.ah (bs:=jl) (by decide) (by decide +kernel)
  · exact af.ah (bs:=r6) (by decide) (by decide +kernel)
private def t3:List Bool :=
[
  false,true,false,true,false,true,false,true,true,false,false,false,true]
private def vH:List Bool :=
[
  true,false,true,false,true,false,true,true,false,false,false,true]
private def vI:List Bool :=
[
  false,true,true,false,false,false,false,true,false,true]
private def t4:List Bool :=
[
  false,true,false,true,false,false,false,false,true]
private def t5:List Bool :=
[
  false,true,true,true,false,true,true,true]
private lemma r8:Nat.Prime 4523:=by
  have aM:4523 - 1 = (([2,7,17,19] : List ℕ)).prod:=by norm_num [List.prod]
  refine lucas_primality _ (5:ZMod 4523)
    (af.pow_eq_one (bs:=t3) (by decide) (by decide +kernel)) ?_
  intro q hq aC
  rw [aM] at aC
  have aW:∀ m ∈ ([2,7,17,19] : List ℕ),m.Prime:=by
    intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    all_goals first | exact (by norm_num) | exact (by norm_num) | exact (by norm_num) | exact (by norm_num) | norm_num
  have aD:q ∈ ([2,7,17,19] : List ℕ):=af.aw hq _ aW aC
  simp only [List.mem_cons,List.not_mem_nil,or_false] at aD
  rcases aD with rfl | rfl | rfl | rfl
  · exact af.ah (bs:=vH) (by decide) (by decide +kernel)
  · exact af.ah (bs:=vI) (by decide) (by decide +kernel)
  · exact af.ah (bs:=t4) (by decide) (by decide +kernel)
  · exact af.ah (bs:=t5) (by decide) (by decide +kernel)
private def t6:List Bool :=
[
  false,true,false,true,true,true,true,true,true,false,false,false,true]
private def vJ:List Bool :=
[
  true,false,true,true,true,true,true,true,false,false,false,true]
private def vK:List Bool :=
[
  false,true,true,true,true,true,true,true,true,false,true]
private def t7:List Bool :=
[
  false,true,false,false,false,true,true,false,true]
private def t8:List Bool :=
[
  false,true,true,true,false,false,true]
private lemma r9:Nat.Prime 4603:=by
  have aM:4603 - 1 = (([2,3,13,59] : List ℕ)).prod:=by norm_num [List.prod]
  refine lucas_primality _ (2:ZMod 4603)
    (af.pow_eq_one (bs:=t6) (by decide) (by decide +kernel)) ?_
  intro q hq aC
  rw [aM] at aC
  have aW:∀ m ∈ ([2,3,13,59] : List ℕ),m.Prime:=by
    intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    all_goals first | exact (by norm_num) | exact (by norm_num) | exact (by norm_num) | exact (by norm_num) | norm_num
  have aD:q ∈ ([2,3,13,59] : List ℕ):=af.aw hq _ aW aC
  simp only [List.mem_cons,List.not_mem_nil,or_false] at aD
  rcases aD with rfl | rfl | rfl | rfl
  · exact af.ah (bs:=vJ) (by decide) (by decide +kernel)
  · exact af.ah (bs:=vK) (by decide) (by decide +kernel)
  · exact af.ah (bs:=t7) (by decide) (by decide +kernel)
  · exact af.ah (bs:=t8) (by decide) (by decide +kernel)
private def t9:List Bool :=
[
  false,true,false,false,true,false,true,false,false,true,false,false,true]
private def vL:List Bool :=
[
  true,false,false,true,false,true,false,false,true,false,false,true]
private def vM:List Bool :=
[
  false,true,false,true,false,true,false,true,true,true]
private def vN:List Bool :=
[
  false,true,true,true,true,false,false,true,false,true]
private def ua:List Bool :=
[
  false,true,true,false,false,false,true]
private lemma se:Nat.Prime 4691:=by
  have aM:4691 - 1 = (([2,5,7,67] : List ℕ)).prod:=by norm_num [List.prod]
  refine lucas_primality _ (2:ZMod 4691)
    (af.pow_eq_one (bs:=t9) (by decide) (by decide +kernel)) ?_
  intro q hq aC
  rw [aM] at aC
  have aW:∀ m ∈ ([2,5,7,67] : List ℕ),m.Prime:=by
    intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    all_goals first | exact (by norm_num) | exact (by norm_num) | exact (by norm_num) | exact (by norm_num) | norm_num
  have aD:q ∈ ([2,5,7,67] : List ℕ):=af.aw hq _ aW aC
  simp only [List.mem_cons,List.not_mem_nil,or_false] at aD
  rcases aD with rfl | rfl | rfl | rfl
  · exact af.ah (bs:=vL) (by decide) (by decide +kernel)
  · exact af.ah (bs:=vM) (by decide) (by decide +kernel)
  · exact af.ah (bs:=vN) (by decide) (by decide +kernel)
  · exact af.ah (bs:=ua) (by decide) (by decide +kernel)
private def ub:List Bool :=
[
  false,true,true,true,false,true,false,true,false,true,false,false,true]
private def vO:List Bool :=
[
  true,true,true,false,true,false,true,false,true,false,false,true]
private def vP:List Bool :=
[
  false,true,false,true,true,true,false,false,false,true,true]
private def sg:List Bool :=
[
  false,true,true]
private lemma si:Nat.Prime 4783:=by
  have aM:4783 - 1 = (([2,3,797] : List ℕ)).prod:=by norm_num [List.prod]
  refine lucas_primality _ (6:ZMod 4783)
    (af.pow_eq_one (bs:=ub) (by decide) (by decide +kernel)) ?_
  intro q hq aC
  rw [aM] at aC
  have aW:∀ m ∈ ([2,3,797] : List ℕ),m.Prime:=by
    intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl
    all_goals first | exact (by norm_num) | exact (by norm_num) | exact (by norm_num) | norm_num
  have aD:q ∈ ([2,3,797] : List ℕ):=af.aw hq _ aW aC
  simp only [List.mem_cons,List.not_mem_nil,or_false] at aD
  rcases aD with rfl | rfl | rfl
  · exact af.ah (bs:=vO) (by decide) (by decide +kernel)
  · exact af.ah (bs:=vP) (by decide) (by decide +kernel)
  · exact af.ah (bs:=sg) (by decide) (by decide +kernel)
private def uc:List Bool :=
[
  false,false,true,true,false,false,false,false,true,true,false,false,true]
private def nF:List Bool :=
[
  false,true,true,false,false,false,false,true,true,false,false,true]
private def ud:List Bool :=
[
  false,false,true,false,true,false,true,true]
private def uf:List Bool :=
[
  false,false,true,true,true,false,true]
private lemma sj:Nat.Prime 4877:=by
  have aM:4877 - 1 = (([2,2,23,53] : List ℕ)).prod:=by norm_num [List.prod]
  refine lucas_primality _ (2:ZMod 4877)
    (af.pow_eq_one (bs:=uc) (by decide) (by decide +kernel)) ?_
  intro q hq aC
  rw [aM] at aC
  have aW:∀ m ∈ ([2,2,23,53] : List ℕ),m.Prime:=by
    intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    all_goals first | exact (by norm_num) | exact (by norm_num) | exact (by norm_num) | norm_num
  have aD:q ∈ ([2,2,23,53] : List ℕ):=af.aw hq _ aW aC
  simp only [List.mem_cons,List.not_mem_nil,or_false] at aD
  rcases aD with rfl | rfl | rfl | rfl
  · exact af.ah (bs:=nF) (by decide) (by decide +kernel)
  · exact af.ah (bs:=nF) (by decide) (by decide +kernel)
  · exact af.ah (bs:=ud) (by decide) (by decide +kernel)
  · exact af.ah (bs:=uf) (by decide) (by decide +kernel)
private def ug:List Bool :=
[
  false,false,true,true,false,true,true,false,true,true,false,false,true]
private def nG:List Bool :=
[
  false,true,true,false,true,true,false,true,true,false,false,true]
private def ui:List Bool :=
[
  false,false,true,false,false,false,true,true,true]
private def sn:List Bool :=
[
  false,false,true,true,false,true]
private lemma su:Nat.Prime 4973:=by
  have aM:4973 - 1 = (([2,2,11,113] : List ℕ)).prod:=by norm_num [List.prod]
  refine lucas_primality _ (2:ZMod 4973)
    (af.pow_eq_one (bs:=ug) (by decide) (by decide +kernel)) ?_
  intro q hq aC
  rw [aM] at aC
  have aW:∀ m ∈ ([2,2,11,113] : List ℕ),m.Prime:=by
    intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    all_goals first | exact (by norm_num) | exact (by norm_num) | exact (by norm_num) | norm_num
  have aD:q ∈ ([2,2,11,113] : List ℕ):=af.aw hq _ aW aC
  simp only [List.mem_cons,List.not_mem_nil,or_false] at aD
  rcases aD with rfl | rfl | rfl | rfl
  · exact af.ah (bs:=nG) (by decide) (by decide +kernel)
  · exact af.ah (bs:=nG) (by decide) (by decide +kernel)
  · exact af.ah (bs:=ui) (by decide) (by decide +kernel)
  · exact af.ah (bs:=sn) (by decide) (by decide +kernel)
private def uj:List Bool :=
[
  false,true,false,false,false,false,true,true,true,true,false,false,true]
private def vQ:List Bool :=
[
  true,false,false,false,false,true,true,true,true,false,false,true]
private def nH:List Bool :=
[
  false,true,true,false,true,false,false,true,false,true,true]
private def sv:List Bool :=
[
  false,true,false,false,true]
private lemma sw:Nat.Prime 5059:=by
  have aM:5059 - 1 = (([2,3,3,281] : List ℕ)).prod:=by norm_num [List.prod]
  refine lucas_primality _ (2:ZMod 5059)
    (af.pow_eq_one (bs:=uj) (by decide) (by decide +kernel)) ?_
  intro q hq aC
  rw [aM] at aC
  have aW:∀ m ∈ ([2,3,3,281] : List ℕ),m.Prime:=by
    intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    all_goals first | exact (by norm_num) | exact (by norm_num) | exact (by norm_num) | norm_num
  have aD:q ∈ ([2,3,3,281] : List ℕ):=af.aw hq _ aW aC
  simp only [List.mem_cons,List.not_mem_nil,or_false] at aD
  rcases aD with rfl | rfl | rfl | rfl
  · exact af.ah (bs:=vQ) (by decide) (by decide +kernel)
  · exact af.ah (bs:=nH) (by decide) (by decide +kernel)
  · exact af.ah (bs:=nH) (by decide) (by decide +kernel)
  · exact af.ah (bs:=sv) (by decide) (by decide +kernel)
private def uk:List Bool :=
[
  false,false,false,false,false,true,false,false,false,false,true,false,true]
private def dR:List Bool :=
[
  false,false,false,false,true,false,false,false,false,true,false,true]
private def vR:List Bool :=
[
  false,false,false,false,false,true,true,true,false,true]
private def um:List Bool :=
[
  false,false,false,false,false,true,true,true]
private lemma sx:Nat.Prime 5153:=by
  have aM:5153 - 1 = (([2,2,2,2,2,7,23] : List ℕ)).prod:=by norm_num [List.prod]
  refine lucas_primality _ (5:ZMod 5153)
    (af.pow_eq_one (bs:=uk) (by decide) (by decide +kernel)) ?_
  intro q hq aC
  rw [aM] at aC
  have aW:∀ m ∈ ([2,2,2,2,2,7,23] : List ℕ),m.Prime:=by
    intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact (by norm_num) | exact (by norm_num) | exact (by norm_num) | norm_num
  have aD:q ∈ ([2,2,2,2,2,7,23] : List ℕ):=af.aw hq _ aW aC
  simp only [List.mem_cons,List.not_mem_nil,or_false] at aD
  rcases aD with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact af.ah (bs:=dR) (by decide) (by decide +kernel)
  · exact af.ah (bs:=dR) (by decide) (by decide +kernel)
  · exact af.ah (bs:=dR) (by decide) (by decide +kernel)
  · exact af.ah (bs:=dR) (by decide) (by decide +kernel)
  · exact af.ah (bs:=dR) (by decide) (by decide +kernel)
  · exact af.ah (bs:=vR) (by decide) (by decide +kernel)
  · exact af.ah (bs:=um) (by decide) (by decide +kernel)
private def uo:List Bool :=
[
  false,false,true,false,true,true,true,false,false,false,true,false,true]
private def nI:List Bool :=
[
  false,true,false,true,true,true,false,false,false,true,false,true]
private def vS:List Bool :=
[
  false,false,true,true,false,true,true,true,false,true]
private def uq:List Bool :=
[
  false,false,true,true,true,false,true,true,true]
private def ur:List Bool :=
[
  false,false,true,false,true,true,false,false,true]
private lemma sA:Nat.Prime 5237:=by
  have aM:5237 - 1 = (([2,2,7,11,17] : List ℕ)).prod:=by norm_num [List.prod]
  refine lucas_primality _ (3:ZMod 5237)
    (af.pow_eq_one (bs:=uo) (by decide) (by decide +kernel)) ?_
  intro q hq aC
  rw [aM] at aC
  have aW:∀ m ∈ ([2,2,7,11,17] : List ℕ),m.Prime:=by
    intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact (by norm_num) | exact (by norm_num) | exact (by norm_num) | exact (by norm_num) | norm_num
  have aD:q ∈ ([2,2,7,11,17] : List ℕ):=af.aw hq _ aW aC
  simp only [List.mem_cons,List.not_mem_nil,or_false] at aD
  rcases aD with rfl | rfl | rfl | rfl | rfl
  · exact af.ah (bs:=nI) (by decide) (by decide +kernel)
  · exact af.ah (bs:=nI) (by decide) (by decide +kernel)
  · exact af.ah (bs:=vS) (by decide) (by decide +kernel)
  · exact af.ah (bs:=uq) (by decide) (by decide +kernel)
  · exact af.ah (bs:=ur) (by decide) (by decide +kernel)
private def uv:List Bool :=
[
  false,false,true,false,true,false,true,true,false,false,true,false,true]
private def nJ:List Bool :=
[
  false,true,false,true,false,true,true,false,false,true,false,true]
private def uw:List Bool :=
[
  false,false,true,true,false,true,false,true]
private def ux:List Bool :=
[
  false,false,true,true,true,true,true]
private lemma sB:Nat.Prime 5333:=by
  have aM:5333 - 1 = (([2,2,31,43] : List ℕ)).prod:=by norm_num [List.prod]
  refine lucas_primality _ (2:ZMod 5333)
    (af.pow_eq_one (bs:=uv) (by decide) (by decide +kernel)) ?_
  intro q hq aC
  rw [aM] at aC
  have aW:∀ m ∈ ([2,2,31,43] : List ℕ),m.Prime:=by
    intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    all_goals first | exact (by norm_num) | exact (by norm_num) | exact (by norm_num) | norm_num
  have aD:q ∈ ([2,2,31,43] : List ℕ):=af.aw hq _ aW aC
  simp only [List.mem_cons,List.not_mem_nil,or_false] at aD
  rcases aD with rfl | rfl | rfl | rfl
  · exact af.ah (bs:=nJ) (by decide) (by decide +kernel)
  · exact af.ah (bs:=nJ) (by decide) (by decide +kernel)
  · exact af.ah (bs:=uw) (by decide) (by decide +kernel)
  · exact af.ah (bs:=ux) (by decide) (by decide +kernel)
private def uy:List Bool :=
[
  false,false,true,true,true,true,false,false,true,false,true,false,true]
private def nK:List Bool :=
[
  false,true,true,true,true,false,false,true,false,true,false,true]
private def nL:List Bool :=
[
  false,false,true,false,true,false,false,false,true,true,true]
private def sE : List Bool :=
[
  false,false,true,false,false,true]
private lemma sF:Nat.Prime 5437:=by
  have aM:5437 - 1 = (([2,2,3,3,151] : List ℕ)).prod:=by norm_num [List.prod]
  refine lucas_primality _ (5:ZMod 5437)
    (af.pow_eq_one (bs:=uy) (by decide) (by decide +kernel)) ?_
  intro q hq aC
  rw [aM] at aC
  have aW:∀ m ∈ ([2,2,3,3,151] : List ℕ),m.Prime:=by
    intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact (by norm_num) | exact (by norm_num) | exact (by norm_num) | norm_num
  have aD:q ∈ ([2,2,3,3,151] : List ℕ):=af.aw hq _ aW aC
  simp only [List.mem_cons,List.not_mem_nil,or_false] at aD
  rcases aD with rfl | rfl | rfl | rfl | rfl
  · exact af.ah (bs:=nK) (by decide) (by decide +kernel)
  · exact af.ah (bs:=nK) (by decide) (by decide +kernel)
  · exact af.ah (bs:=nL) (by decide) (by decide +kernel)
  · exact af.ah (bs:=nL) (by decide) (by decide +kernel)
  · exact af.ah (bs:=sE) (by decide) (by decide +kernel)
private def uz:List Bool :=
[
  false,true,false,true,true,false,false,true,true,false,true,false,true]
private def vT:List Bool :=
[
  true,false,true,true,false,false,true,true,false,true,false,true]
private def vU:List Bool :=
[
  false,true,false,false,true,false,true,false,false,false,true]
private def vV:List Bool :=
[
  false,true,true,false,true,false,false,false,true,true]
private def uA:List Bool :=
[
  false,true,true,false,false,false,true]
private lemma sG:Nat.Prime 5531:=by
  have aM:5531 - 1 = (([2,5,7,79] : List ℕ)).prod:=by norm_num [List.prod]
  refine lucas_primality _ (10:ZMod 5531)
    (af.pow_eq_one (bs:=uz) (by decide) (by decide +kernel)) ?_
  intro q hq aC
  rw [aM] at aC
  have aW:∀ m ∈ ([2,5,7,79] : List ℕ),m.Prime:=by
    intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    all_goals first | exact (by norm_num) | exact (by norm_num) | exact (by norm_num) | exact (by norm_num) | norm_num
  have aD:q ∈ ([2,5,7,79] : List ℕ):=af.aw hq _ aW aC
  simp only [List.mem_cons,List.not_mem_nil,or_false] at aD
  rcases aD with rfl | rfl | rfl | rfl
  · exact af.ah (bs:=vT) (by decide) (by decide +kernel)
  · exact af.ah (bs:=vU) (by decide) (by decide +kernel)
  · exact af.ah (bs:=vV) (by decide) (by decide +kernel)
  · exact af.ah (bs:=uA) (by decide) (by decide +kernel)
private def uB:List Bool :=
[
  false,false,false,true,false,false,false,false,false,true,true,false,true]
private def jn:List Bool :=
[
  false,false,true,false,false,false,false,false,true,true,false,true]
private def vW:List Bool :=
[
  false,false,false,true,true,false,true,false,true,true,true]
private def vX:List Bool :=
[
  false,false,false,true,false,true,true,false,false,false,true]
private def uC:List Bool :=
[
  false,false,false,true,true,true,true]
private lemma sH:Nat.Prime 5641:=by
  have aM:5641 - 1 = (([2,2,2,3,5,47] : List ℕ)).prod:=by norm_num [List.prod]
  refine lucas_primality _ (14:ZMod 5641)
    (af.pow_eq_one (bs:=uB) (by decide) (by decide +kernel)) ?_
  intro q hq aC
  rw [aM] at aC
  have aW:∀ m ∈ ([2,2,2,3,5,47] : List ℕ),m.Prime:=by
    intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact (by norm_num) | exact (by norm_num) | exact (by norm_num) | exact (by norm_num) | norm_num
  have aD:q ∈ ([2,2,2,3,5,47] : List ℕ):=af.aw hq _ aW aC
  simp only [List.mem_cons,List.not_mem_nil,or_false] at aD
  rcases aD with rfl | rfl | rfl | rfl | rfl | rfl
  · exact af.ah (bs:=jn) (by decide) (by decide +kernel)
  · exact af.ah (bs:=jn) (by decide) (by decide +kernel)
  · exact af.ah (bs:=jn) (by decide) (by decide +kernel)
  · exact af.ah (bs:=vW) (by decide) (by decide +kernel)
  · exact af.ah (bs:=vX) (by decide) (by decide +kernel)
  · exact af.ah (bs:=uC) (by decide) (by decide +kernel)
private lemma window :
    ∀ x:ℕ,3570 <= x -> x < 5600 -> ∃ q:ℕ,q.Prime ∧ x < q ∧ 50 * q <= 51 * x:=by
  intro x h1 h2
  rcases Nat.lt_or_ge x 3637 with h | h
  · exact bf (lo:=3570) (p:=3637) (by omega) (by omega) (rQ) (by norm_num)
  ·
    rcases Nat.lt_or_ge x 3709 with h | h
    · exact bf (lo:=3637) (p:=3709) (by omega) (by omega) (rS) (by norm_num)
    ·
      rcases Nat.lt_or_ge x 3779 with h | h
      · exact bf (lo:=3709) (p:=3779) (by omega) (by omega) (rT) (by norm_num)
      ·
        rcases Nat.lt_or_ge x 3853 with h | h
        · exact bf (lo:=3779) (p:=3853) (by omega) (by omega) (rV) (by norm_num)
        ·
          rcases Nat.lt_or_ge x 3929 with h | h
          · exact bf (lo:=3853) (p:=3929) (by omega) (by omega) (rX) (by norm_num)
          ·
            rcases Nat.lt_or_ge x 4007 with h | h
            · exact bf (lo:=3929) (p:=4007) (by omega) (by omega) (rY) (by norm_num)
            ·
              rcases Nat.lt_or_ge x 4079 with h | h
              · exact bf (lo:=4007) (p:=4079) (by omega) (by omega) (rZ) (by norm_num)
              ·
                rcases Nat.lt_or_ge x 4159 with h | h
                · exact bf (lo:=4079) (p:=4159) (by omega) (by omega) (r0) (by norm_num)
                ·
                  rcases Nat.lt_or_ge x 4241 with h | h
                  · exact bf (lo:=4159) (p:=4241) (by omega) (by omega) (r2) (by norm_num)
                  ·
                    rcases Nat.lt_or_ge x 4297 with h | h
                    · exact bf (lo:=4241) (p:=4297) (by omega) (by omega) (r4) (by norm_num)
                    ·
                      rcases Nat.lt_or_ge x 4373 with h | h
                      · exact bf (lo:=4297) (p:=4373) (by omega) (by omega) (r5) (by norm_num)
                      ·
                        rcases Nat.lt_or_ge x 4457 with h | h
                        · exact bf (lo:=4373) (p:=4457) (by omega) (by omega) (r7) (by norm_num)
                        ·
                          rcases Nat.lt_or_ge x 4523 with h | h
                          · exact bf (lo:=4457) (p:=4523) (by omega) (by omega) (r8) (by norm_num)
                          ·
                            rcases Nat.lt_or_ge x 4603 with h | h
                            · exact bf (lo:=4523) (p:=4603) (by omega) (by omega) (r9) (by norm_num)
                            ·
                              rcases Nat.lt_or_ge x 4691 with h | h
                              · exact bf (lo:=4603) (p:=4691) (by omega) (by omega) (se) (by norm_num)
                              ·
                                rcases Nat.lt_or_ge x 4783 with h | h
                                · exact bf (lo:=4691) (p:=4783) (by omega) (by omega) (si) (by norm_num)
                                ·
                                  rcases Nat.lt_or_ge x 4877 with h | h
                                  · exact bf (lo:=4783) (p:=4877) (by omega) (by omega) (sj) (by norm_num)
                                  ·
                                    rcases Nat.lt_or_ge x 4973 with h | h
                                    · exact bf (lo:=4877) (p:=4973) (by omega) (by omega) (su) (by norm_num)
                                    ·
                                      rcases Nat.lt_or_ge x 5059 with h | h
                                      · exact bf (lo:=4973) (p:=5059) (by omega) (by omega) (sw) (by norm_num)
                                      ·
                                        rcases Nat.lt_or_ge x 5153 with h | h
                                        · exact bf (lo:=5059) (p:=5153) (by omega) (by omega) (sx) (by norm_num)
                                        ·
                                          rcases Nat.lt_or_ge x 5237 with h | h
                                          · exact bf (lo:=5153) (p:=5237) (by omega) (by omega) (sA) (by norm_num)
                                          ·
                                            rcases Nat.lt_or_ge x 5333 with h | h
                                            · exact bf (lo:=5237) (p:=5333) (by omega) (by omega) (sB) (by norm_num)
                                            ·
                                              rcases Nat.lt_or_ge x 5437 with h | h
                                              · exact bf (lo:=5333) (p:=5437) (by omega) (by omega) (sF) (by norm_num)
                                              ·
                                                rcases Nat.lt_or_ge x 5531 with h | h
                                                · exact bf (lo:=5437) (p:=5531) (by omega) (by omega) (sG) (by norm_num)
                                                ·
                                                  exact bf (lo:=5531) (p:=5641) (by omega) (by omega) (sH) (by norm_num)
def H1:Prop:=∀ x:ℕ,5600 <= x -> x < 10000000000000 ->
  ∃ p:ℕ,p.Prime ∧ x < p ∧ 50*p <= 51*x
def H2:Prop:=∀ x:ℕ,10000000000000 <= x ->
  ∃ p:ℕ,p.Prime ∧ x < p ∧ 50*p <= 51*x
lemma main:H1 -> H2 -> bP.H3:=by
  intro h1 h2 x hx
  rcases Nat.lt_or_ge x 5600 with h | h
  · exact window x (by omega) h
  · rcases Nat.lt_or_ge x 10000000000000 with h' | h'
    · exact h1 x h h'
    · exact h2 x (by omega)
end bz
end

section
namespace au
def pm (m:ℕ) : ℕ -> ℕ -> ℕ -> ℕ
  | 0,_,_ => 1 % m
  | f + 1,b,e =>
    if e = 0 then 1 % m
    else if e % 2 = 1 then pm m f (b * b % m) (e / 2) * b % m
    else pm m f (b * b % m) (e / 2)
lemma CX (m:ℕ) : ∀ f b e,e < 2 ^ f -> pm m f b e = b ^ e % m:=by
  intro f
  induction f with
  | zero =>
    intro b e he
    have:e = 0:=by simpa using he
    subst this
    simp [pm]
  | succ f ih =>
    intro b e he
    have bG:e / 2 < 2 ^ f:=by rw [pow_succ] at he; omega
    rcases Nat.eq_zero_or_pos e with h0 | a8
    · subst h0
      simp [pm]
    · rcases Nat.mod_two_eq_zero_or_one e with tu | Hk
      · have zn:e = 2 * (e / 2):=by omega
        have h1:pm m (f + 1) b e = pm m f (b * b % m) (e / 2):=by
          simp [pm,show e ≠ 0 by omega,tu]
        rw [h1,ih _ _ bG,<- Nat.pow_mod]
        conv_rhs => rw [zn,pow_mul,sq]
      · have zn:e = 2 * (e / 2) + 1:=by omega
        have h1:pm m (f + 1) b e = pm m f (b * b % m) (e / 2) * b % m:=by
          simp [pm,show e ≠ 0 by omega,Hk]
        rw [h1,ih _ _ bG,<- Nat.pow_mod,Nat.mod_mul_mod]
        conv_rhs => rw [zn,pow_succ,pow_mul,sq]
def td (q:ℕ) : ℕ -> ℕ -> Bool
  | 0,_ => false
  | f + 1,d => decide (q < d * d) || (decide (q % d ≠ 0) && td q f (d + 1))
lemma xq (q:ℕ) : ∀ f d,td q f d = true -> ∀ m,d <= m -> m * m <= q -> q % m ≠ 0:=by
  intro f
  induction f with
  | zero => intro d h; simp [td] at h
  | succ f ih =>
    intro d h m zr Dw
    simp only [td,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with h | ⟨hd,sI⟩
    · exact absurd (lt_of_lt_of_le h (Nat.mul_le_mul zr zr)) (not_lt.mpr Dw)
    · rcases Nat.eq_or_lt_of_le zr with rfl | bG
      · exact hd
      · exact ih (d + 1) sI m bG Dw
def e8 (q:ℕ) : Bool:=decide (2 <= q) && td q 300 2
lemma jo {q:ℕ} (h:e8 q = true) : q.Prime:=by
  simp only [e8,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨h2,Hl⟩:=h
  rw [Nat.prime_def_le_sqrt]
  exact ⟨h2,fun m yZ Hm aC =>
    xq q 300 2 Hl m yZ (Nat.le_sqrt.mp Hm) (Nat.mod_eq_zero_of_dvd aC)⟩
lemma kl {q:ℕ} (hq:q.Prime) : ∀ l:List ℕ,(∀ r ∈ l,r.Prime) ->
    q ∣ l.prod -> q ∈ l:=by
  intro l
  induction l with
  | nil =>
    intro _ h
    rw [List.prod_nil,Nat.dvd_one] at h
    exact absurd h hq.one_lt.ne'
  | cons r l ih =>
    intro hl h
    rw [List.prod_cons] at h
    rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hq (hl r List.mem_cons_self)).mp h]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (fun s hs => hl s (List.mem_cons_of_mem _ hs)) h)
def kV (p a e:ℕ) (cf:List ℕ) : Bool :=
  decide (3 <= p) && decide (p < 2 ^ 64) && decide (p - 1 = 2 ^ e * cf.prod) &&
    cf.all e8 && decide (pm p 64 a (p - 1) = 1) &&
    (2 :: cf).all (fun q => decide (pm p 64 a ((p - 1) / q) ≠ 1))
lemma ma {p a e:ℕ} {cf:List ℕ} (h:kV p a e cf = true) : p.Prime:=by
  simp only [kV,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h3,Hn⟩,jx⟩,Ho⟩,hpow⟩,Hp⟩:=h
  have sU:1 < p:=by omega
  have pR:∀ k,k <= p - 1 -> pm p 64 a k = a ^ k % p:=fun k hk => CX p 64 a k (by omega)
  have key:∀ k,(a:ZMod p) ^ k = 1 ↔ a ^ k % p = 1:=by
    intro k
    have h:=ZMod.natCast_eq_natCast_iff' (a ^ k) 1 p
    rw [Nat.mod_eq_of_lt sU] at h
    rw [<- h]
    push_cast
    rfl
  apply lucas_primality p (a:ZMod p)
  · rw [key,<- pR (p - 1) le_rfl]
    exact hpow
  · intro q hq fy
    have aD:q ∈ 2 :: cf:=by
      rw [jx] at fy
      rcases (Nat.Prime.dvd_mul hq).mp fy with h2 | h2
      · rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2)]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _
          (kl hq cf (fun r hr => jo (Ho r hr)) h2)
    have dY:=Hp q aD
    rw [Ne,key,<- pR _ (Nat.div_le_self _ _)]
    exact dY
def aO:ℕ -> List (ℕ × ℕ × ℕ × List ℕ) -> ℕ -> Bool
  | q,[],T => decide (T <= q)
  | q,(p,a,e,cf) :: rest,T =>
    kV p a e cf && decide (q < p) && decide (50 * p <= 51 * q) && aO p rest T
lemma cover:∀ (l:List (ℕ × ℕ × ℕ × List ℕ)) (q T x:ℕ),aO q l T = true ->
    q <= x -> x < T -> ∃ p:ℕ,p.Prime ∧ x < p ∧ 50 * p <= 51 * x:=by
  intro l
  induction l with
  | nil =>
    intro q T x h Hq zt
    simp only [aO,decide_eq_true_eq] at h
    omega
  | cons c rest ih =>
    intro q T x h Hq zt
    obtain ⟨p,a,e,cf⟩:=c
    simp only [aO,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨Es,JF⟩,Hr⟩,sI⟩:=h
    rcases Nat.lt_or_ge x p with yQ | pK
    · exact ⟨p,ma Es,yQ,by omega⟩
    · exact ih p T x sI pK zt
set_option maxRecDepth 100000 in
def wL:List (ℕ × ℕ × ℕ × List ℕ):=[
  (5701,2,2,[3,5,5,19]),
  (5813,2,2,[1453]),
  (5927,5,1,[2963]),
  (6043,5,1,[3,19,53]),
  (6163,3,1,[3,13,79]),
  (6277,2,2,[3,523]),
  (6397,2,2,[3,13,41]),
  (6521,6,3,[5,163]),
  (6637,2,2,[3,7,79]),
  (6763,2,1,[3,7,7,23]),
  (6883,2,1,[3,31,37]),
  (7019,2,1,[11,11,29]),
  (7159,3,1,[3,1193]),
  (7297,5,7,[3,19]),
  (7433,3,3,[929]),
  (7577,3,3,[947]),
  (7727,5,1,[3863]),
  (7879,3,1,[3,13,101]),
  (8017,5,4,[3,167]),
  (8171,2,1,[5,19,43]),
  (8329,7,3,[3,347]),
  (8467,2,1,[3,17,83]),
  (8629,6,2,[3,719]),
  (8783,5,1,[4391]),
  (8951,13,1,[5,5,179]),
  (9127,3,1,[3,3,3,13,13]),
  (9293,2,2,[23,101]),
  (9473,3,8,[37]),
  (9661,2,2,[3,5,7,23]),
  (9851,2,1,[5,5,197]),
  (10039,3,1,[3,7,239]),
  (10223,5,1,[19,269]),
  (10427,2,1,[13,401]),
  (10631,11,1,[5,1063]),
  (10837,2,2,[3,3,7,43]),
  (11047,3,1,[3,7,263]),
  (11261,2,2,[5,563]),
  (11483,2,1,[5741]),
  (11701,6,2,[3,3,5,5,13]),
  (11933,2,2,[19,157]),
  (12163,5,1,[3,2027]),
  (12401,3,4,[5,5,31]),
  (12647,5,1,[6323]),
  (12899,2,1,[6449]),
  (13151,13,1,[5,5,263]),
  (13411,2,1,[3,3,5,149]),
  (13679,7,1,[7,977]),
  (13933,2,2,[3,3,3,3,43]),
  (14207,5,1,[7103]),
  (14489,3,3,[1811]),
  (14771,2,1,[5,7,211]),
  (15061,2,2,[3,5,251]),
  (15361,7,10,[3,5]),
  (15667,2,1,[3,7,373]),
  (15973,7,2,[3,11,11,11]),
  (16273,7,4,[3,3,113]),
  (16573,2,2,[3,1381]),
  (16903,3,1,[3,3,3,313]),
  (17239,6,1,[3,13,13,17]),
  (17581,10,2,[3,5,293]),
  (17929,11,3,[3,3,3,83]),
  (18287,5,1,[41,223]),
  (18637,2,2,[3,1553]),
  (19009,23,6,[3,3,3,11]),
  (19387,2,1,[3,3,3,359]),
  (19763,2,1,[41,241]),
  (20149,2,2,[3,23,73]),
  (20551,3,1,[3,5,5,137])]
set_option maxRecDepth 100000 in
lemma vY:aO 5600 wL 20551 = true:=by
  decide +kernel
set_option maxRecDepth 100000 in
def wM:List (ℕ × ℕ × ℕ × List ℕ):=[
  (20959,7,1,[3,7,499]),
  (21377,3,7,[167]),
  (21803,2,1,[11,991]),
  (22229,2,2,[5557]),
  (22669,2,2,[3,1889]),
  (23117,2,2,[5779]),
  (23567,5,1,[11783]),
  (24029,2,2,[6007]),
  (24509,2,2,[11,557]),
  (24989,2,2,[6247]),
  (25471,6,1,[3,3,5,283]),
  (25969,7,4,[3,541]),
  (26479,3,1,[3,3,1471]),
  (26993,3,4,[7,241]),
  (27529,7,3,[3,31,37]),
  (28069,7,2,[3,2339]),
  (28627,5,1,[3,13,367]),
  (29191,7,1,[3,5,7,139]),
  (29761,17,6,[3,5,31]),
  (30347,2,1,[15173]),
  (30949,10,2,[3,2579]),
  (31567,6,1,[3,5261]),
  (32191,6,1,[3,5,29,37]),
  (32833,5,6,[3,3,3,19]),
  (33487,6,1,[3,5581]),
  (34147,3,1,[3,3,7,271]),
  (34819,2,1,[3,7,829]),
  (35509,2,2,[3,11,269]),
  (36217,19,3,[3,3,503]),
  (36931,2,1,[3,5,1231]),
  (37663,3,1,[3,6277]),
  (38393,3,3,[4799]),
  (39157,6,2,[3,13,251]),
  (39937,5,10,[3,13]),
  (40709,2,2,[10177]),
  (41521,22,4,[3,5,173]),
  (42349,2,2,[3,3529]),
  (43189,2,2,[3,59,61]),
  (44041,11,3,[3,5,367]),
  (44917,5,2,[3,19,197]),
  (45779,2,1,[47,487]),
  (46691,2,1,[5,7,23,29]),
  (47623,3,1,[3,7937]),
  (48571,2,1,[3,5,1619]),
  (49537,10,7,[3,3,43]),
  (50527,3,1,[3,3,7,401]),
  (51521,3,6,[5,7,23]),
  (52543,3,1,[3,3,3,7,139]),
  (53593,5,3,[3,7,11,29]),
  (54647,5,1,[89,307]),
  (55733,2,2,[13933]),
  (56843,2,1,[97,293]),
  (57977,3,3,[7247]),
  (59123,2,1,[7,41,103]),
  (60293,2,2,[15073]),
  (61493,2,2,[15373]),
  (62701,2,2,[3,5,5,11,19]),
  (63949,2,2,[3,73,73]),
  (65213,2,2,[7,17,137]),
  (66509,2,2,[13,1279]),
  (67829,2,2,[31,547]),
  (69163,2,1,[3,11527]),
  (70537,5,3,[3,2939]),
  (71947,2,1,[3,3,7,571]),
  (73379,2,1,[19,1931]),
  (74843,2,1,[23,1627]),
  (76333,5,2,[3,6361]),
  (77849,3,3,[37,263])]
set_option maxRecDepth 100000 in
lemma vZ:aO 20551 wM 77849 = true:=by
  decide +kernel
set_option maxRecDepth 100000 in
def wN:List (ℕ × ℕ × ℕ × List ℕ):=[
  (79399,3,1,[3,3,11,401]),
  (80963,5,1,[7,5783]),
  (82571,6,1,[5,23,359]),
  (84221,2,2,[5,4211]),
  (85903,3,1,[3,103,139]),
  (87613,2,2,[3,7,7,149]),
  (89363,5,1,[7,13,491]),
  (91141,6,2,[3,5,7,7,31]),
  (92959,6,1,[3,15493]),
  (94811,2,1,[5,19,499]),
  (96703,3,1,[3,71,227]),
  (98627,2,1,[11,4483]),
  (100591,6,1,[3,5,7,479]),
  (102593,3,6,[7,229]),
  (104639,13,1,[113,463]),
  (106727,10,1,[17,43,73]),
  (108827,2,1,[54413]),
  (110989,2,2,[3,3,3083]),
  (113189,2,2,[28297]),
  (115429,2,2,[3,9619]),
  (117731,2,1,[5,61,193]),
  (120079,3,1,[3,3,7,953]),
  (122477,2,2,[67,457]),
  (124919,7,1,[62459]),
  (127403,2,1,[11,5791]),
  (129937,7,4,[3,2707]),
  (132533,2,2,[17,1949]),
  (135181,2,2,[3,3,5,751]),
  (137873,3,4,[7,1231]),
  (140629,2,2,[3,11719]),
  (143413,2,2,[3,17,19,37]),
  (146273,3,5,[7,653]),
  (149197,17,2,[3,12433]),
  (152093,2,2,[47,809]),
  (155081,3,3,[5,3877]),
  (158161,7,4,[3,5,659]),
  (161309,2,2,[7,7,823]),
  (164513,3,5,[53,97]),
  (167801,3,3,[5,5,839]),
  (171077,2,2,[19,2251]),
  (174481,7,4,[3,5,727]),
  (177953,3,5,[67,83]),
  (181501,2,2,[3,5,5,5,11,11]),
  (185089,19,8,[3,241]),
  (188753,3,4,[47,251]),
  (192497,3,4,[53,227]),
  (196337,3,4,[7,1753]),
  (200257,10,6,[3,7,149]),
  (204233,3,3,[7,7,521]),
  (208309,2,2,[3,17359]),
  (212461,6,2,[3,5,3541]),
  (216661,2,2,[3,5,23,157]),
  (220973,2,2,[55243]),
  (225373,2,2,[3,7,2683]),
  (229849,23,3,[3,61,157]),
  (234361,11,3,[3,3,3,5,7,31]),
  (239017,5,3,[3,23,433]),
  (243781,6,2,[3,5,17,239]),
  (248641,22,6,[3,5,7,37]),
  (253613,2,2,[19,47,71]),
  (258677,2,2,[11,5879]),
  (263849,3,3,[13,43,59]),
  (269089,13,5,[3,2803]),
  (274457,3,3,[7,13,13,29]),
  (279913,5,3,[3,107,109]),
  (285497,3,3,[127,281]),
  (291169,13,5,[3,3,3,337]),
  (296969,3,3,[7,5303])]
set_option maxRecDepth 100000 in
lemma v3:aO 77849 wN 296969 = true:=by
  decide +kernel
set_option maxRecDepth 100000 in
def wO:List (ℕ × ℕ × ℕ × List ℕ):=[
  (302873,3,3,[17,17,131]),
  (308929,7,6,[3,1609]),
  (315097,5,3,[3,19,691]),
  (321329,3,4,[7,19,151]),
  (327737,3,3,[71,577]),
  (334289,3,4,[17,1229]),
  (340937,5,3,[19,2243]),
  (347729,3,4,[103,211]),
  (354553,7,3,[3,11,17,79]),
  (361577,3,3,[45197]),
  (368801,3,5,[5,5,461]),
  (376153,5,3,[3,7,2239]),
  (383657,3,3,[7,13,17,31]),
  (391273,10,3,[3,7,17,137]),
  (399097,5,3,[3,3,23,241]),
  (406993,5,4,[3,61,139]),
  (415097,3,3,[11,53,89]),
  (423289,7,3,[3,3,5879]),
  (431729,3,4,[11,11,223]),
  (440329,13,3,[3,7,2621]),
  (449129,3,3,[31,1811]),
  (458057,3,3,[31,1847]),
  (467209,13,3,[3,3,3,3,7,103]),
  (476513,3,5,[14891]),
  (486041,6,3,[5,29,419]),
  (495713,3,5,[7,2213]),
  (505601,6,8,[5,5,79]),
  (515681,3,5,[5,11,293]),
  (525953,3,7,[7,587]),
  (536449,17,7,[3,11,127]),
  (547121,3,4,[5,7,977]),
  (558017,3,6,[8719]),
  (569137,5,4,[3,71,167]),
  (580513,10,5,[3,6047]),
  (592049,3,4,[37003]),
  (603793,5,4,[3,3,7,599]),
  (615793,5,4,[3,12829]),
  (628097,3,7,[7,701]),
  (640529,3,4,[7,7,19,43]),
  (653281,7,5,[3,5,1361]),
  (665953,17,5,[3,7,991]),
  (679249,17,4,[3,3,53,89]),
  (692753,3,4,[29,1493]),
  (706561,13,11,[3,5,23]),
  (720497,3,4,[7,7,919]),
  (734897,3,4,[23,1997]),
  (749393,3,4,[7,6691]),
  (764369,3,4,[11,43,101]),
  (779617,5,5,[3,3,2707]),
  (795121,7,4,[3,5,3313]),
  (810961,11,4,[3,5,31,109]),
  (827041,7,5,[3,5,1723]),
  (843553,10,5,[3,3,29,101]),
  (860417,3,8,[3361]),
  (877601,3,5,[5,5,1097]),
  (895009,7,5,[3,9323]),
  (912497,3,4,[13,41,107]),
  (930737,3,4,[58171]),
  (949153,5,5,[3,9887]),
  (968113,5,4,[3,3,3,3,3,3,83]),
  (987473,3,4,[61717]),
  (1007137,7,5,[3,3,13,269]),
  (1027153,10,4,[3,3,7,1019]),
  (1047649,13,5,[3,7,1559]),
  (1068577,5,5,[3,11131]),
  (1089793,7,8,[3,3,11,43]),
  (1111553,3,9,[13,167]),
  (1133633,3,6,[17713])]
set_option maxRecDepth 100000 in
lemma v5:aO 296969 wO 1133633 = true:=by
  decide +kernel
set_option maxRecDepth 100000 in
def wP:List (ℕ × ℕ × ℕ × List ℕ):=[
  (1156097,3,10,[1129]),
  (1178977,5,5,[3,12281]),
  (1202497,5,6,[3,6263]),
  (1226209,7,5,[3,53,241]),
  (1250593,5,5,[3,7,1861]),
  (1275553,5,5,[3,3,43,103]),
  (1301057,3,6,[29,701]),
  (1327009,11,5,[3,23,601]),
  (1353377,3,5,[42293]),
  (1380289,57,6,[3,7,13,79]),
  (1407841,22,5,[3,5,7,419]),
  (1435937,3,5,[23,1951]),
  (1464641,3,6,[5,23,199]),
  (1493729,3,5,[46679]),
  (1523521,21,6,[3,3,5,23,23]),
  (1553729,3,6,[11,2207]),
  (1584641,3,9,[5,619]),
  (1616161,17,5,[3,5,7,13,37]),
  (1648481,6,5,[5,10303]),
  (1680961,19,6,[3,5,17,103]),
  (1714529,3,5,[131,409]),
  (1748737,5,8,[3,3,3,11,23]),
  (1783553,3,8,[6967]),
  (1818977,3,5,[56843]),
  (1855169,6,6,[7,41,101]),
  (1892257,7,5,[3,23,857]),
  (1930081,14,5,[3,5,4021]),
  (1968641,3,9,[5,769]),
  (2007617,3,6,[13,19,127]),
  (2047553,3,6,[13,23,107]),
  (2087809,17,7,[3,5437]),
  (2129537,3,7,[127,131]),
  (2171777,3,7,[19,19,47]),
  (2214977,3,6,[53,653]),
  (2259137,3,6,[11,3209]),
  (2304257,3,8,[9001]),
  (2350081,13,10,[3,3,3,5,17]),
  (2396353,5,6,[3,7,1783]),
  (2444161,13,7,[3,5,19,67]),
  (2492417,3,11,[1217]),
  (2541697,10,7,[3,6619]),
  (2592193,5,6,[3,23,587]),
  (2643713,3,8,[23,449]),
  (2696513,3,6,[7,13,463]),
  (2750401,7,6,[3,3,5,5,191]),
  (2804993,3,8,[10957]),
  (2860801,13,8,[3,5,5,149]),
  (2917633,5,8,[3,29,131]),
  (2974529,3,6,[46477]),
  (3033473,3,7,[13,1823]),
  (3093889,11,7,[3,7,1151]),
  (3155329,17,7,[3,3,3,11,83]),
  (3217793,3,7,[23,1093]),
  (3281857,5,6,[3,17093]),
  (3347329,7,7,[3,23,379]),
  (3414209,6,6,[7,7621]),
  (3481217,3,7,[27197]),
  (3550721,3,9,[5,19,73]),
  (3621313,5,6,[3,3,6287]),
  (3692929,19,7,[3,59,163]),
  (3765889,11,7,[3,3,7,467]),
  (3841153,5,7,[3,7,1429]),
  (3917761,23,6,[3,5,7,11,53]),
  (3995777,3,7,[19,31,53]),
  (4075073,3,6,[41,1553]),
  (4156417,5,10,[3,3,11,41]),
  (4237697,3,7,[33107]),
  (4320257,3,10,[4219])]
set_option maxRecDepth 100000 in
lemma v7:aO 1133633 wP 4320257 = true:=by
  decide +kernel
set_option maxRecDepth 100000 in
def wQ:List (ℕ × ℕ × ℕ × List ℕ):=[
  (4406401,11,7,[3,3,3,3,5,5,17]),
  (4494209,3,7,[35111]),
  (4583681,3,8,[5,3581]),
  (4674433,5,7,[3,7,37,47]),
  (4767617,3,7,[7,17,313]),
  (4862593,15,7,[3,3,3,3,7,67]),
  (4958209,17,11,[3,3,269]),
  (5055361,7,7,[3,5,2633]),
  (5154817,5,11,[3,839]),
  (5255297,3,7,[41057]),
  (5360129,3,9,[19,19,29]),
  (5466497,5,7,[7,6101]),
  (5575553,3,7,[43,1013]),
  (5685377,3,7,[44417]),
  (5799041,3,7,[5,13,17,41]),
  (5914369,7,8,[3,3,17,151]),
  (6032641,7,8,[3,5,1571]),
  (6152449,11,8,[3,8011]),
  (6274049,3,10,[11,557]),
  (6398593,10,7,[3,19,877]),
  (6524417,3,9,[12743]),
  (6653057,3,7,[51977]),
  (6786049,11,10,[3,47,47]),
  (6920833,5,7,[3,67,269]),
  (7058561,6,7,[5,41,269]),
  (7199617,5,7,[3,18749]),
  (7343489,3,7,[103,557]),
  (7488769,11,8,[3,7,7,199]),
  (7638401,3,7,[5,5,7,11,31]),
  (7790593,5,13,[3,317]),
  (7946369,3,7,[62081]),
  (8103553,5,7,[3,47,449]),
  (8265473,3,8,[83,389]),
  (8428289,3,8,[11,41,73]),
  (8594689,7,8,[3,19,19,31]),
  (8766209,3,8,[11,11,283]),
  (8941313,3,8,[53,659]),
  (9118721,3,10,[5,13,137]),
  (9300737,3,8,[47,773]),
  (9486593,3,8,[37057]),
  (9672449,3,8,[37783]),
  (9857537,3,9,[13,1481]),
  (10053377,3,8,[173,227]),
  (10253569,11,8,[3,13,13,79]),
  (10457089,7,12,[3,23,37]),
  (10664449,21,9,[3,53,131]),
  (10877441,3,9,[5,7,607]),
  (11094529,7,9,[3,31,233]),
  (11315201,6,11,[5,5,13,17]),
  (11539457,3,10,[59,191]),
  (11769601,11,8,[3,5,5,613]),
  (12003073,5,8,[3,15629]),
  (12242689,11,8,[3,19,839]),
  (12484609,19,15,[3,127]),
  (12726529,11,8,[3,73,227]),
  (12974849,3,8,[50683]),
  (13232641,13,9,[3,5,1723]),
  (13496321,3,12,[5,659]),
  (13763329,11,8,[3,17921]),
  (14038529,3,9,[7,3917]),
  (14317057,11,9,[3,3,13,239]),
  (14603009,6,8,[7,29,281]),
  (14893057,10,14,[3,3,101]),
  (15190529,3,9,[29669]),
  (15488257,5,8,[3,7,43,67]),
  (15796993,10,8,[3,67,307]),
  (16112641,7,10,[3,5,1049]),
  (16431617,3,9,[67,479])]
set_option maxRecDepth 100000 in
lemma v8:aO 4320257 wQ 16431617 = true:=by
  decide +kernel
set_option maxRecDepth 100000 in
def wR:List (ℕ × ℕ × ℕ × List ℕ):=[
  (16753921,11,8,[3,5,4363]),
  (17083393,7,10,[3,67,83]),
  (17423873,3,9,[34031]),
  (17771521,7,10,[3,5,13,89]),
  (18124289,3,9,[7,13,389]),
  (18485249,3,12,[4513]),
  (18850817,3,10,[41,449]),
  (19227137,3,9,[17,47,47]),
  (19608577,5,10,[3,13,491]),
  (19998721,11,11,[3,3,5,7,31]),
  (20393473,5,9,[3,11,17,71]),
  (20796929,3,9,[151,269]),
  (21212161,7,10,[3,5,1381]),
  (21629953,5,10,[3,3,2347]),
  (22061569,11,9,[3,53,271]),
  (22500353,3,10,[7,43,73]),
  (22940161,7,9,[3,5,29,103]),
  (23398913,3,9,[23,1987]),
  (23864833,5,9,[3,3,5179]),
  (24340993,10,9,[3,13,23,53]),
  (24806401,31,10,[3,5,5,17,19]),
  (25300481,3,9,[5,9883]),
  (25801729,11,10,[3,37,227]),
  (26311169,3,9,[13,59,67]),
  (26836993,15,15,[3,3,7,13]),
  (27368449,7,10,[3,59,151]),
  (27914753,3,9,[54521]),
  (28466689,14,9,[3,43,431]),
  (29035009,7,9,[3,3,6301]),
  (29615617,5,9,[3,3,6427]),
  (30204929,3,10,[13,2269]),
  (30808577,3,9,[19,3167]),
  (31424513,3,15,[7,137]),
  (32042497,5,9,[3,23,907]),
  (32683009,11,10,[3,10639]),
  (33331201,22,11,[3,5,5,7,31]),
  (33995777,3,10,[33199]),
  (34652161,7,14,[3,3,5,47]),
  (35343361,23,10,[3,3,5,13,59]),
  (36049921,11,10,[3,5,2347]),
  (36768769,26,10,[3,11969]),
  (37504001,6,10,[5,5,5,293]),
  (38238209,3,11,[18671]),
  (38993921,6,16,[5,7,17]),
  (39770113,5,11,[3,6473]),
  (40563713,3,10,[7,5659]),
  (41367553,7,11,[3,6733]),
  (42187777,5,10,[3,31,443]),
  (43026433,5,11,[3,47,149]),
  (43881473,3,10,[42853]),
  (44747777,3,10,[89,491]),
  (45638657,3,10,[7,6367]),
  (46543873,7,10,[3,109,139]),
  (47474689,7,11,[3,7727]),
  (48421889,3,10,[47287]),
  (49385473,5,12,[3,4019]),
  (50357249,3,10,[49177]),
  (51358721,3,10,[5,7,1433]),
  (52375553,3,12,[19,673]),
  (53420033,3,13,[6521]),
  (54486017,5,10,[13,4093]),
  (55554049,13,12,[3,3,11,137]),
  (56660993,3,10,[55333]),
  (57793537,11,10,[3,3,6271]),
  (58939393,11,11,[3,53,181]),
  (60110849,3,11,[7,7,599]),
  (61312001,3,10,[5,5,5,479]),
  (62537729,3,14,[11,347])]
set_option maxRecDepth 100000 in
lemma v9:aO 16431617 wR 62537729 = true:=by
  decide +kernel
set_option maxRecDepth 100000 in
def wS:List (ℕ × ℕ × ℕ × List ℕ):=[
  (63784961,3,11,[5,6229]),
  (65056769,3,12,[7,2269]),
  (66353153,3,11,[179,181]),
  (67667969,3,11,[19,37,47]),
  (69019649,3,11,[67,503]),
  (70397953,7,12,[3,17,337]),
  (71786497,5,13,[3,23,127]),
  (73172993,3,11,[35729]),
  (74618881,11,11,[3,5,7,347]),
  (76103681,3,14,[5,929]),
  (77621249,3,11,[151,251]),
  (79147009,17,12,[3,3,19,113]),
  (80711681,3,12,[5,7,563]),
  (82321409,3,13,[13,773]),
  (83957761,7,11,[3,3,5,911]),
  (85608449,3,11,[41801]),
  (87318529,31,13,[3,11,17,19]),
  (89057281,14,11,[3,5,13,223]),
  (90802177,5,11,[3,14779]),
  (92602369,7,16,[3,3,157]),
  (94445569,17,13,[3,3,3,7,61]),
  (96311297,3,11,[31,37,41]),
  (98234369,3,12,[29,827]),
  (100165633,10,11,[3,7,17,137]),
  (102162433,5,13,[3,4157]),
  (104196097,5,11,[3,3,5653]),
  (106248193,5,11,[3,17293]),
  (108371969,3,13,[13229]),
  (110530561,13,12,[3,5,7,257]),
  (112736257,5,11,[3,59,311]),
  (114982913,3,15,[11,11,29]),
  (117280769,3,12,[11,19,137]),
  (119623681,31,12,[3,3,5,11,59]),
  (122001409,7,11,[3,3,6619]),
  (124434433,10,11,[3,3,43,157]),
  (126867457,7,11,[3,3,6883]),
  (129402881,3,11,[5,12637]),
  (131966977,5,11,[3,47,457]),
  (134565889,7,12,[3,47,233]),
  (137256961,33,13,[3,5,1117]),
  (139988993,3,12,[11,13,239]),
  (142786561,26,14,[3,5,7,83]),
  (145612801,7,13,[3,3,5,5,79]),
  (148418561,3,12,[5,7247]),
  (151318529,3,12,[36943]),
  (154329089,3,13,[18839]),
  (157388801,3,12,[5,5,29,53]),
  (160534529,3,12,[7,11,509]),
  (163737601,17,12,[3,5,5,13,41]),
  (166936577,3,14,[23,443]),
  (170237953,5,13,[3,3,2309]),
  (173621249,3,14,[10597]),
  (177037313,3,13,[21611]),
  (180551681,3,16,[5,19,29]),
  (184160257,10,12,[3,7,2141]),
  (187785217,5,13,[3,3,3,3,283]),
  (191512577,3,14,[11689]),
  (195342337,5,12,[3,3,7,757]),
  (199229441,3,21,[5,19]),
  (203210753,3,14,[79,157]),
  (207204353,3,12,[50587]),
  (211320833,3,15,[6449]),
  (215531521,22,14,[3,5,877]),
  (219836417,3,12,[191,281]),
  (224198657,3,16,[11,311]),
  (228671489,3,14,[17,821]),
  (233238529,11,12,[3,3,3,3,19,37]),
  (237813761,6,14,[5,2903])]
set_option maxRecDepth 100000 in
lemma wa:aO 62537729 wS 237813761 = true:=by
  decide +kernel
set_option maxRecDepth 100000 in
def wT:List (ℕ × ℕ × ℕ × List ℕ):=[
  (242556929,3,13,[29,1021]),
  (247369729,11,12,[3,41,491]),
  (252264449,3,14,[89,173]),
  (257249281,17,12,[3,5,53,79]),
  (262361089,29,12,[3,3,11,647]),
  (267571201,19,12,[3,5,5,13,67]),
  (272760833,3,17,[2081]),
  (278151169,22,14,[3,5659]),
  (283680769,13,13,[3,7,17,97]),
  (289349633,3,13,[11,13,13,19]),
  (295026689,3,14,[11,1637]),
  (300834817,5,13,[3,12241]),
  (306823169,3,14,[61,307]),
  (312877057,5,13,[3,29,439]),
  (319045633,15,14,[3,6491]),
  (325410817,11,13,[3,13241]),
  (331849729,11,13,[3,3,7,643]),
  (338460673,5,15,[3,11,313]),
  (345137153,3,13,[42131]),
  (351846401,6,14,[5,5,859]),
  (358850561,3,13,[5,8761]),
  (366026753,3,13,[7,13,491]),
  (373309441,11,14,[3,5,7,7,31]),
  (380723201,3,13,[5,5,11,13,13]),
  (388292609,3,13,[11,31,139]),
  (396009473,3,13,[48341]),
  (403906561,13,13,[3,5,19,173]),
  (411820033,5,13,[3,13,1289]),
  (420028417,5,13,[3,3,3,3,3,211]),
  (428187649,11,13,[3,7,19,131]),
  (436461569,3,13,[53279]),
  (444874753,5,14,[3,3,7,431]),
  (453697537,5,13,[3,18461]),
  (462716929,14,15,[3,3,3,523]),
  (471801857,3,13,[57593]),
  (481189889,3,13,[151,389]),
  (490725377,3,13,[37,1619]),
  (500531201,3,15,[5,5,13,47]),
  (510533633,3,13,[7,29,307]),
  (520716289,13,15,[3,5297]),
  (531005441,3,15,[5,7,463]),
  (541573121,3,14,[5,11,601]),
  (552222721,11,14,[3,3,5,7,107]),
  (563249153,3,15,[17189]),
  (574308353,3,14,[35053]),
  (585711617,3,14,[7,5107]),
  (597393409,11,15,[3,59,103]),
  (609058817,3,15,[18587]),
  (621199361,3,14,[5,7583]),
  (633470977,5,17,[3,3,3,179]),
  (645971969,3,14,[89,443]),
  (658882561,11,14,[3,5,7,383]),
  (672055297,5,14,[3,11,11,113]),
  (685490177,5,14,[7,43,139]),
  (699187201,7,14,[3,5,5,569]),
  (713113601,3,14,[5,5,1741]),
  (727367681,3,14,[5,13,683]),
  (741670913,3,16,[11317]),
  (756154369,7,17,[3,3,641]),
  (771194881,13,15,[3,3,5,523]),
  (786579457,7,14,[3,13,1231]),
  (802160641,11,20,[3,3,5,17]),
  (818085889,7,16,[3,3,19,73]),
  (834306049,7,15,[3,3,3,23,41]),
  (850886657,3,15,[23,1129]),
  (867844097,3,14,[7,7,23,47]),
  (885178369,7,14,[3,3,3,3,23,29]),
  (902873089,7,14,[3,3,3,13,157])]
set_option maxRecDepth 100000 in
lemma wb:aO 237813761 wT 902873089 = true:=by
  decide +kernel
set_option maxRecDepth 100000 in
def wU:List (ℕ × ℕ × ℕ × List ℕ):=[
  (920764417,15,14,[3,11,13,131]),
  (938950657,11,14,[3,7,2729]),
  (957677569,22,16,[3,4871]),
  (976568321,3,14,[5,7,13,131]),
  (995934209,3,14,[89,683]),
  (1015840769,3,15,[29,1069]),
  (1036025857,5,15,[3,3,3,1171]),
  (1056735233,3,15,[7,17,271]),
  (1077706753,5,15,[3,19,577]),
  (1099104257,3,16,[31,541]),
  (1121058817,5,17,[3,2851]),
  (1143472129,11,19,[3,727]),
  (1165066241,6,15,[5,13,547]),
  (1188298753,5,18,[3,1511]),
  (1212055553,3,15,[47,787]),
  (1236238337,3,15,[31,1217]),
  (1260716033,3,16,[19237]),
  (1285816321,7,18,[3,3,5,109]),
  (1311277057,7,15,[3,13339]),
  (1337491457,3,15,[7,7,7,7,17]),
  (1363869697,5,16,[3,7,991]),
  (1390510081,17,15,[3,3,5,23,41]),
  (1417904129,3,15,[43271]),
  (1445363713,7,15,[3,3,13,13,29]),
  (1474232321,3,16,[5,11,409]),
  (1503625217,3,15,[45887]),
  (1533542401,14,19,[3,3,5,5,13]),
  (1564213249,38,18,[3,3,3,13,17]),
  (1595473921,7,16,[3,3,5,541]),
  (1626800129,3,16,[103,241]),
  (1657864193,3,16,[41,617]),
  (1690730497,5,15,[3,3,3,3,7,7,13]),
  (1724153857,5,15,[3,17539]),
  (1758527489,3,16,[26833]),
  (1793359873,5,15,[3,3,3,2027]),
  (1828651009,7,16,[3,71,131]),
  (1864499201,3,17,[5,5,569]),
  (1901690881,7,15,[3,5,53,73]),
  (1939537921,11,16,[3,5,1973]),
  (1978236929,3,15,[73,827]),
  (2017689601,13,15,[3,5,5,821]),
  (2057797633,5,15,[3,11,11,173]),
  (2098790401,19,16,[3,5,5,7,61]),
  (2140766209,31,15,[3,3,7,17,61]),
  (2183331841,13,16,[3,5,2221]),
  (2225471489,3,17,[16979]),
  (2269511681,3,17,[5,3463]),
  (2314272769,11,16,[3,79,149]),
  (2360082433,5,18,[3,3001]),
  (2406875137,11,17,[3,6121]),
  (2454454273,5,18,[3,3121]),
  (2503016449,14,16,[3,29,439]),
  (2551840769,3,17,[19469]),
  (2601582593,3,16,[7,53,107]),
  (2652307457,3,16,[40471]),
  (2705326081,11,22,[3,5,43]),
  (2759393281,11,16,[3,5,7,401]),
  (2813919233,3,16,[42937]),
  (2869297153,10,17,[3,7297]),
  (2926313473,10,18,[3,61,61]),
  (2984509441,47,18,[3,3,5,11,23]),
  (3043950593,3,16,[46447]),
  (3103522817,3,18,[11839]),
  (3165454337,3,16,[11,4391]),
  (3226796033,3,16,[53,929]),
  (3291086849,3,17,[7,17,211]),
  (3356557313,3,16,[51217]),
  (3423338497,5,18,[3,3,1451])]
set_option maxRecDepth 100000 in
lemma wc:aO 902873089 wU 3423338497 = true:=by
  decide +kernel
set_option maxRecDepth 100000 in
def uD:List (ℕ × ℕ × ℕ × List ℕ):=[
  (3489660929,3,28,[13]),
  (3559391233,10,19,[3,31,73]),
  (3630563329,31,17,[3,7,1319]),
  (3703111681,7,16,[3,5,3767]),
  (3776512001,3,16,[5,5,5,461]),
  (3851747329,7,16,[3,11,13,137]),
  (3928621057,10,17,[3,97,103]),
  (4006871041,11,18,[3,5,1019]),
  (4086956033,3,17,[31181]),
  (4168482817,5,17,[3,10601]),
  (4251844609,14,17,[3,11,983]),
  (4335992833,5,17,[3,11027]),
  (4421582849,3,18,[101,167]),
  (4509663233,3,18,[17203]),
  (4599840769,7,18,[3,5849]),
  (4691722241,3,17,[5,7159]),
  (4784128001,3,19,[5,5,5,73]),
  (4879810561,13,18,[3,5,17,73]),
  (4977328129,17,18,[3,6329]),
  (5076811777,10,17,[3,12911]),
  (5176688641,7,17,[3,5,2633]),
  (5280104449,23,19,[3,3,3,373]),
  (5384962049,3,19,[10271]),
  (5492310017,3,17,[41903]),
  (5597298689,3,21,[17,157]),
  (5708185601,6,18,[5,5,13,67]),
  (5818810369,13,18,[3,7,7,151]),
  (5933629441,7,18,[3,3,5,503]),
  (6051069953,3,18,[41,563]),
  (6169559041,11,18,[3,3,5,523]),
  (6292635649,7,17,[3,13,1231]),
  (6418464769,7,17,[3,3,5441]),
  (6545866753,10,17,[3,3,31,179]),
  (6674317313,3,17,[13,3917]),
  (6807355393,5,22,[3,541]),
  (6941704193,3,17,[211,251]),
  (7079329793,3,17,[54011]),
  (7220625409,11,17,[3,3,6121]),
  (7364804609,3,17,[7,23,349]),
  (7511474177,3,19,[14327]),
  (7661027329,11,17,[3,19483]),
  (7813988353,5,22,[3,3,3,3,23]),
  (7969964033,3,18,[30403]),
  (8127643649,3,17,[59,1051]),
  (8288993281,22,20,[3,5,17,31]),
  (8454012929,3,17,[64499]),
  (8621916161,3,19,[5,11,13,23]),
  (8794144769,3,18,[33547]),
  (8968470529,11,20,[3,2851]),
  (9146204161,11,19,[3,5,1163]),
  (9326559233,3,19,[17789]),
  (9512681473,15,24,[3,3,3,3,7]),
  (9698541569,3,18,[36997]),
  (9891741697,7,19,[3,19,331]),
  (10089398273,3,21,[17,283]),
  (10289152001,3,19,[5,5,5,157]),
  (10493624321,3,19,[5,4003]),
  (10702553089,13,18,[3,31,439]),
  (10914103297,7,19,[3,3,3,3,257]),
  (11131158529,11,19,[3,3,7,337]),
  (11346903041,3,18,[5,11,787]),
  (11568414721,7,19,[3,5,1471]),
  (11793596417,3,18,[7,6427]),
  (12026904577,15,18,[3,41,373]),
  (12264407041,7,18,[3,5,3119]),
  (12509249537,3,18,[7,17,401]),
  (12759072769,19,23,[3,3,13,13]),
  (13013352449,3,19,[24821])]
set_option maxRecDepth 100000 in
lemma uE : aO 3423338497 uD 13013352449 = true:=by
  decide +kernel
set_option maxRecDepth 100000 in
def uG:List (ℕ × ℕ × ℕ × List ℕ):=[
  (13271826433,7,20,[3,4219]),
  (13529776129,47,20,[3,11,17,23]),
  (13796638721,3,19,[5,19,277]),
  (14071103489,3,18,[13,4129]),
  (14352384001,13,19,[3,5,5,5,73]),
  (14638645249,11,19,[3,41,227]),
  (14929625089,13,21,[3,3,7,113]),
  (15226372097,3,20,[13,1117]),
  (15530459137,5,20,[3,4937]),
  (15837167617,10,19,[3,10069]),
  (16152002561,3,18,[5,12323]),
  (16474963969,17,18,[3,3,6983]),
  (16801333249,22,20,[3,7,7,109]),
  (17135566849,13,18,[3,3,3,3,3,269]),
  (17475567617,3,21,[13,641]),
  (17821597697,3,22,[7,607]),
  (18165006337,10,19,[3,11549]),
  (18526240769,3,22,[7,631]),
  (18895863809,3,19,[23,1567]),
  (19267584001,31,20,[3,5,5,5,7,7]),
  (19652411393,3,21,[9371]),
  (20038287361,31,21,[3,5,7,7,13]),
  (20434124801,6,19,[5,5,1559]),
  (20840448001,11,20,[3,5,5,5,53]),
  (21248868353,3,19,[40529]),
  (21672493057,5,19,[3,3,3,1531]),
  (22094020609,7,19,[3,11,1277]),
  (22530752513,3,20,[21487]),
  (22976397313,10,23,[3,11,83]),
  (23432527873,5,20,[3,3,13,191]),
  (23888658433,5,21,[3,3797]),
  (24361566209,3,20,[7,3319]),
  (24844435457,3,19,[47387]),
  (25338314753,3,19,[31,1559]),
  (25834291201,7,19,[3,3,3,5,5,73]),
  (26348093441,3,19,[5,19,23,23]),
  (26867138561,3,19,[5,37,277]),
  (27404009473,5,19,[3,7,19,131]),
  (27949268993,3,19,[53309]),
  (28507635713,3,20,[31,877]),
  (29074391041,14,19,[3,5,3697]),
  (29654777857,5,20,[3,11,857]),
  (30244601857,13,19,[3,7,41,67]),
  (30846484481,3,19,[5,7,41,41]),
  (31460425729,11,20,[3,73,137]),
  (32089047041,3,19,[5,12241]),
  (32726581249,7,19,[3,20807]),
  (33377222657,3,20,[139,229]),
  (34037825537,3,20,[11,13,227]),
  (34711011329,13,20,[7,4729]),
  (35405168641,14,20,[3,5,2251]),
  (36104568833,3,27,[269]),
  (36820746241,19,20,[3,5,2341]),
  (37550555137,5,20,[3,3,23,173]),
  (38280364033,5,20,[3,43,283]),
  (39033241601,3,20,[5,5,1489]),
  (39762001921,7,25,[3,5,79]),
  (40524316673,3,20,[7,5521]),
  (41331720193,5,20,[3,7,1877]),
  (42147512321,6,20,[5,8039]),
  (42986373121,11,20,[3,3,5,911]),
  (43842011137,5,20,[3,7,11,181]),
  (44703940609,14,20,[3,3,3,1579]),
  (45569015809,13,21,[3,7243]),
  (46478131201,11,20,[3,3,5,5,197]),
  (47387246593,5,23,[3,7,269]),
  (48325722113,5,20,[17,2711]),
  (49280974849,11,21,[3,3,7,373])]
set_option maxRecDepth 100000 in
lemma uH:aO 13013352449 uG 49280974849 = true:=by
  decide +kernel
set_option maxRecDepth 100000 in
def uI:List (ℕ × ℕ × ℕ × List ℕ):=[
  (50263490561,3,20,[5,9587]),
  (51262783489,23,23,[3,3,7,97]),
  (52279902209,3,21,[97,257]),
  (53321138177,3,20,[211,241]),
  (54377054209,23,21,[3,3,43,67]),
  (55446601729,11,21,[3,7,1259]),
  (56554946561,3,20,[5,7,23,67]),
  (57676922881,11,20,[3,5,19,193]),
  (58825113601,13,22,[3,5,5,11,17]),
  (59986935809,3,23,[7151]),
  (61160292353,3,20,[17,47,73]),
  (62370349057,5,20,[3,3,3,2203]),
  (63598231553,3,22,[59,257]),
  (64850231297,3,21,[17,17,107]),
  (66142076929,7,21,[3,10513]),
  (67461185537,3,24,[4021]),
  (68784488449,7,21,[3,13,29,29]),
  (70149734401,11,22,[3,5,5,223]),
  (71552729089,11,21,[3,3,17,223]),
  (72978792449,3,21,[17,23,89]),
  (74427924481,31,22,[3,5,7,13,13]),
  (75912708097,5,22,[3,3,2011]),
  (77384908801,22,23,[3,3,5,5,41]),
  (78901149697,7,21,[3,12541]),
  (80478208001,3,21,[5,5,5,307]),
  (82084626433,5,21,[3,3,4349]),
  (83667976193,3,24,[4987]),
  (85335212033,3,21,[7,5813]),
  (86922756097,5,24,[3,11,157]),
  (88657100801,7,21,[5,5,19,89]),
  (90418708481,3,21,[5,8623]),
  (92182413313,5,23,[3,3,3,11,37]),
  (93981769729,19,22,[3,7,11,97]),
  (95816777729,3,21,[7,61,107]),
  (97697923073,3,22,[23293]),
  (99623108609,3,25,[2969]),
  (101586042881,3,24,[5,7,173]),
  (103599308801,3,24,[5,5,13,19]),
  (105625157633,3,22,[25183]),
  (107709726721,29,26,[3,5,107]),
  (109859307521,6,21,[5,10477]),
  (112029859841,15,23,[5,2671]),
  (114265423873,7,22,[3,3,3,1009]),
  (116540833793,3,21,[61,911]),
  (118858186753,10,23,[3,4723]),
  (121223774209,13,23,[3,4817]),
  (123643887617,3,22,[41,719]),
  (126112235521,17,21,[3,5,19,211]),
  (128628817921,11,21,[3,3,5,29,47]),
  (131195731969,17,21,[3,3,3,7,331]),
  (133804589057,3,21,[63803]),
  (136480555009,17,21,[3,3,7,1033]),
  (139204755457,10,22,[3,13,23,37]),
  (141889110017,3,22,[33829]),
  (144678322177,5,23,[3,5749]),
  (147513671681,3,23,[5,3517]),
  (150458073089,3,27,[19,59]),
  (153465389057,5,22,[7,5227]),
  (156523036673,3,23,[47,397]),
  (159593267201,3,23,[5,5,761]),
  (162684469249,34,22,[3,7,1847]),
  (165918277633,10,23,[3,19,347]),
  (169206611969,3,23,[23,877]),
  (172549472257,5,22,[3,3,7,653]),
  (175984607233,5,23,[3,3,3,3,7,37]),
  (179486851073,3,22,[42793]),
  (183056203777,5,24,[3,3637]),
  (186667499521,7,22,[3,3,5,23,43])]
set_option maxRecDepth 100000 in
lemma uJ:aO 49280974849 uI 186667499521 = true:=by
  decide +kernel
set_option maxRecDepth 100000 in
def uK:List (ℕ × ℕ × ℕ × List ℕ):=[
  (190379458561,7,23,[3,5,17,89]),
  (194145943553,3,26,[11,263]),
  (198004703233,10,25,[3,7,281]),
  (201871851521,11,23,[5,4813]),
  (205869023233,5,22,[3,16361]),
  (209983635457,5,26,[3,7,149]),
  (213951447041,3,23,[5,5101]),
  (218200276993,5,22,[3,17341]),
  (222482661377,3,24,[89,149]),
  (226911846401,3,24,[5,5,541]),
  (231450083329,7,23,[3,17,541]),
  (236042846209,23,22,[3,3,13,13,37]),
  (240761438209,7,23,[3,3,3,1063]),
  (245542944769,7,23,[3,11,887]),
  (250437697537,5,22,[3,13,1531]),
  (255370199041,7,22,[3,3,3,5,11,41]),
  (260445306881,3,22,[5,11,1129]),
  (265642049537,3,23,[31667]),
  (270897512449,13,22,[3,21529]),
  (276169752577,5,24,[3,3,31,59]),
  (281647513601,3,23,[5,5,17,79]),
  (287267880961,7,23,[3,3,5,761]),
  (292905025537,5,23,[3,103,113]),
  (298735108097,3,25,[29,307]),
  (304707796993,10,25,[3,3,1009]),
  (310764371969,3,24,[18523]),
  (316787392513,13,25,[3,3,1049]),
  (322852356097,5,23,[3,12829]),
  (329294807041,19,23,[3,5,2617]),
  (335854698497,3,23,[40037]),
  (342548807681,3,23,[5,8167]),
  (349318414337,3,24,[47,443]),
  (356272570369,17,23,[3,3,3,11,11,13]),
  (363386109953,3,23,[43319]),
  (370558369793,3,24,[13,1699]),
  (377940344833,10,24,[3,3,2503]),
  (385490092033,5,24,[3,3,3,23,37]),
  (393140502529,13,24,[3,73,107]),
  (400765747201,11,23,[3,5,5,7,7,13]),
  (408659427329,3,25,[19,641]),
  (416796377089,34,24,[3,7,7,13,13]),
  (425126264833,5,23,[3,3,3,1877]),
  (433581981697,10,23,[3,3,5743]),
  (442037698561,17,23,[3,3,5,1171]),
  (450845736961,34,23,[3,5,3583]),
  (459695718401,3,27,[5,5,137]),
  (468713472001,7,23,[3,5,5,5,149]),
  (477773168641,11,23,[3,5,3797]),
  (487327793153,3,24,[31,937]),
  (497066967041,3,23,[5,7,1693]),
  (506982301697,3,23,[13,4649]),
  (517082185729,11,23,[3,3,3,3,761]),
  (527400173569,17,23,[3,19,1103]),
  (537885933569,3,23,[37,1733]),
  (548631740417,3,24,[53,617]),
  (559302049793,3,24,[17,37,53]),
  (569871695873,3,24,[33967]),
  (580827217921,13,26,[3,5,577]),
  (592151838721,23,24,[3,5,13,181]),
  (603946221569,3,25,[41,439]),
  (615807713281,7,24,[3,5,2447]),
  (628004749313,3,27,[4679]),
  (640486998017,3,29,[1193]),
  (653254459393,5,24,[3,12979]),
  (666156138497,3,25,[19853]),
  (679477248001,7,26,[3,3,3,3,5,5,5]),
  (693033238529,3,26,[23,449]),
  (706706669569,11,24,[3,19,739])]
set_option maxRecDepth 100000 in
lemma uL:aO 186667499521 uK 706706669569 = true:=by
  decide +kernel
set_option maxRecDepth 100000 in
def uM:List (ℕ × ℕ × ℕ × List ℕ):=[
  (720447209473,5,25,[3,17,421]),
  (734842060801,22,27,[3,5,5,73]),
  (749203357697,3,28,[2791]),
  (763648540673,3,24,[23,1979]),
  (778479599617,5,24,[3,15467]),
  (793948192769,3,24,[37,1279]),
  (809534226433,5,26,[3,4021]),
  (825690685441,11,24,[3,5,17,193]),
  (842098802689,17,24,[3,3,3,11,13,13]),
  (858909573121,7,24,[3,5,3413]),
  (875770675201,17,27,[3,3,5,5,29]),
  (892078129153,5,26,[3,3,7,211]),
  (909761314817,3,25,[19,1427]),
  (927914262529,13,26,[3,11,419]),
  (946285314049,7,24,[3,3,3,2089]),
  (964908023809,17,24,[3,19,1009]),
  (983648174081,3,25,[5,11,13,41]),
  (1003210407937,15,26,[3,3,11,151]),
  (1022487429121,13,24,[3,5,17,239]),
  (1042888523777,3,24,[11,5651]),
  (1063608385537,5,26,[3,3,3,587]),
  (1084110143489,3,25,[32309]),
  (1105383653377,7,25,[3,79,139]),
  (1126724272129,29,25,[3,3,7,13,41]),
  (1147662237697,5,25,[3,13,877]),
  (1170479251457,3,25,[34883]),
  (1193732472833,3,28,[4447]),
  (1217388347393,3,25,[7,71,73]),
  (1241346211841,3,25,[5,7,7,151]),
  (1265941610497,10,30,[3,3,131]),
  (1290973216769,3,26,[19237]),
  (1316776574977,5,25,[3,103,127]),
  (1342512824321,3,26,[5,4001]),
  (1369322815489,11,25,[3,61,223]),
  (1396569014273,3,25,[41621]),
  (1424486301697,5,25,[3,3,53,89]),
  (1452168708097,5,26,[3,7213]),
  (1480958410753,5,28,[3,3,613]),
  (1510553419777,7,26,[3,3,41,61]),
  (1540618190849,3,26,[11,2087]),
  (1570850734081,13,25,[3,5,3121]),
  (1602157019137,7,27,[3,23,173]),
  (1633731739649,3,25,[181,269]),
  (1666279538689,14,25,[3,16553]),
  (1699498426369,11,25,[3,16883]),
  (1733086412801,3,26,[5,5,1033]),
  (1767613923329,3,25,[11,4789]),
  (1802879631361,23,26,[3,3,3,5,199]),
  (1838413774849,13,25,[3,7,2609]),
  (1874619006977,3,27,[13967]),
  (1911897980929,7,25,[3,3,13,487]),
  (1950015815681,3,25,[5,59,197]),
  (1988905402369,13,26,[3,3,37,89]),
  (2028633849857,3,26,[19,37,43]),
  (2068731396097,10,25,[3,20551]),
  (2110104010753,5,26,[3,47,223]),
  (2152147714049,3,25,[31,2069]),
  (2195130941441,3,27,[5,3271]),
  (2237006872577,3,27,[7,2381]),
  (2281701376001,3,30,[5,5,5,17]),
  (2326999859201,3,26,[5,5,19,73]),
  (2373439193089,7,26,[3,11789]),
  (2419542982657,10,27,[3,3,2003]),
  (2467861364737,7,27,[3,3,3,3,227]),
  (2517186379777,5,26,[3,12503]),
  (2566779830273,3,29,[7,683]),
  (2616708825089,3,30,[2437]),
  (2668449759233,3,26,[17,2339])]
set_option maxRecDepth 100000 in
lemma uN:aO 706706669569 uM 2668449759233 = true:=by
  decide +kernel
set_option maxRecDepth 100000 in
def uO:List (ℕ × ℕ × ℕ × List ℕ):=[
  (2721734197249,13,26,[3,11,1229]),
  (2775085744129,7,29,[3,1723]),
  (2830249230337,5,27,[3,3,3,11,71]),
  (2886822002689,19,26,[3,13,1103]),
  (2941851271169,3,26,[59,743]),
  (2999967547393,5,26,[3,3,4967]),
  (3059828654081,3,26,[5,11,829]),
  (3120159522817,5,27,[3,3,3,3,7,41]),
  (3179550867457,5,26,[3,17,929]),
  (3242834526209,6,27,[37,653]),
  (3307259035649,3,27,[41,601]),
  (3373025722369,11,27,[3,8377]),
  (3438658191361,22,29,[3,5,7,61]),
  (3506773688321,6,26,[5,7,1493]),
  (3575761600513,10,26,[3,17761]),
  (3646494343169,6,26,[67,811]),
  (3718770589697,3,27,[103,269]),
  (3792858775553,3,27,[7,11,367]),
  (3864665260033,13,28,[3,4799]),
  (3940632494081,3,31,[5,367]),
  (4018747211777,3,28,[11,1361]),
  (4098472542209,3,30,[11,347]),
  (4180211138561,6,27,[5,6229]),
  (4263291912193,5,29,[3,2647]),
  (4347916189697,3,26,[67,967]),
  (4430795636737,5,29,[3,3,7,131]),
  (4517768724481,14,29,[3,3,5,11,17]),
  (4606218207233,3,27,[34319]),
  (4694801907713,3,27,[7,19,263]),
  (4787009486849,3,28,[17,1049]),
  (4881767202817,5,29,[3,7,433]),
  (4977598660609,17,28,[3,7,883]),
  (5075443384321,11,27,[3,5,2521]),
  (5176777768961,3,28,[5,7,19,29]),
  (5274219839489,3,34,[307]),
  (5370856603649,3,31,[41,61]),
  (5477559697409,3,27,[37,1103]),
  (5586678710273,5,30,[11,11,43]),
  (5697542553601,7,28,[3,5,5,283]),
  (5810553880577,3,29,[79,137]),
  (5924236296193,5,27,[3,14713]),
  (6042482114561,6,29,[5,2251]),
  (6162472763393,3,28,[11,2087]),
  (6285684637697,3,31,[2927]),
  (6410507124737,3,28,[11,13,167]),
  (6538282401793,5,28,[3,23,353]),
  (6663775977473,3,27,[131,379]),
  (6796651528193,3,27,[79,641]),
  (6932479868929,14,27,[3,3,3,1913]),
  (7070187257857,5,27,[3,3,3,1951]),
  (7207089340417,5,27,[3,7,2557]),
  (7350031220737,5,28,[3,9127]),
  (7493644189697,3,30,[7,997]),
  (7641820561409,3,30,[11,647]),
  (7793620811777,3,27,[58067]),
  (7947165892609,13,27,[3,3,3,3,17,43]),
  (8102992674817,5,29,[3,3,3,13,43]),
  (8263651295233,5,27,[3,3,6841]),
  (8426994270209,3,28,[31393]),
  (8594229559297,10,32,[3,23,29]),
  (8763343896577,5,29,[3,5441]),
  (8932458233857,5,30,[3,47,59]),
  (9109894070273,3,28,[33937]),
  (9291893309441,3,28,[5,7,23,43]),
  (9477650644993,5,28,[3,3,3923]),
  (9666897641473,5,30,[3,3001]),
  (9859634298881,6,29,[5,3673]),
  (10055860617217,5,28,[3,12487])]
set_option maxRecDepth 100000 in
lemma uP:aO 2668449759233 uO 10055860617217 = true:=by
  decide +kernel
end au
lemma jr:bz.H1:=by
  intro x hx zt
  rcases Nat.lt_or_ge x 20551 with h | h0
  · exact au.cover au.wL 5600 20551 x au.vY hx h
  rcases Nat.lt_or_ge x 77849 with h | h1
  · exact au.cover au.wM 20551 77849 x au.vZ h0 h
  rcases Nat.lt_or_ge x 296969 with h | h2
  · exact au.cover au.wN 77849 296969 x au.v3 h1 h
  rcases Nat.lt_or_ge x 1133633 with h | h3
  · exact au.cover au.wO 296969 1133633 x au.v5 h2 h
  rcases Nat.lt_or_ge x 4320257 with h | h4
  · exact au.cover au.wP 1133633 4320257 x au.v7 h3 h
  rcases Nat.lt_or_ge x 16431617 with h | h5
  · exact au.cover au.wQ 4320257 16431617 x au.v8 h4 h
  rcases Nat.lt_or_ge x 62537729 with h | h6
  · exact au.cover au.wR 16431617 62537729 x au.v9 h5 h
  rcases Nat.lt_or_ge x 237813761 with h | h7
  · exact au.cover au.wS 62537729 237813761 x au.wa h6 h
  rcases Nat.lt_or_ge x 902873089 with h | h8
  · exact au.cover au.wT 237813761 902873089 x au.wb h7 h
  rcases Nat.lt_or_ge x 3423338497 with h | h9
  · exact au.cover au.wU 902873089 3423338497 x au.wc h8 h
  rcases Nat.lt_or_ge x 13013352449 with h | Dx
  · exact au.cover au.uD 3423338497 13013352449 x au.uE h9 h
  rcases Nat.lt_or_ge x 49280974849 with h | Dy
  · exact au.cover au.uG 13013352449 49280974849 x au.uH Dx h
  rcases Nat.lt_or_ge x 186667499521 with h | Dz
  · exact au.cover au.uI 49280974849 186667499521 x au.uJ Dy h
  rcases Nat.lt_or_ge x 706706669569 with h | DA
  · exact au.cover au.uK 186667499521 706706669569 x au.uL Dz h
  rcases Nat.lt_or_ge x 2668449759233 with h | DB
  · exact au.cover au.uM 706706669569 2668449759233 x au.uN DA h
  exact au.cover au.uO 2668449759233 10055860617217 x au.uP DB (by omega)
end

section
namespace bw
structure Coeff where
  d:ℕ
  p:ℕ
  m:ℕ
structure Cut where
  t:ℕ
  h:ℕ
def Coeff.a (c:Coeff) : ℤ:=(c.p:ℤ) - c.m
def Coeff.b (c:Coeff) : ℤ:=c.d * c.a
def F (A:List Coeff) (k r:ℕ) : ℤ :=
  (A.map fun c => c.b * ((↑(r/c.d) : ℤ) - ↑(k/c.d))).sum
def E (T:List Cut) (k:ℕ) : ℕ :=
  (T.map fun z => if z.t <= k then z.h else 0).sum
structure bR (A:List Coeff) (T:List Cut) : Prop where
  bounds:∀ c ∈ A,1 <= c.d ∧ c.d <= 600
  total:(A.map Coeff.a).sum = 0
  weight:(A.map (fun c => c.b.natAbs)).sum <= 3000000
  prod:2^14000 * (A.map fun c => c.d ^ c.p).prod <= (A.map fun c => c.d ^ c.m).prod
  near:F A 0 1 = 9998
  cut:∀ z ∈ T,1 <= z.t ∧ z.t <= 260000
  mass:(T.map fun z => (z.h:ℝ) / z.t).sum <= 130
  envelope:∀ k r:ℕ,1 <= k -> (r = 51*k/50 ∨ r = 51*k/50 + 1) -> F A k r <= (E T k:ℤ)
end bw
namespace bw
open Real
private lemma eF {y a b:ℝ} (ha:0 < a) (hb:1 <= b)
    (hl:Real.log a <= b) (hy:a ^ 2 <= y) :
    Real.log y <= 2 * b / a * √y:=by
  have j7:0 < y:=(sq_pos_of_pos ha).trans_le hy
  have hs:a <= √y:=(Real.le_sqrt ha.le j7.le).mpr hy
  have h:=Real.log_le_sub_one_of_pos (div_pos (Real.sqrt_pos.mpr j7) ha)
  rw [Real.log_div (Real.sqrt_pos.mpr j7).ne' ha.ne',Real.log_sqrt j7.le] at h
  have hr:1 <= √y / a:=(one_le_div ha).mpr hs
  rw [show 2*b/a*√y = 2*b*(√y/a) by ring]
  nlinarith only [h,hl,mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hr)]
lemma uQ {x:ℝ} (hx:30000000 <= x) : Chebyshev.psi x <= 1.42 * x:=by
  have h0:0 <= x:=by linarith
  have hl:Real.log ((2:ℝ)^12) <= 9:=by
    rw [Real.log_pow]
    norm_num
    linarith only [Real.log_two_lt_d9]
  have h:=eF (by positivity) (by norm_num) hl
    (show ((2:ℝ)^12)^2 <= x by linarith)
  have Hx:Real.log 4 <= 1.4:=by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
    norm_num
    linarith only [Real.log_two_lt_d9]
  refine (Chebyshev.psi_le (show 1 <= x by linarith)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right Hx h0,h0,
    mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg x),Real.sq_sqrt h0]
private lemma uR {x:ℝ} (hx:10^13 <= x) :
    Real.log (51*x/50) <= (28 / (2:ℝ)^20) * √(51*x/50):=by
  have hl:Real.log ((2:ℝ)^20) <= 14:=by
    rw [Real.log_pow]
    norm_num
    linarith only [Real.log_two_lt_d9]
  simpa only [show (2:ℝ) * 14 = 28 by norm_num] using
    eF (by positivity) (by norm_num) hl
      (show ((2:ℝ)^20)^2 <= 51*x/50 by linarith)
lemma wd {x:ℝ} (hx:10^13 <= x) :
    Chebyshev.psi (51 * x / 50) - Chebyshev.theta (51 * x / 50) <= x / 10000:=by
  have h0:0 <= 51*x/50:=by linarith
  refine (Chebyshev.psi_sub_theta_le (show 1 <= 51*x/50 by linarith)).trans ?_
  linarith only [h0,mul_le_mul_of_nonneg_left (uR hx) (Real.sqrt_nonneg (51*x/50)),
    Real.sq_sqrt h0]
lemma wg {x:ℝ} (hx:10^13 <= x) :
    1 + Real.log (51 * x / 50) <= x / 10000000000:=by
  have h0:0 <= 51*x/50:=by linarith
  have hs:1000000 <= √(51*x/50) :=
    (Real.le_sqrt (by norm_num) h0).mpr (by linarith)
  have hr:=mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (51*x/50))
  linarith only [hx,uR hx,hr,Real.sq_sqrt h0]
end bw
namespace bw
lemma cw {u v:ℝ} (hu:0 < u) (hv:0 < v) :
    u * (Real.log v - Real.log u) <= v - u:=by
  rw [<- Real.log_div hv.ne' hu.ne']
  calc
    _ <= u * (v / u - 1) :=
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hv hu)) hu.le
    _ = v - u:=by rw [mul_sub,mul_div_cancel₀ _ hu.ne',mul_one]
lemma wh {n:ℕ} (hn:1 <= n) :
    (n:ℝ) * Real.log n - n + 1 <= Real.log (Nat.factorial n) ∧
    Real.log (Nat.factorial n) <= (n:ℝ) * Real.log n - n + 1 + Real.log n:=by
  induction n,hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hp:(0:ℝ) < n:=by exact_mod_cast hn
    have hq:(0:ℝ) < n + 1:=by positivity
    have hf:(0:ℝ) < Nat.factorial n:=by exact_mod_cast Nat.factorial_pos n
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Real.log_mul hq.ne' hf.ne']
    constructor
    · linarith only [ih.1,cw hp hq]
    · linarith only [ih.2,cw hq hp]
lemma Et {x:ℝ} (hx:1 <= x) :
    |Real.log (Nat.factorial ⌊x⌋₊) - (x * Real.log x - x)| <= 3 * (1 + Real.log x):=by
  have hp:0 < x:=by linarith
  have hn:1 <= ⌊x⌋₊:=Nat.le_floor (by simpa using hx)
  have cz:(1:ℝ) <= ⌊x⌋₊:=by exact_mod_cast hn
  have hq:(0:ℝ) < ⌊x⌋₊:=by linarith
  have hle:=Nat.floor_le hp.le
  have ht:=Nat.lt_floor_add_one x
  have dN:=Real.log_nonneg hx
  have CY:=Real.log_le_log hq hle
  obtain ⟨hl,hu⟩:=wh hn
  apply abs_le.mpr
  constructor
  · have ft:=mul_le_mul_of_nonneg_right (show x - (⌊x⌋₊:ℝ) <= 1 by linarith) dN
    linarith only [hl,cw hq hp,ft,dN]
  · have Eu:=mul_le_mul_of_nonneg_right hle (Real.log_nonneg cz)
    linarith only [hu,cw hp hq,Eu,CY,dN]
end bw
namespace bw
lemma von (n N:ℕ) (h:n <= N) :
    Real.log (Nat.factorial n) =
      ∑ m ∈ Finset.Icc 1 N,ArithmeticFunction.vonMangoldt m * ((n / m:ℕ) : ℝ):=by
  induction n with
  | zero => simp
  | succ n ih =>
    have hd:(n + 1).divisors = (Finset.Icc 1 N).filter (· ∣ n + 1):=by
      ext m
      rw [Finset.mem_filter,Finset.mem_Icc]
      constructor
      · intro hm
        have tv:=Nat.dvd_of_mem_divisors hm
        exact ⟨⟨Nat.pos_of_mem_divisors hm,(Nat.le_of_dvd (Nat.succ_pos n) tv).trans h⟩,tv⟩
      · exact fun hm => Nat.mem_divisors.mpr ⟨hm.2,Nat.succ_ne_zero n⟩
    rw [Nat.factorial_succ,Nat.cast_mul,
      Real.log_mul (by positivity) (by exact_mod_cast (Nat.factorial_pos n).ne'),
      ih (Nat.le_of_succ_le h),<- ArithmeticFunction.vonMangoldt_sum,hd,Finset.sum_filter,
      <- Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hm:m ∣ n + 1
    · rw [if_pos hm,Nat.succ_div_of_dvd hm,Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_comm]
    · rw [if_neg hm,zero_add,Nat.succ_div_of_not_dvd hm]
end bw
namespace bw
open Real
private noncomputable def ec (A:List Coeff) (x:ℕ) : ℝ :=
  (A.map fun c => (c.b:ℝ) * log (Nat.factorial (x / c.d))).sum
private lemma wj (A:List Coeff) (x y:ℕ) (h:x <= y) :
    (∑ m ∈ Finset.Icc 1 y,ArithmeticFunction.vonMangoldt m *
      (F A (x/m) (y/m) : ℝ)) = ec A y - ec A x:=by
  induction A with
  | nil => simp [F,ec]
  | cons c A ih =>
    simp only [F,ec,List.map_cons,List.sum_cons,Int.cast_add,Int.cast_mul,
      Int.cast_sub,Int.cast_natCast,mul_add,Finset.sum_add_distrib] at *
    rw [ih,von (y / c.d) y (Nat.div_le_self _ _),
      von (x / c.d) y ((Nat.div_le_self _ _).trans h)]
    rw [<- sub_add_sub_comm,add_left_inj,<- mul_sub,<- Finset.sum_sub_distrib,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [Nat.div_right_comm y m c.d,Nat.div_right_comm x m c.d]
    ring
private lemma prod_pos (A:List Coeff) (g:Coeff -> ℕ)
    (h:∀ c ∈ A,1 <= c.d ∧ c.d <= 600) :
    (0:ℝ) < ((A.map fun c => c.d ^ g c).prod:ℕ):=by
  induction A with
  | nil => simp
  | cons c A ih =>
    simp only [List.forall_mem_cons] at h
    simp only [List.map_cons,List.prod_cons,Nat.cast_mul,Nat.cast_pow]
    exact mul_pos (pow_pos (by exact_mod_cast h.1.1) _) (ih h.2)
private lemma uS (x:ℝ) (hx:600 <= x) (c:Coeff)
    (hc:1 <= c.d ∧ c.d <= 600) :
    |(c.b:ℝ) * log (Nat.factorial (⌊x⌋₊ / c.d)) -
      (c.a * (x * log x - x) + ((c.m:ℝ) * log c.d - (c.p:ℝ) * log c.d) * x)| <=
        (c.b.natAbs:ℝ) * (3 * (1 + log x)):=by
  have hd:(1:ℝ) <= c.d:=by exact_mod_cast hc.1
  have hp:(0:ℝ) < c.d:=by linarith
  have hu:(c.d:ℝ) <= 600:=by exact_mod_cast hc.2
  have ey:0 < x:=by linarith
  have hq:1 <= x / c.d:=(one_le_div hp).mpr (hu.trans hx)
  have he:=Et hq
  rw [Nat.floor_div_natCast] at he
  have zh : |log (Nat.factorial (⌊x⌋₊ / c.d)) - (x / c.d * log (x / c.d) - x / c.d)| <=
      3 * (1 + log x):=he.trans (by
        have:=log_le_log (div_pos ey hp) (div_le_self ey.le hd)
        linarith)
  have eq:c.a * (x * log x - x) + ((c.m:ℝ) * log c.d - (c.p:ℝ) * log c.d) * x =
      (c.b:ℝ) * (x / c.d * log (x / c.d) - x / c.d):=by
    rw [log_div ey.ne' hp.ne']
    simp only [Coeff.b,Coeff.a,Int.cast_mul,Int.cast_natCast,Int.cast_sub]
    field_simp
    ring
  rw [eq,<- mul_sub,abs_mul,<- Int.cast_abs,<- Int.natCast_natAbs,Int.cast_natCast]
  exact mul_le_mul_of_nonneg_left zh (by positivity)
private lemma uT (x:ℝ) (hx:600 <= x) (A:List Coeff)
    (h:∀ c ∈ A,1 <= c.d ∧ c.d <= 600) :
    |ec A ⌊x⌋₊ - (((A.map Coeff.a).sum:ℝ) * (x * log x - x) +
        (log ((A.map fun c => c.d ^ c.m).prod:ℕ) -
         log ((A.map fun c => c.d ^ c.p).prod:ℕ)) * x)| <=
      (((A.map fun c => c.b.natAbs).sum:ℕ) : ℝ) * (3 * (1 + log x)):=by
  induction A with
  | nil => simp [ec]
  | cons c A ih =>
    simp only [List.forall_mem_cons] at h
    have hc:(0:ℝ) < c.d:=by exact_mod_cast h.1.1
    have hm:=prod_pos A Coeff.m h.2
    have hp:=prod_pos A Coeff.p h.2
    have e:=(abs_add_le _ _).trans (add_le_add (uS x hx c h.1) (ih h.2))
    simp only [ec,List.map_cons,List.sum_cons,List.prod_cons,Nat.cast_mul,
      Nat.cast_pow,Nat.cast_add,Int.cast_add] at e ⊢
    rw [log_mul (pow_pos hc _).ne' hm.ne',log_mul (pow_pos hc _).ne' hp.ne',
      log_pow,log_pow,add_mul,add_mul]
    convert e using 1
    congr 1
    ring_nf
private lemma km (A:List Coeff) (T:List Cut) (cert:bR A T)
    (x:ℝ) (hx:10^13 <= x) (y:ℝ) (hy:x <= y) (tD:y <= 51 * x / 50) :
    |ec A ⌊y⌋₊ - (log ((A.map fun c => c.d ^ c.m).prod:ℕ) -
         log ((A.map fun c => c.d ^ c.p).prod:ℕ)) * y| <= x:=by
  have he:=uT y (by linarith) A cert.bounds
  rw [cert.total,Int.cast_zero,zero_mul,zero_add] at he
  have hw:(((A.map fun c => c.b.natAbs).sum:ℕ) : ℝ) <= 3000000:=by
    exact_mod_cast cert.weight
  have dN:=log_le_log (by linarith:0 < y) tD
  apply he.trans
  calc
    _ <= 3000000 * (3 * (x / 10000000000)) :=
      mul_le_mul hw (by linarith [wg hx]) (by
        have:=log_nonneg (by linarith:1 <= y)
        linarith) (by norm_num)
    _ <= x:=by linarith
lemma lower (x:ℕ) (hx:10^13 <= x) (A:List Coeff) (T:List Cut)
    (cert:bR A T) :
    190 * (x:ℝ) < ∑ m ∈ Finset.Icc 1 (51*x/50),ArithmeticFunction.vonMangoldt m *
      (F A (x/m) ((51*x/50)/m) : ℝ):=by
  rw [wj A x _ (by omega)]
  have he:(10:ℝ)^13 <= x:=by exact_mod_cast hx
  have ha:=(abs_le.mp (km A T cert x he x le_rfl (by linarith))).2
  have hb:=(abs_le.mp (km A T cert x he (51*x/50) (by linarith) le_rfl)).1
  rw [Nat.floor_natCast] at ha
  have hf:⌊(51:ℝ)*x/50⌋₊ = 51*x/50:=by
    simpa using Nat.floor_div_eq_div (K:=ℝ) (51*x) 50
  rw [hf] at hb
  have hp:=prod_pos A Coeff.p cert.bounds
  have jx:(2:ℝ)^14000 * ((A.map fun c => c.d ^ c.p).prod:ℕ) <=
      ((A.map fun c => c.d ^ c.m).prod:ℕ):=by exact_mod_cast cert.prod
  have hl:=log_le_log (mul_pos (pow_pos (by norm_num) _) hp) jx
  rw [log_mul (pow_pos (by norm_num:(0:ℝ) < 2) _).ne' hp.ne',log_pow] at hl
  have dN:9650 < log ((A.map fun c => c.d ^ c.m).prod:ℕ) -
      log ((A.map fun c => c.d ^ c.p).prod:ℕ):=by
    norm_num only [Nat.cast_ofNat] at hl
    linarith only [hl,log_two_gt_d9]
  have h0:(0:ℝ) < x:=by linarith
  linarith only [ha,hb,mul_lt_mul_of_pos_right dN h0,h0]
end bw
namespace bw
open Finset Chebyshev ArithmeticFunction
private lemma pz (x m:ℕ) (hm:0 < m) :
    51*x/50/m = 51*(x/m)/50 ∨ 51*x/50/m = 51*(x/m)/50 + 1:=by
  have h₁:51 * (x / m) <= 51 * x / m:=by
    rw [Nat.le_div_iff_mul_le hm,mul_assoc]
    exact Nat.mul_le_mul_left 51 (Nat.div_mul_le_self x m)
  have h₂:51 * x / m < 51 * (x / m) + 51:=by
    rw [Nat.div_lt_iff_lt_mul hm,add_mul,mul_assoc]
    simpa [mul_add] using Nat.mul_lt_mul_of_pos_left
      (Nat.lt_div_mul_add (a:=x) hm) (by decide:0 < 51)
  rw [Nat.div_div_eq_div_mul,mul_comm 50 m,<- Nat.div_div_eq_div_mul]
  omega
private lemma xt (x:ℕ) (z:Cut) (hz:1 <= z.t) :
    (∑ m ∈ Icc 1 (51*x/50),vonMangoldt m *
      ((if z.t <= x/m then z.h else 0:ℕ) : ℝ)) = z.h * psi (x / (z.t:ℝ)):=by
  have hf:{m ∈ Icc 1 (51*x/50) | z.t <= x/m} = Icc 1 (x/z.t):=by
    ext m
    simp only [mem_filter,mem_Icc]
    by_cases hm:0 < m
    · rw [Nat.le_div_iff_mul_le hm,mul_comm z.t m,<- Nat.le_div_iff_mul_le hz]
      have:=Nat.div_le_self x z.t
      omega
    · omega
  unfold psi
  rw [Nat.floor_div_natCast,Nat.floor_natCast,<- Icc_add_one_left_eq_Ioc,zero_add,
    <- hf,mul_comm (z.h:ℝ),Finset.sum_mul,Finset.sum_filter]
  simp only [Nat.cast_ite,Nat.cast_zero,mul_ite,mul_zero]
private lemma nM
    (x:ℕ) (hx:10^13 <= x) (T:List Cut)
    (cut:∀ z ∈ T,1 <= z.t ∧ z.t <= 260000) :
    (∑ m ∈ Icc 1 (51*x/50),vonMangoldt m * (E T (x/m) : ℝ)) <=
      1.42 * x * (T.map fun z => (z.h:ℝ) / z.t).sum:=by
  induction T with
  | nil => simp [E]
  | cons z T ih =>
    obtain ⟨hl,hu⟩:=cut z (by simp)
    have ht:0 < (z.t:ℝ):=by exact_mod_cast hl
    have JG:(z.t:ℝ) <= 260000:=by exact_mod_cast hu
    have y8:(10:ℝ)^13 <= x:=by exact_mod_cast hx
    have hψ:=uQ (x:=(x:ℝ)/z.t) (by
      rw [le_div_iff₀ ht]
      linarith)
    simp only [E,List.map_cons,List.sum_cons,Nat.cast_add,mul_add,Finset.sum_add_distrib]
    apply add_le_add _ (ih (fun u hu => cut u (by simp [hu])))
    rw [xt x z hl]
    refine (mul_le_mul_of_nonneg_left hψ (Nat.cast_nonneg _)).trans_eq ?_
    ring
private lemma tail_sum (x:ℕ) :
    (∑ m ∈ Icc 1 (51*x/50),
      (vonMangoldt m - if m.Prime then Real.log m else 0)) =
    psi (51 * x / 50) - theta (51 * x / 50):=by
  have hf:⌊(51 * (x:ℝ) / 50)⌋₊ = 51*x/50:=by
    have hr:=Nat.floor_div_natCast ((↑(51*x) : ℝ)) 50
    rw [Nat.floor_natCast] at hr
    simpa using hr
  rw [Finset.sum_sub_distrib,<- Finset.sum_filter,psi,theta,hf,
    <- Icc_add_one_left_eq_Ioc,zero_add]
lemma upper
    (x:ℕ) (hx:10^13 <= x)
    (no:¬∃ p:ℕ,p.Prime ∧ x < p ∧ 50*p <= 51*x)
    (A:List Coeff) (T:List Cut) (cert:bR A T) :
    (∑ m ∈ Icc 1 (51*x/50),vonMangoldt m * (F A (x/m) ((51*x/50)/m) : ℝ))
      <= 190 * (x:ℝ):=by
  calc
    _ <= ∑ m ∈ Icc 1 (51*x/50),(vonMangoldt m * (E T (x/m) : ℝ)
        + 9998 * (vonMangoldt m - if m.Prime then Real.log m else 0)):=by
      apply Finset.sum_le_sum
      intro m hm
      obtain ⟨hm,cM⟩:=mem_Icc.mp hm
      by_cases h:m <= x
      · have hk:1 <= x / m:=(Nat.le_div_iff_mul_le hm).2 (by simpa using h)
        have hF:(F A (x/m) (51*x/50/m) : ℝ) <= E T (x/m):=by
          exact_mod_cast cert.envelope _ _ hk (pz x m hm)
        refine (mul_le_mul_of_nonneg_left hF vonMangoldt_nonneg).trans (le_add_of_nonneg_right ?_)
        apply mul_nonneg (by norm_num)
        by_cases hp:m.Prime
        · rw [if_pos hp,vonMangoldt_apply_prime hp,sub_self]
        · simp [hp]
      · have hp:¬m.Prime:=fun hp => no ⟨m,hp,by omega,by omega⟩
        have hk:x/m = 0:=Nat.div_eq_of_lt (by omega)
        have hr:51*x/50/m = 1:=Nat.div_eq_of_lt_le (by omega) (by omega)
        rw [hk,hr,cert.near,if_neg hp,sub_zero,mul_comm 9998]
        norm_num
        exact mul_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)
    _ <= _:=by
      rw [Finset.sum_add_distrib,<- Finset.mul_sum,tail_sum]
      have hE:=(nM x hx T cert.cut).trans
        (mul_le_mul_of_nonneg_left cert.mass (by positivity))
      have ht:=wd (x:=x) (by exact_mod_cast hx)
      linarith [Nat.cast_nonneg (α:=ℝ) x]
end bw
namespace bw
lemma dW (A:List Coeff) (T:List Cut) (cert:bR A T)
    (x:ℕ) (hx:10^13 <= x) : ∃ p:ℕ,p.Prime ∧ x < p ∧ 50*p <= 51*x:=by
  by_contra no
  exact (lower x hx A T cert).not_ge (upper x hx no A T cert)
end bw
namespace bw
def AA:List Coeff:=[
  ⟨1,9998,0⟩,
  ⟨2,0,4999⟩,
  ⟨3,0,3333⟩,
  ⟨5,0,2000⟩,
  ⟨6,1666,0⟩,
  ⟨7,0,1428⟩,
  ⟨10,1000,0⟩,
  ⟨11,0,909⟩,
  ⟨13,0,769⟩,
  ⟨14,714,0⟩,
  ⟨15,667,0⟩,
  ⟨17,0,588⟩,
  ⟨19,0,526⟩,
  ⟨21,476,0⟩,
  ⟨22,454,0⟩,
  ⟨23,0,435⟩,
  ⟨26,385,0⟩,
  ⟨29,0,345⟩,
  ⟨30,0,333⟩,
  ⟨31,0,323⟩,
  ⟨33,303,0⟩,
  ⟨34,294,0⟩,
  ⟨35,286,0⟩,
  ⟨37,0,270⟩,
  ⟨38,263,0⟩,
  ⟨39,256,0⟩,
  ⟨41,0,244⟩,
  ⟨42,0,238⟩,
  ⟨43,0,233⟩,
  ⟨46,217,0⟩,
  ⟨47,0,213⟩,
  ⟨51,196,0⟩,
  ⟨53,0,189⟩,
  ⟨55,182,0⟩,
  ⟨57,175,0⟩,
  ⟨58,172,0⟩,
  ⟨59,0,169⟩,
  ⟨61,0,164⟩,
  ⟨62,161,0⟩,
  ⟨65,154,0⟩,
  ⟨66,0,151⟩,
  ⟨67,0,149⟩,
  ⟨69,145,0⟩,
  ⟨70,0,143⟩,
  ⟨71,0,141⟩,
  ⟨73,0,137⟩,
  ⟨74,135,0⟩,
  ⟨77,130,0⟩,
  ⟨78,0,128⟩,
  ⟨79,0,127⟩,
  ⟨82,122,0⟩,
  ⟨83,0,120⟩,
  ⟨85,118,0⟩,
  ⟨86,116,0⟩,
  ⟨87,111,0⟩,
  ⟨89,0,112⟩,
  ⟨91,110,0⟩,
  ⟨93,108,0⟩,
  ⟨94,106,0⟩,
  ⟨95,105,0⟩,
  ⟨97,0,103⟩,
  ⟨101,0,99⟩,
  ⟨102,0,98⟩,
  ⟨103,0,97⟩,
  ⟨105,0,95⟩,
  ⟨106,94,0⟩,
  ⟨107,0,93⟩,
  ⟨109,0,92⟩,
  ⟨110,0,91⟩,
  ⟨111,90,0⟩,
  ⟨113,0,88⟩,
  ⟨114,0,88⟩,
  ⟨115,52,0⟩,
  ⟨116,12,0⟩,
  ⟨117,0,12⟩,
  ⟨118,85,0⟩,
  ⟨119,84,0⟩,
  ⟨122,82,0⟩,
  ⟨123,70,0⟩,
  ⟨124,11,0⟩,
  ⟨127,0,64⟩,
  ⟨129,78,0⟩,
  ⟨130,0,67⟩,
  ⟨131,0,72⟩,
  ⟨133,85,0⟩,
  ⟨134,79,0⟩,
  ⟨136,10,0⟩,
  ⟨137,0,69⟩,
  ⟨138,0,72⟩,
  ⟨139,0,62⟩,
  ⟨140,4,0⟩,
  ⟨141,71,0⟩,
  ⟨142,80,0⟩,
  ⟨143,65,0⟩,
  ⟨144,9,0⟩,
  ⟨145,72,0⟩,
  ⟨146,69,0⟩,
  ⟨147,9,0⟩,
  ⟨149,0,63⟩,
  ⟨150,9,0⟩,
  ⟨151,0,66⟩,
  ⟨152,4,0⟩,
  ⟨153,9,0⟩,
  ⟨154,0,65⟩,
  ⟨155,59,0⟩,
  ⟨157,0,46⟩,
  ⟨158,50,0⟩,
  ⟨159,71,0⟩,
  ⟨161,62,0⟩,
  ⟨163,0,50⟩,
  ⟨165,0,60⟩,
  ⟨166,60,0⟩,
  ⟨167,0,49⟩,
  ⟨170,0,59⟩,
  ⟨173,0,47⟩,
  ⟨174,0,56⟩,
  ⟨177,56,0⟩,
  ⟨178,67,0⟩,
  ⟨179,0,56⟩,
  ⟨181,0,55⟩,
  ⟨182,0,44⟩,
  ⟨183,55,0⟩,
  ⟨185,46,0⟩,
  ⟨186,0,35⟩,
  ⟨187,43,0⟩,
  ⟨188,0,9⟩,
  ⟨189,6,0⟩,
  ⟨190,0,53⟩,
  ⟨191,0,40⟩,
  ⟨192,1,0⟩,
  ⟨193,0,46⟩,
  ⟨194,52,0⟩,
  ⟨195,0,39⟩,
  ⟨196,1,0⟩,
  ⟨197,0,45⟩,
  ⟨199,0,38⟩,
  ⟨200,1,0⟩,
  ⟨201,56,0⟩,
  ⟨202,49,0⟩,
  ⟨203,2,0⟩,
  ⟨205,48,0⟩,
  ⟨206,13,0⟩,
  ⟨209,48,0⟩,
  ⟨210,23,0⟩,
  ⟨211,0,5⟩,
  ⟨213,47,0⟩,
  ⟨214,23,0⟩,
  ⟨215,30,0⟩,
  ⟨216,29,0⟩,
  ⟨217,35,0⟩,
  ⟨218,0,3⟩,
  ⟨219,65,0⟩,
  ⟨220,20,0⟩,
  ⟨221,0,6⟩,
  ⟨222,0,45⟩,
  ⟨223,0,40⟩,
  ⟨224,0,2⟩,
  ⟨226,57,0⟩,
  ⟨227,0,44⟩,
  ⟨228,3,0⟩,
  ⟨229,0,44⟩,
  ⟨230,0,26⟩,
  ⟨231,0,30⟩,
  ⟨232,0,6⟩,
  ⟨233,0,40⟩,
  ⟨234,6,0⟩,
  ⟨235,43,0⟩,
  ⟨236,13,0⟩,
  ⟨237,45,0⟩,
  ⟨238,0,42⟩,
  ⟨239,0,39⟩,
  ⟨240,1,0⟩,
  ⟨241,0,29⟩,
  ⟨242,3,0⟩,
  ⟨244,2,0⟩,
  ⟨245,1,0⟩,
  ⟨246,0,41⟩,
  ⟨247,40,0⟩,
  ⟨248,0,2⟩,
  ⟨249,43,0⟩,
  ⟨251,0,29⟩,
  ⟨253,40,0⟩,
  ⟨254,30,0⟩,
  ⟨255,0,31⟩,
  ⟨257,0,28⟩,
  ⟨258,0,39⟩,
  ⟨259,37,0⟩,
  ⟨260,0,5⟩,
  ⟨261,1,0⟩,
  ⟨262,25,0⟩,
  ⟨263,0,10⟩,
  ⟨264,0,4⟩,
  ⟨265,24,0⟩,
  ⟨266,0,26⟩,
  ⟨267,27,0⟩,
  ⟨268,0,2⟩,
  ⟨269,0,27⟩,
  ⟨270,0,3⟩,
  ⟨271,0,33⟩,
  ⟨272,1,0⟩,
  ⟨273,0,37⟩,
  ⟨274,34,0⟩,
  ⟨275,4,0⟩,
  ⟨277,0,29⟩,
  ⟨278,31,0⟩,
  ⟨280,0,2⟩,
  ⟨281,0,27⟩,
  ⟨282,0,38⟩,
  ⟨283,0,26⟩,
  ⟨284,0,5⟩,
  ⟨285,0,35⟩,
  ⟨286,0,35⟩,
  ⟨287,23,0⟩,
  ⟨288,12,0⟩,
  ⟨290,0,51⟩,
  ⟨291,18,0⟩,
  ⟨293,0,4⟩,
  ⟨294,11,0⟩,
  ⟨296,0,20⟩,
  ⟨298,45,0⟩,
  ⟨300,11,0⟩,
  ⟨301,0,2⟩,
  ⟨302,33,0⟩,
  ⟨303,21,0⟩,
  ⟨304,0,2⟩,
  ⟨305,0,1⟩,
  ⟨306,0,4⟩,
  ⟨307,0,16⟩,
  ⟨308,0,10⟩,
  ⟨309,11,0⟩,
  ⟨311,0,32⟩,
  ⟨313,0,32⟩,
  ⟨314,20,0⟩,
  ⟨315,0,17⟩,
  ⟨316,8,0⟩,
  ⟨318,0,36⟩,
  ⟨319,26,0⟩,
  ⟨320,3,0⟩,
  ⟨322,0,41⟩,
  ⟨323,0,33⟩,
  ⟨324,0,19⟩,
  ⟨325,1,0⟩,
  ⟨326,25,0⟩,
  ⟨327,18,0⟩,
  ⟨329,2,0⟩,
  ⟨330,6,0⟩,
  ⟨331,0,3⟩,
  ⟨334,42,0⟩,
  ⟨335,2,0⟩,
  ⟨336,0,22⟩,
  ⟨337,0,22⟩,
  ⟨338,0,1⟩,
  ⟨339,26,0⟩,
  ⟨340,0,13⟩,
  ⟨341,16,0⟩,
  ⟨342,6,0⟩,
  ⟨343,5,0⟩,
  ⟨345,0,17⟩,
  ⟨346,23,0⟩,
  ⟨347,0,27⟩,
  ⟨348,0,4⟩,
  ⟨349,0,23⟩,
  ⟨350,5,0⟩,
  ⟨351,4,0⟩,
  ⟨353,0,28⟩,
  ⟨354,0,26⟩,
  ⟨355,28,0⟩,
  ⟨357,0,25⟩,
  ⟨360,2,0⟩,
  ⟨362,30,0⟩,
  ⟨365,1,0⟩,
  ⟨366,0,26⟩,
  ⟨368,0,23⟩,
  ⟨369,8,0⟩,
  ⟨371,5,0⟩,
  ⟨372,0,12⟩,
  ⟨373,0,27⟩,
  ⟨374,0,22⟩,
  ⟨375,5,0⟩,
  ⟨376,4,0⟩,
  ⟨377,27,0⟩,
  ⟨379,0,25⟩,
  ⟨381,22,0⟩,
  ⟨382,20,0⟩,
  ⟨383,0,20⟩,
  ⟨385,0,26⟩,
  ⟨386,26,0⟩,
  ⟨387,2,0⟩,
  ⟨388,0,11⟩,
  ⟨389,0,14⟩,
  ⟨390,16,0⟩,
  ⟨391,18,0⟩,
  ⟨392,7,0⟩,
  ⟨393,18,0⟩,
  ⟨394,22,0⟩,
  ⟨395,21,0⟩,
  ⟨397,0,12⟩,
  ⟨398,15,0⟩,
  ⟨399,0,23⟩,
  ⟨400,14,0⟩,
  ⟨401,0,25⟩,
  ⟨402,0,33⟩,
  ⟨403,25,0⟩,
  ⟨406,0,8⟩,
  ⟨407,5,0⟩,
  ⟨408,27,0⟩,
  ⟨410,0,41⟩,
  ⟨411,13,0⟩,
  ⟨412,1,0⟩,
  ⟨414,0,3⟩,
  ⟨417,11,0⟩,
  ⟨418,0,24⟩,
  ⟨419,0,7⟩,
  ⟨421,6,0⟩,
  ⟨422,1,0⟩,
  ⟨425,0,10⟩,
  ⟨426,0,27⟩,
  ⟨427,23,0⟩,
  ⟨428,5,0⟩,
  ⟨429,0,18⟩,
  ⟨430,0,11⟩,
  ⟨431,0,15⟩,
  ⟨432,0,25⟩,
  ⟨433,0,24⟩,
  ⟨434,0,3⟩,
  ⟨435,0,14⟩,
  ⟨436,14,0⟩,
  ⟨438,0,17⟩,
  ⟨439,0,5⟩,
  ⟨440,0,16⟩,
  ⟨441,0,5⟩,
  ⟨442,0,11⟩,
  ⟨443,13,0⟩,
  ⟨444,0,1⟩,
  ⟨445,0,8⟩,
  ⟨446,20,0⟩,
  ⟨447,17,0⟩,
  ⟨448,9,0⟩,
  ⟨449,0,3⟩,
  ⟨450,0,8⟩,
  ⟨451,0,28⟩,
  ⟨452,0,9⟩,
  ⟨453,22,0⟩,
  ⟨454,22,0⟩,
  ⟨455,0,22⟩,
  ⟨456,4,0⟩,
  ⟨458,30,0⟩,
  ⟨459,0,3⟩,
  ⟨460,0,22⟩,
  ⟨461,0,15⟩,
  ⟨462,15,0⟩,
  ⟨463,0,22⟩,
  ⟨465,0,20⟩,
  ⟨466,26,0⟩,
  ⟨468,8,0⟩,
  ⟨470,0,27⟩,
  ⟨471,12,0⟩,
  ⟨472,0,8⟩,
  ⟨473,2,0⟩,
  ⟨474,0,7⟩,
  ⟨475,0,3⟩,
  ⟨478,21,0⟩,
  ⟨481,9,0⟩,
  ⟨482,15,0⟩,
  ⟨483,0,21⟩,
  ⟨485,8,0⟩,
  ⟨486,3,0⟩,
  ⟨487,0,2⟩,
  ⟨489,15,0⟩,
  ⟨491,0,11⟩,
  ⟨492,3,0⟩,
  ⟨493,0,1⟩,
  ⟨494,0,10⟩,
  ⟨496,1,0⟩,
  ⟨497,10,0⟩,
  ⟨498,0,19⟩,
  ⟨500,0,14⟩,
  ⟨501,4,0⟩,
  ⟨502,14,0⟩,
  ⟨504,0,2⟩,
  ⟨505,0,2⟩,
  ⟨507,0,15⟩,
  ⟨508,3,0⟩,
  ⟨509,20,0⟩,
  ⟨510,4,0⟩,
  ⟨512,3,0⟩,
  ⟨514,29,0⟩,
  ⟨515,5,0⟩,
  ⟨518,0,13⟩,
  ⟨519,19,0⟩,
  ⟨522,0,6⟩,
  ⟨523,0,5⟩,
  ⟨524,5,0⟩,
  ⟨525,1,0⟩,
  ⟨526,5,0⟩,
  ⟨528,2,0⟩,
  ⟨529,6,0⟩,
  ⟨530,0,9⟩,
  ⟨532,5,0⟩,
  ⟨533,7,0⟩,
  ⟨534,0,21⟩,
  ⟨535,1,0⟩,
  ⟨537,14,0⟩,
  ⟨538,22,0⟩,
  ⟨542,13,0⟩,
  ⟨543,0,4⟩,
  ⟨545,7,0⟩,
  ⟨546,16,0⟩,
  ⟨549,14,0⟩,
  ⟨550,0,10⟩,
  ⟨551,0,12⟩,
  ⟨552,2,0⟩,
  ⟨553,16,0⟩,
  ⟨554,15,0⟩,
  ⟨555,0,6⟩,
  ⟨557,5,0⟩,
  ⟨559,20,0⟩,
  ⟨560,3,0⟩,
  ⟨561,0,5⟩,
  ⟨563,0,9⟩,
  ⟨565,22,0⟩,
  ⟨566,13,0⟩,
  ⟨567,7,0⟩,
  ⟨570,14,0⟩,
  ⟨572,4,0⟩,
  ⟨573,10,0⟩,
  ⟨574,0,11⟩,
  ⟨577,0,10⟩,
  ⟨579,24,0⟩,
  ⟨580,5,0⟩,
  ⟨581,22,0⟩,
  ⟨584,2,0⟩,
  ⟨585,18,0⟩,
  ⟨587,0,10⟩,
  ⟨591,17,0⟩,
  ⟨592,9,0⟩,
  ⟨593,0,5⟩,
  ⟨596,0,5⟩,
  ⟨597,12,0⟩,
  ⟨600,0,24⟩]
def TT:List Cut:=[
  ⟨6,2⟩,
  ⟨14,2⟩,
  ⟨25,9⟩,
  ⟨58,26⟩,
  ⟨88,3⟩,
  ⟨102,17⟩,
  ⟨117,14⟩,
  ⟨123,1258⟩,
  ⟨124,534⟩,
  ⟨125,2⟩,
  ⟨126,45⟩,
  ⟨128,9⟩,
  ⟨131,14⟩,
  ⟨133,32⟩,
  ⟨136,1⟩,
  ⟨137,15⟩,
  ⟨148,22⟩,
  ⟨150,11⟩,
  ⟨178,28⟩,
  ⟨179,86⟩,
  ⟨188,1455⟩,
  ⟨190,179⟩,
  ⟨191,38⟩,
  ⟨192,7⟩,
  ⟨193,13⟩,
  ⟨197,105⟩,
  ⟨232,611⟩,
  ⟨235,149⟩,
  ⟨265,1⟩,
  ⟨267,3⟩,
  ⟨305,31⟩,
  ⟨380,55⟩,
  ⟨381,128⟩,
  ⟨392,2368⟩,
  ⟨393,2359⟩,
  ⟨394,170⟩,
  ⟨395,393⟩,
  ⟨415,157⟩,
  ⟨427,159⟩,
  ⟨473,73⟩,
  ⟨546,4207⟩,
  ⟨551,12338⟩,
  ⟨553,73⟩,
  ⟨562,609⟩,
  ⟨565,174⟩,
  ⟨570,192⟩,
  ⟨583,25⟩,
  ⟨589,632⟩,
  ⟨1007,4922⟩,
  ⟨1008,10144⟩,
  ⟨1011,3788⟩,
  ⟨1081,90⟩,
  ⟨1084,34⟩,
  ⟨1161,1312⟩,
  ⟨1169,1246⟩,
  ⟨1273,4⟩,
  ⟨1275,49⟩,
  ⟨1276,147⟩,
  ⟨1278,145⟩,
  ⟨1426,11⟩,
  ⟨1428,76⟩,
  ⟨1432,33⟩,
  ⟨2315,139⟩,
  ⟨2327,1611⟩,
  ⟨2329,12168⟩,
  ⟨2330,7202⟩,
  ⟨2338,329⟩,
  ⟨2369,33⟩,
  ⟨2370,67⟩,
  ⟨4199,1223⟩,
  ⟨4200,3633⟩,
  ⟨4204,76⟩,
  ⟨4216,321⟩,
  ⟨4220,78⟩,
  ⟨4420,703⟩,
  ⟨4906,1281⟩,
  ⟨4908,1⟩,
  ⟨4911,3246⟩,
  ⟨4912,14910⟩,
  ⟨4927,154⟩,
  ⟨4930,140⟩,
  ⟨5377,845⟩,
  ⟨5379,194⟩,
  ⟨5380,53⟩,
  ⟨5768,1629⟩,
  ⟨5769,1⟩,
  ⟨21451,5806⟩,
  ⟨21459,489⟩,
  ⟨21995,797⟩,
  ⟨26611,1459⟩,
  ⟨27305,252⟩,
  ⟨27727,631⟩,
  ⟨32530,697⟩,
  ⟨36059,1323⟩,
  ⟨36065,4501⟩,
  ⟨36066,3⟩,
  ⟨36069,368⟩,
  ⟨36070,7019⟩,
  ⟨36071,9996⟩,
  ⟨36928,904⟩,
  ⟨42935,1285⟩,
  ⟨42951,1194⟩,
  ⟨44452,2373⟩,
  ⟨44456,807⟩,
  ⟨56590,471⟩,
  ⟨85082,877⟩,
  ⟨101648,653⟩,
  ⟨103958,4923⟩,
  ⟨103959,5⟩,
  ⟨107917,2171⟩,
  ⟨126161,1671⟩,
  ⟨138540,1295⟩,
  ⟨138545,2187⟩,
  ⟨138546,835⟩,
  ⟨138550,3432⟩,
  ⟨138551,13⟩,
  ⟨138553,1894⟩,
  ⟨176015,2183⟩,
  ⟨183251,13997⟩,
  ⟨183252,3⟩,
  ⟨183253,6563⟩,
  ⟨260000,2813057⟩]
end bw
namespace bw
set_option maxRecDepth 4096 in
lemma nN:∀ c ∈ AA,1 <= c.d ∧ c.d <= 600:=by decide +kernel
set_option maxRecDepth 4096 in
lemma pW:(AA.map Coeff.a).sum = 0:=by decide +kernel
set_option maxRecDepth 4096 in
lemma wk:(AA.map (fun c => c.b.natAbs)).sum <= 3000000:=by decide +kernel
set_option maxRecDepth 4096 in
lemma zu:2^14000 * (AA.map fun c => c.d ^ c.p).prod <=
    (AA.map fun c => c.d ^ c.m).prod:=by decide +kernel
set_option maxRecDepth 4096 in
lemma zv:F AA 0 1 = 9998:=by decide +kernel
set_option maxRecDepth 4096 in
lemma jt:∀ z ∈ TT,1 <= z.t ∧ z.t <= 260000:=by decide +kernel
set_option maxRecDepth 4096 in
lemma zw:(AA.map (fun c => c.d * (c.p+c.m))).sum <= 3000000:=by decide +kernel
set_option maxRecDepth 4096 in
lemma zx:(TT.map Cut.h).sum <= 3000000:=by decide +kernel
lemma uU:∀ c ∈ AA,1 <= c.d:=fun c hc => (nN c hc).1
def eG (z:Cut) : ℕ:=1000 * z.h / z.t + 1
set_option maxRecDepth 4096 in
lemma zy:(TT.map eG).sum <= 130000:=by decide +kernel
lemma eV (T:List Cut) (ht:∀ z ∈ T,1 <= z.t) :
    (T.map (fun z => (z.h:ℝ) / z.t)).sum * 1000 <= ((T.map eG).sum:ℝ):=by
  induction T with
  | nil => simp
  | cons z T ih =>
    have hz:=ht z (by simp)
    have bG:1000 * z.h < eG z * z.t:=by
      unfold eG
      rw [Nat.add_mul,one_mul,Nat.mul_comm (1000*z.h/z.t)]
      have hl:=Nat.mod_lt (1000*z.h) hz
      have he:=Nat.mod_add_div (1000*z.h) z.t
      omega
    have hr:(1000:ℝ) * z.h <= (eG z:ℝ) * z.t:=by exact_mod_cast bG.le
    have hb:(z.h:ℝ) / z.t * 1000 <= eG z:=by
      rw [div_mul_eq_mul_div,div_le_iff₀ (show (0:ℝ) < z.t by exact_mod_cast hz)]
      simpa only [mul_comm] using hr
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,add_mul]
    exact add_le_add hb (ih fun t th => ht t (by simp [th]))
lemma zz:(TT.map (fun z => (z.h:ℝ) / z.t)).sum <= 130:=by
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 1000 by norm_num)
  refine (eV TT (fun z hz => (jt z hz).1)).trans ?_
  rw [show (130:ℝ) * 1000 = 130000 by norm_num]
  exact_mod_cast zy
lemma zB (c:Coeff) (hd:1 <= c.d) (k r:ℕ) :
    c.b * ((↑(r/c.d) : ℤ) - ↑(k/c.d)) <=
    ((r:ℤ) - k) * c.a + c.b.natAbs:=by
  have qr:(r:ℤ) = ↑(r%c.d) + (c.d:ℤ) * ↑(r/c.d):=by
    exact_mod_cast (Nat.mod_add_div r c.d).symm
  have qk:(k:ℤ) = ↑(k%c.d) + (c.d:ℤ) * ↑(k/c.d):=by
    exact_mod_cast (Nat.mod_add_div k c.d).symm
  have h : |(↑(k%c.d):ℤ) - ↑(r%c.d)| <= (c.d:ℤ):=by
    rw [abs_le]
    have hk:=Nat.mod_lt k hd
    have hr:=Nat.mod_lt r hd
    omega
  calc
    _ = ((r:ℤ) - k) * c.a + (↑(k%c.d) - ↑(r%c.d)) * c.a:=by
      unfold Coeff.b
      linear_combination c.a * qk - c.a * qr
    _ <= _:=by
      apply add_le_add_right
      refine (le_abs_self _).trans ?_
      rw [abs_mul,Int.natCast_natAbs,Coeff.b,abs_mul,Int.abs_natCast]
      exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
lemma pA (A:List Coeff) (hd:∀ c ∈ A,1 <= c.d) (k r:ℕ) :
    F A k r <= ((r:ℤ) - k) * (A.map Coeff.a).sum +
      (↑((A.map (fun c => c.b.natAbs)).sum:ℕ) : ℤ):=by
  unfold F
  induction A with
  | nil => simp
  | cons c A ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,mul_add]
    rw [add_add_add_comm]
    exact add_le_add (zB c (hd c (by simp)) k r)
      (ih fun x hx => hd x (by simp [hx]))
lemma zC (k:ℕ) (hk:260000 <= k) : E TT k = (TT.map Cut.h).sum:=by
  unfold E
  congr 1
  apply List.map_congr_left
  intro z hz
  simp only [if_pos ((jt z hz).2.trans hk)]
set_option maxRecDepth 4096 in
lemma zD:(AA.map (fun c => c.b.natAbs)).sum = (TT.map Cut.h).sum:=by decide +kernel
lemma pB (hf:∀ k r:ℕ,1 <= k -> k < 260000 ->
    (r = 51*k/50 ∨ r = 51*k/50+1) -> F AA k r <= (E TT k:ℤ)) : bR AA TT:=by
  refine ⟨nN,pW,wk,zu,zv,jt,zz,?_⟩
  intro k r hk hr
  by_cases bG:k < 260000
  · exact hf k r hk bG hr
  have h:=pA AA uU k r
  rw [pW,mul_zero,zero_add,zD,<- zC k (by omega)] at h
  exact h
end bw
namespace bw
def mask (n:ℕ):=(1 <<< (48*n)) - 1
def series (L d:ℕ):=mask ((L / d + 1)*d) / mask d
def base (L s d:ℕ):=(series L d <<< (48*(d-s%d))) + s/d
def e9 (L s:ℕ) (c:Coeff):=c.d * base L s c.d
def f1 (L s:ℕ) (A:List Coeff) (v:Coeff -> ℕ) :=
  ((A.map (fun c => v c * e9 L s c)).sum * series L 1) % (1 <<< (48*L))
def before (L s:ℕ) (T:List Cut) :=
  ((T.map (fun t => if t.t <= s+L then t.h <<< (48*(t.t-s)) else 0)).sum * series L 1)
    % (1 <<< (48*L))
def hold {α:Type} (m:ℕ) (f:ℕ -> α) : α :=
  match m + 1 with
  | 0 => f m
  | k + 1 => f k
def check (gp gm t rp rm:ℕ) : Bool :=
  let mark:=((mask 50 / mask 1) <<< 47)
  let a:=(gp &&& mask 50) + (rm &&& mask 50) + (t &&& mask 50) + mark
  let b:=(gm &&& mask 50) + (rp &&& mask 50)
  decide (((a-b) &&& mark) = mark)
def chunk (gp gm t rp rm:ℕ) : Bool :=
  check gp gm t rp rm && check gp gm t (rp >>> 48) (rm >>> 48)
def walk:ℕ -> ℕ -> ℕ -> ℕ -> ℕ -> ℕ -> Bool
  | 0,gp,gm,t,rp,rm => chunk gp gm t rp rm
  | n+1,gp,gm,t,rp,rm =>
    let w:=50*2^n
    let u:=51*2^n
    walk n (gp &&& mask w) (gm &&& mask w) (t &&& mask w) (rp &&& mask u) (rm &&& mask u) &&
    walk n (gp >>> (48*w)) (gm >>> (48*w)) (t >>> (48*w)) (rp >>> (48*u)) (rm >>> (48*u))
def verify (n b:ℕ) (A:List Coeff) (T:List Cut) : Bool :=
  let L:=50*2^n
  let R:=51*2^n
  hold (f1 L (50*b) A Coeff.p) fun gp =>
  hold (f1 L (50*b) A Coeff.m) fun gm =>
  hold (before L (50*b) T) fun t =>
  hold (f1 R (51*b) A Coeff.p) fun rp =>
  hold (f1 R (51*b) A Coeff.m) fun rm =>
  walk n gp gm (t+(if b=0 then 10000 else 0)) rp rm
end bw
namespace bw
open Finset
def ay:ℕ:=2^48
def flag:ℕ:=2^47
lemma f2:0 < ay:=by decide
lemma f3:1 < ay:=by decide
def pack (L:ℕ) (f:ℕ -> ℕ):=∑ i ∈ range L,f i * ay^i
lemma cu {L:ℕ} {f g:ℕ -> ℕ} (h:∀ i < L,f i = g i) :
    pack L f = pack L g :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]
lemma a9 (L:ℕ) (f g:ℕ -> ℕ) :
    pack L (fun i => f i + g i) = pack L f + pack L g:=by
  simp only [pack,add_mul,sum_add_distrib]
lemma cG (L c:ℕ) (f:ℕ -> ℕ) :
    pack L (fun i => c * f i) = c * pack L f:=by
  simp only [pack,mul_assoc,mul_sum]
lemma bh (L R:ℕ) (f:ℕ -> ℕ) :
    pack (L+R) f = pack L f + ay ^ L * pack R (fun i => f (L+i)):=by
  simp only [pack,sum_range_add,mul_sum,pow_add]
  congr 1
  apply sum_congr rfl
  intros
  ring
lemma cv {L:ℕ} {f:ℕ -> ℕ} (h:∀ i < L,f i < ay) :
    pack L f < ay^L:=by
  induction L with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,sum_range_succ,pow_succ]
    have hn:=ih (fun i hi => h i (by omega))
    change pack n f + _ < _
    have ht:=Nat.mul_le_mul_right (ay ^ n) (show f n + 1 <= ay from h n (by omega))
    rw [add_mul,one_mul,mul_comm ay] at ht
    omega
lemma dO {L R:ℕ} {f:ℕ -> ℕ} (ki:L <= R) (h:∀ i < L,f i < ay) :
    pack R f % (ay^L) = pack L f:=by
  obtain ⟨v,rfl⟩:=Nat.exists_eq_add_of_le ki
  rw [bh,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (cv h)]
lemma dP {L R:ℕ} {f:ℕ -> ℕ} (h:∀ i < L,f i < ay) :
    pack (L+R) f / (ay^L) = pack R (fun i => f (L+i)):=by
  rw [bh,Nat.add_mul_div_left _ _ (pow_pos f2 _),
    Nat.div_eq_of_lt (cv h),zero_add]
lemma kj {L i:ℕ} {f:ℕ -> ℕ} (hi:i < L) (h:∀ j < L,f j < ay) :
    (pack L f / ay^i) % ay = f i:=by
  obtain ⟨r,hr⟩:=Nat.exists_eq_add_of_le (show i + 1 <= L from hi)
  rw [add_assoc,add_comm 1] at hr
  subst L
  rw [dP (fun j hj => h j (by omega))]
  have hh:=dO (f:=fun j => f (i+j)) (L:=1) (R:=r+1)
    (by omega) (fun j hj => h _ (by omega))
  simpa [pack] using hh
lemma c7 (n:ℕ) : mask n = ay^n-1:=by
  simp [mask,ay,Nat.shiftLeft_eq,pow_mul]
lemma eE {d:ℕ} (hd:0 < d) (n:ℕ) :
    mask (n*d) / mask d = ∑ j ∈ range n,ay^(d*j):=by
  have hp:=one_lt_pow₀ f3 hd.ne'
  rw [c7,c7,mul_comm n d,pow_mul]
  have h:=geom_sum_mul_add (ay^d-1) n
  rw [Nat.sub_add_cancel hp.le] at h
  simp_rw [pow_mul]
  rw [<- h,Nat.add_sub_cancel,Nat.mul_div_cancel _ (by omega)]
lemma e3 (L:ℕ) : mask L / mask 1 = pack L (fun _ => 1):=by
  simpa [pack] using eE (d:=1) (by decide) L
lemma cW {L:ℕ} {R:ℕ} (ki:L <= R) (f:ℕ -> ℕ) :
    pack R f ≡ pack L f [MOD ay^L]:=by
  obtain ⟨v,rfl⟩:=Nat.exists_eq_add_of_le ki
  rw [bh]
  exact Nat.add_mul_mod_self_left _ _ _
lemma du (L:ℕ) : series L 1 ≡ pack L (fun _ => 1) [MOD ay^L]:=by
  simp only [series,Nat.div_one,mul_one,e3]
  exact cW (by omega) _
lemma eb (L t:ℕ) : ay^t * series L 1 ≡
    pack L (fun i => if t <= i then 1 else 0) [MOD ay^L]:=by
  let f:=fun i => if t <= i then (1:ℕ) else 0
  have h0:pack t f = 0:=by
    apply sum_eq_zero
    intro i hi
    simp [f,not_le.mpr (mem_range.mp hi)]
  have he:pack (t+L) f = ay^t * pack L (fun _ => 1):=by
    rw [bh,h0,zero_add]
    simp [f]
  apply ((du L).mul_left (ay^t)).trans
  rw [<- he]
  exact cW (by omega) f
lemma f4 {I:Type} (s:Finset I) {n:ℕ} (f g:I -> ℕ)
    (h:∀ i ∈ s,f i ≡ g i [MOD n]) :
    ∑ i ∈ s,f i ≡ ∑ i ∈ s,g i [MOD n]:=by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))
end bw
namespace bw
open Finset
lemma pC (s d L i:ℕ) (hd:0 < d) (hi:i < L) :
    (∑ j ∈ range (L/d+1),(if d*j + (d-s%d) <= i then 1 else 0:ℕ)) + s/d =
    (s+i)/d:=by
  let n:=(s%d+i)/d
  have hn:n <= L/d+1:=by
    have h:s%d+i <= L+d:=by have:=Nat.mod_lt s hd; omega
    have hh:=Nat.div_le_div_right (c:=d) h
    simpa [n,Nat.add_div_of_dvd_left (dvd_refl d),Nat.div_self hd] using hh
  have hc:(range (L/d+1)).filter (fun j => d*j + (d-s%d) <= i) = range n:=by
    ext j
    rw [mem_filter,mem_range,mem_range]
    have he:j < n ↔ d*j + (d-s%d) <= i:=by
      change j+1 <= (s%d+i)/d ↔ _
      rw [Nat.le_div_iff_mul_le hd,add_mul,one_mul,mul_comm j]
      have:=Nat.mod_lt s hd
      omega
    omega
  rw [<- sum_filter,hc,sum_const,card_range,smul_eq_mul,mul_one]
  conv_rhs => rw [<- Nat.mod_add_div s d,add_right_comm,Nat.add_mul_div_left _ _ hd]
lemma sJ (L s d:ℕ) (hd:0 < d) :
    base L s d * series L 1 ≡ pack L (fun i => (s+i)/d) [MOD ay^L]:=by
  let W:=range (L/d+1)
  let t (j:ℕ):=d*j + (d-s%d)
  let f (j i:ℕ):=if t j <= i then (1:ℕ) else 0
  have hg:base L s d = (∑ j ∈ W,ay^(t j)) + s/d:=by
    rw [base,Nat.shiftLeft_eq,series,eE hd,sum_mul]
    simp only [W,t,pow_add,ay,pow_mul]
  have hp:pack L (fun i => (s+i)/d) = (∑ j ∈ W,pack L (f j)) +
      s/d * pack L (fun _ => 1):=by
    trans pack L (fun i => (∑ j ∈ W,f j i) + s/d * 1)
    · apply cu
      intro i hi
      rw [mul_one]
      exact (pC s d L i hd hi).symm
    rw [a9,cG]
    congr 1
    simp only [pack,sum_mul]
    rw [sum_comm]
  rw [hg,add_mul,sum_mul,hp]
  exact (f4 W _ _ (fun j _ => eb L (t j))).add ((du L).mul_left (s/d))
def dS (A:List Coeff) (v:Coeff -> ℕ) (x:ℕ) :=
  (A.map (fun c => (v c * c.d) * (x / c.d))).sum
lemma f5 (L s:ℕ) (A:List Coeff) (v:Coeff -> ℕ)
    (hd:∀ c ∈ A,1 <= c.d) :
    (A.map (fun c => v c * e9 L s c)).sum * series L 1 ≡
      pack L (fun i => dS A v (s+i)) [MOD ay^L]:=by
  induction A with
  | nil => simp [dS,pack,Nat.ModEq]
  | cons c A ih =>
    simp only [List.forall_mem_cons] at hd
    simp only [List.map_cons,List.sum_cons,add_mul,dS]
    rw [a9,cG,e9,← mul_assoc,mul_assoc]
    exact ((sJ L s c.d hd.1).mul_left (v c * c.d)).add (ih hd.2)
lemma el (L s:ℕ) (z:Cut) :
    (if z.t <= s+L then z.h <<< (48*(z.t-s)) else 0) * series L 1 ≡
      pack L (fun i => if z.t <= s+i then z.h else 0) [MOD ay^L]:=by
  split
  · rw [Nat.shiftLeft_eq,mul_assoc]
    have he:pack L (fun i => if z.t <= s+i then z.h else 0) =
        z.h * pack L (fun i => if z.t-s <= i then 1 else 0):=by
      rw [<- cG]
      apply cu
      intro i _
      simp [show z.t-s <= i ↔ z.t <= s+i by omega]
    rw [he]
    simpa only [ay,pow_mul] using (eb L (z.t-s)).mul_left z.h
  · have he:pack L (fun i => if z.t <= s+i then z.h else 0) = 0:=by
      apply sum_eq_zero
      intro i hi
      have:=mem_range.mp hi
      dsimp only
      rw [if_neg (by omega),zero_mul]
    rw [he,zero_mul]
lemma dQ (L s:ℕ) (T:List Cut) :
    (T.map (fun t => if t.t <= s+L then t.h <<< (48*(t.t-s)) else 0)).sum * series L 1 ≡
      pack L (fun i => E T (s+i)) [MOD ay^L]:=by
  induction T with
  | nil => simp [E,pack,Nat.ModEq]
  | cons z T ih =>
    simp only [List.map_cons,List.sum_cons,add_mul,E]
    rw [a9]
    exact (el L s z).add ih
lemma cH (L s:ℕ) (A:List Coeff) (v:Coeff -> ℕ)
    (hd:∀ c ∈ A,1 <= c.d) (hu:∀ i < L,dS A v (s+i) < ay) :
    f1 L s A v = pack L (fun i => dS A v (s+i)):=by
  have h:=f5 L s A v hd
  unfold Nat.ModEq at h
  rw [Nat.mod_eq_of_lt (cv hu)] at h
  simpa only [f1,Nat.shiftLeft_eq,one_mul,ay,pow_mul] using h
lemma c9 (L s:ℕ) (T:List Cut)
    (hu:∀ i < L,E T (s+i) < ay) :
    before L s T = pack L (fun i => E T (s+i)):=by
  have h:=dQ L s T
  unfold Nat.ModEq at h
  rw [Nat.mod_eq_of_lt (cv hu)] at h
  simpa only [before,Nat.shiftLeft_eq,one_mul,ay,pow_mul] using h
lemma uV (A:List Coeff) (v:Coeff -> ℕ) (x:ℕ) (h:∀ c,v c <= c.p + c.m) :
    dS A v x <= (A.map (fun c => c.d * (c.p + c.m))).sum * x:=by
  induction A with
  | nil => simp [dS]
  | cons c A ih =>
    simp only [dS,List.map_cons,List.sum_cons,add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul (by
      rw [mul_comm]
      exact Nat.mul_le_mul_left c.d (h c)) (Nat.div_le_self _ _)) ih
lemma pX (T:List Cut) (x:ℕ) : E T x <= (T.map Cut.h).sum:=by
  induction T with
  | nil => simp [E]
  | cons z T ih =>
    simp only [E,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (by split <;> omega) ih
lemma xu (A:List Coeff) (k r:ℕ) : F A k r =
    (dS A Coeff.p r:ℤ) - dS A Coeff.m r - dS A Coeff.p k + dS A Coeff.m k:=by
  induction A with
  | nil => simp [F,dS]
  | cons c A ih =>
    simp only [F,dS,List.map_cons,List.sum_cons] at *
    rw [ih]
    simp only [Coeff.b,Coeff.a,Nat.cast_add,Nat.cast_mul]
    ring
end bw
namespace bw
lemma lU {L i:ℕ} {f:ℕ -> ℕ} (hi:i < L) (h:∀ j < L,f j < ay) :
    (pack L f).testBit (48*i + 47) = true ↔ flag <= f i:=by
  rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq,pow_add,← Nat.div_div_eq_div_mul,
    <- Nat.mod_mul_right_div_self]
  change ((pack L f / 2^(48*i)) % ay) / flag = 1 ↔ _
  rw [pow_mul]
  change ((pack L f / ay^i) % ay) / flag = 1 ↔ _
  rw [kj hi h]
  have wD:=h _ hi
  norm_num [flag,ay] at *
  omega
lemma wm {L:ℕ} {f g:ℕ -> ℕ}
    (hf:∀ i < L,f i < flag) (hg:∀ i < L,g i < flag)
    (h:((pack L f + pack L (fun _ => flag) - pack L g) &&& pack L (fun _ => flag)) =
      pack L (fun _ => flag)) : ∀ i < L,g i <= f i:=by
  let d (i:ℕ):=f i + flag - g i
  have hd:pack L f + pack L (fun _ => flag) - pack L g = pack L d:=by
    have hh:pack L f + pack L (fun _ => flag) = pack L d + pack L g:=by
      rw [<- a9,← a9]
      apply cu
      intro i hi
      have:=hg i hi
      dsimp [d]
      omega
    rw [hh,Nat.add_sub_cancel]
  have mV:∀ i < L,d i < ay:=by
    intro i hi
    have:=hf i hi
    dsimp [d]
    rw [show ay = flag + flag by decide]
    omega
  rw [hd] at h
  intro i hi
  have wD:=congrArg (fun q:ℕ => q.testBit (48*i+47)) h
  have hm:=(lU (f:=fun _ => flag) hi (fun _ _ => by decide)).mpr (by exact le_rfl)
  rw [Nat.testBit_and,hm,Bool.and_true,lU hi mV] at wD
  have:0 < flag:=by decide
  dsimp [d] at wD
  omega
lemma c8 {L R:ℕ} {f:ℕ -> ℕ} (ki:L <= R) (h:∀ i < L,f i < ay) :
    pack R f &&& mask L = pack L f:=by
  rw [c7,show ay^L = 2^(48*L) by rw [pow_mul]; rfl,Nat.and_two_pow_sub_one_eq_mod,
    pow_mul]
  exact dO ki h
lemma f9 {L R:ℕ} {f:ℕ -> ℕ} (h:∀ i < L,f i < ay) :
    pack (L+R) f >>> (48*L) = pack R (fun i => f (L+i)):=by
  rw [Nat.shiftRight_eq_div_pow,pow_mul]
  exact dP h
lemma xv:(mask 50 / mask 1) <<< 47 = pack 50 (fun _ => flag):=by
  rw [Nat.shiftLeft_eq,e3,mul_comm,← cG]
  simp [flag]
def small (n:ℕ) (f:ℕ -> ℕ) : Prop:=∀ i < n,f i <= 1000000000000
lemma small.lt {n:ℕ} {f:ℕ -> ℕ} (h:small n f) : ∀ i < n,f i < ay :=
  fun i hi => (h i hi).trans_lt (by decide)
lemma kn {n:ℕ} (hn:50 <= n) {p m t u v:ℕ -> ℕ}
    (hp:small 50 p) (hm:small 50 m) (ht:small 50 t)
    (hu:small n u) (hv:small n v)
    (h:check (pack 50 p) (pack 50 m) (pack 50 t) (pack n u) (pack n v) = true) :
    ∀ i < 50,m i + u i <= p i + v i + t i:=by
  unfold check at h
  simp only [decide_eq_true_eq,xv,c8 le_rfl hp.lt,c8 le_rfl hm.lt,
    c8 le_rfl ht.lt,c8 hn (fun i hi => hu.lt i (hi.trans_le hn)),
    c8 hn (fun i hi => hv.lt i (hi.trans_le hn))] at h
  rw [<- a9 50 p v,← a9 50 _ t,<- a9 50 m u] at h
  apply wm _ _ h
  · intro i hi
    have:=hp i hi
    have:=hv i (hi.trans_le hn)
    have:=ht i hi
    norm_num [flag]
    omega
  · intro i hi
    have:=hm i hi
    have:=hu i (hi.trans_le hn)
    norm_num [flag]
    omega
lemma sK {p m t u v:ℕ -> ℕ}
    (hp:small 50 p) (hm:small 50 m) (ht:small 50 t)
    (hu:small 51 u) (hv:small 51 v)
    (h:chunk (pack 50 p) (pack 50 m) (pack 50 t) (pack 51 u) (pack 51 v) = true) :
    ∀ i < 50,∀ e ≤ 1,m i + u (i+e) <= p i + v (i+e) + t i:=by
  rw [chunk,Bool.and_eq_true] at h
  intro i hi e he
  interval_cases e
  · exact kn (by decide:50 <= 51) hp hm ht hu hv h.1 i hi
  · have h':=h.2
    rw [f9 (L:=1) (R:=50) (f:=u) (fun j hj => hu.lt j (by omega)),
        f9 (L:=1) (R:=50) (f:=v) (fun j hj => hv.lt j (by omega))] at h'
    rw [add_comm i 1]
    exact kn le_rfl hp hm ht (fun j hj => hu (1+j) (by omega))
      (fun j hj => hv (1+j) (by omega)) h' i hi
end bw
namespace bw
lemma small.low {n:ℕ} {f:ℕ -> ℕ} (h:small (n+n) f) : small n f :=
  fun i hi => h i (by omega)
lemma small.high {n:ℕ} {f:ℕ -> ℕ} (h:small (n+n) f) :
    small n (fun i => f (n+i)) :=
  fun i hi => h _ (by omega)
lemma small.left {n:ℕ} {f:ℕ -> ℕ} (h:small (n+n) f) :
    pack (n+n) f &&& mask n = pack n f:=c8 (by omega) h.low.lt
lemma small.right {n:ℕ} {f:ℕ -> ℕ} (h:small (n+n) f) :
    pack (n+n) f >>> (48*n) = pack n (fun i => f (n+i)):=f9 h.low.lt
lemma uW (n:ℕ) {p m t u v:ℕ -> ℕ}
    (hp:small (50*2^n) p) (hm:small (50*2^n) m) (ht:small (50*2^n) t)
    (hu:small (51*2^n) u) (hv:small (51*2^n) v)
    (h:walk n (pack (50*2^n) p) (pack (50*2^n) m) (pack (50*2^n) t)
      (pack (51*2^n) u) (pack (51*2^n) v) = true) :
    ∀ j < 2^n,∀ i < 50,∀ e ≤ 1,
      m (50*j+i) + u (51*j+i+e) <= p (50*j+i) + v (51*j+i+e) + t (50*j+i):=by
  induction n generalizing p m t u v with
  | zero =>
    simp only [pow_zero,mul_one,walk] at *
    intro j hj
    have:=Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
    subst j
    simpa using sK hp hm ht hu hv h
  | succ n ih =>
    simp only [walk,Bool.and_eq_true,pow_succ,mul_two,mul_add] at *
    rcases h with ⟨hl,hr⟩
    rw [hp.left,hm.left,ht.left,hu.left,hv.left] at hl
    rw [hp.right,hm.right,ht.right,hu.right,hv.right] at hr
    intro j hj i hi e he
    by_cases tw:j < 2^n
    · exact ih hp.low hm.low ht.low hu.low hv.low hl j tw i hi e he
    obtain ⟨w,hw⟩:=Nat.exists_eq_add_of_le (le_of_not_gt tw)
    subst j
    simpa only [mul_add,add_assoc] using
      ih hp.high hm.high ht.high hu.high hv.high hr w (by omega) i hi e he
def ko (k:ℕ):=if k = 0 then (10000:ℕ) else 0
lemma sM (L s:ℕ) (hL:0 < L) :
    pack L (fun i => ko (50*s+i)) = if s=0 then 10000 else 0:=by
  cases L with
  | zero => omega
  | succ l =>
    rw [pack,Finset.sum_range_succ']
    simp [ko]
lemma gf {α:Type} (m:ℕ) (f:ℕ -> α) : hold m f = f m:=rfl
end bw
namespace bw
section xw
variable (A:List Coeff) (T:List Cut)
lemma ei (hw:(A.map (fun c => c.d * (c.p+c.m))).sum <= 3000000) {n s:ℕ} (h:s+n <= 300000)
    {v:Coeff -> ℕ} (hv:∀ c,v c <= c.p + c.m) :
    small n (fun i => dS A v (s+i)):=by
  intro i hi
  refine (uV A v (s+i) hv).trans ?_
  exact (Nat.mul_le_mul hw (show s+i <= 300000 by omega)).trans (by decide)
lemma xx (hc:(T.map Cut.h).sum <= 3000000) (n s:ℕ) : small n (fun i => E T (s+i)) :=
  fun i _ => ((pX T (s+i)).trans hc).trans (by decide)
lemma pD (hc:(T.map Cut.h).sum <= 3000000) (n s:ℕ) : small n (fun i => E T (s+i) + ko (s+i)):=by
  intro i hi
  have:=(pX T (s+i)).trans hc
  unfold ko
  dsimp only
  split <;> omega
set_option maxHeartbeats 1500000 in
lemma pE
    (hw:(A.map (fun c => c.d * (c.p+c.m))).sum <= 3000000)
    (hc:(T.map Cut.h).sum <= 3000000)
    (hd:∀ c ∈ A,1 <= c.d)
    (n:ℕ) (hn:2^n = 32) (b:ℕ) (hb:b <= 5184) (h:verify n b A T = true) :
    ∀ k r:ℕ,1 <= k -> 50*b <= k -> k < 50*b + 1600 ->
      (r = 51*k/50 ∨ r = 51*k/50+1) -> F A k r <= (E T k:ℤ):=by
  have hp:=ei A hw (s:=50*b) (n:=50*2^n) (by omega)
    (v:=Coeff.p) (fun _ => Nat.le_add_right _ _)
  have hm:=ei A hw (s:=50*b) (n:=50*2^n) (by omega)
    (v:=Coeff.m) (fun _ => Nat.le_add_left _ _)
  have hu:=ei A hw (s:=51*b) (n:=51*2^n) (by omega)
    (v:=Coeff.p) (fun _ => Nat.le_add_right _ _)
  have hv:=ei A hw (s:=51*b) (n:=51*2^n) (by omega)
    (v:=Coeff.m) (fun _ => Nat.le_add_left _ _)
  have ht:=xx T hc (50*2^n) (50*b)
  simp only [verify,gf] at h
  rw [cH _ _ _ _ hd hp.lt,cH _ _ _ _ hd hm.lt,
      cH _ _ _ _ hd hu.lt,cH _ _ _ _ hd hv.lt,
      c9 _ _ _ ht.lt,<- sM (50*2^n) b (by omega),← a9] at h
  have w:=uW n hp hm (pD T hc _ _) hu hv h
  intro k r hk h0 h1 hr
  let j:=k / 50 - b
  let i:=k % 50
  let e:=r - 51*k/50
  have he:e <= 1:=by unfold e; omega
  have hj:j < 2^n:=by unfold j; omega
  have hi:i < 50:=Nat.mod_lt _ (by decide)
  have Hy:50*b + (50*j+i) = k:=by unfold j i; omega
  have Hz:51*b + (51*j+i+e) = r:=by unfold j i e; omega
  specialize w j hj i hi e he
  rw [Hy,Hz,ko,if_neg (by omega)] at w
  rw [xu]
  omega
end xw
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma rF:verify 5 0 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma rG:verify 5 32 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma rH:verify 5 64 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma rI:verify 5 96 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma rJ:verify 5 128 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma rK:verify 5 160 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma rL:verify 5 192 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma rM:verify 5 224 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma rN:verify 5 256 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma rO:verify 5 288 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma m2:verify 5 320 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma m3:verify 5 352 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma m4:verify 5 384 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma m5:verify 5 416 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma m6:verify 5 448 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma m7:verify 5 480 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma m8:verify 5 512 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma m9:verify 5 544 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma nc:verify 5 576 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma ng:verify 5 608 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma nh:verify 5 640 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma nj:verify 5 672 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma nk:verify 5 704 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma nn:verify 5 736 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma np:verify 5 768 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma zE : verify 5 800 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma zF:verify 5 832 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma zG:verify 5 864 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma zH:verify 5 896 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma zI:verify 5 928 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma zJ:verify 5 960 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma zK:verify 5 992 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma zL:verify 5 1024 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma zM:verify 5 1056 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma zN:verify 5 1088 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma zO:verify 5 1120 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma zP:verify 5 1152 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma zQ:verify 5 1184 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma zR:verify 5 1216 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma zS:verify 5 1248 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma zT:verify 5 1280 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma zU:verify 5 1312 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma zV:verify 5 1344 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma zW:verify 5 1376 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma zX:verify 5 1408 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma zY:verify 5 1440 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma zZ:verify 5 1472 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma z1:verify 5 1504 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma z2:verify 5 1536 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma z3:verify 5 1568 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma z4:verify 5 1600 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma z5:verify 5 1632 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma z6:verify 5 1664 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma z7:verify 5 1696 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma z8:verify 5 1728 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma z9:verify 5 1760 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma Aa:verify 5 1792 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma Ac:verify 5 1824 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma Ad:verify 5 1856 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma Ae:verify 5 1888 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma Af:verify 5 1920 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma Ag:verify 5 1952 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma Ah:verify 5 1984 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma Ai:verify 5 2016 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma Aj:verify 5 2048 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma Ak:verify 5 2080 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma Al:verify 5 2112 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma Am:verify 5 2144 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma Ao:verify 5 2176 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma Ap:verify 5 2208 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma Aq:verify 5 2240 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma Ar:verify 5 2272 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma As:verify 5 2304 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma Au:verify 5 2336 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma Av:verify 5 2368 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma Aw:verify 5 2400 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma Ax:verify 5 2432 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma Ay:verify 5 2464 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma Az:verify 5 2496 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma AF:verify 5 2528 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma AG:verify 5 2560 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma AH:verify 5 2592 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma AI:verify 5 2624 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma AJ:verify 5 2656 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma AK:verify 5 2688 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma AL:verify 5 2720 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma AN:verify 5 2752 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma AO:verify 5 2784 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma AQ:verify 5 2816 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma AS:verify 5 2848 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma AT:verify 5 2880 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma AU:verify 5 2912 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma AV:verify 5 2944 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma AW:verify 5 2976 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma AY:verify 5 3008 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma AZ:verify 5 3040 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma A0:verify 5 3072 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma A1:verify 5 3104 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma A2:verify 5 3136 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma A3:verify 5 3168 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma xA:verify 5 3200 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma xB:verify 5 3232 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma xC:verify 5 3264 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma xD:verify 5 3296 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma xE : verify 5 3328 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma xF:verify 5 3360 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma xG:verify 5 3392 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma xH:verify 5 3424 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma xI:verify 5 3456 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma xJ:verify 5 3488 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma xK:verify 5 3520 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma xL:verify 5 3552 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma xM:verify 5 3584 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma xN:verify 5 3616 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma xO:verify 5 3648 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma xP:verify 5 3680 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma xQ:verify 5 3712 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma xR:verify 5 3744 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma xS:verify 5 3776 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma xT:verify 5 3808 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma xU:verify 5 3840 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma xV:verify 5 3872 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma xW:verify 5 3904 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma xX:verify 5 3936 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma xY:verify 5 3968 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma xZ:verify 5 4000 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma x3:verify 5 4032 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma x4:verify 5 4064 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma x5:verify 5 4096 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma x6:verify 5 4128 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma x7:verify 5 4160 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma x8:verify 5 4192 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma x9:verify 5 4224 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma ya:verify 5 4256 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma yb:verify 5 4288 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma yc:verify 5 4320 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma yd:verify 5 4352 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma ye:verify 5 4384 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma yf:verify 5 4416 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma yg:verify 5 4448 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma yh:verify 5 4480 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma yi:verify 5 4512 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma yj:verify 5 4544 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma yk:verify 5 4576 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma yl:verify 5 4608 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma ym:verify 5 4640 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma yo:verify 5 4672 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma yp:verify 5 4704 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma yr:verify 5 4736 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma yt:verify 5 4768 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma yu:verify 5 4800 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma yv:verify 5 4832 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma yw:verify 5 4864 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma yx:verify 5 4896 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma yy:verify 5 4928 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma yA:verify 5 4960 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma yB:verify 5 4992 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma yC:verify 5 5024 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma yD:verify 5 5056 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma yE : verify 5 5088 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma yF:verify 5 5120 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma yG:verify 5 5152 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma yH:verify 5 5184 AA TT = true:=by exact of_decide_eq_true rfl
set_option maxHeartbeats 5000000 in
lemma kW:∀ k r:ℕ,1 <= k -> k < 260000 ->
    (r = 51*k/50 ∨ r = 51*k/50+1) -> F AA k r <= (E TT k:ℤ):=by
  intro k r hk bG hr
  have v:=pE AA TT zw zx uU 5 (by decide)
  have pick:∃ b:ℕ,b <= 5184 ∧ verify 5 b AA TT = true ∧ 50*b <= k ∧ k < 50*b+1600:=by
    by_cases JH:k < 129600
    · by_cases JI:k < 64000
      · by_cases JJ:k < 32000
        · by_cases Dx:k < 16000
          · by_cases h5:k < 8000
            · by_cases h2:k < 3200
              · by_cases h1:k < 1600
                · exact ⟨0,by decide,rF,by omega,by omega⟩
                · exact ⟨32,by decide,rG,by omega,by omega⟩
              · by_cases h3:k < 4800
                · exact ⟨64,by decide,rH,by omega,by omega⟩
                · by_cases h4:k < 6400
                  · exact ⟨96,by decide,rI,by omega,by omega⟩
                  · exact ⟨128,by decide,rJ,by omega,by omega⟩
            · by_cases h7:k < 11200
              · by_cases h6:k < 9600
                · exact ⟨160,by decide,rK,by omega,by omega⟩
                · exact ⟨192,by decide,rL,by omega,by omega⟩
              · by_cases h8:k < 12800
                · exact ⟨224,by decide,rM,by omega,by omega⟩
                · by_cases h9:k < 14400
                  · exact ⟨256,by decide,rN,by omega,by omega⟩
                  · exact ⟨288,by decide,rO,by omega,by omega⟩
          · by_cases JK:k < 24000
            · by_cases Dz:k < 19200
              · by_cases Dy:k < 17600
                · exact ⟨320,by decide,m2,by omega,by omega⟩
                · exact ⟨352,by decide,m3,by omega,by omega⟩
              · by_cases DA:k < 20800
                · exact ⟨384,by decide,m4,by omega,by omega⟩
                · by_cases DB:k < 22400
                  · exact ⟨416,by decide,m5,by omega,by omega⟩
                  · exact ⟨448,by decide,m6,by omega,by omega⟩
            · by_cases JL:k < 27200
              · by_cases JM:k < 25600
                · exact ⟨480,by decide,m7,by omega,by omega⟩
                · exact ⟨512,by decide,m8,by omega,by omega⟩
              · by_cases JN:k < 28800
                · exact ⟨544,by decide,m9,by omega,by omega⟩
                · by_cases JO:k < 30400
                  · exact ⟨576,by decide,nc,by omega,by omega⟩
                  · exact ⟨608,by decide,ng,by omega,by omega⟩
        · by_cases JQ:k < 48000
          · by_cases JR:k < 40000
            · by_cases JT:k < 35200
              · by_cases JU:k < 33600
                · exact ⟨640,by decide,nh,by omega,by omega⟩
                · exact ⟨672,by decide,nj,by omega,by omega⟩
              · by_cases JV:k < 36800
                · exact ⟨704,by decide,nk,by omega,by omega⟩
                · by_cases JW:k < 38400
                  · exact ⟨736,by decide,nn,by omega,by omega⟩
                  · exact ⟨768,by decide,np,by omega,by omega⟩
            · by_cases JX:k < 43200
              · by_cases JY:k < 41600
                · exact ⟨800,by decide,zE,by omega,by omega⟩
                · exact ⟨832,by decide,zF,by omega,by omega⟩
              · by_cases JZ:k < 44800
                · exact ⟨864,by decide,zG,by omega,by omega⟩
                · by_cases J0:k < 46400
                  · exact ⟨896,by decide,zH,by omega,by omega⟩
                  · exact ⟨928,by decide,zI,by omega,by omega⟩
          · by_cases J1:k < 56000
            · by_cases J2:k < 51200
              · by_cases J3:k < 49600
                · exact ⟨960,by decide,zJ,by omega,by omega⟩
                · exact ⟨992,by decide,zK,by omega,by omega⟩
              · by_cases J4:k < 52800
                · exact ⟨1024,by decide,zL,by omega,by omega⟩
                · by_cases J5:k < 54400
                  · exact ⟨1056,by decide,zM,by omega,by omega⟩
                  · exact ⟨1088,by decide,zN,by omega,by omega⟩
            · by_cases J6:k < 59200
              · by_cases J7:k < 57600
                · exact ⟨1120,by decide,zO,by omega,by omega⟩
                · exact ⟨1152,by decide,zP,by omega,by omega⟩
              · by_cases J8:k < 60800
                · exact ⟨1184,by decide,zQ,by omega,by omega⟩
                · by_cases J9:k < 62400
                  · exact ⟨1216,by decide,zR,by omega,by omega⟩
                  · exact ⟨1248,by decide,zS,by omega,by omega⟩
      · by_cases Ka:k < 96000
        · by_cases Hr:k < 80000
          · by_cases Kc:k < 72000
            · by_cases Kd:k < 67200
              · by_cases Ke:k < 65600
                · exact ⟨1280,by decide,zT,by omega,by omega⟩
                · exact ⟨1312,by decide,zU,by omega,by omega⟩
              · by_cases Kf:k < 68800
                · exact ⟨1344,by decide,zV,by omega,by omega⟩
                · by_cases Kg:k < 70400
                  · exact ⟨1376,by decide,zW,by omega,by omega⟩
                  · exact ⟨1408,by decide,zX,by omega,by omega⟩
            · by_cases Kh:k < 75200
              · by_cases Ki:k < 73600
                · exact ⟨1440,by decide,zY,by omega,by omega⟩
                · exact ⟨1472,by decide,zZ,by omega,by omega⟩
              · by_cases Kj:k < 76800
                · exact ⟨1504,by decide,z1,by omega,by omega⟩
                · by_cases Kk:k < 78400
                  · exact ⟨1536,by decide,z2,by omega,by omega⟩
                  · exact ⟨1568,by decide,z3,by omega,by omega⟩
          · by_cases Kl:k < 88000
            · by_cases Km:k < 83200
              · by_cases Kn:k < 81600
                · exact ⟨1600,by decide,z4,by omega,by omega⟩
                · exact ⟨1632,by decide,z5,by omega,by omega⟩
              · by_cases Ko:k < 84800
                · exact ⟨1664,by decide,z6,by omega,by omega⟩
                · by_cases Kp:k < 86400
                  · exact ⟨1696,by decide,z7,by omega,by omega⟩
                  · exact ⟨1728,by decide,z8,by omega,by omega⟩
            · by_cases Kq:k < 91200
              · by_cases Kr:k < 89600
                · exact ⟨1760,by decide,z9,by omega,by omega⟩
                · exact ⟨1792,by decide,Aa,by omega,by omega⟩
              · by_cases Ks:k < 92800
                · exact ⟨1824,by decide,Ac,by omega,by omega⟩
                · by_cases Kt:k < 94400
                  · exact ⟨1856,by decide,Ad,by omega,by omega⟩
                  · exact ⟨1888,by decide,Ae,by omega,by omega⟩
        · by_cases Ku:k < 112000
          · by_cases Kw:k < 104000
            · by_cases Kx:k < 99200
              · by_cases Ky:k < 97600
                · exact ⟨1920,by decide,Af,by omega,by omega⟩
                · exact ⟨1952,by decide,Ag,by omega,by omega⟩
              · by_cases Kz:k < 100800
                · exact ⟨1984,by decide,Ah,by omega,by omega⟩
                · by_cases Hn:k < 102400
                  · exact ⟨2016,by decide,Ai,by omega,by omega⟩
                  · exact ⟨2048,by decide,Aj,by omega,by omega⟩
            · by_cases KA:k < 107200
              · by_cases KC:k < 105600
                · exact ⟨2080,by decide,Ak,by omega,by omega⟩
                · exact ⟨2112,by decide,Al,by omega,by omega⟩
              · by_cases KD:k < 108800
                · exact ⟨2144,by decide,Am,by omega,by omega⟩
                · by_cases KE : k < 110400
                  · exact ⟨2176,by decide,Ao,by omega,by omega⟩
                  · exact ⟨2208,by decide,Ap,by omega,by omega⟩
          · by_cases KF:k < 120000
            · by_cases KG:k < 115200
              · by_cases KH:k < 113600
                · exact ⟨2240,by decide,Aq,by omega,by omega⟩
                · exact ⟨2272,by decide,Ar,by omega,by omega⟩
              · by_cases KI:k < 116800
                · exact ⟨2304,by decide,As,by omega,by omega⟩
                · by_cases KJ:k < 118400
                  · exact ⟨2336,by decide,Au,by omega,by omega⟩
                  · exact ⟨2368,by decide,Av,by omega,by omega⟩
            · by_cases KK:k < 124800
              · by_cases KL:k < 121600
                · exact ⟨2400,by decide,Aw,by omega,by omega⟩
                · by_cases KM:k < 123200
                  · exact ⟨2432,by decide,Ax,by omega,by omega⟩
                  · exact ⟨2464,by decide,Ay,by omega,by omega⟩
              · by_cases KN:k < 126400
                · exact ⟨2496,by decide,Az,by omega,by omega⟩
                · by_cases KO:k < 128000
                  · exact ⟨2528,by decide,AF,by omega,by omega⟩
                  · exact ⟨2560,by decide,AG,by omega,by omega⟩
    · by_cases Ij:k < 195200
      · by_cases Ik:k < 161600
        · by_cases KP:k < 145600
          · by_cases KQ:k < 137600
            · by_cases KR:k < 132800
              · by_cases KS:k < 131200
                · exact ⟨2592,by decide,AH,by omega,by omega⟩
                · exact ⟨2624,by decide,AI,by omega,by omega⟩
              · by_cases KT:k < 134400
                · exact ⟨2656,by decide,AJ,by omega,by omega⟩
                · by_cases KU:k < 136000
                  · exact ⟨2688,by decide,AK,by omega,by omega⟩
                  · exact ⟨2720,by decide,AL,by omega,by omega⟩
            · by_cases KV:k < 140800
              · by_cases KW:k < 139200
                · exact ⟨2752,by decide,AN,by omega,by omega⟩
                · exact ⟨2784,by decide,AO,by omega,by omega⟩
              · by_cases KX:k < 142400
                · exact ⟨2816,by decide,AQ,by omega,by omega⟩
                · by_cases KY:k < 144000
                  · exact ⟨2848,by decide,AS,by omega,by omega⟩
                  · exact ⟨2880,by decide,AT,by omega,by omega⟩
          · by_cases KZ:k < 153600
            · by_cases K0:k < 148800
              · by_cases K1:k < 147200
                · exact ⟨2912,by decide,AU,by omega,by omega⟩
                · exact ⟨2944,by decide,AV,by omega,by omega⟩
              · by_cases K2:k < 150400
                · exact ⟨2976,by decide,AW,by omega,by omega⟩
                · by_cases K3:k < 152000
                  · exact ⟨3008,by decide,AY,by omega,by omega⟩
                  · exact ⟨3040,by decide,AZ,by omega,by omega⟩
            · by_cases K4:k < 156800
              · by_cases K5:k < 155200
                · exact ⟨3072,by decide,A0,by omega,by omega⟩
                · exact ⟨3104,by decide,A1,by omega,by omega⟩
              · by_cases K6:k < 158400
                · exact ⟨3136,by decide,A2,by omega,by omega⟩
                · by_cases Il:k < 160000
                  · exact ⟨3168,by decide,A3,by omega,by omega⟩
                  · exact ⟨3200,by decide,xA,by omega,by omega⟩
        · by_cases Im:k < 177600
          · by_cases Io:k < 169600
            · by_cases Ip:k < 164800
              · by_cases Iq:k < 163200
                · exact ⟨3232,by decide,xB,by omega,by omega⟩
                · exact ⟨3264,by decide,xC,by omega,by omega⟩
              · by_cases Ir:k < 166400
                · exact ⟨3296,by decide,xD,by omega,by omega⟩
                · by_cases Iu:k < 168000
                  · exact ⟨3328,by decide,xE,by omega,by omega⟩
                  · exact ⟨3360,by decide,xF,by omega,by omega⟩
            · by_cases Iv:k < 172800
              · by_cases Iw:k < 171200
                · exact ⟨3392,by decide,xG,by omega,by omega⟩
                · exact ⟨3424,by decide,xH,by omega,by omega⟩
              · by_cases Ix:k < 174400
                · exact ⟨3456,by decide,xI,by omega,by omega⟩
                · by_cases Iy:k < 176000
                  · exact ⟨3488,by decide,xJ,by omega,by omega⟩
                  · exact ⟨3520,by decide,xK,by omega,by omega⟩
          · by_cases Iz:k < 185600
            · by_cases IA:k < 180800
              · by_cases IB:k < 179200
                · exact ⟨3552,by decide,xL,by omega,by omega⟩
                · exact ⟨3584,by decide,xM,by omega,by omega⟩
              · by_cases IE : k < 182400
                · exact ⟨3616,by decide,xN,by omega,by omega⟩
                · by_cases IG:k < 184000
                  · exact ⟨3648,by decide,xO,by omega,by omega⟩
                  · exact ⟨3680,by decide,xP,by omega,by omega⟩
            · by_cases IJ:k < 190400
              · by_cases IL:k < 187200
                · exact ⟨3712,by decide,xQ,by omega,by omega⟩
                · by_cases IP:k < 188800
                  · exact ⟨3744,by decide,xR,by omega,by omega⟩
                  · exact ⟨3776,by decide,xS,by omega,by omega⟩
              · by_cases IQ:k < 192000
                · exact ⟨3808,by decide,xT,by omega,by omega⟩
                · by_cases IS:k < 193600
                  · exact ⟨3840,by decide,xU,by omega,by omega⟩
                  · exact ⟨3872,by decide,xV,by omega,by omega⟩
      · by_cases IT:k < 227200
        · by_cases IU:k < 211200
          · by_cases IV:k < 203200
            · by_cases IW:k < 198400
              · by_cases IX:k < 196800
                · exact ⟨3904,by decide,xW,by omega,by omega⟩
                · exact ⟨3936,by decide,xX,by omega,by omega⟩
              · by_cases IY:k < 200000
                · exact ⟨3968,by decide,xY,by omega,by omega⟩
                · by_cases IZ:k < 201600
                  · exact ⟨4000,by decide,xZ,by omega,by omega⟩
                  · exact ⟨4032,by decide,x3,by omega,by omega⟩
            · by_cases I0:k < 206400
              · by_cases I1:k < 204800
                · exact ⟨4064,by decide,x4,by omega,by omega⟩
                · exact ⟨4096,by decide,x5,by omega,by omega⟩
              · by_cases I2:k < 208000
                · exact ⟨4128,by decide,x6,by omega,by omega⟩
                · by_cases I3:k < 209600
                  · exact ⟨4160,by decide,x7,by omega,by omega⟩
                  · exact ⟨4192,by decide,x8,by omega,by omega⟩
          · by_cases I4:k < 219200
            · by_cases I5:k < 214400
              · by_cases I6:k < 212800
                · exact ⟨4224,by decide,x9,by omega,by omega⟩
                · exact ⟨4256,by decide,ya,by omega,by omega⟩
              · by_cases I7:k < 216000
                · exact ⟨4288,by decide,yb,by omega,by omega⟩
                · by_cases I8:k < 217600
                  · exact ⟨4320,by decide,yc,by omega,by omega⟩
                  · exact ⟨4352,by decide,yd,by omega,by omega⟩
            · by_cases I9:k < 222400
              · by_cases Ja:k < 220800
                · exact ⟨4384,by decide,ye,by omega,by omega⟩
                · exact ⟨4416,by decide,yf,by omega,by omega⟩
              · by_cases Jb:k < 224000
                · exact ⟨4448,by decide,yg,by omega,by omega⟩
                · by_cases Jc:k < 225600
                  · exact ⟨4480,by decide,yh,by omega,by omega⟩
                  · exact ⟨4512,by decide,yi,by omega,by omega⟩
        · by_cases Jd:k < 243200
          · by_cases Je:k < 235200
            · by_cases Jf:k < 230400
              · by_cases Jg:k < 228800
                · exact ⟨4544,by decide,yj,by omega,by omega⟩
                · exact ⟨4576,by decide,yk,by omega,by omega⟩
              · by_cases Jh:k < 232000
                · exact ⟨4608,by decide,yl,by omega,by omega⟩
                · by_cases Ji:k < 233600
                  · exact ⟨4640,by decide,ym,by omega,by omega⟩
                  · exact ⟨4672,by decide,yo,by omega,by omega⟩
            · by_cases Jj:k < 238400
              · by_cases Jk:k < 236800
                · exact ⟨4704,by decide,yp,by omega,by omega⟩
                · exact ⟨4736,by decide,yr,by omega,by omega⟩
              · by_cases Jl:k < 240000
                · exact ⟨4768,by decide,yt,by omega,by omega⟩
                · by_cases Jm:k < 241600
                  · exact ⟨4800,by decide,yu,by omega,by omega⟩
                  · exact ⟨4832,by decide,yv,by omega,by omega⟩
          · by_cases Jn:k < 251200
            · by_cases Jo:k < 246400
              · by_cases Jp:k < 244800
                · exact ⟨4864,by decide,yw,by omega,by omega⟩
                · exact ⟨4896,by decide,yx,by omega,by omega⟩
              · by_cases Jq:k < 248000
                · exact ⟨4928,by decide,yy,by omega,by omega⟩
                · by_cases Jr:k < 249600
                  · exact ⟨4960,by decide,yA,by omega,by omega⟩
                  · exact ⟨4992,by decide,yB,by omega,by omega⟩
            · by_cases Js:k < 256000
              · by_cases Jt:k < 252800
                · exact ⟨5024,by decide,yC,by omega,by omega⟩
                · by_cases Ju:k < 254400
                  · exact ⟨5056,by decide,yD,by omega,by omega⟩
                  · exact ⟨5088,by decide,yE,by omega,by omega⟩
              · by_cases Jv:k < 257600
                · exact ⟨5120,by decide,yF,by omega,by omega⟩
                · by_cases Jw:k < 259200
                  · exact ⟨5152,by decide,yG,by omega,by omega⟩
                  · exact ⟨5184,by decide,yH,by omega,by omega⟩
  obtain ⟨b,hb,hv,h0,h1⟩:=pick
  exact v b hb hv k r hk h0 h1 hr
lemma ga:∃ A T,bR A T:=⟨AA,TT,pB kW⟩
end bw
lemma ju:bz.H2:=by
  obtain ⟨A,T,cert⟩:=bw.ga
  exact bw.dW A T cert
end

theorem OMA.solution:type_of% @OMA.S_oeis_a047802.main :=
  A47R_R1.main u5 (bP.main mP nq
    (bz.main jr ju))
