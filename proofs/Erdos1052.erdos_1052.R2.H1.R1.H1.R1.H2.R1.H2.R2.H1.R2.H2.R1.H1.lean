import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R2_H1_R2_H2_R1
import Mathlib

/-! A high ternary valuation of the binary exponent forces at least 257 simple
odd primes. Bound the repeated-prime gain by square weights, and pack the
better simple weights into a finite list after excluding competing suppliers. -/

open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2
  (sum_udiv_of_isUnitaryPerfect sum_udiv_eq_prod prod_primeFactors_pow_self)
open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R2 (three_valuation)

private def gain (p e : ℕ) : ℚ := 1 + 1 / (p : ℚ) ^ e
private def squareGain (p : ℕ) : ℚ := gain p 2
private def simpleGain (p : ℕ) : ℚ := gain p 1 / squareGain p

private theorem gain_mono {p a b : ℕ} (hp : 1 ≤ p) (hab : a ≤ b) :
    gain p b ≤ gain p a := by
  have hp1 : (1 : ℚ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℚ) < p := by linarith
  have pow_le := pow_le_pow_right₀ hp1 hab
  unfold gain
  linarith only [one_div_le_one_div_of_le (pow_pos hp0 a) pow_le]

private theorem gain_ge_one (p e : ℕ) : 1 ≤ gain p e := by
  unfold gain
  linarith only [show (0 : ℚ) ≤ 1 / (p : ℚ) ^ e by positivity]

private theorem simple_formula {p : ℕ} (hp : 0 < p) :
    simpleGain p = (p : ℚ) * (p + 1) / ((p : ℚ)^2 + 1) := by
  have h : (0 : ℚ) < p := by exact_mod_cast hp
  unfold simpleGain squareGain gain
  rw [pow_one]
  field_simp
  <;> ring

private theorem simple_ge_one {p : ℕ} (hp : 5 ≤ p) : 1 ≤ simpleGain p := by
  rw [simple_formula (by omega)]
  apply (le_div_iff₀ (by positivity)).mpr
  have : (5 : ℚ) ≤ p := by exact_mod_cast hp
  linarith

private theorem simple_decreasing {p q : ℕ} (hp : 5 ≤ p) (hpq : p ≤ q) :
    simpleGain q ≤ simpleGain p := by
  rw [simple_formula (by omega : 0 < q), simple_formula (by omega : 0 < p)]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have P : (5 : ℚ) ≤ p := by exact_mod_cast hp
  have Q : (p : ℚ) ≤ q := by exact_mod_cast hpq
  have h : (0 : ℚ) ≤ (p : ℚ) * q - p - q - 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr P) (sub_nonneg.mpr (P.trans Q))]
  have ident : (p : ℚ) * (p + 1) * ((q : ℚ)^2 + 1) -
      (q : ℚ) * (q + 1) * ((p : ℚ)^2 + 1) =
      ((q : ℚ)-p)*((p : ℚ)*q-p-q-1) := by ring
  exact sub_nonneg.mp (by rw [ident]; exact mul_nonneg (sub_nonneg.mpr Q) h)

private def candidates (B : ℕ) (C : ℕ → Prop) [DecidablePred C] : Finset ℕ :=
  (Finset.Icc 5 B).filter (fun p => p.Prime ∧ p % 3 = 1 ∧ C p)

private theorem simple_pack {B : ℕ} {C : ℕ → Prop} [DecidablePred C] {S : Finset ℕ}
    (hB : 5 ≤ B) (card : S.card ≤ (candidates B C).card)
    (qual : ∀ p ∈ S, p.Prime ∧ 5 ≤ p ∧ p % 3 = 1 ∧ C p) :
    (∏ p ∈ S, simpleGain p) ≤ ∏ p ∈ candidates B C, simpleGain p := by
  classical
  let E := candidates B C
  let I := S ∩ E
  have hs : I ⊆ S := Finset.inter_subset_left
  have he : I ⊆ E := Finset.inter_subset_right
  have tcard : (S \ I).card ≤ (E \ I).card := by
    rw [Finset.card_sdiff_of_subset hs, Finset.card_sdiff_of_subset he]
    exact Nat.sub_le_sub_right card _
  have hi (p : ℕ) (hp : p∈I) : 0 ≤ simpleGain p :=
    le_trans (by norm_num) (simple_ge_one (qual p (hs hp)).2.1)
  have left : (∏ p ∈ S \ I, simpleGain p) ≤ ∏ _p ∈ S \ I, simpleGain B := by
    apply Finset.prod_le_prod
    · intro p hp
      exact le_trans (by norm_num) (simple_ge_one (qual p (Finset.mem_sdiff.mp hp).1).2.1)
    · intro p hp
      obtain ⟨hpS,hpI⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨prime,lower,res,hC⟩ := qual p hpS
      have bigger : B ≤ p := by
        by_contra! h
        exact hpI (Finset.mem_inter.mpr ⟨hpS, Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨lower,h.le⟩,prime,res,hC⟩⟩)
      exact simple_decreasing hB bigger
  have right : (∏ _p ∈ E \ I, simpleGain B) ≤ ∏ p ∈ E \ I, simpleGain p := by
    apply Finset.prod_le_prod
    · exact fun _ _ => (by norm_num : (0 : ℚ) ≤ 1).trans (simple_ge_one hB)
    · intro p hp
      have hpE := (Finset.mem_sdiff.mp hp).1
      obtain ⟨low,high⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hpE).1
      exact simple_decreasing low high
  have midpoint : (∏ _p ∈ S \ I, simpleGain B) ≤ ∏ _p ∈ E \ I, simpleGain B := by
    simp only [Finset.prod_const]
    exact pow_le_pow_right₀ (simple_ge_one hB) tcard
  change (∏ p ∈ S, simpleGain p) ≤ ∏ p ∈ E, simpleGain p
  rw [← Finset.prod_sdiff (f := simpleGain) hs, ← Finset.prod_sdiff (f := simpleGain) he]
  exact mul_le_mul_of_nonneg_right (left.trans (midpoint.trans right)) (Finset.prod_nonneg hi)

private def lowSquares : Finset ℕ := (Finset.Icc 5 1023).filter Nat.Prime
private def squareCap : ℚ := (∏ p ∈ lowSquares, squareGain p) * (1023/1022)

private theorem product_deficit {ι : Type*} (F : Finset ι) (v : ι → ℚ)
    (range : ∀ i ∈ F, 0 ≤ v i ∧ v i ≤ 1) :
    1-∑ i ∈ F,v i ≤ ∏ i ∈ F,(1-v i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert p F hp ih =>
    have own := range p (mem_insert_self ..)
    have rest (x) (hx : x∈F) := range x (mem_insert_of_mem hx)
    have nn := Finset.sum_nonneg (fun x hx => (rest x hx).1)
    have lower := mul_le_mul_of_nonneg_left (ih rest) (sub_nonneg.mpr own.2)
    rw [sum_insert hp,prod_insert hp]
    nlinarith [mul_nonneg own.1 nn]

private def gap (i : ℕ) : ℚ := 1 / (1023 + (i : ℚ)) - 1 / (1023 + (i : ℚ) + 1)

private theorem gap_nonneg (i : ℕ) : 0 ≤ gap i := by
  unfold gap
  exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))

private theorem gap_sum (m : ℕ) :
    ∑ i ∈ Finset.range m, gap i = 1/1023 - 1/(1023 + (m : ℚ)) := by
  induction m with
  | zero => simp [gap]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    simp [gap, Nat.cast_succ, add_assoc]

private theorem square_tail {U : Finset ℕ} (lower : ∀ p ∈ U, 1024 ≤ p) :
    (∏ p ∈ U, squareGain p) ≤ (1023/1022 : ℚ) := by
  classical
  let idx : ℕ → ℕ := fun p => p - 1024
  let w : ℕ → ℚ := fun p => 1 / (p : ℚ)^2
  have inj : Set.InjOn idx (U : Set ℕ) := by
    intro p hp q hq eq
    have hp' := lower p hp
    have hq' := lower q hq
    dsimp [idx] at eq
    omega
  have bound_i (p : ℕ) (hp : p∈U) : w p ≤ gap (idx p) := by
    have hn : 1024 ≤ p := lower p hp
    have hi : (idx p : ℚ) + 1024 = p := by
      exact_mod_cast (show idx p + 1024 = p from Nat.sub_add_cancel hn)
    have hq : (1024 : ℚ) ≤ p := by exact_mod_cast hn
    have a : 1023 + (idx p : ℚ) = p - 1 := by linarith
    have b : 1023 + (idx p : ℚ) + 1 = p := by linarith
    dsimp [w,gap]
    rw [b,a]
    have h1 : (p : ℚ) - 1 ≠ 0 := by linarith
    have h2 : (p : ℚ) ≠ 0 := by linarith
    have sub_eq : 1/((p:ℚ)-1)-1/(p:ℚ) = 1/(((p:ℚ)-1)*p) := by
      field_simp
      ring
    rw [sub_eq]
    exact one_div_le_one_div_of_le (mul_pos (by linarith) (by linarith)) (by nlinarith)
  have sum_i := Finset.sum_le_sum bound_i
  rw [← Finset.sum_image inj] at sum_i
  have subset : U.image idx ⊆ Finset.range (U.sup id + 1) := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
    have bound : p ≤ U.sup id := Finset.le_sup (f := id) hp
    exact Finset.mem_range.mpr (by dsimp [idx]; omega)
  have sum_range := Finset.sum_le_sum_of_subset_of_nonneg subset (fun i _ _ => gap_nonneg i)
  rw [gap_sum] at sum_range
  have sum : ∑ p ∈ U, w p ≤ 1/1023 :=
    sum_i.trans (sum_range.trans (sub_le_self _ (by positivity)))
  have limits (p : ℕ) (hp : p∈U) : 0 ≤ w p ∧ w p < 1 := by
    have hq : (1024 : ℚ) ≤ p := by exact_mod_cast lower p hp
    refine ⟨by dsimp [w]; positivity, ?_⟩
    exact (div_lt_one (by positivity)).mpr (by nlinarith : (1 : ℚ) < (p : ℚ)^2)
  have hprod := product_deficit U w (fun p hp => ⟨(limits p hp).1,(limits p hp).2.le⟩)
  have lowerProd : (1022/1023 : ℚ) ≤ ∏ p ∈ U, (1-w p) := by
    exact le_trans (by linarith only [sum]) hprod
  calc
    ∏ p ∈ U, squareGain p ≤ ∏ p ∈ U, 1/(1-w p) := by
      apply Finset.prod_le_prod (fun p _ => (by norm_num : (0 : ℚ) ≤ 1).trans (gain_ge_one p 2))
      intro p hp
      have h := sub_pos.mpr (limits p hp).2
      apply (le_div_iff₀ h).mpr
      change (1+w p)*(1-w p) ≤ 1
      nlinarith [sq_nonneg (w p)]
    _ = 1 / (∏ p ∈ U, (1-w p)) := by rw [Finset.prod_div_distrib,Finset.prod_const_one]
    _ ≤ 1023/1022 := by
      have h := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 1022/1023) lowerProd
      norm_num at h ⊢
      exact h

private theorem square_pack {T : Finset ℕ} (qual : ∀ p ∈ T, p.Prime ∧ 5 ≤ p) :
    (∏ p ∈ T, squareGain p) ≤ squareCap := by
  classical
  let small := T.filter (· < 1024)
  let big := T.filter (fun p => ¬ p < 1024)
  have split := Finset.prod_filter_mul_prod_filter_not T (fun p => p<1024) squareGain
  have sub : small ⊆ lowSquares := by
    intro p hp
    obtain ⟨ht,high⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(qual p ht).2,by omega⟩,(qual p ht).1⟩
  have sm : (∏ p ∈ small, squareGain p) ≤ ∏ p ∈ lowSquares, squareGain p :=
    Finset.prod_le_prod_of_subset_of_one_le sub
      (fun p _ => (by norm_num : (0 : ℚ) ≤ 1).trans (gain_ge_one p 2))
      (fun p _ _ => gain_ge_one p 2)
  have bg := square_tail (U := big) (fun p hp => Nat.le_of_not_gt (Finset.mem_filter.mp hp).2)
  refine split.symm ▸ mul_le_mul sm bg ?_ ?_
  · apply Finset.prod_nonneg
    intro p _
    exact (by norm_num : (0 : ℚ) ≤ 1).trans (gain_ge_one p 2)
  · apply Finset.prod_nonneg
    intro p _
    exact (by norm_num : (0 : ℚ) ≤ 1).trans (gain_ge_one p 2)

private theorem total_balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n :=
  (sum_udiv_eq_prod hn.2.ne').symm.trans (sum_udiv_of_isUnitaryPerfect hn).2

private theorem normalized {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏ p ∈ n.primeFactors, gain p (n.factorization p)) = 2 := by
  have hratio (p : ℕ) (hp : p ∈ n.primeFactors) :
      gain p (n.factorization p) =
      ((1+p^n.factorization p : ℕ) : ℚ) / ((p^n.factorization p : ℕ) : ℚ) := by
    have pos : (0 : ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    unfold gain
    push_cast
    field_simp <;> ring
  have hsum : (∏ p ∈ n.primeFactors, ((1+p^n.factorization p : ℕ) : ℚ)) = 2 * (n:ℚ) :=
    by exact_mod_cast total_balance hn
  have hnprod : (∏ p ∈ n.primeFactors, ((p^n.factorization p : ℕ) : ℚ)) = (n:ℚ) :=
    by exact_mod_cast prod_primeFactors_pow_self hn.2.ne'
  have pos : (0:ℚ) < n := by exact_mod_cast hn.2
  rw [Finset.prod_congr rfl hratio, Finset.prod_div_distrib, hsum, hnprod]
  field_simp

private theorem lose_simple {n q a b : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (qp : q.Prime) (q2 : q ≠ 2) (qe : n.factorization q = 1)
    (ha : a∈n.primeFactors) (hb : b∈n.primeFactors) (different : a ≠ b)
    (da : q ∣ 1+a^n.factorization a) (db : q ∣ 1+b^n.factorization b) : False := by
  have sub : ({a,b} : Finset ℕ) ⊆ n.primeFactors := by
    exact Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
  have hd := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1+p^n.factorization p) sub
  rw [Finset.prod_pair different, total_balance hn] at hd
  have sqPair : q^2 ∣ (1+a^n.factorization a)*(1+b^n.factorization b) := by
    rw [pow_two]
    exact Nat.mul_dvd_mul da db
  have sq : q^2 ∣ 2*n := sqPair.trans hd
  have cop := ((Nat.coprime_primes qp Nat.prime_two).mpr q2).pow_left 2
  have := (qp.pow_dvd_iff_le_factorization hn.2.ne').mp (cop.dvd_of_dvd_mul_left sq)
  omega

private def firstCase (p : ℕ) : Prop := p ≠ 19
private def secondCase (p : ℕ) : Prop := p ≠ 7 ∧ ¬19 ∣ p+1
private def thirdCase (p : ℕ) : Prop := p ≠ 13 ∧ ¬19 ∣ p+1
private def fourthCase (p : ℕ) : Prop := ¬19 ∣ p+1 ∧ (p=13 ∨ ¬7 ∣ p+1)
private instance : DecidablePred firstCase := fun p => by unfold firstCase; infer_instance
private instance : DecidablePred secondCase := fun p => by unfold secondCase; infer_instance
private instance : DecidablePred thirdCase := fun p => by unfold thirdCase; infer_instance
private instance : DecidablePred fourthCase := fun p => by unfold fourthCase; infer_instance

private def seedCap : ℚ := gain 2 20 * gain 3 10

private def seedNum : ℕ := (2^20+1)*(3^10+1)
private def seedDen : ℕ := 2^20*3^10
private def squareNum : ℕ := (∏ p ∈ lowSquares, (p*p+1))*1023
private def squareDen : ℕ := (∏ p ∈ lowSquares, (p*p))*1022
private def switchNum (T : Finset ℕ) : ℕ := ∏ p ∈ T, p*(p+1)
private def switchDen (T : Finset ℕ) : ℕ := ∏ p ∈ T, (p*p+1)

private theorem cap_of_integer {B : ℕ} {C : ℕ → Prop} [DecidablePred C]
    (card : 256 ≤ (candidates B C).card)
    (test : seedNum * (squareNum * switchNum (candidates B C)) <
      2 * (seedDen * (squareDen * switchDen (candidates B C)))) :
    256 ≤ (candidates B C).card ∧
      seedCap * (squareCap * ∏ p ∈ candidates B C, simpleGain p) < 2 := by
  have lowPos (p : ℕ) (hp : p∈lowSquares) : 0 < p :=
    lt_of_lt_of_le (by decide : 0 < 5) (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
  have seed : seedCap = (seedNum : ℚ) / (seedDen : ℚ) := by
    norm_num [seedCap, seedNum, seedDen, gain]
  have squares : squareCap = (squareNum : ℚ) / (squareDen : ℚ) := by
    have lift (p : ℕ) (hp : p∈lowSquares) :
        squareGain p = ((p*p+1 : ℕ) : ℚ)/((p*p : ℕ) : ℚ) := by
      have pos : (0:ℚ) < p := by exact_mod_cast lowPos p hp
      unfold squareGain gain
      push_cast
      field_simp
      <;> ring
    unfold squareCap squareNum squareDen
    rw [Finset.prod_congr rfl lift, Finset.prod_div_distrib]
    push_cast
    rw [div_mul_div_comm]
  let E := candidates B C
  have switches : (∏ p ∈ E,simpleGain p) = (switchNum E : ℚ)/(switchDen E : ℚ) := by
    have lift (p : ℕ) (hp : p∈E) :
        simpleGain p = ((p*(p+1):ℕ):ℚ)/((p*p+1:ℕ):ℚ) := by
      have positive : 0<p :=
        lt_of_lt_of_le (by decide : 0<5) (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
      rw [simple_formula positive,pow_two]
      push_cast
      rfl
    rw [Finset.prod_congr rfl lift, Finset.prod_div_distrib, switchNum, switchDen]
    push_cast <;> rfl
  have hS : 0<squareDen := by
    unfold squareDen
    exact Nat.mul_pos (Finset.prod_pos (fun p hp => Nat.mul_pos (lowPos p hp) (lowPos p hp))) (by decide)
  have hW : 0<switchDen E := by
    unfold switchDen
    apply Finset.prod_pos
    intro p _
    omega
  refine ⟨card,?_⟩
  change seedCap * (squareCap * ∏ p ∈ E,simpleGain p) < 2
  rw [seed,squares,switches, div_mul_div_comm, div_mul_div_comm]
  apply (div_lt_iff₀ (mul_pos (by norm_num [seedDen]) (mul_pos (by exact_mod_cast hS)
    (by exact_mod_cast hW)))).mpr
  exact_mod_cast test


private def smallFactorial : ℕ :=
  850478588567862317521167644239926010288584608120796235886430763388588680378079017697280000000000000000

private theorem smallFactorial_eq : smallFactorial = (71 : ℕ).factorial := by decide +kernel

private def primeProxy (p : ℕ) : Prop :=
  if p ≤ 71 then p.Prime else p.Coprime smallFactorial

private instance (p : ℕ) : Decidable (primeProxy p) := by
  unfold primeProxy
  split <;> infer_instance

private theorem primeProxy_exact {p : ℕ} (positive : 2 ≤ p) (upper : p < 5000) :
    primeProxy p ↔ p.Prime := by
  unfold primeProxy
  by_cases h : p ≤ 71
  · rw [if_pos h]
  rw [if_neg h, smallFactorial_eq]
  constructor
  · intro cop
    by_contra np
    have sq : p.minFac^2 ≤ p := Nat.minFac_sq_le_self (by omega) np
    have small : p.minFac ≤ 71 := by
      by_contra! big
      have l := Nat.pow_le_pow_left (by omega : 72 ≤ p.minFac) 2
      norm_num at l
      omega
    have prime := Nat.minFac_prime (by omega : p ≠ 1)
    have dv := Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial prime.pos small)
    rw [cop.gcd_eq_one] at dv
    exact prime.not_dvd_one dv
  · intro pp
    exact pp.coprime_iff_not_dvd.mpr (fun d => h (pp.dvd_factorial.mp d))

private def phaseQual (C : ℕ → Prop) (p : ℕ) : Prop :=
  p % 3 = 1 ∧ C p ∧ primeProxy p

private instance (C : ℕ → Prop) [DecidablePred C] : DecidablePred (phaseQual C) :=
  fun p => by unfold phaseQual; infer_instance

private def denseSegment (C : ℕ → Prop) [DecidablePred C] (l u : ℕ) : Finset ℕ :=
  (Finset.Ico l u).filter C

private theorem candidates_eq (C : ℕ → Prop) [DecidablePred C] (B : ℕ) (large : B < 5000) :
    candidates B C = denseSegment (phaseQual C) 5 (B+1) := by
  ext p
  simp only [candidates,denseSegment,phaseQual,Finset.mem_filter,Finset.mem_Icc,Finset.mem_Ico,Nat.lt_succ_iff]
  by_cases pos : 5 ≤ p ∧ p ≤ B
  · rw [primeProxy_exact (by omega) (by omega)]
    tauto
  · simp [pos]

private theorem lowSquares_eq : lowSquares = denseSegment primeProxy 5 1024 := by
  ext p
  simp only [lowSquares,denseSegment,Finset.mem_filter,Finset.mem_Icc,Finset.mem_Ico]
  constructor
  · rintro ⟨⟨lo,hi⟩,pr⟩
    exact ⟨⟨lo,by omega⟩,(primeProxy_exact (by omega) (by omega)).mpr pr⟩
  · rintro ⟨⟨lo,hi⟩,pr⟩
    exact ⟨⟨lo,by omega⟩,(primeProxy_exact (by omega) (by omega)).mp pr⟩

private def moment (C : ℕ → Prop) [DecidablePred C] (f g : ℕ → ℕ) (l u : ℕ) : ℕ × ℕ × ℕ :=
  ((denseSegment C l u).card, (∏ p ∈ denseSegment C l u, f p),
    (∏ p ∈ denseSegment C l u, g p))

private def combine (a b : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (a.1+b.1,a.2.1*b.2.1,a.2.2*b.2.2)

private theorem moment_split (C : ℕ → Prop) [DecidablePred C] (f g : ℕ → ℕ)
    {l m u : ℕ} (hlm : l ≤ m) (hmu : m ≤ u) :
    moment C f g l u = combine (moment C f g l m) (moment C f g m u) := by
  have split : denseSegment C l u = denseSegment C l m ∪ denseSegment C m u := by
    ext p
    simp only [denseSegment,Finset.mem_union,Finset.mem_filter,Finset.mem_Ico]
    constructor
    · rintro ⟨⟨lo,hi⟩,c⟩
      by_cases mid : p < m
      · exact Or.inl ⟨⟨lo,mid⟩,c⟩
      · exact Or.inr ⟨⟨by omega,hi⟩,c⟩
    · rintro (⟨⟨lo,hi⟩,c⟩ | ⟨⟨lo,hi⟩,c⟩) <;> exact ⟨⟨by omega,by omega⟩,c⟩
  have disj : Disjoint (denseSegment C l m) (denseSegment C m u) := by
    apply Finset.disjoint_left.mpr
    intro p lp rp
    have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp lp).1
    have h2 := Finset.mem_Ico.mp (Finset.mem_filter.mp rp).1
    omega
  simp only [moment,combine,split,Finset.card_union_of_disjoint disj,Finset.prod_union disj]

private def numeratorSquare (p : ℕ) : ℕ := p*p+1
private def denominatorSquare (p : ℕ) : ℕ := p*p
private def numeratorSwitch (p : ℕ) : ℕ := p*(p+1)
private def denominatorSwitch (p : ℕ) : ℕ := p*p+1


set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_square_5_68 : moment primeProxy numeratorSquare denominatorSquare 5 68 =
    (17, 1871931976982322584339197977492640620800000000000, 1715367155560349285308510866522129915459241645225) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_square_68_132 : moment primeProxy numeratorSquare denominatorSquare 68 132 =
    (13, 4485247349198584820205495639095572972393385600000000, 4478586176199149813962135882212177489227928972005449) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_square_5_132 : moment primeProxy numeratorSquare denominatorSquare 5 132 =
    (30, 8396077937640028666356169176881384235088996474111009024207839463352509943797780480000000000000000000, 7682419629998636892820778423868515983847381373139934889277165604611475000170820282030060366424831025) := by
  rw [moment_split primeProxy numeratorSquare denominatorSquare (m := 68) (by decide) (by decide), moment_square_5_68, moment_square_68_132]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_square_132_195 : moment primeProxy numeratorSquare denominatorSquare 132 195 =
    (12, 143199017198884637829169545707333500072141768000000000, 143133533465491496140832994598371054132786902668324441) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_square_195_259 : moment primeProxy numeratorSquare denominatorSquare 195 259 =
    (11, 6892634392037893340202164671853746768572754592000000, 6891144228946892047013231242517161535408425805109049) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_square_132_259 : moment primeProxy numeratorSquare denominatorSquare 132 259 =
    (23, 987018470851058047817131197065211985294142642861303477238966155228226279509557352896998656000000000000000, 986353823109498565313361646974025996999649827940666050721894817849197988526071818483470271765678116966609) := by
  rw [moment_split primeProxy numeratorSquare denominatorSquare (m := 195) (by decide) (by decide), moment_square_132_195, moment_square_195_259]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_square_5_259 : moment primeProxy numeratorSquare denominatorSquare 5 259 =
    (53, 8287084007155766203951414377676332075529717218360372083468532779555953604364083737980904652636709289853026723051781553318080096615415332728430440215462438679333586343034880000000000000000000000000000000000, 7577583972780614911642673411940519503570783064219376254939019593586112714966669270535863376126968516884121800295420678080962521899080502181446051801557895444171658349991023325807505509186670569888392244225) := by
  rw [moment_split primeProxy numeratorSquare denominatorSquare (m := 132) (by decide) (by decide), moment_square_5_132, moment_square_132_259]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_square_259_322 : moment primeProxy numeratorSquare denominatorSquare 259 322 =
    (11, 1374349995166269260354781538759039736100524660000000000, 1374167449374556049365077497232699908149321474119831169) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_square_322_386 : moment primeProxy numeratorSquare denominatorSquare 322 386 =
    (10, 1157240984489942644673281763533574509302872656000000, 1157150002758212372426356473047184167158202169757081) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_square_259_386 : moment primeProxy numeratorSquare denominatorSquare 259 386 =
    (21, 1590454141439961353800393546510596698267684734821548705256844311754819908984196926767696960000000000000000, 1590117867834013193173268770380598916103773694774996531395849153587583969819616341135532330797721462257689) := by
  rw [moment_split primeProxy numeratorSquare denominatorSquare (m := 322) (by decide) (by decide), moment_square_259_322, moment_square_322_386]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_square_386_450 : moment primeProxy numeratorSquare denominatorSquare 386 450 =
    (11, 5301447250476263576759466632087046599813446894652576000000, 5301116187480077547699130905569741374691930679023215690969) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_square_450_514 : moment primeProxy numeratorSquare denominatorSquare 450 514 =
    (10, 444337898060744053537427064396976952494104805072000000, 444318661006713428624495536317425360526844384417958569) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_square_386_514 : moment primeProxy numeratorSquare denominatorSquare 386 514 =
    (21, 2355633927956533852200038717730227557590678254212256189484884132997543637306912288875086783642665472000000000000, 2355384846262161685324646873458715845194023909041303010789052753744329215415771346474503528699438716071749463361) := by
  rw [moment_split primeProxy numeratorSquare denominatorSquare (m := 450) (by decide) (by decide), moment_square_386_450, moment_square_450_514]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_square_259_514 : moment primeProxy numeratorSquare denominatorSquare 259 514 =
    (42, 3746527736434952825240128891656419170520758424067651416742094775149193556659240248283472639192934511436921223616159551631906339490773561270182109175254603970846010050200959527391081151365120000000000000000000000000000, 3745339529666933498660586907297202905101755046935213088178825515904122866281497433078715164617438939143157349973259672072189692438863705895484247518285090171737454161912727305222650459012585017754503245865401246032729) := by
  rw [moment_split primeProxy numeratorSquare denominatorSquare (m := 386) (by decide) (by decide), moment_square_259_386, moment_square_386_514]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_square_5_514 : moment primeProxy numeratorSquare denominatorSquare 5 514 =
    (95, 31047790086975591157350095785543702210857633895101051758564039093524065047355130692256403738021394269004748983414048972632373474090567715778381324549225080792383000138526549281268925578608591185859714607881050786519484460723987278714863426656285355847491754454477861104681400383527801405767991664833192023362463811327506677193499014704293699892000749115775385600000000000000000000000000000000000000000000000000000000000000, 28380624792625841663863112103954935962619205110995516688159080286969740310641769522332165845645649538372351949039877618815784939468442176312594312745493790073466059640711121849295880942750763752817737531944856378219548432064541119525479419149124776011323917536877778872991259984140293045421333747686748796620214037174198184474375670275154233621582764411322225460663542860821114011637135730394018508710280295928494111240025) := by
  rw [moment_split primeProxy numeratorSquare denominatorSquare (m := 259) (by decide) (by decide), moment_square_5_259, moment_square_259_514]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_square_514_577 : moment primeProxy numeratorSquare denominatorSquare 514 577 =
    (8, 67496849638751732498741247898803287044000000, 67495052042811085849355191740531843862110961) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_square_577_641 : moment primeProxy numeratorSquare denominatorSquare 577 641 =
    (10, 42039775893158398305462686451527778388545631944400000000, 42038622814681103269665574775429175430715781034559239561) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_square_514_641 : moment primeProxy numeratorSquare denominatorSquare 514 641 =
    (18, 2837552432307332229119414980853119408236456841465465973686818284452690057014929048353600000000000000, 2837399034685006518911422493320276299375169523941928919344674397644455959866482421355281152362928121) := by
  rw [moment_split primeProxy numeratorSquare denominatorSquare (m := 577) (by decide) (by decide), moment_square_514_577, moment_square_577_641]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_square_641_705 : moment primeProxy numeratorSquare denominatorSquare 641 705 =
    (11, 130736986108118965622749902337473364771117750960214385440000000, 130733738568448298835721288007851935598364923801203088421533441) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_square_705_769 : moment primeProxy numeratorSquare denominatorSquare 705 769 =
    (9, 4164296719213289717364321442214812827937878536000000, 4164227741034469762063353976966382973602190358785361) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_square_641_769 : moment primeProxy numeratorSquare denominatorSquare 641 769 =
    (20, 544427602329873242620555122971247670262782016968170481817565163093547219336820112496612500942606915840000000000000, 544405060835880394198075725098714452844808302668316820972499730467628043003326772741851463501205629470585802757201) := by
  rw [moment_split primeProxy numeratorSquare denominatorSquare (m := 705) (by decide) (by decide), moment_square_641_705, moment_square_705_769]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_square_514_769 : moment primeProxy numeratorSquare denominatorSquare 514 769 =
    (38, 1544841867206380834467860591027287420585937091058351257448999561588229788960356496845765266793104023810289586091461487952298163516431407968522595910806514486709416662978207105013125761024000000000000000000000000000, 1544694394093359278638106883271248008869355943263806963300195870030962330921057068254479100236820648614304462519467288935035192228554270522658992615089917706789556537672787078764408408834512120426077739499578149321) := by
  rw [moment_split primeProxy numeratorSquare denominatorSquare (m := 641) (by decide) (by decide), moment_square_514_641, moment_square_641_769]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_square_769_832 : moment primeProxy numeratorSquare denominatorSquare 769 832 =
    (10, 12841900891304943813616182168240444236738392240037660800000, 12841702113920882685680612848993494206678919579345669676729) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_square_832_896 : moment primeProxy numeratorSquare denominatorSquare 832 896 =
    (9, 75703578209086210061270499376744324772222681480000000, 75702670027930936050887955005320644416004138471835441) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_square_769_896 : moment primeProxy numeratorSquare denominatorSquare 769 896 =
    (19, 972177848478237723125112445644465465971264349139969217205888541850901147209106637503205439162681984000000000000, 972151137727135748591270002627304520314756852356741671908010900704659783497147488002781176500484847961755152489) := by
  rw [moment_split primeProxy numeratorSquare denominatorSquare (m := 832) (by decide) (by decide), moment_square_769_832, moment_square_832_896]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_square_896_960 : moment primeProxy numeratorSquare denominatorSquare 896 960 =
    (8, 315109852899816800627871855099718634498912800000, 315106938868960078584797854718208405598857282361) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_square_960_1024 : moment primeProxy numeratorSquare denominatorSquare 960 1024 =
    (10, 897698842796990156379894962082708141708479708321234435200000, 897689761797880435757303320196776553328326444125196853434089) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_square_896_1024 : moment primeProxy numeratorSquare denominatorSquare 896 1024 =
    (18, 282873750302095334875256127170501344108292618910458420872128865775409534011987622093635888322050560000000000, 282868272894136044958244210956680092500062121379152261560626420869127159747794993749987935009731968775804129) := by
  rw [moment_split primeProxy numeratorSquare denominatorSquare (m := 960) (by decide) (by decide), moment_square_896_960, moment_square_960_1024]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_square_769_1024 : moment primeProxy numeratorSquare denominatorSquare 769 1024 =
    (37, 275003593959661290826201511950014304364942406293634707972030917357452486305050383287371538495546322712563984978498955277236213241926839999512086517810580197157770649303657980454065510829456049111040000000000000000000000, 274990713320944270102437489526975854100708832759937296223384895842282576076742733330007020105468838473144351307019612985504512259249007111160940471254801666678321903929552936868796131092064105237802133524949739990827081) := by
  rw [moment_split primeProxy numeratorSquare denominatorSquare (m := 896) (by decide) (by decide), moment_square_769_896, moment_square_896_1024]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_square_514_1024 : moment primeProxy numeratorSquare denominatorSquare 514 1024 =
    (75, 424837065581108542410634719801906226136939858974757722814759936522359888425009683640477052146871644180900307980985463243469253508012812121573653153774626194312370737861882117748161130229752113614128042537902121373506764844203013788867085166159976493004465345158966570648006416760112260872106364660770270610979062252560601021184822993220458514217879650800941578516186059742718680104960000000000000000000000000000000000000000000000000, 424776613294596671441478802148518873922744358709454669439953936594531180104638433347668984507079028737368893776767107292774917725536626605436470139081572895677119227914940571503766897326038193980959470226030032644493305128056686336733107304763128046448723025280045196894059988861293005705608353811038183734867545462684033635230723228486283530011826312241002752865505669919534397646211811089344749972593698630924696607395642108562001) := by
  rw [moment_split primeProxy numeratorSquare denominatorSquare (m := 769) (by decide) (by decide), moment_square_514_769, moment_square_769_1024]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_square_5_1024 : moment primeProxy numeratorSquare denominatorSquare 5 1024 =
    (170, 13190252033328940916442307420868686235288243208490633067737029314344569566996706771011504935893707443459314162481679158664818703824154775841743510523376171941437475553110488707973119692826703160086886060585741687005361962238317604584499924532758773507688154800003565816887839798765269810563670324140591272445322318777294602650867638489154394070511248216481447058035828412300638942296452819612498760422812134430763706242054914296038096889745681996572943717094537191707660857712002161706597736247042843825334498127243791238880286229394281393743198981442164430658785236516001654856932735393583553731145217772785186130027825299035126354797275455863224375410489549720833493184341936070278793404562085062667413598138046607913505013610596514792472576000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 12055425682596269995587139795579468875786894186691063911145292345557065969882940581238129646944808390852621965125191157286531155569167663190698502920476213720285231948569703665196790866420252629030025778699702590610900853178791362874914681272389041004493392582194422783197902475119964704682616887191139174912252904797488034147608499397276148594955324635380651766647448453035804603096273062947737605803754080307863826498888284282770219527427503181267440344748422156015518800119800733900920590686507048944314776412672788335654542980564273147133707378945182940621317935313353525784827802848193753419117209942102066721387690919875097474910695461506785568096397016840808086508208311637850749418464238282086208333001582479498031716739895734619948002691546676877485646898668472554909027437160061602697976653018868307017242493925316414581144123874603983705290025) := by
  rw [moment_split primeProxy numeratorSquare denominatorSquare (m := 514) (by decide) (by decide), moment_square_5_514, moment_square_514_1024]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_5_63 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 5 63 =
    (6, 101718293237456896, 77136985393000000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_63_121 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 63 121 =
    (6, 189907855933130810675200, 177211486969649989480000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_5_121 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 5 121 =
    (12, 19317102977902918203483947298496656179200, 13669559881849701072841363665640000000000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 63) (by decide) (by decide), moment_first_5_63, moment_first_63_121]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_121_179 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 121 179 =
    (5, 4814655897056960675840, 4654444590209481860000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_179_237 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 179 237 =
    (6, 5777322214723041538855936000, 5611593108864375358839880000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_121_237 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 121 237 =
    (11, 27815818470314472344724756940328219734955786240000, 26118849188010599894689679980157145504576800000000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 179) (by decide) (by decide), moment_first_121_179, moment_first_179_237]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_5_237 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 5 237 =
    (23, 537321029805718688698118714956189819089709948865528703507787151627814756994890334208000000, 357033173020512336699627261374488836317890499545443226271299183844901152000000000000000000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 121) (by decide) (by decide), moment_first_5_121, moment_first_121_237]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_237_295 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 237 295 =
    (4, 26607247168210517248, 26213773921105190800) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_295_353 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 295 353 =
    (5, 14209186925042985180905600, 13994341372206234287300000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_237_353 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 237 353 =
    (9, 378067348573923874660694124797329829059788800, 366844500905783214558456233052968516840000000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 295) (by decide) (by decide), moment_first_237_295, moment_first_295_353]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_353_411 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 353 411 =
    (5, 71894864094183698074073600, 70969306710128512469348000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_411_470 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 411 470 =
    (5, 289981317726485536764462080, 286730922893362611231620000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_353_470 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 353 470 =
    (10, 20848167427797979739521321807493712731247898329088000, 20349094810097260278682787644218752805778383760000000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 411) (by decide) (by decide), moment_first_353_411, moment_first_411_470]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_237_470 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 237 470 =
    (19, 7882011382052824709615250479030487660723011329102129160165014756154749701999155109570176614400000, 7464953529494592908747942793454065052500431859573403464082326404074645649499542518400000000000000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 353) (by decide) (by decide), moment_first_237_353, moment_first_353_470]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_5_470 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 5 470 =
    (42, 4235170472745019780378340910519364856799454606105603564099219712251689507656562559376785779713913313136762183998117010902460150999635454820018774102483103140345957530001945395200000000000, 2665236045086127232797641466824970128815654882850912434407676287527679493566526014221492944518630021205576191825143335244515875726676205769634164469141196800000000000000000000000000000000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 237) (by decide) (by decide), moment_first_5_237, moment_first_237_470]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_470_528 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 470 528 =
    (3, 16249960476944000, 16153534161120200) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_528_586 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 528 586 =
    (4, 9574149949422023927104, 9506017237765321733200) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_470_586 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 470 586 =
    (7, 155579558278443285411620695728690176000, 153555774186439607190381319517530640000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 528) (by decide) (by decide), moment_first_470_528, moment_first_528_586]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_586_644 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 586 644 =
    (6, 3185060569336139570964186628833280, 3154394806309965232724472123400000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_644_702 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 644 702 =
    (3, 94911437582094608, 94491339285683720) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_586_702 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 586 702 =
    (9, 302298677421737726276751412272438635972909618954240, 298062989884033506498892329763632163849211048000000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 644) (by decide) (by decide), moment_first_586_644, moment_first_644_702]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_470_702 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 470 702 =
    (16, 47031494701431571962958345228349828381084775900323738736709778400828883464658081546240000, 45769293167967682084341249679465891790057985464796823347278654909079369166510720000000000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 586) (by decide) (by decide), moment_first_470_586, moment_first_586_702]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_702_760 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 702 760 =
    (6, 25402088776422160272519900302233600, 25196172225262076203681709538280000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_760_818 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 760 818 =
    (3, 241821493061492960, 240905074733340680) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_702_818 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 702 818 =
    (9, 6142771034794999624431026008048935715254038675456000, 6069885752920883210312385450185612609084741230400000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 760) (by decide) (by decide), moment_first_702_760, moment_first_760_818]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_818_876 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 818 876 =
    (4, 251106634146131073923200, 249916874051164075397200) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_876_935 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 876 935 =
    (4, 418507795706306861052160, 416647091607610342210000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_818_935 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 818 935 =
    (8, 105090083943727362081707407498316543891034112000, 104127138717082974544229322446150933675812000000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 876) (by decide) (by decide), moment_first_818_876, moment_first_876_935]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_702_935 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 702 935 =
    (17, 645544323693703503055430453425154875758352606161048662954431458306637509720000074206593155072000000, 632039835791238439970226712675819222574788937201590893296060894546598593377305103599084800000000000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 818) (by decide) (by decide), moment_first_702_818, moment_first_818_935]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_470_935 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 470 935 =
    (33, 30360914439339643881969723709699281766348807695171594578244427838931592955884788894639060461361529830853264875808051988144777113948377270351075664090294709101558094100381858529280000000000, 28928016538163345194682203957818977912331181313657245654961171750271050930032909924814129870979448022738873934704612769685990161199974351337432810437143421449401389056000000000000000000000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 702) (by decide) (by decide), moment_first_470_702, moment_first_702_935]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_5_935 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 5 935 =
    (75, 128583648359029176755596047896720420306777902005455209757875856762662849172962627203999445971195640203689835591385932711357604168527040982131779470227101483863661190222522089308412692042687025612707404587655463066319464701523697638479523825538244867324454307154348742763213133887592108588076065140071071884942687977489852841238197201583172664149940371456000000000000000000000, 77099992390360555725400969137736884001970686018983740428442934572688131839431042711051385122249659344822290026042720074315746887320270858286788222829456009992063340264720165618929861666509948193428962117972666030812521013886085957603941146027134001183040807959498719696448073850537453518125964321314758572267489314262220800000000000000000000000000000000000000000000000000000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 470) (by decide) (by decide), moment_first_5_470, moment_first_470_935]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_935_993 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 935 993 =
    (3, 808778480522388992, 806270630327918600) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_993_1051 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 993 1051 =
    (5, 1221193895374739753100867833600, 1215228540880481020109557671200) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_935_1051 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 935 1051 =
    (8, 987675343124399295949858935024592149919527731200, 979803081648182228592345836020654854159164320000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 993) (by decide) (by decide), moment_first_935_993, moment_first_993_1051]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_1051_1109 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 1051 1109 =
    (5, 2022789798134342208304569098240, 2013393546465547460653527140000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_1109_1167 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 1109 1167 =
    (4, 2675768554865493247806880, 2666328882070820387434000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_1051_1167 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 1051 1167 =
    (9, 5412517334950591660474198659984038659768390299267891200, 5368369363916087523300063361049255142893433958760000000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 1109) (by decide) (by decide), moment_first_1051_1109, moment_first_1109_1167]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_935_1167 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 935 1167 =
    (17, 5345809915964084852096054118124058146785015886906412702482285264039622271687539220668081816144445440000, 5259944846190674399005065023483458547790714489539411218934187907096013920661966069550943443200000000000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 1051) (by decide) (by decide), moment_first_935_1051, moment_first_1051_1167]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_1167_1225 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 1167 1225 =
    (3, 2917504062335397968, 2910196537445979080) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_1225_1283 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 1225 1283 =
    (4, 5936248468988412467200000, 5917286335132827474673360) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_1167_1283 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 1167 1283 =
    (7, 17319029023305980078029266323444746649600000, 17220466203579961867651977553107868393308800) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 1225) (by decide) (by decide), moment_first_1167_1225, moment_first_1225_1283]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_1283_1341 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 1283 1341 =
    (5, 14683470067346140976844336539648, 14627497047624509349703377092000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_1341_1400 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 1341 1400 =
    (2, 3738070361200, 3732701280724) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_1283_1400 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 1283 1400 =
    (7, 54887844258313977526738629924936357480857600, 54600076963454534871489908060816322774608000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 1341) (by decide) (by decide), moment_first_1283_1341, moment_first_1341_1400]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_1167_1400 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 1167 1400 =
    (14, 950604167736438272701173218600599516848285114466980845221380789321444113734696960000000, 940238780062033646491243717408685027730337458567011115444737180989270346637742950400000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 1283) (by decide) (by decide), moment_first_1167_1283, moment_first_1283_1400]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_935_1400 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 935 1400 =
    (31, 5081749186042237903445482336288771370913944341641650743718501065716978847483128100348493429921382866325711497695981740611703625859513701029746853699699031582241383690297705653862400000000000, 4945604125375900903449787155277262258858538250420027586722785646258146274492799888255648494736264558600574354559928527953998211636488785472034357775613822941005621769902817280000000000000000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 1167) (by decide) (by decide), moment_first_935_1167, moment_first_1167_1400]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_1400_1458 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 1400 1458 =
    (4, 18329485278423689306759680, 18278619352238416837306000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_1458_1516 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 1458 1516 =
    (4, 22520843287899352026265600, 22459931370608559359464720) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_1400_1516 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 1400 1516 =
    (8, 412795465503238128991468253404646345582987051008000, 410536536200752322928242861840277983719486844320000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 1458) (by decide) (by decide), moment_first_1400_1458, moment_first_1458_1516]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_1516_1574 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 1516 1574 =
    (4, 32964413164939782076364800, 32879392718915700852346000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_1574_1633 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 1574 1633 =
    (5, 114862601002426843548211942697600, 114505977262377863861683719418400) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_1516_1633 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 1516 1633 =
    (9, 3786378236643624851074368489436330249329131284913684480000, 3764886995072953533396110149081362688133300391395566400000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 1574) (by decide) (by decide), moment_first_1516_1574, moment_first_1574_1633]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_1400_1633 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 1400 1633 =
    (17, 1562999766766635059147352280381580951706397941683995008709380048115246895878265123493528354818977955840000000, 1545623666144509220712626836517442823053026502753575860162742446188403213276868099846388149975022848000000000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 1516) (by decide) (by decide), moment_first_1400_1516, moment_first_1516_1633]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_1633_1691 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 1633 1691 =
    (3, 21189729545184412160, 21151572475788521000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_1691_1749 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 1691 1749 =
    (5, 227885377099307156935330975750400, 227224582900051442277733674500000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_1633_1749 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 1633 1749 =
    (8, 4828829508036680096965832198525832791121038884864000, 4806157233491255117898694358251090222250414500000000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 1691) (by decide) (by decide), moment_first_1633_1691, moment_first_1691_1749]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_1749_1807 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 1749 1807 =
    (6, 994230910254197696643193883745403187200, 990882104973984373733718589840130056000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_1807_1866 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 1807 1866 =
    (2, 11623578779344, 11611001730964) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_1749_1866 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 1749 1866 =
    (8, 11556521310198561275499951969530920221545303125196800, 11505133836034184517610094042246215224246882253984000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 1807) (by decide) (by decide), moment_first_1749_1807, moment_first_1807_1866]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_1633_1866 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 1633 1866 =
    (16, 55804471112941528348526074914040559279774917170050172592401544128248982690613247085399474852541235200000, 55295482208340687833629600355517635509011268012194479035116063970731738132504873840638276368000000000000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 1749) (by decide) (by decide), moment_first_1633_1749, moment_first_1749_1866]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_1400_1866 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 1400 1866 =
    (33, 87222375334063032392785261858546319179149600264905616421622323436710892612920499794286173602858231929690786553367349995532903071993819372078301691518075112514764828937719305964297949926567033404653568000000000000, 85466005932084016749232415840547742036282710499241029650533497255032585566129289632987451328376503732903935409353778734679107789223739115749940785849034611822083770046239611641793194138456064000000000000000000000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 1633) (by decide) (by decide), moment_first_1400_1633, moment_first_1633_1866]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_935_1866 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 935 1866 =
    (64, 443242234858545383202373911221031431363320182399552550065397232751178569883722406773395256193646422396724095661242794445341997777050914290692392088496737617507449044402516369801204257186168245707417565329708103016403759797237862366512060669695355662407318134436523885015057225481379210116929616877574673899940406086090665970451400827339948465657086689613610160182533308393141043200000000000000000000000, 422681031517115931925688176613733535920365514044894987975142017354477868527594046052380565286256513837499770194404593472997736218901317077963732381504131686784532720577718912464153892663631772998117116596339997323362875940596090215230898746603835929661222604496466204855872114948209089809755261957558694796915122035896543087824528854740054897682843863050063099985920000000000000000000000000000000000000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 1400) (by decide) (by decide), moment_first_935_1400, moment_first_1400_1866]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_5_1866 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 5 1866 =
    (139, 56993703664921424030293266174607761214825698956381032429548387058762286048306290455698547657379810829614755070105060698142164150096932277338902053592052408776854378560905948511298423458237711215483746871368746728312848939698058566963291664493386154349376926009510003457421316965706800011906660512134294708944760940107601130159793418168731132594003842644314241915335810286025993542444455198655381615415936582005151340582778825778371464446848006037057762058942206093115195397047581356530272994227525954782474096669163009270831587228344609824532770826750288679366073101506310706214187604581260490368423083833614041731273523535513352768862732911812371360620861934163069989944214741246719433458979604312495543766409714243255300007342899200000000000000000000000000000000000000000000, 32588704313519388572150200095921503401605489510869869859766170388869227900746472527544542664907934452618048677108591471546048357353598867704114512920226361699949947485504588596604248329766944626427723736057952201158777098347989750646850734971983622318758844633024208105531939008580789557846068221826960952952241268914919860945596537623377193714879215030704449027334940882588697122866386084542360761007927305003165809052355943369109397246870688323573842587406062040836627339333561212508966401197444728621515420121110120465817227617513041008874765625639550072874807360215107799500626956043228010573651215942615770171843927485093078539076976207235833912588030032466189622265136587667931136000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 935) (by decide) (by decide), moment_first_5_935, moment_first_935_1866]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_1866_1924 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 1866 1924 =
    (3, 43242737876853842240, 43173585957590527400) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_1924_1982 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 1924 1982 =
    (2, 14237226900544, 14222583008980) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_1866_1982 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 1866 1982 =
    (5, 615656670953516459512692746178560, 614039910077164557859437136052000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 1924) (by decide) (by decide), moment_first_1866_1924, moment_first_1924_1982]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_1982_2040 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 1982 2040 =
    (6, 4257304184812356224016992061378307840000, 4244598333231594893932680570053002120000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_2040_2098 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 2040 2098 =
    (3, 79921034964624922640, 79805646704804649800) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_1982_2098 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 1982 2098 =
    (9, 340248156609432325329341024623659304995650891934105497600000, 338742914985683339915556994918419162377440046625257576000000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 2040) (by decide) (by decide), moment_first_1982_2040, moment_first_2040_2098]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_1866_2098 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 1866 2098 =
    (14, 209476047396233813648564867156641972749165661028099937961781306747054220281994287251456000000, 208001669057085596593135181739642734968846057298396875982699326989878550804255729952000000000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 1982) (by decide) (by decide), moment_first_1866_1982, moment_first_1982_2098]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_2098_2156 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 2098 2156 =
    (4, 426024234923029077590015488, 425225854474824098199010000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_2156_2214 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 2156 2214 =
    (3, 107758184961235712480, 107610156379106044040) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_2098_2214 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 2098 2214 =
    (7, 45907598304804702170279918875749530941914890240, 45758620696474810793234080788647169744400400000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 2156) (by decide) (by decide), moment_first_2098_2156, moment_first_2156_2214]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_2214_2272 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 2214 2272 =
    (4, 646247623926466399052723200, 645097903915830399895172176) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_2272_2331 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 2272 2331 =
    (4, 765505567415942996932377088, 764172193431179619991138000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_2214_2331 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 2214 2331 =
    (8, 494706154045034600569705331548853517045331215686041600, 492965880213216473171468098033248257678382104176288000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 2272) (by decide) (by decide), moment_first_2214_2272, moment_first_2272_2331]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_2098_2331 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 2098 2331 =
    (15, 22710771398814284284545993123662090883152628142560257704067915563739647929559479887811639964073984000, 22557438728980409722613443032091614535259588229852078810420582655449744769023317830342457715200000000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 2214) (by decide) (by decide), moment_first_2098_2214, moment_first_2214_2331]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_1866_2331 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 1866 2331 =
    (29, 4757362625943052321313853805462403070490322440330059736854557533398537954282521586384237046297922772533832944544590915892234733614041175599536819105558277254814116051792472135595720704000000000, 4691984905280868738064362873945710399009375823279212686763029026918175935153369653792673309332568752056256205721109024548398177749139116111407306062020121509459183875870125670400000000000000000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 2098) (by decide) (by decide), moment_first_1866_2098, moment_first_2098_2331]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_2331_2389 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 2331 2389 =
    (5, 5456536324865309115153237709810688, 5445013381240898289222039609188000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_2389_2447 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 2389 2447 =
    (2, 33923705252260, 33895614138340) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_2331_2447 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 2331 2447 =
    (7, 185105929982980764466792343251049130235884154880, 184562072548639480585596484216724260967067920000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 2389) (by decide) (by decide), moment_first_2331_2389, moment_first_2389_2447]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_2447_2505 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 2447 2505 =
    (3, 233471186635321415744, 233189205429892457000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_2505_2564 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 2505 2564 =
    (4, 1745969859428585415187488640, 1743226162567560071842186000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_2447_2564 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 2447 2564 =
    (7, 407633654910297162124646937982472361960717148160, 406501523733729870075472066581463855791002000000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 2505) (by decide) (by decide), moment_first_2447_2505, moment_first_2505_2564]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_2331_2564 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 2331 2564 =
    (14, 75455406784532009587262910108135384260353563196054261333703555693542938455710325052445347020800, 75024763714477145947946998492284987816829118552445066559549308347057384683504258855840000000000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 2447) (by decide) (by decide), moment_first_2331_2447, moment_first_2447_2564]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_2564_2622 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 2564 2622 =
    (2, 46083542172052, 46048194518500) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_2622_2680 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 2622 2680 =
    (4, 2536536883456044392081966080, 2532732484270664797658477200) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_2564_2680 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 2564 2680 =
    (6, 116892604439711970768753101036741787996160, 116627758099019314205888001436097228200000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 2622) (by decide) (by decide), moment_first_2564_2622, moment_first_2622_2680]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_2680_2738 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 2680 2738 =
    (6, 155139835293930265081779353790100965990400, 154796529594904492674289065213260954440000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_2738_2797 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 2738 2797 =
    (3, 451188403718969312000, 450700085949266259560) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_2680_2797 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 2680 2797 =
    (9, 69997294639492212540685051496752177784239373259853286604800000, 69766809193071593056607788802549057610490267331454374446400000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 2738) (by decide) (by decide), moment_first_2680_2738, moment_first_2738_2797]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_2564_2797 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 2564 2797 =
    (15, 8182166074144134336014329507544929963010730886848418637692649189919216769356680659018964761837568000000, 8136746545909990632311525102066313142176864149357423612993664840467324173399041017239949468480000000000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 2680) (by decide) (by decide), moment_first_2564_2680, moment_first_2680_2797]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_2331_2797 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 2331 2797 =
    (29, 617388669503142951767524980698727497051041721206485032315370664078084708460607299345738916042533095612839450148890699024651825002739023965339795393534105427733595008386954712538078442317414400000000, 610457487011485115944978312589602131625535723270557988929306283738104649736524038452978693863717080644028468357732197732918870488361967179966777725077163624851389925555140943923200000000000000000000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 2564) (by decide) (by decide), moment_first_2331_2564, moment_first_2564_2797]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_1866_2797 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 1866 2797 =
    (58, 2937141781974959416698811692762059356339196154857829793567698217114116732702124612424729375997910628746231968516990125312641407424468202652224033088222252685312417078085797282988275378725415337119562802832983351365367079590377615032538179632864370031259941061606462857760336016152496437842611844154265425218753380236020163158495958764447366240267157608591853712297497827737600000000000000000, 2864257314373580149664871067529769757316097150977026945833502293550874309864194097075636013221582275182309506246101507431206572926043058470475080652320185080318105984988559118353940877774807553707535344858541340007027744675859960321672639575388714181352857643340534873830065245632976824984019267211189825824528739477949936894500068256085784397663206113280000000000000000000000000000000000000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 2331) (by decide) (by decide), moment_first_1866_2331, moment_first_2331_2797]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_2797_2855 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 2797 2855 =
    (4, 4015452034291881936301701568, 4009765088210083185111778000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_2855_2913 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 2855 2913 =
    (2, 68079512562736, 68032143386500) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_2797_2913 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 2797 2913 =
    (6, 273370017213638003754311400825749149570048, 272792913427290199884617102925956197000000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 2855) (by decide) (by decide), moment_first_2797_2855, moment_first_2855_2913]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_2913_2971 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 2913 2971 =
    (2, 74249862650572, 74199307666900) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_2971_3029 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 2971 3029 =
    (3, 725267465764535705120, 724542166845131433608) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_2913_3029 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 2913 3029 =
    (5, 53851009717945206336598216191328640, 53760527155384299766648262729175200) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 2971) (by decide) (by decide), moment_first_2913_2971, moment_first_2971_3029]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_2797_3029 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 2797 3029 =
    (11, 14721251453566468477600199803791253482994512807860307855168785602761868574720, 14665490830104233161935742989016078869297691028115989067634309138714400000000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 2913) (by decide) (by decide), moment_first_2797_2913, moment_first_2913_3029]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_3029_3087 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 3029 3087 =
    (5, 71760900155456996226312375854048000, 71643740747875500791526701634922400) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_3087_3145 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 3087 3145 =
    (2, 94212337340380, 94151896176244) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_3029_3145 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 3029 3145 =
    (7, 6760762133295242112395522196744439483376858240000, 6745394040571715815840309455056075775815663465600) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 3087) (by decide) (by decide), moment_first_3029_3087, moment_first_3087_3145]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_3145_3203 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 3145 3203 =
    (4, 10339067930409796533687430720, 10326056564339144065203307600) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_3203_3262 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 3203 3262 =
    (4, 12142587464442282084438061600, 12127610067618083435829499600) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_3145_3262 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 3145 3262 =
    (8, 125543036645811204288152010380079751268668790281092352000, 125230387548473201287179434109935027801198123572876960000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 3203) (by decide) (by decide), moment_first_3145_3203, moment_first_3203_3262]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_3029_3262 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 3029 3262 =
    (15, 848766608253897314354323085872882491082559509942143169678569884617683502799685094646395585052180480000000, 844728309867957536247533970252605973534048317123333631811694306606424477914709253817313875355992576000000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 3145) (by decide) (by decide), moment_first_3029_3145, moment_first_3145_3262]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_2797_3262 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 2797 3262 =
    (26, 12494906665496367160266846877452855659055769930203462894137343933579899359235998351895922694405025562526673029349109316613202929052898096389490880497922590498454239125805465600000000, 12388355282297978461381775351052281289020886993427489074872007270067953959903536793048999075528594190221900285412097953860362549162211176090255864428754718571280584294400000000000000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 3029) (by decide) (by decide), moment_first_2797_3029, moment_first_3029_3262]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_3262_3320 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 3262 3320 =
    (5, 154395772314506347146111344552944640, 154162272094281542697357897965300000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_3320_3378 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 3320 3378 =
    (4, 15955481391899539434565578496, 15936460862174565693669658000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_3262_3378 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 3262 3378 =
    (9, 2463458872152064106968272354224114870754680590999725981862461440, 2456801015654424023171254869374778644135563179688546867400000000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 3320) (by decide) (by decide), moment_first_3262_3320, moment_first_3320_3378]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_3378_3436 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 3378 3436 =
    (2, 135599387430784, 135519958822180) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_3436_3495 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 3436 3495 =
    (3, 1726189688543824518560, 1724695580561922449000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_3378_3495 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 3378 3495 =
    (5, 234070264355878426141969024123351040, 233730674058547559114138541118820000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 3436) (by decide) (by decide), moment_first_3378_3436, moment_first_3436_3495]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_3262_3495 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 3262 3495 =
    (14, 576622469434467759949934408663544015053367787454938552721658919130167203432979632452190315583897600, 574229757416632780713312015898416597543544361500445378877736012982525867465749602184468000000000000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 3378) (by decide) (by decide), moment_first_3262_3378, moment_first_3378_3495]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_3495_3553 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 3495 3553 =
    (6, 3673763322142298716013702761029579195520000, 3667516172012042220288799017673073948622400) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_3553_3611 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 3553 3611 =
    (4, 27008891904776311775232655360, 26978743115537787809559922000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_3495_3611 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 3495 3611 =
    (10, 99224276451473261453288997102510879232145940303657533966382215987200000, 98944976676793385236377696106996142387306737375474161975782151452800000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 3553) (by decide) (by decide), moment_first_3495_3553, moment_first_3553_3611]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_3611_3669 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 3611 3669 =
    (4, 30246263677339326142428767488, 30212975417044603131178210000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_3669_3728 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 3669 3728 =
    (5, 480671325083074622024414405356597760, 480022350366478788392194614159476000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_3611_3728 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 3611 3728 =
    (9, 14538511640598763294134113413531971127568399611402404085781626880, 14502903471254395074407189566746237026233714565108716217960000000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 3669) (by decide) (by decide), moment_first_3611_3669, moment_first_3669_3728]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_3495_3728 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 3495 3728 =
    (19, 1442573298219733761413563468259622296180034644362484853017414186351378887422303517918833656443416099352155008226438944081561255936000000, 1434989445709051946598412733841796378267695886083646371118536532419542602809061875984397677641617044786062746650820335452288000000000000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 3611) (by decide) (by decide), moment_first_3495_3611, moment_first_3611_3728]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_3262_3728 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 3262 3728 =
    (33, 831820177559687775470062327052239256565314668184206373875054574481619705677244479560928667671754417093551504414416018912306465756320843387758391036235700170890958372051023999989322771924297733085119172533621561253281434016153600000000, 824013641304937235055600118727063934716656101852640487389427018998697280594589050919004068626371762866619391274564859280117397785546724704770898815356322969992557081333904607474794164187931293289151629588662784000000000000000000000000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 3495) (by decide) (by decide), moment_first_3262_3495, moment_first_3495_3728]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_2797_3728 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 2797 3728 =
    (59, 10393515481084914440427871846831309231038449738347257935167363937094269827043207572004891773489008323239859708932295029323759748210467027561256838582399234900364960723844009709161962491724385041680086665894915790460078811534049055606480043553649947193621657454146039383027067792623407589837934229621209270549458038035335272037944419686863306000041276597840798590716663980577962842546729348281569116160000000000000000, 10208173745945610885573158620696773591093035751144729255743075403893862113477830938028009529774197399209563954305322736425288411139744464625575168574174334339919897477706516606053651252148892828534129683985885427874870757781165818726616831195585606911252537351483395428178552799558296068487096050217492163435594438881822236994069347654457110824884497121740511304106773488179609600000000000000000000000000000000000000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 3262) (by decide) (by decide), moment_first_2797_3262, moment_first_3262_3728]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_1866_3728 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 1866 3728 =
    (117, 30527228581098073202679555294577014300731182338047151590166189403762681968312736606841197325424599144576322439553424664096589511036935721548663386899680981117601053291517751973904453454081876098700602137626293021467661352364740853344771350503848152732931123242991630171153318358073476692956960793396019205231609133500736074257013882656234255278243637836475217423979166528947511585247791490280668306272272179394667472004790731131309085196278409121119342353324047290654450832964390244244514942048148838600760481663623226339657192451894443496004043030131564195090739439284064147068391512972541609034523813936892339202319013533348064779554069021069481274588527770571553458826714084225527832739896965032193577692728273428178727889333065130004154018467767597215749420395964399616000000000000000000000000000000000, 29238836318221064901016305497937555043898809597201027674740922524953729060511667770727294122603325656130763989321791438183247233523855387872614403041021911009924787301436821659555794945023429893780226996766435809024395763852989717362762026317437317849185967862619572121401750075705306132083332292941029360283566771188733578490788016933945353796985256185362443351887313571936909052534066520634753798815847394769706880683353614143472938829519136002163134182076657910819248550111476075432883071452879352160433146769426635859147597241058474416546080022554447797304750015793323258503259346134979105154627768963406688594576650633637823224011137761915287634866245790762456829091440761089212004950630507308951065448489384448358105363775488000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 2797) (by decide) (by decide), moment_first_1866_2797, moment_first_2797_3728]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_first_5_3728 : moment (phaseQual firstCase) numeratorSwitch denominatorSwitch 5 3728 =
    (256, 1739859819462423297827777157193427928094531897293958731127636221835727869184081078560216867939694277377534991784067831434545349395589620348277262690504354847001526328026298123723567703031103653482942999927638937790368944255269524376940686624619306060979463728279785434704299448209943803594489478150333595875747842483467996111321090478928820357411458542592963145046974539967240931316542570310055569659985253522679380853149380924894368744964590143246547051272362101405981800873045313390021361077126360002615722584667696293214097339650362418638957545662261494189456764785501567397443253053175783660152456910879402200425536804766586769127625015484679460400337057894421253114410761768428052624799493255455788564391626579370806277136116418634873891644675786954068957240860652186839132312267779743244969296362830715681660954770599737880648924944694800640417006708990418716247759531830136591078804139114397163061886817526388207128549032862052466397226532158700131924831420294460031912707983084946233708905249990384437332518306298750975324407371107958998238283269414062713569154370428931981134077023575790797588351968618212282638229202078442809185249857834830769144217326258775118268323765381747741441147463600088127156510990215329795430290169031581172107112100482890984590764825210623653723142432440541430218119538214877509021899738066803918773493129622228630087954835538490086116952767997171525192743627567959927956088821894835487164993187344091854739043143888526226249057441887799650508157288335955473168806707200000000000000000000000000000000000000000000000000000000000000000000000000000, 952855791245898175673857245562851334230430229274484279391969314604187127926906324831854946792164596520091737066600747054209656937526295518957042744962287182808601036777302814067508204044628440508822843580959986973038719618083499232806689446185026544063208396762205150281906885438493643694403161867527517445012720545273916884238928608235309050783906776908775381874527967280780926873540967495538474398581390856273653170883544148684908888813341807678782162229290239917680110547799124003558424209906776975986006766786058119488742372003018631212751886647385176316442635497854627107168666510826481550655742754701892322823256394103700302071471537866492369250478589508116025774940732049258306841607196667782019616021518582572996077692724203912605933163705950960788316154799220334602377795288797009573050128668409763207281248729916556984874516282439074033064848791569875098677216796381484919666281623746592044874013682483283001597511778589813590459209671852267790563122663565636593722394008290055737462507797003378672885979957816720659078504411958958706711162379052145292766033519193658286037951542414360722523850991713032206215633723135660430261192244293076152056949085547911854913462352149442607782156448888511893820265139519506572706684131683425221824314619597521233842834472470731126202791801665041756789470456829695083842882755678004346627376703466977175889009786767754904316782412159321418693092055924973013710948794368000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  rw [moment_split (phaseQual firstCase) numeratorSwitch denominatorSwitch (m := 1866) (by decide) (by decide), moment_first_5_1866, moment_first_1866_3728]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_5_68 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 5 68 =
    (6, 2236624247055278080, 1830319902453640000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_68_131 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 68 131 =
    (6, 677599233109959275315200, 636619439826381810760000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_5_131 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 5 131 =
    (12, 1515534874559796516968315865272015650816000, 1165217231003114095567665590153166400000000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 68) (by decide) (by decide), moment_second_5_68, moment_second_68_131]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_131_194 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 131 194 =
    (5, 15916223519784443972480, 15443909174064204500000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_194_257 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 194 257 =
    (5, 273180689346242467328000, 267073656662355716245280) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_131_257 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 131 257 =
    (10, 4348004912923592037918093942464052931133440000, 4124661296278628997160998843782390079760000000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 194) (by decide) (by decide), moment_second_131_194, moment_second_194_257]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_5_257 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 5 257 =
    (22, 6589553080293035036829354061908893680110578186197753361972889000772935110140887040000000, 4806126414475499274009109020047164472029082600671238926743418530312552064000000000000000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 131) (by decide) (by decide), moment_second_5_131, moment_second_131_257]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_257_320 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 257 320 =
    (5, 4239655932730181784009728, 4167373771160190246500000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_320_383 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 320 383 =
    (5, 28807161465857576683481600, 28401032893341900448196000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_257_383 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 257 383 =
    (10, 122132453013839355004663828352252460525151309004800, 118357719553570844923144201908690977720314000000000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 320) (by decide) (by decide), moment_second_257_320, moment_second_320_383]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_383_446 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 383 446 =
    (5, 170871689264073986384873600, 168853095305546608020615200) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_446_510 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 446 510 =
    (4, 2666244562860413824000, 2643997721343997330000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_383_510 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 383 510 =
    (9, 455585712447111411737372919501696229932646400000, 446447199229746044213130477167607413757416000000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 446) (by decide) (by decide), moment_second_383_446, moment_second_446_510]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_257_510 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 257 510 =
    (19, 55641800619223361889386613548690343733675863244279923938046273234726321593246380697814302720000000, 52840472401911452033521084154977817694226898885983697051116441234793552668691348624000000000000000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 383) (by decide) (by decide), moment_second_257_383, moment_second_383_510]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_5_510 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 5 510 =
    (41, 366654598663454208639867872119317309617481437256364705329480699825450644627619303041609604671189860915922658344202543407512357135072375727110384260085621399684690779884748800000000000000, 253957990164190259972806952559791510821091177854990801436855804807789496345068317323744959194684383511844756755886132453827922066570870742263791911374759936000000000000000000000000000000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 257) (by decide) (by decide), moment_second_5_257, moment_second_257_510]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_510_573 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 510 573 =
    (4, 7867369528401301629568, 7809992776397286077200) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_573_636 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 573 636 =
    (5, 6950759093372773662939011840, 6893938783403161153827456800) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_510_636 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 510 636 =
    (9, 54684190290459217211552413012668669339591646085120, 53841612099303783202671444719335612877724464960000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 573) (by decide) (by decide), moment_second_510_573, moment_second_573_636]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_636_699 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 636 699 =
    (4, 39302067011244720415936, 39067444227665934034000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_699_763 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 699 763 =
    (6, 25402088776422160272519900302233600, 25196172225262076203681709538280000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_636_763 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 636 763 =
    (10, 998354595316531149586968371881242825288569458701834649600, 984350053161091631156886610560300987994403077821520000000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 699) (by decide) (by decide), moment_second_636_699, moment_second_699_763]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_510_763 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 510 763 =
    (19, 54594212667643593780128028518583734531121621316683668749379156764902162185659314422961466602197406973952000, 52998993732228553375843354781015589609233053151159750524924410686878493738253540925710884373939200000000000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 636) (by decide) (by decide), moment_second_510_636, moment_second_636_763]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_763_826 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 763 826 =
    (4, 163991729162637573809920, 163172234269133642784400) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_826_889 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 826 889 =
    (5, 222555441722438947686389571200, 221267171407058512801954148000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_763_889 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 763 889 =
    (9, 36497251722617378207964089000882722302639339106304000, 36104658728901100771994349203916874010099849691200000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 826) (by decide) (by decide), moment_second_763_826, moment_second_826_889]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_889_952 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 889 952 =
    (3, 611982359315593280, 609995056557521000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_952_1016 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 952 1016 =
    (4, 933094001765096477025280, 929340098940138764491600) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_889_1016 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 889 1016 =
    (7, 571037068663432102437892743736372758118400, 566892866214162107595029457647721323600000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 952) (by decide) (by decide), moment_second_889_952, moment_second_952_1016]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_763_1016 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 763 1016 =
    (16, 20841283637954825381263957494247708659607184929222049420628503306221782289510829416618393600000, 20467473470510911854571426193976981090023220107878307562899461374132668088545115272320000000000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 889) (by decide) (by decide), moment_second_763_889, moment_second_889_1016]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_510_1016 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 510 1016 =
    (35, 1137813471197186490322845628908926229098420665375069638210463975629950351403613355068449493672474056260626024074713816289431847909178690276231480033712594960844196028310707650758849781319283507200000000, 1084755498178162014374705085886241565516235550253641289150436026320908651769838308614920697611046695101857015351595675670980519854716142019805337172692189458063544317337499719122944000000000000000000000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 763) (by decide) (by decide), moment_second_510_763, moment_second_763_1016]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_5_1016 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 5 1016 =
    (76, 417184541635676127453264313732740590355574710430332743364247154642090517731127861224838143406635629622260323407838371476357550470227511271243425089337722048012968674804584847189121259237930698692630715014036278224378443612108531364168496129236943886183178238069945029033267074136176730060299627794729165528395689991143514998490696431879210639281878469118608654991360000000000000000000000, 275482326136880974317755350193768089095911513122770034423302721720652465113094413985434755711902782987838381389352417355209999478939179469108653725482965480593391882127642788779369311690525039377331332586315491212524517063096793767037596405734545565259771891957641071257313863182945400794849752833844017470228665672417726844516469571584000000000000000000000000000000000000000000000000000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 510) (by decide) (by decide), moment_second_5_510, moment_second_510_1016]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_1016_1079 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 1016 1079 =
    (5, 1523092654937848984199104294400, 1515814523680433939674470887840) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_1079_1142 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 1079 1142 =
    (5, 2843867466333488995334422292480, 2831098104094406579802133700000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_1016_1142 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 1016 1142 =
    (10, 4331473649589247617481441951711141210655543882895860826112000, 4291419624150442493304715077640703919152727228165384208000000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 1079) (by decide) (by decide), moment_second_1016_1079, moment_second_1079_1142]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_1142_1205 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 1142 1205 =
    (3, 2636131665461829488, 2629416379867782440) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_1205_1269 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 1205 1269 =
    (4, 5339628520181718143920000, 5322346287064636047619600) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_1142_1269 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 1142 1269 =
    (7, 14075963823854116658878259784166883912960000, 13994664506536228502798690508543692679824000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 1205) (by decide) (by decide), moment_second_1142_1205, moment_second_1205_1269]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_1016_1269 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 1016 1269 =
    (17, 60969666395595612075064109646551045776826726493908298238375252838863849407225839950657148703211520000000, 60056977896751239485184749662310425172947840122575019877367192606785024743322026895120089819392000000000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 1142) (by decide) (by decide), moment_second_1016_1142, moment_second_1142_1269]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_1269_1332 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 1269 1332 =
    (5, 14411874130173476722637670318080, 14356832332370645764241452052000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_1332_1395 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 1332 1395 =
    (1, 1908542, 1907162) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_1269_1395 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 1269 1395 =
    (6, 27505667076149547611176344584209039360, 27380805064668665517022256178396424000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 1332) (by decide) (by decide), moment_second_1269_1332, moment_second_1332_1395]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_1395_1458 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 1395 1458 =
    (5, 35900129866320637876219509248000, 35774950353439733910808977812000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_1458_1522 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 1458 1522 =
    (4, 22520843287899352026265600, 22459931370608559359464720) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_1395_1522 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 1395 1522 =
    (9, 808501198734642199442689721118340332458838438104268800000, 803502929725184847939802785679515750291747090676792640000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 1458) (by decide) (by decide), moment_second_1395_1458, moment_second_1458_1522]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_1269_1522 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 1269 1522 =
    (15, 22238364803062890228754992982638165739675759163084197188146525476791926643604895163219968000000, 22000557087695452114739810380109239201692489675531532606813085417502135266139386765519360000000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 1395) (by decide) (by decide), moment_second_1269_1395, moment_second_1395_1522]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_1016_1522 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 1016 1522 =
    (32, 1355865683226299730058082106454058556796311273019656506645898725254056923192880176103191370986222735589145869698749293036662734578455807041487459693176343174342943836737882699825791631360000000000000, 1321286970731939588414993274565564198736405513052951865398530187697926441696828712771264020345200458296992880607984742848543331772196856827965127091746562542713805372956054995479429120000000000000000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 1269) (by decide) (by decide), moment_second_1016_1269, moment_second_1269_1522]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_1522_1585 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 1522 1585 =
    (5, 82240277252155067119756430336000, 81976282861294819824504845732000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_1585_1648 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 1585 1648 =
    (4, 46040436184745530157771680, 45926539526599449175685200) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_1522_1648 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 1522 1648 =
    (9, 3786378236643624851074368489436330249329131284913684480000, 3764886995072953533396110149081362688133300391395566400000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 1585) (by decide) (by decide), moment_second_1522_1585, moment_second_1585_1648]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_1648_1711 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 1648 1711 =
    (5, 175524634751322372100492683776000, 175002251308945911007383882500000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_1711_1775 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 1711 1775 =
    (4, 85755004314692866751403520, 85558700456978829360365200) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_1648_1775 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 1648 1775 =
    (9, 15052115810434539520153901464262052824561138339533291520000, 14972965199039034454697996317543801987681686793889000000000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 1711) (by decide) (by decide), moment_second_1648_1711, moment_second_1711_1775]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_1522_1775 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 1522 1775 =
    (18, 56993003720068757938637693734325755524627458378095379123141239222775854720920067429645083590688450585139609600000000, 56371521955541978032536292234038905018250473100116411090728068782559227460514515641377029301585213729600000000000000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 1648) (by decide) (by decide), moment_second_1522_1648, moment_second_1648_1775]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_1775_1838 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 1775 1838 =
    (5, 350357212445914561386826011937280, 349383998370209120780695553309600) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_1838_1901 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 1838 1901 =
    (3, 43242737876853842240, 43173585957590527400) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_1775_1901 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 1775 1901 =
    (8, 15150405101063877992217003841765391020940073894707200, 15084160085842892208249918246610601548574679483040000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 1838) (by decide) (by decide), moment_second_1775_1838, moment_second_1838_1901]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_1901_1964 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 1901 1964 =
    (2, 14237226900544, 14222583008980) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_1964_2028 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 1964 2028 =
    (5, 1033609748501981423064333679232000, 1031032605388206517017821079860000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_1901_2028 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 1901 2028 =
    (7, 14715736516036928322936889782684799262302208000, 14663946815098687205812967310278511677142800000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 1964) (by decide) (by decide), moment_second_1901_1964, moment_second_1964_2028]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_1775_2028 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 1775 2028 =
    (15, 222949369578477858870833316402166964420601254582873564063320065688887944000807614117658073497600000, 221193321249234619398462029550342557381651721757542981701293160545527544266095427688258112000000000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 1901) (by decide) (by decide), moment_second_1775_1901, moment_second_1901_2028]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_1522_2028 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 1522 2028 =
    (33, 12706554249773172981635827684015324867174014411383726620881147588277212650674012263449190516041765618236291017227532075994921764992607732520482493464527009400245396559986034833246774597316312673770536960000000000000, 12469004165220479295427299412966078960840473021638428616430067615129661305468804186069867105447577471582015494117221176475036416940211729485272909940683155659061052549220593941892347850974515200000000000000000000000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 1775) (by decide) (by decide), moment_second_1522_1775, moment_second_1775_2028]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_1016_2028 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 1016 2028 =
    (65, 17228380859320745576514853003644824990298723501897097641159775844969403464182296313172256344910571837930933739329487366172528922047760715412676719284354525167273484021822283985487320075575007708317245982928805230279869170667052914286716744591447028863759214887401952632887702350351781319601667261463030001617282050674120763165011753882042127532032665606034081467933799536870238501575065600000000000000000000000000, 16475132741508104246839185710394822983631102432508025401914545785886039853588175659407813024219944710558783644382566292149544617377292072650679285718800233730597016644923160115590776919438892343622668552303943757988765847777958182237728742492986143297990645053015295485974749579101053413255165467308028929986310143880246407232125456922960831607407739496134739590026964762624000000000000000000000000000000000000000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 1522) (by decide) (by decide), moment_second_1016_1522, moment_second_1522_2028]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_5_2028 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 5 2028 =
    (141, 7187414171920581242059082955765682908050522079655661370544845696630529531868579271609041926627933252262901946348750344629526016668740298901900338237344722036865334033392522465090705960687158080442972135452343837009190118809946115952215403172355468382477773770228225448519947558556138473646130641807934561607501998835521664374499971116882130721261730873663865804981823146338171482974313468716567400556792404764556121574164359729221111368506530968974030347938472231774360227641297200758762899002448939563926071635727099777030941290830861478741177059928455061505181330207372124989835093161225431843107813099627080956169699977471352090760061200487911422777435084806418213892877693443877118040424683503154927507279884604900541356605850105041451699159433216000000000000000000000000000000000000000000000000, 4538607891044541527441718139413134557009064415789431923692532684540458426836096816103276502751073335433462063755723562402466945898222403255175114230019479396408866360703071613725544441095284854759532393991947638500495833762375753108324306120947785505398917543616263244707406391142372299990800079258591336326650824696882362231696445034545248165356906205413147969375415035906977131033856546570280252275334524662552770826991683791431925744772614916706129437916094807781792167788430737570938186423034349279300423243085005647792306628746926768223135385628827161931761029608358645903693778337375619915372299950778029604951634316215681407546716315103266007056284896374613809404335702924140288518762968616281535676416000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 1016) (by decide) (by decide), moment_second_5_1016, moment_second_1016_2028]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_2028_2091 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 2028 2091 =
    (3, 75397068097586733680, 75287147247705477800) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_2091_2154 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 2091 2154 =
    (4, 426024234923029077590015488, 425225854474824098199010000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_2028_2154 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 2028 2154 =
    (7, 32120978251713911683691067763462081654531235840, 32014041519377463135850872439809891536978000000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 2091) (by decide) (by decide), moment_second_2028_2091, moment_second_2091_2154]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_2154_2217 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 2154 2217 =
    (2, 22193417358040, 22172985792724) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_2217_2281 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 2217 2281 =
    (4, 646247623926466399052723200, 645097903915830399895172176) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_2154_2281 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 2154 2281 =
    (6, 14342443234441745401297520480011414528000, 14303746658441739503192392157365828047424) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 2217) (by decide) (by decide), moment_second_2154_2217, moment_second_2217_2281]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_2028_2281 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 2028 2281 =
    (13, 460693307209944635959300792712179070963326733469442734635157634610093936318370283520000, 457920739406010497365895532596258849830148626799598310262171790268279884033644672000000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 2154) (by decide) (by decide), moment_second_2028_2154, moment_second_2154_2281]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_2281_2344 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 2281 2344 =
    (5, 4196977665037132225727383134964736, 4187879116561411910204273740916000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_2344_2407 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 2344 2407 =
    (5, 5682543866683988811900873867299840, 5670592254385917751283475840548000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_2281_2407 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 2281 2407 =
    (10, 23849509689066444158221320263823820873601436562717259188141938442240, 23747754880677682384618107723385181646053474197004047479461968000000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 2344) (by decide) (by decide), moment_second_2281_2344, moment_second_2344_2407]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_2407_2470 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 2407 2470 =
    (2, 36174583149736, 36145105927300) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_2470_2534 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 2470 2534 =
    (3, 243801803370500561888, 243509456832837926600) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_2407_2534 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 2407 2534 =
    (5, 8819428608081759157049364838861568, 8801675111522213626029902336180000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 2470) (by decide) (by decide), moment_second_2407_2470, moment_second_2470_2534]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_2281_2534 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 2281 2534 =
    (15, 210339048040475698230070322124389832799601554805750645541635122097552257721397257468096223576923832320, 209020023087790933044164331194146234464658570634965586965768266143300213414927521412660402240000000000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 2407) (by decide) (by decide), moment_second_2281_2407, moment_second_2407_2534]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_2028_2534 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 2028 2534 =
    (28, 96901791677158174139628694756876130421998948033244445302184462445543530104025919885034636509712260260681258043153704212642295705944704842737795182605894714033622567139360545163339366400000, 95714603523022609470388214206208663926699858480727495765493550086688505084503506830992234123566122186449637091965497683176293353125410658576760708252094806042476040752865280000000000000000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 2281) (by decide) (by decide), moment_second_2028_2281, moment_second_2281_2534]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_2534_2597 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 2534 2597 =
    (4, 1847103804524570486615290240, 1844221470032670469975450000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_2597_2660 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 2597 2660 =
    (2, 48022557688336, 47986099840900) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_2534_2660 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 2534 2660 =
    (6, 88702649009126088485225263096766102640640, 88496995589719092557091069471905905000000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 2597) (by decide) (by decide), moment_second_2534_2597, moment_second_2597_2660]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_2660_2723 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 2660 2723 =
    (7, 1063874052102116359845478601336033658702022246400, 1061114871812229421876935515513040084520653200000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_2723_2787 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 2723 2787 =
    (3, 432001319925226832000, 431530374980742653960) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_2660_2787 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 2660 2787 =
    (10, 459594994742313809018169452078645878625598827898384276630195404800000, 457903298530774035733908842979207211546228769600944933800766672000000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 2723) (by decide) (by decide), moment_second_2660_2723, moment_second_2723_2787]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_2534_2787 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 2534 2787 =
    (16, 40767293504978611838576714916765505429336783809659788915643342451844081498550873087886070201176473731072000000, 40523066190595734874940388910985269656736769932477203821591631393933524152475570164468254043998160000000000000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 2660) (by decide) (by decide), moment_second_2534_2660, moment_second_2660_2787]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_2787_2850 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 2787 2850 =
    (4, 3848247132666539313232382848, 3842768047823921847115498000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_2850_2913 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 2850 2913 =
    (2, 66392527681912, 66346042414900) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_2787_2913 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 2787 2913 =
    (6, 255494854282401692081247591675097548645376, 254952451891548390515587583527136120200000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 2850) (by decide) (by decide), moment_second_2787_2850, moment_second_2850_2913]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_2913_2976 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 2913 2976 =
    (3, 655612328230372452464, 654945565285114929800) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_2976_3040 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 2976 3040 =
    (2, 84120649536280, 84065133039940) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_2913_3040 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 2913 3040 =
    (5, 55150534894731731596377467943393920, 55058086079611895371410153696212000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 2976) (by decide) (by decide), moment_second_2913_2976, moment_second_2976_3040]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_2787_3040 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 2787 3040 =
    (11, 14090677876525993506841779129784350570156798554324060665824262941543954513920, 14037194042452981882843236709781281967360848992421947757902883116682400000000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 2913) (by decide) (by decide), moment_second_2787_2913, moment_second_2913_3040]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_2534_3040 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 2534 3040 =
    (27, 574438800676443953362156385552697064103631407761404956336829709838049821074122232711477448567576606915223801047661000667376325148238451693232835381401082137082595183276918560522240000000, 568830143312558300838722006016075882684282610347987470328417531334335989844418996363694284179038885134996221303314042511054316552019519363046981698684916358690904384000000000000000000000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 2787) (by decide) (by decide), moment_second_2534_2787, moment_second_2787_3040]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_2028_3040 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 2028 3040 =
    (55, 55664148994425360012932317610359051527783674035578340572747146825264855240866863080951349715067912429489325127733282489330249522820283870242054286292297290947579692556009714246526455642844574730549752553202429612298082810349701466720737752027236171422366930334842341892796251217523434080593305236498515170399429758669140047350044595337867609218604440902734708736000000000000, 54445351639105648579881984101923633297359386577996277277117679168981509688568330930039240451607556346187598398860498958511866095176617721433635992115753366588381570766036596251167017703789434609912591810076489665635929571390131055758516333853583466916133254610872411974109452088116570566331648977765209484949811032733892413367522513387520000000000000000000000000000000000000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 2534) (by decide) (by decide), moment_second_2028_2534, moment_second_2534_3040]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_3040_3103 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 3040 3103 =
    (4, 7777773940953497626953808000, 7767631651758034296740421520) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_3103_3166 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 3103 3166 =
    (3, 942851823196115818160, 941949235927965435080) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_3040_3166 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 3040 3166 =
    (7, 7333288340635244095693194527215648524447553280000, 7316714699343360496183226387401824281629394921600) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 3103) (by decide) (by decide), moment_second_3040_3103, moment_second_3103_3166]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_3166_3229 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 3166 3229 =
    (4, 10695050084313700558175577760, 10681647360100093502644781200) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_3229_3293 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 3229 3293 =
    (3, 1203642215882513840960, 1202535921545642370440) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_3166_3293 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 3166 3293 =
    (7, 12873013782457809023856444499097963459044753049600, 12845064651803543978158241190634226023263147728000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 3229) (by decide) (by decide), moment_second_3166_3229, moment_second_3229_3293]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_3040_3293 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 3040 3293 =
    (14, 94401521879734653455676686750906124698834712101241762020506398710107465571706363684538482688000000, 93983673351866794857632225214491764811709221647768421118577477728811021687788772208433778124800000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 3166) (by decide) (by decide), moment_second_3040_3166, moment_second_3166_3293]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_3293_3356 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 3293 3356 =
    (5, 160111007581563998011830836256074240, 159869743495312251092550601523300000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_3356_3419 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 3356 3419 =
    (3, 1479146786637966027008, 1477833139981052068520) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_3293_3419 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 3293 3419 =
    (8, 236827682369637403899568121742360614659862524199893073920, 236260805017642678367098133823161018225903727976516000000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 3356) (by decide) (by decide), moment_second_3293_3356, moment_second_3356_3419]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_3419_3482 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 3419 3482 =
    (3, 1702308406313795282720, 1700831532297429170600) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_3482_3546 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 3482 3546 =
    (5, 291921696546385064280443956245920000, 291507428300778877412331486214209440) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_3419_3546 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 3419 3546 =
    (8, 496940758016296115137325036969193103820823776246502400000, 495805025952896707485695586232299550161019727673890464000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 3482) (by decide) (by decide), moment_second_3419_3482, moment_second_3482_3546]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_3293_3546 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 3293 3546 =
    (16, 117689327996010218858604992170272553464641297635017789366048509087089497606695007634512081376593244384657408000000, 117139294563424596798097664733072622820851146051393559465864645384791144378044192493827588796556148343424000000000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 3419) (by decide) (by decide), moment_second_3293_3419, moment_second_3419_3546]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_3040_3546 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 3040 3546 =
    (30, 11110051671826626771796713518258333838116333923992478902215552661288728346252039704887505945075255644556159003584857011005646501538977743773271498063279330673628248096574214611301558311662299018952704000000000000, 11009181196917003195545534336911674848348314488301417598301636521545002162266363096088686629000987227822728979019670777440672623818131160833528393773554386433636208178256410803781705486513089131315200000000000000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 3293) (by decide) (by decide), moment_second_3040_3293, moment_second_3293_3546]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_3546_3609 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 3546 3609 =
    (4, 26647119279889127881220423680, 26617323929189942392560610000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_3609_3672 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 3609 3672 =
    (4, 30246263677339326142428767488, 30212975417044603131178210000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_3546_3672 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 3546 3672 =
    (8, 805975795981038989413049285530688262259081485995569315840, 804188553540128794220906440634363143947048136308100000000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 3609) (by decide) (by decide), moment_second_3546_3609, moment_second_3609_3672]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_3672_3735 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 3672 3735 =
    (6, 6700088175102128984039996933382534021790720, 6689250658838488195093865684750404308040000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_3735_3799 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 3735 3799 =
    (3, 2859398758422642035600, 2857123297000305343400) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_3672_3799 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 3672 3799 =
    (9, 19158223809209253045144422085346250736543681476381644657989632000, 19112013896842086101001786733725587602937573424482791580936000000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 3735) (by decide) (by decide), moment_second_3672_3735, moment_second_3735_3799]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_3546_3799 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 3546 3799 =
    (17, 15441064684210320569152111633337060376213282218134796871305924941958780582157737786821060198550010064052248720053370880000, 15369662810940277512300562061293503559319712277275555111143081841297729078466311021021130744733080021382381600000000000000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 3672) (by decide) (by decide), moment_second_3546_3672, moment_second_3672_3799]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_3799_3862 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 3799 3862 =
    (3, 3213587656805180505344, 3211079625820611233000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_3862_3925 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 3862 3925 =
    (4, 53351968376913721790333228800, 53297268520683967689114538000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_3799_3925 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 3799 3925 =
    (7, 171451227042310256581253582172532026379339174707200, 171141773058658516946964583991784691706405354000000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 3862) (by decide) (by decide), moment_second_3799_3862, moment_second_3862_3925]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_3925_3988 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 3925 3988 =
    (3, 3783677394239974928384, 3780803674484676905000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_3988_4052 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 3988 4052 =
    (3, 4254881586395582830688, 4251712532090940236840) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_3925_4052 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 3925 4052 =
    (6, 16099099273612889601906395365560292797448192, 16074890364181976620562652242691578180200000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 3988) (by decide) (by decide), moment_second_3925_3988, moment_second_3988_4052]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_3799_4052 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 3799 4052 =
    (13, 2760210324736895666256027551067523801593050108679533174159238370677960515303377527428769382400, 2751085238649648402335606731336697058169250291338070127951599767029437515402856790800000000000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 3925) (by decide) (by decide), moment_second_3799_3925, moment_second_3925_4052]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_3546_4052 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 3546 4052 =
    (30, 42620586166287580270496796293589897111956498418151347161830011810507402746339268111567078276735384454402608291943294644014133526579508774640354898960399282010714485572143620794931755446977290616688087255744512000000, 42283252482200259253277781406956862139798993892181542057062268961757525193884127971665925438156767455579057826268084072650804662952543503627590422322239784072577833401113999099425631036969280000000000000000000000000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 3799) (by decide) (by decide), moment_second_3546_3799, moment_second_3799_4052]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_3040_4052 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 3040 4052 =
    (60, 473516914590994132605501532352924566967545245015159737505750601992298238775612542019031699485924690949437834506320536053839335594806862272837134951659260848869578405360178128234878832233919430087789001466199305504015276177500479372908595244345253717479248344369313165711143545188207930143573007400321754838002689506293246901647569710664311311242831363701965357442149787429026265217959367698344637386035560448000000000000000000, 465503988171533296521747036900497998070478608402641299550691682631506204302324596578904567804678629830605810735242965348212351263951201810816314586718810829510717715784518352065239372057053582870363343035701809692038054552755177250349887003699725811546277716057506259851162306473366450883221964581601029320590498562679739376711830137019041872975152180479820319632807133494235651748397056000000000000000000000000000000000000000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 3546) (by decide) (by decide), moment_second_3040_3546, moment_second_3546_4052]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_2028_4052 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 2028 4052 =
    (115, 26357916085173685128846527118601576959242119859627288178988142727520034271978118707585346066556039094073320367151248538438350824424919235273988480374184052932045922037724357976569318397672003494258307112950656254714354215896219158832900735606954183258904735374222349342659160616188460436816619099201930986160829525996111789910942227550791195286762232892371560580323551394503803428525536623379464221531773911211171461868959978541663055408306712307246746319152069854096012513086622350147121441446045494931203246951976556957588699058576696185626577739730652570036957505647872262693570234454947271139897782982310840152393054294161453039756823727457371145913512866630130326329842160012247566991977617914562721829446489986274611144098682289179095765969283851537174763801673728000000000000000000000000000000, 25344528325405206814203095452631969788061867190252022744523288514371345424648449644999042978642638715830265011045947510044441159291095348781142187315916788281782086579662630626129194866524664636640872655021175715797868189057358059161238700151247186062302182737397955974728404735039193201630672680669875329498902364019664893152560110271179550388245666600930535803454773616386374392690773061835233971930887546688493767733106502883740442038755232757405957449970611335674316065343707501207062243762505325236411030780044672707761260692372568712817497072004308086139772457472155557145557751387228354409488140579358841489033499304794625598183227985815800573989302808646896247808080306584235290366925367613954426386057508460555141120000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 3040) (by decide) (by decide), moment_second_2028_3040, moment_second_3040_4052]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_second_5_4052 : moment (phaseQual secondCase) numeratorSwitch denominatorSwitch 5 4052 =
    (256, 189445259612870790619141762328139136745932050933661959153244093083607445918760989152420329519909811139886659473177227775960434423862358551558704368607191859552474528215990361695532620633284279663553584197239924353346538304813126496731116901208939038181296501508203358359620417459206563316080268638407653064632130297088060386848513497346090937573856704479628767706071347080417574486812769950100490537821163544910545762217997302107645808842072669932185575897900473828205052641519317068553814146340634482675420138419021305324305018043139308144173539991287262886642106115799646358573907827181714062013311751932940122874070350347858589213961836703002297967560424992094553994883159255205832420591820104641979921737022826977830154651856114969251257360700271062720673738651433629648452049694963433964180077991038870106916035229594848918178967761442817909214922834426880411902327144670002065108323557163551627634478952757689499242580585145954723986807309894047625121390601251256427481787833073977600127260894108049838065509460000828420769641820703889095853705710154459179952580492866148879409504225736891755604091234995900996763695469632795467392417558350709900957987669093157200816401980077899790374968077598237110106660107712851627029331076462041269561042467569670950920436472220091981221859473530594142847762503670365893464020627430115484639492783872449053878914811772638069239917772860852854896617265346005874982930064107903117497064632904697789069026797164258341111707673182372349839222863535235332571482831216205100637749248000000000000000000000000000000000000000000000000000000000000000000000000000000, 115028876252485971423332578599398560815758047526033611725397915767667738766438782681001451406564127492824089783457464058537616422869038181369796315037075493662174217242777279797145867379960077723612882762052350438384959595110462919469004703216007875619487674599680838751421790154367717101325313542227106373485442594250317604209587684309495497670154099578702496790649373913464095407697020639572181552096810971610683595256918551722454112201498477947406186575593041444093706795109332361578378476507905226886472734463722468889243038558070213001175032696664463886195014829720527402815006136744759832205482325965593219858326582779341842313724923699974416316501764156591940735872220851932296569206516237428655763103277612142420427376431073416152809358882304662178288501705151356224045972944652511668694446661907947424055830305319229691488469160568732626340358491544523138961024883532756112895890203553743537760006442854556403767937592060280238533612598541254773662977497454447252205019807304036107240136562512592648843560264137997708381437786961192879852563182169066233115709130436077453944845247089889304400243070479137635700848727987081691204967360321465810317802856776910236702358703701265934360807336309980677535712452212851671398960376394700213640377352785889411521128391206427471709436788685426133471539244412428313738217076108379574348138984460187412730003809310181237775031184006249438866828934148675404759685767929124430085535825920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  rw [moment_split (phaseQual secondCase) numeratorSwitch denominatorSwitch (m := 2028) (by decide) (by decide), moment_second_5_2028, moment_second_2028_4052]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_5_68 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 5 68 =
    (6, 688192076017008640, 538329383074600000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_68_131 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 68 131 =
    (6, 677599233109959275315200, 636619439826381810760000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_5_131 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 5 131 =
    (12, 466318422941475851374866420083697123328000, 342710950295033557519901644162696000000000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 68) (by decide) (by decide), moment_third_5_68, moment_third_68_131]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_131_194 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 131 194 =
    (5, 15916223519784443972480, 15443909174064204500000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_194_257 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 194 257 =
    (5, 273180689346242467328000, 267073656662355716245280) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_131_257 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 131 257 =
    (10, 4348004912923592037918093942464052931133440000, 4124661296278628997160998843782390079760000000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 194) (by decide) (by decide), moment_third_131_194, moment_third_194_257]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_5_257 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 5 257 =
    (22, 2027554793936318472870570480587351901572485595753154880607042769468595418504888320000000, 1413566592492793904120326182366813080008553706079776154924534861856632960000000000000000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 131) (by decide) (by decide), moment_third_5_131, moment_third_131_257]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_257_320 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 257 320 =
    (5, 4239655932730181784009728, 4167373771160190246500000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_320_383 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 320 383 =
    (5, 28807161465857576683481600, 28401032893341900448196000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_257_383 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 257 383 =
    (10, 122132453013839355004663828352252460525151309004800, 118357719553570844923144201908690977720314000000000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 320) (by decide) (by decide), moment_third_257_320, moment_third_320_383]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_383_446 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 383 446 =
    (5, 170871689264073986384873600, 168853095305546608020615200) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_446_510 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 446 510 =
    (4, 2666244562860413824000, 2643997721343997330000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_383_510 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 383 510 =
    (9, 455585712447111411737372919501696229932646400000, 446447199229746044213130477167607413757416000000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 446) (by decide) (by decide), moment_third_383_446, moment_third_446_510]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_257_510 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 257 510 =
    (19, 55641800619223361889386613548690343733675863244279923938046273234726321593246380697814302720000000, 52840472401911452033521084154977817694226898885983697051116441234793552668691348624000000000000000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 383) (by decide) (by decide), moment_third_257_383, moment_third_383_510]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_5_510 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 5 510 =
    (41, 112816799588755141119959345267482249113071211463496832409070984561677121423882862474341416821904572589514664105908474894619186810791500223726272080026345046056827932272230400000000000000, 74693526518879488227296162517585738476791522898526706304957589649349851866196563918748517410201289268189634339966509545243506490167903159489350562169047040000000000000000000000000000000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 257) (by decide) (by decide), moment_third_5_257, moment_third_257_510]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_510_573 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 510 573 =
    (4, 7867369528401301629568, 7809992776397286077200) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_573_636 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 573 636 =
    (5, 6950759093372773662939011840, 6893938783403161153827456800) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_510_636 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 510 636 =
    (9, 54684190290459217211552413012668669339591646085120, 53841612099303783202671444719335612877724464960000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 573) (by decide) (by decide), moment_third_510_573, moment_third_573_636]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_636_699 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 636 699 =
    (4, 39302067011244720415936, 39067444227665934034000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_699_763 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 699 763 =
    (6, 25402088776422160272519900302233600, 25196172225262076203681709538280000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_636_763 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 636 763 =
    (10, 998354595316531149586968371881242825288569458701834649600, 984350053161091631156886610560300987994403077821520000000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 699) (by decide) (by decide), moment_third_636_699, moment_third_699_763]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_510_763 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 510 763 =
    (19, 54594212667643593780128028518583734531121621316683668749379156764902162185659314422961466602197406973952000, 52998993732228553375843354781015589609233053151159750524924410686878493738253540925710884373939200000000000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 636) (by decide) (by decide), moment_third_510_636, moment_third_636_763]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_763_826 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 763 826 =
    (4, 163991729162637573809920, 163172234269133642784400) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_826_889 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 826 889 =
    (5, 222555441722438947686389571200, 221267171407058512801954148000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_763_889 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 763 889 =
    (9, 36497251722617378207964089000882722302639339106304000, 36104658728901100771994349203916874010099849691200000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 826) (by decide) (by decide), moment_third_763_826, moment_third_826_889]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_889_952 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 889 952 =
    (3, 611982359315593280, 609995056557521000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_952_1016 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 952 1016 =
    (4, 933094001765096477025280, 929340098940138764491600) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_889_1016 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 889 1016 =
    (7, 571037068663432102437892743736372758118400, 566892866214162107595029457647721323600000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 952) (by decide) (by decide), moment_third_889_952, moment_third_952_1016]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_763_1016 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 763 1016 =
    (16, 20841283637954825381263957494247708659607184929222049420628503306221782289510829416618393600000, 20467473470510911854571426193976981090023220107878307562899461374132668088545115272320000000000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 889) (by decide) (by decide), moment_third_763_889, moment_third_889_1016]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_510_1016 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 510 1016 =
    (35, 1137813471197186490322845628908926229098420665375069638210463975629950351403613355068449493672474056260626024074713816289431847909178690276231480033712594960844196028310707650758849781319283507200000000, 1084755498178162014374705085886241565516235550253641289150436026320908651769838308614920697611046695101857015351595675670980519854716142019805337172692189458063544317337499719122944000000000000000000000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 763) (by decide) (by decide), moment_third_510_763, moment_third_763_1016]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_5_1016 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 5 1016 =
    (76, 128364474349438808447158250379304797032484526286256228727460662966797082378808572684565582586657116806849330279334883531186938606223849621921053873642376014773221130709103029904345002842440214982347912312011162530577982649879548112051844962842136580364054842483060008933312945888054378480092193167608974008737135381890312307227906594424372504394424144344187278458880000000000000000000000, 81024213569670874799339808880520026204679856800814716006853741682544842680321886466304339915265524408187759232162475692708823376158582196796662860436166317821585847684600820229226268144272070405097450760681026827213093253851998166775763648745454578017579968222835609193327606818513353174955809657012946314773136962475802013093079285760000000000000000000000000000000000000000000000000000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 510) (by decide) (by decide), moment_third_5_510, moment_third_510_1016]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_1016_1079 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 1016 1079 =
    (5, 1523092654937848984199104294400, 1515814523680433939674470887840) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_1079_1142 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 1079 1142 =
    (5, 2843867466333488995334422292480, 2831098104094406579802133700000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_1016_1142 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 1016 1142 =
    (10, 4331473649589247617481441951711141210655543882895860826112000, 4291419624150442493304715077640703919152727228165384208000000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 1079) (by decide) (by decide), moment_third_1016_1079, moment_third_1079_1142]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_1142_1205 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 1142 1205 =
    (3, 2636131665461829488, 2629416379867782440) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_1205_1269 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 1205 1269 =
    (4, 5339628520181718143920000, 5322346287064636047619600) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_1142_1269 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 1142 1269 =
    (7, 14075963823854116658878259784166883912960000, 13994664506536228502798690508543692679824000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 1205) (by decide) (by decide), moment_third_1142_1205, moment_third_1205_1269]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_1016_1269 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 1016 1269 =
    (17, 60969666395595612075064109646551045776826726493908298238375252838863849407225839950657148703211520000000, 60056977896751239485184749662310425172947840122575019877367192606785024743322026895120089819392000000000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 1142) (by decide) (by decide), moment_third_1016_1142, moment_third_1142_1269]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_1269_1332 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 1269 1332 =
    (5, 14411874130173476722637670318080, 14356832332370645764241452052000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_1332_1395 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 1332 1395 =
    (1, 1908542, 1907162) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_1269_1395 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 1269 1395 =
    (6, 27505667076149547611176344584209039360, 27380805064668665517022256178396424000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 1332) (by decide) (by decide), moment_third_1269_1332, moment_third_1332_1395]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_1395_1458 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 1395 1458 =
    (5, 35900129866320637876219509248000, 35774950353439733910808977812000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_1458_1522 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 1458 1522 =
    (4, 22520843287899352026265600, 22459931370608559359464720) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_1395_1522 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 1395 1522 =
    (9, 808501198734642199442689721118340332458838438104268800000, 803502929725184847939802785679515750291747090676792640000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 1458) (by decide) (by decide), moment_third_1395_1458, moment_third_1458_1522]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_1269_1522 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 1269 1522 =
    (15, 22238364803062890228754992982638165739675759163084197188146525476791926643604895163219968000000, 22000557087695452114739810380109239201692489675531532606813085417502135266139386765519360000000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 1395) (by decide) (by decide), moment_third_1269_1395, moment_third_1395_1522]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_1016_1522 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 1016 1522 =
    (32, 1355865683226299730058082106454058556796311273019656506645898725254056923192880176103191370986222735589145869698749293036662734578455807041487459693176343174342943836737882699825791631360000000000000, 1321286970731939588414993274565564198736405513052951865398530187697926441696828712771264020345200458296992880607984742848543331772196856827965127091746562542713805372956054995479429120000000000000000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 1269) (by decide) (by decide), moment_third_1016_1269, moment_third_1269_1522]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_1522_1585 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 1522 1585 =
    (5, 82240277252155067119756430336000, 81976282861294819824504845732000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_1585_1648 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 1585 1648 =
    (4, 46040436184745530157771680, 45926539526599449175685200) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_1522_1648 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 1522 1648 =
    (9, 3786378236643624851074368489436330249329131284913684480000, 3764886995072953533396110149081362688133300391395566400000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 1585) (by decide) (by decide), moment_third_1522_1585, moment_third_1585_1648]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_1648_1711 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 1648 1711 =
    (5, 175524634751322372100492683776000, 175002251308945911007383882500000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_1711_1775 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 1711 1775 =
    (4, 85755004314692866751403520, 85558700456978829360365200) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_1648_1775 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 1648 1775 =
    (9, 15052115810434539520153901464262052824561138339533291520000, 14972965199039034454697996317543801987681686793889000000000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 1711) (by decide) (by decide), moment_third_1648_1711, moment_third_1711_1775]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_1522_1775 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 1522 1775 =
    (18, 56993003720068757938637693734325755524627458378095379123141239222775854720920067429645083590688450585139609600000000, 56371521955541978032536292234038905018250473100116411090728068782559227460514515641377029301585213729600000000000000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 1648) (by decide) (by decide), moment_third_1522_1648, moment_third_1648_1775]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_1775_1838 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 1775 1838 =
    (5, 350357212445914561386826011937280, 349383998370209120780695553309600) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_1838_1901 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 1838 1901 =
    (3, 43242737876853842240, 43173585957590527400) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_1775_1901 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 1775 1901 =
    (8, 15150405101063877992217003841765391020940073894707200, 15084160085842892208249918246610601548574679483040000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 1838) (by decide) (by decide), moment_third_1775_1838, moment_third_1838_1901]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_1901_1964 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 1901 1964 =
    (2, 14237226900544, 14222583008980) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_1964_2028 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 1964 2028 =
    (5, 1033609748501981423064333679232000, 1031032605388206517017821079860000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_1901_2028 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 1901 2028 =
    (7, 14715736516036928322936889782684799262302208000, 14663946815098687205812967310278511677142800000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 1964) (by decide) (by decide), moment_third_1901_1964, moment_third_1964_2028]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_1775_2028 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 1775 2028 =
    (15, 222949369578477858870833316402166964420601254582873564063320065688887944000807614117658073497600000, 221193321249234619398462029550342557381651721757542981701293160545527544266095427688258112000000000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 1901) (by decide) (by decide), moment_third_1775_1901, moment_third_1901_2028]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_1522_2028 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 1522 2028 =
    (33, 12706554249773172981635827684015324867174014411383726620881147588277212650674012263449190516041765618236291017227532075994921764992607732520482493464527009400245396559986034833246774597316312673770536960000000000000, 12469004165220479295427299412966078960840473021638428616430067615129661305468804186069867105447577471582015494117221176475036416940211729485272909940683155659061052549220593941892347850974515200000000000000000000000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 1775) (by decide) (by decide), moment_third_1522_1775, moment_third_1775_2028]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_1016_2028 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 1016 2028 =
    (65, 17228380859320745576514853003644824990298723501897097641159775844969403464182296313172256344910571837930933739329487366172528922047760715412676719284354525167273484021822283985487320075575007708317245982928805230279869170667052914286716744591447028863759214887401952632887702350351781319601667261463030001617282050674120763165011753882042127532032665606034081467933799536870238501575065600000000000000000000000000, 16475132741508104246839185710394822983631102432508025401914545785886039853588175659407813024219944710558783644382566292149544617377292072650679285718800233730597016644923160115590776919438892343622668552303943757988765847777958182237728742492986143297990645053015295485974749579101053413255165467308028929986310143880246407232125456922960831607407739496134739590026964762624000000000000000000000000000000000000000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 1522) (by decide) (by decide), moment_third_1016_1522, moment_third_1522_2028]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_5_2028 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 5 2028 =
    (141, 2211512052898640382172025524850979356323237562970972729398414060501701394421101314341243669731671769927046752722692413732161851282689322739046257919182991395958564317966929989258678757134510178597837580139182719079750805787675727985297047129955528733070084236993300138006137710324965684198809428248595249725385230410929742884461529574425270991157455653435035632302099429642514302453634913451251507863628432235248037407435187608991111190309701836607393953211837609776726223889629907925773199693061212173515714349454492239086443474101803531920362172285678480463132716986883730766103105588069363644033173261423717217282984608452723720233864984765511207008441564555820988890116213367346805550899902616355362309932272186123243494340261570781985138202902528000000000000000000000000000000000000000000000000, 1334884673836629861012270041003863105002666004643950565791921377806017184363557887089198971397374510421606489339918694824254984087712471545639739479417493940120254811971491651095748365028024957282215409997631658382498774635992868561271854741455231030999681630475371542561001879747756558820823552723115098919603183734377165362263660304278014166281443001592102343933945598796169744421722513697141250669216036665456697302056377585715272277874298504913567481740027884641703578761303158109099466595010102729206006836201472249350678420219684343595039819302596224097576773414223131148145228922757535269227147044346479295574010093004612178690210680912725296193024969521945238060098736154158908387871461357729863434240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 1016) (by decide) (by decide), moment_third_5_1016, moment_third_1016_2028]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_2028_2091 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 2028 2091 =
    (3, 75397068097586733680, 75287147247705477800) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_2091_2154 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 2091 2154 =
    (4, 426024234923029077590015488, 425225854474824098199010000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_2028_2154 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 2028 2154 =
    (7, 32120978251713911683691067763462081654531235840, 32014041519377463135850872439809891536978000000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 2091) (by decide) (by decide), moment_third_2028_2091, moment_third_2091_2154]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_2154_2217 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 2154 2217 =
    (2, 22193417358040, 22172985792724) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_2217_2281 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 2217 2281 =
    (4, 646247623926466399052723200, 645097903915830399895172176) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_2154_2281 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 2154 2281 =
    (6, 14342443234441745401297520480011414528000, 14303746658441739503192392157365828047424) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 2217) (by decide) (by decide), moment_third_2154_2217, moment_third_2217_2281]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_2028_2281 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 2028 2281 =
    (13, 460693307209944635959300792712179070963326733469442734635157634610093936318370283520000, 457920739406010497365895532596258849830148626799598310262171790268279884033644672000000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 2154) (by decide) (by decide), moment_third_2028_2154, moment_third_2154_2281]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_2281_2344 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 2281 2344 =
    (5, 4196977665037132225727383134964736, 4187879116561411910204273740916000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_2344_2407 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 2344 2407 =
    (5, 5682543866683988811900873867299840, 5670592254385917751283475840548000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_2281_2407 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 2281 2407 =
    (10, 23849509689066444158221320263823820873601436562717259188141938442240, 23747754880677682384618107723385181646053474197004047479461968000000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 2344) (by decide) (by decide), moment_third_2281_2344, moment_third_2344_2407]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_2407_2470 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 2407 2470 =
    (2, 36174583149736, 36145105927300) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_2470_2534 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 2470 2534 =
    (3, 243801803370500561888, 243509456832837926600) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_2407_2534 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 2407 2534 =
    (5, 8819428608081759157049364838861568, 8801675111522213626029902336180000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 2470) (by decide) (by decide), moment_third_2407_2470, moment_third_2470_2534]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_2281_2534 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 2281 2534 =
    (15, 210339048040475698230070322124389832799601554805750645541635122097552257721397257468096223576923832320, 209020023087790933044164331194146234464658570634965586965768266143300213414927521412660402240000000000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 2407) (by decide) (by decide), moment_third_2281_2407, moment_third_2407_2534]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_2028_2534 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 2028 2534 =
    (28, 96901791677158174139628694756876130421998948033244445302184462445543530104025919885034636509712260260681258043153704212642295705944704842737795182605894714033622567139360545163339366400000, 95714603523022609470388214206208663926699858480727495765493550086688505084503506830992234123566122186449637091965497683176293353125410658576760708252094806042476040752865280000000000000000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 2281) (by decide) (by decide), moment_third_2028_2281, moment_third_2281_2534]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_2534_2597 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 2534 2597 =
    (4, 1847103804524570486615290240, 1844221470032670469975450000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_2597_2660 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 2597 2660 =
    (2, 48022557688336, 47986099840900) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_2534_2660 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 2534 2660 =
    (6, 88702649009126088485225263096766102640640, 88496995589719092557091069471905905000000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 2597) (by decide) (by decide), moment_third_2534_2597, moment_third_2597_2660]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_2660_2723 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 2660 2723 =
    (7, 1063874052102116359845478601336033658702022246400, 1061114871812229421876935515513040084520653200000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_2723_2787 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 2723 2787 =
    (3, 432001319925226832000, 431530374980742653960) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_2660_2787 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 2660 2787 =
    (10, 459594994742313809018169452078645878625598827898384276630195404800000, 457903298530774035733908842979207211546228769600944933800766672000000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 2723) (by decide) (by decide), moment_third_2660_2723, moment_third_2723_2787]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_2534_2787 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 2534 2787 =
    (16, 40767293504978611838576714916765505429336783809659788915643342451844081498550873087886070201176473731072000000, 40523066190595734874940388910985269656736769932477203821591631393933524152475570164468254043998160000000000000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 2660) (by decide) (by decide), moment_third_2534_2660, moment_third_2660_2787]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_2787_2850 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 2787 2850 =
    (4, 3848247132666539313232382848, 3842768047823921847115498000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_2850_2913 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 2850 2913 =
    (2, 66392527681912, 66346042414900) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_2787_2913 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 2787 2913 =
    (6, 255494854282401692081247591675097548645376, 254952451891548390515587583527136120200000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 2850) (by decide) (by decide), moment_third_2787_2850, moment_third_2850_2913]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_2913_2976 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 2913 2976 =
    (3, 655612328230372452464, 654945565285114929800) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_2976_3040 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 2976 3040 =
    (2, 84120649536280, 84065133039940) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_2913_3040 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 2913 3040 =
    (5, 55150534894731731596377467943393920, 55058086079611895371410153696212000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 2976) (by decide) (by decide), moment_third_2913_2976, moment_third_2976_3040]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_2787_3040 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 2787 3040 =
    (11, 14090677876525993506841779129784350570156798554324060665824262941543954513920, 14037194042452981882843236709781281967360848992421947757902883116682400000000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 2913) (by decide) (by decide), moment_third_2787_2913, moment_third_2913_3040]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_2534_3040 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 2534 3040 =
    (27, 574438800676443953362156385552697064103631407761404956336829709838049821074122232711477448567576606915223801047661000667376325148238451693232835381401082137082595183276918560522240000000, 568830143312558300838722006016075882684282610347987470328417531334335989844418996363694284179038885134996221303314042511054316552019519363046981698684916358690904384000000000000000000000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 2787) (by decide) (by decide), moment_third_2534_2787, moment_third_2787_3040]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_2028_3040 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 2028 3040 =
    (55, 55664148994425360012932317610359051527783674035578340572747146825264855240866863080951349715067912429489325127733282489330249522820283870242054286292297290947579692556009714246526455642844574730549752553202429612298082810349701466720737752027236171422366930334842341892796251217523434080593305236498515170399429758669140047350044595337867609218604440902734708736000000000000, 54445351639105648579881984101923633297359386577996277277117679168981509688568330930039240451607556346187598398860498958511866095176617721433635992115753366588381570766036596251167017703789434609912591810076489665635929571390131055758516333853583466916133254610872411974109452088116570566331648977765209484949811032733892413367522513387520000000000000000000000000000000000000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 2534) (by decide) (by decide), moment_third_2028_2534, moment_third_2534_3040]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_3040_3103 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 3040 3103 =
    (4, 7777773940953497626953808000, 7767631651758034296740421520) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_3103_3166 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 3103 3166 =
    (3, 942851823196115818160, 941949235927965435080) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_3040_3166 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 3040 3166 =
    (7, 7333288340635244095693194527215648524447553280000, 7316714699343360496183226387401824281629394921600) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 3103) (by decide) (by decide), moment_third_3040_3103, moment_third_3103_3166]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_3166_3229 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 3166 3229 =
    (4, 10695050084313700558175577760, 10681647360100093502644781200) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_3229_3293 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 3229 3293 =
    (3, 1203642215882513840960, 1202535921545642370440) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_3166_3293 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 3166 3293 =
    (7, 12873013782457809023856444499097963459044753049600, 12845064651803543978158241190634226023263147728000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 3229) (by decide) (by decide), moment_third_3166_3229, moment_third_3229_3293]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_3040_3293 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 3040 3293 =
    (14, 94401521879734653455676686750906124698834712101241762020506398710107465571706363684538482688000000, 93983673351866794857632225214491764811709221647768421118577477728811021687788772208433778124800000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 3166) (by decide) (by decide), moment_third_3040_3166, moment_third_3166_3293]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_3293_3356 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 3293 3356 =
    (5, 160111007581563998011830836256074240, 159869743495312251092550601523300000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_3356_3419 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 3356 3419 =
    (3, 1479146786637966027008, 1477833139981052068520) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_3293_3419 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 3293 3419 =
    (8, 236827682369637403899568121742360614659862524199893073920, 236260805017642678367098133823161018225903727976516000000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 3356) (by decide) (by decide), moment_third_3293_3356, moment_third_3356_3419]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_3419_3482 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 3419 3482 =
    (3, 1702308406313795282720, 1700831532297429170600) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_3482_3546 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 3482 3546 =
    (5, 291921696546385064280443956245920000, 291507428300778877412331486214209440) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_3419_3546 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 3419 3546 =
    (8, 496940758016296115137325036969193103820823776246502400000, 495805025952896707485695586232299550161019727673890464000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 3482) (by decide) (by decide), moment_third_3419_3482, moment_third_3482_3546]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_3293_3546 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 3293 3546 =
    (16, 117689327996010218858604992170272553464641297635017789366048509087089497606695007634512081376593244384657408000000, 117139294563424596798097664733072622820851146051393559465864645384791144378044192493827588796556148343424000000000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 3419) (by decide) (by decide), moment_third_3293_3419, moment_third_3419_3546]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_3040_3546 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 3040 3546 =
    (30, 11110051671826626771796713518258333838116333923992478902215552661288728346252039704887505945075255644556159003584857011005646501538977743773271498063279330673628248096574214611301558311662299018952704000000000000, 11009181196917003195545534336911674848348314488301417598301636521545002162266363096088686629000987227822728979019670777440672623818131160833528393773554386433636208178256410803781705486513089131315200000000000000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 3293) (by decide) (by decide), moment_third_3040_3293, moment_third_3293_3546]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_3546_3609 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 3546 3609 =
    (4, 26647119279889127881220423680, 26617323929189942392560610000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_3609_3672 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 3609 3672 =
    (4, 30246263677339326142428767488, 30212975417044603131178210000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_3546_3672 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 3546 3672 =
    (8, 805975795981038989413049285530688262259081485995569315840, 804188553540128794220906440634363143947048136308100000000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 3609) (by decide) (by decide), moment_third_3546_3609, moment_third_3609_3672]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_3672_3735 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 3672 3735 =
    (6, 6700088175102128984039996933382534021790720, 6689250658838488195093865684750404308040000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_3735_3799 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 3735 3799 =
    (3, 2859398758422642035600, 2857123297000305343400) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_3672_3799 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 3672 3799 =
    (9, 19158223809209253045144422085346250736543681476381644657989632000, 19112013896842086101001786733725587602937573424482791580936000000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 3735) (by decide) (by decide), moment_third_3672_3735, moment_third_3735_3799]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_3546_3799 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 3546 3799 =
    (17, 15441064684210320569152111633337060376213282218134796871305924941958780582157737786821060198550010064052248720053370880000, 15369662810940277512300562061293503559319712277275555111143081841297729078466311021021130744733080021382381600000000000000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 3672) (by decide) (by decide), moment_third_3546_3672, moment_third_3672_3799]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_3799_3862 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 3799 3862 =
    (3, 3213587656805180505344, 3211079625820611233000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_3862_3925 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 3862 3925 =
    (4, 53351968376913721790333228800, 53297268520683967689114538000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_3799_3925 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 3799 3925 =
    (7, 171451227042310256581253582172532026379339174707200, 171141773058658516946964583991784691706405354000000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 3862) (by decide) (by decide), moment_third_3799_3862, moment_third_3862_3925]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_3925_3988 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 3925 3988 =
    (3, 3783677394239974928384, 3780803674484676905000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_3988_4052 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 3988 4052 =
    (3, 4254881586395582830688, 4251712532090940236840) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_3925_4052 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 3925 4052 =
    (6, 16099099273612889601906395365560292797448192, 16074890364181976620562652242691578180200000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 3988) (by decide) (by decide), moment_third_3925_3988, moment_third_3988_4052]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_3799_4052 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 3799 4052 =
    (13, 2760210324736895666256027551067523801593050108679533174159238370677960515303377527428769382400, 2751085238649648402335606731336697058169250291338070127951599767029437515402856790800000000000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 3925) (by decide) (by decide), moment_third_3799_3925, moment_third_3925_4052]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_3546_4052 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 3546 4052 =
    (30, 42620586166287580270496796293589897111956498418151347161830011810507402746339268111567078276735384454402608291943294644014133526579508774640354898960399282010714485572143620794931755446977290616688087255744512000000, 42283252482200259253277781406956862139798993892181542057062268961757525193884127971665925438156767455579057826268084072650804662952543503627590422322239784072577833401113999099425631036969280000000000000000000000000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 3799) (by decide) (by decide), moment_third_3546_3799, moment_third_3799_4052]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_3040_4052 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 3040 4052 =
    (60, 473516914590994132605501532352924566967545245015159737505750601992298238775612542019031699485924690949437834506320536053839335594806862272837134951659260848869578405360178128234878832233919430087789001466199305504015276177500479372908595244345253717479248344369313165711143545188207930143573007400321754838002689506293246901647569710664311311242831363701965357442149787429026265217959367698344637386035560448000000000000000000, 465503988171533296521747036900497998070478608402641299550691682631506204302324596578904567804678629830605810735242965348212351263951201810816314586718810829510717715784518352065239372057053582870363343035701809692038054552755177250349887003699725811546277716057506259851162306473366450883221964581601029320590498562679739376711830137019041872975152180479820319632807133494235651748397056000000000000000000000000000000000000000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 3546) (by decide) (by decide), moment_third_3040_3546, moment_third_3546_4052]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_2028_4052 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 2028 4052 =
    (115, 26357916085173685128846527118601576959242119859627288178988142727520034271978118707585346066556039094073320367151248538438350824424919235273988480374184052932045922037724357976569318397672003494258307112950656254714354215896219158832900735606954183258904735374222349342659160616188460436816619099201930986160829525996111789910942227550791195286762232892371560580323551394503803428525536623379464221531773911211171461868959978541663055408306712307246746319152069854096012513086622350147121441446045494931203246951976556957588699058576696185626577739730652570036957505647872262693570234454947271139897782982310840152393054294161453039756823727457371145913512866630130326329842160012247566991977617914562721829446489986274611144098682289179095765969283851537174763801673728000000000000000000000000000000, 25344528325405206814203095452631969788061867190252022744523288514371345424648449644999042978642638715830265011045947510044441159291095348781142187315916788281782086579662630626129194866524664636640872655021175715797868189057358059161238700151247186062302182737397955974728404735039193201630672680669875329498902364019664893152560110271179550388245666600930535803454773616386374392690773061835233971930887546688493767733106502883740442038755232757405957449970611335674316065343707501207062243762505325236411030780044672707761260692372568712817497072004308086139772457472155557145557751387228354409488140579358841489033499304794625598183227985815800573989302808646896247808080306584235290366925367613954426386057508460555141120000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 3040) (by decide) (by decide), moment_third_2028_3040, moment_third_3040_4052]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_third_5_4052 : moment (phaseQual thirdCase) numeratorSwitch denominatorSwitch 5 4052 =
    (256, 58290849111652550959735926870196657460286784902665218200998182487263829513464919739206255236895326504580510607131454700295518284265341092787293651879135956785376777912612418983240806348702855281093410522227669031798934863019423537455728277295058165594245077387139494879883205372063557943409313427202354789117578552950172426722619537644951057715032832147578082371098876024743869072865467676953997088560358013818629465297845323725429479643714667671441715660892453485601554658929020636478096660412502917746283119513545017022863082474812094813591858458857619349736032651015275802638125485286681249850249769825520037807406261645494950527372872831693014759249361536029093536887125924678717667874406186043686129765237792916255432200571112298231156110984698788529438073431210347584139092213834902758209254766473498494435703147567645820978143926597790125912283949054424742123792967590769866187176479127246654656762754694673692074640180044909145842094556890476192345043261923463516148242410176608492346849505879399950174002910769485667929120560216581260262678680047525901523870920881891962895232069457505155570489610767969537465752452194706297659205402569449200294765436644048369481969840023969166269220946953303726186664648527031269855178792757551159864936143867591061821672760683105224991341376470952043953157693437035659527390962286189379889074702729984324270435326699273252073820853187954724583574543183386423071670788956277882306789117816830088944315937589002566495910053286883799950530111856995486945071640374216954042384384000000000000000000000000000000000000000000000000000000000000000000000000000000, 33832022427201756300980170176293694357575896331186356389822916402255217284246700788529838648989449262595320524546312958393416594961481818049940092657963380488874769777287435234454666876458846389297906694721279540701458704444253799843824912710590551652790492529317893750418173574814034441566268688890325403966306645367740471826349318914557499314751205758441910820779227621607086884616770776344759280028473815179612822134387809330133562412205434690413584286939129836498149057385097753405405434267030949084256686606977196732130305458255945000345597851960136437116180832270743353769119451983752891825141860578115652899507818464512306562860271676463063622500518869585864922315359074097734285060740069831957577383316944747770713934244433357692002752612442547699496618148573928301189992042544856373145425488796455124722303030976244026908373282520215478335399556336624452635595553980222386145850059868748099341178365545457765814099291782435364274591940747427874606758087486602133001476413912951796247098988974291955542223607099411090700422878517997905838989171226195950916385038363552192336719190320555677764777373670334598735543743525612262119108047153372297152294957875561834324223148147431157164943334208817846334033074180250491587929522469029474600110986113496885741508350354831609326304937848654745138688013062478915805357963561288110102393818958878650802942296855935658169126818825367482019655568867257471988142872920330714731039948800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  rw [moment_split (phaseQual thirdCase) numeratorSwitch denominatorSwitch (m := 2028) (by decide) (by decide), moment_third_5_2028, moment_third_2028_4052]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_5_82 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 5 82 =
    (9, 4276147861103177305633587200, 3044724345492312964520000000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_82_160 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 82 160 =
    (4, 51791701267271680, 50125212058090000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_5_160 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 5 160 =
    (13, 221468972596938511928813215634389515370496000, 152617453476231468946561938348966800000000000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 82) (by decide) (by decide), moment_fourth_5_82, moment_fourth_82_160]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_160_238 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 160 238 =
    (5, 93854521106442955328000, 91514278994444030660000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_238_316 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 238 316 =
    (5, 2615013466186066056167936, 2568163431050675542676000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_160_316 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 160 316 =
    (10, 245430836555792688139362596591396750513963008000, 235023624732500147467901113302604282446160000000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 238) (by decide) (by decide), moment_fourth_160_238, moment_fourth_238_316]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_5_316 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 5 316 =
    (23, 54355315215618545642399887202169894282648389170486053735666094169405843851482358611968000000, 35868707113427624872179537491558427340562817544373652027863838369612627488000000000000000000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 160) (by decide) (by decide), moment_fourth_5_160, moment_fourth_160_316]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_316_394 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 316 394 =
    (4, 235834314088068577024, 233173781164035898000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_394_472 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 394 472 =
    (6, 40885859955686966680022127769600, 40320824549521350501755094760000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_316_472 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 316 472 =
    (10, 9642288738550265692423770859256416375901386925670400, 9401759119863577699801662780930635105031694480000000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 394) (by decide) (by decide), moment_fourth_316_394, moment_fourth_394_472]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_472_550 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 472 550 =
    (5, 1428291150888865274849408000, 1414619605142072176842644000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_550_628 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 550 628 =
    (4, 15734283564500819581120, 15628993680249019704400) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_472_628 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 472 628 =
    (9, 22473137980752633060578947092152306185639976960000, 22109080868721809709888448963970739734194433600000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 550) (by decide) (by decide), moment_fourth_472_550, moment_fourth_550_628]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_316_628 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 316 628 =
    (19, 216692485271697371355780644610751131731568405838917599632989769164036273622078124055898288553984000000, 207864252689306625515466198273199156863200253443732544304152972937680708134842158791846528000000000000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 472) (by decide) (by decide), moment_fourth_316_472, moment_fourth_472_628]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_5_628 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 5 628 =
    (42, 11778388341798889730635978996874782578382070093691346837132623073912041176375145406454691053849442090621595027235765528504582026378372469247527321531578340529614496862670464076480512000000000000, 7455821999064249862151589545530275278003667485650662663742655825220794487236911593813287238958035545765451270265159906261428937408026953554009488262978885330161664000000000000000000000000000000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 316) (by decide) (by decide), moment_fourth_5_316, moment_fourth_316_628]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_628_706 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 628 706 =
    (4, 37849922016238672913536, 37622860632666401322640) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_706_784 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 706 784 =
    (5, 47995844688434633282418905600, 47672170407095294881429076000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_628_784 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 628 784 =
    (9, 1816638978560753994942523724892668324925200546201600, 1793563423282869780679356863090041190219753080640000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 706) (by decide) (by decide), moment_fourth_628_706, moment_fourth_706_784]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_784_862 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 784 862 =
    (4, 213772696181170826041600, 212738986931281171752400) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_862_940 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 862 940 =
    (4, 418507795706306861052160, 416647091607610342210000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_784_940 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 784 940 =
    (8, 89465539860975844943378431551029421703929856000, 88637080176467725764433302790605549388804000000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 862) (by decide) (by decide), moment_fourth_784_862, moment_fourth_862_940]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_628_940 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 628 940 =
    (17, 162526586949429579927357265428929652094159190521956834886603205955261172392309028532413634969600000, 158976224951103649700658281714545110382393358947173745675454814481469163166029348125154560000000000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 784) (by decide) (by decide), moment_fourth_628_784, moment_fourth_784_940]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_940_1018 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 940 1018 =
    (4, 933094001765096477025280, 929340098940138764491600) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_1018_1096 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 1018 1096 =
    (6, 2064170700619739365112915336394342400, 2052552651295728839451361562466760000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_940_1096 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 940 1096 =
    (10, 1926065299367535514793376528228233106004578152675773775872000, 1907519484035016780280279013674229655071377881593299216000000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 1018) (by decide) (by decide), moment_fourth_940_1018, moment_fourth_1018_1096]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_1096_1174 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 1096 1174 =
    (5, 3672256873920061319209135794560, 3656182148908555889705773028000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_1174_1252 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 1174 1252 =
    (4, 5082644779209812972770000, 5066091751775882702851600) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_1096_1252 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 1096 1252 =
    (9, 18664777228147148058930401604046357288639249594131200000, 18522554227575857133973823966862547385636797966644800000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 1174) (by decide) (by decide), moment_fourth_1096_1174, moment_fourth_1174_1252]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_940_1252 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 940 1252 =
    (19, 35949579739559596449171807072581482484533073823168860931464094533101896181184873843986004808629084515362406400000000, 35332133083196117782672044514980665375620361454286769972226153448891001288648428829689376398029553990476800000000000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 1096) (by decide) (by decide), moment_fourth_940_1096, moment_fourth_1096_1252]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_628_1252 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 628 1252 =
    (36, 5842762497336984745116717593701646640848427839073703357307259204103396677434677926499514878990375767291912232144815999823442927290654805010370938219425743237906676646250045588493229888967164504246845440000000000000, 5616969137036517383685654128466532928370521202384250300006330477640589653270922292174623575048761648519422712007435144776639976320109222335043411946555147165666235135899040457835009800768094208000000000000000000000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 940) (by decide) (by decide), moment_fourth_628_940, moment_fourth_940_1252]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_5_1252 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 5 1252 =
    (78, 68818325682533707627645146883919438238150651416299953018949648062163491325448176797623377128943766544561140485674071458899853837524166813785655684684238070973966827758012743570709057286954163832281264381838513387536521789197034830504480515670783716931164924511937853046003465084154367190802763869544649442562463265244214104377771173252229166462134502828321380366258734109073636065280000000000000000000000000, 41879122059981801468393752881329300860994086453956339164775827690027493166034432485315427462269093057715219989162839458832721521185144379306182058450223357046981104641074150544112929063369366217235447733306295797449427968304097474113475207377193112358740185372358207102827136963433234705023886168269774902934203950099796760735827842039735672700541822042112000000000000000000000000000000000000000000000000000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 628) (by decide) (by decide), moment_fourth_5_628, moment_fourth_628_1252]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_1252_1329 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 1252 1329 =
    (5, 14411874130173476722637670318080, 14356832332370645764241452052000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_1329_1407 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 1329 1407 =
    (1, 1908542, 1907162) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_1252_1407 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 1252 1407 =
    (6, 27505667076149547611176344584209039360, 27380805064668665517022256178396424000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 1329) (by decide) (by decide), moment_fourth_1252_1329, moment_fourth_1329_1407]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_1407_1485 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 1407 1485 =
    (6, 84543242397543358482398254327211622400, 84193724671772860062206384844198664000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_1485_1563 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 1485 1563 =
    (4, 29765368266684621723088000, 29687608153056138084518800) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_1407_1563 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 1407 1563 =
    (10, 2516460744422462979216691509307391979247473631493908017971200000, 2499510307001887683778462919476096039176100215969490042883200000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 1485) (by decide) (by decide), moment_fourth_1407_1485, moment_fourth_1485_1563]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_1252_1563 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 1252 1563 =
    (16, 69216931446283721295216849054136426891359178797961458384986644094560325704310958163956368146432000000, 68438604473148817301294443655073307610509217814822698985212340592262448863593525253169529676800000000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 1407) (by decide) (by decide), moment_fourth_1252_1407, moment_fourth_1407_1563]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_1563_1641 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 1563 1641 =
    (4, 44340105926842737686002240, 44229894318233841427181200) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_1641_1719 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 1641 1719 =
    (4, 61202295845356137641728000, 61056171411756096295642000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_1563_1719 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 1563 1719 =
    (8, 2713716280749058339407195296104908949509725470720000, 2700508009017942464209621972355688543809904330400000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 1641) (by decide) (by decide), moment_fourth_1563_1641, moment_fourth_1641_1719]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_1719_1797 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 1719 1797 =
    (6, 873512326519069493070383150566562406400, 870538172292802520723480400794314696000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_1797_1875 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 1797 1875 =
    (4, 133263393087236367296065408, 132974638003344758423342800) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_1719_1875 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 1719 1875 =
    (10, 116407216535457122003207408594419409222785971401928278808277811200, 115759498328728785083310101334646374987216257051350975485788800000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 1797) (by decide) (by decide), moment_fourth_1719_1797, moment_fourth_1797_1875]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_1563_1875 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 1563 1875 =
    (18, 315896158708950985535113474338634478201576669730468202519965329689464723211044048307631863104241236746451288064000000, 312609452356631209562005671635508312904866262637214776096172178081508457552375102110851225693922992779819520000000000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 1719) (by decide) (by decide), moment_fourth_1563_1719, moment_fourth_1719_1875]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_1252_1875 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 1252 1875 =
    (34, 21865362761501822699661017864057058143312445360620452238663283195317442453900626570197959163549993374591044056353480875244827020011343368825440914130359281088012050431461965426118147546348171151546565787648000000000000, 21394554664403142785000529545467003034204520131413098668756373001326574872560705269718908099501803835601774190832281353093894794276163682743561050461047516918556755903142033286139934592390096787931136000000000000000000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 1563) (by decide) (by decide), moment_fourth_1252_1563, moment_fourth_1563_1875]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_1875_1953 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 1875 1953 =
    (3, 50293288770709690880, 50214848919991165160) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_1953_2031 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 1953 2031 =
    (4, 261663020017938892303072000, 261141897483696628315858000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_1875_2031 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 1875 2031 =
    (7, 13159893826378191149752319122366232394383360000, 13113200928823647207112638647853649925107280000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 1953) (by decide) (by decide), moment_fourth_1875_1953, moment_fourth_1953_2031]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_2031_2109 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 2031 2109 =
    (2, 18305279869864, 18287596960900) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_2109_2187 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 2109 2187 =
    (5, 2116674147713430597432817724303360, 2111760926087838314113746993812000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_2031_2187 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 2031 2187 =
    (7, 38746312667200199959740005404818642370857943040, 38619032694071321479637139100947842305950800000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 2109) (by decide) (by decide), moment_fourth_2031_2109, moment_fourth_2109_2187]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_1875_2187 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 1875 2187 =
    (14, 509897360864007016692419235868598996264841096577071090685295598057879225932746938803814400000, 506419135394166851344827590581392661339935818602759881463401423456704011996272401824000000000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 2031) (by decide) (by decide), moment_fourth_1875_2031, moment_fourth_2031_2187]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_2187_2265 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 2187 2265 =
    (2, 25017072913624, 24994720279684) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_2265_2343 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 2265 2343 =
    (5, 4152944103438457684733626485847040, 4143931419122096941096839678116000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_2187_2343 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 2187 2343 =
    (7, 103894505441924747027791898374617145172396072960, 103576406679150773881316561513128056054195344000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 2265) (by decide) (by decide), moment_fourth_2187_2265, moment_fourth_2265_2343]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_2343_2421 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 2343 2421 =
    (5, 5682543866683988811900873867299840, 5670592254385917751283475840548000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_2421_2499 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 2421 2499 =
    (3, 221323406975881094672, 221053708672766429000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_2343_2499 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 2343 2499 =
    (8, 1257679968864397458657025371140418102829005924050452480, 1253505448203070483202507567100246359937251363092000000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 2421) (by decide) (by decide), moment_fourth_2343_2421, moment_fourth_2421_2499]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_2187_2499 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 2187 2499 =
    (15, 130666038369381888172749653813994910679212863566391997632561024829941702294088471702643624463092940800, 129833590077612394026360995076816411197791210410679715208747108286082774500295265189239843648000000000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 2343) (by decide) (by decide), moment_fourth_2187_2343, moment_fourth_2343_2499]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_1875_2499 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 1875 2499 =
    (29, 66626268119102903605647101826957501120608393060641261388926381312369426938295852960550030165061388265211709925126369427009303916167997396223182720050910176471294568224177952241644753387520000000, 65750214432225148847796429319477841184026779010809238736656480515895461276181784191641543799335060131281494217864242031916035616549696208866859882898166986313469039991190013952000000000000000000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 2187) (by decide) (by decide), moment_fourth_1875_2187, moment_fourth_2187_2499]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_1252_2499 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 1252 2499 =
    (63, 1456807521869268714961755795583036541304814099925195699636731410762021773238207144681476553625849318509026420698108837724078332067808646494108687623673205023289237768964340219477379285552292453159989792768566846860352729166426635029060836952468991420680285765635908130127041356619791193087440497034756205424377398738753870352491192188021109056576153926098003104499054050234279297776584973352960000000000000000000, 1406696556866469394740306581001128249083174939566626981948837154263450182898174196616429848769370053913413071602450962071617842523307987801683757144070152447065679918181338800906671037127727340395173574467849051587450697448897011110972524572630812624512938406086583932010209375349409053417523125788458871375052120586013162144216837022510995076412126761363468354397077055209472000000000000000000000000000000000000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 1875) (by decide) (by decide), moment_fourth_1252_1875, moment_fourth_1875_2499]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_5_2499 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 5 2499 =
    (141, 100255054496764181139844189358276361441614750702838461603515436748876862357680049274853945091276996153581231414047305504095320493756503922990662409735427817905884204198303964187724577085935754577706419050865157370858284094906812872139015363082563794961406519031674645845815404234854936065039646648216581145497238056510541227171895844965653298795729170866240817355563753551668823368016284506243539118718112479857009403496673581714062910673743162746698170367512904325566506177446366724575126954687481949390207263553812655520118358108346655138493018721408522945008368623808332434443653241665473480255469737968726620123564717219487552240229711664556320185270395731563309006331765903059237130937827369507014392287968242950426380937739471302202128245824715791456018065925623041228800000000000000000000000000000000000000000000, 58911216806367003091833087866982503883875073993918947661376943631794604949614313009712307789581360616009491612964753995213729255070346019011685726097605938698475141731948607756092565977452912404961996884626088465765676680917044222324814242170661369652562931654869489063953557279217202899646897930194696672031105045329203268324957027595104680970837084194742975919876139193038584571667631128289460344054087645801765785663330243967568723616277470591685782572175853733702924721265691605394439828898663766623924333560288964609967651123472858550691485756413583812382161111590061390383462902461931179093149845290636006370873360073756354143267631171433172764777176052304740672186385072784912612663427824313458747161921756391815486965284864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 1252) (by decide) (by decide), moment_fourth_5_1252, moment_fourth_1252_2499]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_2499_2576 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 2499 2576 =
    (5, 10942887045606972232712567301063680, 10921329340747389525692013711860000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_2576_2654 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 2576 2654 =
    (2, 47145952095952, 47109993326500) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_2499_2654 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 2499 2654 =
    (7, 515912828443600021548879727445954063895022223360, 514503752359118165077646766260071093902290000000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 2576) (by decide) (by decide), moment_fourth_2499_2576, moment_fourth_2576_2654]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_2654_2732 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 2654 2732 =
    (8, 7937662179146683555512221628599470042672388566437068800, 7914178837559203055408904525352868670865628042058400000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_2732_2810 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 2732 2810 =
    (5, 27752314766207700125743057105664000, 27702494667149508736246463419556000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_2654_2810 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 2654 2810 =
    (13, 220288499303500896750285883849236306976382808891943469483127870414339894515328037683200000, 219242497042351320815667264471164104160170868408853988887142829580011678253054070400000000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 2732) (by decide) (by decide), moment_fourth_2654_2732, moment_fourth_2732_2810]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_2499_2810 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 2499 2810 =
    (20, 113649662749265160980979374774268492450270671311025165972670180318310466400195428603348446422572147993726939484896916728563527319552000000, 112801087404872620706707112492760739798419802426443078849473950171240940076511619573370324235377466007481166247975104381216000000000000000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 2654) (by decide) (by decide), moment_fourth_2499_2654, moment_fourth_2654_2810]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_2810_2888 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 2810 2888 =
    (3, 533047147635375876464, 532486038357321761000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_2888_2966 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 2888 2966 =
    (1, 8511806, 8508890) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_2810_2966 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 2810 2966 =
    (4, 4537193909525678197541533984, 4530865126918231558955290000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 2888) (by decide) (by decide), moment_fourth_2810_2888, moment_fourth_2888_2966]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_2966_3044 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 2966 3044 =
    (2, 80504751332560, 80451033304804) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_3044_3122 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 3044 3122 =
    (4, 7930051760073472056203956000, 7919735695075953975040499920) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_2966_3122 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 2966 3122 =
    (6, 638406844999044622920191350006143607360000, 637150920169800629554395510808661897615680) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 3044) (by decide) (by decide), moment_fourth_2966_3044, moment_fourth_3044_3122]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_2810_3122 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 2810 3122 =
    (10, 2896575648929168933509969232646796062503054016491246102089792522240000, 2886844884781211753538169099088044529676929004438968955802722947200000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 2966) (by decide) (by decide), moment_fourth_2810_2966, moment_fourth_2966_3122]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_2499_3122 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 2499 3122 =
    (30, 329194845628533931122807035626991368279991185710325071968499152396535946248105675775472364429643565335403158885190812564737484559827703471345200329175867228577909342360514315389396956397720546836480000000000, 325639242172514897051402712534961656114266695245420298630941531594852128698792297716856395547737947359559727324678319789291696220742941334675568521448019340884584644170050970397339839795200000000000000000000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 2810) (by decide) (by decide), moment_fourth_2499_2810, moment_fourth_2810_3122]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_3122_3200 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 3122 3200 =
    (3, 1033107993940065194960, 1032133971209071860680) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_3200_3278 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 3200 3278 =
    (4, 12460472533333843330853253760, 12445152480308791999496899600) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_3122_3278 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 3122 3278 =
    (7, 12873013782457809023856444499097963459044753049600, 12845064651803543978158241190634226023263147728000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 3200) (by decide) (by decide), moment_fourth_3122_3200, moment_fourth_3200_3278]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_3278_3356 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 3278 3356 =
    (4, 14425855083693399125951566720, 14408440374206574763184650000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_3356_3434 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 3356 3434 =
    (3, 1532229957362656210688, 1530877092282086021960) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_3278_3434 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 3278 3434 =
    (7, 22103727319807394284527075886084197468892009103360, 22057551304385172608552492117261886979434914000000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 3356) (by decide) (by decide), moment_fourth_3278_3356, moment_fourth_3356_3434]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_3122_3434 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 3122 3434 =
    (14, 284541586431569794038095124631907274818449010918364945572517127127875190564966152662686321606656000, 283330672565301134486206240396371152665450652432650866996017456216745523433198102342975392000000000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 3278) (by decide) (by decide), moment_fourth_3122_3278, moment_fourth_3278_3434]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_3434_3512 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 3434 3512 =
    (3, 1780530782098811592320, 1778997546990184512680) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_3512_3590 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 3512 3590 =
    (4, 24576348272133120043767452800, 24548589578214537270865219600) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_3434_3590 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 3434 3590 =
    (7, 43758944610113961145809491234666459702958442496000, 43671880641712470074880451297194476231587184528000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 3512) (by decide) (by decide), moment_fourth_3434_3512, moment_fourth_3512_3590]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_3590_3668 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 3590 3668 =
    (5, 393626569287659921419831956099811328, 393084406014687956808037542294500000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_3668_3746 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 3668 3746 =
    (6, 6808898223690146675694333628396483108833280, 6797899398935182427199527017083348424840000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_3590_3746 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 3590 3746 =
    (11, 2680163248419994083042657220232038240195677632723245135598628309917898207395840, 2672148247378040469654308650414683322899309494293600803908331454395380000000000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 3668) (by decide) (by decide), moment_fourth_3590_3668, moment_fourth_3668_3746]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_3434_3746 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 3434 3746 =
    (18, 117281115133673625571137808191018269363761715984063033966120161614868091899874136599696101013247700303367897635410074549616640000, 116697739316454950257111649102373387172269702096843311117807736516719290043148355240681797724020756046529484730680640000000000000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 3590) (by decide) (by decide), moment_fourth_3434_3590, moment_fourth_3590_3746]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_3122_3746 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 3122 3746 =
    (32, 33371354558599082129179355516191568739799761396779504779248139044744163087667279873040641729559751070355029170780008255179351238831081604907411545475710714777337090114239637497474094589453896246103113497797307953672355840000000, 33064048967381366141641553655271804324829928445572279636284210550249617142100951274625127558019137635384207181538756299650530204982752703456281101409463459169651120859866953746052556338374681208486930810880000000000000000000000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 3434) (by decide) (by decide), moment_fourth_3122_3434, moment_fourth_3434_3746]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_2499_3746 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 2499 3746 =
    (62, 10985677912333096926266755988196366874302412066627589413734462360372568770277343090799135338965295422835538208845921844048382661091701219597741041834496634282032111892144534428150611651986686864319727490646457066767633770730850340388217862586387277852749182585262652263065109807535310138925460878655254979374439473245811573680553919376061478514852998841419565842136468146979010025158606832701480747027266878940853043200000000000000000, 10766951848892991798998954711961819855448025719417385271656633845436443127750434245167387454647413991273281138474338653698196290297881790157878956891562197583881255673872475915094263272656891468522591093332560259371978323973988768883884042336574782761872382950263054199185200509903210136573316950914519060062922809631018291609762809977908047060379511382457892028109096765099572588006029131776000000000000000000000000000000000000000000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 3122) (by decide) (by decide), moment_fourth_2499_3122, moment_fourth_3122_3746]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_3746_3824 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 3746 3824 =
    (2, 207725431257760, 207616053399460) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_3824_3902 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 3824 3902 =
    (3, 3325488983598822953120, 3322908359137319412200) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_3746_3902 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 3746 3902 =
    (5, 690788633260995469441977399116211200, 689889119332165714502237658997412000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 3824) (by decide) (by decide), moment_fourth_3746_3824, moment_fourth_3824_3902]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_3902_3980 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 3902 3980 =
    (4, 57771290179887134632627093504, 57712644809722523317908250000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_3980_4058 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 3980 4058 =
    (3, 4370437054239534958544, 4367196444199536077000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_3902_4058 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 3902 4058 =
    (7, 252485787273403302334592785911029574728291851698176, 252042457198371015199302434679659436050935250000000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 3980) (by decide) (by decide), moment_fourth_3902_3980, moment_fourth_3980_4058]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_3746_4058 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 3746 4058 =
    (12, 174414311908420711054248196883015388397834703878089333048802296005662031560291070771200, 173881348830899250791178927647551712482445685640417773062549466100079929573000000000000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 3902) (by decide) (by decide), moment_fourth_3746_3902, moment_fourth_3902_4058]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_4058_4136 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 4058 4136 =
    (3, 4760493108346654409600, 4757013204708634646600) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_4136_4214 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 4136 4214 =
    (4, 91950123062604562020990799360, 91862046490307127043643069200) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_4058_4214 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 4058 4214 =
    (7, 437727927151155785653199779970343959239172857856000, 436988968165949490212527125745519025919081344720000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 4136) (by decide) (by decide), moment_fourth_4058_4136, moment_fourth_4136_4214]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_4214_4292 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 4214 4292 =
    (5, 1903932108141543918062150942078113280, 1901691824712113575258206002059172000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_4292_4370 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 4292 4370 =
    (3, 6770471090934504364352, 6765803885724539045000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_4214_4370 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 4214 4370 =
    (8, 12890517297274309589693298599748692421741660420657849794560, 12866473937087807012604432216611380122628440514370740000000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 4292) (by decide) (by decide), moment_fourth_4214_4292, moment_fourth_4292_4370]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_4058_4370 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 4058 4370 =
    (15, 5642539416442002556598327850506608231057439811827234363144275159315118347743613308064108137964897682063360000, 5622507169702082502513662209851992168463951859952893231262884343676947530627098182192888203821492800000000000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 4214) (by decide) (by decide), moment_fourth_4058_4214, moment_fourth_4214_4370]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_3746_4370 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 3746 4370 =
    (27, 984139629734873616205202497710412314617600573038325174577723528354365476069609563272262121659329437008653720806243178550803011175347322725444275863305606514512873457331229006488874602463232000000, 977649130479199858817781241458013013846964393602487763560647117291120167627384346145123649101691581024720408562400709722927879463847904702410621257488508102762268887726574400000000000000000000000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 4058) (by decide) (by decide), moment_fourth_3746_4058, moment_fourth_4058_4370]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_4370_4448 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 4370 4448 =
    (2, 390203567252032, 390028056760420) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_4448_4526 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 4448 4526 =
    (2, 416109531930160, 415925351485540) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_4370_4526 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 4370 4526 =
    (4, 162367423726721744432142085120, 162222556597299834086874326800) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 4448) (by decide) (by decide), moment_fourth_4370_4448, moment_fourth_4448_4526]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_4526_4604 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 4526 4604 =
    (3, 9199172228656301923904, 9193146472167108405800) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_4604_4682 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 4604 4682 =
    (5, 4692712929554329562678652939637575680, 4687667167750733696205673025374004000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_4526_4682 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 4526 4682 =
    (8, 43169074458612545454148531924043409460699461139274401054720, 43094410885901238242008529039355862881300200757202823200000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 4604) (by decide) (by decide), moment_fourth_4526_4604, moment_fourth_4604_4682]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_4370_4682 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 4370 4682 =
    (12, 7009251404511944256944400489703613823894617277501244873857687845988008227305828017766400, 6990885508965407703403970631465940575542385976226240299810083051178194316559421760000000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 4526) (by decide) (by decide), moment_fourth_4370_4526, moment_fourth_4526_4682]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_4682_4760 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 4682 4760 =
    (2, 499066351282840, 498855262564660) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_4760_4838 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 4760 4838 =
    (4, 283895045294202705157072046080, 283658831432577328058847677200) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_4682_4838 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 4682 4838 =
    (6, 141682464402254340128081121007875711593267200, 141504700833082994080775523489406355807752000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 4760) (by decide) (by decide), moment_fourth_4682_4760, moment_fourth_4760_4838]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_4838_4916 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 4838 4916 =
    (3, 13697063039324428580960, 13688666641817923525640) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_4916_4994 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 4916 4994 =
    (5, 9096727419077947625771819952398544128, 9087572278511945779125461938710500000) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_4838_4994 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 4838 4994 =
    (8, 124598448910661658252888380697619190844952559411816980602880, 124396747503975772464264283698660422451234221755287220000000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 4916) (by decide) (by decide), moment_fourth_4838_4916, moment_fourth_4916_4994]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_4682_4994 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 4682 4994 =
    (14, 17653415302360926459135794210349970053126322001620688581582341294968192207140565807683195642404929536000, 17602724540158655354346354013499027422168380430050474959189718246097042487062225409559862529440000000000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 4838) (by decide) (by decide), moment_fourth_4682_4838, moment_fourth_4838_4994]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_4370_4994 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 4370 4994 =
    (26, 123737226002505972877936387791634516344415155295475154753290986465467810265084140140802818477354316456588715294515623249954256406718004737911298137768115652229595089471434523358748108390400000, 123058631906104913609433813554825052319290886365009363251399006106254259440676503814017971625270569662658430281800364769298009672318181987866092652750799454060289784617376614400000000000000000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 4682) (by decide) (by decide), moment_fourth_4370_4682, moment_fourth_4682_4994]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_3746_4994 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 3746 4994 =
    (53, 121774707782526603950038356152738365153972121389257957089571726629860276452731431693681613518783365667430514487107689648602384842494986977632707363089880618444119130176395342799534376380864458073550415460540387933016858913807386342956153520912580890508710468653617104454893698212870605762310015065525491901316011507514929943025640465050472974318806421431693774529264366701772800000000000, 120308164480963389514702912321498997224949755040421869898749716484533770019429328082839486819796057520007978169030139969025859852831252548668532365947703858990747598728356158161532327299251366988691456000711869360969692966448597976135088035565596844719573939276791723262374185356879590658539794243372673259918652224320934791669875603015815981711360000000000000000000000000000000000000000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 4370) (by decide) (by decide), moment_fourth_3746_4370, moment_fourth_4370_4994]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_2499_4994 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 2499 4994 =
    (115, 1337777717567319793425700341540756082512873895341216875738993304780653743818957989347909930056273772998307589477905114328896069866972506131777250419456759854976531886170433588120062827895179266514615482614861671927608692490180913901499060364672402878230512155354130749840935370566611405122105712632452419905827084054961514197588678057166778509536410585426230154571206099077258402624412962818991281138114433856116705567930352350070003167115890171839838874605598965780933507793607416834514944642863632147128910203526000898412373112657210018431508479129863848867329002406028725687661972009650218164539851187126587343685476762044964537924277484727852581842232215546566505365476704720259083764568496225971219907675127171801438168929671602469096036899594683411461985370857581239128190002085714984960000000000000000000000000000, 1295352213995230931789791986761590528555669367862412644690345809219946996237207489191527439053931114927391289083325377177579937094684063284609506886096064729950905472297245824256014277514667196241401113642560302075859114855738423369433547431218541586749948958556313113932681895246910349005435274169823378377702162350662508459099258477427392755304855901210511216748304034458742774293126384848084620778020835762198635591615922060880223334972434938033490721423286230990212094926781448616774965672272944165324741129851759257994255957883694588339676529407785525503215252613456629321360671565155468267223979847458762316395026958547620911034538882886561351578476371319698451952017195450011994807365303968152091882914729081270601765584595436175360000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 3746) (by decide) (by decide), moment_fourth_2499_3746, moment_fourth_3746_4994]
  <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem moment_fourth_5_4994 : moment (phaseQual fourthCase) numeratorSwitch denominatorSwitch 5 4994 =
    (256, 134118977979268446939621802729961181253022678893826127654112045782023627421452117775751230647589232994336359195826733783905708478223063630290777178127918150028215230500450104766724655418161539965932239875337832697573484863924973176844512733864777308398252008733781899105713910919942725640299187338907937839487679457608113484120886771436201527443211953636445024978405415790678796799696976674431275424745469879573791604852840070154670730164363456236798071172438957115044113072576356853880989747649138191299976913185830479729143370553857896902099963570590852095287722661273023897524050576044038408203348855692131540029366624432105708159378034969370506127000449750180162620463619057675407058923793373449885513047566446664486505970947598325020002284194865870219835569299812625667414809206247728623209882799973718664486674231334773149624828755988795612361754995135119322838702949978880392440317851147776960997139863622130449126259070039468056097387802255278082305638828582758061629133743576602340996887985452887727579812686111439381610954877409609827843950009955570983107104028490491181282961156747079923383511496176602952007448314961317868622956312159274885657310743151869861676766930986289763723004938475167013430533760583060010563450357616400075891156255863110162561297145659994107527464608714140308465581905237703202435845265357780789081631068850833711254452776867861257719159689018142289382784019789608925161346667496740936050084760207086284621104300781203816185293228987064424780971807912783465807413089574277746077425521202029327147843911221011869021915156051918848000000000000000000000000000000000000000000000000000000000000000000000000, 76310775119280555140254918773927556134906146710884665086272897759239179449978809196024561080703062214304037880601656897375099382165900913288022820688052993495327421139121712854546539502978712694447400639443532826093724640406934345806483731133905121039111756569486301824828817625553898054396968571704144777867895405648588953391374831996071142070421280961795644373217587463546779774294660336392688163951849871681672158820583800726475919422348577856920745498645507041946571886175820494984120746628062051695118353246580162768521693827440390592251928377476939936123588852056098092195223932396498930367913018582706526979955565252795538231027872700183323046759416051328711640622061023099783087726905547367758712928534240301057229176525041162255512093873882610953405461743668282127015259275366505267881910068268186017433218463310016034569489741972709808188232014195806851348324609548114394589195763568455644957748385023128719995533057117055777952856089035849973682558516863741354813038744704960901659970780583065592011042618986453159302403904834937814482592745679813249921111215618519735430842326134914230212315112656354028832758829466426504041926957669817042890075220390984961642508018513094684862637270558207427601248370325243880440058259373285797929497316310354817286930094086557923184728741459214650585714664736893411480441201447227096111760723985603904503607457417760725682532132573614657354910010839927225863511739954716499449540253467390555144322561076745728513057751040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  rw [moment_split (phaseQual fourthCase) numeratorSwitch denominatorSwitch (m := 2499) (by decide) (by decide), moment_fourth_5_2499, moment_fourth_2499_4994]
  <;> rfl

private theorem squares_of_segment (C : ℕ → Prop) [DecidablePred C] (l u : ℕ)
    (h : lowSquares = denseSegment C l u) :
    squareNum = (moment C numeratorSquare denominatorSquare l u).2.1*1023 ∧
    squareDen = (moment C numeratorSquare denominatorSquare l u).2.2*1022 := by
  refine ⟨?_, ?_⟩
  · change (∏ p ∈ lowSquares, (p*p+1))*1023 = (∏ p ∈ denseSegment C l u, (p*p+1))*1023
    exact congrArg (fun T : Finset ℕ => (∏ p ∈ T, (p*p+1))*1023) h
  · change (∏ p ∈ lowSquares, (p*p))*1022 = (∏ p ∈ denseSegment C l u, (p*p))*1022
    exact congrArg (fun T : Finset ℕ => (∏ p ∈ T, (p*p))*1022) h

private theorem squaresNumDen :
    squareNum = (moment primeProxy numeratorSquare denominatorSquare 5 1024).2.1*1023 ∧
    squareDen = (moment primeProxy numeratorSquare denominatorSquare 5 1024).2.2*1022 :=
  squares_of_segment primeProxy 5 1024 lowSquares_eq

private theorem candidateCounts (B : ℕ) (C : ℕ → Prop) [DecidablePred C] (large : B < 5000) :
    (candidates B C).card = (moment (phaseQual C) numeratorSwitch denominatorSwitch 5 (B+1)).1 ∧
    switchNum (candidates B C) = (moment (phaseQual C) numeratorSwitch denominatorSwitch 5 (B+1)).2.1 ∧
    switchDen (candidates B C) = (moment (phaseQual C) numeratorSwitch denominatorSwitch 5 (B+1)).2.2 := by
  simp only [candidates_eq C B large,switchNum,switchDen,moment,numeratorSwitch,denominatorSwitch,and_self]

private theorem cap_first :
    256 ≤ (candidates 3727 firstCase).card ∧
      seedCap * (squareCap * ∏ p ∈ candidates 3727 firstCase, simpleGain p) < 2 := by
  obtain ⟨card,numerator,denominator⟩ := candidateCounts 3727 firstCase (by decide)
  apply cap_of_integer
  · rw [card, moment_first_5_3728]
  · rw [numerator,denominator,squaresNumDen.1,squaresNumDen.2,moment_first_5_3728,moment_square_5_1024] <;> decide +kernel

private theorem cap_second :
    256 ≤ (candidates 4051 secondCase).card ∧
      seedCap * (squareCap * ∏ p ∈ candidates 4051 secondCase, simpleGain p) < 2 := by
  obtain ⟨card,numerator,denominator⟩ := candidateCounts 4051 secondCase (by decide)
  apply cap_of_integer
  · rw [card, moment_second_5_4052]
  · rw [numerator,denominator,squaresNumDen.1,squaresNumDen.2,moment_second_5_4052,moment_square_5_1024] <;> decide +kernel

private theorem cap_third :
    256 ≤ (candidates 4051 thirdCase).card ∧
      seedCap * (squareCap * ∏ p ∈ candidates 4051 thirdCase, simpleGain p) < 2 := by
  obtain ⟨card,numerator,denominator⟩ := candidateCounts 4051 thirdCase (by decide)
  apply cap_of_integer
  · rw [card, moment_third_5_4052]
  · rw [numerator,denominator,squaresNumDen.1,squaresNumDen.2,moment_third_5_4052,moment_square_5_1024] <;> decide +kernel

private theorem cap_fourth :
    256 ≤ (candidates 4993 fourthCase).card ∧
      seedCap * (squareCap * ∏ p ∈ candidates 4993 fourthCase, simpleGain p) < 2 := by
  obtain ⟨card,numerator,denominator⟩ := candidateCounts 4993 fourthCase (by decide)
  apply cap_of_integer
  · rw [card, moment_fourth_5_4994]
  · rw [numerator,denominator,squaresNumDen.1,squaresNumDen.2,moment_fourth_5_4994,moment_square_5_1024] <;> decide +kernel


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R2_H1_R2_H2_R1.H1 := by
  intro n hn
  dsimp only
  intro ha h9 classes
  classical
  let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
  let T := (n.primeFactors.erase 2).erase 3
  let a := n.factorization 2
  have a20 : 20 ≤ a := by
    have d := (Nat.prime_three.pow_dvd_iff_le_factorization ha.pos.ne').mpr h9
    have bound := Nat.le_of_dvd ha.pos d
    norm_num at bound
    omega
  have htwo : 2 ∈ n.primeFactors := by
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
      (Nat.prime_two.dvd_iff_one_le_factorization hn.2.ne').mpr ha.pos, hn.2.ne'⟩
  have threeDiv : 3^10 ∣ 2^a+1 := by
    have v := three_valuation (show Odd a from ha)
    apply (padicValNat_dvd_iff_le (p := 3) (by positivity)).mpr
    change 9 ≤ a.factorization 3 at h9
    omega
  have shiftD : 2^a+1 ∣ 2*n := by
    have h := Finset.dvd_prod_of_mem (fun p => 1+p^n.factorization p) htwo
    rw [total_balance hn] at h
    simpa [a,add_comm] using h
  have thirdD : 3^10 ∣ n := (by decide : Nat.Coprime (3^10) 2).dvd_of_dvd_mul_left (threeDiv.trans shiftD)
  have e3 : 10 ≤ n.factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization hn.2.ne').mp thirdD
  have threeMem : 3 ∈ n.primeFactors.erase 2 := by
    exact Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr
      ⟨Nat.prime_three,(dvd_pow_self _ (by decide : 10 ≠ 0)).trans thirdD,hn.2.ne'⟩⟩
  have a9 : 9 ∣ a := (show 9 ∣ (3:ℕ)^9 by decide).trans
    ((Nat.prime_three.pow_dvd_iff_le_factorization ha.pos.ne').mpr h9)
  have nineteen : 19 ∣ 1+2^a := by
    obtain ⟨k,hk⟩ := a9
    have oddK : Odd k := (Nat.odd_mul.mp (hk ▸ (show Odd a from ha))).2
    rw [hk,pow_mul,add_comm 1]
    exact (by decide : 19 ∣ 2^9+1).trans (by
      simpa only [one_pow] using oddK.nat_add_dvd_pow_add_pow ((2:ℕ)^9) 1)
  have get (p : ℕ) (hp : p∈S) : p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p=1 :=
    Finset.mem_filter.mp hp
  have toT : S ⊆ T := by
    intro p hp
    obtain ⟨h,p2,e⟩ := get p hp
    have p3 : p ≠ 3 := by rintro rfl; omega
    exact Finset.mem_erase.mpr ⟨p3,Finset.mem_erase.mpr ⟨p2,h⟩⟩
  have Tqual (p : ℕ) (hp : p∈T) : p.Prime ∧ 5 ≤ p := by
    obtain ⟨p3,h⟩ := Finset.mem_erase.mp hp
    obtain ⟨p2,h⟩ := Finset.mem_erase.mp h
    have prime := Nat.prime_of_mem_primeFactors h
    have odd := Nat.odd_iff.mp (prime.odd_of_ne_two p2)
    exact ⟨prime,by have := prime.two_le; omega⟩
  have logical19 (h19 : 19∈S) (p : ℕ) (hp : p∈S) : ¬ 19 ∣ p+1 := by
    intro hd
    obtain ⟨mem,neq,once⟩ := get p hp
    exact lose_simple hn (by decide : Nat.Prime 19) (by decide) (get 19 h19).2.2
      htwo mem neq.symm nineteen (by simpa [once,add_comm] using hd)
  have logical7 (h7 : 7∈S) (h13 : 13∈S) (p : ℕ) (hp : p∈S)
      (neq13 : p ≠ 13) : ¬ 7 ∣ p+1 := by
    intro hd
    have hx : 7∣1+13^n.factorization 13 := by rw [(get 13 h13).2.2]; decide
    exact lose_simple hn (by decide : Nat.Prime 7) (by decide) (get 7 h7).2.2
      (get 13 h13).1 (get p hp).1 neq13.symm hx (by simpa [(get p hp).2.2,add_comm] using hd)
  refine ⟨?_, fun h19 h37 => logical19 h19 37 h37 (by decide)⟩
  by_contra! small
  change S.card < 257 at small
  have capcard : S.card ≤ 256 := Nat.le_of_lt_succ small
  have sw (p : ℕ) (hp : p∈T) :
      gain p (n.factorization p) ≤ squareGain p * (if p∈S then simpleGain p else 1) := by
    by_cases hs : p∈S
    · rw [if_pos hs,(get p hs).2.2]
      have positive : 0 < squareGain p := (by norm_num : (0:ℚ)<1).trans_le (gain_ge_one p 2)
      unfold simpleGain
      field_simp <;> exact le_rfl
    · have pn := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)
      have hp2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp)
      have pos := (Tqual p hp).1.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors pn)
      have ne : n.factorization p ≠ 1 := fun eq => hs (Finset.mem_filter.mpr ⟨pn,hp2,eq⟩)
      rw [if_neg hs,mul_one]
      exact gain_mono (by have := (Tqual p hp).2; omega) (by omega)
  have hT := Finset.prod_le_prod
    (fun p _ => (by norm_num : (0:ℚ)≤1).trans (gain_ge_one p (n.factorization p))) sw
  rw [Finset.prod_mul_distrib, ← Finset.prod_filter] at hT
  have filtered : T.filter (fun p => p∈S) = S := by
    ext p
    exact ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨toT h,h⟩⟩
  rw [filtered] at hT
  have factors1 := Finset.mul_prod_erase n.primeFactors (fun p => gain p (n.factorization p)) htwo
  have factors2 := Finset.mul_prod_erase (n.primeFactors.erase 2)
    (fun p => gain p (n.factorization p)) threeMem
  have exactProduct : gain 2 a * gain 3 (n.factorization 3) *
      (∏ p ∈ T, gain p (n.factorization p)) = 2 := by
    rw [mul_assoc]
    exact (congrArg (gain 2 a * ·) factors2).trans (factors1.trans (normalized hn))
  have seeds : gain 2 a * gain 3 (n.factorization 3) ≤ seedCap :=
    mul_le_mul (gain_mono (by decide) a20) (gain_mono (by decide) e3)
      ((by norm_num : (0:ℚ)≤1).trans (gain_ge_one 3 _))
      ((by norm_num : (0:ℚ)≤1).trans (gain_ge_one 2 _))
  have sqBound := square_pack Tqual
  have contradiction (B : ℕ) (C : ℕ → Prop) [DecidablePred C] (B5 : 5≤B)
      (cert : 256 ≤ (candidates B C).card ∧
        seedCap * (squareCap * ∏ p∈candidates B C,simpleGain p) < 2)
      (select : ∀ p∈S,C p) : False := by
    have qualified (p : ℕ) (hp : p∈S) : p.Prime ∧ 5≤p ∧ p%3=1 ∧ C p :=
      ⟨(Tqual p (toT hp)).1,(Tqual p (toT hp)).2,
        classes p (get p hp).1 (get p hp).2.1 (get p hp).2.2,select p hp⟩
    have swBound := simple_pack B5 (capcard.trans cert.1) qualified
    have hSpos : 0 ≤ ∏ p ∈ S, simpleGain p := Finset.prod_nonneg
      (fun p hp => (by norm_num : (0:ℚ)≤1).trans (simple_ge_one (qualified p hp).2.1))
    have hsqPos : 0 ≤ squareCap := by
      unfold squareCap
      exact mul_nonneg (Finset.prod_nonneg
        (fun p _ => (by norm_num : (0:ℚ)≤1).trans (gain_ge_one p 2))) (by norm_num)
    have tot := hT.trans (mul_le_mul sqBound swBound hSpos hsqPos)
    have nn : 0 ≤ ∏ p ∈ T, gain p (n.factorization p) := Finset.prod_nonneg
      (fun p _ => (by norm_num : (0:ℚ)≤1).trans (gain_ge_one p _))
    have nc : 0 ≤ seedCap := mul_nonneg
      ((by norm_num : (0:ℚ)≤1).trans (gain_ge_one 2 _))
      ((by norm_num : (0:ℚ)≤1).trans (gain_ge_one 3 _))
    have result := mul_le_mul seeds tot nn nc
    rw [exactProduct] at result
    exact (not_lt_of_ge result) cert.2
  by_cases h19 : 19∈S
  · by_cases h7 : 7∈S
    · by_cases h13 : 13∈S
      · refine contradiction 4993 fourthCase (by decide) cap_fourth fun p hp => ⟨logical19 h19 p hp,?_⟩
        by_cases eq : p=13
        · exact Or.inl eq
        · exact Or.inr (logical7 h7 h13 p hp eq)
      · exact contradiction 4051 thirdCase (by decide) cap_third fun p hp =>
          ⟨fun e => h13 (e ▸ hp),logical19 h19 p hp⟩
    · exact contradiction 4051 secondCase (by decide) cap_second fun p hp =>
        ⟨fun e => h7 (e ▸ hp),logical19 h19 p hp⟩
  · exact contradiction 3727 firstCase (by decide) cap_first (fun p hp e => h19 (e ▸ hp))
