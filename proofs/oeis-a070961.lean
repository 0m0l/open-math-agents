import OMAStatements.S_oeis_a070961
import Mathlib

namespace OMA.Aux70961

section PS
open PowerSeries Finset


noncomputable def geo (y : ℝ) : PowerSeries ℝ := PowerSeries.mk fun a => y ^ a
noncomputable def ex (y : ℝ) : PowerSeries ℝ := rescale y (exp ℝ)

lemma coeff_geo (y : ℝ) (n : ℕ) : coeff n (geo y) = y ^ n := by simp [geo]

lemma coeff_ex (y : ℝ) (n : ℕ) : coeff n (ex y) = y ^ n / n.factorial := by
  simp [ex, coeff_rescale, coeff_exp]
  ring

lemma ex_mul_ex (a b : ℝ) : ex a * ex b = ex (a + b) := exp_mul_exp_eq_exp_add a b

lemma ex_zero : ex 0 = 1 := by
  ext n
  rw [coeff_ex]
  rcases n with _ | n <;> simp

noncomputable def rem (y : ℝ) : PowerSeries ℝ := geo y * ex (-y)

lemma geo_eq (y : ℝ) : geo y = rem y * ex y := by
  rw [rem, mul_assoc, ex_mul_ex, neg_add_cancel, ex_zero, mul_one]

noncomputable def D (n : ℕ) : ℝ := ∑ k ∈ range (n+1), (-1:ℝ)^k / k.factorial

lemma coeff_rem (y : ℝ) (n : ℕ) : coeff n (rem y) = y ^ n * D n := by
  rw [rem, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (geo y) * coeff j (ex (-y))), D, mul_sum, ← sum_range_reflect]
  apply sum_congr rfl
  intro k hk
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have : n + 1 - 1 - k = n - k := by omega
  simp only [coeff_geo, coeff_ex, this, Nat.sub_sub_self hk']
  rw [neg_pow]
  rw [show y ^ n = y ^ (n - k) * y ^ k by rw [← pow_add]; congr 1; omega]
  ring

lemma D_succ (n : ℕ) : D (n+1) = D n + (-1:ℝ)^(n+1) / (n+1).factorial := by
  rw [D, sum_range_succ]; rfl

lemma D_odd_mono (m : ℕ) : D (2*m+1) ≤ D (2*(m+1)+1) := by
  rw [show 2*(m+1)+1 = (2*m+1) + 1 + 1 by ring, D_succ (2*m+1+1), D_succ (2*m+1)]
  have h1 : ((-1:ℝ))^(2*m+1+1) = 1 := by
    rw [show 2*m+1+1 = 2*(m+1) by ring, pow_mul]; norm_num
  have h2 : ((-1:ℝ))^(2*m+1+1+1) = -1 := by
    rw [show 2*m+1+1+1 = 2*(m+1)+1 by ring, pow_succ, pow_mul]; norm_num
  rw [h1, h2]
  have hf : ((2*m+1+1).factorial : ℝ) ≤ ((2*m+1+1+1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  have hp : (0:ℝ) < ((2*m+1+1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have : (1:ℝ) / ((2*m+1+1+1).factorial : ℝ) ≤ 1 / ((2*m+1+1).factorial : ℝ) :=
    one_div_le_one_div_of_le hp hf
  have e : (-1:ℝ) / ((2*m+1+1+1).factorial : ℝ) = -(1 / ((2*m+1+1+1).factorial : ℝ)) := by ring
  rw [e]
  linarith

lemma D_even_anti (m : ℕ) : D (2*(m+1)) ≤ D (2*m) := by
  rw [show 2*(m+1) = (2*m) + 1 + 1 by ring, D_succ (2*m+1), D_succ (2*m)]
  have h1 : ((-1:ℝ))^(2*m+1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  have h2 : ((-1:ℝ))^(2*m+1+1) = 1 := by
    rw [show 2*m+1+1 = 2*(m+1) by ring, pow_mul]; norm_num
  rw [h1, h2]
  have hf : ((2*m+1).factorial : ℝ) ≤ ((2*m+1+1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  have hp : (0:ℝ) < ((2*m+1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have : (1:ℝ) / ((2*m+1+1).factorial : ℝ) ≤ 1 / ((2*m+1).factorial : ℝ) :=
    one_div_le_one_div_of_le hp hf
  have e : (-1:ℝ) / ((2*m+1).factorial : ℝ) = -(1 / ((2*m+1).factorial : ℝ)) := by ring
  rw [e]
  linarith

lemma D_one : D 1 = 0 := by simp [D, sum_range_succ]

lemma D_zero : D 0 = 1 := by simp [D]

lemma D_odd_nonneg (m : ℕ) : 0 ≤ D (2*m+1) := by
  induction m with
  | zero => simp [D_one]
  | succ m ih => exact ih.trans (D_odd_mono m)

lemma D_even_le (m : ℕ) : D (2*m) ≤ 1 := by
  induction m with
  | zero => simp [D_zero]
  | succ m ih => exact (D_even_anti m).trans ih

lemma D_bounds (n : ℕ) : 0 ≤ D n ∧ D n ≤ 1 := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · refine ⟨?_, D_even_le m⟩
    rcases m with _ | m
    · simp [D_zero]
    · rw [show 2*(m+1) = (2*m+1)+1 by ring, D_succ]
      have := D_odd_nonneg m
      have h2 : ((-1:ℝ))^(2*m+1+1) = 1 := by
        rw [show 2*m+1+1 = 2*(m+1) by ring, pow_mul]; norm_num
      rw [h2]; positivity
  · refine ⟨D_odd_nonneg m, ?_⟩
    rw [D_succ]
    have := D_even_le m
    have h1 : ((-1:ℝ))^(2*m+1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [h1]
    have : (0:ℝ) ≤ 1 / ((2*m+1).factorial : ℝ) := by positivity
    have e : (-1:ℝ) / ((2*m+1).factorial : ℝ) = -(1 / ((2*m+1).factorial : ℝ)) := by ring
    linarith


def NN (f : PowerSeries ℝ) : Prop := ∀ n, 0 ≤ coeff n f

lemma NN_mul {f g : PowerSeries ℝ} (hf : NN f) (hg : NN g) : NN (f * g) := fun n => by
  rw [coeff_mul]; exact sum_nonneg fun x _ => mul_nonneg (hf _) (hg _)

lemma NN_one : NN 1 := fun n => by
  rw [coeff_one]; split_ifs <;> norm_num

lemma NN_rem {y : ℝ} (hy : 0 ≤ y) : NN (rem y) := fun n => by
  rw [coeff_rem]; exact mul_nonneg (pow_nonneg hy _) (D_bounds n).1

noncomputable def tr (J : ℕ) (f : PowerSeries ℝ) : ℝ := ∑ n ∈ range (J+1), coeff n f

lemma tr_nonneg (J : ℕ) {f : PowerSeries ℝ} (hf : NN f) : 0 ≤ tr J f :=
  sum_nonneg fun n _ => hf n

lemma tr_one (J : ℕ) : tr J 1 = 1 := by
  rw [tr, sum_range_succ']
  simp [coeff_one]

lemma tr_mul_le (J : ℕ) {f g : PowerSeries ℝ} (hf : NN f) (hg : NN g) :
    tr J (f * g) ≤ tr J f * tr J g := by
  rw [tr, tr, tr, sum_mul_sum]
  simp_rw [coeff_mul]
  set F : ℕ × ℕ → ℝ := fun x => coeff x.1 f * coeff x.2 g with hF
  have hFn : ∀ x, 0 ≤ F x := fun x => mul_nonneg (hf _) (hg _)
  set U := (range (J+1) ×ˢ range (J+1)).filter (fun x : ℕ × ℕ => x.1 + x.2 ≤ J) with hU
  have h1 : ∑ n ∈ range (J+1), ∑ x ∈ antidiagonal n, F x = ∑ x ∈ U, F x := by
    rw [← sum_fiberwise_of_maps_to (s := U) (t := range (J+1)) (g := fun x : ℕ × ℕ => x.1 + x.2)]
    · apply sum_congr rfl
      intro n hn
      apply sum_congr _ (fun _ _ => rfl)
      ext x
      simp only [HasAntidiagonal.mem_antidiagonal, hU, mem_filter, mem_product, mem_range]
      have := mem_range.mp hn
      constructor
      · intro h; refine ⟨⟨⟨?_, ?_⟩, ?_⟩, h⟩ <;> omega
      · intro h; exact h.2
    · intro x hx
      simp only [hU, mem_filter] at hx
      exact mem_range.mpr (by omega)
  have h2 : ∑ x ∈ U, F x ≤ ∑ x ∈ range (J+1) ×ˢ range (J+1), F x :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x _ _ => hFn x)
  rw [h1, sum_product] at *
  exact h2

lemma tr_prod_le (J : ℕ) (s : Finset ℕ) (y : ℕ → ℝ) (hy : ∀ p ∈ s, 0 ≤ y p) :
    NN (∏ p ∈ s, rem (y p)) ∧ tr J (∏ p ∈ s, rem (y p)) ≤ ∏ p ∈ s, tr J (rem (y p)) := by
  induction s using Finset.induction_on with
  | empty => simp [NN_one, tr_one]
  | insert a s ha ih =>
    have ih' := ih (fun p hp => hy p (mem_insert_of_mem hp))
    have ha0 := NN_rem (hy a (mem_insert_self _ _))
    rw [prod_insert ha, prod_insert ha]
    refine ⟨NN_mul ha0 ih'.1, ?_⟩
    calc tr J (rem (y a) * ∏ p ∈ s, rem (y p))
        ≤ tr J (rem (y a)) * tr J (∏ p ∈ s, rem (y p)) := tr_mul_le J ha0 ih'.1
      _ ≤ tr J (rem (y a)) * ∏ p ∈ s, tr J (rem (y p)) :=
        mul_le_mul_of_nonneg_left ih'.2 (tr_nonneg J ha0)

lemma tr_rem_le {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 1/2) (J : ℕ) : tr J (rem y) ≤ 1 + 2 * y^2 := by
  rcases J with _ | J
  · simp [tr, coeff_rem, D_zero]; positivity
  rw [tr, sum_range_succ', sum_range_succ']
  simp only [coeff_rem, D_zero, D_one, zero_add, pow_zero, mul_one, mul_zero, add_zero]
  have hg : ∑ i ∈ range J, y ^ i ≤ y ^ 0 / (1 - y) := by
    rw [range_eq_Ico]; exact geom_sum_Ico_le_of_lt_one hy0 (by linarith)
  have h1 : ∑ i ∈ range J, y ^ (i + 1 + 1) * D (i + 1 + 1) ≤ ∑ i ∈ range J, y^2 * y ^ i := by
    apply sum_le_sum; intro i _
    rw [show y ^ (i+1+1) = y^2 * y^i by ring]
    have := D_bounds (i+1+1)
    have : 0 ≤ y^2 * y^i := by positivity
    nlinarith
  rw [← mul_sum] at h1
  have h3 : y ^ 0 / (1 - y) ≤ 2 := by
    rw [pow_zero, div_le_iff₀ (by linarith)]; linarith
  have h4 : y^2 * ∑ i ∈ range J, y ^ i ≤ y^2 * 2 :=
    mul_le_mul_of_nonneg_left (hg.trans h3) (by positivity)
  linarith

lemma prod_geo (s : Finset ℕ) (y : ℕ → ℝ) :
    ∏ p ∈ s, geo (y p) = (∏ p ∈ s, rem (y p)) * ex (∑ p ∈ s, y p) := by
  induction s using Finset.induction_on with
  | empty => simp [ex_zero]
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, sum_insert ha, ih, geo_eq, ← ex_mul_ex]
    ring

lemma coeff_prod_geo_le (s : Finset ℕ) (y : ℕ → ℝ) (hy0 : ∀ p ∈ s, 0 ≤ y p)
    (hy : ∀ p ∈ s, y p ≤ 1/2) (M : ℝ) (hM : ∀ b : ℕ, (∑ p ∈ s, y p) ^ b / b.factorial ≤ M)
    (j : ℕ) : coeff j (∏ p ∈ s, geo (y p)) ≤ (∏ p ∈ s, (1 + 2 * y p ^ 2)) * M := by
  have hM0 : 0 ≤ M := le_trans (by simp) (hM 0)
  obtain ⟨hNN, htr⟩ := tr_prod_le j s y hy0
  rw [prod_geo, coeff_mul]
  calc ∑ x ∈ antidiagonal j, coeff x.1 (∏ p ∈ s, rem (y p)) * coeff x.2 (ex (∑ p ∈ s, y p))
      ≤ ∑ x ∈ antidiagonal j, coeff x.1 (∏ p ∈ s, rem (y p)) * M := by
        apply sum_le_sum; intro x _
        rw [coeff_ex]
        exact mul_le_mul_of_nonneg_left (hM _) (hNN _)
    _ = tr j (∏ p ∈ s, rem (y p)) * M := by
        rw [← sum_mul, tr, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    _ ≤ (∏ p ∈ s, tr j (rem (y p))) * M := mul_le_mul_of_nonneg_right htr hM0
    _ ≤ (∏ p ∈ s, (1 + 2 * y p ^ 2)) * M := by
        apply mul_le_mul_of_nonneg_right _ hM0
        apply prod_le_prod
        · intro p hp; exact tr_nonneg j (NN_rem (hy0 p hp))
        · intro p hp; exact tr_rem_le (hy0 p hp) (hy p hp) j


end PS

section Link
open PowerSeries Finset ArithmeticFunction



lemma sum_rpow_le_coeff (x j : ℕ) (s : ℝ) :
    ∑ e ∈ (Icc 1 x).filter (fun e => cardFactors e = j), (e:ℝ) ^ (-s) ≤
      coeff j (∏ p ∈ (range (x+1)).filter Nat.Prime, geo ((p:ℝ) ^ (-s))) := by
  classical
  set P := (range (x+1)).filter Nat.Prime with hP
  set E := (Icc 1 x).filter (fun e => cardFactors e = j) with hE
  rw [coeff_prod]
  simp only [coeff_geo]
  set g : (ℕ →₀ ℕ) → ℝ := fun l => ∏ i ∈ P, ((i:ℝ) ^ (-s)) ^ l i with hg
  have hinj : Set.InjOn Nat.factorization (E : Set ℕ) := by
    intro a ha b hb h
    apply Nat.factorization_inj _ _ h
    · simp only [hE, coe_filter, mem_Icc, Set.mem_ofPred_eq] at ha; simp; omega
    · simp only [hE, coe_filter, mem_Icc, Set.mem_ofPred_eq] at hb; simp; omega
  have hsupp : ∀ e ∈ E, (Nat.factorization e).support ⊆ P := by
    intro e he p hp
    simp only [hE, mem_filter, mem_Icc] at he
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ e := Nat.dvd_of_mem_primeFactors hp
    simp only [hP, mem_filter, mem_range]
    exact ⟨by have := Nat.le_of_dvd (by omega) hpd; omega, hpp⟩
  have hval : ∀ e ∈ E, (e:ℝ) ^ (-s) = g (Nat.factorization e) := by
    intro e he
    have he0 : e ≠ 0 := by simp only [hE, mem_filter, mem_Icc] at he; omega
    simp only [hg]
    have h1 : ∀ i ∈ P, ((i:ℝ) ^ (-s)) ^ (Nat.factorization e i) =
        ((i:ℝ) ^ (Nat.factorization e i)) ^ (-s) := by
      intro i _
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul (by positivity), mul_comm]
    rw [prod_congr rfl h1, Real.finsetProd_rpow _ _ (fun i _ => by positivity)]
    congr 1
    have : (∏ i ∈ P, (i:ℝ) ^ (Nat.factorization e i)) =
        ((∏ i ∈ P, i ^ (Nat.factorization e i) : ℕ) : ℝ) := by push_cast; rfl
    rw [this]
    congr 1
    rw [← Finsupp.prod_of_support_subset _ (hsupp e he) (fun i k => i ^ k) (fun _ _ => pow_zero _)]
    exact (Nat.prod_factorization_pow_eq_self he0).symm
  have hmem : ∀ e ∈ E, Nat.factorization e ∈ P.finsuppAntidiag j := by
    intro e he
    rw [mem_finsuppAntidiag]
    refine ⟨?_, hsupp e he⟩
    have hj : cardFactors e = j := (mem_filter.mp he).2
    rw [← hj, cardFactors_eq_sum_factorization,
      Finsupp.sum_of_support_subset _ (hsupp e he) (fun _ k => k) (fun _ _ => rfl)]
  calc ∑ e ∈ E, (e:ℝ) ^ (-s) = ∑ e ∈ E, g (Nat.factorization e) := sum_congr rfl hval
    _ = ∑ l ∈ E.image Nat.factorization, g l := (sum_image hinj).symm
    _ ≤ ∑ l ∈ P.finsuppAntidiag j, g l := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro l hl
          obtain ⟨e, he, rfl⟩ := mem_image.mp hl
          exact hmem e he
        · intro l _ _
          exact prod_nonneg fun i _ => by positivity


end Link

section StepA
open Finset ArithmeticFunction


noncomputable def gC (n : ℕ) : ℝ := 4 * ((n:ℝ) ^ (3/2:ℝ))⁻¹

lemma gC_summable : Summable gC :=
  (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left 4

lemma gC_nonneg (n : ℕ) : 0 ≤ gC n := by unfold gC; positivity

lemma prime_term_le (p : ℕ) (hp : p.Prime) (x : ℕ) :
    ∑ a ∈ Ico 2 (x+1), Real.log p * (1 / (p:ℝ)) ^ a ≤ gC p := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hq0 : (0:ℝ) ≤ 1 / (p:ℝ) := by positivity
  have hq1 : 1 / (p:ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hg : ∑ a ∈ Ico 2 (x+1), (1 / (p:ℝ)) ^ a ≤ (1 / (p:ℝ)) ^ 2 / (1 - 1 / p) :=
    geom_sum_Ico_le_of_lt_one hq0 hq1
  have h2 : (1 / (p:ℝ)) ^ 2 / (1 - 1 / p) ≤ 2 / (p:ℝ)^2 := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    have : (1:ℝ)/p ≤ 1/2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have e : (1 / (p:ℝ)) ^ 2 * (p:ℝ)^2 = 1 := by field_simp
    nlinarith
  have hlog : Real.log p ≤ (p:ℝ) ^ (1/2:ℝ) / (1/2) :=
    Real.log_le_rpow_div (by positivity) (by norm_num)
  have hlog0 : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
  rw [← mul_sum]
  calc Real.log p * ∑ a ∈ Ico 2 (x+1), (1 / (p:ℝ)) ^ a
      ≤ Real.log p * (2 / (p:ℝ)^2) := mul_le_mul_of_nonneg_left (hg.trans h2) hlog0
    _ ≤ ((p:ℝ) ^ (1/2:ℝ) / (1/2)) * (2 / (p:ℝ)^2) :=
        mul_le_mul_of_nonneg_right hlog (by positivity)
    _ = gC p := by
        unfold gC
        have hp0 : (0:ℝ) < p := by linarith
        have e : (p:ℝ)^2 = (p:ℝ) ^ (1/2:ℝ) * (p:ℝ) ^ (3/2:ℝ) := by
          rw [← Real.rpow_add hp0]; norm_num
        rw [e]
        have : (0:ℝ) < (p:ℝ) ^ (1/2:ℝ) := by positivity
        have : (0:ℝ) < (p:ℝ) ^ (3/2:ℝ) := by positivity
        field_simp
        ring

lemma nonprime_part (x : ℕ) :
    ∑ d ∈ (Icc 1 x).filter (fun d => ¬ d.Prime), Λ d / d ≤ ∑' n, gC n := by
  classical
  set D := (Icc 1 x).filter (fun d => ¬ d.Prime) with hD
  set T := ((range (x+1)).filter Nat.Prime) ×ˢ Ico 2 (x+1) with hT
  set f : ℕ → ℝ := fun d => Λ d / d with hf
  have hf0 : ∀ d, 0 ≤ f d := fun d => by simp only [hf]; exact div_nonneg vonMangoldt_nonneg (by positivity)
  have step1 : ∑ d ∈ D, f d ≤ ∑ d ∈ T.image (fun q : ℕ × ℕ => q.1 ^ q.2), f d := by
    rw [← sum_filter_of_ne (p := IsPrimePow)]
    · apply sum_le_sum_of_subset_of_nonneg
      · intro d hd
        simp only [hD, mem_filter, mem_Icc] at hd
        obtain ⟨⟨⟨h1, hx⟩, hnp⟩, hpp⟩ := hd
        obtain ⟨p, a, hp, ha, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
        rw [mem_image]
        refine ⟨(p, a), ?_, rfl⟩
        have ha1 : a ≠ 1 := by rintro rfl; simp at hnp; exact hnp hp
        have hpa : p ≤ p ^ a := Nat.le_self_pow (by omega) p
        have hap : a < 2 ^ a := Nat.lt_two_pow_self
        have h2p : 2 ^ a ≤ p ^ a := Nat.pow_le_pow_left hp.two_le a
        simp only [hT, mem_product, mem_filter, mem_range, mem_Ico]
        refine ⟨⟨by omega, hp⟩, by omega, by omega⟩
      · intro d _ _; exact hf0 d
    · intro d _ hne
      by_contra h
      apply hne
      simp only [hf]
      rw [vonMangoldt_eq_zero_iff.mpr h, zero_div]
  have hinj : Set.InjOn (fun q : ℕ × ℕ => q.1 ^ q.2) (T : Set (ℕ × ℕ)) := by
    intro q hq r hr h
    simp only [hT, coe_product, Set.mem_prod, coe_filter, coe_Ico, Set.mem_Ico,
      mem_range] at hq hr
    have := Nat.Prime.pow_inj' hq.1.2 hr.1.2 (by omega) (by omega) h
    exact Prod.ext this.1 this.2
  rw [sum_image hinj, sum_product] at step1
  refine step1.trans ?_
  have step2 : ∀ p ∈ (range (x+1)).filter Nat.Prime,
      ∑ a ∈ Ico 2 (x+1), f (p ^ a) ≤ gC p := by
    intro p hp
    have hp' := (mem_filter.mp hp).2
    refine le_trans (le_of_eq ?_) (prime_term_le p hp' x)
    apply sum_congr rfl
    intro a ha
    have ha0 : a ≠ 0 := by simp at ha; omega
    simp only [hf]
    rw [vonMangoldt_apply_pow ha0, vonMangoldt_apply_prime hp']
    push_cast
    rw [div_eq_mul_one_div, one_div_pow]
  refine (sum_le_sum step2).trans ?_
  refine le_trans ?_ (gC_summable.sum_le_tsum (range (x+1)) (fun n _ => gC_nonneg n))
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => gC_nonneg n)


def Ncount (k x : ℕ) : ℕ := ((Icc 1 x).filter (fun m => cardFactors m = k)).card

noncomputable def Tsum (j x : ℕ) : ℝ :=
  ∑ e ∈ (Icc 1 x).filter (fun e => cardFactors e = j), (1:ℝ) / e

lemma lower_part (x k : ℕ) :
    (Ncount k x : ℝ) * Real.log x ≤
      2 * ∑ m ∈ (Icc 1 x).filter (fun m => cardFactors m = k), Real.log m
        + Real.sqrt x * Real.log x := by
  set A := (Icc 1 x).filter (fun m => cardFactors m = k) with hA
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp [hA]
  have hlx : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast hx)
  have hpt : ∀ m ∈ A, Real.log x ≤ 2 * Real.log m + (if m * m ≤ x then Real.log x else 0) := by
    intro m hm
    simp only [hA, mem_filter, mem_Icc] at hm
    have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm.1.1
    have hlm : 0 ≤ Real.log m := Real.log_nonneg hm1
    split_ifs with h
    · linarith
    · rw [not_le] at h
      have h' : (x:ℝ) < (m:ℝ) * m := by exact_mod_cast h
      have := Real.log_lt_log (by exact_mod_cast hx) h'
      rw [Real.log_mul (by linarith) (by linarith)] at this
      linarith
  have hsum := sum_le_sum hpt
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, ← sum_filter, sum_const,
    nsmul_eq_mul] at hsum
  have hcard : ((A.filter (fun m => m * m ≤ x)).card : ℝ) ≤ Real.sqrt x := by
    refine le_trans ?_ Real.nat_sqrt_le_real_sqrt
    have : (A.filter (fun m => m * m ≤ x)) ⊆ Icc 1 (Nat.sqrt x) := by
      intro m hm
      simp only [hA, mem_filter, mem_Icc] at hm
      simp only [mem_Icc]
      exact ⟨hm.1.1.1, Nat.le_sqrt.mpr hm.2⟩
    have := card_le_card this
    simp only [Nat.card_Icc, add_tsub_cancel_right] at this
    exact_mod_cast this
  unfold Ncount
  rw [← hA]
  have := mul_le_mul_of_nonneg_left hcard hlx
  nlinarith

lemma upper_part (x k : ℕ) (hk : 1 ≤ k) :
    ∑ m ∈ (Icc 1 x).filter (fun m => cardFactors m = k), Real.log m ≤
      Real.log 4 * x * Tsum (k-1) x + (∑' n, gC n) * x := by
  classical
  set A := (Icc 1 x).filter (fun m => cardFactors m = k) with hA
  set B := (Icc 1 x).filter (fun e => cardFactors e = k - 1) with hB
  have h1 : ∑ m ∈ A, Real.log m = ∑ d ∈ Icc 1 x, Λ d * ((A.filter (fun m => d ∣ m)).card : ℝ) := by
    rw [← sum_congr rfl (fun m _ => vonMangoldt_sum (n := m))]
    rw [sum_comm' (t' := Icc 1 x) (s' := fun d => A.filter (fun m => d ∣ m))]
    · apply sum_congr rfl; intro d _; rw [sum_const, nsmul_eq_mul, mul_comm]
    · intro m d
      simp only [hA, mem_filter, mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩
        have := Nat.le_of_dvd (by omega) h4
        have : 0 < d := Nat.pos_of_dvd_of_pos h4 (by omega)
        exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, by omega, by omega⟩
      · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5, h6⟩
        exact ⟨⟨⟨h1, h2⟩, h3⟩, h4, by omega⟩
  rw [h1, ← sum_filter_add_sum_filter_not (Icc 1 x) Nat.Prime]
  apply add_le_add
  · -- prime part
    have hp1 : ∀ p ∈ (Icc 1 x).filter Nat.Prime,
        Λ p * ((A.filter (fun m => p ∣ m)).card : ℝ) ≤
          ∑ e ∈ B, if e * p ≤ x then Real.log p else 0 := by
      intro p hp
      have hpp := (mem_filter.mp hp).2
      rw [vonMangoldt_apply_prime hpp, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast hpp.one_lt.le))
      have : (A.filter (fun m => p ∣ m)).card ≤ (B.filter (fun e => e * p ≤ x)).card := by
        apply card_le_card_of_injOn (fun m => m / p)
        · intro m hm
          simp only [hA, hB, coe_filter, mem_Icc, Set.mem_ofPred_eq, mem_filter] at hm ⊢
          obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hm
          obtain ⟨c, rfl⟩ := h4
          have hp0 := hpp.pos
          have hc : 0 < c := by
            rcases Nat.eq_zero_or_pos c with rfl | h
            · simp at h1
            · exact h
          rw [Nat.mul_div_cancel_left c hp0]
          rw [cardFactors_mul hpp.ne_zero (by omega), cardFactors_apply_prime hpp] at h3
          refine ⟨⟨⟨hc, ?_⟩, by omega⟩, by rw [mul_comm]; exact h2⟩
          exact le_trans (Nat.le_mul_of_pos_left c hp0) h2
        · intro m hm m' hm' h
          simp only [hA, coe_filter, mem_Icc, Set.mem_ofPred_eq, mem_filter] at hm hm'
          have e1 := Nat.div_mul_cancel hm.2
          have e2 := Nat.div_mul_cancel hm'.2
          simp only at h
          rw [← e1, ← e2, h]
      exact_mod_cast this
    refine (sum_le_sum hp1).trans ?_
    rw [sum_comm]
    unfold Tsum
    rw [← hB, mul_sum]
    apply sum_le_sum
    intro e he
    have he1 : 1 ≤ e := by simp only [hB, mem_filter, mem_Icc] at he; exact he.1.1
    rw [← sum_filter]
    have hth : ∑ p ∈ (Icc 1 x).filter Nat.Prime with e * p ≤ x, Real.log p ≤
        Chebyshev.theta ((x:ℝ) / e) := by
      unfold Chebyshev.theta
      rw [Nat.floor_div_eq_div]
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        simp only [mem_filter, mem_Icc, mem_Ioc] at hp ⊢
        refine ⟨⟨by omega, ?_⟩, hp.1.2⟩
        rw [Nat.le_div_iff_mul_le (by omega), mul_comm]; exact hp.2
      · intro p hp _
        simp only [mem_filter] at hp
        exact Real.log_nonneg (by exact_mod_cast hp.2.one_lt.le)
    refine hth.trans ((Chebyshev.theta_le_log4_mul_x (by positivity)).trans (le_of_eq ?_))
    field_simp
  · -- nonprime part
    have hnp : ∀ d ∈ (Icc 1 x).filter (fun d => ¬ d.Prime),
        Λ d * ((A.filter (fun m => d ∣ m)).card : ℝ) ≤ (x:ℝ) * (Λ d / d) := by
      intro d hd
      have hd1 : 1 ≤ d := by simp only [mem_filter, mem_Icc] at hd; exact hd.1.1
      have hc : (A.filter (fun m => d ∣ m)).card ≤ x / d := by
        rw [← Nat.Ioc_filter_dvd_card_eq_div]
        apply card_le_card
        intro m hm
        simp only [hA, mem_filter, mem_Icc, mem_Ioc] at hm ⊢
        exact ⟨⟨by omega, hm.1.1.2⟩, hm.2⟩
      have hc' : ((A.filter (fun m => d ∣ m)).card : ℝ) ≤ (x:ℝ) / d :=
        le_trans (by exact_mod_cast hc) Nat.cast_div_le
      calc Λ d * ((A.filter (fun m => d ∣ m)).card : ℝ) ≤ Λ d * ((x:ℝ) / d) :=
            mul_le_mul_of_nonneg_left hc' vonMangoldt_nonneg
        _ = (x:ℝ) * (Λ d / d) := by ring
    refine (sum_le_sum hnp).trans ?_
    rw [← mul_sum, mul_comm]
    exact mul_le_mul_of_nonneg_right (nonprime_part x) (by positivity)

theorem stepA (x k : ℕ) (hk : 1 ≤ k) :
    (Ncount k x : ℝ) * Real.log x ≤
      2 * (Real.log 4 * x * Tsum (k-1) x + (∑' n, gC n) * x) + Real.sqrt x * Real.log x := by
  have := lower_part x k
  have := upper_part x k hk
  linarith


end StepA

section Analytic
open Finset Filter Topology


/-- one step of the zeta tail bound -/
lemma zeta_step (σ t : ℝ) (hσ : 0 < σ) (ht : 1 ≤ t) :
    σ * (t+1) ^ (-(1+σ)) ≤ t ^ (-σ) - (t+1) ^ (-σ) := by
  have ht0 : 0 < t := by linarith
  have ht1 : 0 < t + 1 := by linarith
  have hlog : 1 / (t+1) ≤ Real.log ((t+1)/t) := by
    have := Real.one_sub_inv_le_log_of_pos (x := (t+1)/t) (by positivity)
    rw [inv_div] at this
    have e : 1 - t/(t+1) = 1/(t+1) := by field_simp; ring
    linarith
  have hpow : 1 + σ * (1/(t+1)) ≤ ((t+1)/t) ^ σ := by
    rw [Real.rpow_def_of_pos (by positivity)]
    have := Real.add_one_le_exp (Real.log ((t+1)/t) * σ)
    nlinarith
  have e1 : t ^ (-σ) = (t+1) ^ (-σ) * ((t+1)/t) ^ σ := by
    rw [Real.div_rpow ht1.le ht0.le, Real.rpow_neg ht0.le, Real.rpow_neg ht1.le]
    have : (0:ℝ) < (t+1) ^ σ := by positivity
    field_simp
  have e2 : (t+1) ^ (-(1+σ)) = (t+1) ^ (-σ) * (1/(t+1)) := by
    rw [neg_add, Real.rpow_add ht1, Real.rpow_neg_one, add_comm]
    ring_nf
  rw [e1, e2]
  have : 0 < (t+1) ^ (-σ) := by positivity
  nlinarith

lemma zeta_partial (σ : ℝ) (hσ : 0 < σ) (N : ℕ) :
    ∑ n ∈ range (N+2), (n:ℝ) ^ (-(1+σ)) ≤ 1 + (1 - ((N:ℝ)+1) ^ (-σ)) / σ := by
  induction N with
  | zero =>
    simp [sum_range_succ]
    rw [Real.zero_rpow (by linarith)]
  | succ N ih =>
    rw [sum_range_succ]
    have := zeta_step σ ((N:ℝ)+1) hσ (by linarith [(N.cast_nonneg : (0:ℝ) ≤ N)])
    push_cast
    have e : ((N:ℝ) + 2) = (N:ℝ) + 1 + 1 := by ring
    rw [e]
    have h2 : (1 - ((N:ℝ)+1) ^ (-σ)) / σ + σ * ((N:ℝ)+1+1) ^ (-(1+σ)) / σ
        ≤ (1 - ((N:ℝ) + 1 + 1) ^ (-σ)) / σ := by
      rw [← add_div]; apply div_le_div_of_nonneg_right _ hσ.le; linarith
    have h3 : σ * ((N:ℝ)+1+1) ^ (-(1+σ)) / σ = ((N:ℝ)+1+1) ^ (-(1+σ)) := by
      field_simp
    linarith

lemma zeta_tsum_le (σ : ℝ) (hσ : 0 < σ) :
    ∑' n : ℕ, (n:ℝ) ^ (-(1+σ)) ≤ 1 + 1 / σ := by
  apply Real.tsum_le_of_sum_range_le (fun n => by positivity)
  intro N
  have hsub : ∑ n ∈ range N, (n:ℝ) ^ (-(1+σ)) ≤ ∑ n ∈ range (N+2), (n:ℝ) ^ (-(1+σ)) :=
    sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega)) (fun _ _ _ => by positivity)
  refine hsub.trans ?_
  · refine (zeta_partial σ hσ N).trans ?_
    have : 0 ≤ ((N:ℝ)+1) ^ (-σ) := by positivity
    have : (1 - ((N:ℝ)+1) ^ (-σ)) / σ ≤ 1 / σ := div_le_div_of_nonneg_right (by linarith) hσ.le
    linarith

noncomputable def fpow (s : ℝ) : ℕ →* ℝ where
  toFun n := (n:ℝ) ^ (-s)
  map_one' := by simp
  map_mul' a b := by push_cast; exact Real.mul_rpow (by positivity) (by positivity)

lemma exp_sum_le (x : ℕ) (σ : ℝ) (hσ : 0 < σ) :
    Real.exp (∑ p ∈ (range (x+1)).filter Nat.Prime, (p:ℝ) ^ (-(1+σ))) ≤ 1 + 1/σ := by
  have hsum : Summable (fpow (1+σ)) := by
    show Summable (fun n : ℕ => (n:ℝ) ^ (-(1+σ)))
    exact Real.summable_nat_rpow.mpr (by linarith)
  have heul := EulerProduct.prod_primesBelow_geometric_eq_tsum_smoothNumbers hsum (x+1)
  have hy : ∀ p ∈ (range (x+1)).filter Nat.Prime, (p:ℝ) ^ (-(1+σ)) < 1 := by
    intro p hp
    have hp1 : (1:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.one_lt
    exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  calc Real.exp (∑ p ∈ (range (x+1)).filter Nat.Prime, (p:ℝ) ^ (-(1+σ)))
      = ∏ p ∈ (range (x+1)).filter Nat.Prime, Real.exp ((p:ℝ) ^ (-(1+σ))) := Real.exp_sum _ _
    _ ≤ ∏ p ∈ (range (x+1)).filter Nat.Prime, (1 - (p:ℝ) ^ (-(1+σ)))⁻¹ := by
        apply prod_le_prod (fun p _ => (Real.exp_pos _).le)
        intro p hp
        have h1 := hy p hp
        have h2 := Real.add_one_le_exp (-(p:ℝ) ^ (-(1+σ)))
        rw [Real.exp_neg] at h2
        have h3 : 0 < 1 - (p:ℝ) ^ (-(1+σ)) := by linarith
        rw [le_inv_comm₀ (Real.exp_pos _) h3]
        linarith
    _ = ∑' m : (x+1).smoothNumbers, fpow (1+σ) m := heul
    _ ≤ ∑' n : ℕ, fpow (1+σ) n :=
        Summable.tsum_subtype_le (fun n => fpow (1+σ) n) _ (fun n => by
          show (0:ℝ) ≤ (n:ℝ) ^ (-(1+σ)); positivity) hsum
    _ ≤ 1 + 1/σ := zeta_tsum_le σ hσ

/-- Poisson anti-concentration -/
lemma poisson_small (ε : ℝ) (hε : 0 < ε) :
    ∃ S0 : ℝ, ∀ S ≥ S0, ∀ b : ℕ, S ^ b / (b.factorial : ℝ) ≤ ε * Real.exp S := by
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / (2 * Real.pi * ε^2))
  have hK0 : (0:ℝ) < K := lt_trans (by positivity) hK
  have hlim := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero K
  have hev : ∀ᶠ S in atTop, S ^ K * Real.exp (-S) < ε / 2 ^ K :=
    hlim.eventually (gt_mem_nhds (by positivity))
  obtain ⟨S1, hS1⟩ := eventually_atTop.mp hev
  refine ⟨max S1 1, fun S hS b => ?_⟩
  have hS1' : S1 ≤ S := le_trans (le_max_left _ _) hS
  have hSge : 1 ≤ S := le_trans (le_max_right _ _) hS
  have hS0 : 0 < S := by linarith
  rcases lt_or_ge b K with hb | hb
  · -- small b
    have h1 : S ^ b / (b.factorial : ℝ) ≤ S ^ b := by
      apply div_le_self (by positivity); exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero b)
    have h2 : S ^ b ≤ S ^ K := pow_le_pow_right₀ hSge hb.le
    have h3 := hS1 S hS1'
    have h4 : S ^ K < ε / 2 ^ K * Real.exp S := by
      have := Real.exp_pos S
      rw [Real.exp_neg] at h3
      rwa [← div_lt_iff₀ this, div_eq_mul_inv]
    have h5 : ε / 2 ^ K * Real.exp S ≤ ε * Real.exp S := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos S).le
      apply div_le_self hε.le; exact one_le_pow₀ (by norm_num)
    linarith
  · -- large b via Stirling
    have hb0 : (0:ℝ) < b := lt_of_lt_of_le hK0 (by exact_mod_cast hb)
    have hst := Stirling.le_factorial_stirling b
    have hsq : 0 < Real.sqrt (2 * Real.pi * b) := Real.sqrt_pos.mpr (by positivity)
    -- S^b ≤ (b/e)^b * exp S
    have hratio : (S / b) ≤ Real.exp (S / b - 1) := by
      have := Real.add_one_le_exp (S / b - 1); linarith
    have hpow : (S / b) ^ b ≤ Real.exp (S - b) := by
      have := pow_le_pow_left₀ (by positivity) hratio b
      rw [← Real.exp_nat_mul] at this
      refine this.trans (le_of_eq ?_)
      congr 1; field_simp
    have hSb : S ^ b ≤ ((b:ℝ) / Real.exp 1) ^ b * Real.exp S := by
      have e1 : S ^ b = (b:ℝ) ^ b * (S / b) ^ b := by rw [div_pow]; field_simp
      have e2 : ((b:ℝ) / Real.exp 1) ^ b * Real.exp S = (b:ℝ) ^ b * Real.exp (S - b) := by
        rw [div_pow, ← Real.exp_nat_mul, Real.exp_sub]; field_simp
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    have hfac : 0 < Real.sqrt (2 * Real.pi * b) * ((b:ℝ) / Real.exp 1) ^ b := by positivity
    calc S ^ b / (b.factorial : ℝ)
        ≤ S ^ b / (Real.sqrt (2 * Real.pi * b) * ((b:ℝ) / Real.exp 1) ^ b) :=
          div_le_div_of_nonneg_left (by positivity) hfac hst
      _ ≤ (((b:ℝ) / Real.exp 1) ^ b * Real.exp S) /
            (Real.sqrt (2 * Real.pi * b) * ((b:ℝ) / Real.exp 1) ^ b) :=
          div_le_div_of_nonneg_right hSb hfac.le
      _ = Real.exp S / Real.sqrt (2 * Real.pi * b) := by
          have : 0 < ((b:ℝ) / Real.exp 1) ^ b := by positivity
          field_simp
      _ ≤ ε * Real.exp S := by
          rw [div_le_iff₀ hsq]
          rw [mul_comm ε, mul_assoc]
          apply le_mul_of_one_le_right (Real.exp_pos S).le
          -- 1 ≤ ε * sqrt(2 π b)
          have hb' : (K:ℝ) ≤ b := by exact_mod_cast hb
          have h1 : 1 < 2 * Real.pi * ε^2 * b := by
            have := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi * ε^2)).mp hK
            nlinarith [Real.pi_pos]
          have h2 : (1:ℝ) ≤ Real.sqrt (2 * Real.pi * ε^2 * b) := by
            rw [Real.one_le_sqrt]; linarith
          have e : Real.sqrt (2 * Real.pi * ε^2 * b) = ε * Real.sqrt (2 * Real.pi * b) := by
            rw [show 2 * Real.pi * ε^2 * b = ε^2 * (2 * Real.pi * b) by ring,
              Real.sqrt_mul (by positivity), Real.sqrt_sq hε.le]
          linarith

/-- divergence of the prime reciprocal sum, in partial-sum form -/
lemma primes_recip_unbounded (B : ℝ) :
    ∃ X : ℕ, ∀ x ≥ X, B ≤ ∑ p ∈ (range (x+1)).filter Nat.Prime, (1:ℝ) / p := by
  have h := (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (f := Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1:ℝ) / n))
    (fun n => Set.indicator_nonneg (fun _ _ => by positivity) n)).mp not_summable_one_div_on_primes
  obtain ⟨X, hX⟩ := eventually_atTop.mp (h.eventually_ge_atTop B)
  refine ⟨X, fun x hx => ?_⟩
  have := hX (x+1) (by omega)
  refine this.trans (le_of_eq ?_)
  rw [sum_filter]
  apply sum_congr rfl
  intro n _
  simp [Set.indicator]


end Analytic

section Final
open Finset Filter Topology ArithmeticFunction PowerSeries

lemma one_div_le_rpow (x e : ℕ) (hx : 3 ≤ x) (he1 : 1 ≤ e) (hex : e ≤ x) :
    (1:ℝ) / e ≤ Real.exp 1 * (e:ℝ) ^ (-(1 + 1 / Real.log x)) := by
  have hL : 0 < Real.log x := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  set σ := 1 / Real.log x with hσ
  have he0 : (0:ℝ) < e := by exact_mod_cast he1
  have hx0 : (0:ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hxσ : (x:ℝ) ^ σ = Real.exp 1 := by
    rw [Real.rpow_def_of_pos hx0, hσ]; congr 1; field_simp
  have h1 : (e:ℝ) ^ (-(1+σ)) = (e:ℝ)⁻¹ * (e:ℝ) ^ (-σ) := by
    rw [neg_add, Real.rpow_add he0, Real.rpow_neg_one]
  rw [h1, ← hxσ]
  have h2 : (x:ℝ) ^ σ * ((e:ℝ)⁻¹ * (e:ℝ) ^ (-σ)) = (e:ℝ)⁻¹ * ((x:ℝ) / e) ^ σ := by
    rw [Real.div_rpow hx0.le he0.le, Real.rpow_neg he0.le]; ring
  rw [h2, one_div]
  apply le_mul_of_one_le_right (by positivity)
  apply Real.one_le_rpow _ (by positivity)
  rw [le_div_iff₀ he0]; simp; exact_mod_cast hex

theorem Tsum_small (ε : ℝ) (hε : 0 < ε) :
    ∃ X : ℕ, ∀ x ≥ X, ∀ j, Tsum j x ≤ ε * (1 + Real.log x) := by
  set C0 := ∑' n, gC n with hC0
  have hC0n : 0 ≤ C0 := tsum_nonneg gC_nonneg
  set Cst := Real.exp 1 * Real.exp (2 * C0) with hCst
  have hCst0 : 0 < Cst := by positivity
  obtain ⟨S0, hS0⟩ := poisson_small (ε / Cst) (by positivity)
  obtain ⟨X1, hX1⟩ := primes_recip_unbounded (Real.exp 1 * S0)
  refine ⟨max X1 3, fun x hx j => ?_⟩
  have hx3 : 3 ≤ x := le_trans (le_max_right _ _) hx
  have hL : 0 < Real.log x := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  set σ := 1 / Real.log x with hσ
  have hσ0 : 0 < σ := by positivity
  set P := (range (x+1)).filter Nat.Prime with hP
  set y : ℕ → ℝ := fun p => (p:ℝ) ^ (-(1+σ)) with hy
  set S := ∑ p ∈ P, y p with hS
  have hyle : ∀ p ∈ P, y p ≤ 1 / p := by
    intro p hp
    have hp1 : (1:ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.one_lt.le
    simp only [hy]
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  have hy0 : ∀ p ∈ P, 0 ≤ y p := fun p _ => by simp only [hy]; positivity
  have hyhalf : ∀ p ∈ P, y p ≤ 1/2 := by
    intro p hp
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
    refine (hyle p hp).trans ?_
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  -- S ≥ S0
  have hSge : S0 ≤ S := by
    have h1 : ∀ p ∈ P, Real.exp (-1) * (1 / (p:ℝ)) ≤ y p := by
      intro p hp
      have hpP := mem_filter.mp hp
      have hp0 : (0:ℝ) < p := by exact_mod_cast hpP.2.pos
      have hpx : (p:ℝ) ≤ x := by exact_mod_cast (Nat.lt_succ_iff.mp (mem_range.mp hpP.1))
      simp only [hy]
      rw [neg_add, Real.rpow_add hp0, Real.rpow_neg_one, ← one_div, mul_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Real.rpow_def_of_pos hp0]
      apply Real.exp_le_exp.mpr
      have : Real.log p ≤ Real.log x := Real.log_le_log hp0 hpx
      have h5 : Real.log p * σ ≤ 1 := by
        rw [hσ, mul_one_div, div_le_one hL]; exact this
      linarith
    have h2 := sum_le_sum h1
    rw [← mul_sum] at h2
    have h3 := hX1 x (le_trans (le_max_left _ _) hx)
    have h4 : Real.exp (-1) * (Real.exp 1 * S0) ≤ Real.exp (-1) * ∑ p ∈ P, 1 / (p:ℝ) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h4
    linarith
  have hM : ∀ b : ℕ, S ^ b / (b.factorial : ℝ) ≤ ε / Cst * Real.exp S := hS0 S hSge
  have hcoeff := coeff_prod_geo_le P y hy0 hyhalf _ hM j
  have hprod : ∏ p ∈ P, (1 + 2 * y p ^ 2) ≤ Real.exp (2 * C0) := by
    calc ∏ p ∈ P, (1 + 2 * y p ^ 2) ≤ ∏ p ∈ P, Real.exp (2 * y p ^ 2) := by
          apply prod_le_prod (fun p hp => by positivity)
          intro p _; have := Real.add_one_le_exp (2 * y p ^ 2); linarith
      _ = Real.exp (2 * ∑ p ∈ P, y p ^ 2) := by rw [← Real.exp_sum, mul_sum]
      _ ≤ Real.exp (2 * C0) := by
          apply Real.exp_le_exp.mpr
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          have h1 : ∀ p ∈ P, y p ^ 2 ≤ gC p := by
            intro p hp
            have hp1 : (1:ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.one_lt.le
            have hp0 : (0:ℝ) < p := by linarith
            have hyp := hyle p hp
            have h2 : y p ^ 2 ≤ (1 / (p:ℝ)) ^ 2 := pow_le_pow_left₀ (hy0 p hp) hyp 2
            refine h2.trans ?_
            unfold gC
            have h3 : (p:ℝ) ^ (3/2:ℝ) ≤ (p:ℝ) ^ (2:ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
            rw [Real.rpow_two] at h3
            rw [one_div_pow, ← one_div]
            have h4 : 1 / (p:ℝ)^2 ≤ 1 / (p:ℝ) ^ (3/2:ℝ) :=
              one_div_le_one_div_of_le (by positivity) h3
            have h5 : (0:ℝ) ≤ 1 / (p:ℝ) ^ (3/2:ℝ) := by positivity
            linarith
          refine (sum_le_sum h1).trans ?_
          refine le_trans ?_ (gC_summable.sum_le_tsum (range (x+1)) (fun n _ => gC_nonneg n))
          exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => gC_nonneg n)
  have hexpS : Real.exp S ≤ 1 + Real.log x := by
    have := exp_sum_le x σ hσ0
    rw [hσ, one_div_one_div] at this
    exact this
  have hT1 : Tsum j x ≤ Real.exp 1 *
      ∑ e ∈ (Icc 1 x).filter (fun e => cardFactors e = j), (e:ℝ) ^ (-(1+σ)) := by
    unfold Tsum
    rw [mul_sum]
    apply sum_le_sum
    intro e he
    simp only [mem_filter, mem_Icc] at he
    exact one_div_le_rpow x e hx3 he.1.1 he.1.2
  have hT2 := sum_rpow_le_coeff x j (1+σ)
  have hM0 : 0 ≤ ε / Cst * Real.exp S := by positivity
  calc Tsum j x ≤ Real.exp 1 * ((∏ p ∈ P, (1 + 2 * y p ^ 2)) * (ε / Cst * Real.exp S)) := by
        refine hT1.trans (mul_le_mul_of_nonneg_left (hT2.trans ?_) (by positivity))
        exact hcoeff
    _ ≤ Real.exp 1 * (Real.exp (2 * C0) * (ε / Cst * (1 + Real.log x))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul hprod _ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left hexpS (by positivity)
    _ = ε * (1 + Real.log x) := by
        rw [hCst]; field_simp

theorem density_small (δ : ℝ) (hδ : 0 < δ) :
    ∃ X : ℕ, ∀ x ≥ X, ∀ k, (Ncount k x : ℝ) ≤ δ * x := by
  set C0 := ∑' n, gC n with hC0
  have hC0n : 0 ≤ C0 := tsum_nonneg gC_nonneg
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  obtain ⟨X1, hX1⟩ := Tsum_small (δ / (12 * Real.log 4)) (by positivity)
  set X2 := ⌈Real.exp (max 1 (6 * C0 / δ))⌉₊ with hX2
  set X3 := ⌈9 / δ^2⌉₊ + ⌈1/δ⌉₊ + 3 with hX3
  refine ⟨max X1 (max X2 X3), fun x hx k => ?_⟩
  have hx1 : X1 ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : X2 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx3 : X3 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hxpos : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hxd : 1 / δ ≤ (x:ℝ) := by
    have := Nat.le_ceil (1/δ)
    have : (⌈1/δ⌉₊ : ℝ) ≤ x := by exact_mod_cast (show ⌈1/δ⌉₊ ≤ x by omega)
    linarith
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- k = 0 : only m = 1
    have : Ncount 0 x ≤ 1 := by
      unfold Ncount
      refine le_trans (card_le_card (t := {1}) ?_) (by simp)
      intro m hm
      simp only [mem_filter, mem_Icc, cardFactors_eq_zero_iff_eq_zero_or_one] at hm
      simp; omega
    have h1 : (Ncount 0 x : ℝ) ≤ 1 := by exact_mod_cast this
    have : 1 ≤ δ * x := by rw [div_le_iff₀ hδ] at hxd; linarith
    linarith
  have hA := stepA x k hk
  have hT := hX1 x hx1 (k-1)
  set L := Real.log x with hLdef
  have hLbig : max 1 (6 * C0 / δ) ≤ L := by
    have h := Nat.le_ceil (Real.exp (max 1 (6 * C0 / δ)))
    have : (X2 : ℝ) ≤ x := by exact_mod_cast hx2
    rw [hLdef, Real.le_log_iff_exp_le hxpos]
    linarith
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hLbig
  have hLC : 6 * C0 / δ ≤ L := le_trans (le_max_right _ _) hLbig
  have hsq : 3 / δ ≤ Real.sqrt x := by
    have h := Nat.le_ceil (9 / δ^2)
    have : (⌈9 / δ^2⌉₊ : ℝ) ≤ x := by exact_mod_cast (show ⌈9 / δ^2⌉₊ ≤ x by omega)
    rw [show 3 / δ = Real.sqrt ((3/δ)^2) by rw [Real.sqrt_sq (by positivity)]]
    apply Real.sqrt_le_sqrt
    rw [div_pow]; norm_num; linarith
  -- bounds on each term
  have t1 : 2 * (Real.log 4 * x * Tsum (k-1) x) ≤ δ / 3 * x * L := by
    have : Tsum (k-1) x ≤ δ / (12 * Real.log 4) * (2 * L) :=
      hT.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have e : 2 * (Real.log 4 * x * (δ / (12 * Real.log 4) * (2 * L))) = δ / 3 * x * L := by
      field_simp; ring
    rw [← e]
    have := mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ Real.log 4 * x)
    linarith
  have t2 : 2 * (C0 * x) ≤ δ / 3 * x * L := by
    have : 6 * C0 ≤ δ * L := by rwa [div_le_iff₀ hδ, mul_comm L] at hLC
    nlinarith
  have t3 : Real.sqrt x * L ≤ δ / 3 * x * L := by
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg _
    have e : (x:ℝ) = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hxpos.le).symm
    have : 1 ≤ δ / 3 * Real.sqrt x := by
      rw [div_le_iff₀ hδ] at hsq
      linarith
    calc Real.sqrt x = 1 * Real.sqrt x := by ring
      _ ≤ (δ / 3 * Real.sqrt x) * Real.sqrt x := mul_le_mul_of_nonneg_right this hs0
      _ = δ / 3 * x := by rw [mul_assoc, Real.mul_self_sqrt hxpos.le]
  have hNL : (Ncount k x : ℝ) * L ≤ δ * x * L := by
    rw [← hC0] at hA
    linarith
  have hL0 : 0 < L := by linarith
  exact le_of_mul_le_mul_right hNL hL0

end Final

lemma a_add_N (n : ℕ) :
    (OMA.S_oeis_a070961.a n : ℝ) + (Ncount (ArithmeticFunction.cardFactors n) n : ℝ) = n := by
  unfold OMA.S_oeis_a070961.a Ncount
  have := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 n)
    (p := fun m => ArithmeticFunction.cardFactors m = ArithmeticFunction.cardFactors n)
  simp only [Nat.card_Icc, add_tsub_cancel_right] at this
  rw [add_comm]
  exact_mod_cast this

lemma tendsto_ratio :
    Filter.Tendsto (fun n : ℕ => (OMA.S_oeis_a070961.a n : ℝ) / n) Filter.atTop (nhds 1) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    obtain ⟨X, hX⟩ := density_small ((1 - b) / 2) (by linarith)
    rw [Filter.eventually_atTop]
    refine ⟨max X 1, fun n hn => ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hnpos : (0:ℝ) < n := by exact_mod_cast hn1
    have h1 := hX n (le_trans (le_max_left _ _) hn) (ArithmeticFunction.cardFactors n)
    have h2 := a_add_N n
    rw [lt_div_iff₀ hnpos]
    nlinarith
  · intro b hb
    rw [Filter.eventually_atTop]
    refine ⟨1, fun n hn => ?_⟩
    have hnpos : (0:ℝ) < n := by exact_mod_cast hn
    have h2 := a_add_N n
    have h3 : (0:ℝ) ≤ Ncount (ArithmeticFunction.cardFactors n) n := Nat.cast_nonneg _
    rw [div_lt_iff₀ hnpos]
    nlinarith

end OMA.Aux70961

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a070961.main) := by
  rintro ⟨_, h⟩
  rw [OMA.Aux70961.tendsto_ratio.liminf_eq] at h
  norm_num at h
