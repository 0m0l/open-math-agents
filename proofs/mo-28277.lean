import OMAStatements.S_mo_28277

open OMA.S_mo_28277 MvPolynomial

namespace OMA.Aux28277

/-- The weight of `d^alpha` on the monomial `x^e`. -/
def wt {n : ℕ} (e α : Fin n →₀ ℕ) : ℕ := ∏ j, (e j).descFactorial (α j)

theorem coeff_dpow {n : ℕ} (α γ : Fin n →₀ ℕ) (f : MvPolynomial (Fin n) ℝ) :
    coeff γ (dpow α f) = coeff (γ + α) f * (wt (γ + α) α : ℝ) := by
  classical
  unfold dpow wt
  rw [coeff_sum]
  have h : ∀ e ∈ f.support, coeff γ (if α ≤ e then monomial (e - α)
      (coeff e f * ((∏ j, (e j).descFactorial (α j) : ℕ) : ℝ)) else 0 : MvPolynomial (Fin n) ℝ) =
      if e = γ + α then coeff e f * ((∏ j, (e j).descFactorial (α j) : ℕ) : ℝ) else 0 := by
    intro e _
    by_cases hα : α ≤ e
    · rw [if_pos hα, coeff_monomial]
      by_cases he : e - α = γ
      · have : e = γ + α := by rw [← he, tsub_add_cancel_of_le hα]
        rw [if_pos he, if_pos this]
      · have : e ≠ γ + α := by
          intro h
          apply he
          rw [h, add_tsub_cancel_right]
        rw [if_neg he, if_neg this]
    · rw [if_neg hα, coeff_zero]
      have : e ≠ γ + α := by
        intro h
        apply hα
        rw [h]
        exact le_add_self
      rw [if_neg this]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq']
  by_cases hm : γ + α ∈ f.support
  · rw [if_pos hm]
  · rw [if_neg hm]
    rw [mem_support_iff, not_not] at hm
    rw [hm, zero_mul]

theorem wt_succ {n : ℕ} (e α : Fin n →₀ ℕ) (i : Fin n) :
    wt e (α + Finsupp.single i 1) = (e i - α i) * wt e α := by
  classical
  unfold wt
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => (e j).descFactorial (α j)) (Finset.mem_univ i)]
  have h1 : ∏ j ∈ Finset.univ.erase i, (e j).descFactorial ((α + Finsupp.single i 1 : Fin n →₀ ℕ) j) =
      ∏ j ∈ Finset.univ.erase i, (e j).descFactorial (α j) := by
    apply Finset.prod_congr rfl
    intro j hj
    have : j ≠ i := Finset.ne_of_mem_erase hj
    simp [Ne.symm this]
  rw [h1]
  have h2 : (e i).descFactorial ((α + Finsupp.single i 1 : Fin n →₀ ℕ) i) = (e i - α i) * (e i).descFactorial (α i) := by
    simp [Nat.descFactorial_succ]
  rw [h2]
  ring

theorem wt_shift {n : ℕ} (e α : Fin n →₀ ℕ) (i : Fin n) :
    wt (e + Finsupp.single i 1) α * (e i + 1 - α i) = (e i + 1) * wt e α := by
  classical
  unfold wt
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => (e j).descFactorial (α j)) (Finset.mem_univ i)]
  have h1 : ∏ j ∈ Finset.univ.erase i, ((e + Finsupp.single i 1 : Fin n →₀ ℕ) j).descFactorial (α j) =
      ∏ j ∈ Finset.univ.erase i, (e j).descFactorial (α j) := by
    apply Finset.prod_congr rfl
    intro j hj
    have : j ≠ i := Finset.ne_of_mem_erase hj
    simp [Ne.symm this]
  rw [h1]
  have h2 : (e i + 1 - α i) * ((e + Finsupp.single i 1 : Fin n →₀ ℕ) i).descFactorial (α i)
      = (e i + 1) * (e i).descFactorial (α i) := by
    have := Nat.succ_descFactorial (e i) (α i)
    simpa using this
  calc (((e + Finsupp.single i 1 : Fin n →₀ ℕ) i).descFactorial (α i) *
        ∏ j ∈ Finset.univ.erase i, (e j).descFactorial (α j)) * (e i + 1 - α i)
      = ((e i + 1 - α i) * ((e + Finsupp.single i 1 : Fin n →₀ ℕ) i).descFactorial (α i)) *
        ∏ j ∈ Finset.univ.erase i, (e j).descFactorial (α j) := by ring
    _ = _ := by rw [h2]; ring

theorem dpow_pderiv_right {n : ℕ} (α : Fin n →₀ ℕ) (i : Fin n) (f : MvPolynomial (Fin n) ℝ) :
    pderiv i (dpow α f) = dpow (α + Finsupp.single i 1) f := by
  ext γ
  rw [coeff_pderiv, coeff_dpow, coeff_dpow]
  have e1 : γ + Finsupp.single i 1 + α = γ + (α + Finsupp.single i 1) := by abel
  rw [e1, wt_succ]
  have e2 : (γ + (α + Finsupp.single i 1) : Fin n →₀ ℕ) i - α i = γ i + 1 := by
    simp
    omega
  rw [e2]
  push_cast
  ring

theorem dpow_pderiv_left {n : ℕ} (α : Fin n →₀ ℕ) (i : Fin n) (f : MvPolynomial (Fin n) ℝ) :
    dpow α (pderiv i f) = dpow (α + Finsupp.single i 1) f := by
  ext γ
  rw [coeff_dpow, coeff_dpow, coeff_pderiv]
  have e1 : γ + α + Finsupp.single i 1 = γ + (α + Finsupp.single i 1) := by abel
  rw [e1, wt_succ]
  have h := wt_shift (γ + α) α i
  have e2 : (γ + α) i + 1 - α i = γ i + 1 := by
    simp
    omega
  rw [e2, e1] at h
  have e3 : (γ + (α + Finsupp.single i 1) : Fin n →₀ ℕ) i - α i = γ i + 1 := by
    simp
    omega
  rw [e3]
  have h' : ((wt (γ + (α + Finsupp.single i 1)) α : ℕ) : ℝ) * ((γ i + 1 : ℕ) : ℝ) =
      ((((γ + α) i + 1 : ℕ)) : ℝ) * (wt (γ + α) α : ℝ) := by
    exact_mod_cast h
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Finsupp.coe_add, Pi.add_apply] at h' ⊢
  linear_combination (-(coeff (γ + (α + Finsupp.single i 1)) f)) * h'

abbrev Op (n : ℕ) := MvPolynomial (Fin n) (MvPolynomial (Fin n) ℝ)

theorem act_eq_sum {n : ℕ} (P : Op n) (s : Finset (Fin n →₀ ℕ)) (hs : P.support ⊆ s)
    (f : MvPolynomial (Fin n) ℝ) : act P f = ∑ α ∈ s, coeff α P * dpow α f := by
  unfold act
  apply Finset.sum_subset hs
  intro α _ hα
  rw [notMem_support_iff.mp hα, zero_mul]

theorem dpow_add {n : ℕ} (α : Fin n →₀ ℕ) (f g : MvPolynomial (Fin n) ℝ) :
    dpow α (f + g) = dpow α f + dpow α g := by
  ext γ
  simp [coeff_dpow, add_mul]

theorem dpow_zero' {n : ℕ} (α : Fin n →₀ ℕ) : dpow α (0 : MvPolynomial (Fin n) ℝ) = 0 := by
  ext γ
  simp [coeff_dpow]

theorem act_add_right {n : ℕ} (P : Op n) (f g : MvPolynomial (Fin n) ℝ) :
    act P (f + g) = act P f + act P g := by
  unfold act
  simp [dpow_add, mul_add, Finset.sum_add_distrib]

theorem act_zero_left {n : ℕ} (f : MvPolynomial (Fin n) ℝ) : act (0 : Op n) f = 0 := by
  simp [act]

theorem act_add_left {n : ℕ} (P Q : Op n) (f : MvPolynomial (Fin n) ℝ) :
    act (P + Q) f = act P f + act Q f := by
  classical
  have h1 := act_eq_sum (P + Q) (P.support ∪ Q.support) support_add f
  have h2 := act_eq_sum P (P.support ∪ Q.support) Finset.subset_union_left f
  have h3 := act_eq_sum Q (P.support ∪ Q.support) Finset.subset_union_right f
  rw [h1, h2, h3, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro α _
  rw [coeff_add, add_mul]

theorem act_monomial {n : ℕ} (α : Fin n →₀ ℕ) (c : MvPolynomial (Fin n) ℝ)
    (f : MvPolynomial (Fin n) ℝ) : act (monomial α c : Op n) f = c * dpow α f := by
  rw [act_eq_sum _ {α} support_monomial_subset, Finset.sum_singleton, coeff_monomial, if_pos rfl]

theorem act_sum {n : ℕ} {ι : Type*} (s : Finset ι) (P : ι → Op n) (f : MvPolynomial (Fin n) ℝ) :
    act (∑ j ∈ s, P j) f = ∑ j ∈ s, act (P j) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [act_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, act_add_left, ih]

theorem act_mul_X {n : ℕ} (i : Fin n) (P : Op n) (f : MvPolynomial (Fin n) ℝ) :
    act (P * X i) f = act P (pderiv i f) := by
  induction P using MvPolynomial.induction_on' with
  | monomial α c =>
    have hX : (X i : Op n) = monomial (Finsupp.single i 1) 1 := rfl
    rw [hX, monomial_mul, act_monomial, act_monomial, mul_one, dpow_pderiv_left]
  | add p q hp hq => rw [add_mul, act_add_left, act_add_left, hp, hq]

noncomputable def dx {n : ℕ} (i : Fin n) (P : Op n) : Op n :=
  ∑ α ∈ P.support, monomial α (pderiv i (coeff α P))

theorem coeff_dx {n : ℕ} (i : Fin n) (P : Op n) (α : Fin n →₀ ℕ) :
    coeff α (dx i P) = pderiv i (coeff α P) := by
  classical
  unfold dx
  rw [coeff_sum]
  simp_rw [coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases h : α ∈ P.support
  · rw [if_pos h]
  · rw [if_neg h, notMem_support_iff.mp h, map_zero]

theorem support_dx {n : ℕ} (i : Fin n) (P : Op n) : (dx i P).support ⊆ P.support := by
  intro α hα
  rw [mem_support_iff, coeff_dx] at hα
  rw [mem_support_iff]
  intro h
  apply hα
  rw [h, map_zero]

theorem act_dx {n : ℕ} (i : Fin n) (P : Op n) (f : MvPolynomial (Fin n) ℝ) :
    pderiv i (act P f) = act (dx i P) f + act P (pderiv i f) := by
  rw [act_eq_sum (dx i P) P.support (support_dx i P) f]
  unfold act
  rw [map_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro α _
  rw [coeff_dx, Derivation.leibniz, dpow_pderiv_right, ← dpow_pderiv_left]
  simp only [smul_eq_mul]
  ring

theorem pderiv_comm' {n : ℕ} (i j : Fin n) (f : MvPolynomial (Fin n) ℝ) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  ext m
  rw [coeff_pderiv, coeff_pderiv, coeff_pderiv, coeff_pderiv]
  by_cases h : i = j
  · subst h
    rfl
  · have e1 : m + Finsupp.single i 1 + Finsupp.single j 1 =
        m + Finsupp.single j 1 + Finsupp.single i 1 := by abel
    rw [e1]
    simp [h, Ne.symm h]
    ring

theorem lap_pderiv {n : ℕ} (j : Fin n) (f : MvPolynomial (Fin n) ℝ) :
    lap (pderiv j f) = pderiv j (lap f) := by
  unfold lap
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [pderiv_comm' i j f, pderiv_comm' i j (pderiv i f)]

noncomputable def Pl {n : ℕ} (D : Op n) : Op n :=
  ∑ i, (dx i (dx i D) + (dx i D * X i + dx i D * X i) + D * X i * X i)

theorem lap_act {n : ℕ} (D : Op n) (f : MvPolynomial (Fin n) ℝ) :
    lap (act D f) = act (Pl D) f := by
  unfold lap Pl
  rw [act_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [act_dx i D f, map_add, act_dx i (dx i D) f, act_dx i D (pderiv i f)]
  simp only [act_add_left, act_mul_X]
  ring

theorem act_sum_right {n : ℕ} {ι : Type*} (s : Finset ι) (P : Op n)
    (f : ι → MvPolynomial (Fin n) ℝ) : act P (∑ j ∈ s, f j) = ∑ j ∈ s, act P (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    unfold act
    simp [dpow_zero']
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, act_add_right, ih]

theorem lap_add {n : ℕ} (p q : MvPolynomial (Fin n) ℝ) : lap (p + q) = lap p + lap q := by
  unfold lap
  simp [Finset.sum_add_distrib]

theorem lap_smul {n : ℕ} (c : ℝ) (p : MvPolynomial (Fin n) ℝ) : lap (c • p) = c • lap p := by
  unfold lap
  simp [Finset.smul_sum]

theorem coeff_lap {n : ℕ} (γ : Fin n →₀ ℕ) (p : MvPolynomial (Fin n) ℝ) :
    coeff γ (lap p) = ∑ i, coeff (γ + Finsupp.single i 1 + Finsupp.single i 1) p *
      (((γ i + 1 + 1) * (γ i + 1) : ℕ) : ℝ) := by
  unfold lap
  rw [coeff_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_pderiv, coeff_pderiv]
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]
  push_cast
  ring

theorem coeff_lap_iter_zero {n : ℕ} (a : MvPolynomial (Fin n) ℝ) :
    ∀ (k : ℕ) (γ : Fin n →₀ ℕ), a.totalDegree < Finsupp.degree γ + 2 * k →
      coeff γ (lap^[k] a) = 0 := by
  intro k
  induction k with
  | zero =>
    intro γ h
    rw [Function.iterate_zero_apply]
    exact coeff_eq_zero_of_totalDegree_lt (by rw [← Finsupp.degree_apply]; omega)
  | succ k ih =>
    intro γ h
    rw [Function.iterate_succ_apply', coeff_lap]
    apply Finset.sum_eq_zero
    intro i _
    have hd : Finsupp.degree (γ + Finsupp.single i 1 + Finsupp.single i 1) = Finsupp.degree γ + 2 := by
      simp [Finsupp.degree_single]
    rw [ih _ (by omega), zero_mul]

theorem lap_iter_eq_zero {n : ℕ} (a : MvPolynomial (Fin n) ℝ) (k : ℕ) (hk : a.totalDegree < 2 * k) :
    lap^[k] a = 0 := by
  ext γ
  rw [coeff_lap_iter_zero a k γ (by omega)]
  simp

/-- The coefficient sequence of the harmonic extension. -/
noncomputable def vseq {m : ℕ} (a b : MvPolynomial (Fin m) ℝ) (j : ℕ) : MvPolynomial (Fin m) ℝ :=
  (((-1 : ℝ) ^ (j / 2) / (j.factorial : ℝ)) • (lap^[j / 2] (if j % 2 = 0 then a else b)))

theorem vseq_succ_succ {m : ℕ} (a b : MvPolynomial (Fin m) ℝ) (j : ℕ) :
    vseq a b (j + 2) = (-(1 / (((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ)))) • lap (vseq a b j) := by
  unfold vseq
  have h1 : (j + 2) / 2 = j / 2 + 1 := by omega
  have h2 : (j + 2) % 2 = j % 2 := by omega
  rw [h1, h2, Function.iterate_succ_apply', lap_smul, smul_smul]
  congr 1
  rw [Nat.factorial_succ, Nat.factorial_succ, pow_succ]
  have hj : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have h3 : ((j + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have h4 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem vseq_zero {m : ℕ} (a b : MvPolynomial (Fin m) ℝ) : vseq a b 0 = a := by
  simp [vseq]

theorem vseq_one {m : ℕ} (a b : MvPolynomial (Fin m) ℝ) : vseq a b 1 = b := by
  simp [vseq]

theorem vseq_eq_zero {m : ℕ} (a b : MvPolynomial (Fin m) ℝ) (j : ℕ)
    (hj : 2 * (max a.totalDegree b.totalDegree + 1) ≤ j) : vseq a b j = 0 := by
  unfold vseq
  have h : lap^[j / 2] (if j % 2 = 0 then a else b) = 0 := by
    apply lap_iter_eq_zero
    split_ifs
    · have := le_max_left a.totalDegree b.totalDegree
      omega
    · have := le_max_right a.totalDegree b.totalDegree
      omega
  rw [h, smul_zero]

theorem cons_add_single_zero {m : ℕ} (j : ℕ) (γ : Fin m →₀ ℕ) :
    Finsupp.cons j γ + Finsupp.single 0 1 = Finsupp.cons (j + 1) γ := by
  ext k
  refine Fin.cases ?_ ?_ k
  · simp
  · intro i
    simp

theorem cons_add_single_succ {m : ℕ} (j : ℕ) (γ : Fin m →₀ ℕ) (i : Fin m) :
    Finsupp.cons j γ + Finsupp.single i.succ 1 = Finsupp.cons j (γ + Finsupp.single i 1) := by
  ext k
  refine Fin.cases ?_ ?_ k
  · simp
  · intro l
    simp [Finsupp.single_apply]

/-- Harmonic polynomial with prescribed Cauchy data. -/
noncomputable def harm {m : ℕ} (a b : MvPolynomial (Fin m) ℝ) : MvPolynomial (Fin (m + 1)) ℝ :=
  (finSuccEquiv ℝ m).symm (∑ j ∈ Finset.range (2 * (max a.totalDegree b.totalDegree + 1)),
    Polynomial.C (vseq a b j) * Polynomial.X ^ j)

theorem coeff_harm {m : ℕ} (a b : MvPolynomial (Fin m) ℝ) (j : ℕ) (γ : Fin m →₀ ℕ) :
    coeff (Finsupp.cons j γ) (harm a b) = coeff γ (vseq a b j) := by
  unfold harm
  rw [← finSuccEquiv_coeff_coeff, AlgEquiv.apply_symm_apply, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  by_cases hj : j ∈ Finset.range (2 * (max a.totalDegree b.totalDegree + 1))
  · rw [if_pos hj]
  · rw [if_neg hj, vseq_eq_zero a b j (by simpa using hj)]

theorem harm_lap {m : ℕ} (a b : MvPolynomial (Fin m) ℝ) : lap (harm a b) = 0 := by
  have key : ∀ (j : ℕ) (γ : Fin m →₀ ℕ), coeff (Finsupp.cons j γ) (lap (harm a b)) = 0 := by
    intro j γ
    rw [coeff_lap, Fin.sum_univ_succ]
    simp only [cons_add_single_zero, cons_add_single_succ, coeff_harm, Finsupp.cons_zero,
      Finsupp.cons_succ]
    have h := coeff_lap γ (vseq a b j)
    rw [vseq_succ_succ, coeff_smul, smul_eq_mul, h]
    have h3 : ((j + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have h4 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at h3 h4 ⊢
    field_simp
    ring
  ext μ
  rw [← Finsupp.cons_tail μ, key, coeff_zero]

theorem harm_cauchy {m : ℕ} (a b : MvPolynomial (Fin m) ℝ) (γ : Fin m →₀ ℕ) :
    coeff (Finsupp.cons 0 γ) (harm a b) = coeff γ a ∧
      coeff (Finsupp.cons 1 γ) (harm a b) = coeff γ b := by
  rw [coeff_harm, coeff_harm, vseq_zero, vseq_one]
  exact ⟨rfl, rfl⟩

theorem wt_self_pos {n : ℕ} (α : Fin n →₀ ℕ) : 0 < wt α α := by
  unfold wt
  apply Finset.prod_pos
  intro j _
  rw [Nat.descFactorial_self]
  exact Nat.factorial_pos _

theorem aux_coeff {m : ℕ} (α β : Fin (m + 1) →₀ ℕ) (e : ℕ) (hβ : β 0 = e) :
    coeff (Finsupp.tail β)
      (if α 0 = e then monomial (Finsupp.tail α) (1 : ℝ) else 0 : MvPolynomial (Fin m) ℝ) =
      if β = α then 1 else 0 := by
  by_cases hα : α 0 = e
  · rw [if_pos hα, coeff_monomial]
    apply if_congr _ rfl rfl
    constructor
    · intro h
      rw [← Finsupp.cons_tail β, ← Finsupp.cons_tail α, hβ, hα, h]
    · intro h
      rw [h]
  · rw [if_neg hα, coeff_zero]
    have : β ≠ α := by
      intro h
      apply hα
      rw [← h, hβ]
    rw [if_neg this]

theorem const_zero {m : ℕ} (R : Op (m + 1)) (hs : ∀ α ∈ R.support, α 0 ≤ 1)
    (hk : ∀ f, lap f = 0 → act R f = 0) (α : Fin (m + 1) →₀ ℕ) :
    constantCoeff (coeff α R) = 0 := by
  classical
  by_cases hα : α ∈ R.support
  swap
  · rw [notMem_support_iff.mp hα, map_zero]
  set A : MvPolynomial (Fin m) ℝ := if α 0 = 0 then monomial (Finsupp.tail α) (1 : ℝ) else 0
    with hA
  set B : MvPolynomial (Fin m) ℝ := if α 0 = 1 then monomial (Finsupp.tail α) (1 : ℝ) else 0
    with hB
  have hu := hk (harm A B) (harm_lap A B)
  have hcoef : ∀ β ∈ R.support, coeff β (harm A B) = if β = α then 1 else 0 := by
    intro β hβ
    have hb := hs β hβ
    have hcb : coeff β (harm A B) = coeff (Finsupp.cons (β 0) (Finsupp.tail β)) (harm A B) := by
      rw [Finsupp.cons_tail]
    rcases (by omega : β 0 = 0 ∨ β 0 = 1) with h0 | h1
    · rw [hcb, h0, (harm_cauchy _ _ _).1]
      exact aux_coeff α β 0 h0
    · rw [hcb, h1, (harm_cauchy _ _ _).2]
      exact aux_coeff α β 1 h1
  have h0 := congrArg constantCoeff hu
  unfold act at h0
  rw [map_sum, map_zero] at h0
  have key : ∀ β ∈ R.support, constantCoeff (dpow β (harm A B)) =
      (if β = α then 1 else 0) * (wt β β : ℝ) := by
    intro β hβ
    rw [constantCoeff_eq, coeff_dpow, zero_add, hcoef β hβ]
  rw [Finset.sum_eq_single α] at h0
  · rw [map_mul, key α hα, if_pos rfl, one_mul] at h0
    have hw : (wt α α : ℝ) ≠ 0 := by exact_mod_cast (wt_self_pos α).ne'
    exact (mul_eq_zero.mp h0).resolve_right hw
  · intro β hβ hne
    rw [map_mul, key β hβ, if_neg hne, zero_mul, mul_zero]
  · intro hnot
    exact absurd hα hnot

theorem kills_dx {n : ℕ} (i : Fin n) (R : Op n) (hk : ∀ f, lap f = 0 → act R f = 0) :
    ∀ f, lap f = 0 → act (dx i R) f = 0 := by
  intro f hf
  have h := act_dx i R f
  rw [hk f hf, map_zero, hk (pderiv i f) (by rw [lap_pderiv, hf, map_zero]), add_zero] at h
  exact h.symm

def Bnd {n : ℕ} (N : ℕ) (R : Op n) : Prop :=
  ∀ α γ, N < Finsupp.degree γ → coeff γ (coeff α R) = 0

theorem bnd_dx_succ {n : ℕ} (N : ℕ) (i : Fin n) (R : Op n) (h : Bnd (N + 1) R) :
    Bnd N (dx i R) := by
  intro α γ hγ
  rw [coeff_dx, coeff_pderiv, h α (γ + Finsupp.single i 1) (by simp [Finsupp.degree_single]; omega),
    zero_mul]

theorem dx_zero_of_bnd {n : ℕ} (i : Fin n) (R : Op n) (h : Bnd 0 R) : dx i R = 0 := by
  ext α γ
  rw [coeff_dx, coeff_pderiv, h α (γ + Finsupp.single i 1) (by simp [Finsupp.degree_single]),
    zero_mul]
  simp

theorem eq_zero_of_pderiv_zero {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (h : ∀ i, pderiv i p = 0)
    (h0 : constantCoeff p = 0) : p = 0 := by
  ext γ
  rw [coeff_zero]
  by_cases hγ : γ = 0
  · subst hγ
    rw [← constantCoeff_eq]
    exact h0
  · obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hγ
    have hi' : γ i ≠ 0 := by simpa using hi
    have h1 := congrArg (coeff (γ - Finsupp.single i 1)) (h i)
    rw [coeff_pderiv, coeff_zero] at h1
    have hle : Finsupp.single i 1 ≤ γ := Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hi')
    rw [tsub_add_cancel_of_le hle] at h1
    have h3 : ((((γ - Finsupp.single i 1 : Fin n →₀ ℕ) i : ℕ) : ℝ) + 1) = (γ i : ℝ) := by
      have : (γ - Finsupp.single i 1 : Fin n →₀ ℕ) i + 1 = γ i := by
        simp
        omega
      exact_mod_cast this
    rw [h3] at h1
    exact (mul_eq_zero.mp h1).resolve_right (by exact_mod_cast hi')

theorem dx_zero_final {m : ℕ} (R : Op (m + 1)) (hs : ∀ α ∈ R.support, α 0 ≤ 1)
    (hk : ∀ f, lap f = 0 → act R f = 0) (h : ∀ i, dx i R = 0) : R = 0 := by
  ext α : 1
  rw [coeff_zero]
  apply eq_zero_of_pderiv_zero
  · intro i
    rw [← coeff_dx, h i, coeff_zero]
  · exact const_zero R hs hk α

theorem kills_zero_aux {m : ℕ} : ∀ (N : ℕ) (R : Op (m + 1)), (∀ α ∈ R.support, α 0 ≤ 1) →
    Bnd N R → (∀ f, lap f = 0 → act R f = 0) → R = 0 := by
  intro N
  induction N with
  | zero =>
    intro R hs hb hk
    exact dx_zero_final R hs hk (fun i => dx_zero_of_bnd i R hb)
  | succ N ih =>
    intro R hs hb hk
    refine dx_zero_final R hs hk (fun i => ?_)
    exact ih (dx i R) (fun α hα => hs α (support_dx i R hα)) (bnd_dx_succ N i R hb)
      (kills_dx i R hk)

theorem kills_zero {m : ℕ} (R : Op (m + 1)) (hs : ∀ α ∈ R.support, α 0 ≤ 1)
    (hk : ∀ f, lap f = 0 → act R f = 0) : R = 0 := by
  apply kills_zero_aux (R.support.sup (fun α => (coeff α R).totalDegree)) R hs _ hk
  intro α γ hγ
  by_cases hα : α ∈ R.support
  · apply coeff_eq_zero_of_totalDegree_lt
    have := Finset.le_sup (f := fun α => (coeff α R).totalDegree) hα
    rw [← Finsupp.degree_apply]
    omega
  · rw [notMem_support_iff.mp hα, coeff_zero]

noncomputable def lapSym (n : ℕ) : Op n := ∑ i, X i * X i

theorem act_mul_lapSym {n : ℕ} (Q : Op n) (f : MvPolynomial (Fin n) ℝ) :
    act (Q * lapSym n) f = act Q (lap f) := by
  unfold lapSym lap
  rw [Finset.mul_sum, act_sum, act_sum_right]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc, act_mul_X, act_mul_X]

theorem div_lap {m : ℕ} (P : Op (m + 1)) :
    ∃ Q R : Op (m + 1), P = Q * lapSym (m + 1) + R ∧ ∀ α ∈ R.support, α 0 ≤ 1 := by
  classical
  have hq : finSuccEquiv (MvPolynomial (Fin (m + 1)) ℝ) m (lapSym (m + 1)) =
      Polynomial.X ^ 2 + Polynomial.C (∑ i : Fin m, X i * X i) := by
    unfold lapSym
    rw [map_sum, Fin.sum_univ_succ]
    simp only [map_mul, finSuccEquiv_X_zero, finSuccEquiv_X_succ]
    rw [sq, map_sum]
    simp only [map_mul]
  set e := finSuccEquiv (MvPolynomial (Fin (m + 1)) ℝ) m with he
  have hmon : (e (lapSym (m + 1))).Monic := by
    rw [hq]
    exact Polynomial.monic_X_pow_add_C _ (by norm_num)
  have hdeg : (e (lapSym (m + 1))).degree = 2 := by
    rw [hq]
    exact Polynomial.degree_X_pow_add_C (by norm_num) _
  have hdiv := Polynomial.modByMonic_add_div (e P) (e (lapSym (m + 1)))
  have hlt := Polynomial.degree_modByMonic_lt (e P) hmon
  refine ⟨e.symm ((e P) /ₘ (e (lapSym (m + 1)))), e.symm ((e P) %ₘ (e (lapSym (m + 1)))), ?_, ?_⟩
  · apply e.injective
    rw [map_add, map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    exact hdiv.symm.trans ((add_comm _ _).trans (congrArg (· + _) (mul_comm _ _)))
  · intro α hα
    by_contra hcon
    have h2 : 2 ≤ α 0 := by omega
    rw [mem_support_iff] at hα
    apply hα
    rw [← Finsupp.cons_tail α, ← finSuccEquiv_coeff_coeff, AlgEquiv.apply_symm_apply,
      Polynomial.coeff_eq_zero_of_degree_lt, coeff_zero]
    rw [hdeg] at hlt
    exact lt_of_lt_of_le hlt (by exact_mod_cast h2)

end OMA.Aux28277

open OMA.Aux28277 in
theorem OMA.solution : type_of% @OMA.S_mo_28277.main := by
  intro m D hD
  obtain ⟨Q, R, hPQ, hR⟩ := div_lap (Pl D)
  have hkP : ∀ f, lap f = 0 → act (Pl D) f = 0 := by
    intro f hf
    rw [← lap_act]
    exact hD f hf
  have hkR : ∀ f, lap f = 0 → act R f = 0 := by
    intro f hf
    have h := hkP f hf
    rw [hPQ, act_add_left, act_mul_lapSym, hf] at h
    have h0 : act Q (0 : MvPolynomial (Fin (m + 1)) ℝ) = 0 := by
      unfold act
      simp [dpow_zero']
    rw [h0, zero_add] at h
    exact h
  have hR0 : R = 0 := kills_zero R hR hkR
  refine ⟨Q, fun f => ?_⟩
  rw [lap_act, hPQ, hR0, add_zero, act_mul_lapSym]
