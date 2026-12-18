import OMAReductions.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1_H3_R1

open scoped ArithmeticFunction.sigma

namespace CAStructure

noncomputable def fw (e : ℝ) (k : ℕ) : ℝ := (σ 1 k : ℝ) / k / (k : ℝ) ^ e

lemma sigma_split {p a r : ℕ} (hr : p.Coprime r) :
    σ 1 (p ^ a * r) = σ 1 (p ^ a) * σ 1 r :=
  ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hr.pow_left a)

lemma sigma_pos' {n : ℕ} (hn : 0 < n) : (0 : ℝ) < σ 1 n := by
  have : 0 < σ 1 n := ArithmeticFunction.sigma_pos 1 n hn.ne'
  exact_mod_cast this

lemma fw_pos (e : ℝ) {k : ℕ} (hk : 0 < k) : 0 < fw e k := by
  unfold fw
  have h1 := sigma_pos' hk
  have h2 : (0 : ℝ) < k := by exact_mod_cast hk
  positivity

lemma ident (e : ℝ) {p b r : ℕ} (hp : p.Prime) (hr : p.Coprime r) (r0 : 0 < r) :
    fw e (p ^ (b + 1) * r) * ((σ 1 (p ^ b) : ℝ) * (p : ℝ) ^ (1 + e)) =
      fw e (p ^ b * r) * σ 1 (p ^ (b + 1)) := by
  unfold fw
  rw [sigma_split hr, sigma_split hr]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hk0 : (0 : ℝ) < ((p ^ b * r : ℕ) : ℝ) := by
    have : 0 < p ^ b * r := Nat.mul_pos (pow_pos hp.pos _) r0
    exact_mod_cast this
  have hk1 : ((p ^ (b + 1) * r : ℕ) : ℝ) = (p : ℝ) * ((p ^ b * r : ℕ) : ℝ) := by
    push_cast; ring
  rw [hk1, Real.mul_rpow hp0.le hk0.le, Real.rpow_add hp0, Real.rpow_one]
  have h1 : (0 : ℝ) < (p : ℝ) ^ e := Real.rpow_pos_of_pos hp0 e
  have h2 : (0 : ℝ) < ((p ^ b * r : ℕ) : ℝ) ^ e := Real.rpow_pos_of_pos hk0 e
  field_simp
  push_cast
  ring

lemma sigma_geom {p : ℕ} (hp : p.Prime) (j : ℕ) :
    (σ 1 (p ^ j) : ℝ) = ((p : ℝ) ^ (j + 1) - 1) / ((p : ℝ) - 1) := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  push_cast
  have : (p : ℝ) ≠ 1 := by exact_mod_cast hp.one_lt.ne'
  exact geom_sum_eq this _

lemma local_up {e : ℝ} {m : ℕ} (m0 : m ≠ 0)
    (hmax : ∀ k : ℕ, 0 < k → (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e)
    {p : ℕ} (hp : p.Prime) :
    (σ 1 (p ^ (m.factorization p + 1)) : ℝ) ≤ σ 1 (p ^ m.factorization p) * (p : ℝ) ^ (1 + e) := by
  set a := m.factorization p
  set r := m / p ^ a
  have hm : p ^ a * r = m := Nat.ordProj_mul_ordCompl_eq_self m p
  have hr : p.Coprime r := Nat.coprime_ordCompl hp m0
  have r0 : 0 < r := Nat.ordCompl_pos p m0
  have key := ident e (b := a) hp hr r0
  rw [hm] at key
  have h1 : fw e (p ^ (a + 1) * r) ≤ fw e m := hmax _ (Nat.mul_pos (pow_pos hp.pos _) r0)
  have f0 : 0 < fw e m := fw_pos e (Nat.pos_of_ne_zero m0)
  have hs : (0 : ℝ) ≤ (σ 1 (p ^ a) : ℝ) * (p : ℝ) ^ (1 + e) := by positivity
  have : fw e m * σ 1 (p ^ (a + 1)) ≤ fw e m * ((σ 1 (p ^ a) : ℝ) * (p : ℝ) ^ (1 + e)) := by
    rw [← key]; exact mul_le_mul_of_nonneg_right h1 hs
  exact le_of_mul_le_mul_left this f0

lemma local_down {e : ℝ} {m : ℕ} (m0 : m ≠ 0)
    (hmax : ∀ k : ℕ, 0 < k → (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e)
    {p : ℕ} (hp : p.Prime) (ha : 1 ≤ m.factorization p) :
    (σ 1 (p ^ (m.factorization p - 1)) : ℝ) * (p : ℝ) ^ (1 + e) ≤ σ 1 (p ^ m.factorization p) := by
  set a := m.factorization p
  set r := m / p ^ a
  have hm : p ^ a * r = m := Nat.ordProj_mul_ordCompl_eq_self m p
  have hr : p.Coprime r := Nat.coprime_ordCompl hp m0
  have r0 : 0 < r := Nat.ordCompl_pos p m0
  have key := ident e (b := a - 1) hp hr r0
  rw [Nat.sub_add_cancel ha, hm] at key
  have h1 : fw e (p ^ (a - 1) * r) ≤ fw e m := hmax _ (Nat.mul_pos (pow_pos hp.pos _) r0)
  have f0 : 0 < fw e m := fw_pos e (Nat.pos_of_ne_zero m0)
  have hs : (0 : ℝ) ≤ (σ 1 (p ^ a) : ℝ) := by positivity
  have : fw e m * ((σ 1 (p ^ (a - 1)) : ℝ) * (p : ℝ) ^ (1 + e)) ≤ fw e m * σ 1 (p ^ a) := by
    rw [key]; exact mul_le_mul_of_nonneg_right h1 hs
  exact le_of_mul_le_mul_left this f0


lemma up_form {p a : ℕ} (hp : p.Prime) {X : ℝ}
    (h : (σ 1 (p ^ (a + 1)) : ℝ) ≤ σ 1 (p ^ a) * X) :
    ((p : ℝ) ^ (a + 2) - 1) / ((p : ℝ) ^ (a + 1) - 1) ≤ X := by
  rw [sigma_geom hp, sigma_geom hp] at h
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have d0 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have q0 : (0 : ℝ) < (p : ℝ) ^ (a + 1) - 1 := by
    have : (1 : ℝ) < (p : ℝ) ^ (a + 1) := one_lt_pow₀ p1 (by omega)
    linarith
  rw [div_le_iff₀ q0]
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right d0] at h
  linarith

lemma down_form {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) {X : ℝ}
    (h : (σ 1 (p ^ (a - 1)) : ℝ) * X ≤ σ 1 (p ^ a)) :
    X ≤ ((p : ℝ) ^ (a + 1) - 1) / ((p : ℝ) ^ a - 1) := by
  rw [sigma_geom hp, sigma_geom hp, Nat.sub_add_cancel ha] at h
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have d0 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have q0 : (0 : ℝ) < (p : ℝ) ^ a - 1 := by
    have : (1 : ℝ) < (p : ℝ) ^ a := one_lt_pow₀ p1 (by omega)
    linarith
  rw [le_div_iff₀ q0]
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right d0] at h
  linarith

lemma ratio_le {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    ((p : ℝ) ^ (a + 1) - 1) / ((p : ℝ) ^ a - 1) ≤ p + 1 := by
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have q0 : (0 : ℝ) < (p : ℝ) ^ a - 1 := by
    have : (1 : ℝ) < (p : ℝ) ^ a := one_lt_pow₀ p1 (by omega)
    linarith
  have hpa : (p : ℝ) ≤ (p : ℝ) ^ a := by
    calc (p : ℝ) = (p : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (p : ℝ) ^ a := pow_le_pow_right₀ p1.le ha
  rw [div_le_iff₀ q0, pow_succ]
  nlinarith

lemma rpow_split {p : ℕ} (hp : p.Prime) (e : ℝ) :
    (p : ℝ) ^ (1 + e) = (p : ℝ) * (p : ℝ) ^ e := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [Real.rpow_add hp0, Real.rpow_one]

lemma absent {e : ℝ} {m : ℕ} (m0 : m ≠ 0)
    (hmax : ∀ k : ℕ, 0 < k → (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e)
    {q : ℕ} (hq : q.Prime) (hqm : m.factorization q = 0) :
    1 + 1 / (q : ℝ) ≤ (q : ℝ) ^ e := by
  have h := local_up m0 hmax hq
  have s1 : (σ 1 q : ℝ) = 1 + q := by
    have := ArithmeticFunction.sigma_one_apply_prime_pow hq (i := 1)
    rw [pow_one] at this
    rw [this]
    simp [Finset.sum_range_succ]
  have s0 : (σ 1 1 : ℝ) = 1 := by
    rw [ArithmeticFunction.isMultiplicative_sigma.map_one]; simp
  rw [hqm, zero_add, pow_zero, pow_one, s1, s0, one_mul, rpow_split hq] at h
  have q0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hh : 1 + 1 / (q : ℝ) = (1 + q) / q := by field_simp; ring
  rw [hh, div_le_iff₀ q0]
  linarith

lemma present_upper {e : ℝ} {m : ℕ} (m0 : m ≠ 0)
    (hmax : ∀ k : ℕ, 0 < k → (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e)
    {p : ℕ} (hp : p.Prime) (ha : 1 ≤ m.factorization p) :
    (p : ℝ) ^ e ≤ 1 + 1 / (p : ℝ) := by
  have h := (down_form hp ha (local_down m0 hmax hp ha)).trans (ratio_le hp ha)
  rw [rpow_split hp] at h
  have p0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hh : 1 + 1 / (p : ℝ) = (p + 1) / p := by field_simp
  rw [hh, le_div_iff₀ p0]
  linarith

theorem solution_main : OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1_H3_R1.H1 := by
  intro m hm h4 e he _ hmax
  have m0 : m ≠ 0 := by omega
  have hne : m.primeFactors.Nonempty := by
    rw [← Finset.card_pos]; omega
  set P := m.primeFactors.max' hne with hPdef
  have hPmem : P ∈ m.primeFactors := Finset.max'_mem _ _
  have hPp : P.Prime := Nat.prime_of_mem_primeFactors hPmem
  have hle : ∀ p ∈ m.primeFactors, p ≤ P := fun p hp => Finset.le_max' _ p hp
  have fac_pos : ∀ p ∈ m.primeFactors, 1 ≤ m.factorization p := fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd m0 (Nat.dvd_of_mem_primeFactors hp)
  have fac_zero : ∀ p, p ∉ m.primeFactors → m.factorization p = 0 := fun p hp => by
    rwa [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp
  have hseg : m.primeFactors = Nat.primesLE P := by
    ext p
    rw [Nat.mem_primesLE]
    constructor
    · intro hp
      exact ⟨hle p hp, Nat.prime_of_mem_primeFactors hp⟩
    · rintro ⟨hpP, hp⟩
      by_contra hpm
      have hlt : p < P := lt_of_le_of_ne hpP (fun h => hpm (h ▸ hPmem))
      have h1 := absent m0 hmax hp (fac_zero p hpm)
      have h2 := present_upper m0 hmax hPp (fac_pos P hPmem)
      have p0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
      have hlt' : (p : ℝ) < P := by exact_mod_cast hlt
      have h3 : (p : ℝ) ^ e < (P : ℝ) ^ e := Real.rpow_lt_rpow p0.le hlt' he
      have h4 : 1 / (P : ℝ) < 1 / (p : ℝ) := one_div_lt_one_div_of_lt p0 hlt'
      linarith
  have hP7 : 7 ≤ P := by
    by_contra h7
    have hsub : m.primeFactors ⊆ Nat.primesLE 6 := by
      intro p hp
      rw [Nat.mem_primesLE]
      exact ⟨by have := hle p hp; omega, Nat.prime_of_mem_primeFactors hp⟩
    have hc := Finset.card_le_card hsub
    have : (Nat.primesLE 6).card = 3 := by decide
    omega
  refine ⟨P, hPp, hP7, hseg, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [← hseg] at hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have ha := fac_pos p hp
    exact ⟨ha, up_form hpp (local_up m0 hmax hpp), down_form hpp ha (local_down m0 hmax hpp ha)⟩
  · intro q hq hPq
    apply absent m0 hmax hq
    apply fac_zero
    intro hqm
    have := hle q hqm
    omega
  · rw [← hseg]
    have hs := ArithmeticFunction.isMultiplicative_sigma.multiplicative_factorization (σ 1) m0
    have hm' := Nat.prod_factorization_pow_eq_self m0
    rw [Finsupp.prod, Nat.support_factorization] at hs hm'
    conv_lhs => rw [hs]; arg 2; rw [← hm']
    push_cast
    rw [← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    rw [sigma_geom hpp]
    have p1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
    have d0 : (p : ℝ) - 1 ≠ 0 := by linarith
    have p0 : (p : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  · rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization, hseg]

end CAStructure

theorem OMA.solution : OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1_H3_R1.H1 :=
  CAStructure.solution_main
