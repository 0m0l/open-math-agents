import OMAStatements.S_mo_28277

open OMA.S_mo_28277

namespace OMA.P_mo_28277

open MvPolynomial

lemma descFactorial_add (k b a : ℕ) :
    k.descFactorial (b + a) = k.descFactorial b * (k - b).descFactorial a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [← Nat.add_assoc, Nat.descFactorial_succ, Nat.descFactorial_succ, ih, Nat.sub_sub]
    ring

lemma dpow_eq_sum_subset {n : ℕ} {α : Fin n →₀ ℕ} {f : MvPolynomial (Fin n) ℝ}
    {s : Finset (Fin n →₀ ℕ)} (hs : f.support ⊆ s) :
    dpow α f = ∑ e ∈ s, if α ≤ e then
      monomial (e - α) (coeff e f * ((∏ j, (e j).descFactorial (α j) : ℕ) : ℝ)) else 0 := by
  unfold dpow
  refine Finset.sum_subset hs fun e _ he => ?_
  rw [MvPolynomial.notMem_support_iff] at he
  simp [he]

lemma dpow_add_right {n : ℕ} (α : Fin n →₀ ℕ) (f g : MvPolynomial (Fin n) ℝ) :
    dpow α (f + g) = dpow α f + dpow α g := by
  classical
  have h1 : (f + g).support ⊆ f.support ∪ g.support := Finsupp.support_add
  rw [dpow_eq_sum_subset h1,
    dpow_eq_sum_subset Finset.subset_union_left,
    dpow_eq_sum_subset Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp [coeff_add, add_mul, map_add]

lemma dpow_zero_right {n : ℕ} (α : Fin n →₀ ℕ) :
    dpow α (0 : MvPolynomial (Fin n) ℝ) = 0 := by
  simp [dpow]

lemma dpow_sum {n : ℕ} {ι : Type*} (α : Fin n →₀ ℕ) (s : Finset ι)
    (f : ι → MvPolynomial (Fin n) ℝ) :
    dpow α (∑ i ∈ s, f i) = ∑ i ∈ s, dpow α (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dpow_zero_right]
  | insert a s ha ih => simp [Finset.sum_insert ha, dpow_add_right, ih]

lemma dpow_monomial {n : ℕ} (α e : Fin n →₀ ℕ) (c : ℝ) :
    dpow α (monomial e c) = if α ≤ e then
      monomial (e - α) (c * ((∏ j, (e j).descFactorial (α j) : ℕ) : ℝ)) else 0 := by
  by_cases hc : c = 0
  · subst hc
    simp [dpow_zero_right]
  · unfold dpow
    rw [MvPolynomial.support_monomial, if_neg hc, Finset.sum_singleton, coeff_monomial, if_pos rfl]

lemma dpow_zero {n : ℕ} (f : MvPolynomial (Fin n) ℝ) : dpow 0 f = f := by
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => simp [dpow_add_right, hf, hg]
  | monomial e c => simp [dpow_monomial]

lemma dpow_single_one {n : ℕ} (i : Fin n) (f : MvPolynomial (Fin n) ℝ) :
    dpow (Finsupp.single i 1) f = pderiv i f := by
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => simp [dpow_add_right, map_add, hf, hg]
  | monomial e c =>
    rw [dpow_monomial, pderiv_monomial]
    by_cases h : Finsupp.single i 1 ≤ e
    · rw [if_pos h]
      have hprod : (∏ j : Fin n, (e j).descFactorial (Finsupp.single i 1 j)) = e i := by
        refine (Finset.prod_eq_single i (fun j _ hj => ?_) (fun hi => by simp at hi)).trans ?_
        · simp [Finsupp.single_eq_of_ne hj]
        · simp
      rw [hprod]
    · have hi : e i = 0 := by
        by_contra hne
        apply h
        intro j
        by_cases hj : j = i
        · subst hj; rw [Finsupp.single_eq_same]; exact Nat.pos_of_ne_zero hne
        · simp [Finsupp.single_eq_of_ne hj]
      rw [if_neg h, hi]
      simp

lemma dpow_add {n : ℕ} (α β : Fin n →₀ ℕ) (f : MvPolynomial (Fin n) ℝ) :
    dpow (α + β) f = dpow α (dpow β f) := by
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => simp [dpow_add_right, hf, hg]
  | monomial e c =>
    by_cases hβ : β ≤ e
    · have heq : α + β ≤ e ↔ α ≤ e - β := by
        constructor <;> intro h j
        · have := h j; simp only [Finsupp.add_apply, Finsupp.tsub_apply] at *; omega
        · have h1 := h j; have h2 := hβ j; simp only [Finsupp.add_apply, Finsupp.tsub_apply] at *; omega
      rw [dpow_monomial, dpow_monomial, if_pos hβ, dpow_monomial]
      by_cases hα : α ≤ e - β
      · rw [if_pos (heq.mpr hα), if_pos hα]
        have hsub : e - (α + β) = e - β - α := by
          ext j; simp only [Finsupp.tsub_apply, Finsupp.add_apply]; omega
        have hprod : (∏ j, (e j).descFactorial ((α + β) j)) =
            (∏ j, (e j).descFactorial (β j)) * (∏ j, (e j - β j).descFactorial (α j)) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ => ?_
          simp only [Finsupp.add_apply, add_comm (α j) (β j), descFactorial_add]
        rw [hsub, hprod, Nat.cast_mul, mul_assoc]
        simp only [Finsupp.tsub_apply]
      · rw [if_neg (mt heq.mp hα), if_neg hα]
    · have hαβ : ¬ (α + β ≤ e) := fun h => hβ (le_trans (le_add_of_nonneg_left bot_le) h)
      rw [dpow_monomial, if_neg hαβ, dpow_monomial, if_neg hβ, dpow_zero_right]

lemma dpow_add_single_one {n : ℕ} (α : Fin n →₀ ℕ) (i : Fin n) (f : MvPolynomial (Fin n) ℝ) :
    dpow (α + Finsupp.single i 1) f = pderiv i (dpow α f) := by
  rw [add_comm, dpow_add, dpow_single_one]

lemma dpow_add_single_two {n : ℕ} (α : Fin n →₀ ℕ) (i : Fin n) (f : MvPolynomial (Fin n) ℝ) :
    dpow (α + Finsupp.single i 2) f = pderiv i (pderiv i (dpow α f)) := by
  have h2 : Finsupp.single i 2 = Finsupp.single i 1 + Finsupp.single i 1 := by
    ext j; by_cases hj : j = i <;> simp [hj]
  rw [h2, ← add_assoc, dpow_add_single_one, dpow_add_single_one]

lemma dpow_single_two_comm {n : ℕ} (α : Fin n →₀ ℕ) (i : Fin n) (f : MvPolynomial (Fin n) ℝ) :
    dpow (α + Finsupp.single i 2) f = dpow α (pderiv i (pderiv i f)) := by
  have h2 : Finsupp.single i 2 = Finsupp.single i 1 + Finsupp.single i 1 := by
    ext j; by_cases hj : j = i <;> simp [hj]
  rw [dpow_add, h2, dpow_add, dpow_single_one, dpow_single_one]

lemma act_add {n : ℕ} (D₁ D₂ : MvPolynomial (Fin n) (MvPolynomial (Fin n) ℝ))
    (f : MvPolynomial (Fin n) ℝ) :
    act (D₁ + D₂) f = act D₁ f + act D₂ f := by
  classical
  have h1 : (D₁ + D₂).support ⊆ D₁.support ∪ D₂.support := Finsupp.support_add
  have extend : ∀ D : MvPolynomial (Fin n) (MvPolynomial (Fin n) ℝ),
      D.support ⊆ D₁.support ∪ D₂.support →
      act D f = ∑ α ∈ D₁.support ∪ D₂.support, D.coeff α * dpow α f := by
    intro D hs
    unfold act
    refine Finset.sum_subset hs fun α _ hα => ?_
    rw [MvPolynomial.notMem_support_iff] at hα
    simp [hα]
  rw [extend _ h1, extend D₁ Finset.subset_union_left, extend D₂ Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp [coeff_add, add_mul]

lemma act_zero {n : ℕ} (f : MvPolynomial (Fin n) ℝ) :
    act (0 : MvPolynomial (Fin n) (MvPolynomial (Fin n) ℝ)) f = 0 := by
  simp [act]

lemma act_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (D : ι → MvPolynomial (Fin n) (MvPolynomial (Fin n) ℝ))
    (f : MvPolynomial (Fin n) ℝ) :
    act (∑ i ∈ s, D i) f = ∑ i ∈ s, act (D i) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [act_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, act_add, ih]

lemma act_monomial {n : ℕ} (α : Fin n →₀ ℕ) (c : MvPolynomial (Fin n) ℝ)
    (f : MvPolynomial (Fin n) ℝ) :
    act (monomial α c) f = c * dpow α f := by
  by_cases hc : c = 0
  · subst hc; simp [act_zero]
  · unfold act
    rw [MvPolynomial.support_monomial, if_neg hc, Finset.sum_singleton, coeff_monomial, if_pos rfl]

noncomputable def lapOp (n : ℕ) : MvPolynomial (Fin n) (MvPolynomial (Fin n) ℝ) :=
  ∑ i : Fin n, (X i) ^ 2

lemma act_mul_lapOp {n : ℕ} (δ : MvPolynomial (Fin n) (MvPolynomial (Fin n) ℝ))
    (f : MvPolynomial (Fin n) ℝ) :
    act (δ * lapOp n) f = act δ (lap f) := by
  induction δ using MvPolynomial.induction_on' with
  | add D₁ D₂ h₁ h₂ => simp [add_mul, act_add, h₁, h₂]
  | monomial α c =>
    rw [act_monomial, lapOp, Finset.mul_sum, act_sum]
    have hterm : ∀ i : Fin n,
        act (monomial α c * (X i : MvPolynomial (Fin n) (MvPolynomial (Fin n) ℝ)) ^ 2) f =
        c * dpow α (pderiv i (pderiv i f)) := by
      intro i
      have hx2 : (X i : MvPolynomial (Fin n) (MvPolynomial (Fin n) ℝ)) ^ 2 =
          monomial (Finsupp.single i 2) 1 := by
        have hexp : Finsupp.single i 1 + Finsupp.single i 1 = Finsupp.single i 2 := by
          ext j; by_cases hj : j = i <;> simp [hj]
        rw [sq, X, monomial_mul, one_mul, hexp]
      rw [hx2, monomial_mul, mul_one, act_monomial, dpow_single_two_comm]
    simp_rw [hterm, ← Finset.mul_sum, ← dpow_sum, lap]

lemma exists_act_lap_act {n : ℕ} (D : MvPolynomial (Fin n) (MvPolynomial (Fin n) ℝ)) :
    ∃ E : MvPolynomial (Fin n) (MvPolynomial (Fin n) ℝ),
      ∀ f : MvPolynomial (Fin n) ℝ, lap (act D f) = act E f := by
  induction D using MvPolynomial.induction_on' with
  | add D₁ D₂ h₁ h₂ =>
    obtain ⟨E₁, hE₁⟩ := h₁
    obtain ⟨E₂, hE₂⟩ := h₂
    refine ⟨E₁ + E₂, fun f => ?_⟩
    have hlap : ∀ a b : MvPolynomial (Fin n) ℝ, lap (a + b) = lap a + lap b := fun a b => by
      simp [lap, map_add, Finset.sum_add_distrib]
    rw [act_add, hlap, hE₁, hE₂, act_add]
  | monomial α c =>
    refine ⟨∑ i : Fin n, (monomial α (pderiv i (pderiv i c)) +
      monomial (α + Finsupp.single i 1) (2 * pderiv i c) +
      monomial (α + Finsupp.single i 2) c), fun f => ?_⟩
    rw [act_monomial, act_sum, lap]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [act_add, act_add, act_monomial, act_monomial, act_monomial,
      dpow_add_single_one, dpow_add_single_two, pderiv_mul, map_add, pderiv_mul, pderiv_mul]
    ring

noncomputable def lap' (m : ℕ) (g : MvPolynomial (Fin m) ℝ) : MvPolynomial (Fin m) ℝ :=
  ∑ j : Fin m, pderiv j (pderiv j g)

lemma lap'_zero (m : ℕ) : lap' m 0 = 0 := by
  simp [lap']

lemma pderiv_pderiv_monomial_bound {m : ℕ} (j : Fin m) (e : Fin m →₀ ℕ) (c : ℝ)
    (d : ℕ) (hd : ∑ k, e k ≤ d) :
    ∀ e' ∈ (pderiv j (pderiv j (monomial e c))).support, ∑ k, e' k + 2 ≤ d := by
  rw [pderiv_monomial, pderiv_monomial]
  intro e' he'
  have h1 : e' = e - Finsupp.single j 1 - Finsupp.single j 1 :=
    Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he')
  have hcoeff : c * (e j : ℝ) * (((e - Finsupp.single j 1 : Fin m →₀ ℕ) j) : ℝ) ≠ 0 := by
    intro hz
    rw [hz, monomial_zero, support_zero] at he'
    exact Finset.notMem_empty e' he'
  have hej2 : (e - Finsupp.single j 1 : Fin m →₀ ℕ) j ≠ 0 := by
    intro h0; apply hcoeff; simp [h0]
  have hej_ge2 : 2 ≤ e j := by
    simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at hej2
    omega
  rw [h1]
  have hsum : ∑ k : Fin m, (e - Finsupp.single j 1 - Finsupp.single j 1 : Fin m →₀ ℕ) k + 2 =
      ∑ k : Fin m, e k := by
    have hterm : ∀ k : Fin m,
        (e - Finsupp.single j 1 - Finsupp.single j 1 : Fin m →₀ ℕ) k =
        if k = j then e k - 2 else e k := by
      intro k
      by_cases hk : k = j
      · subst hk; simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, ↓reduceIte]; omega
      · simp [Finsupp.single_eq_of_ne hk, hk]
    simp_rw [hterm]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hsplit : (∑ k ∈ Finset.univ.erase j, if k = j then e k - 2 else e k) =
        ∑ k ∈ Finset.univ.erase j, e k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      simp [(Finset.mem_erase.mp hk).1]
    rw [if_pos rfl, hsplit]
    have hsplit2 := Finset.add_sum_erase Finset.univ e (Finset.mem_univ j)
    omega
  omega

lemma lap'_iterate_eq_zero {m : ℕ} (γ : Fin m →₀ ℕ) :
    (lap' m)^[∑ j, γ j + 1] (monomial γ (1 : ℝ)) = 0 := by
  have aux : ∀ k (g : MvPolynomial (Fin m) ℝ) (d : ℕ),
      (∀ e ∈ g.support, ∑ j, e j ≤ d) → d < 2 * k → (lap' m)^[k] g = 0 := by
    intro k
    induction k with
    | zero => intro g d _ hlt; omega
    | succ k ih =>
      intro g d hg hlt
      by_cases hd : d ≤ 1
      · have hzero : lap' m g = 0 := by
          unfold lap'
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [show g = ∑ e ∈ g.support, monomial e (coeff e g) from g.as_sum]
          simp only [map_sum]
          refine Finset.sum_eq_zero fun e he => ?_
          rw [pderiv_monomial, pderiv_monomial]
          have hle := hg e he
          have hej : e j ≤ 1 := by
            have := Finset.single_le_sum (f := fun j => e j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
            omega
          by_cases hej0 : e j = 0
          · simp [hej0]
          · have : e j = 1 := by omega
            simp [this]
        rw [Function.iterate_succ_apply, hzero]
        clear hzero ih hlt hg hd
        induction k with
        | zero => rfl
        | succ k ihk => rw [Function.iterate_succ_apply', ihk, lap'_zero]
      · have hg' : ∀ e' ∈ (lap' m g).support, ∑ j, e' j ≤ d - 2 := by
          intro e' he'
          rw [show g = ∑ e ∈ g.support, monomial e (coeff e g) from g.as_sum] at he'
          unfold lap' at he'
          simp only [map_sum] at he'
          have ⟨j, hj⟩ : ∃ j : Fin m,
              coeff e' (∑ e ∈ g.support, pderiv j (pderiv j (monomial e (coeff e g)))) ≠ 0 := by
            rw [MvPolynomial.mem_support_iff] at he'
            by_contra hnone; push_neg at hnone
            apply he'
            rw [coeff_sum]
            exact Finset.sum_eq_zero fun j _ => hnone j
          have ⟨e, he, hee'⟩ : ∃ e ∈ g.support,
              e' ∈ (pderiv j (pderiv j (monomial e (coeff e g)))).support := by
            by_contra hnone; push_neg at hnone
            apply hj
            rw [coeff_sum]
            refine Finset.sum_eq_zero fun e he => MvPolynomial.notMem_support_iff.mp (hnone e he)
          have hb := pderiv_pderiv_monomial_bound j e (coeff e g) d (hg e he) e' hee'
          omega
        rw [Function.iterate_succ_apply]
        refine ih (lap' m g) (d - 2) hg' (by omega)
  refine aux (∑ j, γ j + 1) (monomial γ 1) (∑ j, γ j) ?_ (by omega)
  intro e he
  rw [MvPolynomial.support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at he
  subst he; exact le_rfl

noncomputable def ι {m : ℕ} : MvPolynomial (Fin m) ℝ →ₐ[ℝ] MvPolynomial (Fin (m + 1)) ℝ :=
  MvPolynomial.rename Fin.succ

lemma pderiv_zero_ι {m : ℕ} (g : MvPolynomial (Fin m) ℝ) : pderiv 0 (ι g) = 0 := by
  induction g using MvPolynomial.induction_on with
  | C a => simp [ι, pderiv_C]
  | add f g hf hg => simp [map_add, hf, hg]
  | mul_X p j hp =>
    simp only [ι, map_mul, rename_X, pderiv_mul, pderiv_X_of_ne (Fin.succ_ne_zero j), mul_zero,
      add_zero]
    rw [← ι, hp, zero_mul]

lemma pderiv_succ_ι {m : ℕ} (j : Fin m) (g : MvPolynomial (Fin m) ℝ) :
    pderiv (Fin.succ j) (ι g) = ι (pderiv j g) :=
  pderiv_rename (Fin.succ_injective m) j g

lemma pderiv_succ_X_zero_pow_mul_ι {m : ℕ} (j : Fin m) (k : ℕ) (g : MvPolynomial (Fin m) ℝ) :
    pderiv (Fin.succ j) (X 0 ^ k * ι g) = X 0 ^ k * ι (pderiv j g) := by
  rw [pderiv_mul, pderiv_pow, pderiv_X_of_ne (Fin.succ_ne_zero j).symm, mul_zero, zero_mul,
    zero_add, pderiv_succ_ι]

lemma pderiv_zero_X_zero_pow_mul_ι {m : ℕ} (k : ℕ) (g : MvPolynomial (Fin m) ℝ) :
    pderiv 0 (X 0 ^ k * ι g) = C (k : ℝ) * X 0 ^ (k - 1) * ι g := by
  rw [pderiv_mul, pderiv_pow, pderiv_X_self, mul_one, pderiv_zero_ι, mul_zero, add_zero]
  simp

noncomputable def harmEven {m : ℕ} (N : ℕ) (g : MvPolynomial (Fin m) ℝ) :
    MvPolynomial (Fin (m + 1)) ℝ :=
  ∑ k ∈ Finset.range (N + 1),
    C ((-1 : ℝ) ^ k / ((2 * k).factorial : ℝ)) * (X 0 ^ (2 * k) * ι ((lap' m)^[k] g))

noncomputable def harmOdd {m : ℕ} (N : ℕ) (g : MvPolynomial (Fin m) ℝ) :
    MvPolynomial (Fin (m + 1)) ℝ :=
  ∑ k ∈ Finset.range (N + 1),
    C ((-1 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ)) * (X 0 ^ (2 * k + 1) * ι ((lap' m)^[k] g))

lemma lap_harmEven {m : ℕ} (N : ℕ) (g : MvPolynomial (Fin m) ℝ)
    (hg : (lap' m)^[N + 1] g = 0) :
    lap (harmEven N g) = 0 := by
  unfold lap harmEven
  rw [Fin.sum_univ_succ]
  simp only [map_sum]
  have h0_zero : pderiv 0 (pderiv 0 (C ((-1 : ℝ) ^ 0 / ((2 * 0).factorial : ℝ)) *
      (X 0 ^ (2 * 0) * ι ((lap' m)^[0] g)))) = 0 := by
    simp [pderiv_C_mul, pderiv_zero_ι]
  have h0_succ : ∀ t : ℕ,
      pderiv 0 (pderiv 0 (C ((-1 : ℝ) ^ (t + 1) / ((2 * (t + 1)).factorial : ℝ)) *
        (X 0 ^ (2 * (t + 1)) * ι ((lap' m)^[t + 1] g)))) =
      - (C ((-1 : ℝ) ^ t / ((2 * t).factorial : ℝ)) *
        (X 0 ^ (2 * t) * ι ((lap' m)^[t + 1] g))) := by
    intro t
    rw [pderiv_C_mul, pderiv_zero_X_zero_pow_mul_ι, mul_assoc, pderiv_C_mul, pderiv_C_mul,
      pderiv_zero_X_zero_pow_mul_ι]
    have hsub1 : 2 * (t + 1) - 1 = 2 * t + 1 := by omega
    have hsub2 : 2 * t + 1 - 1 = 2 * t := by omega
    rw [hsub1, hsub2]
    have hcoeff : (-1 : ℝ) ^ (t + 1) / ((2 * (t + 1)).factorial : ℝ) *
        ((2 * (t + 1) : ℕ) : ℝ) * ((2 * t + 1 : ℕ) : ℝ) =
        - ((-1 : ℝ) ^ t / ((2 * t).factorial : ℝ)) := by
      rw [show 2 * (t + 1) = (2 * t + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      have h1 : ((2 * t).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2 : ((2 * t + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h3 : ((2 * t + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [pow_succ]
      field_simp
    simp only [mul_assoc]
    rw [← mul_assoc (C _), ← map_mul, ← mul_assoc (C _), ← map_mul, hcoeff, map_neg, neg_mul]
  have hs0 : (∑ k ∈ Finset.range (N + 1), pderiv 0 (pderiv 0 (C ((-1 : ℝ) ^ k / ((2 * k).factorial : ℝ)) *
      (X 0 ^ (2 * k) * ι ((lap' m)^[k] g))))) =
      - ∑ t ∈ Finset.range N, C ((-1 : ℝ) ^ t / ((2 * t).factorial : ℝ)) *
        (X 0 ^ (2 * t) * ι ((lap' m)^[t + 1] g)) := by
    rw [Finset.sum_range_succ', h0_zero, add_zero, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ => h0_succ t
  have hs_succ : (∑ j : Fin m, ∑ k ∈ Finset.range (N + 1),
      pderiv j.succ (pderiv j.succ (C ((-1 : ℝ) ^ k / ((2 * k).factorial : ℝ)) *
        (X 0 ^ (2 * k) * ι ((lap' m)^[k] g))))) =
      ∑ k ∈ Finset.range (N + 1), C ((-1 : ℝ) ^ k / ((2 * k).factorial : ℝ)) *
        (X 0 ^ (2 * k) * ι ((lap' m)^[k + 1] g)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hterm : ∀ j : Fin m,
        pderiv j.succ (pderiv j.succ (C ((-1 : ℝ) ^ k / ((2 * k).factorial : ℝ)) *
          (X 0 ^ (2 * k) * ι ((lap' m)^[k] g)))) =
        C ((-1 : ℝ) ^ k / ((2 * k).factorial : ℝ)) *
          (X 0 ^ (2 * k) * ι (pderiv j (pderiv j ((lap' m)^[k] g)))) := by
      intro j
      rw [pderiv_C_mul, pderiv_succ_X_zero_pow_mul_ι, pderiv_C_mul, pderiv_succ_X_zero_pow_mul_ι]
    simp_rw [hterm, ← Finset.mul_sum, ← map_sum]
    rw [show (∑ j : Fin m, pderiv j (pderiv j ((lap' m)^[k] g))) = (lap' m)^[k + 1] g by
      rw [Function.iterate_succ_apply', lap']]
  rw [hs0, hs_succ, Finset.sum_range_succ, hg, map_zero, mul_zero, mul_zero, add_zero, neg_add_cancel]

lemma lap_harmOdd {m : ℕ} (N : ℕ) (g : MvPolynomial (Fin m) ℝ)
    (hg : (lap' m)^[N + 1] g = 0) :
    lap (harmOdd N g) = 0 := by
  unfold lap harmOdd
  rw [Fin.sum_univ_succ]
  simp only [map_sum]
  have h0_zero : pderiv 0 (pderiv 0 (C ((-1 : ℝ) ^ 0 / ((2 * 0 + 1).factorial : ℝ)) *
      (X 0 ^ (2 * 0 + 1) * ι ((lap' m)^[0] g)))) = 0 := by
    rw [pderiv_C_mul, pderiv_zero_X_zero_pow_mul_ι]
    simp [pderiv_C_mul, pderiv_zero_ι]
  have h0_succ : ∀ t : ℕ,
      pderiv 0 (pderiv 0 (C ((-1 : ℝ) ^ (t + 1) / ((2 * (t + 1) + 1).factorial : ℝ)) *
        (X 0 ^ (2 * (t + 1) + 1) * ι ((lap' m)^[t + 1] g)))) =
      - (C ((-1 : ℝ) ^ t / ((2 * t + 1).factorial : ℝ)) *
        (X 0 ^ (2 * t + 1) * ι ((lap' m)^[t + 1] g))) := by
    intro t
    rw [pderiv_C_mul, pderiv_zero_X_zero_pow_mul_ι, mul_assoc, pderiv_C_mul, pderiv_C_mul,
      pderiv_zero_X_zero_pow_mul_ι]
    have hsub1 : 2 * (t + 1) + 1 - 1 = 2 * t + 2 := by omega
    have hsub2 : 2 * t + 2 - 1 = 2 * t + 1 := by omega
    rw [hsub1, hsub2]
    have hcoeff : (-1 : ℝ) ^ (t + 1) / ((2 * (t + 1) + 1).factorial : ℝ) *
        ((2 * (t + 1) + 1 : ℕ) : ℝ) * ((2 * t + 2 : ℕ) : ℝ) =
        - ((-1 : ℝ) ^ t / ((2 * t + 1).factorial : ℝ)) := by
      rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 1 + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      have h1 : ((2 * t + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2 : ((2 * t + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h3 : ((2 * t + 1 + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [pow_succ]
      field_simp
      ring
    simp only [mul_assoc]
    rw [← mul_assoc (C _), ← map_mul, ← mul_assoc (C _), ← map_mul, hcoeff, map_neg, neg_mul]
  have hs0 : (∑ k ∈ Finset.range (N + 1), pderiv 0 (pderiv 0 (C ((-1 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ)) *
      (X 0 ^ (2 * k + 1) * ι ((lap' m)^[k] g))))) =
      - ∑ t ∈ Finset.range N, C ((-1 : ℝ) ^ t / ((2 * t + 1).factorial : ℝ)) *
        (X 0 ^ (2 * t + 1) * ι ((lap' m)^[t + 1] g)) := by
    rw [Finset.sum_range_succ', h0_zero, add_zero, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ => h0_succ t
  have hs_succ : (∑ j : Fin m, ∑ k ∈ Finset.range (N + 1),
      pderiv j.succ (pderiv j.succ (C ((-1 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ)) *
        (X 0 ^ (2 * k + 1) * ι ((lap' m)^[k] g))))) =
      ∑ k ∈ Finset.range (N + 1), C ((-1 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ)) *
        (X 0 ^ (2 * k + 1) * ι ((lap' m)^[k + 1] g)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hterm : ∀ j : Fin m,
        pderiv j.succ (pderiv j.succ (C ((-1 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ)) *
          (X 0 ^ (2 * k + 1) * ι ((lap' m)^[k] g)))) =
        C ((-1 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ)) *
          (X 0 ^ (2 * k + 1) * ι (pderiv j (pderiv j ((lap' m)^[k] g)))) := by
      intro j
      rw [pderiv_C_mul, pderiv_succ_X_zero_pow_mul_ι, pderiv_C_mul, pderiv_succ_X_zero_pow_mul_ι]
    simp_rw [hterm, ← Finset.mul_sum, ← map_sum]
    rw [show (∑ j : Fin m, pderiv j (pderiv j ((lap' m)^[k] g))) = (lap' m)^[k + 1] g by
      rw [Function.iterate_succ_apply', lap']]
  rw [hs0, hs_succ, Finset.sum_range_succ, hg, map_zero, mul_zero, mul_zero, add_zero, neg_add_cancel]

lemma coeff_X_zero_pow_mul_ι_eq_zero {m : ℕ} (d : ℕ) (p : MvPolynomial (Fin m) ℝ)
    (β : Fin (m + 1) →₀ ℕ) (hβ : β 0 ≠ d) :
    coeff β (X 0 ^ d * ι p) = 0 := by
  induction p using MvPolynomial.induction_on' with
  | add f g hf hg => simp [mul_add, hf, hg]
  | monomial η c =>
    have hx : (X 0 : MvPolynomial (Fin (m + 1)) ℝ) ^ d = monomial (Finsupp.single 0 d) 1 := by
      simp [X_pow_eq_monomial]
    have hι : ι (monomial η c) = monomial (Finsupp.mapDomain Fin.succ η) c := by
      simp [ι, rename_monomial]
    rw [hx, hι, monomial_mul, one_mul, coeff_monomial]
    rw [if_neg]
    intro heq
    apply hβ
    rw [← heq]
    simp [Finsupp.mapDomain_notin_range]

lemma coeff_harmEven {m : ℕ} (N : ℕ) (γ : Fin m →₀ ℕ) (β : Fin (m + 1) →₀ ℕ)
    (hβ : β 0 ≤ 1) :
    coeff β (harmEven N (monomial γ 1)) =
      if β = Finsupp.mapDomain Fin.succ γ then 1 else 0 := by
  unfold harmEven
  rw [coeff_sum]
  rw [Finset.sum_eq_single 0]
  · simp only [pow_zero, mul_zero, Nat.factorial_zero, Nat.cast_one, div_one, map_one, one_mul,
      Function.iterate_zero, id_eq, ι, rename_monomial, coeff_monomial, eq_comm]
  · intro k _ hk
    rw [C_mul', coeff_smul, coeff_X_zero_pow_mul_ι_eq_zero (2 * k) _ β (by omega), smul_zero]
  · intro h0; simp at h0

lemma coeff_harmOdd {m : ℕ} (N : ℕ) (γ : Fin m →₀ ℕ) (β : Fin (m + 1) →₀ ℕ)
    (hβ : β 0 ≤ 1) :
    coeff β (harmOdd N (monomial γ 1)) =
      if β = Finsupp.single 0 1 + Finsupp.mapDomain Fin.succ γ then 1 else 0 := by
  unfold harmOdd
  rw [coeff_sum]
  rw [Finset.sum_eq_single 0]
  · simp only [pow_zero, mul_zero, zero_add, Nat.factorial_one, Nat.cast_one, div_one, map_one,
      one_mul, pow_one, Function.iterate_zero, id_eq]
    have hx : (X 0 : MvPolynomial (Fin (m + 1)) ℝ) = monomial (Finsupp.single 0 1) 1 := rfl
    have hι : ι (monomial γ 1) = monomial (Finsupp.mapDomain Fin.succ γ) 1 := by
      simp [ι, rename_monomial]
    rw [hx, hι, monomial_mul, mul_one, coeff_monomial]
    simp only [eq_comm]
  · intro k _ hk
    rw [C_mul', coeff_smul, coeff_X_zero_pow_mul_ι_eq_zero (2 * k + 1) _ β (by omega), smul_zero]
  · intro h0; simp at h0

noncomputable def shift {n : ℕ} (x : Fin n → ℝ) :
    MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  MvPolynomial.aeval (fun i => X i - C (x i))

lemma eval_shift {n : ℕ} (x : Fin n → ℝ) (g : MvPolynomial (Fin n) ℝ) :
    eval x (shift x g) = eval 0 g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp [shift]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [shift, hp]

lemma pderiv_shift {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (g : MvPolynomial (Fin n) ℝ) :
    pderiv i (shift x g) = shift x (pderiv i g) := by
  induction g using MvPolynomial.induction_on with
  | C a => simp [shift, pderiv_C]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    have hx : shift x (X j) = X j - C (x j) := by simp [shift]
    rw [map_mul, hx, pderiv_mul, pderiv_mul, map_add, map_mul, map_mul, hx, hp,
      map_sub, pderiv_C, sub_zero]
    by_cases hij : j = i
    · subst hij; simp
    · simp [pderiv_X_of_ne hij]

lemma lap_shift {n : ℕ} (x : Fin n → ℝ) (g : MvPolynomial (Fin n) ℝ) :
    lap (shift x g) = shift x (lap g) := by
  simp [lap, pderiv_shift]

lemma dpow_shift {n : ℕ} (x : Fin n → ℝ) (β : Fin n →₀ ℕ) (g : MvPolynomial (Fin n) ℝ) :
    dpow β (shift x g) = shift x (dpow β g) := by
  induction β using Finsupp.induction with
  | zero => simp [dpow_zero]
  | single_add i k β _ _ ih =>
    have hsingle : ∀ (m : ℕ) (g' : MvPolynomial (Fin n) ℝ),
        dpow (Finsupp.single i m) (shift x g') = shift x (dpow (Finsupp.single i m) g') := by
      intro m g'
      induction m with
      | zero => simp [dpow_zero]
      | succ m ihm =>
        have hm : Finsupp.single i (m + 1) = Finsupp.single i m + Finsupp.single i 1 := by
          ext j; by_cases hj : j = i <;> simp [hj]
        rw [hm, dpow_add_single_one, dpow_add_single_one, ihm, pderiv_shift]
    rw [dpow_add, dpow_add, ih, hsingle]

lemma eval_zero_monomial {n : ℕ} (d : Fin n →₀ ℕ) (a : ℝ) :
    eval 0 (monomial d a) = if d = 0 then a else 0 := by
  by_cases hd : d = 0
  · subst hd; simp
  · rw [if_neg hd, eval_monomial]
    have hne : ∃ i ∈ d.support, d i ≠ 0 := by
      have : d.support.Nonempty := Finsupp.support_nonempty_iff.mpr hd
      obtain ⟨i, hi⟩ := this
      exact ⟨i, hi, Finsupp.mem_support_iff.mp hi⟩
    obtain ⟨i, hi, hdi⟩ := hne
    rw [Finsupp.prod, Finset.prod_eq_zero hi]
    · ring
    · simp [zero_pow hdi]

lemma eval_zero_dpow {n : ℕ} (β : Fin n →₀ ℕ) (h : MvPolynomial (Fin n) ℝ) :
    eval 0 (dpow β h) = coeff β h * ((∏ j, (β j).factorial : ℕ) : ℝ) := by
  induction h using MvPolynomial.induction_on' with
  | add f g hf hg => rw [dpow_add_right, map_add, coeff_add, add_mul, hf, hg]
  | monomial e c =>
    rw [dpow_monomial]
    by_cases hβ : β ≤ e
    · rw [if_pos hβ, eval_zero_monomial, coeff_monomial]
      by_cases he : e = β
      · subst he; simp [Nat.descFactorial_self]
      · have hsub : e - β ≠ 0 := fun h0 => he (le_antisymm (tsub_eq_zero_iff_le.mp h0) hβ)
        rw [if_neg hsub, if_neg he, zero_mul]
    · have hne : e ≠ β := fun h => hβ (le_of_eq h.symm)
      rw [if_neg hβ, map_zero, coeff_monomial, if_neg hne, zero_mul]

lemma eval_act {n : ℕ} (x : Fin n → ℝ)
    (D : MvPolynomial (Fin n) (MvPolynomial (Fin n) ℝ)) (f : MvPolynomial (Fin n) ℝ) :
    eval x (act D f) = ∑ β ∈ D.support, eval x (D.coeff β) * eval x (dpow β f) := by
  unfold act
  simp [map_sum]

end OMA.P_mo_28277

theorem OMA.solution : type_of% @OMA.S_mo_28277.main := by
  intro m D hD
  obtain ⟨E, hE⟩ := OMA.P_mo_28277.exists_act_lap_act D
  have hΛ_eq : MvPolynomial.finSuccEquiv (MvPolynomial (Fin (m + 1)) ℝ) m
        (OMA.P_mo_28277.lapOp (m + 1)) =
      Polynomial.X ^ 2 + Polynomial.C
        (∑ j : Fin m, (MvPolynomial.X j : MvPolynomial (Fin m) (MvPolynomial (Fin (m + 1)) ℝ)) ^ 2) := by
    unfold OMA.P_mo_28277.lapOp
    rw [Fin.sum_univ_succ, map_add, map_pow, MvPolynomial.finSuccEquiv_X_zero, map_sum, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_pow, MvPolynomial.finSuccEquiv_X_succ, Polynomial.C_pow]
  set Λ_poly := MvPolynomial.finSuccEquiv (MvPolynomial (Fin (m + 1)) ℝ) m
    (OMA.P_mo_28277.lapOp (m + 1))
  set c_poly := ∑ j : Fin m,
    (MvPolynomial.X j : MvPolynomial (Fin m) (MvPolynomial (Fin (m + 1)) ℝ)) ^ 2
  have hdeg_lt : (Polynomial.C c_poly).degree <
      (Polynomial.X ^ 2 : Polynomial (MvPolynomial (Fin m) (MvPolynomial (Fin (m + 1)) ℝ))).degree := by
    rw [Polynomial.degree_X_pow 2]
    exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
  have hΛ_monic : Λ_poly.Monic := by
    rw [hΛ_eq]
    exact (Polynomial.monic_X_pow 2).add_of_left hdeg_lt
  have hΛ_natDeg : Λ_poly.natDegree = 2 := by
    rw [hΛ_eq, Polynomial.natDegree_add_eq_left_of_degree_lt hdeg_lt, Polynomial.natDegree_X_pow]
  have hΛ_ne_one : Λ_poly ≠ 1 := by
    intro h
    have := congr_arg Polynomial.natDegree h
    rw [hΛ_natDeg, Polynomial.natDegree_one] at this
    omega
  set e := MvPolynomial.finSuccEquiv (MvPolynomial (Fin (m + 1)) ℝ) m
  set q_poly := (e E) /ₘ Λ_poly
  set r_poly := (e E) %ₘ Λ_poly
  set δ := e.symm q_poly
  set r := e.symm r_poly
  have hdiv : E = δ * OMA.P_mo_28277.lapOp (m + 1) + r := by
    apply e.injective
    rw [map_add, map_mul, e.apply_symm_apply, e.apply_symm_apply]
    change e E = q_poly * Λ_poly + r_poly
    rw [mul_comm q_poly Λ_poly, add_comm (Λ_poly * q_poly) r_poly]
    exact (Polynomial.modByMonic_add_div (e E) Λ_poly).symm
  have hr_deg : ∀ β ∈ r.support, β 0 ≤ 1 := by
    have hr_natDeg : r_poly.natDegree < 2 := by
      rw [← hΛ_natDeg]
      exact Polynomial.natDegree_modByMonic_lt (e E) hΛ_monic hΛ_ne_one
    have hr_deg0 : MvPolynomial.degreeOf 0 r ≤ 1 := by
      have hnd := MvPolynomial.natDegree_finSuccEquiv r
      have he_r : e r = r_poly := e.apply_symm_apply r_poly
      rw [← he_r] at hr_natDeg
      change (e r).natDegree = MvPolynomial.degreeOf 0 r at hnd
      omega
    intro β hβ
    have hsup : β 0 ≤ MvPolynomial.degreeOf 0 r := by
      rw [MvPolynomial.degreeOf_eq_sup]
      exact Finset.le_sup (f := fun b : Fin (m + 1) →₀ ℕ => b 0) hβ
    omega
  have hr_zero : r = 0 := by
    ext1 α
    rw [MvPolynomial.coeff_zero]
    by_contra hα_ne
    have hα_mem : α ∈ r.support := MvPolynomial.mem_support_iff.mpr hα_ne
    have hα0 : α 0 ≤ 1 := hr_deg α hα_mem
    let γ : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j => α j.succ)
    let N : ℕ := ∑ j, γ j
    have hN : (OMA.P_mo_28277.lap' m)^[N + 1] (MvPolynomial.monomial γ (1 : ℝ)) = 0 :=
      OMA.P_mo_28277.lap'_iterate_eq_zero γ
    have hharm : ∃ h : MvPolynomial (Fin (m + 1)) ℝ, lap h = 0 ∧
        ∀ β ∈ r.support, MvPolynomial.coeff β h = if β = α then 1 else 0 := by
      by_cases h0 : α 0 = 0
      · refine ⟨OMA.P_mo_28277.harmEven N (MvPolynomial.monomial γ 1),
          OMA.P_mo_28277.lap_harmEven N _ hN, fun β hβ => ?_⟩
        rw [OMA.P_mo_28277.coeff_harmEven N γ β (hr_deg β hβ)]
        have hmap : Finsupp.mapDomain Fin.succ γ = α := by
          ext i
          refine Fin.cases ?_ ?_ i
          · simp [h0, Finsupp.mapDomain_notin_range]
          · intro j
            rw [Finsupp.mapDomain_apply (Fin.succ_injective m)]
            simp [γ]
        rw [hmap]
      · have h1 : α 0 = 1 := by omega
        refine ⟨OMA.P_mo_28277.harmOdd N (MvPolynomial.monomial γ 1),
          OMA.P_mo_28277.lap_harmOdd N _ hN, fun β hβ => ?_⟩
        rw [OMA.P_mo_28277.coeff_harmOdd N γ β (hr_deg β hβ)]
        have hmap : Finsupp.single 0 1 + Finsupp.mapDomain Fin.succ γ = α := by
          ext i
          refine Fin.cases ?_ ?_ i
          · simp [h1, Finsupp.mapDomain_notin_range]
          · intro j
            simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne (Fin.succ_ne_zero j),
              zero_add]
            rw [Finsupp.mapDomain_apply (Fin.succ_injective m)]
            simp [γ]
        rw [hmap]
    obtain ⟨h, hlap, hcoeff⟩ := hharm
    have hfun : ∀ x : Fin (m + 1) → ℝ, MvPolynomial.eval x (r.coeff α) = 0 := by
      intro x
      let f := OMA.P_mo_28277.shift x h
      have hlap_f : lap f = 0 := by
        rw [OMA.P_mo_28277.lap_shift, hlap, map_zero]
      have hactE : act E f = 0 := by
        rw [← hE f]
        exact hD f hlap_f
      have hactr : act r f = 0 := by
        have hactδ : act (δ * OMA.P_mo_28277.lapOp (m + 1)) f = 0 := by
          rw [OMA.P_mo_28277.act_mul_lapOp, hlap_f]
          unfold act
          refine Finset.sum_eq_zero fun β _ => ?_
          have hz : dpow β (0 : MvPolynomial (Fin (m + 1)) ℝ) = 0 :=
            OMA.P_mo_28277.dpow_zero_right β
          rw [hz, mul_zero]
        rw [hdiv, OMA.P_mo_28277.act_add, hactδ, zero_add] at hactE
        exact hactE
      have heval : MvPolynomial.eval x (act r f) = 0 := by rw [hactr, map_zero]
      rw [OMA.P_mo_28277.eval_act] at heval
      have hsum : (∑ β ∈ r.support, MvPolynomial.eval x (r.coeff β) * MvPolynomial.eval x (dpow β f)) =
          MvPolynomial.eval x (r.coeff α) * ((∏ j, (α j).factorial : ℕ) : ℝ) := by
        rw [Finset.sum_eq_single α]
        · have hterm : MvPolynomial.eval x (dpow α f) = ((∏ j, (α j).factorial : ℕ) : ℝ) := by
            rw [show f = OMA.P_mo_28277.shift x h from rfl, OMA.P_mo_28277.dpow_shift,
              OMA.P_mo_28277.eval_shift, OMA.P_mo_28277.eval_zero_dpow, hcoeff α hα_mem, if_pos rfl,
              one_mul]
          rw [hterm]
        · intro β hβ hβα
          have hterm : MvPolynomial.eval x (dpow β f) = 0 := by
            rw [show f = OMA.P_mo_28277.shift x h from rfl, OMA.P_mo_28277.dpow_shift,
              OMA.P_mo_28277.eval_shift, OMA.P_mo_28277.eval_zero_dpow, hcoeff β hβ, if_neg hβα,
              zero_mul]
          rw [hterm, mul_zero]
        · intro hmem; exact absurd hα_mem hmem
      rw [hsum] at heval
      have hfac : ((∏ j, (α j).factorial : ℕ) : ℝ) ≠ 0 := by
        exact Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ => Nat.factorial_ne_zero _)
      exact (mul_eq_zero.mp heval).resolve_right hfac
    exact hα_ne (MvPolynomial.funext hfun)
  refine ⟨δ, fun f => ?_⟩
  rw [hE f, hdiv, hr_zero, add_zero, OMA.P_mo_28277.act_mul_lapOp]
