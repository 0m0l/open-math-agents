import OMAStatements.S_mo_392036

namespace Src.S_mo_392036

noncomputable def f (n : ℕ) (r θ : ℝ) : ℝ :=
  let a (j : ℕ) : ℝ := 2 * Real.pi * (j : ℝ) / (n : ℝ)
  let w (j : ℕ) : ℝ := Real.exp (r * Real.cos (a j + θ))
  ‖(Finset.sum (Finset.range n) (fun j =>
      Complex.exp (Complex.ofReal (a j) * Complex.I) * Complex.ofReal (w j))) /
    Complex.ofReal (Finset.sum (Finset.range n) w)‖

def Claim : Prop :=
    ∀ (n : ℕ) (r : ℝ), 0 < n → 0 ≤ r →
      ∀ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), f n r θ ≤ f n r 0 

end Src.S_mo_392036


namespace Task

open Finset Polynomial Polynomial.Chebyshev
open scoped ComplexConjugate

section DD
variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {x : ι → ℝ} {g : ℝ → ℝ}

noncomputable def ddDenom (s : Finset ι) (x : ι → ℝ) (i : ι) : ℝ :=
  ∏ k ∈ s.erase i, (x i - x k)

lemma erase_erase_insert {i j : ι} (hij : i ≠ j) (hi : i ∈ s) (hj : j ∈ s) :
    s.erase i = insert j ((s.erase j).erase i) := by
  ext k
  simp only [mem_erase, mem_insert]
  constructor
  · rintro ⟨hki, hks⟩
    by_cases hkj : k = j
    · exact Or.inl hkj
    · exact Or.inr ⟨hki, hkj, hks⟩
  · rintro (rfl | ⟨hki, hkj, hks⟩)
    · exact ⟨fun h => hij h.symm, hj⟩
    · exact ⟨hki, hks⟩

lemma ddDenom_eq {i j : ι} (hij : i ≠ j) (hi : i ∈ s) (hj : j ∈ s) :
    ddDenom s x i = (x i - x j) * ddDenom (s.erase j) x i := by
  unfold ddDenom
  rw [erase_erase_insert hij hi hj]
  rw [prod_insert]
  intro h
  simp only [mem_erase] at h
  exact h.2.1 rfl


noncomputable def dd (s : Finset ι) (x : ι → ℝ) (g : ℝ → ℝ) : ℝ :=
  ∑ i ∈ s, g (x i) / ddDenom s x i

end DD

section Rolle

lemma iteratedDeriv_eq_zero_of_forall_eq_zero
    {m : ℕ} {y : Fin (m+1) → ℝ} (hy : StrictMono y)
    {f : ℝ → ℝ} (hf : ContDiff ℝ m f)
    (h0 : ∀ i, f (y i) = 0) :
    ∃ ξ, iteratedDeriv m f ξ = 0 := by
  induction m generalizing f with
  | zero =>
      refine ⟨y 0, ?_⟩
      simpa using h0 0
  | succ m ih =>
      have rolle : ∀ i : Fin (m+1), ∃ ξ ∈ Set.Ioo (y i.castSucc) (y i.succ), deriv f ξ = 0 := by
        intro i
        apply exists_deriv_eq_zero
        · exact hy (Fin.castSucc_lt_succ)
        · exact hf.continuous.continuousOn
        · rw [h0, h0]
      choose z hz using rolle
      have hzmono : StrictMono z := by
        intro i j hij
        have h1 := (hz i).1
        have h2 := (hz j).1
        have hidx : i.succ ≤ j.castSucc := by
          rw [Fin.le_iff_val_le_val]
          exact Nat.succ_le_of_lt hij
        exact lt_of_lt_of_le h1.2 (le_trans (hy.monotone hidx) (le_of_lt h2.1))
      have hcont : ContDiff ℝ m (deriv f) := hf.deriv'
      have hzeros : ∀ i, deriv f (z i) = 0 := fun i => (hz i).2
      obtain ⟨ξ, hξ⟩ := ih hzmono hcont hzeros
      refine ⟨ξ, ?_⟩
      simpa [iteratedDeriv_succ'] using hξ

lemma iteratedDeriv_eq_zero_of_finset
    {m : ℕ} {t : Finset ℝ} (ht : t.card = m+1)
    {F : ℝ → ℝ} (hF : ContDiff ℝ m F)
    (h0 : ∀ y ∈ t, F y = 0) :
    ∃ ξ, iteratedDeriv m F ξ = 0 := by
  let e := t.orderEmbOfFin ht
  apply iteratedDeriv_eq_zero_of_forall_eq_zero (m := m) (y := fun i => e i) e.strictMono hF
  intro i
  exact h0 _ (t.orderEmbOfFin_mem ht i)

end Rolle

section MeanValue
variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {x : ι → ℝ} {g : ℝ → ℝ}

lemma dd_eq_coeff (hs : s.Nonempty) (hx : Set.InjOn x s) :
    dd s x g = (Lagrange.interpolate s x (fun i => g (x i))).coeff (s.card - 1) := by
  have hbasis : ∀ i ∈ s, (Lagrange.basis s x i).coeff (s.card - 1) = (ddDenom s x i)⁻¹ := by
    intro i hi
    have hnd := Lagrange.natDegree_basis hx hi
    have hlc := Lagrange.leadingCoeff_basis hx hi
    rw [← hnd]
    exact hlc
  unfold dd
  rw [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff]
  apply sum_congr rfl
  intro i hi
  rw [Polynomial.coeff_C_mul, hbasis i hi]
  exact div_eq_mul_inv _ _

lemma iteratedDeriv_polynomial_aeval (p : Polynomial ℝ) (m : ℕ) :
    iteratedDeriv m (fun y => (p.aeval y : ℝ)) =
      fun y => (((Polynomial.derivative^[m]) p).aeval y : ℝ) := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih =>
      funext y
      have hd : deriv (fun z => (p.aeval z : ℝ)) =
          fun z => (p.derivative.aeval z : ℝ) := by
        funext z
        exact p.deriv_aeval
      rw [iteratedDeriv_succ', hd, ih]
      rw [Function.iterate_succ_apply]

lemma dd_mean_value (hs : s.Nonempty) (hx : Set.InjOn x s)
    {m : ℕ} (hm0 : m = s.card - 1) (hg : ContDiff ℝ m g) :
    ∃ ξ, iteratedDeriv m g ξ = m.factorial * dd s x g := by
  let p := Lagrange.interpolate s x (fun i => g (x i))
  have hm : m + 1 = s.card := by
    rw [hm0]
    exact Nat.sub_add_cancel (Nonempty.card_pos hs)
  have htcard : (s.image x).card = m + 1 := by
    rw [Finset.card_image_of_injOn hx]
    exact hm.symm
  let F := g - fun y => (p.aeval y : ℝ)
  have hpC : ContDiff ℝ m (fun y => (p.aeval y : ℝ)) := p.contDiff_aeval _
  have hF : ContDiff ℝ m F := hg.sub hpC
  have hzeros : ∀ y ∈ s.image x, F y = 0 := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
    have hev : p.eval (x i) = g (x i) :=
      Lagrange.eval_interpolate_at_node _ hx hi
    simp [F, hev]
  obtain ⟨ξ, hξ⟩ := iteratedDeriv_eq_zero_of_finset htcard hF hzeros
  have hder : iteratedDeriv m F ξ =
      iteratedDeriv m g ξ - iteratedDeriv m (fun y => (p.aeval y : ℝ)) ξ := by
    exact iteratedDeriv_sub hg.contDiffAt hpC.contDiffAt
  have hpoly : iteratedDeriv m (fun y => (p.aeval y : ℝ)) ξ =
      (((Polynomial.derivative^[m]) p).aeval ξ : ℝ) := by
    rw [iteratedDeriv_polynomial_aeval]
  have hnat : ((Polynomial.derivative^[m]) p).natDegree = 0 := by
    have hle := Polynomial.natDegree_iterate_derivative p m
    have hdeg : p.natDegree ≤ m := by
      by_cases hp0 : p = 0
      · simp [hp0]
      · have hlt := Lagrange.degree_interpolate_lt (fun i => g (x i)) hx
        have := (Polynomial.natDegree_lt_iff_degree_lt hp0).mpr hlt
        omega
    omega
  have hconst : ((Polynomial.derivative^[m]) p) = Polynomial.C (((Polynomial.derivative^[m]) p).coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero hnat
  have hcoeff : ((Polynomial.derivative^[m]) p).coeff 0 = m.factorial * dd s x g := by
    rw [Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self, nsmul_eq_mul]
    have hdd := dd_eq_coeff (g := g) hs hx
    rw [← hm0] at hdd
    change dd s x g = p.coeff m at hdd
    rw [← hdd]
  refine ⟨ξ, ?_⟩
  have hFeq : iteratedDeriv m g ξ - iteratedDeriv m (fun y => (p.aeval y : ℝ)) ξ = 0 := by
    rw [← hder]
    exact hξ
  have hge : iteratedDeriv m g ξ = iteratedDeriv m (fun y => (p.aeval y : ℝ)) ξ :=
    sub_eq_zero.mp hFeq
  rw [hge, hpoly]
  have haeval : (((Polynomial.derivative^[m]) p).aeval ξ : ℝ) =
      ((Polynomial.derivative^[m]) p).coeff 0 := by
    conv_lhs => rw [hconst]
    simp
  rw [haeval, hcoeff]

lemma dd_exp_nonneg (hs : s.Nonempty) (hx : Set.InjOn x s) {r : ℝ} (hr : 0 ≤ r)
    {m : ℕ} (hm0 : m = s.card - 1) :
    0 ≤ dd s x (fun y => Real.exp (r * y)) := by
  have hcont : ContDiff ℝ m (fun y => Real.exp (r * y)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  obtain ⟨ξ, hξ⟩ := dd_mean_value (g := fun y => Real.exp (r * y)) hs hx hm0 hcont
  have hiter : iteratedDeriv m (fun y => Real.exp (r * y)) ξ =
      r ^ m * Real.exp (r * ξ) := by
    exact congrFun (iteratedDeriv_exp_const_mul m r) ξ
  have hnn : 0 ≤ m.factorial * dd s x (fun y => Real.exp (r * y)) := by
    rw [← hξ, hiter]
    exact mul_nonneg (pow_nonneg hr _) (Real.exp_pos _).le
  exact nonneg_of_mul_nonneg_right hnn (by exact_mod_cast Nat.factorial_pos m)

lemma dd_mul_sub {j : ι} (hj : j ∈ s) (hx : Set.InjOn x s) :
    dd s x (fun y => y * g y) - x j * dd s x g = dd (s.erase j) x g := by
  unfold dd
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ i ∈ s,
      (x i * g (x i)) / ddDenom s x i - x j * (g (x i) / ddDenom s x i) =
        (if i = j then 0 else g (x i) / ddDenom (s.erase j) x i) := by
    intro i hi
    by_cases hij : i = j
    · subst hij
      simp
      ring
    · have hden := ddDenom_eq (s := s) (x := x) hij hi hj
      have hne : x i - x j ≠ 0 :=
        sub_ne_zero.mpr (fun h => hij (hx hi hj h))
      rw [hden]
      simp only [hij, if_false]
      field_simp [hne]
  calc
    (∑ i ∈ s, ((x i * g (x i)) / ddDenom s x i - x j * (g (x i) / ddDenom s x i))) =
        ∑ i ∈ s, (if i = j then 0 else g (x i) / ddDenom (s.erase j) x i) :=
      sum_congr rfl hterm
    _ = ∑ i ∈ s.erase j, g (x i) / ddDenom (s.erase j) x i := by
      rw [← Finset.sum_erase_add _ _ hj]
      simp only [if_true, add_zero]
      apply sum_congr rfl
      intro i hi
      have hij2 : i ≠ j := (Finset.mem_erase.mp hi).1
      simp [hij2]

lemma exp_combination_nonneg (hs : s.Nonempty) (hcard : 1 < s.card) (hx : Set.InjOn x s)
    {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ (∑ i ∈ s, Real.exp (r * x i)) * dd s x (fun y => y * Real.exp (r * y)) -
      dd s x (fun y => Real.exp (r * y)) * (∑ i ∈ s, x i * Real.exp (r * x i)) := by
  let g := fun y => Real.exp (r * y)
  let H := dd s x g
  let K := dd s x (fun y => y * g y)
  have halg : (∑ i ∈ s, g (x i)) * K - H * (∑ i ∈ s, x i * g (x i)) =
      ∑ i ∈ s, g (x i) * (K - x i * H) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    ring
  have hsub : ∀ i ∈ s, K - x i * H = dd (s.erase i) x g := by
    intro i hi
    exact dd_mul_sub (g := g) hi hx
  have hnn : 0 ≤ ∑ i ∈ s, g (x i) * dd (s.erase i) x g := by
    apply sum_nonneg
    intro i hi
    apply mul_nonneg (Real.exp_pos _).le
    have hne : (s.erase i).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro he
      have := Finset.card_erase_of_mem hi
      rw [he, Finset.card_empty] at this
      omega
    exact dd_exp_nonneg (s := s.erase i) hne
      (hx.mono (Finset.coe_subset.mpr (Finset.erase_subset _ _))) hr rfl
  have hrewrite : (∑ i ∈ s, g (x i)) * K - H * (∑ i ∈ s, x i * g (x i)) =
      ∑ i ∈ s, g (x i) * dd (s.erase i) x g := by
    rw [halg]
    apply sum_congr rfl
    intro i hi
    rw [hsub i hi]
  change 0 ≤ (∑ i ∈ s, g (x i)) * K - H * (∑ i ∈ s, x i * g (x i))
  rw [hrewrite]
  exact hnn

lemma cos_nodes_injOn {n : ℕ} (hn : 0 < n) {θ : ℝ} (hθ0 : 0 < θ) (hθlt : θ < Real.pi / n) :
    Set.InjOn (fun j : ℕ => Real.cos (θ + 2 * Real.pi * (j : ℝ) / n)) ↑(Finset.range n) := by
  intro i hi j hj hcos
  have hi' : i < n := Finset.mem_range.mp hi
  have hj' : j < n := Finset.mem_range.mp hj
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnR' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnZ : (0 : ℤ) < n := by exact_mod_cast hn
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpi2 : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  have hiZ : (i : ℤ) < n := by exact_mod_cast hi'
  have hjZ : (j : ℤ) < n := by exact_mod_cast hj'
  have hiZ0 : (0 : ℤ) ≤ i := by exact_mod_cast Nat.zero_le i
  have hjZ0 : (0 : ℤ) ≤ j := by exact_mod_cast Nat.zero_le j
  rcases Real.cos_eq_cos_iff.mp hcos with ⟨k, hk | hk⟩
  · -- first alternative: angles differ by a multiple of 2π
    have h1 : 2 * Real.pi * (j : ℝ) / n =
        2 * (k : ℝ) * Real.pi + 2 * Real.pi * (i : ℝ) / n := by
      linarith [hk]
    have h2 : (2 * Real.pi * (j : ℝ) / n) * n =
        (2 * (k : ℝ) * Real.pi + 2 * Real.pi * (i : ℝ) / n) * n := by
      rw [h1]
    rw [div_mul_cancel₀ _ hnR, add_mul, div_mul_cancel₀ _ hnR] at h2
    have h3 : (j : ℝ) = (k : ℝ) * n + i := by
      apply mul_left_cancel₀ hpi2
      rw [h2]
      ring
    have h4 : (j : ℤ) = k * (n : ℤ) + i := by exact_mod_cast h3
    have hkn1 : k * (n : ℤ) < n := by omega
    have hkn2 : -(n : ℤ) < k * n := by omega
    have hk0 : k = 0 := by
      by_cases hk1 : 1 ≤ k
      · have hle := mul_le_mul_of_nonneg_right hk1 (le_of_lt hnZ)
        rw [one_mul] at hle
        omega
      · by_cases hkn : k ≤ -1
        · have hle := mul_le_mul_of_nonneg_right hkn (le_of_lt hnZ)
          rw [neg_one_mul] at hle
          omega
        · omega
    subst hk0
    simp at h4
    exact_mod_cast h4.symm
  · -- second alternative: angles sum to a multiple of 2π
    have hcomb : 2 * Real.pi * (i : ℝ) / n + 2 * Real.pi * (j : ℝ) / n =
        2 * Real.pi * ((i : ℝ) + j) / n := by ring
    have h1 : 2 * θ = 2 * (k : ℝ) * Real.pi -
        (2 * Real.pi * (i : ℝ) / n + 2 * Real.pi * (j : ℝ) / n) := by
      linarith [hk]
    rw [hcomb] at h1
    have h2 : 2 * (Real.pi * ((k : ℝ) * n - (i : ℝ) - j) / n) =
        2 * (k : ℝ) * Real.pi - 2 * Real.pi * ((i : ℝ) + j) / n := by
      field_simp [hnR]
      ring
    have hθ : θ = Real.pi * ((k : ℝ) * n - (i : ℝ) - j) / n := by linarith [h1, h2]
    have hA0 : 0 < Real.pi * ((k : ℝ) * n - (i : ℝ) - j) / n := by
      rw [← hθ]
      exact hθ0
    have hA0' : 0 < Real.pi * ((k : ℝ) * n - (i : ℝ) - j) :=
      (div_pos_iff_of_pos_right hnR').mp hA0
    have hA1 : 0 < (k : ℝ) * n - (i : ℝ) - j :=
      pos_of_mul_pos_right hA0' hπ.le
    have hA2 : Real.pi * ((k : ℝ) * n - (i : ℝ) - j) / n < Real.pi / n := by
      rw [← hθ]
      exact hθlt
    have hA2' : Real.pi * ((k : ℝ) * n - (i : ℝ) - j) < Real.pi :=
      (div_lt_div_iff_of_pos_right hnR').mp hA2
    have hA3 : (k : ℝ) * n - (i : ℝ) - j < 1 := by
      have h : Real.pi * ((k : ℝ) * n - (i : ℝ) - j) < Real.pi * 1 := by
        simpa using hA2'
      exact lt_of_mul_lt_mul_left h hπ.le
    have hB0 : (0 : ℤ) < k * (n : ℤ) - (i : ℤ) - j := by exact_mod_cast hA1
    have hB1 : k * (n : ℤ) - (i : ℤ) - j < 1 := by exact_mod_cast hA3
    omega

lemma cheb_factor {n : ℕ} (hn : 0 < n) {θ : ℝ}
    (hx : Set.InjOn (fun j : ℕ => Real.cos (θ + 2 * Real.pi * (j : ℝ) / n)) ↑(Finset.range n)) :
    C ((2 ^ (n - 1) : ℝ)⁻¹) * (T ℝ (n : ℤ) - C (Real.cos ((n : ℝ) * θ))) =
      ∏ j ∈ Finset.range n, (X - C (Real.cos (θ + 2 * Real.pi * (j : ℝ) / n))) := by
  set x := fun j : ℕ => Real.cos (θ + 2 * Real.pi * (j : ℝ) / n) with hxdef
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h2pos : (0 : ℝ) < 2 ^ (n - 1) := by positivity
  have h2ne : (2 ^ (n - 1) : ℝ) ≠ 0 := h2pos.ne'
  have hc0 : (2 ^ (n - 1) : ℝ)⁻¹ ≠ 0 := inv_ne_zero h2ne
  have hdegT : (T ℝ (n : ℤ)).degree = (n : WithBot ℕ) := by
    rw [degree_T]
    simp
  have hdegC : (C (Real.cos ((n : ℝ) * θ))).degree < (T ℝ (n : ℤ)).degree := by
    rw [hdegT]
    by_cases hc : Real.cos ((n : ℝ) * θ) = 0
    · simp [hc, hn]
    · rw [degree_C hc]
      exact_mod_cast hn
  have hdegsub : (T ℝ (n : ℤ) - C (Real.cos ((n : ℝ) * θ))).degree = (n : WithBot ℕ) := by
    rw [degree_sub_eq_left_of_degree_lt hdegC, hdegT]
  have hdegF : (C ((2 ^ (n - 1) : ℝ)⁻¹) * (T ℝ (n : ℤ) - C (Real.cos ((n : ℝ) * θ)))).degree =
      (n : WithBot ℕ) := by
    rw [degree_C_mul hc0, hdegsub]
  have hlcT : (T ℝ (n : ℤ)).leadingCoeff = 2 ^ (n - 1) := by
    rw [leadingCoeff_T]
    simp
  have hlcsub : (T ℝ (n : ℤ) - C (Real.cos ((n : ℝ) * θ))).leadingCoeff = 2 ^ (n - 1) := by
    rw [leadingCoeff_sub_of_degree_lt hdegC, hlcT]
  have hlcF : (C ((2 ^ (n - 1) : ℝ)⁻¹) * (T ℝ (n : ℤ) - C (Real.cos ((n : ℝ) * θ)))).leadingCoeff = 1 := by
    rw [leadingCoeff_mul, leadingCoeff_C, hlcsub]
    exact inv_mul_cancel₀ h2ne
  have hpmonic : (∏ j ∈ Finset.range n, (X - C (x j))).Monic :=
    monic_prod_X_sub_C x (Finset.range n)
  have hpdeg : (∏ j ∈ Finset.range n, (X - C (x j))).degree = (n : WithBot ℕ) := by
    rw [degree_prod_of_monic (Finset.range n) (fun j => X - C (x j)) (fun j _ => monic_X_sub_C (x j))]
    simp
  have hTeval : ∀ j ∈ Finset.range n, (T ℝ (n : ℤ)).eval (x j) = Real.cos ((n : ℝ) * θ) := by
    intro j hj
    have hφ : (n : ℝ) * (θ + 2 * Real.pi * (j : ℝ) / n) =
        (n : ℝ) * θ + (j : ℝ) * (2 * Real.pi) := by
      rw [mul_add, mul_div_cancel₀ _ hnR]
      ring
    have h := T_real_cos (θ + 2 * Real.pi * (j : ℝ) / n) (n : ℤ)
    change (T ℝ (n : ℤ)).eval (Real.cos (θ + 2 * Real.pi * (j : ℝ) / n)) = _
    rw [h]
    have hcast : ((n : ℤ) : ℝ) = (n : ℝ) := by norm_cast
    rw [hcast, hφ]
    exact Real.cos_add_nat_mul_two_pi _ j
  apply eq_of_degree_le_of_eval_index_eq (s := Finset.range n) (v := x) hx
  · rw [hdegF, Finset.card_range]
  · rw [hdegF, hpdeg]
  · rw [hlcF, hpmonic.leadingCoeff]
  · intro j hj
    have hzero : (C ((2 ^ (n - 1) : ℝ)⁻¹) * (T ℝ (n : ℤ) - C (Real.cos ((n : ℝ) * θ)))).eval (x j) = 0 := by
      simp [hTeval j hj]
    have hpzero : (∏ i ∈ Finset.range n, (X - C (x i))).eval (x j) = 0 := by
      rw [eval_prod]
      apply Finset.prod_eq_zero hj
      simp
    rw [hzero, hpzero]

lemma cheb_deriv_sin {n : ℤ} {φ : ℝ} :
    (T ℝ n).derivative.eval (Real.cos φ) * Real.sin φ =
      (n : ℝ) * Real.sin ((n : ℝ) * φ) := by
  have hF : HasDerivAt (fun ψ => (T ℝ n).eval (Real.cos ψ))
      ((T ℝ n).derivative.eval (Real.cos φ) * (-Real.sin φ)) φ := by
    have h1 := (T ℝ n).hasDerivAt (Real.cos φ)
    have h2 := Real.hasDerivAt_cos φ
    exact h1.comp φ h2
  have hG : HasDerivAt (fun ψ => Real.cos ((n : ℝ) * ψ))
      (-Real.sin ((n : ℝ) * φ) * (n : ℝ)) φ := by
    have h1 := Real.hasDerivAt_cos ((n : ℝ) * φ)
    have h2 : HasDerivAt (fun ψ => (n : ℝ) * ψ) (n : ℝ) φ := by
      simpa using (hasDerivAt_id φ).const_mul (n : ℝ)
    exact h1.comp φ h2
  have hfun : (fun ψ => (T ℝ n).eval (Real.cos ψ)) =
      (fun ψ => Real.cos ((n : ℝ) * ψ)) := by
    funext ψ
    exact T_real_cos ψ n
  rw [hfun] at hF
  have huniq := hF.unique hG
  calc
    (T ℝ n).derivative.eval (Real.cos φ) * Real.sin φ =
        -((T ℝ n).derivative.eval (Real.cos φ) * (-Real.sin φ)) := by ring
    _ = -(-Real.sin ((n : ℝ) * φ) * (n : ℝ)) := by rw [huniq]
    _ = (n : ℝ) * Real.sin ((n : ℝ) * φ) := by ring

lemma cheb_derivative_eq {n : ℕ} (hn : 0 < n) {θ : ℝ}
    (hx : Set.InjOn (fun j : ℕ => Real.cos (θ + 2 * Real.pi * (j : ℝ) / n)) ↑(Finset.range n))
    {j : ℕ} (hj : j ∈ Finset.range n) :
    (T ℝ (n : ℤ)).derivative.eval (Real.cos (θ + 2 * Real.pi * (j : ℝ) / n)) =
      2 ^ (n - 1) * ddDenom (Finset.range n)
        (fun j : ℕ => Real.cos (θ + 2 * Real.pi * (j : ℝ) / n)) j := by
  set x := fun j : ℕ => Real.cos (θ + 2 * Real.pi * (j : ℝ) / n) with hxdef
  change (T ℝ (n : ℤ)).derivative.eval (x j) =
      2 ^ (n - 1) * ddDenom (Finset.range n) x j
  have hfact := cheb_factor hn hx
  change C ((2 ^ (n - 1) : ℝ)⁻¹) * (T ℝ (n : ℤ) - C (Real.cos ((n : ℝ) * θ))) =
      ∏ i ∈ Finset.range n, (X - C (x i)) at hfact
  have h2pos : (0 : ℝ) < 2 ^ (n - 1) := by positivity
  have h2ne : (2 ^ (n - 1) : ℝ) ≠ 0 := h2pos.ne'
  have hc0 : (2 ^ (n - 1) : ℝ)⁻¹ ≠ 0 := inv_ne_zero h2ne
  have hderiv : (∏ i ∈ Finset.range n, (X - C (x i))).derivative.eval (x j) =
      ddDenom (Finset.range n) x j := by
    have h₁ : ∀ a ∈ Finset.range n, a ≠ j →
        (eval (x j) ((∏ b ∈ (Finset.range n).erase a, (X - C (x b))) *
          derivative (X - C (x a)))) = 0 := by
      intro a ha haj
      rw [derivative_X_sub_C, mul_one, eval_prod]
      apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨fun h => haj h.symm, hj⟩)
      simp
    have h₂ : j ∉ Finset.range n →
        (eval (x j) ((∏ b ∈ (Finset.range n).erase j, (X - C (x b))) *
          derivative (X - C (x j)))) = 0 := by
      intro h
      exact absurd hj h
    rw [derivative_prod_finset, eval_finsetSum, Finset.sum_eq_single j h₁ h₂]
    simp [ddDenom, derivative_X_sub_C, eval_prod]
  have hfderiv : (C ((2 ^ (n - 1) : ℝ)⁻¹) *
        (T ℝ (n : ℤ) - C (Real.cos ((n : ℝ) * θ)))).derivative.eval (x j) =
      (2 ^ (n - 1) : ℝ)⁻¹ * (T ℝ (n : ℤ)).derivative.eval (x j) := by
    rw [derivative_C_mul, derivative_sub, derivative_C, sub_zero]
    simp [eval_mul, eval_C]
  have h := congrArg (fun q => q.derivative.eval (x j)) hfact
  change (C ((2 ^ (n - 1) : ℝ)⁻¹) *
        (T ℝ (n : ℤ) - C (Real.cos ((n : ℝ) * θ)))).derivative.eval (x j) =
      (∏ i ∈ Finset.range n, (X - C (x i))).derivative.eval (x j) at h
  rw [hfderiv, hderiv] at h
  calc
    (T ℝ (n : ℤ)).derivative.eval (x j) =
        2 ^ (n - 1) * ((2 ^ (n - 1) : ℝ)⁻¹ * (T ℝ (n : ℤ)).derivative.eval (x j)) := by
      rw [← mul_assoc, mul_inv_cancel₀ h2ne, one_mul]
    _ = 2 ^ (n - 1) * ddDenom (Finset.range n) x j := by rw [h]

lemma sum_cos_eq_zero {n : ℕ} (hn : 1 < n) {θ : ℝ} :
    ∑ j ∈ Finset.range n, Real.cos (θ + 2 * Real.pi * (j : ℝ) / n) = 0 := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (lt_trans zero_lt_one hn).ne'
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (lt_trans zero_lt_one hn).ne'
  set ζ := Complex.exp (2 * Real.pi * Complex.I / n) with hζdef
  have hζn : ζ ^ n = 1 := by
    rw [← Complex.exp_nat_mul]
    have harg : (n : ℂ) * (2 * Real.pi * Complex.I / n) = 2 * Real.pi * Complex.I := by
      field_simp [hnC]
    rw [harg]
    exact Complex.exp_two_pi_mul_I
  have hζne : ζ ≠ 1 := by
    intro h
    rw [hζdef, Complex.exp_eq_one_iff] at h
    obtain ⟨k, hk⟩ := h
    -- hk : 2π I / n = k * (2π I)
    have hπI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
      apply mul_ne_zero
      · apply mul_ne_zero
        · norm_num
        · exact_mod_cast Real.pi_ne_zero
      · exact Complex.I_ne_zero
    have hdiv : (2 : ℂ) * Real.pi * Complex.I / n = (1 / n : ℂ) * (2 * Real.pi * Complex.I) := by
      ring
    rw [hdiv] at hk
    have hcancel := mul_right_cancel₀ hπI hk
    -- hcancel : 1 / n = k
    have hreal : (1 : ℝ) / n = k := by
      have := congrArg Complex.re hcancel
      simpa using this
    have hnR' : (1 : ℝ) < n := by exact_mod_cast hn
    have hpos : (0 : ℝ) < 1 / n := by positivity
    have hlt1 : (1 : ℝ) / n < 1 := by
      rw [div_lt_one (by exact_mod_cast (lt_trans zero_lt_one hn))]
      exact hnR'
    have hk0 : (0 : ℝ) < k := hreal ▸ hpos
    have hk1 : (k : ℝ) < 1 := hreal ▸ hlt1
    have hkZ0 : (0 : ℤ) < k := by exact_mod_cast hk0
    have hkZ1 : k < 1 := by exact_mod_cast hk1
    omega
  have hterm : ∀ j : ℕ, Complex.exp ((θ + 2 * Real.pi * (j : ℝ) / n : ℝ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) * ζ ^ j := by
    intro j
    calc
      Complex.exp ((θ + 2 * Real.pi * (j : ℝ) / n : ℝ) * Complex.I) =
          Complex.exp ((θ : ℂ) * Complex.I + (j : ℂ) * (2 * Real.pi * Complex.I / n)) := by
        congr 1
        push_cast
        ring
      _ = Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((j : ℂ) * (2 * Real.pi * Complex.I / n)) :=
        Complex.exp_add _ _
      _ = Complex.exp ((θ : ℂ) * Complex.I) * ζ ^ j := by
        rw [Complex.exp_nat_mul]
  have hsumC : ∑ j ∈ Finset.range n,
      Complex.exp ((θ + 2 * Real.pi * (j : ℝ) / n : ℝ) * Complex.I) = 0 := by
    calc
      ∑ j ∈ Finset.range n, Complex.exp ((θ + 2 * Real.pi * (j : ℝ) / n : ℝ) * Complex.I) =
          ∑ j ∈ Finset.range n, Complex.exp ((θ : ℂ) * Complex.I) * ζ ^ j :=
        Finset.sum_congr rfl (fun j _ => hterm j)
      _ = Complex.exp ((θ : ℂ) * Complex.I) * ∑ j ∈ Finset.range n, ζ ^ j := by
        rw [Finset.mul_sum]
      _ = 0 := by
        rw [geom_sum_eq hζne n, hζn, sub_self, zero_div, mul_zero]
  have hRe : ∀ j : ℕ, (Complex.exp ((θ + 2 * Real.pi * (j : ℝ) / n : ℝ) * Complex.I)).re =
      Real.cos (θ + 2 * Real.pi * (j : ℝ) / n) := by
    intro j
    rw [Complex.exp_mul_I]
    simp only [Complex.add_re, Complex.mul_I_re, Complex.cos_ofReal_re, Complex.sin_ofReal_im,
      neg_zero, sub_zero, add_zero]
  have hsumRe : (∑ j ∈ Finset.range n,
      Complex.exp ((θ + 2 * Real.pi * (j : ℝ) / n : ℝ) * Complex.I)).re =
      ∑ j ∈ Finset.range n, Real.cos (θ + 2 * Real.pi * (j : ℝ) / n) := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl (fun j _ => hRe j)
  have := congrArg Complex.re hsumC
  rw [hsumRe] at this
  simpa using this

lemma sum_cos_mul_exp_nonneg {n : ℕ} (hn : 1 < n) {r θ : ℝ} (hr : 0 ≤ r) :
    0 ≤ ∑ j ∈ Finset.range n, Real.cos (θ + 2 * Real.pi * (j : ℝ) / n) *
      Real.exp (r * Real.cos (θ + 2 * Real.pi * (j : ℝ) / n)) := by
  set x := fun j : ℕ => Real.cos (θ + 2 * Real.pi * (j : ℝ) / n) with hxdef
  set w := fun j : ℕ => Real.exp (r * x j) with hwdef
  have hmono : MonovaryOn x w ↑(Finset.range n) := by
    intro i hi j hj hij
    have hlt : r * x i < r * x j := Real.exp_lt_exp.mp hij
    by_contra hnot
    have hxjlt : x j < x i := lt_of_not_ge hnot
    by_cases hr0 : r = 0
    · simp [hr0] at hlt
    · have hrpos : 0 < r := lt_of_le_of_ne hr (fun h => hr0 h.symm)
      have := mul_lt_mul_of_pos_left hxjlt hrpos
      linarith
  have hcheb := MonovaryOn.sum_mul_sum_le_card_mul_sum (s := Finset.range n) (f := x) (g := w) hmono
  have hsumx : ∑ j ∈ Finset.range n, x j = 0 := sum_cos_eq_zero hn
  rw [hsumx, zero_mul, Finset.card_range] at hcheb
  have hnR' : (0 : ℝ) < n := by exact_mod_cast (lt_trans zero_lt_one hn)
  exact nonneg_of_mul_nonneg_right hcheb hnR'

lemma div_mul_div_eq {A D N w : ℝ} :
    (N / (A * D)) * w = (N / A) * (w / D) := by
  rw [div_mul_eq_mul_div]
  exact (div_mul_div_comm _ _ _ _).symm

lemma mul_div_mul_div_eq {A D N x w : ℝ} :
    x * ((N / (A * D)) * w) = (N / A) * ((x * w) / D) := by
  rw [div_mul_eq_mul_div, mul_div_assoc']
  calc
    x * (N * w) / (A * D) = (N * (x * w)) / (A * D) := by
      congr 1
      ring
    _ = (N / A) * ((x * w) / D) := (div_mul_div_comm _ _ _ _).symm

lemma ddDenom_ne_zero {n : ℕ} {θ : ℝ}
    (hx : Set.InjOn (fun j : ℕ => Real.cos (θ + 2 * Real.pi * (j : ℝ) / n)) ↑(Finset.range n))
    {j : ℕ} (hj : j ∈ Finset.range n) :
    ddDenom (Finset.range n) (fun j : ℕ => Real.cos (θ + 2 * Real.pi * (j : ℝ) / n)) j ≠ 0 := by
  unfold ddDenom
  apply Finset.prod_ne_zero_iff.mpr
  intro k hk
  have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
  have hkmem : k ∈ Finset.range n := (Finset.mem_erase.mp hk).2
  exact sub_ne_zero.mpr (fun h => hkj ((hx hj hkmem h).symm))

lemma sin_node_eq {n : ℕ} (hn : 0 < n) {θ : ℝ}
    (hx : Set.InjOn (fun j : ℕ => Real.cos (θ + 2 * Real.pi * (j : ℝ) / n)) ↑(Finset.range n))
    {j : ℕ} (hj : j ∈ Finset.range n) :
    Real.sin (θ + 2 * Real.pi * (j : ℝ) / n) =
      ((n : ℝ) * Real.sin ((n : ℝ) * θ)) /
        (2 ^ (n - 1) * ddDenom (Finset.range n)
          (fun j : ℕ => Real.cos (θ + 2 * Real.pi * (j : ℝ) / n)) j) := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hderiv := cheb_derivative_eq hn hx hj
  have hsin := cheb_deriv_sin (n := (n : ℤ)) (φ := θ + 2 * Real.pi * (j : ℝ) / n)
  have hcast : ((n : ℤ) : ℝ) = (n : ℝ) := by norm_cast
  rw [hcast] at hsin
  have hφ : (n : ℝ) * (θ + 2 * Real.pi * (j : ℝ) / n) =
      (n : ℝ) * θ + (j : ℝ) * (2 * Real.pi) := by
    rw [mul_add, mul_div_cancel₀ _ hnR]
    ring
  rw [hφ, Real.sin_add_nat_mul_two_pi] at hsin
  rw [hderiv] at hsin
  have hD := ddDenom_ne_zero hx hj
  have h2pos : (0 : ℝ) < 2 ^ (n - 1) := by positivity
  have h2ne : (2 ^ (n - 1) : ℝ) ≠ 0 := h2pos.ne'
  apply (eq_div_iff_mul_eq (mul_ne_zero h2ne hD)).mpr
  calc
    Real.sin (θ + 2 * Real.pi * (j : ℝ) / n) *
          (2 ^ (n - 1) * ddDenom (Finset.range n)
            (fun j : ℕ => Real.cos (θ + 2 * Real.pi * (j : ℝ) / n)) j) =
        (2 ^ (n - 1) * ddDenom (Finset.range n)
            (fun j : ℕ => Real.cos (θ + 2 * Real.pi * (j : ℝ) / n)) j) *
          Real.sin (θ + 2 * Real.pi * (j : ℝ) / n) := mul_comm _ _
    _ = (n : ℝ) * Real.sin ((n : ℝ) * θ) := hsin

lemma sum_sin_mul_exp_eq {n : ℕ} (hn : 0 < n) {θ r : ℝ}
    (hx : Set.InjOn (fun j : ℕ => Real.cos (θ + 2 * Real.pi * (j : ℝ) / n)) ↑(Finset.range n)) :
    ∑ j ∈ Finset.range n, Real.sin (θ + 2 * Real.pi * (j : ℝ) / n) *
        Real.exp (r * Real.cos (θ + 2 * Real.pi * (j : ℝ) / n)) =
      ((n : ℝ) * Real.sin ((n : ℝ) * θ) / 2 ^ (n - 1)) *
        dd (Finset.range n) (fun j : ℕ => Real.cos (θ + 2 * Real.pi * (j : ℝ) / n))
          (fun y => Real.exp (r * y)) := by
  unfold dd
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [sin_node_eq hn hx hj]
  exact div_mul_div_eq

lemma sum_cos_mul_sin_mul_exp_eq {n : ℕ} (hn : 0 < n) {θ r : ℝ}
    (hx : Set.InjOn (fun j : ℕ => Real.cos (θ + 2 * Real.pi * (j : ℝ) / n)) ↑(Finset.range n)) :
    ∑ j ∈ Finset.range n, Real.cos (θ + 2 * Real.pi * (j : ℝ) / n) *
        (Real.sin (θ + 2 * Real.pi * (j : ℝ) / n) *
          Real.exp (r * Real.cos (θ + 2 * Real.pi * (j : ℝ) / n))) =
      ((n : ℝ) * Real.sin ((n : ℝ) * θ) / 2 ^ (n - 1)) *
        dd (Finset.range n) (fun j : ℕ => Real.cos (θ + 2 * Real.pi * (j : ℝ) / n))
          (fun y => y * Real.exp (r * y)) := by
  unfold dd
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [sin_node_eq hn hx hj]
  exact mul_div_mul_div_eq

lemma weight_reflect {n : ℕ} (hn : 0 < n) (r θ : ℝ) {j : ℕ} (hj : j ∈ Finset.range n) :
    Real.exp (r * Real.cos ((2 * Real.pi * (j : ℝ) / n) + (2 * Real.pi / n - θ))) =
      Real.exp (r * Real.cos ((2 * Real.pi * ((n - 1 - j : ℕ) : ℝ) / n) + θ)) := by
  have hjn : j < n := Finset.mem_range.mp hj
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hsub : n - 1 - j = n - (j + 1) := by omega
  have hcast : ((n - 1 - j : ℕ) : ℝ) = (n : ℝ) - ((j : ℝ) + 1) := by
    rw [hsub, Nat.cast_sub (by omega)]
    push_cast
    ring
  have harg : (2 * Real.pi * (j : ℝ) / n) + (2 * Real.pi / n - θ) =
      2 * Real.pi - ((2 * Real.pi * ((n - 1 - j : ℕ) : ℝ) / n) + θ) := by
    rw [hcast]
    field_simp [hnR]
    ring
  rw [harg, Real.cos_two_pi_sub]

lemma exp_reflect {n : ℕ} (hn : 0 < n) {j : ℕ} (hj : j ∈ Finset.range n) :
    Complex.exp ((2 * Real.pi * (j : ℝ) / n : ℝ) * Complex.I) =
      (Complex.exp ((2 * Real.pi / n : ℝ) * Complex.I))⁻¹ *
        (Complex.exp ((2 * Real.pi * ((n - 1 - j : ℕ) : ℝ) / n : ℝ) * Complex.I))⁻¹ := by
  have hjn : j < n := Finset.mem_range.mp hj
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hsub : n - 1 - j = n - (j + 1) := by omega
  have hcast : ((n - 1 - j : ℕ) : ℝ) = (n : ℝ) - ((j : ℝ) + 1) := by
    rw [hsub, Nat.cast_sub (by omega)]
    push_cast
    ring
  have hsum : (2 * Real.pi / n) + (2 * Real.pi * ((n - 1 - j : ℕ) : ℝ) / n) +
      (2 * Real.pi * (j : ℝ) / n) = 2 * Real.pi := by
    rw [hcast]
    field_simp [hnR]
    ring
  have hprod : Complex.exp ((2 * Real.pi / n : ℝ) * Complex.I) *
        Complex.exp ((2 * Real.pi * ((n - 1 - j : ℕ) : ℝ) / n : ℝ) * Complex.I) *
        Complex.exp ((2 * Real.pi * (j : ℝ) / n : ℝ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    have harg : ((2 * Real.pi / n : ℝ) * Complex.I +
            (2 * Real.pi * ((n - 1 - j : ℕ) : ℝ) / n : ℝ) * Complex.I) +
          (2 * Real.pi * (j : ℝ) / n : ℝ) * Complex.I = (2 * Real.pi : ℝ) * Complex.I := by
      rw [← add_mul, ← add_mul]
      congr 1
      exact_mod_cast hsum
    rw [harg]
    simpa using Complex.exp_two_pi_mul_I
  have hzj : Complex.exp ((2 * Real.pi * (j : ℝ) / n : ℝ) * Complex.I) =
      (Complex.exp ((2 * Real.pi / n : ℝ) * Complex.I) *
        Complex.exp ((2 * Real.pi * ((n - 1 - j : ℕ) : ℝ) / n : ℝ) * Complex.I))⁻¹ :=
    eq_inv_of_mul_eq_one_right hprod
  rw [hzj, mul_inv]

lemma f_reflect {n : ℕ} (hn : 0 < n) (r θ : ℝ) :
    Src.S_mo_392036.f n r (2 * Real.pi / n - θ) = Src.S_mo_392036.f n r θ := by
  unfold Src.S_mo_392036.f
  dsimp
  set a := fun j : ℕ => 2 * Real.pi * (j : ℝ) / n with ha
  set w := fun j : ℕ => Real.exp (r * Real.cos (a j + θ)) with hw
  set w' := fun j : ℕ => Real.exp (r * Real.cos (a j + (2 * Real.pi / n - θ))) with hw'
  set z := fun j : ℕ => Complex.exp ((a j : ℝ) * Complex.I) with hz
  set z1 := Complex.exp ((2 * Real.pi / n : ℝ) * Complex.I) with hz1
  have hden : ∑ j ∈ Finset.range n, w' j = ∑ j ∈ Finset.range n, w j := by
    calc
      ∑ j ∈ Finset.range n, w' j = ∑ j ∈ Finset.range n, w (n - 1 - j) := by
        apply Finset.sum_congr rfl
        intro j hj
        exact weight_reflect hn r θ hj
      _ = ∑ j ∈ Finset.range n, w j := Finset.sum_range_reflect _ _
  have hconjk : ∀ k : ℕ, conj (z k) = (z k)⁻¹ := by
    intro k
    dsimp [z]
    rw [← Complex.exp_conj, ← Complex.exp_neg]
    congr 1
    simp [Complex.conj_ofReal, Complex.conj_I]
  have hnum : ∑ j ∈ Finset.range n, z j * Complex.ofReal (w' j) =
      z1⁻¹ * conj (∑ j ∈ Finset.range n, z j * Complex.ofReal (w j)) := by
    calc
      ∑ j ∈ Finset.range n, z j * Complex.ofReal (w' j) =
          ∑ j ∈ Finset.range n, z1⁻¹ * conj (z (n - 1 - j) * Complex.ofReal (w (n - 1 - j))) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hwt := weight_reflect hn r θ hj
        have hzr := exp_reflect hn hj
        change w' j = w (n - 1 - j) at hwt
        change z j = z1⁻¹ * (z (n - 1 - j))⁻¹ at hzr
        have hconjprod : conj (z (n - 1 - j) * Complex.ofReal (w (n - 1 - j))) =
            (z (n - 1 - j))⁻¹ * Complex.ofReal (w (n - 1 - j)) := by
          rw [map_mul, hconjk, Complex.conj_ofReal]
        calc
          z j * Complex.ofReal (w' j) =
              (z1⁻¹ * (z (n - 1 - j))⁻¹) * Complex.ofReal (w (n - 1 - j)) := by
            rw [hzr, hwt]
          _ = z1⁻¹ * ((z (n - 1 - j))⁻¹ * Complex.ofReal (w (n - 1 - j))) := by ring
          _ = z1⁻¹ * conj (z (n - 1 - j) * Complex.ofReal (w (n - 1 - j))) := by rw [hconjprod]
      _ = z1⁻¹ * ∑ j ∈ Finset.range n,
            conj (z (n - 1 - j) * Complex.ofReal (w (n - 1 - j))) := by
        rw [Finset.mul_sum]
      _ = z1⁻¹ * conj (∑ j ∈ Finset.range n,
            z (n - 1 - j) * Complex.ofReal (w (n - 1 - j))) := by
        rw [map_sum]
      _ = z1⁻¹ * conj (∑ j ∈ Finset.range n, z j * Complex.ofReal (w j)) := by
        have hrefl : ∑ j ∈ Finset.range n, z (n - 1 - j) * Complex.ofReal (w (n - 1 - j)) =
            ∑ j ∈ Finset.range n, z j * Complex.ofReal (w j) := by
          simpa using Finset.sum_range_reflect
            (fun j => z j * Complex.ofReal (w j)) n
        rw [hrefl]
  have hnorm1 : ‖z1⁻¹‖ = 1 := by
    rw [norm_inv, hz1, Complex.norm_exp]
    simp
  have hnormconj : ‖conj (∑ j ∈ Finset.range n, z j * Complex.ofReal (w j))‖ =
      ‖∑ j ∈ Finset.range n, z j * Complex.ofReal (w j)‖ :=
    Complex.norm_conj _
  calc
    ‖(∑ j ∈ Finset.range n, z j * Complex.ofReal (w' j)) /
          Complex.ofReal (∑ j ∈ Finset.range n, w' j)‖ =
        ‖(z1⁻¹ * conj (∑ j ∈ Finset.range n, z j * Complex.ofReal (w j))) /
          Complex.ofReal (∑ j ∈ Finset.range n, w j)‖ := by
      rw [hnum, hden]
    _ = ‖z1⁻¹ * conj (∑ j ∈ Finset.range n, z j * Complex.ofReal (w j))‖ /
          ‖Complex.ofReal (∑ j ∈ Finset.range n, w j)‖ := norm_div _ _
    _ = (‖z1⁻¹‖ * ‖conj (∑ j ∈ Finset.range n, z j * Complex.ofReal (w j))‖) /
          ‖Complex.ofReal (∑ j ∈ Finset.range n, w j)‖ := by
      rw [norm_mul]
    _ = ‖∑ j ∈ Finset.range n, z j * Complex.ofReal (w j)‖ /
          ‖Complex.ofReal (∑ j ∈ Finset.range n, w j)‖ := by
      rw [hnorm1, hnormconj, one_mul]
    _ = ‖(∑ j ∈ Finset.range n, z j * Complex.ofReal (w j)) /
          Complex.ofReal (∑ j ∈ Finset.range n, w j)‖ := (norm_div _ _).symm

lemma sum_range_cycle {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : 0 < n) (F : ℕ → M) :
    ∑ j ∈ Finset.range n, F ((j + 1) % n) = ∑ j ∈ Finset.range n, F j := by
  have hn1 : (n - 1) + 1 = n := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn.ne')
  have hsum := Finset.sum_range_add F 1 (n - 1)
  rw [show 1 + (n - 1) = n by omega, Finset.sum_range_one] at hsum
  have hsplit : ∑ j ∈ Finset.range n, F ((j + 1) % n) =
      ∑ j ∈ Finset.range (n - 1), F (j + 1) + F 0 := by
    have hrange : Finset.range n = Finset.range ((n - 1) + 1) := by rw [hn1]
    rw [hrange, Finset.sum_range_succ]
    have hlast : (n - 1 + 1) % n = 0 := by
      rw [hn1]
      exact Nat.mod_self n
    rw [hlast]
    apply congrArg (· + F 0)
    apply Finset.sum_congr rfl
    intro j hj
    have hjn : j < n - 1 := Finset.mem_range.mp hj
    have hmod : (j + 1) % n = j + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
  rw [hsplit]
  have hswap : (∑ j ∈ Finset.range (n - 1), F (j + 1)) =
      ∑ j ∈ Finset.range (n - 1), F (1 + j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [add_comm]
  rw [hsum, hswap]
  exact add_comm _ _

lemma weight_cycle {n : ℕ} (hn : 0 < n) (r θ : ℝ) {j : ℕ} (hj : j ∈ Finset.range n) :
    Real.exp (r * Real.cos ((2 * Real.pi * (j : ℝ) / n) + (θ + 2 * Real.pi / n))) =
      Real.exp (r * Real.cos ((2 * Real.pi * (((j + 1) % n : ℕ) : ℝ) / n) + θ)) := by
  have hjn : j < n := Finset.mem_range.mp hj
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  by_cases hcase : j + 1 < n
  · have hmod : (j + 1) % n = j + 1 := Nat.mod_eq_of_lt hcase
    rw [hmod]
    have harg : (2 * Real.pi * (j : ℝ) / n) + (θ + 2 * Real.pi / n) =
        (2 * Real.pi * ((j + 1 : ℕ) : ℝ) / n) + θ := by
      push_cast
      ring
    rw [harg]
  · have hjeq : j + 1 = n := by omega
    have hmod : (j + 1) % n = 0 := by
      rw [hjeq]
      exact Nat.mod_self n
    rw [hmod]
    have hjcast : (j : ℝ) = (n : ℝ) - 1 := by
      have h := congrArg (fun t : ℕ => (t : ℝ)) hjeq
      push_cast at h
      linarith
    have harg : (2 * Real.pi * (j : ℝ) / n) + (θ + 2 * Real.pi / n) = 2 * Real.pi + θ := by
      rw [hjcast]
      field_simp [hnR]
      ring
    have ha0 : (2 * Real.pi * ((0 : ℕ) : ℝ) / n) + θ = θ := by simp
    rw [harg, ha0, add_comm, Real.cos_add_two_pi]

lemma exp_cycle {n : ℕ} (hn : 0 < n) {j : ℕ} (hj : j ∈ Finset.range n) :
    Complex.exp ((2 * Real.pi * (j : ℝ) / n : ℝ) * Complex.I) =
      Complex.exp ((2 * Real.pi * (((j + 1) % n : ℕ) : ℝ) / n : ℝ) * Complex.I) *
        (Complex.exp ((2 * Real.pi / n : ℝ) * Complex.I))⁻¹ := by
  have hjn : j < n := Finset.mem_range.mp hj
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hz1ne : Complex.exp ((2 * Real.pi / n : ℝ) * Complex.I) ≠ 0 :=
    Complex.exp_ne_zero _
  have hprod : Complex.exp ((2 * Real.pi * (j : ℝ) / n : ℝ) * Complex.I) *
        Complex.exp ((2 * Real.pi / n : ℝ) * Complex.I) =
      Complex.exp ((2 * Real.pi * (((j + 1) % n : ℕ) : ℝ) / n : ℝ) * Complex.I) := by
    rw [← Complex.exp_add]
    by_cases hcase : j + 1 < n
    · have hmod : (j + 1) % n = j + 1 := Nat.mod_eq_of_lt hcase
      rw [hmod]
      apply congrArg Complex.exp
      have harg : (2 * Real.pi * (j : ℝ) / n) + (2 * Real.pi / n) =
          2 * Real.pi * ((j + 1 : ℕ) : ℝ) / n := by
        push_cast
        ring
      rw [← add_mul]
      congr 1
      exact_mod_cast harg
    · have hjeq : j + 1 = n := by omega
      have hmod : (j + 1) % n = 0 := by
        rw [hjeq]
        exact Nat.mod_self n
      rw [hmod]
      have hjcast : (j : ℝ) = (n : ℝ) - 1 := by
        have h := congrArg (fun t : ℕ => (t : ℝ)) hjeq
        push_cast at h
        linarith
      have harg : (2 * Real.pi * (j : ℝ) / n) + (2 * Real.pi / n) = 2 * Real.pi := by
        rw [hjcast]
        field_simp [hnR]
        ring
      have hz0 : Complex.exp ((2 * Real.pi * ((0 : ℕ) : ℝ) / n : ℝ) * Complex.I) = 1 := by simp
      rw [hz0]
      have hexp : ((2 * Real.pi * (j : ℝ) / n : ℝ) * Complex.I +
            (2 * Real.pi / n : ℝ) * Complex.I) = (2 * Real.pi : ℝ) * Complex.I := by
        rw [← add_mul]
        congr 1
        exact_mod_cast harg
      rw [hexp]
      simpa using Complex.exp_two_pi_mul_I
  calc
    Complex.exp ((2 * Real.pi * (j : ℝ) / n : ℝ) * Complex.I) =
        Complex.exp ((2 * Real.pi * (j : ℝ) / n : ℝ) * Complex.I) * 1 := (mul_one _).symm
    _ = Complex.exp ((2 * Real.pi * (j : ℝ) / n : ℝ) * Complex.I) *
          (Complex.exp ((2 * Real.pi / n : ℝ) * Complex.I) *
            (Complex.exp ((2 * Real.pi / n : ℝ) * Complex.I))⁻¹) := by
      rw [mul_inv_cancel₀ hz1ne]
    _ = (Complex.exp ((2 * Real.pi * (j : ℝ) / n : ℝ) * Complex.I) *
            Complex.exp ((2 * Real.pi / n : ℝ) * Complex.I)) *
          (Complex.exp ((2 * Real.pi / n : ℝ) * Complex.I))⁻¹ := by
      rw [← mul_assoc]
    _ = Complex.exp ((2 * Real.pi * (((j + 1) % n : ℕ) : ℝ) / n : ℝ) * Complex.I) *
          (Complex.exp ((2 * Real.pi / n : ℝ) * Complex.I))⁻¹ := by
      rw [hprod]

lemma f_cycle {n : ℕ} (hn : 0 < n) (r θ : ℝ) :
    Src.S_mo_392036.f n r (θ + 2 * Real.pi / n) = Src.S_mo_392036.f n r θ := by
  unfold Src.S_mo_392036.f
  dsimp
  set a := fun j : ℕ => 2 * Real.pi * (j : ℝ) / n with ha
  set w := fun j : ℕ => Real.exp (r * Real.cos (a j + θ)) with hw
  set w' := fun j : ℕ => Real.exp (r * Real.cos (a j + (θ + 2 * Real.pi / n))) with hw'
  set z := fun j : ℕ => Complex.exp ((a j : ℝ) * Complex.I) with hz
  set z1 := Complex.exp ((2 * Real.pi / n : ℝ) * Complex.I) with hz1
  have hden : ∑ j ∈ Finset.range n, w' j = ∑ j ∈ Finset.range n, w j := by
    calc
      ∑ j ∈ Finset.range n, w' j = ∑ j ∈ Finset.range n, w ((j + 1) % n) := by
        apply Finset.sum_congr rfl
        intro j hj
        exact weight_cycle hn r θ hj
      _ = ∑ j ∈ Finset.range n, w j := sum_range_cycle hn w
  have hnum : ∑ j ∈ Finset.range n, z j * Complex.ofReal (w' j) =
      z1⁻¹ * ∑ j ∈ Finset.range n, z j * Complex.ofReal (w j) := by
    calc
      ∑ j ∈ Finset.range n, z j * Complex.ofReal (w' j) =
          ∑ j ∈ Finset.range n, z1⁻¹ * (z ((j + 1) % n) * Complex.ofReal (w ((j + 1) % n))) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hwt := weight_cycle hn r θ hj
        have hzr := exp_cycle hn hj
        change w' j = w ((j + 1) % n) at hwt
        change z j = z ((j + 1) % n) * z1⁻¹ at hzr
        calc
          z j * Complex.ofReal (w' j) =
              (z ((j + 1) % n) * z1⁻¹) * Complex.ofReal (w ((j + 1) % n)) := by
            rw [hzr, hwt]
          _ = z1⁻¹ * (z ((j + 1) % n) * Complex.ofReal (w ((j + 1) % n))) := by ring
      _ = z1⁻¹ * ∑ j ∈ Finset.range n,
            z ((j + 1) % n) * Complex.ofReal (w ((j + 1) % n)) := by
        rw [Finset.mul_sum]
      _ = z1⁻¹ * ∑ j ∈ Finset.range n, z j * Complex.ofReal (w j) := by
        rw [sum_range_cycle hn (fun j => z j * Complex.ofReal (w j))]
  have hnorm1 : ‖z1⁻¹‖ = 1 := by
    rw [norm_inv, hz1, Complex.norm_exp]
    simp
  calc
    ‖(∑ j ∈ Finset.range n, z j * Complex.ofReal (w' j)) /
          Complex.ofReal (∑ j ∈ Finset.range n, w' j)‖ =
        ‖(z1⁻¹ * ∑ j ∈ Finset.range n, z j * Complex.ofReal (w j)) /
          Complex.ofReal (∑ j ∈ Finset.range n, w j)‖ := by
      rw [hnum, hden]
    _ = ‖z1⁻¹ * ∑ j ∈ Finset.range n, z j * Complex.ofReal (w j)‖ /
          ‖Complex.ofReal (∑ j ∈ Finset.range n, w j)‖ := norm_div _ _
    _ = (‖z1⁻¹‖ * ‖∑ j ∈ Finset.range n, z j * Complex.ofReal (w j)‖) /
          ‖Complex.ofReal (∑ j ∈ Finset.range n, w j)‖ := by
      rw [norm_mul]
    _ = ‖∑ j ∈ Finset.range n, z j * Complex.ofReal (w j)‖ /
          ‖Complex.ofReal (∑ j ∈ Finset.range n, w j)‖ := by
      rw [hnorm1, one_mul]
    _ = ‖(∑ j ∈ Finset.range n, z j * Complex.ofReal (w j)) /
          Complex.ofReal (∑ j ∈ Finset.range n, w j)‖ := (norm_div _ _).symm

lemma f_add_nat_mul_period {n : ℕ} (hn : 0 < n) (r θ : ℝ) (m : ℕ) :
    Src.S_mo_392036.f n r (θ + (m : ℝ) * (2 * Real.pi / n)) = Src.S_mo_392036.f n r θ := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hsplit : θ + ((m + 1 : ℕ) : ℝ) * (2 * Real.pi / n) =
          (θ + (m : ℝ) * (2 * Real.pi / n)) + 2 * Real.pi / n := by
        push_cast
        ring
      rw [hsplit, f_cycle hn r _, ih]

lemma exists_sector {n : ℕ} (hn : 0 < n) (r θ : ℝ) (hθ : θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) :
    ∃ σ, 0 ≤ σ ∧ σ ≤ Real.pi / n ∧ Src.S_mo_392036.f n r θ = Src.S_mo_392036.f n r σ := by
  obtain ⟨hθ0, hθlt⟩ := hθ
  set β := 2 * Real.pi / n with hβ
  have hnR' : (0 : ℝ) < n := by exact_mod_cast hn
  have βpos : 0 < β := by
    rw [hβ]
    positivity
  have βne : β ≠ 0 := βpos.ne'
  set m := ⌊θ / β⌋₊ with hm
  have hmle : (m : ℝ) * β ≤ θ := by
    have h := Nat.floor_le (div_nonneg hθ0 βpos.le)
    have h2 := mul_le_mul_of_nonneg_right h βpos.le
    rwa [div_mul_cancel₀ θ βne] at h2
  have hlt : θ < ((m : ℝ) + 1) * β := by
    have h := Nat.lt_floor_add_one (θ / β)
    have h2 := mul_lt_mul_of_pos_right h βpos
    rwa [div_mul_cancel₀ θ βne] at h2
  set ρ := θ - (m : ℝ) * β with hρ
  have hρ0 : 0 ≤ ρ := sub_nonneg.mpr hmle
  have hρβ : ρ < β := by
    rw [hρ]
    linarith [hlt]
  have hθeq : θ = ρ + (m : ℝ) * β := by
    rw [hρ]
    ring
  have hfθ : Src.S_mo_392036.f n r θ = Src.S_mo_392036.f n r ρ := by
    rw [hθeq]
    exact f_add_nat_mul_period hn r ρ m
  have βhalf : β / 2 = Real.pi / n := by
    rw [hβ]
    ring
  by_cases hρcase : ρ ≤ β / 2
  · refine ⟨ρ, hρ0, ?_, hfθ⟩
    rw [← βhalf]
    exact hρcase
  · refine ⟨β - ρ, ?_, ?_, ?_⟩
    · exact sub_nonneg.mpr hρβ.le
    · have hlt2 : β - ρ < β / 2 := by linarith [hρcase]
      rw [βhalf] at hlt2
      exact hlt2.le
    · have hrefl := f_reflect hn r ρ
      change Src.S_mo_392036.f n r (β - ρ) = Src.S_mo_392036.f n r ρ at hrefl
      exact hfθ.trans hrefl.symm

end MeanValue

section Sector

noncomputable def phi (n : ℕ) (θ : ℝ) (j : ℕ) : ℝ :=
  θ + 2 * Real.pi * (j : ℝ) / n

noncomputable def wt (n : ℕ) (r θ : ℝ) (j : ℕ) : ℝ :=
  Real.exp (r * Real.cos (phi n θ j))

noncomputable def Ssum (n : ℕ) (r θ : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, wt n r θ j

noncomputable def Rsum (n : ℕ) (r θ : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, Real.cos (phi n θ j) * wt n r θ j

noncomputable def Isum (n : ℕ) (r θ : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, Real.sin (phi n θ j) * wt n r θ j

noncomputable def Ksum (n : ℕ) (r θ : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, Real.cos (phi n θ j) * (Real.sin (phi n θ j) * wt n r θ j)

noncomputable def Lsum (n : ℕ) (r θ : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, Real.sin (phi n θ j) * (Real.sin (phi n θ j) * wt n r θ j)

noncomputable def ephi (n : ℕ) (θ : ℝ) (j : ℕ) : ℂ :=
  Complex.exp ((phi n θ j : ℝ) * Complex.I)

noncomputable def Nsum (n : ℕ) (r θ : ℝ) : ℂ :=
  ∑ j ∈ Finset.range n, ephi n θ j * (wt n r θ j : ℂ)

noncomputable def Qsum (n : ℕ) (r θ : ℝ) : ℂ :=
  ∑ j ∈ Finset.range n, ephi n θ j * ((Real.sin (phi n θ j) * wt n r θ j : ℝ) : ℂ)

noncomputable def mu (n : ℕ) (r θ : ℝ) : ℂ :=
  Nsum n r θ / (Ssum n r θ : ℂ)

noncomputable def Fsq (n : ℕ) (r θ : ℝ) : ℝ :=
  (mu n r θ).re * (mu n r θ).re + (mu n r θ).im * (mu n r θ).im

lemma Ssum_pos {n : ℕ} (hn : 0 < n) (r θ : ℝ) : 0 < Ssum n r θ := by
  unfold Ssum
  apply Finset.sum_pos
  · intro j hj
    exact Real.exp_pos _
  · exact Finset.nonempty_range_iff.mpr hn.ne'

lemma ephi_re (n : ℕ) (θ : ℝ) (j : ℕ) : (ephi n θ j).re = Real.cos (phi n θ j) := by
  unfold ephi
  rw [Complex.exp_mul_I]
  simp only [Complex.add_re, Complex.mul_I_re, Complex.cos_ofReal_re, Complex.sin_ofReal_im,
    neg_zero, sub_zero, add_zero]

lemma ephi_im (n : ℕ) (θ : ℝ) (j : ℕ) : (ephi n θ j).im = Real.sin (phi n θ j) := by
  unfold ephi
  rw [Complex.exp_mul_I]
  simp only [Complex.add_im, Complex.mul_I_im, Complex.cos_ofReal_im, Complex.sin_ofReal_re,
    zero_add, add_zero]

lemma mu_re_eq (n : ℕ) (r θ : ℝ) : (mu n r θ).re = Rsum n r θ / Ssum n r θ := by
  unfold mu Rsum Nsum
  rw [Complex.div_ofReal_re, Complex.re_sum]
  apply congrArg (· / Ssum n r θ)
  apply Finset.sum_congr rfl
  intro j hj
  rw [Complex.mul_re, ephi_re, ephi_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

lemma mu_im_eq (n : ℕ) (r θ : ℝ) : (mu n r θ).im = Isum n r θ / Ssum n r θ := by
  unfold mu Isum Nsum
  rw [Complex.div_ofReal_im, Complex.im_sum]
  apply congrArg (· / Ssum n r θ)
  apply Finset.sum_congr rfl
  intro j hj
  rw [Complex.mul_im, ephi_re, ephi_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]

lemma Qsum_re_eq (n : ℕ) (r θ : ℝ) : (Qsum n r θ).re = Ksum n r θ := by
  unfold Qsum Ksum
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Complex.mul_re, ephi_re, ephi_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

lemma Qsum_im_eq (n : ℕ) (r θ : ℝ) : (Qsum n r θ).im = Lsum n r θ := by
  unfold Qsum Lsum
  rw [Complex.im_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Complex.mul_im, ephi_re, ephi_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]

lemma f_eq_norm_mu {n : ℕ} (hn : 0 < n) (r θ : ℝ) :
    Src.S_mo_392036.f n r θ = ‖mu n r θ‖ := by
  unfold Src.S_mo_392036.f
  dsimp
  have hP : (∑ j ∈ Finset.range n,
        Complex.exp ((2 * Real.pi * (j : ℝ) / n : ℝ) * Complex.I) *
          (Real.exp (r * Real.cos (2 * Real.pi * (j : ℝ) / n + θ)) : ℝ)) =
      Complex.exp ((-θ : ℝ) * Complex.I) *
        ∑ j ∈ Finset.range n,
          Complex.exp ((θ + 2 * Real.pi * (j : ℝ) / n : ℝ) * Complex.I) *
            (Real.exp (r * Real.cos (θ + 2 * Real.pi * (j : ℝ) / n)) : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have harg : ((2 * Real.pi * (j : ℝ) / n : ℝ) * Complex.I) =
        (-θ : ℝ) * Complex.I + ((θ + 2 * Real.pi * (j : ℝ) / n : ℝ) * Complex.I) := by
      push_cast
      ring
    have hcos : Real.cos (2 * Real.pi * (j : ℝ) / n + θ) =
        Real.cos (θ + 2 * Real.pi * (j : ℝ) / n) := by rw [add_comm]
    rw [harg, Complex.exp_add, mul_assoc, hcos]
  have hSne : (∑ j ∈ Finset.range n,
      Real.exp (r * Real.cos (2 * Real.pi * (j : ℝ) / n + θ))) =
      ∑ j ∈ Finset.range n, Real.exp (r * Real.cos (θ + 2 * Real.pi * (j : ℝ) / n)) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [add_comm]
  have hmu : mu n r θ = (∑ j ∈ Finset.range n,
          Complex.exp ((θ + 2 * Real.pi * (j : ℝ) / n : ℝ) * Complex.I) *
            (Real.exp (r * Real.cos (θ + 2 * Real.pi * (j : ℝ) / n)) : ℝ)) /
        (∑ j ∈ Finset.range n, Real.exp (r * Real.cos (θ + 2 * Real.pi * (j : ℝ) / n)) : ℝ) := by
    dsimp [mu, Nsum, ephi, wt, phi, Ssum]
  rw [hP, hSne, hmu, mul_div_assoc, Complex.norm_mul]
  have hnorm : ‖Complex.exp ((-θ : ℝ) * Complex.I)‖ = 1 :=
    Complex.norm_exp_ofReal_mul_I _
  rw [hnorm, one_mul]

lemma f_sq_eq_Fsq {n : ℕ} (hn : 0 < n) (r θ : ℝ) :
    Src.S_mo_392036.f n r θ ^ 2 = Fsq n r θ := by
  rw [f_eq_norm_mu hn r θ, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rfl


noncomputable def Cval (n : ℕ) (r θ : ℝ) : ℝ :=
  (Qsum n r θ / (Ssum n r θ : ℂ)).re - (mu n r θ).re * (Isum n r θ / Ssum n r θ)

noncomputable def Vval (n : ℕ) (r θ : ℝ) : ℝ :=
  (Qsum n r θ / (Ssum n r θ : ℂ)).im - (mu n r θ).im * (Isum n r θ / Ssum n r θ)

lemma hasDerivAt_phi (n : ℕ) (θ : ℝ) (j : ℕ) :
    HasDerivAt (fun θ => phi n θ j) 1 θ := by
  unfold phi
  exact (hasDerivAt_id θ).add_const _

lemma hasDerivAt_wt (n : ℕ) (r θ : ℝ) (j : ℕ) :
    HasDerivAt (fun θ => wt n r θ j) ((-r * Real.sin (phi n θ j)) * wt n r θ j) θ := by
  unfold wt
  have hφ := hasDerivAt_phi n θ j
  have hc := hφ.cos.const_mul r
  exact hc.exp.congr_deriv (by ring)

lemma hasDerivAt_ephi (n : ℕ) (θ : ℝ) (j : ℕ) :
    HasDerivAt (fun θ => ephi n θ j) (ephi n θ j * Complex.I) θ := by
  unfold ephi
  have hφ := hasDerivAt_phi n θ j
  have h := hφ.ofReal_comp.mul_const Complex.I
  exact h.cexp.congr_deriv (by rw [Complex.ofReal_one, one_mul])

lemma hasDerivAt_Ssum (n : ℕ) (r θ : ℝ) :
    HasDerivAt (fun θ => Ssum n r θ) (-r * Isum n r θ) θ := by
  unfold Ssum
  have h := HasDerivAt.fun_sum (u := Finset.range n)
    (A := fun j θ => wt n r θ j)
    (A' := fun j => (-r * Real.sin (phi n θ j)) * wt n r θ j)
    (x := θ) (fun j hj => hasDerivAt_wt n r θ j)
  apply h.congr_deriv
  unfold Isum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

lemma hasDerivAt_Nsum (n : ℕ) (r θ : ℝ) :
    HasDerivAt (fun θ => Nsum n r θ)
      (Complex.I * Nsum n r θ - (r : ℂ) * Qsum n r θ) θ := by
  unfold Nsum
  have h := HasDerivAt.fun_sum (u := Finset.range n)
    (A := fun j θ => ephi n θ j * (wt n r θ j : ℂ))
    (A' := fun j => (ephi n θ j * Complex.I) * (wt n r θ j : ℂ) +
      ephi n θ j * ((-r * Real.sin (phi n θ j)) * wt n r θ j : ℝ))
    (x := θ) (fun j hj => (hasDerivAt_ephi n θ j).mul (hasDerivAt_wt n r θ j).ofReal_comp)
  apply h.congr_deriv
  unfold Qsum
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  push_cast
  ring

lemma hasDerivAt_mu {n : ℕ} (hn : 0 < n) (r θ : ℝ) :
    HasDerivAt (fun θ => mu n r θ)
      (Complex.I * mu n r θ - (r : ℂ) *
        (Qsum n r θ / (Ssum n r θ : ℂ) -
          mu n r θ * ((Isum n r θ / Ssum n r θ : ℝ) : ℂ))) θ := by
  have hS := hasDerivAt_Ssum n r θ
  have hSc := hS.ofReal_comp
  have hne : (Ssum n r θ : ℂ) ≠ 0 := by
    exact_mod_cast (Ssum_pos hn r θ).ne'
  have h := (hasDerivAt_Nsum n r θ).div hSc hne
  apply h.congr_deriv
  unfold mu
  push_cast
  field_simp [hne]
  ring

lemma hasDerivAt_mu_re {n : ℕ} (hn : 0 < n) (r θ : ℝ) :
    HasDerivAt (fun θ => (mu n r θ).re)
      (-(mu n r θ).im - r * Cval n r θ) θ := by
  have h := (Complex.reCLM.hasFDerivAt (x := mu n r θ)).comp_hasDerivAt θ
    (hasDerivAt_mu hn r θ)
  have h' : HasDerivAt (fun θ => (mu n r θ).re)
      (Complex.I * mu n r θ - (r : ℂ) *
        (Qsum n r θ / (Ssum n r θ : ℂ) -
          mu n r θ * ((Isum n r θ / Ssum n r θ : ℝ) : ℂ))).re θ := by
    simpa [Function.comp_def] using h
  apply h'.congr_deriv
  unfold Cval
  simp [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]

lemma hasDerivAt_mu_im {n : ℕ} (hn : 0 < n) (r θ : ℝ) :
    HasDerivAt (fun θ => (mu n r θ).im)
      ((mu n r θ).re - r * Vval n r θ) θ := by
  have h := (Complex.imCLM.hasFDerivAt (x := mu n r θ)).comp_hasDerivAt θ
    (hasDerivAt_mu hn r θ)
  have h' : HasDerivAt (fun θ => (mu n r θ).im)
      (Complex.I * mu n r θ - (r : ℂ) *
        (Qsum n r θ / (Ssum n r θ : ℂ) -
          mu n r θ * ((Isum n r θ / Ssum n r θ : ℝ) : ℂ))).im θ := by
    simpa [Function.comp_def] using h
  apply h'.congr_deriv
  unfold Vval
  simp [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]

lemma hasDerivAt_Fsq {n : ℕ} (hn : 0 < n) (r θ : ℝ) :
    HasDerivAt (fun θ => Fsq n r θ)
      (-2 * r * ((mu n r θ).re * Cval n r θ + (mu n r θ).im * Vval n r θ)) θ := by
  unfold Fsq
  have hu := hasDerivAt_mu_re hn r θ
  have hv := hasDerivAt_mu_im hn r θ
  have h := (hu.mul hu).add (hv.mul hv)
  apply h.congr_deriv
  ring



lemma sin_ntheta_pos {n : ℕ} (hn : 0 < n) {θ : ℝ} (hθ0 : 0 < θ) (hθlt : θ < Real.pi / n) :
    0 < Real.sin ((n : ℝ) * θ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact mul_pos hnR hθ0
  · have h := mul_lt_mul_of_pos_left hθlt hnR
    rwa [mul_div_cancel₀ _ hnR.ne'] at h

lemma mu_re_nonneg {n : ℕ} (hn : 1 < n) {r θ : ℝ} (hr : 0 ≤ r) :
    0 ≤ (mu n r θ).re := by
  rw [mu_re_eq]
  apply div_nonneg _ (Ssum_pos (lt_trans zero_lt_one hn) r θ).le
  unfold Rsum wt phi
  exact sum_cos_mul_exp_nonneg hn hr

lemma mu_im_nonneg {n : ℕ} (hn : 0 < n) {r θ : ℝ} (hr : 0 ≤ r)
    (hθ0 : 0 < θ) (hθlt : θ < Real.pi / n) :
    0 ≤ (mu n r θ).im := by
  rw [mu_im_eq]
  apply div_nonneg _ (Ssum_pos hn r θ).le
  have hx := cos_nodes_injOn hn hθ0 hθlt
  have hI := sum_sin_mul_exp_eq hn hx (r := r)
  have hH := dd_exp_nonneg (s := Finset.range n) (x := fun j : ℕ => Real.cos (θ + 2 * Real.pi * (j : ℝ) / n))
    (Finset.nonempty_range_iff.mpr hn.ne') hx hr (m := n - 1) (by simp)
  have hc : 0 ≤ (n : ℝ) * Real.sin ((n : ℝ) * θ) / 2 ^ (n - 1) := by
    apply div_nonneg
    · exact mul_nonneg (Nat.cast_nonneg _) (sin_ntheta_pos hn hθ0 hθlt).le
    · positivity
  unfold Isum wt phi
  rw [hI]
  exact mul_nonneg hc hH

lemma Cval_nonneg {n : ℕ} (hn : 1 < n) {r θ : ℝ} (hr : 0 ≤ r)
    (hθ0 : 0 < θ) (hθlt : θ < Real.pi / n) :
    0 ≤ Cval n r θ := by
  have hn0 := lt_trans zero_lt_one hn
  have hSpos := Ssum_pos hn0 r θ
  have hSne : Ssum n r θ ≠ 0 := hSpos.ne'
  have hx := cos_nodes_injOn hn0 hθ0 hθlt
  have hK := sum_cos_mul_sin_mul_exp_eq hn0 hx (r := r)
  have hI := sum_sin_mul_exp_eq hn0 hx (r := r)
  have hcomb := exp_combination_nonneg (s := Finset.range n) (x := fun j : ℕ => Real.cos (θ + 2 * Real.pi * (j : ℝ) / n))
    (Finset.nonempty_range_iff.mpr hn0.ne') (by simpa using hn) hx hr
  have hc : 0 ≤ (n : ℝ) * Real.sin ((n : ℝ) * θ) / 2 ^ (n - 1) := by
    apply div_nonneg
    · exact mul_nonneg (Nat.cast_nonneg _) (sin_ntheta_pos hn0 hθ0 hθlt).le
    · positivity
  have hQre : (Qsum n r θ / (Ssum n r θ : ℂ)).re = Ksum n r θ / Ssum n r θ := by
    rw [Complex.div_ofReal_re, Qsum_re_eq]
  have hCeq : Ksum n r θ / Ssum n r θ - (Rsum n r θ / Ssum n r θ) * (Isum n r θ / Ssum n r θ) =
      (Ksum n r θ * Ssum n r θ - Rsum n r θ * Isum n r θ) / Ssum n r θ ^ 2 := by
    field_simp [hSne]
  unfold Cval
  rw [hQre, mu_re_eq, hCeq]
  apply div_nonneg _ (sq_nonneg _)
  have hnum : Ksum n r θ * Ssum n r θ - Rsum n r θ * Isum n r θ =
      ((n : ℝ) * Real.sin ((n : ℝ) * θ) / 2 ^ (n - 1)) *
        ((∑ j ∈ Finset.range n, Real.exp (r * Real.cos (θ + 2 * Real.pi * (j : ℝ) / n))) *
            dd (Finset.range n) (fun j : ℕ => Real.cos (θ + 2 * Real.pi * (j : ℝ) / n))
              (fun y => y * Real.exp (r * y)) -
          dd (Finset.range n) (fun j : ℕ => Real.cos (θ + 2 * Real.pi * (j : ℝ) / n))
              (fun y => Real.exp (r * y)) *
            (∑ j ∈ Finset.range n, Real.cos (θ + 2 * Real.pi * (j : ℝ) / n) *
              Real.exp (r * Real.cos (θ + 2 * Real.pi * (j : ℝ) / n)))) := by
    unfold Ksum Isum Ssum Rsum wt phi
    rw [hK, hI]
    ring
  rw [hnum]
  exact mul_nonneg hc hcomb

lemma Vval_nonneg {n : ℕ} (hn : 0 < n) {r θ : ℝ} :
    0 ≤ Vval n r θ := by
  have hSpos := Ssum_pos hn r θ
  have hSne : Ssum n r θ ≠ 0 := hSpos.ne'
  have hIneq : Isum n r θ ^ 2 ≤ Lsum n r θ * Ssum n r θ := by
    unfold Isum Lsum Ssum
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n)
      (fun j => Real.sin (phi n θ j) * Real.sqrt (wt n r θ j))
      (fun j => Real.sqrt (wt n r θ j))
    have hL : (∑ j ∈ Finset.range n,
          (Real.sin (phi n θ j) * Real.sqrt (wt n r θ j)) * Real.sqrt (wt n r θ j)) =
        ∑ j ∈ Finset.range n, Real.sin (phi n θ j) * wt n r θ j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [mul_assoc, Real.mul_self_sqrt
        (show 0 ≤ wt n r θ j from (Real.exp_pos _).le)]
    have hF : (∑ j ∈ Finset.range n, (Real.sin (phi n θ j) * Real.sqrt (wt n r θ j)) ^ 2) =
        ∑ j ∈ Finset.range n, Real.sin (phi n θ j) * (Real.sin (phi n θ j) * wt n r θ j) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [mul_pow, Real.sq_sqrt
        (show 0 ≤ wt n r θ j from (Real.exp_pos _).le)]
      ring
    have hG : (∑ j ∈ Finset.range n, Real.sqrt (wt n r θ j) ^ 2) =
        ∑ j ∈ Finset.range n, wt n r θ j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Real.sq_sqrt
        (show 0 ≤ wt n r θ j from (Real.exp_pos _).le)]
    rw [hL, hF, hG] at h
    exact h
  have hQim : (Qsum n r θ / (Ssum n r θ : ℂ)).im = Lsum n r θ / Ssum n r θ := by
    rw [Complex.div_ofReal_im, Qsum_im_eq]
  have hVeq : Lsum n r θ / Ssum n r θ - (Isum n r θ / Ssum n r θ) * (Isum n r θ / Ssum n r θ) =
      (Lsum n r θ * Ssum n r θ - Isum n r θ ^ 2) / Ssum n r θ ^ 2 := by
    field_simp [hSne]
  unfold Vval
  rw [hQim, mu_im_eq, hVeq]
  apply div_nonneg _ (sq_nonneg _)
  exact sub_nonneg.mpr hIneq

lemma Fsq_deriv_nonpos {n : ℕ} (hn : 1 < n) {r θ : ℝ} (hr : 0 ≤ r)
    (hθ0 : 0 < θ) (hθlt : θ < Real.pi / n) :
    deriv (fun θ => Fsq n r θ) θ ≤ 0 := by
  have h := hasDerivAt_Fsq (lt_trans zero_lt_one hn) r θ
  rw [h.deriv]
  have hu := mu_re_nonneg hn hr (θ := θ)
  have hv := mu_im_nonneg (lt_trans zero_lt_one hn) hr hθ0 hθlt
  have hC := Cval_nonneg hn hr hθ0 hθlt
  have hV := Vval_nonneg (lt_trans zero_lt_one hn) (r := r) (θ := θ)
  have hsum : 0 ≤ (mu n r θ).re * Cval n r θ + (mu n r θ).im * Vval n r θ :=
    add_nonneg (mul_nonneg hu hC) (mul_nonneg hv hV)
  have h2r : 0 ≤ 2 * r * ((mu n r θ).re * Cval n r θ + (mu n r θ).im * Vval n r θ) :=
    mul_nonneg (mul_nonneg (by norm_num) hr) hsum
  have heq : -2 * r * ((mu n r θ).re * Cval n r θ + (mu n r θ).im * Vval n r θ) =
      -(2 * r * ((mu n r θ).re * Cval n r θ + (mu n r θ).im * Vval n r θ)) := by ring
  rw [heq]
  exact neg_nonpos.mpr h2r

lemma continuous_Fsq {n : ℕ} (hn : 0 < n) (r : ℝ) :
    Continuous (fun θ => Fsq n r θ) := by
  apply continuous_iff_continuousAt.mpr
  intro θ
  exact (hasDerivAt_Fsq hn r θ).continuousAt

lemma differentiable_Fsq {n : ℕ} (hn : 0 < n) (r : ℝ) :
    Differentiable ℝ (fun θ => Fsq n r θ) :=
  fun θ => (hasDerivAt_Fsq hn r θ).differentiableAt

lemma f_le_f_zero_of_mem_Icc {n : ℕ} (hn : 1 < n) {r θ : ℝ} (hr : 0 ≤ r)
    (hθ : θ ∈ Set.Icc (0 : ℝ) (Real.pi / n)) :
    Src.S_mo_392036.f n r θ ≤ Src.S_mo_392036.f n r 0 := by
  have hn0 := lt_trans zero_lt_one hn
  have hconv : Convex ℝ (Set.Icc (0 : ℝ) (Real.pi / n)) :=
    convex_Icc (0 : ℝ) (Real.pi / n)
  have hcont : ContinuousOn (fun θ => Fsq n r θ)
      (Set.Icc (0 : ℝ) (Real.pi / n)) :=
    (continuous_Fsq hn0 r).continuousOn
  have hdiff : DifferentiableOn ℝ (fun θ => Fsq n r θ)
      (interior (Set.Icc (0 : ℝ) (Real.pi / n))) :=
    (differentiable_Fsq hn0 r).differentiableOn.mono interior_subset
  have hanti := antitoneOn_of_deriv_nonpos hconv hcont hdiff (fun x hx => by
    rw [interior_Icc] at hx
    exact Fsq_deriv_nonpos hn hr hx.1 hx.2)
  have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (Real.pi / n) :=
    ⟨le_refl _, div_nonneg Real.pi_pos.le (Nat.cast_nonneg _)⟩
  have hF := hanti h0mem hθ hθ.1
  have hfθ : 0 ≤ Src.S_mo_392036.f n r θ := norm_nonneg _
  have hf0 : 0 ≤ Src.S_mo_392036.f n r 0 := norm_nonneg _
  apply (sq_le_sq₀ hfθ hf0).mp
  rw [f_sq_eq_Fsq hn0, f_sq_eq_Fsq hn0]
  exact hF



theorem claim_holds : Src.S_mo_392036.Claim := by
  intro n r hn hr θ hθ
  by_cases hn1 : n = 1
  · subst hn1
    have hf1 : ∀ φ : ℝ, Src.S_mo_392036.f 1 r φ = 1 := by
      intro φ
      unfold Src.S_mo_392036.f
      dsimp
      simp only [Finset.sum_singleton]
      have hw : Real.exp (r * Real.cos (2 * Real.pi * ((0 : ℕ) : ℝ) / (1 : ℕ) + φ)) ≠ 0 :=
        Real.exp_ne_zero _
      have hwC : (Real.exp (r * Real.cos (2 * Real.pi * ((0 : ℕ) : ℝ) / (1 : ℕ) + φ)) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hw
      simp [Complex.exp_zero, hwC]
    rw [hf1 θ, hf1 0]
  · have hn' : 1 < n := Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hn.ne', hn1⟩
    obtain ⟨σ, hσ0, hσlt, hfσ⟩ := exists_sector hn r θ hθ
    have hmem : σ ∈ Set.Icc (0 : ℝ) (Real.pi / n) := ⟨hσ0, hσlt⟩
    rw [hfσ]
    exact f_le_f_zero_of_mem_Icc hn' hr hmem

end Sector

end Task

namespace Src.S_mo_392036

theorem angle_eq (n j : ℕ) : OMA.S_mo_392036.angle n (j : ℤ) = 2 * Real.pi * (j : ℝ) / (n : ℝ) := by
  unfold OMA.S_mo_392036.angle
  push_cast
  ring

theorem f_eq (n : ℕ) (r θ : ℝ) : OMA.S_mo_392036.f n r θ = f n r θ := by
  simp only [OMA.S_mo_392036.f, OMA.S_mo_392036.num, OMA.S_mo_392036.denom, OMA.S_mo_392036.weight, f,
    angle_eq]
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun j _ => (Real.exp_pos _).le)]

end Src.S_mo_392036

theorem OMA.solution : type_of% @OMA.S_mo_392036.main := by
  intro n hn r hr θ hθ
  rw [Src.S_mo_392036.f_eq, Src.S_mo_392036.f_eq]
  exact Task.claim_holds n r hn hr θ hθ
