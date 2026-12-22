import OMAStatements.S_mo_138007

namespace OMA.S_mo_138007_Proof

open OMA.S_mo_138007 PowerSeries

private def A (q h : ℕ) (D : ℕ → Fin h → ℕ) (n : ℕ) : ℤ :=
  effDivCount q h D n

private def U (q h : ℕ) (D : ℕ → Fin h → ℕ) (k : ℕ) : ℤ :=
  if k = 0 then (h : ℤ) else ∑ c : Fin h, (q : ℤ) ^ D (k - 1) c

private noncomputable def R (q h : ℕ) (D : ℕ → Fin h → ℕ) : PowerSeries ℤ :=
  (1 - C (q : ℤ) * X) * zetaSeries q h D

private noncomputable def Q (q h : ℕ) (D : ℕ → Fin h → ℕ) : PowerSeries ℤ :=
  (1 - X) * R q h D

private lemma geom_sum_int (q : ℤ) (m : ℕ) :
    (q - 1) * (∑ j ∈ Finset.range m, q ^ j) = q ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private lemma mul_A (q h : ℕ) (D : ℕ → Fin h → ℕ) (n : ℕ) :
    ((q : ℤ) - 1) * A q h D n = U q h D (n + 1) - (h : ℤ) := by
  simp only [U, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, A, effDivCount]
  push_cast
  rw [Finset.mul_sum]
  simp_rw [geom_sum_int]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp

private lemma coeff_zero_R (q h : ℕ) (D : ℕ → Fin h → ℕ) :
    coeff 0 (R q h D) = A q h D 0 := by
  unfold R zetaSeries A
  rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, coeff_mk,
    coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_X, zero_mul, mul_zero, sub_zero]

private lemma coeff_succ_R (q h : ℕ) (D : ℕ → Fin h → ℕ) (n : ℕ) :
    coeff (n + 1) (R q h D) = A q h D (n + 1) - (q : ℤ) * A q h D n := by
  unfold R zetaSeries A
  rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, coeff_succ_X_mul,
    coeff_mk, coeff_mk]

private lemma coeff_zero_Q (q h : ℕ) (D : ℕ → Fin h → ℕ) :
    coeff 0 (Q q h D) = coeff 0 (R q h D) := by
  unfold Q
  rw [sub_mul, one_mul, map_sub]
  have hX : coeff 0 (X * R q h D) = 0 := by
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_X, zero_mul]
  rw [hX, sub_zero]

private lemma coeff_succ_Q (q h : ℕ) (D : ℕ → Fin h → ℕ) (n : ℕ) :
    coeff (n + 1) (Q q h D) = coeff (n + 1) (R q h D) - coeff n (R q h D) := by
  unfold Q
  rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul]

private lemma sum_coeff_Q (q h : ℕ) (D : ℕ → Fin h → ℕ) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), coeff n (Q q h D) = coeff N (R q h D) := by
  induction N with
  | zero => simp [coeff_zero_Q]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, coeff_succ_Q]
    ring

private lemma mul_coeff_R (q h : ℕ) (D : ℕ → Fin h → ℕ) (k : ℕ) :
    ((q : ℤ) - 1) * coeff k (R q h D) =
      U q h D (k + 1) - (q : ℤ) * U q h D k + ((q : ℤ) - 1) * (h : ℤ) := by
  cases k with
  | zero =>
    rw [coeff_zero_R, mul_A, show U q h D 0 = (h : ℤ) from rfl]
    ring
  | succ m =>
    rw [coeff_succ_R, mul_sub, mul_A, mul_left_comm ((q : ℤ) - 1) (q : ℤ), mul_A]
    ring

private lemma mul_coeff_Q (q h : ℕ) (D : ℕ → Fin h → ℕ) (n : ℕ) :
    ((q : ℤ) - 1) * coeff (n + 1) (Q q h D) =
      U q h D (n + 2) - ((q : ℤ) + 1) * U q h D (n + 1) + (q : ℤ) * U q h D n := by
  rw [coeff_succ_Q, mul_sub, mul_coeff_R, mul_coeff_R]
  ring

private lemma part1 (q g h : ℕ) (D : ℕ → Fin h → ℕ)
    (hq : 2 ≤ q) (_hh : 1 ≤ h)
    (h0 : ∃ c0 : Fin h, D 0 c0 = 1 ∧ ∀ c : Fin h, c ≠ c0 → D 0 c = 0)
    (hhi : ∀ n : ℕ, 2 * g ≤ n + 1 → ∀ c : Fin h, D n c = n + 1 - g)
    (hdual : ∀ n : ℕ, n + 2 ≤ 2 * g →
      ∃ dual : Fin h ≃ Fin h,
        ∀ c : Fin h, D n c + g = D (2 * g - 2 - n) (dual c) + n + 1) :
    ∃ P : Polynomial ℤ,
      (1 - X) * (1 - C (q : ℤ) * X) * zetaSeries q h D = (P : PowerSeries ℤ) ∧
      P.natDegree = 2 * g ∧
      P.coeff 0 = 1 ∧
      P.coeff (2 * g) = (q : ℤ) ^ g ∧
      P.eval 1 = (h : ℤ) ∧
      ∀ m : ℕ, m ≤ 2 * g →
        (q : ℤ) ^ m * P.coeff (2 * g - m) = (q : ℤ) ^ g * P.coeff m := by
  have hq1 : ((q : ℤ) - 1) ≠ 0 := by omega
  have hA0 : A q h D 0 = 1 := by
    obtain ⟨c0, hc0, hne⟩ := h0
    unfold A effDivCount
    rw [Finset.sum_eq_single c0]
    · simp [hc0]
    · intro c _ hcc0
      simp [hne c hcc0]
    · simp
  have hU0 : U q h D 0 = (h : ℤ) := rfl
  have hU_hi : ∀ k : ℕ, 2 * g ≤ k → U q h D k = (h : ℤ) * (q : ℤ) ^ (k - g) := by
    intro k hk
    cases k with
    | zero => simp [hU0]
    | succ k =>
      simp only [U, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      simp_rw [hhi k hk]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp
  have hR_hi : ∀ k : ℕ, 2 * g ≤ k → coeff k (R q h D) = (h : ℤ) := by
    intro k hk
    apply mul_left_cancel₀ hq1
    rw [mul_coeff_R, hU_hi (k + 1) (by omega), hU_hi k hk,
      show k + 1 - g = k - g + 1 by omega, pow_succ]
    ring
  have hvanish : ∀ m : ℕ, 2 * g < m → coeff m (Q q h D) = 0 := by
    rintro (_ | n) hm
    · omega
    · rw [coeff_succ_Q, hR_hi _ (by omega), hR_hi _ (by omega), sub_self]
  let P : Polynomial ℤ :=
    ∑ n ∈ Finset.range (2 * g + 1), Polynomial.monomial n (coeff n (Q q h D))
  have hP : ∀ m : ℕ, P.coeff m = coeff m (Q q h D) := by
    intro m
    dsimp only [P]
    rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_monomial]
    by_cases hm : m < 2 * g + 1
    · simp [hm]
    · simp [hm, hvanish m (by omega)]
  have hPQ : (1 - X) * (1 - C (q : ℤ) * X) * zetaSeries q h D = (P : PowerSeries ℤ) := by
    rw [mul_assoc]
    change Q q h D = (P : PowerSeries ℤ)
    ext m
    rw [Polynomial.coeff_coe, hP]
  have hP0 : P.coeff 0 = 1 := by rw [hP, coeff_zero_Q, coeff_zero_R, hA0]
  have hev : P.eval 1 = (h : ℤ) := by
    have e : P.eval 1 = ∑ n ∈ Finset.range (2 * g + 1), coeff n (Q q h D) := by
      dsimp only [P]
      rw [Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp [Polynomial.eval_monomial]
    rw [e, sum_coeff_Q, hR_hi _ le_rfl]
  have hUtop : U q h D (2 * g) = (h : ℤ) * (q : ℤ) ^ g := by
    rw [hU_hi _ le_rfl, show 2 * g - g = g by omega]
  have hsym : ∀ k : ℕ, k ≤ 2 * g →
      (q : ℤ) ^ g * U q h D k = (q : ℤ) ^ k * U q h D (2 * g - k) := by
    intro k hk
    by_cases hk0 : k = 0
    · subst k
      rw [hU0, Nat.sub_zero, hUtop, pow_zero, one_mul, mul_comm]
    by_cases hkt : k = 2 * g
    · subst k
      rw [hUtop, Nat.sub_self, hU0, two_mul, pow_add]
      ring
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨dual, hd⟩ := hdual j (by omega)
    have hne : 2 * g - (j + 1) ≠ 0 := by omega
    have heq : 2 * g - (j + 1) - 1 = 2 * g - 2 - j := by omega
    simp only [U, Nat.succ_ne_zero, hne, ↓reduceIte, Nat.add_sub_cancel, heq]
    rw [Finset.mul_sum, Finset.mul_sum]
    rw [← Equiv.sum_comp dual (fun c => (q : ℤ) ^ (j + 1) * (q : ℤ) ^ D (2 * g - 2 - j) c)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← pow_add, ← pow_add]
    congr 1
    have := hd c
    omega
  have htop : P.coeff (2 * g) = (q : ℤ) ^ g := by
    by_cases hg : g = 0
    · subst g
      simpa using hP0
    have hU1 : U q h D 1 = (q : ℤ) - 1 + (h : ℤ) := by
      have ha := mul_A q h D 0
      rw [hA0, mul_one] at ha
      exact (sub_eq_iff_eq_add.mp ha.symm)
    have hs : (q : ℤ) * U q h D (2 * g - 1) = (q : ℤ) ^ g * U q h D 1 := by
      simpa only [pow_one] using (hsym 1 (by omega)).symm
    rw [hP]
    apply mul_left_cancel₀ hq1
    rw [show 2 * g = 2 * g - 1 + 1 by omega, mul_coeff_Q,
      show 2 * g - 1 + 2 = 2 * g + 1 by omega,
      show 2 * g - 1 + 1 = 2 * g by omega,
      hU_hi (2 * g + 1) (by omega), show 2 * g + 1 - g = g + 1 by omega,
      hUtop, hs, hU1]
    ring
  have hdeg : P.natDegree = 2 * g := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro m hm
      rw [hP, hvanish m hm]
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [htop]
      exact pow_ne_zero g (by omega)
  refine ⟨P, hPQ, hdeg, hP0, htop, hev, ?_⟩
  intro m hm
  by_cases hm0 : m = 0
  · subst m
    rw [pow_zero, one_mul, Nat.sub_zero, htop, hP0, mul_one]
  by_cases hmt : m = 2 * g
  · subst m
    rw [Nat.sub_self, hP0, mul_one, htop, ← pow_add, two_mul]
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  obtain ⟨s, hs⟩ : ∃ s, 2 * g - (r + 1) = s + 1 :=
    ⟨2 * g - (r + 1) - 1, by omega⟩
  rw [hs, hP, hP]
  apply mul_left_cancel₀ hq1
  rw [mul_left_comm ((q : ℤ) - 1) ((q : ℤ) ^ (r + 1)),
    mul_left_comm ((q : ℤ) - 1) ((q : ℤ) ^ g), mul_coeff_Q, mul_coeff_Q]
  have hd0 := hsym r (by omega)
  have hd1 := hsym (r + 1) (by omega)
  have hd2 := hsym (r + 2) (by omega)
  rw [show 2 * g - r = s + 2 by omega] at hd0
  rw [hs] at hd1
  rw [show 2 * g - (r + 2) = s by omega] at hd2
  calc
    _ = (q : ℤ) * ((q : ℤ) ^ r * U q h D (s + 2))
          - ((q : ℤ) + 1) * ((q : ℤ) ^ (r + 1) * U q h D (s + 1))
          + (q : ℤ) ^ (r + 2) * U q h D s := by ring
    _ = _ := by rw [← hd0, ← hd1, ← hd2]; ring

private noncomputable def theta (f : PowerSeries ℤ) : PowerSeries ℤ :=
  X * derivative ℤ f

private lemma theta_one : theta 1 = 0 := by
  unfold theta
  rw [derivative_one, mul_zero]

private lemma theta_sub (f g : PowerSeries ℤ) : theta (f - g) = theta f - theta g := by
  unfold theta
  rw [map_sub, mul_sub]

private lemma theta_mul (f g : PowerSeries ℤ) :
    theta (f * g) = theta f * g + f * theta g := by
  unfold theta
  rw [Derivation.leibniz]
  simp only [smul_eq_mul]
  ring

private lemma theta_pow_of_logDeriv {f g : PowerSeries ℤ} (h : theta f = f * g) (k : ℕ) :
    theta (f ^ k) = f ^ k * (C (k : ℤ) * g) := by
  induction k with
  | zero => simp [theta_one]
  | succ k ih =>
    rw [pow_succ, theta_mul, ih, h]
    push_cast
    rw [map_add, map_one]
    ring

private lemma theta_prod_of_logDeriv {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f g : ι → PowerSeries ℤ) (h : ∀ i ∈ s, theta (f i) = f i * g i) :
    theta (∏ i ∈ s, f i) = (∏ i ∈ s, f i) * ∑ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp [theta_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, theta_mul]
    rw [h a (Finset.mem_insert_self a s)]
    rw [ih (fun i hi => h i (Finset.mem_insert_of_mem hi))]
    ring

private lemma one_sub_X_pow_mul_eulerFactor {d : ℕ} (hd : 1 ≤ d) :
    (1 - X ^ d) * eulerFactor d = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul']
  unfold eulerFactor
  rw [coeff_mk, coeff_one]
  by_cases hn : d ≤ n
  · rw [if_pos hn, coeff_mk, if_neg (show n ≠ 0 by omega)]
    have hdvd : d ∣ n ↔ d ∣ (n - d) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn]
      exact Nat.dvd_add_self_right
    by_cases h : d ∣ n
    · rw [if_pos h, if_pos (hdvd.mp h), sub_self]
    · rw [if_neg h, if_neg (mt hdvd.mpr h), sub_self]
  · rw [if_neg hn, sub_zero]
    by_cases hn0 : n = 0
    · subst n
      simp
    · have hndvd : ¬ d ∣ n := fun hdiv => hn (Nat.le_of_dvd (by omega) hdiv)
      simp [hn0, hndvd]

private lemma theta_X_pow {d : ℕ} (hd : 1 ≤ d) :
    theta (X ^ d) = C (d : ℤ) * X ^ d := by
  unfold theta
  rw [derivative_pow, derivative_X, mul_one]
  have hd1 : d = (d - 1) + 1 := by omega
  have hmul : X * ((d : PowerSeries ℤ) * X ^ (d - 1)) =
      (d : PowerSeries ℤ) * (X ^ (d - 1) * X) := by ring
  rw [hmul, ← pow_succ, ← hd1]
  simp

private lemma theta_eulerFactor {d : ℕ} (hd : 1 ≤ d) :
    theta (eulerFactor d) = eulerFactor d * (C (d : ℤ) * (eulerFactor d - 1)) := by
  have h1 := one_sub_X_pow_mul_eulerFactor hd
  have h2 : theta ((1 - X ^ d) * eulerFactor d) = 0 := by rw [h1, theta_one]
  rw [theta_mul, theta_sub, theta_one, theta_X_pow hd, zero_sub, neg_mul,
    add_comm, ← sub_eq_add_neg, sub_eq_zero] at h2
  have h3 : X ^ d * eulerFactor d = eulerFactor d - 1 := by
    rw [sub_mul, one_mul] at h1
    rw [← h1, sub_sub_cancel]
  calc
    _ = (eulerFactor d * (1 - X ^ d)) * theta (eulerFactor d) := by
      rw [mul_comm (eulerFactor d), h1, one_mul]
    _ = _ := by rw [mul_assoc, h2, mul_assoc (C (d : ℤ)), h3]

private lemma part2 (c : ℕ → ℕ) (M m : ℕ) (hm : m ≤ M) :
    coeff m (X * derivative ℤ (eulerProduct c M)) =
    coeff m (eulerProduct c M * PowerSeries.mk fun k =>
      if k = 0 then 0 else (pointCount c k : ℤ)) := by
  let L : ℕ → PowerSeries ℤ := fun d =>
    C (c d : ℤ) * (C (d : ℤ) * (eulerFactor d - 1))
  let G : PowerSeries ℤ := ∑ d ∈ Finset.Icc 1 M, L d
  have htheta : X * derivative ℤ (eulerProduct c M) = eulerProduct c M * G := by
    change theta (eulerProduct c M) = eulerProduct c M * G
    unfold eulerProduct
    refine theta_prod_of_logDeriv (Finset.Icc 1 M) (fun d => eulerFactor d ^ c d) L ?_
    intro d hd
    exact theta_pow_of_logDeriv (theta_eulerFactor (Finset.mem_Icc.mp hd).1) (c d)
  rw [htheta, coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp2 : p.2 ≤ M := by
    have := Finset.mem_antidiagonal.mp hp
    omega
  congr 1
  rw [coeff_mk]
  dsimp only [G]
  rw [map_sum]
  by_cases hk0 : p.2 = 0
  · rw [if_pos hk0]
    refine Finset.sum_eq_zero fun d _ => ?_
    dsimp only [L, eulerFactor]
    rw [coeff_C_mul, coeff_C_mul, map_sub, coeff_mk, coeff_one, hk0]
    simp
  · rw [if_neg hk0]
    have hterm : ∀ d ∈ Finset.Icc 1 M,
        coeff p.2 (L d) = if d ∣ p.2 then ((d * c d : ℕ) : ℤ) else 0 := by
      intro d _
      dsimp only [L, eulerFactor]
      rw [coeff_C_mul, coeff_C_mul, map_sub, coeff_mk, coeff_one, if_neg hk0, sub_zero]
      split_ifs
      · push_cast
        ring
      · simp
    rw [Finset.sum_congr rfl hterm]
    unfold pointCount
    push_cast
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hp2) ?_
    intro d hdM hdk
    have hndvd : ¬ d ∣ p.2 := by
      intro hdiv
      exact hdk (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hdM).1, Nat.le_of_dvd (by omega) hdiv⟩)
    simp [hndvd]

end OMA.S_mo_138007_Proof

theorem OMA.solution : type_of% @OMA.S_mo_138007.main :=
  ⟨OMA.S_mo_138007_Proof.part1, OMA.S_mo_138007_Proof.part2⟩
