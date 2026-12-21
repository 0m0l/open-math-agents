-- Credit: @dynamicwebpaige
import OMAStatements.S_arxiv_2404_03851

open scoped BigOperators

namespace OMA.R_arxiv_2404_03851_R1

open OMA.S_arxiv_2404_03851

private lemma constantCoeff_pochhammer {d a m : ℕ} (ha : 1 ≤ a) :
    PowerSeries.constantCoeff (pochhammer d a m) = 1 := by
  unfold pochhammer
  rw [map_prod]
  refine Finset.prod_eq_one fun j _ => ?_
  rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), sub_zero]

private lemma constantCoeff_theta {d a m : ℕ} (ha : 1 ≤ a) (hm : a < m) :
    PowerSeries.constantCoeff (theta d a m) = 1 := by
  unfold theta
  rw [map_mul, constantCoeff_pochhammer ha, constantCoeff_pochhammer (by omega), one_mul]

private lemma height_pos {n : ℕ} (k : Fin (n + 1) → ℕ) (i : Fin n) :
    1 ≤ height k i := by
  unfold height
  have hi := i.isLt
  omega

private lemma height_le {n : ℕ} (k : Fin (n + 1) → ℕ) (i : Fin n) :
    height k i ≤ (∑ j, k j) + n := by
  unfold height
  have hsum : (∑ j : Fin (n + 1), if i.val < j.val then k j else 0) ≤ ∑ j : Fin (n + 1), k j := by
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs <;> omega
  omega

private lemma height_sub_eq {n : ℕ} (k : Fin (n + 1) → ℕ) {i j : Fin n} (hij : i < j) :
    height k i =
      height k j + (∑ l : Fin (n + 1), if i.val < l.val ∧ l.val ≤ j.val then k l else 0) +
        (j.val - i.val) := by
  unfold height
  have hsum :
      (∑ l : Fin (n + 1), if i.val < l.val then k l else 0) =
        (∑ l : Fin (n + 1), if j.val < l.val then k l else 0) +
          (∑ l : Fin (n + 1), if i.val < l.val ∧ l.val ≤ j.val then k l else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hij' : i.val < j.val := hij
    split_ifs <;> omega
  have hij' : i.val < j.val := hij
  have hj : j.val < n := j.isLt
  omega

private lemma constantCoeff_productSide {n : ℕ} (d : ℕ) (k : Fin (n + 1) → ℕ) :
    PowerSeries.constantCoeff (productSide d k) = 1 := by
  unfold productSide
  set m := 2 * (∑ i, k i) + 2 * n + 1
  rw [map_mul, map_mul, map_pow, map_mul, PowerSeries.constantCoeff_invOfUnit]
  have hm1 : 1 ≤ m := by omega
  rw [constantCoeff_pochhammer hm1]
  have h1 : PowerSeries.constantCoeff (∏ i : Fin n, theta d (height k i) m) = 1 := by
    rw [map_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    have hhi1 := height_pos k i
    have hhi2 := height_le k i
    exact constantCoeff_theta hhi1 (by omega)
  have h2 :
      PowerSeries.constantCoeff
        (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·),
          theta d (height k i - height k j) m * theta d (height k i + height k j) m) = 1 := by
    rw [map_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [map_prod]
    refine Finset.prod_eq_one fun j hj => ?_
    have hij : i < j := (Finset.mem_filter.mp hj).2
    have hsub := height_sub_eq k hij
    have hhi2 := height_le k i
    have hhj1 := height_pos k j
    have hij' : i.val < j.val := hij
    rw [map_mul, constantCoeff_theta (by omega) (by omega),
      constantCoeff_theta (by omega) (by omega), one_mul]
  rw [h1, h2]
  simp

private lemma coeff_one_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → PowerSeries ℚ)
    (h0 : ∀ i ∈ s, PowerSeries.constantCoeff (f i) = 1) :
    PowerSeries.coeff 1 (∏ i ∈ s, f i) = ∑ i ∈ s, PowerSeries.coeff 1 (f i) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, PowerSeries.coeff_one_mul]
    have hprod0 : PowerSeries.constantCoeff (∏ i ∈ s, f i) = 1 := by
      rw [map_prod]
      exact Finset.prod_eq_one fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    rw [hprod0, h0 a (Finset.mem_insert_self a s), mul_one, mul_one,
      ih fun i hi => h0 i (Finset.mem_insert_of_mem hi)]

private lemma coeff_one_pochhammer_one {a m : ℕ} (ha : 1 ≤ a) (hm : 1 ≤ m) :
    PowerSeries.coeff 1 (pochhammer 1 a m) = if a = 1 then -1 else 0 := by
  unfold pochhammer
  rw [Finset.prod_range_succ, Finset.prod_range_one]
  simp only [mul_zero, add_zero, mul_one]
  rw [PowerSeries.coeff_one_mul]
  have hc1 : PowerSeries.constantCoeff (1 - (PowerSeries.X : PowerSeries ℚ) ^ a) = 1 := by
    rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), sub_zero]
  have hc2 : PowerSeries.constantCoeff (1 - (PowerSeries.X : PowerSeries ℚ) ^ (a + m)) = 1 := by
    rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), sub_zero]
  have hk1 : PowerSeries.coeff 1 (1 - (PowerSeries.X : PowerSeries ℚ) ^ a) =
      if a = 1 then -1 else 0 := by
    rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
    by_cases ha1 : a = 1
    · subst ha1; norm_num
    · have hne : (1 : ℕ) ≠ a := fun h => ha1 h.symm
      simp [ha1, hne]
  have hk2 : PowerSeries.coeff 1 (1 - (PowerSeries.X : PowerSeries ℚ) ^ (a + m)) = 0 := by
    rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
    have hne : (1 : ℕ) ≠ a + m := by omega
    simp [hne]
  rw [hc1, hc2, hk1, hk2]
  simp

private lemma coeff_one_theta_one {a m : ℕ} (ha : 1 ≤ a) (hm : a + 2 ≤ m) :
    PowerSeries.coeff 1 (theta 1 a m) = if a = 1 then -1 else 0 := by
  unfold theta
  rw [PowerSeries.coeff_one_mul, constantCoeff_pochhammer ha,
    constantCoeff_pochhammer (by omega), mul_one, mul_one,
    coeff_one_pochhammer_one ha (by omega), coeff_one_pochhammer_one (by omega) (by omega)]
  have hne : m - a ≠ 1 := by omega
  simp [hne]

private lemma coeff_one_invOfUnit_pochhammer_one :
    PowerSeries.coeff 1 (PowerSeries.invOfUnit (pochhammer 1 1 1) 1) = 1 := by
  have h0 : PowerSeries.constantCoeff (pochhammer 1 1 1) = (1 : ℚˣ) := by
    simpa using constantCoeff_pochhammer (d := 1) (a := 1) (m := 1) le_rfl
  have hmul : pochhammer 1 1 1 * PowerSeries.invOfUnit (pochhammer 1 1 1) 1 = 1 :=
    PowerSeries.mul_invOfUnit (pochhammer 1 1 1) 1 h0
  have h1 := congrArg (PowerSeries.coeff 1) hmul
  rw [PowerSeries.coeff_one_mul, PowerSeries.coeff_one, if_neg (by decide),
    PowerSeries.constantCoeff_invOfUnit,
    constantCoeff_pochhammer (d := 1) (a := 1) (m := 1) le_rfl,
    coeff_one_pochhammer_one (a := 1) (m := 1) le_rfl le_rfl] at h1
  simp only [Units.val_one, inv_one, ite_true, mul_one] at h1
  linarith

private lemma coeff_one_productSide {n : ℕ} (hn : 1 ≤ n) (k : Fin (n + 1) → ℕ) :
    PowerSeries.coeff 1 (productSide 1 k) =
      ((Finset.univ.filter (fun c : Fin n => 0 < k c.succ)).card : ℚ) := by
  unfold productSide
  set m := 2 * (∑ i, k i) + 2 * n + 1
  set A := (pochhammer 1 m m * PowerSeries.invOfUnit (pochhammer 1 1 1) 1) ^ n
  set B := ∏ i : Fin n, theta 1 (height k i) m
  set C := ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·),
    theta 1 (height k i - height k j) m * theta 1 (height k i + height k j) m
  have hA0 : PowerSeries.constantCoeff A = 1 := by
    simp only [A, map_pow, map_mul, PowerSeries.constantCoeff_invOfUnit,
      constantCoeff_pochhammer (by omega : 1 ≤ m), Units.val_one, inv_one, one_mul, one_pow]
  have hB0 : PowerSeries.constantCoeff B = 1 := by
    simp only [B, map_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    have h1 := height_pos k i
    have h2 := height_le k i
    exact constantCoeff_theta h1 (by omega)
  have hC0 : PowerSeries.constantCoeff C = 1 := by
    simp only [C, map_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    refine Finset.prod_eq_one fun j hj => ?_
    have hij : i < j := (Finset.mem_filter.mp hj).2
    have hsub := height_sub_eq k hij
    have hhi2 := height_le k i
    have hhj1 := height_pos k j
    have hij' : i.val < j.val := hij
    rw [map_mul, constantCoeff_theta (by omega) (by omega),
      constantCoeff_theta (by omega) (by omega), one_mul]
  have hA1 : PowerSeries.coeff 1 A = (n : ℚ) := by
    have hbase0 : PowerSeries.constantCoeff
        (pochhammer 1 m m * PowerSeries.invOfUnit (pochhammer 1 1 1) 1) = 1 := by
      rw [map_mul, constantCoeff_pochhammer (by omega : 1 ≤ m),
        PowerSeries.constantCoeff_invOfUnit]
      simp
    have hbase1 : PowerSeries.coeff 1
        (pochhammer 1 m m * PowerSeries.invOfUnit (pochhammer 1 1 1) 1) = 1 := by
      rw [PowerSeries.coeff_one_mul, constantCoeff_pochhammer (by omega : 1 ≤ m),
        PowerSeries.constantCoeff_invOfUnit,
        coeff_one_pochhammer_one (by omega) (by omega), coeff_one_invOfUnit_pochhammer_one]
      have hne : m ≠ 1 := by omega
      simp [hne]
    simp only [A]
    rw [PowerSeries.coeff_one_pow, hbase0, hbase1]
    simp
  have hB1 : PowerSeries.coeff 1 B = ∑ i : Fin n, PowerSeries.coeff 1 (theta 1 (height k i) m) := by
    refine coeff_one_prod Finset.univ _ fun i _ => ?_
    have h1 := height_pos k i
    have h2 := height_le k i
    exact constantCoeff_theta h1 (by omega)
  have hC1 :
      PowerSeries.coeff 1 C =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
          PowerSeries.coeff 1
            (theta 1 (height k i - height k j) m * theta 1 (height k i + height k j) m) := by
    rw [coeff_one_prod Finset.univ]
    · refine Finset.sum_congr rfl fun i _ => ?_
      refine coeff_one_prod _ _ fun j hj => ?_
      have hij : i < j := (Finset.mem_filter.mp hj).2
      have hsub := height_sub_eq k hij
      have hhi2 := height_le k i
      have hhj1 := height_pos k j
      have hij' : i.val < j.val := hij
      rw [map_mul, constantCoeff_theta (by omega) (by omega),
        constantCoeff_theta (by omega) (by omega), one_mul]
    · intro i _
      rw [map_prod]
      refine Finset.prod_eq_one fun j hj => ?_
      have hij : i < j := (Finset.mem_filter.mp hj).2
      have hsub := height_sub_eq k hij
      have hhi2 := height_le k i
      have hhj1 := height_pos k j
      have hij' : i.val < j.val := hij
      rw [map_mul, constantCoeff_theta (by omega) (by omega),
        constantCoeff_theta (by omega) (by omega), one_mul]
  have hAB0 : PowerSeries.constantCoeff (A * B) = 1 := by rw [map_mul, hA0, hB0, one_mul]
  rw [PowerSeries.coeff_one_mul, hC0, hAB0, mul_one, mul_one,
    PowerSeries.coeff_one_mul, hB0, hA0, mul_one, mul_one, hA1, hB1, hC1, add_assoc,
    ← Finset.sum_add_distrib]
  have hterm : ∀ i : Fin n,
      PowerSeries.coeff 1 (theta 1 (height k i) m) +
        ∑ j ∈ Finset.univ.filter (i < ·),
          PowerSeries.coeff 1
            (theta 1 (height k i - height k j) m * theta 1 (height k i + height k j) m) =
        if k i.succ = 0 then (-1 : ℚ) else 0 := by
    intro i
    have hhi1 := height_pos k i
    have hhi2 := height_le k i
    have htheta_i : PowerSeries.coeff 1 (theta 1 (height k i) m) =
        if height k i = 1 then -1 else 0 :=
      coeff_one_theta_one hhi1 (by omega)
    by_cases hlt : i.val + 1 < n
    · have hhi_ge2 : 2 ≤ height k i := by
        unfold height
        omega
      rw [htheta_i, if_neg (by omega), zero_add]
      let j₀ : Fin n := ⟨i.val + 1, hlt⟩
      have hj₀_mem : j₀ ∈ Finset.univ.filter (i < ·) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Nat.lt_succ_self i.val
      rw [Finset.sum_eq_single j₀]
      · have hij₀ : i < j₀ := Nat.lt_succ_self i.val
        have hsub := height_sub_eq k hij₀
        have hhj₀1 := height_pos k j₀
        have hterm_j₀ :
            (∑ l : Fin (n + 1), if i.val < l.val ∧ l.val ≤ j₀.val then k l else 0) = k i.succ := by
          rw [Finset.sum_eq_single i.succ]
          · simp [j₀]
          · intro l _ hl
            have hlval : l.val ≠ i.val + 1 := fun h => hl (Fin.ext h)
            rw [if_neg]
            intro ⟨h1, h2⟩
            exact hlval (by simp only [j₀] at h2; omega)
          · intro h; exact absurd (Finset.mem_univ _) h
        have hdiff : height k i - height k j₀ = k i.succ + 1 := by
          simp only [j₀] at hsub hterm_j₀ ⊢
          omega
        rw [PowerSeries.coeff_one_mul, constantCoeff_theta (by omega) (by omega),
          constantCoeff_theta (by omega) (by omega), mul_one, mul_one,
          coeff_one_theta_one (by omega) (by omega), coeff_one_theta_one (by omega) (by omega)]
        have hsum_ne : height k i + height k j₀ ≠ 1 := by omega
        rw [if_neg hsum_ne, add_zero, hdiff]
        split_ifs with h1 h2
        · rfl
        · omega
        · omega
        · rfl
      · intro j hj hne
        have hij : i < j := (Finset.mem_filter.mp hj).2
        have hsub := height_sub_eq k hij
        have hhj1 := height_pos k j
        have hij' : i.val < j.val := hij
        have hjval : j.val ≠ i.val + 1 := fun h => hne (Fin.ext h)
        rw [PowerSeries.coeff_one_mul, constantCoeff_theta (by omega) (by omega),
          constantCoeff_theta (by omega) (by omega), mul_one, mul_one,
          coeff_one_theta_one (by omega) (by omega), coeff_one_theta_one (by omega) (by omega)]
        have hd_ne : height k i - height k j ≠ 1 := by omega
        have hs_ne : height k i + height k j ≠ 1 := by omega
        rw [if_neg hd_ne, if_neg hs_ne, add_zero]
      · intro h; exact absurd hj₀_mem h
    · have hempty : Finset.univ.filter (fun j : Fin n => i < j) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hij
        have hj := j.isLt
        have hij' : i.val < j.val := hij
        omega
      rw [hempty, Finset.sum_empty, add_zero, htheta_i]
      have hi_eq : i.val + 1 = n := by have := i.isLt; omega
      have hsum_i : (∑ j : Fin (n + 1), if i.val < j.val then k j else 0) = k i.succ := by
        rw [Finset.sum_eq_single i.succ]
        · simp
        · intro j _ hj
          have hjlt := j.isLt
          have hjval : j.val ≠ i.val + 1 := fun h => hj (Fin.ext h)
          rw [if_neg]
          omega
        · intro h; exact absurd (Finset.mem_univ _) h
      have hhi_eq : height k i = k i.succ + 1 := by
        unfold height
        rw [hsum_i]
        omega
      rw [hhi_eq]
      split_ifs with h1 h2
      · rfl
      · omega
      · omega
      · rfl
  simp_rw [hterm]
  have hn_sum : (n : ℚ) = ∑ _i : Fin n, (1 : ℚ) := by simp
  rw [hn_sum, ← Finset.sum_add_distrib]
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hki : k i.succ = 0
  · simp [hki]
  · have hpos : 0 < k i.succ := Nat.pos_of_ne_zero hki
    simp [hki, hpos]

private lemma sum_fin_two_mul {n : ℕ} (g : Fin (2 * n) → ℕ) :
    (∑ r : Fin (2 * n), g r) =
      ∑ c : Fin n, (g ⟨2 * c.val, by omega⟩ + g ⟨2 * c.val + 1, by omega⟩) := by
  let e : Fin n × Fin 2 ≃ Fin (2 * n) :=
    { toFun := fun p => ⟨2 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
      invFun := fun r => (⟨r.val / 2, by have := r.isLt; omega⟩, ⟨r.val % 2, by omega⟩)
      left_inv := fun ⟨c, b⟩ => by
        ext
        · have hb := b.isLt; dsimp; omega
        · have hb := b.isLt; dsimp; omega
      right_inv := fun r => by
        ext; dsimp; omega }
  rw [← Equiv.sum_comp e g, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fin.sum_univ_two]
  rfl

private lemma sum_zero_indicator_le {n : ℕ} (a : ℕ) :
    (∑ c : Fin n, if c.val = 0 then a else 0) ≤ a := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
    · simp
    · intro c _ hc
      have hne : c.val ≠ 0 := fun h => hc (Fin.ext h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma sum_zero_indicator_eq {n : ℕ} (hn : 1 ≤ n) (a : ℕ) :
    (∑ c : Fin n, if c.val = 0 then a else 0) = a := by
  rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
  · simp
  · intro c _ hc
    have hne : c.val ≠ 0 := fun h => hc (Fin.ext h)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma case_n_zero (k : Fin 1 → ℕ) (d : ℕ) :
    (Nat.card {f : Frequencies 0 d // IsAdmissible k f} : ℚ) =
      PowerSeries.coeff d (productSide d k) := by
  have hrhs : productSide d k = 1 := by
    unfold productSide
    simp
  rw [hrhs, PowerSeries.coeff_one]
  by_cases hd : d = 0
  · subst hd
    rw [if_pos rfl]
    have huniq : Unique {f : Frequencies 0 0 // IsAdmissible k f} :=
      { default := ⟨fun c => Fin.elim0 c, by
          constructor
          · simp
          · intro p _ _; simp⟩
        uniq := fun ⟨f, _⟩ => by
          ext c
          exact Fin.elim0 c }
    have hcard : Nat.card {f : Frequencies 0 0 // IsAdmissible k f} = 1 := Nat.card_unique
    rw [hcard]
    norm_num
  · rw [if_neg hd]
    have hempty : IsEmpty {f : Frequencies 0 d // IsAdmissible k f} :=
      ⟨fun ⟨f, hf⟩ => by
        have h1 := hf.1
        simp only [Finset.univ_eq_empty, Finset.sum_empty] at h1
        exact hd h1.symm⟩
    have hcard : Nat.card {f : Frequencies 0 d // IsAdmissible k f} = 0 := Nat.card_of_isEmpty
    rw [hcard]
    norm_num

private lemma entry_even_le_of_d_le_one {n d : ℕ} (hd : d ≤ 1) (k : Fin (n + 1) → ℕ)
    (f : Frequencies n d) (c : Fin n) (a : ℤ) (hmod : a % 2 = 0) :
    entry k f ⟨2 * c.val, by have := c.isLt; omega⟩ a ≤ if c.val = 0 then k 0 else 0 := by
  unfold entry
  dsimp only
  rw [if_neg (by omega : a ≠ -1)]
  by_cases h0 : a = 0
  · rw [if_pos h0]
    by_cases hc : c.val = 0
    · rw [if_pos (by omega), if_pos hc]
    · rw [if_neg (by omega), if_neg hc]
  · rw [if_neg h0, dif_neg (by omega)]
    exact Nat.zero_le _

private lemma case_d_zero (n : ℕ) (k : Fin (n + 1) → ℕ) :
    (Nat.card {f : Frequencies n 0 // IsAdmissible k f} : ℚ) =
      PowerSeries.coeff 0 (productSide 0 k) := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_productSide]
  have huniq : Unique {f : Frequencies n 0 // IsAdmissible k f} :=
    { default := ⟨fun _ i => Fin.elim0 i, by
        constructor
        · simp
        · intro p hp _
          rw [sum_fin_two_mul, Finset.sum_add_distrib]
          have heven :
              (∑ c : Fin n, entry k (fun _ i => Fin.elim0 i) ⟨2 * c.val, by have := c.isLt; omega⟩
                (p ⟨2 * c.val, by have := c.isLt; omega⟩)) ≤
              ∑ c : Fin n, if c.val = 0 then k 0 else 0 := by
            refine Finset.sum_le_sum fun c _ => ?_
            have hmod : p ⟨2 * c.val, by have := c.isLt; omega⟩ % 2 = 0 := by
              have h := (hp ⟨2 * c.val, by have := c.isLt; omega⟩).2
              dsimp at h
              omega
            exact entry_even_le_of_d_le_one (Nat.zero_le 1) k (fun _ i => Fin.elim0 i) c _ hmod
          have hodd :
              (∑ c : Fin n, entry k (fun _ i => Fin.elim0 i)
                ⟨2 * c.val + 1, by have := c.isLt; omega⟩
                (p ⟨2 * c.val + 1, by have := c.isLt; omega⟩)) ≤
              ∑ c : Fin n, k c.succ := by
            refine Finset.sum_le_sum fun c _ => ?_
            have hmod : p ⟨2 * c.val + 1, by have := c.isLt; omega⟩ % 2 = 1 := by
              have h := (hp ⟨2 * c.val + 1, by have := c.isLt; omega⟩).2
              dsimp at h
              omega
            unfold entry
            dsimp only
            have hdiv : (⟨(2 * c.val + 1) / 2, by have := c.isLt; omega⟩ : Fin n) = c := by
              ext; dsimp; omega
            by_cases hm1 : p ⟨2 * c.val + 1, by have := c.isLt; omega⟩ = -1
            · rw [if_pos hm1, hdiv]
            · rw [if_neg hm1, if_neg (by omega), dif_neg (by omega)]
              exact Nat.zero_le _
          have h0le := sum_zero_indicator_le (n := n) (k 0)
          rw [Fin.sum_univ_succ]
          omega⟩
      uniq := fun ⟨f, _⟩ => by
        ext c i
        exact Fin.elim0 i }
  have hcard : Nat.card {f : Frequencies n 0 // IsAdmissible k f} = 1 := Nat.card_unique
  rw [hcard]
  norm_num

private lemma case_d_one {n : ℕ} (hn : 1 ≤ n) (k : Fin (n + 1) → ℕ) :
    (Nat.card {f : Frequencies n 1 // IsAdmissible k f} : ℚ) =
      PowerSeries.coeff 1 (productSide 1 k) := by
  rw [coeff_one_productSide hn k]
  let g : {c : Fin n // 0 < k c.succ} → {f : Frequencies n 1 // IsAdmissible k f} :=
    fun c₀ =>
      let f₀ : Frequencies n 1 := fun c _ => if c = c₀.val then ⟨1, by decide⟩ else ⟨0, by decide⟩
      ⟨f₀, by
        constructor
        · simp only [f₀, Fin.sum_univ_one, Fin.val_zero, zero_add, one_mul]
          rw [Finset.sum_eq_single c₀.val]
          · simp
          · intro c _ hc; simp [hc]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro p hp _
          rw [sum_fin_two_mul, Finset.sum_add_distrib]
          have heven :
              (∑ c : Fin n, entry k f₀ ⟨2 * c.val, by have := c.isLt; omega⟩
                (p ⟨2 * c.val, by have := c.isLt; omega⟩)) ≤
              ∑ c : Fin n, if c.val = 0 then k 0 else 0 := by
            refine Finset.sum_le_sum fun c _ => ?_
            have hmod : p ⟨2 * c.val, by have := c.isLt; omega⟩ % 2 = 0 := by
              have h := (hp ⟨2 * c.val, by have := c.isLt; omega⟩).2
              dsimp at h
              omega
            exact entry_even_le_of_d_le_one le_rfl k f₀ c _ hmod
          have hodd :
              (∑ c : Fin n, entry k f₀ ⟨2 * c.val + 1, by have := c.isLt; omega⟩
                (p ⟨2 * c.val + 1, by have := c.isLt; omega⟩)) ≤
              ∑ c : Fin n, k c.succ := by
            refine Finset.sum_le_sum fun c _ => ?_
            have hmod : p ⟨2 * c.val + 1, by have := c.isLt; omega⟩ % 2 = 1 := by
              have h := (hp ⟨2 * c.val + 1, by have := c.isLt; omega⟩).2
              dsimp at h
              omega
            unfold entry
            dsimp only
            have hdiv : (⟨(2 * c.val + 1) / 2, by have := c.isLt; omega⟩ : Fin n) = c := by
              ext; dsimp; omega
            by_cases hm1 : p ⟨2 * c.val + 1, by have := c.isLt; omega⟩ = -1
            · rw [if_pos hm1, hdiv]
            · rw [if_neg hm1, if_neg (by omega)]
              by_cases hpos : 0 < p ⟨2 * c.val + 1, by have := c.isLt; omega⟩ ∧
                  (p ⟨2 * c.val + 1, by have := c.isLt; omega⟩).toNat ≤ 1
              · rw [dif_pos hpos, hdiv]
                dsimp only [f₀]
                by_cases hc : c = c₀.val
                · subst hc
                  rw [if_pos rfl]
                  exact c₀.prop
                · rw [if_neg hc]
                  exact Nat.zero_le _
              · rw [dif_neg hpos]
                exact Nat.zero_le _
          have h0le := sum_zero_indicator_le (n := n) (k 0)
          rw [Fin.sum_univ_succ]
          omega⟩
  have hbij : Function.Bijective g := by
    constructor
    · intro c₁ c₂ heq
      have hval := congrArg (fun x => (x.val c₁.val 0).val) heq
      simp only [g] at hval
      by_cases h : c₁.val = c₂.val
      · exact Subtype.ext h
      · simp [h] at hval
    · rintro ⟨f, hf⟩
      have hsum : (∑ c : Fin n, (f c 0).val) = 1 := by
        simpa [Fin.sum_univ_one] using hf.1
      have hex : ∃ c₀ : Fin n, (f c₀ 0).val ≠ 0 := by
        by_contra hno
        push Not at hno
        have hzero : (∑ c : Fin n, (f c 0).val) = 0 := Finset.sum_eq_zero fun c _ => hno c
        omega
      obtain ⟨c₀, hc₀_ne⟩ := hex
      have hsplit : (f c₀ 0).val + ∑ c ∈ Finset.univ.erase c₀, (f c 0).val = 1 := by
        rw [Finset.add_sum_erase Finset.univ (fun c : Fin n => (f c 0).val) (Finset.mem_univ c₀),
          hsum]
      have hf_c₀ : (f c₀ 0).val = 1 := by omega
      have hf_other : ∀ c : Fin n, c ≠ c₀ → (f c 0).val = 0 := by
        intro c hc
        have hmem : c ∈ Finset.univ.erase c₀ := Finset.mem_erase.mpr ⟨hc, Finset.mem_univ c⟩
        have hle : (f c 0).val ≤ ∑ x ∈ Finset.univ.erase c₀, (f x 0).val :=
          Finset.single_le_sum (f := fun x : Fin n => (f x 0).val) (fun _ _ => Nat.zero_le _) hmem
        omega
      let p : Fin (2 * n) → ℤ := fun r =>
        if r.val % 2 = 0 then 0 else if r.val / 2 = c₀.val then 1 else -1
      have hp1 : ∀ r : Fin (2 * n), -1 ≤ p r ∧ p r % 2 = (r.val : ℤ) % 2 := by
        intro r
        dsimp [p]
        split_ifs <;> omega
      have hp2 : ∀ r s : Fin (2 * n), r.val + 1 = s.val → |p r - p s| = 1 := by
        intro r s hrs
        dsimp [p]
        split_ifs <;> first | omega | norm_num
      have hpath := hf.2 p hp1 hp2
      rw [sum_fin_two_mul, Finset.sum_add_distrib] at hpath
      have heven_eq :
          (∑ c : Fin n, entry k f ⟨2 * c.val, by have := c.isLt; omega⟩
            (p ⟨2 * c.val, by have := c.isLt; omega⟩)) = k 0 := by
        have hcongr :
            (∑ c : Fin n, entry k f ⟨2 * c.val, by have := c.isLt; omega⟩
              (p ⟨2 * c.val, by have := c.isLt; omega⟩)) =
              ∑ c : Fin n, if c.val = 0 then k 0 else 0 := by
          refine Finset.sum_congr rfl fun c _ => ?_
          have hp0 : p ⟨2 * c.val, by have := c.isLt; omega⟩ = 0 := by
            dsimp [p]
            rw [if_pos (by omega)]
          rw [hp0]
          unfold entry
          dsimp only
          rw [if_neg (by decide), if_pos rfl]
          by_cases hc : c.val = 0
          · rw [if_pos (by omega), if_pos hc]
          · rw [if_neg (by omega), if_neg hc]
        rw [hcongr, sum_zero_indicator_eq hn (k 0)]
      have hodd_eq :
          (∑ c : Fin n, entry k f ⟨2 * c.val + 1, by have := c.isLt; omega⟩
            (p ⟨2 * c.val + 1, by have := c.isLt; omega⟩)) =
            1 + ∑ c ∈ Finset.univ.erase c₀, k c.succ := by
        rw [← Finset.add_sum_erase Finset.univ
          (fun c : Fin n => entry k f ⟨2 * c.val + 1, by have := c.isLt; omega⟩
            (p ⟨2 * c.val + 1, by have := c.isLt; omega⟩))
          (Finset.mem_univ c₀)]
        congr 1
        · have hp1' : p ⟨2 * c₀.val + 1, by have := c₀.isLt; omega⟩ = 1 := by
            dsimp [p]
            rw [if_neg (by omega), if_pos (by omega)]
          rw [hp1']
          unfold entry
          dsimp only
          have hdiv : (⟨(2 * c₀.val + 1) / 2, by have := c₀.isLt; omega⟩ : Fin n) = c₀ := by
            ext; dsimp; omega
          rw [if_neg (by decide), if_neg (by decide), dif_pos (by decide), hdiv]
          simpa using hf_c₀
        · refine Finset.sum_congr rfl fun c hc => ?_
          have hne : c ≠ c₀ := (Finset.mem_erase.mp hc).1
          have hne_val : c.val ≠ c₀.val := fun h => hne (Fin.ext h)
          have hpm1 : p ⟨2 * c.val + 1, by have := c.isLt; omega⟩ = -1 := by
            dsimp [p]
            rw [if_neg (by omega), if_neg (by omega)]
          rw [hpm1]
          unfold entry
          dsimp only
          have hdiv : (⟨(2 * c.val + 1) / 2, by have := c.isLt; omega⟩ : Fin n) = c := by
            ext; dsimp; omega
          rw [if_pos rfl, hdiv]
      rw [heven_eq, hodd_eq, Fin.sum_univ_succ,
        ← Finset.add_sum_erase Finset.univ (fun c : Fin n => k c.succ) (Finset.mem_univ c₀)]
        at hpath
      have hkpos : 0 < k c₀.succ := by omega
      refine ⟨⟨c₀, hkpos⟩, ?_⟩
      ext c i
      fin_cases i
      dsimp [g]
      split_ifs with hc
      · subst hc; exact hf_c₀.symm
      · exact (hf_other c hc).symm
  have hcard :
      Nat.card {f : Frequencies n 1 // IsAdmissible k f} =
        (Finset.univ.filter (fun c : Fin n => 0 < k c.succ)).card := by
    rw [← Nat.card_congr (Equiv.ofBijective g hbij), Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  rw [hcard]

/-- Zero-parameter case with positive rank and degree at least two. -/
def H1 : Prop :=
  ∀ (n : ℕ) (k : Fin (n + 1) → ℕ) (d : ℕ),
    1 ≤ n → 2 ≤ d → (∀ i, k i = 0) →
    (Nat.card {f : Frequencies n d // IsAdmissible k f} : ℚ) =
      PowerSeries.coeff d (productSide d k)

/-- Positive-parameter case with positive rank and degree at least two. -/
def H2 : Prop :=
  ∀ (n : ℕ) (k : Fin (n + 1) → ℕ) (d : ℕ),
    1 ≤ n → 2 ≤ d → (∃ i, 0 < k i) →
    (Nat.card {f : Frequencies n d // IsAdmissible k f} : ℚ) =
      PowerSeries.coeff d (productSide d k)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2404_03851.main := by
  intro h1 h2 n k d
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact case_n_zero k d
  · rcases d with _ | _ | d'
    · exact case_d_zero n k
    · exact case_d_one hn k
    · by_cases hk : ∀ i, k i = 0
      · exact h1 n k (d' + 2) hn (by omega) hk
      · push Not at hk
        obtain ⟨i, hi⟩ := hk
        exact h2 n k (d' + 2) hn (by omega) ⟨i, Nat.pos_of_ne_zero hi⟩

end OMA.R_arxiv_2404_03851_R1
