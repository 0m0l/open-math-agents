import OMAStatements.S_mo_176189
import Mathlib

namespace OMA.S_mo_176189.Aux

open OMA.S_mo_176189

private lemma reduced_bound {D a b c : ℤ} (h : IsReducedForm D a b c) :
    3 * a ^ 2 ≤ -D := by
  obtain ⟨hd, ha, hb, hac, _, _⟩ := h
  have hbeq : b ^ 2 ≤ a ^ 2 := by
    have := abs_le.mp hb
    nlinarith
  nlinarith

private lemma principal_reduced {D : ℤ} (hD : IsImagDisc D) :
    IsReducedForm D (principalForm D).1 (principalForm D).2.1 (principalForm D).2.2 := by
  obtain ⟨hneg, hmod⟩ := hD
  unfold principalForm IsReducedForm
  split_ifs with hev
  · refine ⟨by dsimp only; omega, by norm_num, by simp, by dsimp only; omega, fun _ => le_rfl, ?_⟩
    simp
  · refine ⟨by dsimp only; omega, by norm_num, by simp, by dsimp only; omega, fun _ => by norm_num, ?_⟩
    simp

private lemma no_other_reduced_163 (D a b c : ℤ)
    (hD : D ∈ ([-3, -4, -7, -8, -11, -12, -16, -19, -27, -28, -43, -67, -163] : List ℤ))
    (h : IsReducedForm D a b c) : (a, b, c) = principalForm D := by
  have hbound := reduced_bound h
  obtain ⟨hd, ha, hb, hac, htie, hgcd⟩ := h
  have hbm := abs_le.mp hb
  have htie_neg : b < 0 → -b ≠ a ∧ a ≠ c := fun hbn => by
    have h0 := htie
    rw [abs_of_neg hbn] at h0
    exact ⟨fun h => by linarith [h0 (Or.inl h)], fun h => by linarith [h0 (Or.inr h)]⟩
  clear hb htie
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
  have hc_eq : c = (b ^ 2 - D) / (4 * a) := by
    have : 4 * a * c = b ^ 2 - D := by linarith
    exact (Int.ediv_eq_of_eq_mul_left (by omega : 4 * a ≠ 0) (by linarith)).symm
  have h1 : (b ^ 2 - D) % (4 * a) = 0 := by
    have : 4 * a * c = b ^ 2 - D := by linarith
    exact Int.emod_eq_zero_of_dvd ⟨c, by linarith⟩
  have hb_lo : -a ≤ b := hbm.1
  have hb_hi : b ≤ a := hbm.2
  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    have ha_le : a ≤ 7 := by nlinarith
    interval_cases a
    all_goals
      interval_cases b
      all_goals
        first
        | omega
        | (subst hc_eq; first | (norm_num [principalForm]; done) | (exfalso; exact absurd h1 (by decide)) | (exfalso; exact absurd hd (by decide)) | (exfalso; exact absurd hac (by decide)) | (exfalso; exact absurd htie_neg (by decide)) | (exfalso; exact absurd hgcd (by decide)))

private lemma kron_range (d : ℤ) (p : ℕ) : -1 ≤ kron d p ∧ kron d p ≤ 1 := by
  unfold kron
  split_ifs <;> omega

private lemma factor_pos {d : ℤ} {f p : ℕ} (hp : p ∈ f.primeFactors) :
    1 ≤ p ^ (f.factorization p - 1) * ((p : ℤ) - kron d p).toNat := by
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp2 : 2 ≤ p := hpr.two_le
  have hk := kron_range d p
  have h1 : 1 ≤ p ^ (f.factorization p - 1) := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ ((p : ℤ) - kron d p).toNat := by omega
  exact Nat.mul_pos h1 h2

private lemma factor_le_gNat {d : ℤ} {f p : ℕ} (hp : p ∈ f.primeFactors) :
    p ^ (f.factorization p - 1) * ((p : ℤ) - kron d p).toNat ≤ gNat d f := by
  unfold gNat
  exact Finset.single_le_prod' (fun q hq => factor_pos hq) hp

private lemma factor_ge_p_sub_one {d : ℤ} {f p : ℕ} (hp : p ∈ f.primeFactors) :
    p - 1 ≤ p ^ (f.factorization p - 1) * ((p : ℤ) - kron d p).toNat := by
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp2 : 2 ≤ p := hpr.two_le
  have hk := kron_range d p
  have h1 : 1 ≤ p ^ (f.factorization p - 1) := Nat.one_le_pow _ _ (by omega)
  have h2 : p - 1 ≤ ((p : ℤ) - kron d p).toNat := by omega
  calc p - 1 = 1 * (p - 1) := (one_mul _).symm
    _ ≤ p ^ (f.factorization p - 1) * ((p : ℤ) - kron d p).toNat := Nat.mul_le_mul h1 h2

private lemma gNat_prime_pow (d : ℤ) {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    gNat d (p ^ e) = p ^ (e - 1) * ((p : ℤ) - kron d p).toNat := by
  unfold gNat
  rw [Nat.primeFactors_prime_pow (by omega) hp, Finset.prod_singleton,
    Nat.Prime.factorization_pow hp, Finsupp.single_eq_same]

private lemma gNat_eq_mul_of_coprime (d : ℤ) {a b : ℕ} (hcop : Nat.Coprime a b)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    gNat d (a * b) = gNat d a * gNat d b := by
  unfold gNat
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union hcop.disjoint_primeFactors]
  congr 1
  · apply Finset.prod_congr rfl; intro p hp
    have hpb : p ∉ b.primeFactors := Finset.disjoint_left.mp hcop.disjoint_primeFactors hp
    have hvb : b.factorization p = 0 := by
      rw [Nat.factorization_eq_zero_iff]
      right; left; intro hdvd
      exact hpb (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hdvd, hb⟩)
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply, hvb, add_zero]
  · apply Finset.prod_congr rfl; intro p hp
    have hpa : p ∉ a.primeFactors := Finset.disjoint_right.mp hcop.disjoint_primeFactors hp
    have hva : a.factorization p = 0 := by
      rw [Nat.factorization_eq_zero_iff]
      right; left; intro hdvd
      exact hpa (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hdvd, ha⟩)
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply, hva, zero_add]

private lemma extraOrders_iff (d : ℤ) (hd : d ∈ heegnerList) (f : ℕ) (hf : 2 ≤ f) :
    gNat d f = unitIndex d ↔ (d, f) ∈ extraOrders := by
  have hf0 : f ≠ 0 := by omega
  have hk_neg3_2 : kron (-3) 2 = -1 := by simp [kron]
  have hk_neg3_3 : kron (-3) 3 = 0 := by simp [kron]
  have hk_neg4_2 : kron (-4) 2 = 0 := by simp [kron]
  have hk_neg4_3 : kron (-4) 3 = -1 := by
    simp only [kron, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte,
      show ((-4 : ℤ) % (3 : ℤ)) ≠ 0 by decide]
    have : ¬∃ x : ZMod 3, x ^ 2 = (-4 : ZMod 3) := by decide
    simp [this]
  have hk_neg7_2 : kron (-7) 2 = 1 := by simp [kron]
  have hk_neg8_2 : kron (-8) 2 = 0 := by simp [kron]
  have hk_odd_5mod8 : ∀ d' : ℤ, d' % 8 = 5 → kron d' 2 = -1 := by
    intro d' h; unfold kron; simp only [↓reduceIte]; split_ifs <;> omega
  simp only [heegnerList, List.mem_cons, List.not_mem_nil, or_false] at hd
  have hno_p_ge5 : ∀ {d' : ℤ} {u : ℕ}, u ≤ 3 →
      (∃ p ∈ f.primeFactors, 5 ≤ p) → gNat d' f > u := by
    intro d' u hu ⟨p, hp, hp5⟩
    have h1 := factor_ge_p_sub_one (d := d') hp
    have h2 := factor_le_gNat (d := d') hp
    omega
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- d = -3, unitIndex = 3
    simp only [unitIndex, ↓reduceIte, extraOrders, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq, true_and, show (-3 : ℤ) ≠ -4 by omega,
      show (-3 : ℤ) ≠ -7 by omega, false_and, or_false]
    constructor
    · intro hval
      have hsub : ∀ p ∈ f.primeFactors, p = 2 ∨ p = 3 := by
        intro p hp
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hp2 := hpr.two_le
        by_contra hne
        push Not at hne
        have hp5 : 5 ≤ p := by
          have : p ≠ 4 := fun h4 => by subst h4; norm_num at hpr
          omega
        have := hno_p_ge5 (d' := -3) (u := 3) le_rfl ⟨p, hp, hp5⟩
        omega
      let a := f.factorization 2
      let b := f.factorization 3
      have hfac_eq : f = 2 ^ a * 3 ^ b := by
        have hprod := Nat.prod_factorization_pow_eq_self hf0
        rw [Finsupp.prod] at hprod
        have hsupp : f.factorization.support ⊆ {2, 3} := by
          intro p hp
          have hm : p ∈ f.primeFactors := by
            rwa [Nat.support_factorization] at hp
          simp [hsub p hm]
        rw [← hprod, Finset.prod_subset hsupp]
        · rw [Finset.prod_pair (by decide)]
        · intro p _ hp
          have : f.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
          simp [this]
      have hab_pos : 1 ≤ a ∨ 1 ≤ b := by
        by_contra h0; push Not at h0
        have ha0 : a = 0 := by omega
        have hb0 : b = 0 := by omega
        rw [ha0, hb0] at hfac_eq; omega
      have h2_term : gNat (-3) (2 ^ a) = if a = 0 then 1 else 2 ^ (a - 1) * 3 := by
        by_cases ha : a = 0
        · simp [ha, gNat]
        · rw [if_neg ha, gNat_prime_pow (-3) Nat.prime_two (by omega), hk_neg3_2]; norm_num; rfl
      have h3_term : gNat (-3) (3 ^ b) = if b = 0 then 1 else 3 ^ (b - 1) * 3 := by
        by_cases hb : b = 0
        · simp [hb, gNat]
        · rw [if_neg hb, gNat_prime_pow (-3) Nat.prime_three (by omega), hk_neg3_3]; norm_num; rfl
      have hg_mul : gNat (-3) f = gNat (-3) (2 ^ a) * gNat (-3) (3 ^ b) := by
        rw [hfac_eq]
        exact gNat_eq_mul_of_coprime (-3) (Nat.Coprime.pow a b (by decide)) (by positivity) (by positivity)
      rw [hg_mul, h2_term, h3_term] at hval
      by_cases ha : a = 0
      · rw [ha] at hval
        simp only [↓reduceIte, one_mul] at hval
        have hb : b ≠ 0 := by rcases hab_pos with h | h <;> omega
        rw [if_neg hb] at hval
        have hb1 : b = 1 := by
          by_contra hne
          have : 3 ≤ 3 ^ (b - 1) := by
            calc 3 = 3 ^ 1 := by norm_num
              _ ≤ 3 ^ (b - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        right; rw [hfac_eq, ha, hb1]; norm_num
      · by_cases hb : b = 0
        · rw [hb] at hval
          simp only [if_neg ha, ↓reduceIte, mul_one] at hval
          have ha1 : a = 1 := by
            by_contra hne
            have : 2 ≤ 2 ^ (a - 1) := by
              calc 2 = 2 ^ 1 := by norm_num
                _ ≤ 2 ^ (a - 1) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          left; rw [hfac_eq, ha1, hb]; norm_num
        · rw [if_neg ha, if_neg hb] at hval
          have h1 : 1 ≤ 2 ^ (a - 1) := Nat.one_le_pow _ _ (by omega)
          have h2 : 1 ≤ 3 ^ (b - 1) := Nat.one_le_pow _ _ (by omega)
          nlinarith
    · rintro (rfl | rfl)
      · rw [show (2 : ℕ) = 2 ^ 1 by norm_num, gNat_prime_pow (-3) Nat.prime_two le_rfl, hk_neg3_2]; norm_num; rfl
      · rw [show (3 : ℕ) = 3 ^ 1 by norm_num, gNat_prime_pow (-3) Nat.prime_three le_rfl, hk_neg3_3]; norm_num; rfl
  · -- d = -4, unitIndex = 2
    simp only [unitIndex, show (-4 : ℤ) ≠ -3 by omega, ↓reduceIte, extraOrders, List.mem_cons,
      List.not_mem_nil, or_false, Prod.mk.injEq, show (-4 : ℤ) ≠ -3 by omega,
      show (-4 : ℤ) ≠ -7 by omega, false_and, true_and, false_or, or_false]
    constructor
    · intro hval
      have hsub : ∀ p ∈ f.primeFactors, p = 2 := by
        intro p hp
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hp2 := hpr.two_le
        by_contra hne
        by_cases h3 : p = 3
        · subst h3
          have h1 := factor_le_gNat (d := -4) hp
          have h2 : 1 ≤ 3 ^ (f.factorization 3 - 1) := Nat.one_le_pow _ _ (by omega)
          rw [hk_neg4_3] at h1
          norm_num at h1
          have h1' : 3 ^ (f.factorization 3 - 1) * 4 ≤ gNat (-4) f := by simpa [show Int.toNat 4 = 4 from rfl] using h1
          nlinarith
        · have hp5 : 5 ≤ p := by
            have : p ≠ 4 := fun h4 => by subst h4; norm_num at hpr
            omega
          have := hno_p_ge5 (d' := -4) (u := 2) (by omega) ⟨p, hp, hp5⟩
          omega
      let a := f.factorization 2
      have hfac_eq : f = 2 ^ a := by
        have hprod := Nat.prod_factorization_pow_eq_self hf0
        rw [Finsupp.prod] at hprod
        have hsupp : f.factorization.support ⊆ {2} := by
          intro p hp
          have hm : p ∈ f.primeFactors := by rwa [Nat.support_factorization] at hp
          simp [hsub p hm]
        rw [← hprod, Finset.prod_subset hsupp, Finset.prod_singleton]
        intro p _ hp; simp [Finsupp.notMem_support_iff.mp hp]
      have ha1 : 1 ≤ a := by
        by_contra h0; push Not at h0
        have : a = 0 := by omega
        rw [this] at hfac_eq; omega
      rw [hfac_eq, gNat_prime_pow (-4) Nat.prime_two ha1, hk_neg4_2] at hval
      norm_num at hval
      have hval' : 2 ^ (a - 1) * 2 = 2 := by simpa [show Int.toNat 2 = 2 from rfl] using hval
      have ha_eq : a = 1 := by
        by_contra hne
        have : 2 ≤ 2 ^ (a - 1) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (a - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        nlinarith
      rw [hfac_eq, ha_eq]; norm_num
    · rintro rfl
      rw [show (2 : ℕ) = 2 ^ 1 by norm_num, gNat_prime_pow (-4) Nat.prime_two le_rfl, hk_neg4_2]; norm_num; rfl
  · -- d = -7, unitIndex = 1
    simp only [unitIndex, show (-7 : ℤ) ≠ -3 by omega, show (-7 : ℤ) ≠ -4 by omega, ↓reduceIte,
      extraOrders, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
      show (-7 : ℤ) ≠ -3 by omega, show (-7 : ℤ) ≠ -4 by omega, false_and, true_and, false_or]
    constructor
    · intro hval
      have hsub : ∀ p ∈ f.primeFactors, p = 2 := by
        intro p hp
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hp2 := hpr.two_le
        by_contra hne
        have hp3 : 3 ≤ p := by omega
        have h1 := factor_ge_p_sub_one (d := -7) hp
        have h2 := factor_le_gNat (d := -7) hp
        omega
      let a := f.factorization 2
      have hfac_eq : f = 2 ^ a := by
        have hprod := Nat.prod_factorization_pow_eq_self hf0
        rw [Finsupp.prod] at hprod
        have hsupp : f.factorization.support ⊆ {2} := by
          intro p hp
          have hm : p ∈ f.primeFactors := by rwa [Nat.support_factorization] at hp
          simp [hsub p hm]
        rw [← hprod, Finset.prod_subset hsupp, Finset.prod_singleton]
        intro p _ hp; simp [Finsupp.notMem_support_iff.mp hp]
      have ha1 : 1 ≤ a := by
        by_contra h0; push Not at h0
        have : a = 0 := by omega
        rw [this] at hfac_eq; omega
      rw [hfac_eq, gNat_prime_pow (-7) Nat.prime_two ha1, hk_neg7_2] at hval
      norm_num at hval
      have ha_eq : a = 1 := by
        by_contra hne
        have : 2 ≤ 2 ^ (a - 1) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (a - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      rw [hfac_eq, ha_eq]; norm_num
    · rintro rfl
      rw [show (2 : ℕ) = 2 ^ 1 by norm_num, gNat_prime_pow (-7) Nat.prime_two le_rfl, hk_neg7_2]; norm_num
  all_goals
    -- d in {-8, -11, -19, -43, -67, -163}: unitIndex = 1, gNat d f >= 2 for all f >= 2!
    simp only [unitIndex, extraOrders, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    constructor
    · intro hval
      exfalso
      obtain ⟨p, hp⟩ := Nat.exists_prime_and_dvd (by omega : f ≠ 1)
      have hpm : p ∈ f.primeFactors := Nat.mem_primeFactors.mpr ⟨hp.1, hp.2, hf0⟩
      have hgt1 : ∀ d' : ℤ, (d' = -8 ∨ d' % 8 = 5) → gNat d' f ≠ 1 := fun d' hd' heq => by
        have hle := factor_le_gNat (d := d') hpm
        have hp2 := hp.1.two_le
        by_cases hp_eq2 : p = 2
        · subst hp_eq2
          have h1 : 1 ≤ 2 ^ (f.factorization 2 - 1) := Nat.one_le_pow _ _ (by omega)
          have h2 : 2 ≤ ((2 : ℤ) - kron d' 2).toNat := by
            rcases hd' with rfl | h5
            · rw [hk_neg8_2]; norm_num
            · rw [hk_odd_5mod8 d' h5]; norm_num
          nlinarith
        · have hp3 : 3 ≤ p := by omega
          have h1 := factor_ge_p_sub_one (d := d') hpm
          omega
      exact hgt1 _ (by decide) hval
    · intro h; simp at h

private lemma det2_lt (A : Matrix (Fin 2) (Fin 2) ℤ) (f : ℤ)
    (h00 : A 0 0 = 1) (h01 : A 0 1 = 0) (h11 : A 1 1 = f) : A.det = f := by
  rw [Matrix.det_fin_two, h00, h01, h11]; ring

end OMA.S_mo_176189.Aux

open OMA.S_mo_176189 OMA.S_mo_176189.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_176189.main := by
  refine ⟨fun _ _ _ _ h => reduced_bound h, ?_, ?_, ?_, ?_, extraOrders_iff, ?_⟩
  · intro D hD
    have hdisc : IsImagDisc D := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
      rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (unfold IsImagDisc; omega)
    refine ⟨hdisc, fun a b c => ⟨no_other_reduced_163 D a b c hD, fun heq => ?_⟩⟩
    obtain ⟨h1, h23⟩ := Prod.mk.inj heq
    obtain ⟨h2, h3⟩ := Prod.mk.inj h23
    rw [h1, h2, h3]
    exact principal_reduced hdisc
  · -- units for D = -3
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, IsOrderUnit, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · intro h
      have hmod : (-3 : ℤ) % 2 = 1 := by decide
      rw [hmod] at h
      have hy : y ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * x + y)]
      have hyl : -1 ≤ y := by nlinarith
      have hyr : y ≤ 1 := by nlinarith
      interval_cases y
      · have hx : (2 * x - 1) ^ 2 = 1 := by linarith
        rcases sq_eq_one_iff.mp hx with h1 | h1
        · rw [show x = 1 by omega]; simp
        · rw [show x = 0 by omega]; simp
      · have hx : x ^ 2 = 1 := by linarith
        rcases sq_eq_one_iff.mp hx with rfl | rfl <;> simp
      · have hx : (2 * x + 1) ^ 2 = 1 := by linarith
        rcases sq_eq_one_iff.mp hx with h1 | h1
        · rw [show x = 0 by omega]; simp
        · rw [show x = -1 by omega]; simp
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
  · -- units for D = -4
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, IsOrderUnit, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · intro h
      have hmod : (-4 : ℤ) % 2 = 0 := by decide
      rw [hmod] at h
      have hyl : -1 ≤ y := by nlinarith [sq_nonneg x]
      have hyr : y ≤ 1 := by nlinarith [sq_nonneg x]
      interval_cases y
      · have hx : x = 0 := by nlinarith
        simp [hx]
      · have hx : x ^ 2 = 1 := by linarith
        rcases sq_eq_one_iff.mp hx with rfl | rfl <;> simp
      · have hx : x = 0 := by nlinarith
        simp [hx]
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
  · -- units for D < -4
    intro D hD hlt
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, IsOrderUnit, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · intro h
      have hy0 : y = 0 := by
        by_contra hne
        have hy1 : 1 ≤ y ^ 2 := by nlinarith [mul_self_pos.mpr hne, mul_self_nonneg y, sq_nonneg (y - 1), sq_nonneg (y + 1), Int.one_le_abs hne]
        nlinarith [sq_nonneg (2 * x + (D % 2) * y)]
      subst hy0
      simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
      have : x = 1 ∨ x = -1 := sq_eq_one_iff.mp (by linarith)
      rcases this with rfl | rfl <;> simp
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
  · -- orderSublatticeMat det = f and IsImagDisc (f^2 * d)
    intro d hd f hf
    refine ⟨?_, ?_⟩
    · rw [orderSublatticeMat]
      by_cases h1 : d % 2 = 0
      · simp only [h1, ↓reduceIte]; exact det2_lt _ f rfl rfl rfl
      · by_cases h2 : f % 2 = 0
        · simp only [h1, h2, ↓reduceIte]; exact det2_lt _ f rfl rfl rfl
        · simp only [h1, h2, ↓reduceIte]; exact det2_lt _ f rfl rfl rfl
    · have hdisc_d : IsImagDisc d := by
        simp only [heegnerList, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (unfold IsImagDisc; omega)
      refine ⟨by nlinarith [hdisc_d.1], ?_⟩
      have hf4 : ((f : ℤ) ^ 2) % 4 = 0 ∨ ((f : ℤ) ^ 2) % 4 = 1 := by
        have hrem : (f : ℤ) % 4 = 0 ∨ (f : ℤ) % 4 = 1 ∨ (f : ℤ) % 4 = 2 ∨ (f : ℤ) % 4 = 3 := by omega
        rcases hrem with h | h | h | h <;> (rw [pow_two, Int.mul_emod, h]; omega)
      rcases hdisc_d.2 with hd4 | hd4 <;> rcases hf4 with h | h <;>
        (rw [Int.mul_emod, hd4, h]; omega)
