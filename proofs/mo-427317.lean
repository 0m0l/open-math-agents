import OMAStatements.S_mo_427317
import Mathlib

-- Exact Mason-Stothers helper: f / rad(f) divides gcd(f, f') and hence f * g' - f' * g is divisible by (f/rad(f))*(g/rad(g))*(h/rad(h))
private lemma mason_stothers {K : Type} [Field K] [CharZero K] [DecidableEq K]
    (a b c : Polynomial K) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hcop : IsCoprime a b) (hsum : a + b = c)
    (hnc : 1 ≤ a.natDegree ∨ 1 ≤ b.natDegree ∨ 1 ≤ c.natDegree) :
    let rad := ∑ p ∈ (UniqueFactorizationMonoid.normalizedFactors (a * b * c)).toFinset, p.natDegree;
    a.natDegree < rad ∧ b.natDegree < rad ∧ c.natDegree < rad := by
  classical
  have hrad_def : ∀ f : Polynomial K, f ≠ 0 →
      ∃ R : Polynomial K, R ≠ 0 ∧
        R.natDegree = ∑ p ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset, p.natDegree ∧
        f ∣ R * f.derivative := by
    intro f hf
    let S := (UniqueFactorizationMonoid.normalizedFactors f).toFinset
    let R : Polynomial K := ∏ p ∈ S, p
    have hRne : R ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp ↦
      (UniqueFactorizationMonoid.prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp)).ne_zero
    have hRdeg : R.natDegree = ∑ p ∈ S, p.natDegree :=
      Polynomial.natDegree_prod S id fun p hp ↦
        (UniqueFactorizationMonoid.prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp)).ne_zero
    refine ⟨R, hRne, hRdeg, ?_⟩
    have hassoc : Associated (UniqueFactorizationMonoid.normalizedFactors f).prod f :=
      UniqueFactorizationMonoid.prod_normalizedFactors hf
    have hprod_eq : f ∣ (UniqueFactorizationMonoid.normalizedFactors f).prod := hassoc.symm.dvd
    have hdvd_mult : ∀ (p : Polynomial K), p ∈ S →
        p ^ ((UniqueFactorizationMonoid.normalizedFactors f).count p - 1) ∣ f.derivative := by
      intro p hp
      set m := (UniqueFactorizationMonoid.normalizedFactors f).count p
      have hpm : p ^ m ∣ f := by
        have h1 : Multiset.replicate m p ≤ UniqueFactorizationMonoid.normalizedFactors f :=
          Multiset.le_count_iff_replicate_le.mp le_rfl
        have h2 : p ^ m = (Multiset.replicate m p).prod := by simp
        rw [h2]
        exact dvd_trans (Multiset.prod_dvd_prod_of_le h1) hassoc.dvd
      obtain ⟨q, hq⟩ := hpm
      cases hm_eq : m with
      | zero => simp
      | succ k =>
        rw [hm_eq] at hq
        have hder : f.derivative =
            (p ^ (k + 1)).derivative * q + p ^ (k + 1) * q.derivative := by
          rw [hq, Polynomial.derivative_mul]
        rw [hder, Polynomial.derivative_pow]
        have h1 : p ^ k ∣ ((k + 1 : ℕ) : Polynomial K) * p ^ k * p.derivative * q := by
          have : ((k + 1 : ℕ) : Polynomial K) * p ^ k * p.derivative * q =
              p ^ k * (((k + 1 : ℕ) : Polynomial K) * p.derivative * q) := by ring
          rw [this]; exact dvd_mul_right _ _
        have h2 : p ^ k ∣ p ^ (k + 1) * q.derivative := by
          rw [pow_succ]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
        exact dvd_add h1 h2
    have hdvd_full : ∀ p ∈ S,
        p ^ ((UniqueFactorizationMonoid.normalizedFactors f).count p) ∣ R * f.derivative := by
      intro p hp
      set m := (UniqueFactorizationMonoid.normalizedFactors f).count p
      have hm_pos : 1 ≤ m := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hp)
      have hpR : p ∣ R := Finset.dvd_prod_of_mem _ hp
      have hpd : p ^ (m - 1) ∣ f.derivative := hdvd_mult p hp
      have hmul : p * p ^ (m - 1) ∣ R * f.derivative := mul_dvd_mul hpR hpd
      rwa [show p * p ^ (m - 1) = p ^ m by rw [← pow_succ', show m - 1 + 1 = m by omega]] at hmul
    have hcop_pair : ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
        IsCoprime (p ^ ((UniqueFactorizationMonoid.normalizedFactors f).count p))
                  (q ^ ((UniqueFactorizationMonoid.normalizedFactors f).count q)) := by
      intro p hp q hq hne
      have hpp := UniqueFactorizationMonoid.prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp)
      have hqq := UniqueFactorizationMonoid.prime_of_normalized_factor q (Multiset.mem_toFinset.mp hq)
      have hnp := UniqueFactorizationMonoid.normalize_normalized_factor p (Multiset.mem_toFinset.mp hp)
      have hnq := UniqueFactorizationMonoid.normalize_normalized_factor q (Multiset.mem_toFinset.mp hq)
      have hcp : IsCoprime p q := by
        set g := EuclideanDomain.gcd p q
        have hgp : g ∣ p := EuclideanDomain.gcd_dvd_left p q
        have hgq : g ∣ q := EuclideanDomain.gcd_dvd_right p q
        obtain ⟨u, hu⟩ := hgp
        rcases hpp.irreducible.isUnit_or_isUnit hu with hgu | huu
        · obtain ⟨v, hv⟩ := hgu
          refine ⟨(↑v⁻¹ : Polynomial K) * EuclideanDomain.gcdA p q,
                  (↑v⁻¹ : Polynomial K) * EuclideanDomain.gcdB p q, ?_⟩
          have hab : g = p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q :=
            EuclideanDomain.gcd_eq_gcd_ab p q
          calc ((↑v⁻¹ : Polynomial K) * EuclideanDomain.gcdA p q) * p +
               ((↑v⁻¹ : Polynomial K) * EuclideanDomain.gcdB p q) * q
              = (↑v⁻¹ : Polynomial K) * (p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q) := by ring
            _ = (↑v⁻¹ : Polynomial K) * g := by rw [← hab]
            _ = (↑v⁻¹ : Polynomial K) * (v : Polynomial K) := by rw [hv]
            _ = 1 := Units.inv_mul v
        · exfalso
          have hpg : p ∣ g := ⟨(↑huu.unit⁻¹ : Polynomial K), by
            calc g = g * 1 := (mul_one g).symm
              _ = g * ((huu.unit : Polynomial K) * (↑huu.unit⁻¹ : Polynomial K)) := by rw [Units.mul_inv]
              _ = (g * (huu.unit : Polynomial K)) * (↑huu.unit⁻¹ : Polynomial K) := (mul_assoc _ _ _).symm
              _ = p * (↑huu.unit⁻¹ : Polynomial K) := by rw [show (huu.unit : Polynomial K) = u from rfl, ← hu]⟩
          have hpq : p ∣ q := dvd_trans hpg hgq
          have ha' : Associated p q := by
            obtain ⟨w, hw⟩ := hpq
            rcases hqq.irreducible.isUnit_or_isUnit hw with hpu | hwu
            · exact absurd hpu hpp.not_isUnit
            · exact ⟨hwu.unit, hw.symm⟩
          have hnf_eq := (UniqueFactorizationMonoid.associated_iff_normalizedFactors_eq_normalizedFactors
            hpp.ne_zero hqq.ne_zero).mp ha'
          rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hpp.irreducible,
            UniqueFactorizationMonoid.normalizedFactors_irreducible hqq.irreducible,
            Multiset.singleton_inj] at hnf_eq
          rw [hnp, hnq] at hnf_eq
          exact hne hnf_eq
      exact hcp.pow
    have hprod_fin : (∏ p ∈ S, p ^ ((UniqueFactorizationMonoid.normalizedFactors f).count p)) =
        (UniqueFactorizationMonoid.normalizedFactors f).prod := by
      have hgen : ∀ (s : Multiset (Polynomial K)), (∏ p ∈ s.toFinset, p ^ s.count p) = s.prod := fun s ↦ by
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a t ih =>
          rw [Multiset.prod_cons, Multiset.toFinset_cons]
          by_cases ha_mem : a ∈ t.toFinset
          · rw [Finset.insert_eq_of_mem ha_mem]
            calc ∏ p ∈ t.toFinset, p ^ (a ::ₘ t).count p
                = (a ^ ((a ::ₘ t).count a)) * ∏ p ∈ t.toFinset.erase a, p ^ (a ::ₘ t).count p :=
                    (Finset.mul_prod_erase _ _ ha_mem).symm
              _ = (a * a ^ t.count a) * ∏ p ∈ t.toFinset.erase a, p ^ t.count p := by
                    congr 1
                    · rw [Multiset.count_cons_self, pow_succ']
                    · refine Finset.prod_congr rfl fun p hp ↦ ?_
                      rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hp)]
              _ = a * ((a ^ t.count a) * ∏ p ∈ t.toFinset.erase a, p ^ t.count p) := by ring
              _ = a * ∏ p ∈ t.toFinset, p ^ t.count p := by rw [Finset.mul_prod_erase t.toFinset (fun p ↦ p ^ t.count p) ha_mem]
              _ = a * t.prod := by rw [ih]
          · rw [Finset.prod_insert ha_mem, Multiset.count_cons_self,
              Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr ha_mem), zero_add, pow_one]
            congr 1
            have hcongr : ∏ p ∈ t.toFinset, p ^ (a ::ₘ t).count p = ∏ p ∈ t.toFinset, p ^ t.count p :=
              Finset.prod_congr rfl fun p hp ↦ by
                have hne' : p ≠ a := fun heq ↦ ha_mem (heq ▸ hp)
                rw [Multiset.count_cons_of_ne hne']
            rw [hcongr, ih]
      exact hgen _
    have hpdvd : (∏ p ∈ S, p ^ ((UniqueFactorizationMonoid.normalizedFactors f).count p)) ∣
        R * f.derivative :=
      Finset.prod_dvd_of_coprime hcop_pair hdvd_full
    exact dvd_trans hprod_eq (hprod_fin ▸ hpdvd)
  -- Wronskian W = a * b' - a' * b
  let W : Polynomial K := a * b.derivative - a.derivative * b
  have hW_ne : W ≠ 0 := by
    intro h0
    have heq : a * b.derivative = a.derivative * b := sub_eq_zero.mp h0
    have hda : a ∣ a.derivative := hcop.dvd_of_dvd_mul_right ⟨b.derivative, by rw [← heq]⟩
    have hdb : b ∣ b.derivative := hcop.symm.dvd_of_dvd_mul_left ⟨a.derivative, by rw [heq, mul_comm]⟩
    have ha0 : a.derivative = 0 := by
      by_contra hne
      have hle := Polynomial.natDegree_le_of_dvd hda hne
      have hlt := Polynomial.natDegree_derivative_lt (show a.natDegree ≠ 0 by
        intro hd; exact hne (by rw [Polynomial.eq_C_of_natDegree_eq_zero hd, Polynomial.derivative_C]))
      omega
    have hb0 : b.derivative = 0 := by
      by_contra hne
      have hle := Polynomial.natDegree_le_of_dvd hdb hne
      have hlt := Polynomial.natDegree_derivative_lt (show b.natDegree ≠ 0 by
        intro hd; exact hne (by rw [Polynomial.eq_C_of_natDegree_eq_zero hd, Polynomial.derivative_C]))
      omega
    have ha_deg : a.natDegree = 0 := Polynomial.derivative_eq_zero.mp ha0
    have hb_deg : b.natDegree = 0 := Polynomial.derivative_eq_zero.mp hb0
    have hc_deg : c.natDegree = 0 := by
      have := Polynomial.natDegree_add_le a b
      rw [hsum, ha_deg, hb_deg] at this; omega
    omega
  have hW_eq_ac : W = a * c.derivative - a.derivative * c := by
    dsimp only [W]; rw [← hsum, Polynomial.derivative_add]; ring
  have hW_eq_cb : W = c * b.derivative - c.derivative * b := by
    dsimp only [W]; rw [← hsum, Polynomial.derivative_add]; ring
  -- Factor rad
  have hcop_ac : IsCoprime a c := by
    rw [← hsum]; exact hcop.add_mul_left_right 1 |>.symm.symm |> fun _ ↦ by
      obtain ⟨u, v, huv⟩ := hcop
      exact ⟨u - v, v, by linear_combination huv⟩
  have hcop_bc : IsCoprime b c := by
    obtain ⟨u, v, huv⟩ := hcop
    exact ⟨v - u, u, by rw [← hsum]; linear_combination huv⟩
  obtain ⟨Ra, hRa_ne, hRa_deg, hRa_dvd⟩ := hrad_def a ha
  obtain ⟨Rb, hRb_ne, hRb_deg, hRb_dvd⟩ := hrad_def b hb
  obtain ⟨Rc, hRc_ne, hRc_deg, hRc_dvd⟩ := hrad_def c hc
  have hRaW : a ∣ Ra * W := by
    have h1 : a ∣ Ra * (a * b.derivative) := dvd_mul_of_dvd_right (dvd_mul_right a _) _
    have h2 : a ∣ Ra * (a.derivative * b) := by
      rw [show Ra * (a.derivative * b) = (Ra * a.derivative) * b by ring]
      exact dvd_mul_of_dvd_left hRa_dvd _
    rw [show Ra * W = Ra * (a * b.derivative) - Ra * (a.derivative * b) by dsimp only [W]; ring]
    exact dvd_sub h1 h2
  have hRbW : b ∣ Rb * W := by
    have h1 : b ∣ Rb * (a * b.derivative) := by
      rw [show Rb * (a * b.derivative) = a * (Rb * b.derivative) by ring]
      exact dvd_mul_of_dvd_right hRb_dvd _
    have h2 : b ∣ Rb * (a.derivative * b) := dvd_mul_of_dvd_right (dvd_mul_left b _) _
    rw [show Rb * W = Rb * (a * b.derivative) - Rb * (a.derivative * b) by dsimp only [W]; ring]
    exact dvd_sub h1 h2
  have hRcW : c ∣ Rc * W := by
    have h1 : c ∣ Rc * (a * c.derivative) := by
      rw [show Rc * (a * c.derivative) = a * (Rc * c.derivative) by ring]
      exact dvd_mul_of_dvd_right hRc_dvd _
    have h2 : c ∣ Rc * (a.derivative * c) := dvd_mul_of_dvd_right (dvd_mul_left c _) _
    rw [hW_eq_ac, show Rc * (a * c.derivative - a.derivative * c) =
      Rc * (a * c.derivative) - Rc * (a.derivative * c) by ring]
    exact dvd_sub h1 h2
  have habc_dvd : a * b * c ∣ Ra * Rb * Rc * W := by
    have h1 : a * b ∣ Ra * Rb * W := by
      have : a * b ∣ (Ra * Rb) * W := by
        refine hcop.mul_dvd ?_ ?_
        · exact dvd_trans hRaW (by rw [show Ra * Rb * W = Rb * (Ra * W) by ring]; exact dvd_mul_left _ _)
        · exact dvd_trans hRbW (by rw [show Ra * Rb * W = Ra * (Rb * W) by ring]; exact dvd_mul_left _ _)
      exact this
    have hcop_ab_c : IsCoprime (a * b) c := hcop_ac.mul_left hcop_bc
    refine hcop_ab_c.mul_dvd ?_ ?_
    · exact dvd_trans h1 (by rw [show Ra * Rb * Rc * W = Rc * (Ra * Rb * W) by ring]; exact dvd_mul_left _ _)
    · exact dvd_trans hRcW (by rw [show Ra * Rb * Rc * W = (Ra * Rb) * (Rc * W) by ring]; exact dvd_mul_left _ _)
  have hR_sum_eq :
      Ra.natDegree + Rb.natDegree + Rc.natDegree =
        ∑ p ∈ (UniqueFactorizationMonoid.normalizedFactors (a * b * c)).toFinset, p.natDegree := by
    have hfac : UniqueFactorizationMonoid.normalizedFactors (a * b * c) =
        UniqueFactorizationMonoid.normalizedFactors a +
        UniqueFactorizationMonoid.normalizedFactors b +
        UniqueFactorizationMonoid.normalizedFactors c := by
      rw [UniqueFactorizationMonoid.normalizedFactors_mul (mul_ne_zero ha hb) hc,
        UniqueFactorizationMonoid.normalizedFactors_mul ha hb]
    have hdisj : ∀ (x y : Polynomial K), x ≠ 0 → y ≠ 0 → IsCoprime x y →
        Disjoint (UniqueFactorizationMonoid.normalizedFactors x).toFinset
                 (UniqueFactorizationMonoid.normalizedFactors y).toFinset := by
      intro x y hx hy hxy
      refine Finset.disjoint_left.mpr fun p hpx hpy ↦ ?_
      have hp := UniqueFactorizationMonoid.prime_of_normalized_factor p (Multiset.mem_toFinset.mp hpx)
      have hdx : p ∣ x := dvd_trans (Multiset.dvd_prod (Multiset.mem_toFinset.mp hpx))
        (UniqueFactorizationMonoid.prod_normalizedFactors hx).dvd
      have hdy : p ∣ y := dvd_trans (Multiset.dvd_prod (Multiset.mem_toFinset.mp hpy))
        (UniqueFactorizationMonoid.prod_normalizedFactors hy).dvd
      exact hp.not_isUnit (hxy.isUnit_of_dvd' hdx hdy)
    rw [hfac, Multiset.toFinset_add, Multiset.toFinset_add, hRa_deg, hRb_deg, hRc_deg]
    rw [Finset.sum_union, Finset.sum_union]
    · exact hdisj a b ha hb hcop
    · rw [Finset.disjoint_union_left]
      exact ⟨hdisj a c ha hc hcop_ac, hdisj b c hb hc hcop_bc⟩
  have hdeg_ineq : a.natDegree + b.natDegree + c.natDegree ≤
      Ra.natDegree + Rb.natDegree + Rc.natDegree + W.natDegree := by
    have hle := Polynomial.natDegree_le_of_dvd habc_dvd
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hRa_ne hRb_ne) hRc_ne) hW_ne)
    rw [Polynomial.natDegree_mul (mul_ne_zero ha hb) hc,
      Polynomial.natDegree_mul ha hb,
      Polynomial.natDegree_mul (mul_ne_zero (mul_ne_zero hRa_ne hRb_ne) hRc_ne) hW_ne,
      Polynomial.natDegree_mul (mul_ne_zero hRa_ne hRb_ne) hRc_ne,
      Polynomial.natDegree_mul hRa_ne hRb_ne] at hle
    exact hle
  have hW_a : W.natDegree < a.natDegree + b.natDegree := by
    have h1 : (a * b.derivative).natDegree < a.natDegree + b.natDegree := by
      by_cases hbd : b.derivative = 0
      · rw [hbd, mul_zero, Polynomial.natDegree_zero]
        have hb0 : b.natDegree = 0 := Polynomial.derivative_eq_zero.mp hbd
        have hcle := Polynomial.natDegree_add_le a b
        rw [hsum] at hcle
        omega
      · rw [Polynomial.natDegree_mul ha hbd]
        have hbpos : b.natDegree ≠ 0 := fun hd ↦ hbd (by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hd, Polynomial.derivative_C])
        have := Polynomial.natDegree_derivative_lt hbpos; omega
    have h2 : (a.derivative * b).natDegree < a.natDegree + b.natDegree := by
      by_cases had : a.derivative = 0
      · rw [had, zero_mul, Polynomial.natDegree_zero]
        have ha0 : a.natDegree = 0 := Polynomial.derivative_eq_zero.mp had
        have hcle := Polynomial.natDegree_add_le a b
        rw [hsum] at hcle
        omega
      · rw [Polynomial.natDegree_mul had hb]
        have hapos : a.natDegree ≠ 0 := fun hd ↦ had (by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hd, Polynomial.derivative_C])
        have := Polynomial.natDegree_derivative_lt hapos; omega
    exact lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt h1 h2)
  have hW_b : W.natDegree < a.natDegree + c.natDegree := by
    rw [hW_eq_ac]
    have h1 : (a * c.derivative).natDegree < a.natDegree + c.natDegree := by
      by_cases hcd : c.derivative = 0
      · rw [hcd, mul_zero, Polynomial.natDegree_zero]
        have hc0 : c.natDegree = 0 := Polynomial.derivative_eq_zero.mp hcd
        have hbc : b = c - a := by linear_combination hsum
        have hble := Polynomial.natDegree_sub_le c a
        rw [← hbc] at hble
        omega
      · rw [Polynomial.natDegree_mul ha hcd]
        have hcpos : c.natDegree ≠ 0 := fun hd ↦ hcd (by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hd, Polynomial.derivative_C])
        have := Polynomial.natDegree_derivative_lt hcpos; omega
    have h2 : (a.derivative * c).natDegree < a.natDegree + c.natDegree := by
      by_cases had : a.derivative = 0
      · rw [had, zero_mul, Polynomial.natDegree_zero]
        have ha0 : a.natDegree = 0 := Polynomial.derivative_eq_zero.mp had
        have hbc : b = c - a := by linear_combination hsum
        have hble := Polynomial.natDegree_sub_le c a
        rw [← hbc] at hble
        omega
      · rw [Polynomial.natDegree_mul had hc]
        have hapos : a.natDegree ≠ 0 := fun hd ↦ had (by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hd, Polynomial.derivative_C])
        have := Polynomial.natDegree_derivative_lt hapos; omega
    exact lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt h1 h2)
  have hW_c : W.natDegree < b.natDegree + c.natDegree := by
    rw [hW_eq_cb]
    have h1 : (c * b.derivative).natDegree < b.natDegree + c.natDegree := by
      by_cases hbd : b.derivative = 0
      · rw [hbd, mul_zero, Polynomial.natDegree_zero]
        have hb0 : b.natDegree = 0 := Polynomial.derivative_eq_zero.mp hbd
        have hac : a = c - b := by linear_combination hsum
        have hale := Polynomial.natDegree_sub_le c b
        rw [← hac] at hale
        omega
      · rw [Polynomial.natDegree_mul hc hbd]
        have hbpos : b.natDegree ≠ 0 := fun hd ↦ hbd (by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hd, Polynomial.derivative_C])
        have := Polynomial.natDegree_derivative_lt hbpos; omega
    have h2 : (c.derivative * b).natDegree < b.natDegree + c.natDegree := by
      by_cases hcd : c.derivative = 0
      · rw [hcd, zero_mul, Polynomial.natDegree_zero]
        have hc0 : c.natDegree = 0 := Polynomial.derivative_eq_zero.mp hcd
        have hac : a = c - b := by linear_combination hsum
        have hale := Polynomial.natDegree_sub_le c b
        rw [← hac] at hale
        omega
      · rw [Polynomial.natDegree_mul hcd hb]
        have hcpos : c.natDegree ≠ 0 := fun hd ↦ hcd (by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hd, Polynomial.derivative_C])
        have := Polynomial.natDegree_derivative_lt hcpos; omega
    exact lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt h1 h2)
  rw [← hR_sum_eq]
  exact ⟨by omega, by omega, by omega⟩

theorem OMA.solution : type_of% @OMA.S_mo_427317.main := by
  refine ⟨fun K _ _ _ a b c ↦ mason_stothers a b c, ?_, ?_, fun R _ u v ↦ by ring⟩
  · intro K _ _ n hn f g h hf hg hh hcop hflt
    classical
    by_contra hnot
    have hnc : 1 ≤ (f ^ n).natDegree ∨ 1 ≤ (g ^ n).natDegree ∨ 1 ≤ (h ^ n).natDegree := by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow, Polynomial.natDegree_pow]
      by_contra h0; push Not at h0
      exact hnot ⟨by nlinarith, by nlinarith, by nlinarith⟩
    have hms := mason_stothers (f ^ n) (g ^ n) (h ^ n)
      (pow_ne_zero n hf) (pow_ne_zero n hg) (pow_ne_zero n hh) hcop.pow hflt hnc
    have hrad_le :
        (∑ p ∈ (UniqueFactorizationMonoid.normalizedFactors (f ^ n * g ^ n * h ^ n)).toFinset, p.natDegree) ≤
          f.natDegree + g.natDegree + h.natDegree := by
      have hpow_eq : f ^ n * g ^ n * h ^ n = (f * g * h) ^ n := by ring
      rw [hpow_eq, UniqueFactorizationMonoid.normalizedFactors_pow]
      have hto : (n • UniqueFactorizationMonoid.normalizedFactors (f * g * h)).toFinset ⊆
          (UniqueFactorizationMonoid.normalizedFactors (f * g * h)).toFinset := by
        intro p hp
        rw [Multiset.mem_toFinset] at hp ⊢
        exact Multiset.mem_of_mem_nsmul hp
      calc ∑ p ∈ (n • UniqueFactorizationMonoid.normalizedFactors (f * g * h)).toFinset, p.natDegree
          ≤ ∑ p ∈ (UniqueFactorizationMonoid.normalizedFactors (f * g * h)).toFinset, p.natDegree :=
              Finset.sum_le_sum_of_subset hto
        _ ≤ ((UniqueFactorizationMonoid.normalizedFactors (f * g * h)).map Polynomial.natDegree).sum := by
              rw [Finset.sum_eq_multiset_sum]
              obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp
                (Multiset.dedup_le (UniqueFactorizationMonoid.normalizedFactors (f * g * h)))
              change ((UniqueFactorizationMonoid.normalizedFactors (f * g * h)).dedup.map Polynomial.natDegree).sum ≤ _
              calc ((UniqueFactorizationMonoid.normalizedFactors (f * g * h)).dedup.map Polynomial.natDegree).sum
                  ≤ ((UniqueFactorizationMonoid.normalizedFactors (f * g * h)).dedup.map Polynomial.natDegree).sum +
                    (t.map Polynomial.natDegree).sum := Nat.le_add_right _ _
                _ = (((UniqueFactorizationMonoid.normalizedFactors (f * g * h)).dedup + t).map Polynomial.natDegree).sum := by
                      rw [Multiset.map_add, Multiset.sum_add]
                _ = _ := by rw [← ht]
        _ = (f * g * h).natDegree := by
              have hassoc := UniqueFactorizationMonoid.prod_normalizedFactors
                (mul_ne_zero (mul_ne_zero hf hg) hh)
              have hdeg_gen : ∀ (m : Multiset (Polynomial K)), (∀ q ∈ m, q ≠ 0) →
                  (m.map Polynomial.natDegree).sum = m.prod.natDegree := by
                intro m hm
                induction m using Multiset.induction_on with
                | empty => simp
                | cons p s ih =>
                  have hne_p : p ≠ 0 := hm p (Multiset.mem_cons_self p s)
                  have hs : ∀ q ∈ s, q ≠ 0 := fun q hq ↦ hm q (Multiset.mem_cons_of_mem hq)
                  have hne_s : s.prod ≠ 0 := Multiset.prod_ne_zero (fun h0 ↦ hs 0 h0 rfl)
                  rw [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons,
                    Polynomial.natDegree_mul hne_p hne_s, ih hs]
              have hdeg_p :
                  ((UniqueFactorizationMonoid.normalizedFactors (f * g * h)).map Polynomial.natDegree).sum =
                  (UniqueFactorizationMonoid.normalizedFactors (f * g * h)).prod.natDegree :=
                hdeg_gen _ (fun q hq ↦ (UniqueFactorizationMonoid.prime_of_normalized_factor q hq).ne_zero)
              rw [hdeg_p]
              exact le_antisymm
                (Polynomial.natDegree_le_of_dvd hassoc.dvd (mul_ne_zero (mul_ne_zero hf hg) hh))
                (Polynomial.natDegree_le_of_dvd hassoc.symm.dvd
                  (Multiset.prod_ne_zero fun h0 ↦ (UniqueFactorizationMonoid.prime_of_normalized_factor 0 h0).ne_zero rfl))
        _ = f.natDegree + g.natDegree + h.natDegree := by
              rw [Polynomial.natDegree_mul (mul_ne_zero hf hg) hh, Polynomial.natDegree_mul hf hg]
    obtain ⟨h1, h2, h3⟩ := hms
    rw [Polynomial.natDegree_pow] at h1 h2 h3
    nlinarith
  · intro p hp f g
    exact ⟨add_pow_char f g p, by rw [add_pow_char, one_pow]⟩
