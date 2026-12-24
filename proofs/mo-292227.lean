import OMAStatements.S_mo_292227

open OMA.S_mo_292227

namespace OMA.P_mo_292227

/-- Ring homomorphism `ℂ[[X]] →+* ℂ[[X]]` sending `f(X) ↦ f(X^2)`. -/
noncomputable def psSqHom : PowerSeries ℂ →+* PowerSeries ℂ where
  toFun f := PowerSeries.mk fun n => if Even n then f.coeff (n / 2) else 0
  map_one' := by
    ext n
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    cases n with
    | zero => simp
    | succ k =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, ite_eq_right_iff]
      rintro ⟨a, ha⟩
      have hdiv : (k + 1) / 2 ≠ 0 := by omega
      simp [hdiv]
  map_mul' f g := by
    ext n
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    by_cases hn : Even n
    · rcases hn with ⟨k, rfl⟩
      have hdiv : (k + k) / 2 = k := by omega
      rw [if_pos ⟨k, rfl⟩, hdiv]
      symm
      have hsub :
          (Finset.HasAntidiagonal.antidiagonal k).image (fun p : ℕ × ℕ => (2 * p.1, 2 * p.2)) ⊆
            Finset.HasAntidiagonal.antidiagonal (k + k) := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
        omega
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun p _ => ?_
          have h1 : Even (2 * p.1) := ⟨p.1, by omega⟩
          have h2 : Even (2 * p.2) := ⟨p.2, by omega⟩
          simp [h1, h2]
        · intro p₁ _ p₂ _ h
          simp only [Prod.mk.injEq] at h
          ext <;> omega
      · intro q hq hnot
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
        by_cases hq1 : Even q.1
        · rcases hq1 with ⟨a, ha⟩
          exfalso
          apply hnot
          refine Finset.mem_image.mpr ⟨(a, k - a), ?_, ?_⟩
          · rw [Finset.HasAntidiagonal.mem_antidiagonal]
            omega
          · ext <;> omega
        · simp [hq1]
    · rw [if_neg hn]
      symm
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      by_cases h1 : Even p.1
      · have h2 : ¬ Even p.2 := fun h2 => hn (hp ▸ h1.add h2)
        simp [h2]
      · simp [h1]
  map_zero' := by
    ext n
    simp
  map_add' f g := by
    ext n
    simp only [PowerSeries.coeff_mk, map_add]
    split_ifs <;> simp

lemma psSqHom_X : psSqHom PowerSeries.X = PowerSeries.X ^ 2 := by
  ext n
  simp only [psSqHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    PowerSeries.coeff_mk, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  by_cases hn : n = 2
  · subst hn
    simp
  · rw [if_neg hn]
    split_ifs with he hdiv
    · rcases he with ⟨k, rfl⟩
      omega
    · rfl
    · rfl

lemma laurentBaseChange_two_coeff (f : LaurentSeries ℂ) (m : ℤ) :
    (laurentBaseChange ℂ ℂ 2 (by norm_num) f).coeff m =
      if Even m then f.coeff (m / 2) else 0 := by
  change (HahnSeries.embDomainRingHom (R := ℂ) (AddMonoidHom.mulLeft (2 : ℤ)) _ _
    (f.map (RingHom.id ℂ).toMonoidWithZeroHom)).coeff m = _
  have hfmap : f.map (RingHom.id ℂ).toMonoidWithZeroHom = f := by
    ext k
    simp
  rw [hfmap]
  change (HahnSeries.embDomain _ f).coeff m = _
  by_cases hm : Even m
  · rcases hm with ⟨k, rfl⟩
    have hdiv : (k + k) / 2 = k := by omega
    rw [if_pos ⟨k, rfl⟩, hdiv]
    have h2k : (2 : ℤ) * k = k + k := by omega
    rw [← h2k]
    exact HahnSeries.embDomain_coeff (a := k)
  · rw [if_neg hm]
    apply HahnSeries.embDomain_notin_range
    rintro ⟨k, hk⟩
    change (2 : ℤ) * k = m at hk
    exact hm ⟨k, by omega⟩

lemma ofPowerSeries_psSqHom (f : PowerSeries ℂ) :
    HahnSeries.ofPowerSeries ℤ ℂ (psSqHom f) =
      laurentBaseChange ℂ ℂ 2 (by norm_num) (HahnSeries.ofPowerSeries ℤ ℂ f) := by
  ext m
  rw [laurentBaseChange_two_coeff]
  cases m with
  | ofNat n =>
    change (HahnSeries.ofPowerSeries ℤ ℂ (psSqHom f)).coeff (n : ℤ) =
      if Even (n : ℤ) then (HahnSeries.ofPowerSeries ℤ ℂ f).coeff ((n : ℤ) / 2) else 0
    rw [HahnSeries.ofPowerSeries_apply_coeff]
    simp only [psSqHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk]
    by_cases hn : Even n
    · have hzn : Even (n : ℤ) := by
        rcases hn with ⟨k, rfl⟩
        exact ⟨k, by omega⟩
      rw [if_pos hn, if_pos hzn]
      have hdiv : ((n : ℤ) / 2) = ((n / 2 : ℕ) : ℤ) := by omega
      rw [hdiv, HahnSeries.ofPowerSeries_apply_coeff]
    · have hzn : ¬ Even (n : ℤ) := by
        rintro ⟨k, hk⟩
        exact hn ⟨k.toNat, by omega⟩
      rw [if_neg hn, if_neg hzn]
  | negSucc n =>
    have hneg_coeff : ∀ (g : PowerSeries ℂ) (k : ℕ),
        (HahnSeries.ofPowerSeries ℤ ℂ g).coeff (Int.negSucc k) = 0 := by
      intro g k
      rw [HahnSeries.ofPowerSeries_apply]
      apply HahnSeries.embDomain_notin_range
      rintro ⟨j, hj⟩
      change (j : ℤ) = Int.negSucc k at hj
      omega
    rw [hneg_coeff (psSqHom f) n]
    split_ifs with he
    · have hdiv : (Int.negSucc n : ℤ) / 2 < 0 := by omega
      rcases Int.eq_negSucc_of_lt_zero hdiv with ⟨k, hk⟩
      rw [hk, hneg_coeff f k]
    · rfl

/-- Wrapper for `PowerSeries ℂ` with the ramified `PowerSeries ℂ`-algebra structure `X ↦ X^2`. -/
def P2 : Type := PowerSeries ℂ

/-- Wrapper for `LaurentSeries ℂ` with the ramified `LaurentSeries ℂ`-algebra structure `z ↦ w^2`. -/
def L2 : Type := LaurentSeries ℂ

noncomputable instance : CommRing P2 := inferInstanceAs (CommRing (PowerSeries ℂ))
noncomputable instance : Field L2 := inferInstanceAs (Field (LaurentSeries ℂ))

noncomputable instance : Algebra (PowerSeries ℂ) P2 := psSqHom.toAlgebra

noncomputable instance : Algebra (LaurentSeries ℂ) L2 :=
  (laurentBaseChange ℂ ℂ 2 (by norm_num)).toAlgebra

noncomputable instance : Algebra P2 L2 :=
  (HahnSeries.ofPowerSeries ℤ ℂ).toAlgebra

noncomputable instance : Algebra (PowerSeries ℂ) L2 :=
  ((HahnSeries.ofPowerSeries ℤ ℂ).comp psSqHom).toAlgebra

instance : IsScalarTower (PowerSeries ℂ) P2 L2 :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

instance : IsScalarTower (PowerSeries ℂ) (LaurentSeries ℂ) L2 :=
  IsScalarTower.of_algebraMap_eq fun f => ofPowerSeries_psSqHom f

/-- Explicit `PowerSeries ℂ`-linear equivalence `P2 ≃ₗ[PowerSeries ℂ] PowerSeries ℂ × PowerSeries ℂ`. -/
noncomputable def p2LinearEquiv : P2 ≃ₗ[PowerSeries ℂ] PowerSeries ℂ × PowerSeries ℂ where
  toFun g := (PowerSeries.mk fun k => PowerSeries.coeff (2 * k) g,
              PowerSeries.mk fun k => PowerSeries.coeff (2 * k + 1) g)
  invFun p := psSqHom p.1 + PowerSeries.X * psSqHom p.2
  left_inv g := by
    let g' : PowerSeries ℂ := g
    show (psSqHom (PowerSeries.mk fun k => g'.coeff (2 * k)) +
      PowerSeries.X * psSqHom (PowerSeries.mk fun k => g'.coeff (2 * k + 1)) : PowerSeries ℂ) = g'
    ext n
    rw [map_add]
    cases n with
    | zero =>
      simp [psSqHom]
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul]
      simp only [psSqHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        PowerSeries.coeff_mk]
      by_cases hm : Even (m + 1)
      · have hmo : ¬ Even m := by
          intro h
          rcases hm with ⟨a, ha⟩
          rcases h with ⟨b, hb⟩
          omega
        rw [if_pos hm, if_neg hmo, add_zero]
        have hidx : 2 * ((m + 1) / 2) = m + 1 := by
          rcases hm with ⟨a, ha⟩
          omega
        rw [hidx]
      · have hmo : Even m := by
          rcases Nat.even_or_odd m with h | ⟨b, hb⟩
          · exact h
          · exfalso; exact hm ⟨b + 1, by omega⟩
        rw [if_neg hm, if_pos hmo, zero_add]
        have hidx : 2 * (m / 2) + 1 = m + 1 := by
          rcases hmo with ⟨a, ha⟩
          omega
        rw [hidx]
  right_inv p := by
    ext k
    · change (PowerSeries.mk fun k =>
        PowerSeries.coeff (2 * k) (psSqHom p.1 + PowerSeries.X * psSqHom p.2 : PowerSeries ℂ)).coeff k =
        p.1.coeff k
      rw [PowerSeries.coeff_mk, map_add]
      cases k with
      | zero =>
        simp [psSqHom]
      | succ j =>
        have h2j : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
        rw [h2j, PowerSeries.coeff_succ_X_mul]
        have he : Even (2 * j + 1 + 1) := ⟨j + 1, by omega⟩
        have ho : ¬ Even (2 * j + 1) := by rintro ⟨a, ha⟩; omega
        simp only [psSqHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
          PowerSeries.coeff_mk, if_pos he, if_neg ho, add_zero]
        have hidx : (2 * j + 1 + 1) / 2 = j + 1 := by omega
        rw [hidx]
    · change (PowerSeries.mk fun k =>
        PowerSeries.coeff (2 * k + 1) (psSqHom p.1 + PowerSeries.X * psSqHom p.2 : PowerSeries ℂ)).coeff k =
        p.2.coeff k
      rw [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_succ_X_mul]
      have ho : ¬ Even (2 * k + 1) := by rintro ⟨a, ha⟩; omega
      have he : Even (2 * k) := ⟨k, by omega⟩
      simp only [psSqHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        PowerSeries.coeff_mk, if_neg ho, if_pos he, zero_add]
      have hidx : 2 * k / 2 = k := by omega
      rw [hidx]
  map_add' g₁ g₂ := by
    let g₁' : PowerSeries ℂ := g₁
    let g₂' : PowerSeries ℂ := g₂
    ext k
    · simp only [Prod.fst_add, map_add, PowerSeries.coeff_mk]
      exact map_add (PowerSeries.coeff (2 * k)) g₁' g₂'
    · simp only [Prod.snd_add, map_add, PowerSeries.coeff_mk]
      exact map_add (PowerSeries.coeff (2 * k + 1)) g₁' g₂'
  map_smul' f g := by
    let g' : PowerSeries ℂ := g
    ext k
    · simp only [RingHom.id_apply, Prod.smul_fst, smul_eq_mul, PowerSeries.coeff_mk]
      change (psSqHom f * g').coeff (2 * k) = (f * PowerSeries.mk fun j => g'.coeff (2 * j)).coeff k
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      have hsub :
          (Finset.HasAntidiagonal.antidiagonal k).image (fun p : ℕ × ℕ => (2 * p.1, 2 * p.2)) ⊆
            Finset.HasAntidiagonal.antidiagonal (2 * k) := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
        omega
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun p _ => ?_
          have h1 : Even (2 * p.1) := ⟨p.1, by omega⟩
          simp [psSqHom, h1]
        · intro p₁ _ p₂ _ h
          simp only [Prod.mk.injEq] at h
          ext <;> omega
      · intro q hq hnot
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
        by_cases hq1 : Even q.1
        · rcases hq1 with ⟨a, ha⟩
          exfalso
          apply hnot
          refine Finset.mem_image.mpr ⟨(a, k - a), ?_, ?_⟩
          · rw [Finset.HasAntidiagonal.mem_antidiagonal]; omega
          · ext <;> omega
        · simp [psSqHom, hq1]
    · simp only [RingHom.id_apply, Prod.smul_snd, smul_eq_mul, PowerSeries.coeff_mk]
      change (psSqHom f * g').coeff (2 * k + 1) =
        (f * PowerSeries.mk fun j => g'.coeff (2 * j + 1)).coeff k
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      have hsub :
          (Finset.HasAntidiagonal.antidiagonal k).image (fun p : ℕ × ℕ => (2 * p.1, 2 * p.2 + 1)) ⊆
            Finset.HasAntidiagonal.antidiagonal (2 * k + 1) := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
        omega
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun p _ => ?_
          have h1 : Even (2 * p.1) := ⟨p.1, by omega⟩
          simp [psSqHom, h1]
        · intro p₁ _ p₂ _ h
          simp only [Prod.mk.injEq] at h
          ext <;> omega
      · intro q hq hnot
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
        by_cases hq1 : Even q.1
        · rcases hq1 with ⟨a, ha⟩
          exfalso
          apply hnot
          refine Finset.mem_image.mpr ⟨(a, k - a), ?_, ?_⟩
          · rw [Finset.HasAntidiagonal.mem_antidiagonal]; omega
          · ext <;> omega
        · simp [psSqHom, hq1]

instance : Module.Finite (PowerSeries ℂ) P2 :=
  Module.Finite.equiv p2LinearEquiv.symm

lemma isAdicComplete_of_linearEquiv {R M N : Type*} [CommRing R] (I : Ideal R)
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) [IsAdicComplete I N] : IsAdicComplete I M := by
  have hmem : ∀ (n : ℕ) (x : M),
      x ∈ (I ^ n • ⊤ : Submodule R M) ↔ e x ∈ (I ^ n • ⊤ : Submodule R N) := by
    intro n x
    constructor
    · intro hx
      have h1 : e x ∈ Submodule.map e.toLinearMap (I ^ n • ⊤ : Submodule R M) :=
        ⟨x, hx, rfl⟩
      rwa [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range] at h1
    · intro hx
      have h1 : e.symm (e x) ∈ Submodule.map e.symm.toLinearMap (I ^ n • ⊤ : Submodule R N) :=
        ⟨e x, hx, rfl⟩
      rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range, e.symm_apply_apply] at h1
      exact h1
  have : IsHausdorff I M := ⟨fun x hx => by
    apply e.injective
    rw [map_zero]
    apply IsHausdorff.haus' (I := I) (M := N)
    intro n
    rw [SModEq.zero]
    exact (hmem n x).mp ((SModEq.zero).mp (hx n))⟩
  have : IsPrecomplete I M := ⟨fun f hf => by
    obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := I) (M := N) (fun n => e (f n)) (by
      intro m n hmn
      rw [SModEq.sub_mem, ← map_sub]
      exact (hmem m _).mp ((SModEq.sub_mem).mp (hf hmn)))
    refine ⟨e.symm L, fun n => ?_⟩
    rw [SModEq.sub_mem, hmem n, map_sub, e.apply_symm_apply]
    exact (SModEq.sub_mem).mp (hL n)⟩
  exact {}

lemma isAdicComplete_prod {R M N : Type*} [CommRing R] (I : Ideal R)
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [IsAdicComplete I M] [IsAdicComplete I N] : IsAdicComplete I (M × N) := by
  have hmem : ∀ (n : ℕ) (p : M × N),
      p ∈ (I ^ n • ⊤ : Submodule R (M × N)) ↔
        p.1 ∈ (I ^ n • ⊤ : Submodule R M) ∧ p.2 ∈ (I ^ n • ⊤ : Submodule R N) := by
    intro n p
    constructor
    · intro hp
      constructor
      · have h1 := Submodule.mem_map_of_mem (f := LinearMap.fst R M N) hp
        rw [Submodule.map_smul''] at h1
        exact Submodule.smul_mono le_rfl le_top h1
      · have h2 := Submodule.mem_map_of_mem (f := LinearMap.snd R M N) hp
        rw [Submodule.map_smul''] at h2
        exact Submodule.smul_mono le_rfl le_top h2
    · rintro ⟨h1, h2⟩
      have hi1 : (p.1, (0 : N)) ∈ (I ^ n • ⊤ : Submodule R (M × N)) := by
        have h := Submodule.mem_map_of_mem (f := LinearMap.inl R M N) h1
        rw [Submodule.map_smul''] at h
        exact Submodule.smul_mono le_rfl le_top h
      have hi2 : ((0 : M), p.2) ∈ (I ^ n • ⊤ : Submodule R (M × N)) := by
        have h := Submodule.mem_map_of_mem (f := LinearMap.inr R M N) h2
        rw [Submodule.map_smul''] at h
        exact Submodule.smul_mono le_rfl le_top h
      have hadd := Submodule.add_mem _ hi1 hi2
      simpa using hadd
  have : IsHausdorff I (M × N) := ⟨fun p hp => by
    ext
    · apply IsHausdorff.haus' (I := I) (M := M)
      intro n
      rw [SModEq.zero]
      exact ((hmem n p).mp ((SModEq.zero).mp (hp n))).1
    · apply IsHausdorff.haus' (I := I) (M := N)
      intro n
      rw [SModEq.zero]
      exact ((hmem n p).mp ((SModEq.zero).mp (hp n))).2⟩
  have : IsPrecomplete I (M × N) := ⟨fun f hf => by
    obtain ⟨L₁, hL₁⟩ := IsPrecomplete.prec' (I := I) (M := M) (fun n => (f n).1) (by
      intro m n hmn
      rw [SModEq.sub_mem]
      exact ((hmem m _).mp ((SModEq.sub_mem).mp (hf hmn))).1)
    obtain ⟨L₂, hL₂⟩ := IsPrecomplete.prec' (I := I) (M := N) (fun n => (f n).2) (by
      intro m n hmn
      rw [SModEq.sub_mem]
      exact ((hmem m _).mp ((SModEq.sub_mem).mp (hf hmn))).2)
    refine ⟨(L₁, L₂), fun n => ?_⟩
    rw [SModEq.sub_mem, hmem n]
    exact ⟨(SModEq.sub_mem).mp (hL₁ n), (SModEq.sub_mem).mp (hL₂ n)⟩⟩
  exact {}

instance : IsAdicComplete (Ideal.span {PowerSeries.X} : Ideal (PowerSeries ℂ)) P2 :=
  have : IsAdicComplete (Ideal.span {PowerSeries.X} : Ideal (PowerSeries ℂ))
      (PowerSeries ℂ × PowerSeries ℂ) := isAdicComplete_prod _
  isAdicComplete_of_linearEquiv _ p2LinearEquiv

/-- Even-indexed part of a Laurent series. -/
noncomputable def evenPart (g : LaurentSeries ℂ) : LaurentSeries ℂ :=
  HahnSeries.ofSuppBddBelow (fun k : ℤ => g.coeff (2 * k))
    (HahnSeries.forallLTEqZero_supp_BddBelow _ (g.order / 2 - 1) fun m hm => by
      apply HahnSeries.coeff_eq_zero_of_lt_order
      omega)

/-- Odd-indexed part of a Laurent series. -/
noncomputable def oddPart (g : LaurentSeries ℂ) : LaurentSeries ℂ :=
  HahnSeries.ofSuppBddBelow (fun k : ℤ => g.coeff (2 * k + 1))
    (HahnSeries.forallLTEqZero_supp_BddBelow _ (g.order / 2 - 1) fun m hm => by
      apply HahnSeries.coeff_eq_zero_of_lt_order
      omega)

lemma laurent_even_odd_decomp (g : LaurentSeries ℂ) :
    g = laurentBaseChange ℂ ℂ 2 (by norm_num) (evenPart g) +
      HahnSeries.single (1 : ℤ) (1 : ℂ) * laurentBaseChange ℂ ℂ 2 (by norm_num) (oddPart g) := by
  ext m
  rw [HahnSeries.coeff_add, HahnSeries.coeff_single_mul, one_mul,
    laurentBaseChange_two_coeff, laurentBaseChange_two_coeff]
  rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hodd : ¬ Even (k + k - 1) := by rintro ⟨j, hj⟩; omega
    rw [if_pos ⟨k, rfl⟩, if_neg hodd, add_zero]
    simp only [evenPart, HahnSeries.coeff_ofSuppBddBelow]
    congr 1
    omega
  · have hnot : ¬ Even (2 * k + 1) := by rintro ⟨j, hj⟩; omega
    have heven : Even (2 * k + 1 - 1) := ⟨k, by omega⟩
    rw [if_neg hnot, if_pos heven, zero_add]
    simp only [oddPart, HahnSeries.coeff_ofSuppBddBelow]
    congr 1
    omega

/-- Explicit `LaurentSeries ℂ`-linear equivalence `L2 ≃ₗ[LaurentSeries ℂ] LaurentSeries ℂ × LaurentSeries ℂ`. -/
noncomputable def l2LinearEquiv : L2 ≃ₗ[LaurentSeries ℂ] LaurentSeries ℂ × LaurentSeries ℂ where
  toFun g := (evenPart g, oddPart g)
  invFun p :=
    laurentBaseChange ℂ ℂ 2 (by norm_num) p.1 +
      HahnSeries.single (1 : ℤ) (1 : ℂ) * laurentBaseChange ℂ ℂ 2 (by norm_num) p.2
  left_inv g := (laurent_even_odd_decomp g).symm
  right_inv p := by
    ext k
    · change (laurentBaseChange ℂ ℂ 2 (by norm_num) p.1 +
        HahnSeries.single (1 : ℤ) (1 : ℂ) * laurentBaseChange ℂ ℂ 2 (by norm_num) p.2).coeff (2 * k) =
        p.1.coeff k
      rw [HahnSeries.coeff_add, HahnSeries.coeff_single_mul, one_mul,
        laurentBaseChange_two_coeff, laurentBaseChange_two_coeff]
      have h1 : Even (2 * k) := ⟨k, by omega⟩
      have h2 : ¬ Even (2 * k - 1) := by rintro ⟨j, hj⟩; omega
      rw [if_pos h1, if_neg h2, add_zero]
      congr 1
      omega
    · change (laurentBaseChange ℂ ℂ 2 (by norm_num) p.1 +
        HahnSeries.single (1 : ℤ) (1 : ℂ) * laurentBaseChange ℂ ℂ 2 (by norm_num) p.2).coeff (2 * k + 1) =
        p.2.coeff k
      rw [HahnSeries.coeff_add, HahnSeries.coeff_single_mul, one_mul,
        laurentBaseChange_two_coeff, laurentBaseChange_two_coeff]
      have h1 : ¬ Even (2 * k + 1) := by rintro ⟨j, hj⟩; omega
      have h2 : Even (2 * k + 1 - 1) := ⟨k, by omega⟩
      rw [if_neg h1, if_pos h2, zero_add]
      congr 1
      omega
  map_add' g₁ g₂ := by
    let g₁' : LaurentSeries ℂ := g₁
    let g₂' : LaurentSeries ℂ := g₂
    ext k
    · exact HahnSeries.coeff_add (x := g₁') (y := g₂') (a := 2 * k)
    · exact HahnSeries.coeff_add (x := g₁') (y := g₂') (a := 2 * k + 1)
  map_smul' f g := by
    let g' : LaurentSeries ℂ := g
    have hmul : laurentBaseChange ℂ ℂ 2 (by norm_num) f * g' =
        laurentBaseChange ℂ ℂ 2 (by norm_num) (f * evenPart g') +
          HahnSeries.single (1 : ℤ) (1 : ℂ) * laurentBaseChange ℂ ℂ 2 (by norm_num) (f * oddPart g') := by
      conv_lhs => rw [laurent_even_odd_decomp g']
      rw [mul_add, ← map_mul, ← mul_assoc, mul_comm (laurentBaseChange ℂ ℂ 2 (by norm_num) f),
        mul_assoc, ← map_mul]
    ext k
    · change (laurentBaseChange ℂ ℂ 2 (by norm_num) f * g').coeff (2 * k) =
        (f * evenPart g').coeff k
      rw [hmul, HahnSeries.coeff_add, HahnSeries.coeff_single_mul, one_mul,
        laurentBaseChange_two_coeff, laurentBaseChange_two_coeff]
      have h1 : Even (2 * k) := ⟨k, by omega⟩
      have h2 : ¬ Even (2 * k - 1) := by rintro ⟨j, hj⟩; omega
      rw [if_pos h1, if_neg h2, add_zero]
      congr 1
      omega
    · change (laurentBaseChange ℂ ℂ 2 (by norm_num) f * g').coeff (2 * k + 1) =
        (f * oddPart g').coeff k
      rw [hmul, HahnSeries.coeff_add, HahnSeries.coeff_single_mul, one_mul,
        laurentBaseChange_two_coeff, laurentBaseChange_two_coeff]
      have h1 : ¬ Even (2 * k + 1) := by rintro ⟨j, hj⟩; omega
      have h2 : Even (2 * k + 1 - 1) := ⟨k, by omega⟩
      rw [if_neg h1, if_pos h2, zero_add]
      congr 1
      omega

instance : Module.Finite (LaurentSeries ℂ) L2 :=
  Module.Finite.equiv l2LinearEquiv.symm

instance : Algebra.Etale (LaurentSeries ℂ) L2 := by
  have : CharZero (LaurentSeries ℂ) := by
    refine ⟨fun a b h => ?_⟩
    have h0 := congrArg (fun x : LaurentSeries ℂ => x.coeff 0) h
    have ha : ((a : LaurentSeries ℂ)).coeff 0 = (a : ℂ) := by
      rw [← map_natCast (HahnSeries.C (Γ := ℤ) (R := ℂ)), HahnSeries.C_apply,
        HahnSeries.coeff_single_same]
    have hb : ((b : LaurentSeries ℂ)).coeff 0 = (b : ℂ) := by
      rw [← map_natCast (HahnSeries.C (Γ := ℤ) (R := ℂ)), HahnSeries.C_apply,
        HahnSeries.coeff_single_same]
    rw [ha, hb] at h0
    exact Nat.cast_injective h0
  have : Algebra.IsIntegral (LaurentSeries ℂ) L2 := Algebra.IsIntegral.of_finite _ _
  have : Algebra.IsSeparable (LaurentSeries ℂ) L2 :=
    Algebra.IsSeparable.of_integral (LaurentSeries ℂ) L2
  have : Algebra.FormallyEtale (LaurentSeries ℂ) L2 :=
    Algebra.FormallyEtale.of_isSeparable (LaurentSeries ℂ) L2
  have : Algebra.FinitePresentation (LaurentSeries ℂ) L2 :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact {}

abbrev R0 : Type := PowerSeries ℂ × P2
abbrev R : Type := LaurentSeries ℂ × L2

noncomputable instance : Algebra R0 R :=
  (RingHom.prodMap (algebraMap (PowerSeries ℂ) (LaurentSeries ℂ))
    (algebraMap P2 L2)).toAlgebra

instance : IsScalarTower (PowerSeries ℂ) R0 R :=
  ⟨fun f g r => Prod.ext (smul_assoc f g.1 r.1) (smul_assoc f g.2 r.2)⟩

instance : IsScalarTower (PowerSeries ℂ) (LaurentSeries ℂ) R :=
  ⟨fun f g r => Prod.ext (smul_assoc f g r.1) (smul_assoc f g r.2)⟩

lemma isAdicComplete_R0 :
    IsAdicComplete (Ideal.span {algebraMap (PowerSeries ℂ) R0 PowerSeries.X}) R0 := by
  have h1 : IsAdicComplete (Ideal.span {PowerSeries.X} : Ideal (PowerSeries ℂ)) R0 :=
    isAdicComplete_prod _
  rw [← Set.image_singleton, ← Ideal.map_span (algebraMap (PowerSeries ℂ) R0) {PowerSeries.X}]
  exact (IsAdicComplete.map_algebraMap_iff _ _).mpr h1

lemma isLocalization_R0_R :
    IsLocalization.Away (algebraMap (PowerSeries ℂ) R0 PowerSeries.X) R := by
  have hpow1 : ∀ (p : R) (m : ℕ), (p ^ m).1 = p.1 ^ m := fun p m => by
    induction m with
    | zero => rfl
    | succ m ih => simp [pow_succ, ih]
  have hpow2 : ∀ (p : R) (m : ℕ), (p ^ m).2 = p.2 ^ m := fun p m => by
    induction m with
    | zero => rfl
    | succ m ih => simp [pow_succ, ih]
  refine { map_units := ?_, surj := ?_, exists_of_eq := ?_ }
  · rintro ⟨_, n, rfl⟩
    let u2 : L2 := HahnSeries.single ((2 * n : ℕ) : ℤ) (1 : ℂ)
    let v2 : L2 := HahnSeries.single (-((2 * n : ℕ) : ℤ)) (1 : ℂ)
    refine ⟨⟨(HahnSeries.single (n : ℤ) 1, u2), (HahnSeries.single (-(n : ℤ)) 1, v2), ?_, ?_⟩, ?_⟩
    · apply Prod.ext
      · simp
      · change HahnSeries.single ((2 * n : ℕ) : ℤ) (1 : ℂ) *
          HahnSeries.single (-((2 * n : ℕ) : ℤ)) (1 : ℂ) = 1
        simp
    · apply Prod.ext
      · simp
      · change HahnSeries.single (-((2 * n : ℕ) : ℤ)) (1 : ℂ) *
          HahnSeries.single ((2 * n : ℕ) : ℤ) (1 : ℂ) = 1
        simp
    · show ((HahnSeries.single (n : ℤ) 1, u2) : R) =
        algebraMap R0 R ((algebraMap (PowerSeries ℂ) R0 PowerSeries.X) ^ n)
      rw [map_pow]
      apply Prod.ext
      · rw [hpow1]
        change HahnSeries.single (n : ℤ) 1 = (HahnSeries.ofPowerSeries ℤ ℂ PowerSeries.X) ^ n
        rw [← map_pow, HahnSeries.ofPowerSeries_X_pow]
      · rw [hpow2]
        change HahnSeries.single ((2 * n : ℕ) : ℤ) 1 =
          (HahnSeries.ofPowerSeries ℤ ℂ (psSqHom PowerSeries.X)) ^ n
        rw [psSqHom_X, ← map_pow, ← pow_mul, HahnSeries.ofPowerSeries_X_pow]
  · rintro ⟨z₁, z₂⟩
    let z₂' : LaurentSeries ℂ := z₂
    let k : ℕ := max z₁.order.natAbs z₂'.order.natAbs
    have hk₁ : 0 ≤ z₁.order + k := by
      have : z₁.order.natAbs ≤ k := le_max_left _ _
      omega
    have hk₂ : 0 ≤ z₂'.order + (2 * k : ℕ) := by
      have : z₂'.order.natAbs ≤ k := le_max_right _ _
      omega
    let a₁ : PowerSeries ℂ :=
      PowerSeries.X ^ (z₁.order + k).toNat * LaurentSeries.powerSeriesPart z₁
    let a₂ : PowerSeries ℂ :=
      PowerSeries.X ^ (z₂'.order + (2 * k : ℕ)).toNat * LaurentSeries.powerSeriesPart z₂'
    refine ⟨((a₁, a₂), ⟨(algebraMap (PowerSeries ℂ) R0 PowerSeries.X) ^ k, k, rfl⟩), ?_⟩
    dsimp only
    rw [map_pow]
    apply Prod.ext
    · rw [Prod.fst_mul, hpow1]
      change z₁ * (HahnSeries.ofPowerSeries ℤ ℂ PowerSeries.X) ^ k =
        HahnSeries.ofPowerSeries ℤ ℂ a₁
      rw [← map_pow, HahnSeries.ofPowerSeries_X_pow]
      simp only [a₁, map_mul, HahnSeries.ofPowerSeries_X_pow,
        LaurentSeries.ofPowerSeries_powerSeriesPart]
      conv_lhs => rw [← LaurentSeries.single_order_mul_powerSeriesPart z₁]
      rw [mul_comm (HahnSeries.single z₁.order 1), mul_assoc, HahnSeries.single_mul_single,
        mul_one, mul_comm (LaurentSeries.powerSeriesPart z₁ : LaurentSeries ℂ),
        Int.toNat_of_nonneg hk₁, LaurentSeries.ofPowerSeries_powerSeriesPart]
    · rw [Prod.snd_mul, hpow2]
      change z₂' * (HahnSeries.ofPowerSeries ℤ ℂ (psSqHom PowerSeries.X)) ^ k =
        HahnSeries.ofPowerSeries ℤ ℂ a₂
      rw [psSqHom_X, ← map_pow, ← pow_mul, HahnSeries.ofPowerSeries_X_pow]
      simp only [a₂, map_mul, HahnSeries.ofPowerSeries_X_pow,
        LaurentSeries.ofPowerSeries_powerSeriesPart]
      conv_lhs => rw [← LaurentSeries.single_order_mul_powerSeriesPart z₂']
      rw [mul_comm (HahnSeries.single z₂'.order 1), mul_assoc,
        HahnSeries.single_mul_single, mul_one,
        mul_comm (LaurentSeries.powerSeriesPart z₂' : LaurentSeries ℂ),
        Int.toNat_of_nonneg hk₂, LaurentSeries.ofPowerSeries_powerSeriesPart]
  · intro x y hxy
    have h1 : x.1 = y.1 := HahnSeries.ofPowerSeries_injective (congrArg Prod.fst hxy)
    have h2 : x.2 = y.2 := HahnSeries.ofPowerSeries_injective (congrArg Prod.snd hxy)
    have : x = y := Prod.ext h1 h2
    subst this
    exact ⟨1, rfl⟩

def RFiber : Bool → Type
  | false => LaurentSeries ℂ
  | true => L2

noncomputable instance : ∀ b, CommRing (RFiber b)
  | false => inferInstanceAs (CommRing (LaurentSeries ℂ))
  | true => inferInstanceAs (CommRing L2)

noncomputable instance : ∀ b, Algebra (LaurentSeries ℂ) (RFiber b)
  | false => inferInstanceAs (Algebra (LaurentSeries ℂ) (LaurentSeries ℂ))
  | true => inferInstanceAs (Algebra (LaurentSeries ℂ) L2)

instance : ∀ b, Algebra.Etale (LaurentSeries ℂ) (RFiber b)
  | false => inferInstanceAs (Algebra.Etale (LaurentSeries ℂ) (LaurentSeries ℂ))
  | true => inferInstanceAs (Algebra.Etale (LaurentSeries ℂ) L2)

lemma etale_R : Algebra.Etale (LaurentSeries ℂ) R := by
  let e : (∀ b, RFiber b) ≃ₐ[LaurentSeries ℂ] R :=
    { toFun := fun f => (f false, f true)
      invFun := fun p b => match b with | false => p.1 | true => p.2
      left_inv := fun f => by ext b; cases b <;> rfl
      right_inv := fun p => by ext <;> rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => Prod.ext rfl rfl }
  exact Algebra.Etale.of_equiv e

lemma order_mul_self_of_isReduced {B : Type} [CommRing B] [IsReduced (LaurentSeries B)]
    {f : LaurentSeries B} (hf : f ≠ 0) : (f * f).order = f.order + f.order := by
  apply HahnSeries.order_mul_of_ne_zero
  intro hzero
  have hC : (HahnSeries.C f.leadingCoeff : LaurentSeries B) *
      HahnSeries.C f.leadingCoeff = 0 := by
    rw [← map_mul, hzero, map_zero]
  have hnil : IsNilpotent (HahnSeries.C f.leadingCoeff : LaurentSeries B) :=
    ⟨2, by simpa [sq] using hC⟩
  have hC0 : (HahnSeries.C f.leadingCoeff : LaurentSeries B) = 0 :=
    IsReduced.eq_zero _ hnil
  have hlc0 : f.leadingCoeff = 0 := by
    have := congrArg (fun x : LaurentSeries B => x.coeff 0) hC0
    simpa using this
  exact (HahnSeries.leadingCoeff_ne_zero.mpr hf) hlc0

lemma no_iso_laurentBaseChange (n : ℕ) (hn : 0 < n) (B : Type) [CommRing B] [Algebra ℂ B]
    (φ : letI : Algebra (LaurentSeries ℂ) (LaurentSeries B) :=
      (laurentBaseChange ℂ B n hn).toAlgebra
      R ≃ₐ[LaurentSeries ℂ] LaurentSeries B) : False := by
  let : Algebra (LaurentSeries ℂ) (LaurentSeries B) := (laurentBaseChange ℂ B n hn).toAlgebra
  have hsingle : algebraMap (LaurentSeries ℂ) (LaurentSeries B) (HahnSeries.single (1 : ℤ) (1 : ℂ)) =
      HahnSeries.single (n : ℤ) (1 : B) := by
    change HahnSeries.embDomainRingHom (R := B) (AddMonoidHom.mulLeft (n : ℤ)) _ _
      ((HahnSeries.single (1 : ℤ) (1 : ℂ)).map (algebraMap ℂ B).toMonoidWithZeroHom) = _
    have hmap : (HahnSeries.single (1 : ℤ) (1 : ℂ)).map (algebraMap ℂ B).toMonoidWithZeroHom =
        HahnSeries.single (1 : ℤ) (1 : B) := by
      ext k
      simp only [HahnSeries.map_coeff, HahnSeries.coeff_single]
      split_ifs <;> simp
    rw [hmap]
    change HahnSeries.embDomain _ (HahnSeries.single (1 : ℤ) (1 : B)) = _
    rw [HahnSeries.embDomain_single]
    simp
  have : IsReduced R := by
    refine ⟨fun x hx => ?_⟩
    rcases hx with ⟨k, hk⟩
    exact Prod.ext
      (eq_zero_of_pow_eq_zero (congrArg Prod.fst hk))
      (eq_zero_of_pow_eq_zero (congrArg Prod.snd hk))
  have : IsReduced (LaurentSeries B) := by
    refine ⟨fun x hx => ?_⟩
    rcases hx with ⟨k, hk⟩
    have h1 : (φ.symm x) ^ k = 0 := by rw [← map_pow, hk, map_zero]
    have h2 : φ.symm x = 0 := IsReduced.eq_zero _ ⟨k, h1⟩
    simpa using congrArg φ h2
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · -- Case 1: n = k + k is even
    let v : LaurentSeries B := HahnSeries.single (k : ℤ) (1 : B)
    have hv : v * v = HahnSeries.single (n : ℤ) (1 : B) := by
      have hkn : (k : ℤ) + (k : ℤ) = (n : ℤ) := by
        rw [hk]
        push_cast
        rfl
      simp only [v, HahnSeries.single_mul_single, mul_one, hkn]
    let u : LaurentSeries ℂ := (φ.symm v).1
    have hu : u * u = HahnSeries.single (1 : ℤ) (1 : ℂ) := by
      have h1 : φ.symm (v * v) =
          algebraMap (LaurentSeries ℂ) R (HahnSeries.single (1 : ℤ) (1 : ℂ)) := by
        rw [hv, ← hsingle, AlgEquiv.commutes]
      have h2 := congrArg Prod.fst h1
      simpa [u] using h2
    have hu0 : u ≠ 0 := by
      intro hu0
      rw [hu0, zero_mul] at hu
      exact HahnSeries.single_ne_zero one_ne_zero hu.symm
    have hord : (u * u).order = u.order + u.order := HahnSeries.order_mul hu0 hu0
    rw [hu, HahnSeries.order_single (one_ne_zero)] at hord
    omega
  · -- Case 2: n = 2 * k + 1 is odd
    let e₀ : R := (0, (1 : L2))
    let t₀ : R := (0, (HahnSeries.single (1 : ℤ) (1 : ℂ) : L2))
    have he₀ : e₀ ≠ 0 := by
      intro h
      have := congrArg Prod.snd h
      exact one_ne_zero this
    have he₀_sq : e₀ * e₀ = e₀ := by
      ext <;> simp [e₀]
    have ht₀_sq : t₀ * t₀ =
        e₀ * algebraMap (LaurentSeries ℂ) R (HahnSeries.single (1 : ℤ) (1 : ℂ)) := by
      apply Prod.ext
      · simp [t₀, e₀]
      · change HahnSeries.single (1 : ℤ) (1 : ℂ) * HahnSeries.single (1 : ℤ) (1 : ℂ) =
          1 * laurentBaseChange ℂ ℂ 2 (by norm_num) (HahnSeries.single (1 : ℤ) (1 : ℂ))
        rw [HahnSeries.single_mul_single, one_mul, one_mul]
        ext m
        rw [laurentBaseChange_two_coeff, HahnSeries.coeff_single, HahnSeries.coeff_single]
        have h11 : (1 : ℤ) + 1 = 2 := by norm_num
        rw [h11]
        by_cases hm : m = 2
        · subst hm; simp
        · rw [if_neg hm]
          split_ifs with he hdiv
          · rcases he with ⟨j, rfl⟩
            omega
          · rfl
          · rfl
    let e : LaurentSeries B := φ e₀
    let t : LaurentSeries B := φ t₀
    have he0 : e ≠ 0 := by
      intro h
      exact he₀ (φ.injective (by simpa [e] using h))
    have he_sq : e * e = e := by
      simp only [e, ← map_mul, he₀_sq]
    have he_ord : e.order = 0 := by
      have h := order_mul_self_of_isReduced he0
      rw [he_sq] at h
      omega
    have ht_sq : t * t = HahnSeries.single (n : ℤ) (1 : B) * e := by
      have h := congrArg φ ht₀_sq
      simp only [map_mul, AlgEquiv.commutes, hsingle] at h
      rw [mul_comm (φ e₀)] at h
      exact h
    have hte_ne : HahnSeries.single (n : ℤ) (1 : B) * e ≠ 0 := by
      intro h
      have hmul := congrArg (fun x => HahnSeries.single (-(n : ℤ)) (1 : B) * x) h
      simp only [← mul_assoc, HahnSeries.single_mul_single, neg_add_cancel, mul_one,
        HahnSeries.single_zero_one, one_mul, mul_zero] at hmul
      exact he0 hmul
    have ht0 : t ≠ 0 := by
      rintro h
      rw [h, zero_mul] at ht_sq
      exact hte_ne ht_sq.symm
    have hord1 : (t * t).order = t.order + t.order := order_mul_self_of_isReduced ht0
    have hord2 : (HahnSeries.single (n : ℤ) (1 : B) * e).order = (n : ℤ) + e.order :=
      HahnSeries.order_single_mul_of_isRegular isRegular_one he0
    rw [ht_sq, hord2, he_ord, add_zero] at hord1
    omega

end OMA.P_mo_292227

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_292227.main) := by
  intro h
  obtain ⟨n, hn, B, hRingB, hAlgB, _, ⟨φ⟩⟩ :=
    h ℂ OMA.P_mo_292227.R0 OMA.P_mo_292227.R
      inferInstance
      OMA.P_mo_292227.isAdicComplete_R0
      OMA.P_mo_292227.isLocalization_R0_R
      inferInstance
      inferInstance
      OMA.P_mo_292227.etale_R
  exact OMA.P_mo_292227.no_iso_laurentBaseChange n hn B φ
