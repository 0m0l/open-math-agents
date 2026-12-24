import OMAStatements.S_mo_262804
import Mathlib

namespace OMA.W2659
open OMA.S_mo_262804

theorem mem_inertia {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (𝔓 : Ideal S)
    (σ : decompGroup R S 𝔓) : σ ∈ inertiaGroup R S 𝔓 ↔ ∀ s : S, σ.1 s - s ∈ 𝔓 := Iff.rfl

theorem red_apply {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (𝔓 : Ideal S)
    (σ : decompGroup R S 𝔓) (s : S) :
    redHom (R := R) 𝔓 σ (Ideal.Quotient.mk 𝔓 s) = Ideal.Quotient.mk 𝔓 (σ.1 s) := rfl

theorem q1 (R S : Type) [CommRing R] [CommRing S] [Algebra R S] (𝔓 : Ideal S) :
    (redHom (R := R) 𝔓).ker = inertiaGroup R S 𝔓 := by
  ext σ
  rw [MonoidHom.mem_ker, mem_inertia]
  constructor
  · intro h s
    have h2 : redHom (R := R) 𝔓 σ (Ideal.Quotient.mk 𝔓 s) = Ideal.Quotient.mk 𝔓 s := by
      rw [h]; rfl
    rw [red_apply] at h2
    exact Ideal.Quotient.eq.mp h2
  · intro h
    ext x
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
    show redHom (R := R) 𝔓 σ (Ideal.Quotient.mk 𝔓 s) = Ideal.Quotient.mk 𝔓 s
    rw [red_apply]
    exact Ideal.Quotient.eq.mpr (h s)

theorem q2 (R S : Type) [CommRing R] [CommRing S] [Algebra R S] (𝔓 : Ideal S)
      (roots : Finset S)
      (hstab : ∀ σ : decompGroup R S 𝔓, ∀ α ∈ roots, σ.1 α ∈ roots)
      (hf : ∀ σ : decompGroup R S 𝔓, (∀ α ∈ roots, σ.1 α = α) → σ = 1)
      (hinj : Set.InjOn (Ideal.Quotient.mk 𝔓) (roots : Set S)) :
      (∀ σ ∈ inertiaGroup R S 𝔓, σ = 1) ∧
      Function.Injective (redHom (R := R) 𝔓) ∧
      (∀ σ : decompGroup R S 𝔓, ∀ α : S,
        Ideal.Quotient.mk 𝔓 (σ.1 α) = redHom (R := R) 𝔓 σ (Ideal.Quotient.mk 𝔓 α)) := by
  have h1 : ∀ σ ∈ inertiaGroup R S 𝔓, σ = 1 := by
    intro σ hσ
    apply hf
    intro α hα
    exact hinj (hstab σ α hα) hα (Ideal.Quotient.eq.mpr (hσ α))
  refine ⟨h1, ?_, fun σ α => rfl⟩
  rw [injective_iff_map_eq_one]
  intro σ h
  apply h1
  rw [← q1]
  exact h

theorem per {G α : Type} [Group G] [MulAction G α] (τ : G)
    (hgen : ∀ g : G, ∃ k : ℤ, τ ^ k = g) (B : Finset α)
    (hstab : ∀ g : G, ∀ x ∈ B, g • x ∈ B)
    (htr : ∀ x ∈ B, ∀ y ∈ B, ∃ g : G, g • x = y) (x : α) (hx : x ∈ B) :
    MulAction.period τ x = B.card := by
  classical
  have hpos : 0 < MulAction.period τ x := by
    obtain ⟨s, t, hne, hst⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun t : ℕ => (⟨τ ^ t • x, hstab _ x hx⟩ : {y // y ∈ B}))
    have hst' : τ ^ s • x = τ ^ t • x := congrArg Subtype.val hst
    have aux : ∀ s t : ℕ, s < t → τ ^ s • x = τ ^ t • x → 0 < MulAction.period τ x := by
      intro s t hlt h
      apply MulAction.period_pos_of_fixed (n := t - s) (by omega)
      have : t = s + (t - s) := by omega
      rw [this, pow_add, mul_smul] at h
      exact (smul_left_cancel _ h).symm
    rcases lt_or_gt_of_ne hne with h | h
    · exact aux s t h hst'
    · exact aux t s h hst'.symm
  have hposZ : (0 : ℤ) < (MulAction.period τ x : ℤ) := by exact_mod_cast hpos
  have himg : B = (Finset.range (MulAction.period τ x)).image (fun t => τ ^ t • x) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · intro hy
      obtain ⟨g, rfl⟩ := htr x hx y hy
      obtain ⟨k, rfl⟩ := hgen g
      have h1 := Int.emod_lt_of_pos k hposZ
      have h2 := Int.emod_nonneg k hposZ.ne'
      refine ⟨(k % (MulAction.period τ x : ℤ)).toNat, by omega, ?_⟩
      rw [← zpow_natCast, Int.toNat_of_nonneg h2, MulAction.zpow_mod_period_smul]
    · rintro ⟨t, _, rfl⟩
      exact hstab _ x hx
  have hinj : Set.InjOn (fun t => τ ^ t • x) (Finset.range (MulAction.period τ x) : Set ℕ) := by
    intro s hs t ht hst
    simp only [Finset.coe_range, Set.mem_Iio] at hs ht
    by_contra hne
    have aux : ∀ s t : ℕ, s < t → t < MulAction.period τ x → τ ^ s • x = τ ^ t • x → False := by
      intro s t hlt ht h
      have : t = s + (t - s) := by omega
      rw [this, pow_add, mul_smul] at h
      have h' := (smul_left_cancel _ h).symm
      rw [MulAction.pow_smul_eq_iff_period_dvd] at h'
      have := Nat.le_of_dvd (by omega) h'
      omega
    rcases lt_or_gt_of_ne hne with h | h
    · exact aux s t h ht hst
    · exact aux t s h hs hst.symm
  have hc := Finset.card_image_of_injOn hinj
  rw [← himg, Finset.card_range] at hc
  exact hc.symm

theorem cyc {G α : Type} [Group G] [MulAction G α] (τ : G)
    (hgen : ∀ g : G, ∃ k : ℤ, τ ^ k = g) (B : Finset α)
    (hstab : ∀ g : G, ∀ x ∈ B, g • x ∈ B)
    (htr : ∀ x ∈ B, ∀ y ∈ B, ∃ g : G, g • x = y) : IsSingleCycle B.card τ B := by
  have hp := per τ hgen B hstab htr
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro x hx
    rw [← hp x hx]
    exact MulAction.pow_period_smul τ x
  · intro x hx t ht0 ht h
    rw [MulAction.pow_smul_eq_iff_period_dvd, hp x hx] at h
    have := Nat.le_of_dvd ht0 h
    omega
  · intro x hx y hy
    obtain ⟨g, rfl⟩ := htr x hx y hy
    obtain ⟨k, rfl⟩ := hgen g
    have hpos : 0 < B.card := Finset.card_pos.mpr ⟨x, hx⟩
    have hposZ : (0 : ℤ) < (B.card : ℤ) := by exact_mod_cast hpos
    have h1 := Int.emod_lt_of_pos k hposZ
    have h2 := Int.emod_nonneg k hposZ.ne'
    refine ⟨(k % (B.card : ℤ)).toNat, by omega, ?_⟩
    rw [← zpow_natCast, Int.toNat_of_nonneg h2, ← hp x hx, MulAction.zpow_mod_period_smul]

theorem q5 (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
      (𝔓 : Ideal S) [𝔓.IsMaximal] [Finite (inertiaGroup R S 𝔓)]
      (χ : inertiaGroup R S 𝔓 →* (S ⧸ 𝔓)ˣ) (hχ : Function.Injective χ) :
      IsCyclic (inertiaGroup R S 𝔓) :=
  isCyclic_of_subgroup_isDomain ((Units.coeHom (S ⧸ 𝔓)).comp χ)
    (by intro x y h; exact hχ (Units.ext h))

theorem q6 (I α : Type) [Group I] [Finite I] [MulAction I α] (τ : I)
      (hgen : ∀ g : I, ∃ k : ℤ, τ ^ k = g)
      (m : ℕ) (d e : Fin m → ℕ) (B : (i : Fin m) → Fin (d i) → Finset α)
      (hd : ∀ i, 1 ≤ d i) (he : ∀ i, 1 ≤ e i) (hc : ∀ i j, (B i j).card = e i)
      (hstab : ∀ i j, ∀ g : I, ∀ x ∈ B i j, g • x ∈ B i j)
      (htr : ∀ i j, ∀ x ∈ B i j, ∀ y ∈ B i j, ∃ g : I, g • x = y)
      (hf : ∀ g : I, (∀ i j, ∀ x ∈ B i j, g • x = x) → g = 1) :
      (∀ i j, IsSingleCycle (e i) τ (B i j)) ∧ Nat.card I = Finset.univ.lcm e := by
  have hp : ∀ i j, ∀ x ∈ B i j, MulAction.period τ x = e i := fun i j x hx => by
    rw [← hc i j]; exact per τ hgen (B i j) (fun g => hstab i j g) (htr i j) x hx
  refine ⟨fun i j => by
    rw [← hc i j]; exact cyc τ hgen (B i j) (fun g => hstab i j g) (htr i j), ?_⟩
  have hcard : orderOf τ = Nat.card I :=
    orderOf_eq_card_of_forall_mem_zpowers (fun g => Subgroup.mem_zpowers_iff.mpr (hgen g))
  rw [← hcard]
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    apply hf
    intro i j x hx
    rw [MulAction.pow_smul_eq_iff_period_dvd, hp i j x hx]
    exact Finset.dvd_lcm (Finset.mem_univ i)
  · apply Finset.lcm_dvd
    intro i _
    have hne : (B i ⟨0, hd i⟩).Nonempty := Finset.card_pos.mp (by rw [hc]; exact he i)
    obtain ⟨x, hx⟩ := hne
    rw [← hp i _ x hx, ← MulAction.pow_smul_eq_iff_period_dvd, pow_orderOf_eq_one, one_smul]

open Polynomial in
theorem q7 (k : Type) [Field k] (e : ℕ) (ζ : k) (he : 1 ≤ e) (hζ : ζ ^ e = 1)
    (hprim : ∀ t : ℕ, 0 < t → t < e → ζ ^ t ≠ 1) :
      ∃ (S : Type) (_ : CommRing S) (_ : IsDomain S) (_ : Algebra (Polynomial k) S)
        (𝔓 : Ideal S) (_ : 𝔓.IsMaximal) (roots : Finset S)
        (τ : inertiaGroup (Polynomial k) S 𝔓),
        Ideal.comap (algebraMap (Polynomial k) S) 𝔓 = Ideal.span {Polynomial.X} ∧
        roots.card = e ∧
        (∀ α ∈ roots, Polynomial.aeval α
          (Polynomial.X ^ e - Polynomial.C (Polynomial.X : Polynomial k)) = 0) ∧
        (∀ x ∈ roots, (τ.1.1 ^ e) x = x) ∧
        (∀ x ∈ roots, ∀ t : ℕ, 0 < t → t < e → (τ.1.1 ^ t) x ≠ x) ∧
        (∀ x ∈ roots, ∀ y ∈ roots, ∃ t : ℕ, t < e ∧ (τ.1.1 ^ t) x = y) := by
  classical
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hζ
    exact zero_ne_one hζ
  letI alg : Algebra k[X] k[X] := (compRingHom (X ^ e : k[X])).toAlgebra
  have halg : ∀ p : k[X], algebraMap k[X] k[X] p = p.comp (X ^ e) := fun p => rfl
  have hmem : ∀ p : k[X], p ∈ Ideal.span {(X : k[X])} ↔ p.eval 0 = 0 := by
    intro p
    rw [Ideal.mem_span_singleton, X_dvd_iff, coeff_zero_eq_eval_zero]
  have hmax : (Ideal.span {(X : k[X])}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible irreducible_X
  let re : k[X] ≃+* k[X] :=
    { toFun := fun p => p.comp (C ζ * X)
      invFun := fun p => p.comp (C ζ⁻¹ * X)
      left_inv := fun p => by
        show (p.comp (C ζ * X)).comp (C ζ⁻¹ * X) = p
        rw [comp_assoc]
        simp only [mul_comp, C_comp, X_comp]
        rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hζ0, C_1, one_mul, comp_X]
      right_inv := fun p => by
        show (p.comp (C ζ⁻¹ * X)).comp (C ζ * X) = p
        rw [comp_assoc]
        simp only [mul_comp, C_comp, X_comp]
        rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hζ0, C_1, one_mul, comp_X]
      map_mul' := fun p q => mul_comp p q _
      map_add' := fun p q => add_comp }
  have hre : ∀ p, re p = p.comp (C ζ * X) := fun p => rfl
  let σ : k[X] ≃ₐ[k[X]] k[X] := AlgEquiv.ofRingEquiv (f := re) (fun p => by
    rw [halg, hre, comp_assoc]
    congr 1
    simp only [pow_comp, X_comp, mul_pow, ← C_pow, hζ, C_1, one_mul])
  have hσ : ∀ p, σ p = p.comp (C ζ * X) := fun p => rfl
  have hσD : σ ∈ decompGroup k[X] k[X] (Ideal.span {(X : k[X])}) := by
    intro p
    rw [hmem, hmem, hσ, eval_comp]
    simp
  have hσI : (⟨σ, hσD⟩ : decompGroup k[X] k[X] (Ideal.span {(X : k[X])})) ∈
      inertiaGroup k[X] k[X] (Ideal.span {(X : k[X])}) := by
    intro s
    show σ s - s ∈ _
    rw [hmem, hσ, eval_sub, eval_comp]
    simp
  have hpow : ∀ (t : ℕ) (c : k), (σ ^ t) (C c * X) = C (c * ζ ^ t) * X := by
    intro t
    induction t with
    | zero => intro c; simp
    | succ t ih =>
      intro c
      have h1 : σ (C c * X) = C (c * ζ) * X := by
        rw [hσ]
        simp only [mul_comp, C_comp, X_comp]
        rw [← mul_assoc, ← C_mul]
      rw [pow_succ, AlgEquiv.mul_apply, h1, ih]
      congr 2
      ring
  have hCX : ∀ c c' : k, C c * X = C c' * (X : k[X]) → c = c' := by
    intro c c' h
    have := congrArg (fun p => coeff p 1) h
    simpa using this
  have hmod : ∀ n, ζ ^ (n % e) = ζ ^ n := by
    intro n
    conv_rhs => rw [← Nat.mod_add_div n e, pow_add, pow_mul, hζ, one_pow, mul_one]
  have hinj' : ∀ i j, i < j → j < e → ζ ^ i = ζ ^ j → False := by
    intro i j hij hj h
    have hj' : j = i + (j - i) := by omega
    rw [hj', pow_add] at h
    have h2 := mul_left_cancel₀ (pow_ne_zero i hζ0) ((mul_one _).trans h)
    exact hprim (j - i) (by omega) (by omega) h2.symm
  refine ⟨k[X], inferInstance, inferInstance, alg, Ideal.span {X}, hmax,
    (Finset.range e).image (fun i => C (ζ ^ i) * X), ⟨⟨σ, hσD⟩, hσI⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext p
    rw [Ideal.mem_comap, hmem, hmem, halg, eval_comp]
    simp [zero_pow (by omega : e ≠ 0)]
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj h
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    have h' := hCX _ _ h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hinj' i j hlt hj h'
    · exact hinj' j i hlt hi h'.symm
  · intro α hα
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hα
    rw [map_sub, map_pow, aeval_X, aeval_C, halg, X_comp, mul_pow, ← C_pow, ← pow_mul,
      mul_comm i e, pow_mul, hζ, one_pow, C_1, one_mul, sub_self]
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    show (σ ^ e) (C (ζ ^ i) * X) = _
    rw [hpow, hζ, mul_one]
  · intro x hx t ht0 ht h
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have h' : (σ ^ t) (C (ζ ^ i) * X) = C (ζ ^ i) * X := h
    rw [hpow] at h'
    have h2 := mul_left_cancel₀ (pow_ne_zero i hζ0) ((hCX _ _ h').trans (mul_one _).symm)
    exact hprim t ht0 ht h2
  · intro x hx y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    rw [Finset.mem_range] at hi hj
    refine ⟨(j + e - i) % e, Nat.mod_lt _ (by omega), ?_⟩
    show (σ ^ ((j + e - i) % e)) (C (ζ ^ i) * X) = _
    rw [hpow, hmod, ← pow_add, show i + (j + e - i) = j + e by omega, pow_add, hζ, mul_one]

theorem nsq_aux (n : ℕ) (hn : ∀ r ≤ n, r * r ≠ n) : ¬ IsSquare n := by
  rintro ⟨r, hr⟩
  exact hn r (by nlinarith) hr.symm

theorem noRatSq (n : ℕ) (hn : ¬ IsSquare n) (q : ℚ) (hq : q ^ 2 = n) : False := by
  have h := irrational_sqrt_natCast_iff.mpr hn
  have h2 : (q : ℝ) ^ 2 = n := by exact_mod_cast hq
  have h3 : √(n : ℝ) = |(q : ℝ)| := by
    rw [← h2, Real.sqrt_sq_eq_abs]
  rw [h3, ← Rat.cast_abs] at h
  exact h ⟨_, rfl⟩

theorem exists_moves {E : Type} [Field E] [Algebra ℚ E] [IsGalois ℚ E] [FiniteDimensional ℚ E]
    (n : ℕ) (hn : ¬ IsSquare n) (x : E) (hx : x ^ 2 = n) : ∃ σ : E ≃ₐ[ℚ] E, σ x ≠ x := by
  by_contra h
  simp only [not_exists, not_not] at h
  have hm := (IsGalois.mem_bot_iff_fixed x).mpr h
  rw [IntermediateField.mem_bot] at hm
  obtain ⟨q, rfl⟩ := hm
  apply noRatSq n hn q
  apply (algebraMap ℚ E).injective
  simpa using hx

open Polynomial in
noncomputable abbrev F0 : ℚ[X] := (X ^ 2 - C 2) * (X ^ 2 - C 3)

abbrev NN : Type := F0.SplittingField

theorem galNN : IsGalois ℚ NN := by
  have : Normal ℚ NN := Polynomial.SplittingField.instNormal F0
  exact ⟨⟩

open Polynomial in
theorem exab : ∃ a b : NN, a ^ 2 = 2 ∧ b ^ 2 = 3 := by
  have hspl : Splits (F0.map (algebraMap ℚ NN)) := SplittingField.splits F0
  have hf0 : F0.map (algebraMap ℚ NN) ≠ 0 := by
    rw [Ne, Polynomial.map_eq_zero]
    exact mul_ne_zero (X_pow_sub_C_ne_zero (by norm_num) _) (X_pow_sub_C_ne_zero (by norm_num) _)
  have root : ∀ c : ℚ, (X ^ 2 - C c) ∣ F0 → ∃ x : NN, x ^ 2 = algebraMap ℚ NN c := by
    intro c hc
    have hs : Splits ((X ^ 2 - C c).map (algebraMap ℚ NN)) :=
      hspl.of_dvd hf0 (Polynomial.map_dvd _ hc)
    obtain ⟨x, hx⟩ := hs.exists_eval_eq_zero (by
      rw [degree_map]; rw [degree_X_pow_sub_C (by norm_num)]; norm_num)
    exact ⟨x, by simpa [sub_eq_zero] using hx⟩
  obtain ⟨a, ha⟩ := root 2 (dvd_mul_right _ _)
  obtain ⟨b, hb⟩ := root 3 (dvd_mul_left _ _)
  exact ⟨a, b, by simpa using ha, by simpa using hb⟩

open Polynomial in
theorem fixAB (a b : NN) (ha : a ^ 2 = 2) (hb : b ^ 2 = 3) (φ : NN →+* NN)
    (h1 : φ a = a) (h2 : φ b = b) : ∀ x, φ x = x := by
  have hadj := Polynomial.SplittingField.adjoin_rootSet F0
  have key : φ.toRatAlgHom = AlgHom.id ℚ NN := by
    apply AlgHom.ext_of_adjoin_eq_top hadj
    intro x hx
    rw [mem_rootSet] at hx
    have hx2 := hx.2
    simp only [F0, map_mul, map_sub, map_pow, aeval_X, aeval_C, mul_eq_zero, sub_eq_zero] at hx2
    show φ x = x
    rcases hx2 with h | h
    · have h' : x ^ 2 = a ^ 2 := by rw [h, ha]; simp
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h' with rfl | rfl
      · exact h1
      · rw [map_neg, h1]
    · have h' : x ^ 2 = b ^ 2 := by rw [h, hb]; simp
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h' with rfl | rfl
      · exact h2
      · rw [map_neg, h2]
  intro x
  exact DFunLike.congr_fun key x

theorem existsAB (a b : NN) (ha : a ^ 2 = 2) (hb : b ^ 2 = 3) :
    ∃ A B : NN ≃ₐ[ℚ] NN, A a = -a ∧ A b = b ∧ B a = a ∧ B b = -b := by
  haveI := galNN
  have n2 : ¬ IsSquare 2 := nsq_aux _ (by intro r hr; interval_cases r <;> omega)
  have n3 : ¬ IsSquare 3 := nsq_aux _ (by intro r hr; interval_cases r <;> omega)
  have n6 : ¬ IsSquare 6 := nsq_aux _ (by intro r hr; interval_cases r <;> omega)
  have ga : ∀ g : NN ≃ₐ[ℚ] NN, g a = a ∨ g a = -a := fun g =>
    sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow, ha, map_ofNat])
  have gb : ∀ g : NN ≃ₐ[ℚ] NN, g b = b ∨ g b = -b := fun g =>
    sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow, hb, map_ofNat])
  have hab : (a * b) ^ 2 = ((6 : ℕ) : NN) := by
    rw [mul_pow, ha, hb]; norm_num
  have hab0 : a * b ≠ 0 := by
    intro h0; rw [h0] at hab; norm_num at hab
  obtain ⟨s1, hs1⟩ := exists_moves 2 n2 a (by rw [ha]; norm_num)
  obtain ⟨s2, hs2⟩ := exists_moves 3 n3 b (by rw [hb]; norm_num)
  obtain ⟨s3, hs3⟩ := exists_moves 6 n6 (a * b) hab
  have e1 : s1 a = -a := (ga s1).resolve_left hs1
  have e2 : s2 b = -b := (gb s2).resolve_left hs2
  rcases ga s3 with h3a | h3a <;> rcases gb s3 with h3b | h3b
  · exact absurd (by rw [map_mul, h3a, h3b]) hs3
  · -- s3 = B
    rcases gb s1 with h1b | h1b
    · exact ⟨s1, s3, e1, h1b, h3a, h3b⟩
    · exact ⟨s1 * s3, s3, by rw [AlgEquiv.mul_apply, h3a, e1],
        by rw [AlgEquiv.mul_apply, h3b, map_neg, h1b, neg_neg], h3a, h3b⟩
  · -- s3 = A
    rcases ga s2 with h2a | h2a
    · exact ⟨s3, s2, h3a, h3b, h2a, e2⟩
    · exact ⟨s3, s3 * s2, h3a, h3b, by rw [AlgEquiv.mul_apply, h2a, map_neg, h3a, neg_neg],
        by rw [AlgEquiv.mul_apply, e2, map_neg, h3b]⟩
  · exact absurd (by rw [map_mul, h3a, h3b, neg_mul_neg]) hs3

theorem quart (x y : NN) (hx : x ^ 2 = 2) (hy : y ^ 2 = 3) :
    (x + y) ^ 4 - 10 * (x + y) ^ 2 + 1 = 0 := by
  have h2 : (x + y) ^ 2 = 5 + 2 * x * y := by linear_combination hx + hy
  linear_combination ((x + y) ^ 2 + 2 * x * y - 5) * h2 + 4 * x ^ 2 * hy + 12 * hx

open Polynomial in
theorem q4 : (let 𝔭 : Ideal (Polynomial ℚ) := Ideal.span {Polynomial.X};
      Irreducible (biquadPoly.map (Ideal.Quotient.mk 𝔭)) ∧
      (biquadPoly.map (Ideal.Quotient.mk 𝔭)).natDegree = 4 ∧
      ∃ (S : Type) (_ : CommRing S) (_ : IsDomain S) (_ : Algebra (Polynomial ℚ) S)
        (𝔓 : Ideal S) (_ : 𝔓.IsMaximal) (roots : Finset S),
        Ideal.comap (algebraMap (Polynomial ℚ) S) 𝔓 = 𝔭 ∧
        roots.card = 4 ∧
        (∀ α ∈ roots, Polynomial.aeval α biquadPoly = 0) ∧
        Set.InjOn (Ideal.Quotient.mk 𝔓) (roots : Set S) ∧
        (∀ σ : decompGroup (Polynomial ℚ) S 𝔓, ∀ α ∈ roots, σ.1 α ∈ roots) ∧
        (∀ α ∈ roots, ∀ β ∈ roots,
          ∃ σ : decompGroup (Polynomial ℚ) S 𝔓, σ.1 α = β) ∧
        (∀ σ : decompGroup (Polynomial ℚ) S 𝔓, σ * σ = 1) ∧
        ¬ IsCyclic (decompGroup (Polynomial ℚ) S 𝔓) ∧
        (∀ σ : decompGroup (Polynomial ℚ) S 𝔓,
          ¬ ∃ α ∈ roots, σ.1 (σ.1 α) ≠ α)) := by
  classical
  intro 𝔭
  obtain ⟨a, b, ha, hb⟩ := exab
  obtain ⟨A, B, hAa, hAb, hBa, hBb⟩ := existsAB a b ha hb
  have ha0 : a ≠ 0 := by
    intro h; rw [h] at ha; norm_num at ha
  have hb0 : b ≠ 0 := by
    intro h; rw [h] at hb; norm_num at hb
  have hab1 : a ≠ b := by
    intro h; rw [h, hb] at ha; norm_num at ha
  have hab2 : a ≠ -b := by
    intro h; rw [h, neg_sq, hb] at ha; norm_num at ha
  have d1 : a + b ≠ a + -b := fun h => hb0 (by linear_combination (1 / 2 : NN) * h)
  have d2 : a + b ≠ -a + b := fun h => ha0 (by linear_combination (1 / 2 : NN) * h)
  have d3 : a + b ≠ -a + -b := fun h => hab2 (by linear_combination (1 / 2 : NN) * h)
  have d4 : a + -b ≠ -a + b := fun h => hab1 (by linear_combination (1 / 2 : NN) * h)
  have d5 : a + -b ≠ -a + -b := fun h => ha0 (by linear_combination (1 / 2 : NN) * h)
  have d6 : -a + b ≠ -a + -b := fun h => hb0 (by linear_combination (1 / 2 : NN) * h)
  have hna : -a ≠ a := fun h => ha0 (by linear_combination (-1 / 2 : NN) * h)
  have hnb : -b ≠ b := fun h => hb0 (by linear_combination (-1 / 2 : NN) * h)
  have hma : (-a) ^ 2 = 2 := by rw [neg_sq]; exact ha
  have hmb : (-b) ^ 2 = 3 := by rw [neg_sq]; exact hb
  let roots : Finset NN := {a + b, a + -b, -a + b, -a + -b}
  have hroots : ∀ x, x ∈ roots ↔ x = a + b ∨ x = a + -b ∨ x = -a + b ∨ x = -a + -b := by
    intro x
    simp only [roots, Finset.mem_insert, Finset.mem_singleton]
  have hcard : roots.card = 4 := by
    simp only [roots]
    rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨d1, d2, d3⟩),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨d4, d5⟩),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_singleton]; exact d6), Finset.card_singleton]
  have hrepG : ∀ β ∈ roots, ∃ g : NN ≃ₐ[ℚ] NN, g (a + b) = β := by
    intro β hβ
    rw [hroots] at hβ
    rcases hβ with rfl | rfl | rfl | rfl
    · exact ⟨1, rfl⟩
    · exact ⟨B, by rw [map_add, hBa, hBb]⟩
    · exact ⟨A, by rw [map_add, hAa, hAb]⟩
    · exact ⟨A * B, by rw [AlgEquiv.mul_apply, map_add, hBa, hBb, map_add, map_neg, hAa, hAb]⟩
  -- irreducibility over ℚ
  let q : ℚ[X] := X ^ 4 - C 10 * X ^ 2 + 1
  have hqdeg : q.natDegree = 4 := by
    simp only [q]; compute_degree!
  have hqmonic : q.Monic := by
    simp only [q]; monicity!
  have hint : IsIntegral ℚ (a + b) := Algebra.IsIntegral.isIntegral _
  have hqroot : aeval (a + b) q = 0 := by
    have e : aeval (a + b) q = (a + b) ^ 4 - 10 * (a + b) ^ 2 + 1 := by
      simp [q]
    rw [e]; exact quart a b ha hb
  have hsub : roots.val ⊆ ((minpoly ℚ (a + b)).map (algebraMap ℚ NN)).roots := by
    intro β hβ
    rw [Finset.mem_val] at hβ
    obtain ⟨g, rfl⟩ := hrepG β hβ
    show g (a + b) ∈ (minpoly ℚ (a + b)).aroots NN
    rw [mem_aroots]
    refine ⟨minpoly.ne_zero hint, ?_⟩
    show aeval ((g : NN →ₐ[ℚ] NN) (a + b)) (minpoly ℚ (a + b)) = 0
    rw [aeval_algHom_apply, minpoly.aeval, map_zero]
  have hdegm : 4 ≤ (minpoly ℚ (a + b)).natDegree := by
    have := card_le_degree_of_subset_roots hsub
    rw [hcard, natDegree_map] at this
    exact this
  have hqm : q = minpoly ℚ (a + b) :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hqmonic (minpoly.dvd ℚ _ hqroot)
      (by rw [hqdeg]; exact hdegm)
  have hqirr : Irreducible q := by rw [hqm]; exact minpoly.irreducible hint
  -- transport to the quotient
  have hmem : ∀ p : ℚ[X], p ∈ 𝔭 ↔ p.eval 0 = 0 := by
    intro p
    rw [Ideal.mem_span_singleton, X_dvd_iff, coeff_zero_eq_eval_zero]
  let e0 : (ℚ[X] ⧸ 𝔭) →+* ℚ := Ideal.Quotient.lift 𝔭 (evalRingHom 0) (fun p hp => (hmem p).mp hp)
  let j0 : ℚ →+* (ℚ[X] ⧸ 𝔭) := (Ideal.Quotient.mk 𝔭).comp C
  have he0 : ∀ p : ℚ[X], e0 (Ideal.Quotient.mk 𝔭 p) = p.eval 0 := fun p => rfl
  let re : (ℚ[X] ⧸ 𝔭) ≃+* ℚ :=
    { toFun := e0
      invFun := j0
      left_inv := fun x => by
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
        rw [he0]
        show Ideal.Quotient.mk 𝔭 (C (p.eval 0)) = Ideal.Quotient.mk 𝔭 p
        rw [Ideal.Quotient.eq, hmem]
        simp
      right_inv := fun c => by
        show e0 (Ideal.Quotient.mk 𝔭 (C c)) = c
        rw [he0]; simp
      map_mul' := e0.map_mul
      map_add' := e0.map_add }
  have hmapq : (biquadPoly.map (Ideal.Quotient.mk 𝔭)).map (re : (ℚ[X] ⧸ 𝔭) →+* ℚ) = q := by
    rw [Polynomial.map_map]
    have h10 : ((re : (ℚ[X] ⧸ 𝔭) →+* ℚ).comp (Ideal.Quotient.mk 𝔭)) (10 : ℚ[X]) = 10 :=
      map_ofNat _ 10
    simp only [biquadPoly, q, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_one, h10]
  refine ⟨?_, ?_, ?_⟩
  · have h := (MulEquiv.irreducible_iff (Polynomial.mapEquiv re)
      (x := biquadPoly.map (Ideal.Quotient.mk 𝔭))).mp (by
        show Irreducible ((biquadPoly.map (Ideal.Quotient.mk 𝔭)).map (re : (ℚ[X] ⧸ 𝔭) →+* ℚ))
        rw [hmapq]; exact hqirr)
    exact h
  · rw [← natDegree_map_eq_of_injective (f := (re : (ℚ[X] ⧸ 𝔭) →+* ℚ)) re.injective, hmapq, hqdeg]
  · letI alg : Algebra ℚ[X] NN := ((algebraMap ℚ NN).comp (evalRingHom 0)).toAlgebra
    have halg : ∀ p : ℚ[X], algebraMap ℚ[X] NN p = algebraMap ℚ NN (p.eval 0) := fun p => rfl
    have hD : ∀ (σ : NN ≃ₐ[ℚ[X]] NN), σ ∈ decompGroup ℚ[X] NN ⊥ := by
      intro σ x
      rw [Ideal.mem_bot, Ideal.mem_bot]
      exact (map_eq_zero_iff σ σ.injective).symm
    let conv : (NN ≃ₐ[ℚ] NN) → decompGroup ℚ[X] NN ⊥ := fun g =>
      ⟨AlgEquiv.ofRingEquiv (f := g.toRingEquiv) (fun p => g.commutes (p.eval 0)), hD _⟩
    have hconv : ∀ g x, (conv g).1 x = g x := fun g x => rfl
    have hDa : ∀ σ : decompGroup ℚ[X] NN ⊥, σ.1 a = a ∨ σ.1 a = -a := fun σ =>
      sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow, ha, map_ofNat])
    have hDb : ∀ σ : decompGroup ℚ[X] NN ⊥, σ.1 b = b ∨ σ.1 b = -b := fun σ =>
      sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow, hb, map_ofNat])
    have hinvol : ∀ (σ : decompGroup ℚ[X] NN ⊥) (x : NN), σ.1 (σ.1 x) = x := by
      intro σ
      apply fixAB a b ha hb ((σ.1 : NN →+* NN).comp (σ.1 : NN →+* NN))
      · show σ.1 (σ.1 a) = a
        rcases hDa σ with h | h
        · rw [h, h]
        · rw [h, map_neg, h, neg_neg]
      · show σ.1 (σ.1 b) = b
        rcases hDb σ with h | h
        · rw [h, h]
        · rw [h, map_neg, h, neg_neg]
    have hsq : ∀ σ : decompGroup ℚ[X] NN ⊥, σ * σ = 1 := by
      intro σ
      apply Subtype.ext
      apply AlgEquiv.ext
      intro x
      exact hinvol σ x
    refine ⟨NN, inferInstance, inferInstance, alg, ⊥, Ideal.bot_isMaximal, roots, ?_, hcard,
      ?_, ?_, ?_, ?_, hsq, ?_, fun σ ⟨α, _, h⟩ => h (hinvol σ α)⟩
    · ext p
      rw [Ideal.mem_comap, Ideal.mem_bot, hmem, halg]
      exact map_eq_zero_iff _ (algebraMap ℚ NN).injective
    · have hq : ∀ x y : NN, x ^ 2 = 2 → y ^ 2 = 3 → aeval (x + y) biquadPoly = 0 := by
        intro x y hx hy
        have h10 : algebraMap ℚ[X] NN 10 = 10 := map_ofNat _ 10
        have e : aeval (x + y) biquadPoly = (x + y) ^ 4 - 10 * (x + y) ^ 2 + 1 := by
          simp only [biquadPoly, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, map_one,
            h10]
        rw [e]; exact quart x y hx hy
      intro α hα
      rw [hroots] at hα
      rcases hα with rfl | rfl | rfl | rfl
      · exact hq _ _ ha hb
      · exact hq _ _ ha hmb
      · exact hq _ _ hma hb
      · exact hq _ _ hma hmb
    · intro x _ y _ h
      have h2 := Ideal.Quotient.eq.mp h
      rw [Ideal.mem_bot, sub_eq_zero] at h2
      exact h2
    · intro σ α hα
      rw [hroots] at hα
      rw [hroots]
      rcases hα with rfl | rfl | rfl | rfl <;> rcases hDa σ with h1 | h1 <;>
        rcases hDb σ with h2 | h2 <;> simp [map_add, map_neg, h1, h2]
    · have hrep : ∀ β ∈ roots, ∃ σ : decompGroup ℚ[X] NN ⊥, σ.1 (a + b) = β := by
        intro β hβ
        obtain ⟨g, hg⟩ := hrepG β hβ
        exact ⟨conv g, hg⟩
      intro α hα β hβ
      obtain ⟨s, rfl⟩ := hrep α hα
      obtain ⟨t, rfl⟩ := hrep β hβ
      refine ⟨t * s, ?_⟩
      show t.1 (s.1 (s.1 (a + b))) = _
      rw [hinvol]
    · intro hc
      obtain ⟨g, hg⟩ := hc.exists_generator
      have h12 : ∀ x : decompGroup ℚ[X] NN ⊥, x = 1 ∨ x = g := by
        intro x
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
        rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
        · left
          rw [zpow_mul, zpow_two, hsq, one_zpow]
        · right
          rw [zpow_add, zpow_mul, zpow_two, hsq, one_zpow, one_mul, zpow_one]
      have hA1 : conv A ≠ 1 := fun h => hna (by
        have := congrArg (fun s : decompGroup ℚ[X] NN ⊥ => s.1 a) h
        simpa [hconv, hAa] using this)
      have hB1 : conv B ≠ 1 := fun h => hnb (by
        have := congrArg (fun s : decompGroup ℚ[X] NN ⊥ => s.1 b) h
        simpa [hconv, hBb] using this)
      have hAB : conv A ≠ conv B := fun h => hna (by
        have := congrArg (fun s : decompGroup ℚ[X] NN ⊥ => s.1 a) h
        simpa [hconv, hAa, hBa] using this)
      have e1 := (h12 (conv A)).resolve_left hA1
      have e2 := (h12 (conv B)).resolve_left hB1
      exact hAB (e1.trans e2.symm)

end OMA.W2659

open OMA.S_mo_262804 OMA.W2659 in
theorem OMA.solution : type_of% @OMA.S_mo_262804.main :=
  ⟨q1, q2, fun G α _ _ τ hgen B hstab htr => cyc τ hgen B hstab htr, q4,
    fun R S _ _ _ 𝔓 _ _ χ hχ => q5 R S 𝔓 χ hχ, q6, q7⟩
