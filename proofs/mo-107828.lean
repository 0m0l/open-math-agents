import OMAStatements.S_mo_107828
open OMA.S_mo_107828
open Polynomial

lemma oma_eval {R A B : Type*} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (a : A) (g : R[X]) :
    f (aeval a g) = aeval (f a) g := by
  simp only [aeval_def]
  change f.toRingHom (eval₂ _ a g) = _
  rw [hom_eval₂]
  congr 1
  exact f.comp_algebraMap

lemma oma_root_conj {p : ℕ} (hp : 0 < p) {z : ℂ} (hz : z ^ p = 1) :
    star z = z⁻¹ := by
  have hn : ‖z‖ ^ p = 1 := by rw [← norm_pow, hz, norm_one]
  have hn' : ‖z‖ = 1 := by
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hp.ne').mp (by simpa using hn)
  have he : z * star z = 1 := by
    change z * (starRingEnd ℂ) z = 1
    rw [Complex.mul_conj, ← Complex.sq_norm, hn']
    norm_num
  exact eq_inv_of_mul_eq_one_right he

lemma oma_repr {ζ : ℂ} {p : ℕ} (hζ : IsPrimitiveRoot ζ p) (hp : p ≠ 0)
    (x : K ζ) : ∃ f : ℚ[X], aeval ζ f = (x : ℂ) := by
  letI : NeZero p := ⟨hp⟩
  have hi : IsIntegral ℚ ζ := (hζ.isIntegral (Nat.pos_of_ne_zero hp)).tower_top
  have hx := x.property
  change (x : ℂ) ∈ (K ζ).toSubalgebra at hx
  rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
    (by simpa using hi.isAlgebraic), Algebra.adjoin_singleton_eq_range_aeval] at hx
  exact hx

def oma_gen (ζ : ℂ) : K ζ := ⟨ζ, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton ζ)⟩

lemma oma_top {ζ : ℂ} {p : ℕ} (hζ : IsPrimitiveRoot ζ p) (hp : p ≠ 0) :
    Algebra.adjoin ℚ ({oma_gen ζ} : Set (K ζ)) = ⊤ := by
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  apply top_unique
  intro x _
  obtain ⟨f, hf⟩ := oma_repr hζ hp x
  refine ⟨f, ?_⟩
  apply Subtype.ext
  change (K ζ).val (aeval (oma_gen ζ) f) = _
  exact (oma_eval (K ζ).val (oma_gen ζ) f).trans hf

noncomputable def oma_conj {ζ : ℂ} {p : ℕ} (hp : 0 < p) (hζ : IsPrimitiveRoot ζ p) :
    K ζ →ₐ[ℚ] K ζ := by
  let c : ℂ →ₐ[ℚ] ℂ := (starRingEnd ℂ).toRatAlgHom
  refine (c.comp (K ζ).val).codRestrict (K ζ).toSubalgebra ?_
  intro x
  obtain ⟨f, hf⟩ := oma_repr hζ hp.ne' x
  change c (x : ℂ) ∈ K ζ
  rw [← hf, oma_eval]
  change aeval (star ζ) f ∈ K ζ
  rw [oma_root_conj hp hζ.pow_eq_one]
  change aeval ((K ζ).val (oma_gen ζ)⁻¹) f ∈ K ζ
  rw [← oma_eval]
  exact ((aeval (oma_gen ζ)⁻¹) f).property

lemma oma_comm {p : ℕ} {ζ : ℂ} (hp : 0 < p) (hζ : IsPrimitiveRoot ζ p)
    (σ : K ζ →ₐ[ℚ] ℂ) (x : K ζ) :
    σ (oma_conj hp hζ x) = star (σ x) := by
  let c : ℂ →ₐ[ℚ] ℂ := (starRingEnd ℂ).toRatAlgHom
  change (σ.comp (oma_conj hp hζ)) x = (c.comp σ) x
  congr 1
  apply AlgHom.ext_of_adjoin_eq_top (oma_top hζ hp.ne')
  intro y hy
  rw [Set.mem_singleton_iff.mp hy]
  have he : oma_conj hp hζ (oma_gen ζ) = (oma_gen ζ)⁻¹ :=
    Subtype.ext (by exact oma_root_conj hp hζ.pow_eq_one)
  change σ (oma_conj hp hζ (oma_gen ζ)) = star (σ (oma_gen ζ))
  rw [he, map_inv₀, oma_root_conj hp]
  rw [← map_pow]
  have h : (oma_gen ζ) ^ p = 1 := Subtype.ext (by exact hζ.pow_eq_one)
  rw [h, map_one]

lemma oma_norm (x : ℂ) : x * star x = (‖x‖ ^ 2 : ℝ) := by
  rw [Complex.sq_norm]
  exact Complex.mul_conj x

lemma oma_radius {p : ℕ} {ζ : ℂ} (hp : 0 < p) (hζ : IsPrimitiveRoot ζ p)
    (m : ℤ) (x : K ζ) :
    atRadius m x ↔ (x : ℂ) * star (x : ℂ) = (m : ℂ) := by
  constructor
  · intro h
    have hh := h (K ζ).val
    change ‖(x : ℂ)‖ ^ 2 = _ at hh
    rw [oma_norm, hh]
    push_cast
    rfl
  · intro h σ
    have he : x * oma_conj hp hζ x = (m : K ζ) := Subtype.ext h
    have he' := congrArg σ he
    rw [map_mul, oma_comm hp hζ, map_intCast, oma_norm] at he'
    exact_mod_cast he'

lemma oma_equal {p : ℕ} {ζ : ℂ} (hp : 0 < p) (hζ : IsPrimitiveRoot ζ p)
    (z : K ζ) : (∀ σ : K ζ →ₐ[ℚ] ℂ, ‖σ z‖ = ‖(z : ℂ)‖) ↔
      ∃ b : ℚ, ‖(z : ℂ)‖ ^ 2 = (b : ℝ) := by
  letI : IsCyclotomicExtension ({p} : Set ℕ) ℚ (K ζ) := by
    have hz : (oma_gen ζ) ^ p = 1 := Subtype.ext (by exact hζ.pow_eq_one)
    constructor
    · intro n hn _
      rw [Set.mem_singleton_iff.mp hn]
      exact ⟨oma_gen ζ, ⟨hz, fun l hl => hζ.dvd_of_pow_eq_one l (congrArg Subtype.val hl)⟩⟩
    · intro x
      have hh := Algebra.adjoin_mono (R := ℚ)
        (show ({oma_gen ζ} : Set (K ζ)) ⊆ {b | ∃ n ∈ ({p} : Set ℕ), n ≠ 0 ∧ b ^ n = 1} by
          intro y hy
          rw [Set.mem_singleton_iff.mp hy]
          exact ⟨p, rfl, hp.ne', hz⟩)
      rw [oma_top hζ hp.ne'] at hh
      exact hh (by trivial)
  letI := IsCyclotomicExtension.isGalois ({p} : Set ℕ) ℚ (K ζ)
  letI : FiniteDimensional ℚ (K ζ) := IsCyclotomicExtension.finiteDimensional ({p} : Set ℕ) ℚ (K ζ)
  let x := z * oma_conj hp hζ z
  have hx (σ : K ζ →ₐ[ℚ] ℂ) : σ x = (‖σ z‖ ^ 2 : ℝ) := by
    exact (map_mul σ _ _).trans ((congrArg (σ z * ·) (oma_comm hp hζ σ z)).trans (oma_norm _))
  constructor
  · intro h
    have hm : x ∈ Set.range (algebraMap ℚ (K ζ)) := by
      apply (IsGalois.mem_range_algebraMap_iff_fixed x).mpr
      intro σ
      apply Subtype.ext
      change ((K ζ).val.comp σ.toAlgHom) x = (K ζ).val x
      exact (hx ((K ζ).val.comp σ.toAlgHom)).trans
        ((congrArg (fun r : ℝ => ((r ^ 2 : ℝ) : ℂ)) (h _)).trans (hx (K ζ).val).symm)
    obtain ⟨b, hb⟩ := hm
    refine ⟨b, ?_⟩
    have hh := congrArg (K ζ).val hb
    have hh := hh.trans (hx (K ζ).val)
    change (b : ℂ) = _ at hh
    exact_mod_cast hh.symm
  · rintro ⟨b, hb⟩ σ
    have he : x = algebraMap ℚ (K ζ) b := by
      apply Subtype.ext
      change (K ζ).val x = (b : ℂ)
      exact (hx (K ζ).val).trans (by exact_mod_cast hb)
    have hh := hx σ
    rw [he, AlgHom.commutes] at hh
    change (b : ℂ) = _ at hh
    have hn : ‖σ z‖ ^ 2 = (b : ℝ) := by exact_mod_cast hh.symm
    nlinarith [norm_nonneg (σ z), norm_nonneg (z : ℂ)]
lemma oma_char {F L : Type*} [Field F] [Fintype F] [Field L]
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {ζ : L} (hζ : IsPrimitiveRoot ζ p)
    (hd : p ∣ Fintype.card F - 1) :
    ∃ χ : MulChar F L, χ ≠ 1 ∧ χ * χ ≠ 1 ∧
      ∀ x, x ≠ 0 → χ x ^ p = 1 := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  let t : Lˣ := Units.mk0 ζ (by
    intro he
    simpa [he, zero_pow hp.ne_zero] using hζ.pow_eq_one)
  have ht : IsPrimitiveRoot t p :=
    ⟨Units.ext (by simpa [t] using hζ.pow_eq_one),
      fun n hn => hζ.dvd_of_pow_eq_one n (by simpa [t] using congrArg Units.val hn)⟩
  let G := zpowersHom Fˣ g
  let T := zpowersHom Lˣ t
  have hs : Function.Surjective G := by
    intro x
    obtain ⟨i, hi⟩ := hg x
    exact ⟨i, hi⟩
  have hk : G.ker ≤ T.ker := by
    intro i hi
    change g ^ (Multiplicative.toAdd i) = 1 at hi
    change t ^ (Multiplicative.toAdd i) = 1
    apply orderOf_dvd_iff_zpow_eq_one.mp
    rw [← ht.eq_orderOf]
    have hh := orderOf_dvd_iff_zpow_eq_one.mpr hi
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, Nat.card_eq_fintype_card] at hh
    exact dvd_trans (by exact_mod_cast hd) hh
  let H := MonoidHom.liftOfSurjective G hs ⟨T, hk⟩
  have hH (i : ℤ) : H (g ^ i) = t ^ i := by
    change H (G (Multiplicative.ofAdd i)) = T (Multiplicative.ofAdd i)
    simp [H]
  have hHg : H g = t := by simpa using hH 1
  let χ := MulChar.ofUnitHom H
  have hc (x : Fˣ) : χ (x : F) = (H x : L) := by
    simp [χ]
  have hcg : χ (g : F) = ζ := by rw [hc, hHg]; rfl
  have hne (n : ℕ) (hn : 0 < n) (hlt : n < p) : ζ ^ n ≠ 1 := by
    intro he
    exact (Nat.not_dvd_of_pos_of_lt hn hlt) (hζ.dvd_of_pow_eq_one _ he)
  refine ⟨χ, ?_, ?_, ?_⟩
  · intro he
    have hh := congrArg (fun c : MulChar F L => c (g : F)) he
    exact hne 1 (by decide) hp.one_lt (by simpa [hcg, Units.ne_zero] using hh)
  · intro he
    have hh := congrArg (fun c : MulChar F L => c (g : F)) he
    have hpp := hp.two_le
    exact hne 2 (by decide) (by omega) (by simpa [MulChar.mul_apply, hcg, pow_two, Units.ne_zero] using hh)
  · intro x hx
    let u := Units.mk0 x hx
    obtain ⟨i, hi⟩ := hg u
    change χ (u : F) ^ p = 1
    rw [hc, ← hi, hH]
    have he : (t ^ i) ^ p = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ht.pow_eq_one, one_zpow]
    exact congrArg Units.val he

lemma oma_prime_norm {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hq : q.Prime)
    (hpq : q ≠ p) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p)
    (h : ¬ ∃ a : ℕ, (q : ZMod p) ^ a = -1) :
    ∃ z : K ζ, (z : ℂ) * star (z : ℂ) = (q : ℂ) := by
  classical
  letI : Fact q.Prime := ⟨hq⟩
  letI : Fact p.Prime := ⟨hp⟩
  let d := orderOf (q : ZMod p)
  have hq0 : (q : ZMod p) ≠ 0 := by
    intro he
    exact hpq (((Nat.dvd_prime hq).mp ((ZMod.natCast_eq_zero_iff _ _).mp he)).resolve_left hp.ne_one).symm
  have hpow : (q : ZMod p) ^ d = 1 := pow_orderOf_eq_one _
  have hdpos : 0 < d := Nat.pos_of_ne_zero (fun hh => by
    have he := orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one hq0)
    rw [← show d = orderOf (q : ZMod p) from rfl, hh, zero_dvd_iff] at he
    have hp' := hp.two_le
    omega)
  have hodd : Odd d := by
    rw [← Nat.not_even_iff_odd]
    rintro ⟨b, hb⟩
    have hh : ((q : ZMod p) ^ b) ^ 2 = 1 := by rw [← pow_mul, show b * 2 = d by omega, hpow]
    rcases sq_eq_one_iff.mp hh with he | he
    · have hdiv : d ∣ b := orderOf_dvd_iff_pow_eq_one.mpr he
      exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) hdiv
    · exact h ⟨b, he⟩
  let F := GaloisField q d
  letI : NeZero d := ⟨hdpos.ne'⟩
  letI : Finite F := Nat.finite_of_card_ne_zero (by rw [GaloisField.card q d hdpos.ne']; exact pow_ne_zero _ hq.ne_zero)
  letI := Fintype.ofFinite F
  have hcard : Fintype.card F = q ^ d := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card q d hdpos.ne'
  have hdiv : p ∣ Fintype.card F - 1 := by
    rw [hcard]
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub (one_le_pow₀ hq.one_lt.le), Nat.cast_pow, hpow, Nat.cast_one, sub_self]
  have hz : IsPrimitiveRoot (oma_gen ζ) p := by
    constructor
    · apply Subtype.ext
      exact hζ.pow_eq_one
    · intro n hn
      exact hζ.dvd_of_pow_eq_one n (congrArg Subtype.val hn)
  obtain ⟨χ, hχ, hχχ, hχp⟩ := oma_char (F := F) hp hp2 hz hdiv
  have hcr : ringChar (K ζ) ≠ ringChar F := by
    rw [ringChar.eq_zero, ringChar.eq F q]
    exact hq.ne_zero.symm
  let J := jacobiSum χ χ
  have hv := jacobiSum_mul_jacobiSum_inv hcr hχ hχ hχχ
  have hconj (x : F) : oma_conj hp.pos hζ (χ x) = χ⁻¹ x := by
    by_cases hx : x = 0
    · subst x
      rw [MulChar.map_zero, MulChar.map_zero, map_zero]
    · apply Subtype.ext
      change star ((χ x : K ζ) : ℂ) = _
      rw [oma_root_conj hp.pos (show (((χ x : K ζ) : ℂ) ^ p = 1) from congrArg Subtype.val (hχp x hx))]
      rw [MulChar.inv_apply, Ring.inverse_eq_inv]
      have he : χ x⁻¹ = (χ x)⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        rw [← map_mul, inv_mul_cancel₀ hx, map_one]
      rw [he]
      exact (map_inv₀ (K ζ).val (χ x)).symm
  have hJ : oma_conj hp.pos hζ J = jacobiSum χ⁻¹ χ⁻¹ := by
    simp [J, jacobiSum, map_sum, map_mul, hconj]
  have hnorm : (J : ℂ) * star (J : ℂ) = (q : ℂ) ^ d := by
    have hJ' : J * oma_conj hp.pos hζ J = (Fintype.card F : K ζ) := by
      rw [hJ]
      exact hv
    have hh := congrArg Subtype.val hJ'
    change (J : ℂ) * star (J : ℂ) = (Fintype.card F : ℂ) at hh
    rwa [hcard, Nat.cast_pow] at hh
  obtain ⟨b, hb⟩ := hodd
  refine ⟨J / (q : K ζ)^b, ?_⟩
  change (J : ℂ) / (q : ℂ)^b * star ((J : ℂ) / (q : ℂ)^b) = _
  rw [star_div₀, star_pow, star_natCast, div_mul_div_comm, hnorm, ← pow_add,
    show d = b + b + 1 by omega, pow_succ]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ (by exact_mod_cast hq.ne_zero))
lemma oma_dvd_cycl {p : ℕ} (hp : 0 < p) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) (f : ℤ[X]) (hf : aeval ζ f = 0) :
    cyclotomic p ℤ ∣ f := by
  letI : NeZero p := ⟨hp.ne'⟩
  let j : ℤ →+* ℚ := Int.castRingHom ℚ
  have hh : aeval ζ (f.map j) = 0 := by
    rw [aeval_def, eval₂_map]
    rw [show (algebraMap ℚ ℂ).comp j = algebraMap ℤ ℂ from RingHom.ext_int _ _]
    exact hf
  have hd := minpoly.dvd ℚ ζ hh
  rw [← hζ.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat hp)] at hd
  apply (modByMonic_eq_zero_iff_dvd (cyclotomic.monic p ℤ)).mp
  apply map_injective j Int.cast_injective
  rw [Polynomial.map_zero]
  rw [map_modByMonic j (cyclotomic.monic p ℤ), map_cyclotomic]
  exact (modByMonic_eq_zero_iff_dvd (cyclotomic.monic p ℚ)).mpr hd

lemma oma_int_scale {ζ : ℂ} {p : ℕ} (hp : 0 < p) (hζ : IsPrimitiveRoot ζ p)
    (x : K ζ) : ∃ d : ℤ, d ≠ 0 ∧ ∃ f : ℤ[X], aeval ζ f = (d : ℂ) * (x : ℂ) := by
  obtain ⟨g, hg⟩ := oma_repr hζ hp.ne' x
  obtain ⟨d, hd, he⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) g
  refine ⟨d, mem_nonZeroDivisors_iff_ne_zero.mp hd, IsLocalization.integerNormalization (nonZeroDivisors ℤ) g, ?_⟩
  have hh := congrArg (aeval ζ : ℚ[X] →ₐ[ℚ] ℂ) he
  rw [show d • g = C (d : ℚ) * g by
    change (d : ℚ) • g = _; rw [smul_eq_C_mul], map_mul, aeval_C, hg, aeval_def, eval₂_map] at hh
  rw [show (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = algebraMap ℤ ℂ from RingHom.ext_int _ _] at hh
  exact hh

lemma oma_frob_poly (q : ℕ) [Fact (Nat.Prime q)] (a : ℕ) (f : (ZMod q)[X]) :
    f.comp (X ^ (q ^ a)) = f ^ (q ^ a) := by
  have hc (c : ZMod q) : c ^ (q ^ a) = c := by
    induction a with
    | zero => simp
    | succ a ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
  change compRingHom (X ^ (q ^ a)) f = _
  conv_rhs => rw [← iterateFrobenius_def q a f]
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, iterateFrobenius_def]
    change (C c * X^n).comp (X ^ (q ^ a)) = (C c * X^n) ^ (q ^ a)
    rw [mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← map_pow, hc, ← pow_mul, ← pow_mul, mul_comm (q ^ a) n]

set_option maxHeartbeats 1000000 in
lemma oma_int_step {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : q ≠ p)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) (a : ℕ) (ha : (q : ZMod p) ^ a = -1)
    (n : ℕ) (hn : q ∣ n) (f : ℤ[X]) (hf : (aeval ζ f : ℂ) * star (aeval ζ f) = (n : ℂ)) :
    ∃ g : ℤ[X], aeval ζ f = (q : ℂ) * aeval ζ g := by
  classical
  letI : Fact q.Prime := ⟨hq⟩
  let j := Int.castRingHom (ZMod q)
  have he : ζ ^ (q ^ a) = star ζ := by
    rw [oma_root_conj hp.pos hζ.pow_eq_one]
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ]
    have hd : p ∣ q ^ a + 1 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; rw [ha]; simp)
    exact (hζ.pow_eq_one_iff_dvd _).mpr hd
  have hcomp : aeval ζ (f.comp (X ^ q ^ a)) = star (aeval ζ f : ℂ) := by
    simp only [aeval_def, eval₂_comp, eval₂_pow, eval₂_X, he]
    change _ = (starRingEnd ℂ) (eval₂ _ ζ _)
    rw [hom_eval₂ _ _ (starRingEnd ℂ)]
    congr 1
    exact RingHom.ext_int _ _
  have hd : cyclotomic p ℤ ∣ f * f.comp (X ^ q ^ a) - C (n : ℤ) := by
    apply oma_dvd_cycl hp.pos hζ
    rw [map_sub, map_mul, hcomp, hf, aeval_C]
    simp
  have hd' := map_dvd (mapRingHom j) hd
  have hn' : (n : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hn
  change (cyclotomic p ℤ).map j ∣ (f * f.comp (X ^ q ^ a) - C (n : ℤ)).map j at hd'
  rw [map_cyclotomic, Polynomial.map_sub, Polynomial.map_mul, map_comp, Polynomial.map_pow, map_X,
    map_C, show j (n : ℤ) = (n : ZMod q) by simp [j], hn', C_0, sub_zero, oma_frob_poly, ← pow_succ'] at hd'
  have hp0 : (p : ZMod q) ≠ 0 := by
    intro h
    exact hpq ((Nat.dvd_prime hp).mp ((ZMod.natCast_eq_zero_iff _ _).mp h) |>.resolve_left hq.ne_one)
  have hs : Squarefree (cyclotomic p (ZMod q)) :=
    ((separable_X_pow_sub_C (1 : ZMod q) hp0 one_ne_zero).squarefree).squarefree_of_dvd
      (by simpa using cyclotomic.dvd_X_pow_sub_one p (ZMod q))
  have hd'' : cyclotomic p (ZMod q) ∣ f.map j := by
    exact hs.isRadical _ _ hd'
  let r := f %ₘ cyclotomic p ℤ
  have hr : r.map j = 0 := by
    rw [map_modByMonic j (cyclotomic.monic p ℤ), map_cyclotomic]
    exact (modByMonic_eq_zero_iff_dvd (cyclotomic.monic p (ZMod q))).mpr hd''
  have hcoeff (i : ℕ) : (q : ℤ) ∣ r.coeff i := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have hh := congrArg (fun h : (ZMod q)[X] => h.coeff i) hr
    simpa [j, coeff_map] using hh
  let g : ℤ[X] := r.sum fun i c => monomial i (c / (q : ℤ))
  have hg : C (q : ℤ) * g = r := by
    rw [show r = r.sum (fun i c => monomial i c) from r.sum_monomial_eq.symm]
    simp only [g, Polynomial.sum, Finset.mul_sum, C_mul_monomial]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Int.mul_ediv_cancel' (hcoeff i)]
  refine ⟨g, ?_⟩
  have hh := congrArg (aeval ζ : ℤ[X] →ₐ[ℤ] ℂ) (modByMonic_add_div f (cyclotomic p ℤ))
  rw [map_add, map_mul, show aeval ζ (cyclotomic p ℤ) = 0 by
    simpa [aeval_def, eval₂_eq_eval_map, map_cyclotomic] using hζ.isRoot_cyclotomic hp.pos,
    zero_mul, add_zero, ← show C (q : ℤ) * g = f %ₘ cyclotomic p ℤ from hg,
    map_mul, aeval_C] at hh
  exact hh.symm

lemma oma_even_int {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : q ≠ p)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) (a : ℕ) (ha : (q : ZMod p) ^ a = -1)
    (n : ℕ) (hn : n ≠ 0) (f : ℤ[X]) (hf : (aeval ζ f : ℂ) * star (aeval ζ f) = (n : ℂ)) :
    Even (n.factorization q) := by
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    by_cases h : q ∣ n
    · obtain ⟨g, hg⟩ := oma_int_step hp hq hpq hζ a ha n h f hf
      let v : ℂ := aeval ζ g
      have hh : (q : ℂ)^2 * (v * star v) = (n : ℂ) := by
        rw [hg, star_mul, Complex.star_def, map_natCast] at hf
        change (q : ℂ) * v * ((starRingEnd ℂ) v * (q : ℂ)) = _ at hf
        change (q : ℂ)^2 * (v * (starRingEnd ℂ) v) = _
        linear_combination hf
      have hc : cyclotomic p ℤ ∣ C (n : ℤ) - C ((q : ℤ)^2) *
          (g * g.comp (X ^ q ^ a)) := by
        have he : ζ ^ (q ^ a) = star ζ := by
          rw [oma_root_conj hp.pos hζ.pow_eq_one]
          apply eq_inv_of_mul_eq_one_left
          rw [← pow_succ]
          exact (hζ.pow_eq_one_iff_dvd _).mpr
            ((ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; rw [ha]; simp))
        apply oma_dvd_cycl hp.pos hζ
        rw [map_sub, map_mul, map_mul, aeval_C, aeval_C]
        have he' : aeval ζ (g.comp (X ^ q ^ a)) = star v := by
          simp only [v, aeval_def, eval₂_comp, eval₂_pow, eval₂_X, he]
          change _ = (starRingEnd ℂ) (eval₂ _ ζ _)
          rw [hom_eval₂ _ _ (starRingEnd ℂ)]
          congr 1
          exact RingHom.ext_int _ _
        rw [he']
        push_cast
        exact sub_eq_zero.mpr hh.symm
      obtain ⟨w, hw⟩ := hc
      have hq2 : q^2 ∣ n := by
        have hr : (C (n : ℤ) - C ((q : ℤ)^2) * (g * g.comp (X ^ q ^ a))) %ₘ cyclotomic p ℤ = 0 :=
          (modByMonic_eq_zero_iff_dvd (cyclotomic.monic p ℤ)).mpr ⟨w, hw⟩
        have hdc : 0 < (cyclotomic p ℤ).degree := by
          rw [degree_eq_natDegree (cyclotomic.monic p ℤ).ne_zero, natDegree_cyclotomic, Nat.totient_prime hp]
          exact_mod_cast (Nat.sub_pos_of_lt hp.one_lt)
        have hC : C (n : ℤ) %ₘ cyclotomic p ℤ = C (n : ℤ) :=
          (modByMonic_eq_self_iff (cyclotomic.monic p ℤ)).mpr (degree_C_le.trans_lt hdc)
        rw [sub_modByMonic, ← smul_eq_C_mul, smul_modByMonic, hC, smul_eq_C_mul] at hr
        have h0 := congrArg (fun F : ℤ[X] => F.coeff 0) hr
        apply Int.natCast_dvd_natCast.mp
        push_cast
        refine ⟨(g * g.comp (X ^ q ^ a) %ₘ cyclotomic p ℤ).coeff 0, ?_⟩
        simpa only [coeff_sub, coeff_zero, coeff_C_zero, coeff_C_mul, sub_eq_zero] using h0
      obtain ⟨b, hb⟩ := hq2
      have hb0 : b ≠ 0 := by intro hh; simp [hh] at hb; exact hn hb
      have hb_lt : b < n := by
        rw [hb]
        have hq' := hq.two_le
        have hb' := Nat.pos_of_ne_zero hb0
        simpa using Nat.mul_lt_mul_of_pos_right (show 1 < q^2 by nlinarith) hb'
      have hv : v * star v = (b : ℂ) := by
        rw [hb] at hh
        push_cast at hh
        exact mul_left_cancel₀ (pow_ne_zero _ (by exact_mod_cast hq.ne_zero) : (q : ℂ)^2 ≠ 0) hh
      have hbe := ih b hb_lt hb0 g hv
      rw [hb, Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) hb0, Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, hq.factorization_self]
      exact (by decide : Even (2 • (1 : ℕ))).add hbe
    · rw [Nat.factorization_eq_zero_of_not_dvd h]
      exact ⟨0, rfl⟩
lemma oma_two_rational {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 2) (z : K ζ) :
    ∃ b : ℚ, (z : ℂ) = (b : ℂ) := by
  have he : ζ = -1 := by
    rcases sq_eq_one_iff.mp hζ.pow_eq_one with h | h
    · have h' := hζ.dvd_of_pow_eq_one 1 (by simpa using h)
      omega
    · exact h
  obtain ⟨f, hf⟩ := oma_repr hζ (by decide) z
  refine ⟨aeval (-1 : ℚ) f, hf.symm.trans ?_⟩
  rw [he]
  simpa using (oma_eval (Algebra.ofId ℚ ℂ) (-1) f).symm

lemma oma_exists_two {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 2) {m : ℤ} (hm : m ≠ 0) :
    (∃ z : K ζ, atRadius m z) ↔ 0 < m ∧ IsSquare m.toNat := by
  have hp : 0 < (2 : ℕ) := by decide
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨b, hb⟩ := oma_two_rational hζ z
    have hh := (oma_radius hp hζ m z).mp hz
    rw [hb, star_ratCast] at hh
    have he : b * b = (m : ℚ) := by exact_mod_cast hh
    have hm' : 0 < m := by
      have hh' : 0 ≤ (m : ℚ) := he ▸ mul_self_nonneg b
      exact lt_of_le_of_ne (by exact_mod_cast hh') (Ne.symm hm)
    refine ⟨hm', (Rat.isSquare_natCast_iff).mp ?_⟩
    refine ⟨b, ?_⟩
    rw [show (m.toNat : ℚ) = (m : ℚ) by exact_mod_cast Int.toNat_of_nonneg hm'.le]
    exact he.symm
  · rintro ⟨hm', b, hb⟩
    refine ⟨(b : K ζ), (oma_radius hp hζ m _).mpr ?_⟩
    change (b : ℂ) * star (b : ℂ) = (m : ℂ)
    rw [star_natCast, ← Nat.cast_mul, ← hb]
    exact_mod_cast Int.toNat_of_nonneg hm'.le

lemma oma_product {ζ : ℂ} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hζ : IsPrimitiveRoot ζ p)
    (n : ℕ) (hn : n ≠ 0) (hnp : ¬ p ∣ n)
    (h : ∀ q : ℕ, q.Prime → q ≠ p → (∃ a : ℕ, (q : ZMod p)^a = -1) →
      Even (n.factorization q)) :
    ∃ z : K ζ, (z : ℂ) * star (z : ℂ) = (n : ℂ) := by
  classical
  let P (n : ℕ) := ∃ z : K ζ, (z : ℂ) * star (z : ℂ) = (n : ℂ)
  have h1 : P 1 := ⟨1, by change (1 : ℂ) * star 1 = _; simp⟩
  have hmul {s t : ℕ} : P s → P t → P (s * t) := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    refine ⟨x * y, ?_⟩
    change (x : ℂ) * (y : ℂ) * star ((x : ℂ) * (y : ℂ)) = _
    rw [star_mul, Nat.cast_mul, ← hx, ← hy]
    ring
  have hpow {s : ℕ} (hs : P s) (a : ℕ) : P (s ^ a) := by
    induction a with
    | zero => simpa using h1
    | succ a ih => rw [pow_succ]; exact hmul ih hs
  have hf (q : ℕ) (hq : q ∈ n.factorization.support) : P (q ^ n.factorization q) := by
    have hmem : q ∈ n.primeFactors := Nat.support_factorization n ▸ hq
    have hpr := Nat.prime_of_mem_primeFactors hmem
    have hqp : q ≠ p := by
      intro he
      subst q
      exact (Finsupp.mem_support_iff.mp hq) (Nat.factorization_eq_zero_of_not_dvd hnp)
    by_cases he : ∃ a : ℕ, (q : ZMod p)^a = -1
    · obtain ⟨b, hb⟩ := h q hpr hqp he
      refine ⟨(q ^ b : ℕ), ?_⟩
      change ((q ^ b : ℕ) : ℂ) * star ((q ^ b : ℕ) : ℂ) = _
      rw [star_natCast, ← Nat.cast_mul, ← pow_add, ← hb]
    · exact hpow (oma_prime_norm hp hp2 hpr hqp hζ he) _
  change P n
  rw [← Nat.prod_factorization_pow_eq_self hn]
  change P (∏ q ∈ n.factorization.support, q ^ n.factorization q)
  exact Finset.prod_induction _ P (fun _ _ => hmul) h1 hf

lemma oma_even_rat {ζ : ℂ} {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : q ≠ p)
    (hζ : IsPrimitiveRoot ζ p) (a : ℕ) (ha : (q : ZMod p)^a = -1) (n : ℕ) (hn : n ≠ 0)
    (z : K ζ) (hz : (z : ℂ) * star (z : ℂ) = (n : ℂ)) :
    Even (n.factorization q) := by
  obtain ⟨d, hd, f, hf⟩ := oma_int_scale hp.pos hζ z
  have he : (aeval ζ f : ℂ) * star (aeval ζ f) = ((d.natAbs ^ 2 * n : ℕ) : ℂ) := by
    rw [hf, star_mul, star_intCast]
    push_cast
    rw [← hz]
    have hh : ((d.natAbs : ℕ) : ℂ)^2 = (d : ℂ)^2 := by
      simpa only [Int.cast_pow, Int.cast_natCast, Nat.cast_pow] using
        congrArg (fun x : ℤ => (x : ℂ)) (Int.natAbs_sq d)
    rw [hh]
    ring
  have hd' : d.natAbs ≠ 0 := by simpa using hd
  have hh := oma_even_int hp hq hpq hζ a ha _ (mul_ne_zero (pow_ne_zero _ hd') hn) f he
  rw [Nat.factorization_mul (pow_ne_zero _ hd') hn, Finsupp.add_apply,
    Nat.factorization_pow, Finsupp.smul_apply] at hh
  exact (Nat.even_add.mp hh).mp ⟨_, two_nsmul _⟩

lemma oma_fiber {ζ : ℂ} {p : ℕ} (hp : p.Prime) (hζ : IsPrimitiveRoot ζ p)
    (m : ℤ) (hm : m ≠ 0) (z₀ : K ζ) (hz₀ : atRadius m z₀) (z : K ζ) :
    atRadius m z ↔ if p = 2 then z = z₀ ∨ z = -z₀ else
      ∃ u : K ζ, u ≠ 0 ∧ (z : ℂ) = (z₀ : ℂ) * (u : ℂ) / star (u : ℂ) := by
  classical
  have h0 := (oma_radius hp.pos hζ m z₀).mp hz₀
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hn0 : (z₀ : ℂ) ≠ 0 := by
    intro he
    rw [he, zero_mul] at h0
    exact hmC h0.symm
  by_cases hp2 : p = 2
  · subst p
    rw [if_pos rfl, oma_radius hp.pos hζ]
    obtain ⟨b, hb⟩ := oma_two_rational hζ z
    obtain ⟨b₀, hb₀⟩ := oma_two_rational hζ z₀
    rw [hb₀, star_ratCast] at h0
    rw [hb, star_ratCast]
    constructor
    · intro he
      have hh : ((b : ℂ) - (b₀ : ℂ)) * ((b : ℂ) + (b₀ : ℂ)) = 0 := by
        linear_combination he - h0
      rcases mul_eq_zero.mp hh with hh | hh
      · exact Or.inl (Subtype.ext (hb.trans ((sub_eq_zero.mp hh).trans hb₀.symm)))
      · exact Or.inr (Subtype.ext (hb.trans ((eq_neg_of_add_eq_zero_left hh).trans (congrArg Neg.neg hb₀.symm))))
    · rintro (he | he)
      · have hh : (b : ℂ) = (b₀ : ℂ) := hb.symm.trans ((congrArg Subtype.val he).trans hb₀)
        rwa [hh]
      · have hh : (b : ℂ) = -(b₀ : ℂ) := hb.symm.trans ((congrArg Subtype.val he).trans (congrArg Neg.neg hb₀))
        simpa [hh] using h0
  · rw [if_neg hp2, oma_radius hp.pos hζ]
    constructor
    · intro hz
      let w := z / z₀
      have hw : (w : ℂ) * star (w : ℂ) = 1 := by
        change ((z : ℂ) / (z₀ : ℂ)) * star ((z : ℂ) / (z₀ : ℂ)) = _
        rw [star_div₀, div_mul_div_comm, hz, h0, div_self hmC]
      suffices hh : ∃ u : K ζ, u ≠ 0 ∧ (w : ℂ) * star (u : ℂ) = (u : ℂ) by
        obtain ⟨u, hu, he⟩ := hh
        refine ⟨u, hu, ?_⟩
        have huC : (u : ℂ) ≠ 0 := fun h => hu (Subtype.ext h)
        have hus : star (u : ℂ) ≠ 0 := by simpa using huC
        change (z : ℂ) / (z₀ : ℂ) * star (u : ℂ) = _ at he
        apply (eq_div_iff hus).mpr
        rw [div_mul_eq_mul_div, div_eq_iff hn0] at he
        simpa [mul_comm] using he
      by_cases hw' : w = -1
      · let u := oma_gen ζ - oma_conj hp.pos hζ (oma_gen ζ)
        have hu : (u : ℂ) = ζ - star ζ := rfl
        have hs : star (u : ℂ) = -(u : ℂ) := by
          rw [hu, star_sub, star_star]
          ring
        refine ⟨u, ?_, ?_⟩
        · intro he
          have hh : ζ = star ζ := sub_eq_zero.mp (hu.symm.trans (congrArg Subtype.val he))
          rw [oma_root_conj hp.pos hζ.pow_eq_one] at hh
          have he' : ζ ^ 2 = 1 := by
            rw [pow_two]
            exact (congrArg (ζ * ·) hh).trans (mul_inv_cancel₀ (by
              intro h
              simpa [h, zero_pow hp.ne_zero] using hζ.pow_eq_one))
          exact hp2 ((Nat.dvd_prime Nat.prime_two).mp (hζ.dvd_of_pow_eq_one _ he') |>.resolve_left hp.ne_one)
        · rw [hs, hw']
          change (-1 : ℂ) * -(u : ℂ) = _
          ring
      · refine ⟨1 + w, ?_, ?_⟩
        · intro he
          exact hw' (eq_neg_of_add_eq_zero_right he)
        · change (w : ℂ) * star (1 + (w : ℂ)) = 1 + (w : ℂ)
          rw [star_add, star_one, mul_add, mul_one, hw, add_comm]
    · rintro ⟨u, hu, he⟩
      have huC : (u : ℂ) ≠ 0 := fun h => hu (Subtype.ext h)
      have hus : star (u : ℂ) ≠ 0 := by simpa using huC
      rw [he, star_div₀, star_mul, star_star]
      field_simp
      rw [h0]

theorem OMA.solution : type_of% @OMA.S_mo_107828.main := by
  intro p hp ζ hζ k hk
  let m := k * (p : ℤ) + 1
  have hnot : ¬ (p : ℤ) ∣ m := by
    intro hd
    have h₁ : (p : ℤ) ∣ (1 : ℤ) := by
      have hh := dvd_sub hd (dvd_mul_left (p : ℤ) k)
      rwa [show m - k * (p : ℤ) = 1 by dsimp [m]; ring] at hh
    have hh : p ∣ 1 := by exact_mod_cast h₁
    exact hp.ne_one (Nat.dvd_one.mp hh)
  have hm : m ≠ 0 := fun h => hnot (h ▸ dvd_zero _)
  refine ⟨oma_equal hp.pos hζ, ?_, oma_fiber hp hζ m hm⟩
  change (∃ z : K ζ, atRadius m z) ↔ admissible p m
  unfold admissible
  by_cases hp2 : p = 2
  · subst p
    rw [if_pos rfl]
    exact oma_exists_two hζ hm
  · rw [if_neg hp2]
    constructor
    · rintro ⟨z, hz⟩
      have hh := hz (K ζ).val
      have hnon : 0 ≤ m := by exact_mod_cast (hh ▸ sq_nonneg ‖(K ζ).val z‖)
      have hm' := lt_of_le_of_ne hnon hm.symm
      refine ⟨hm', ?_⟩
      rintro q hq hqp ⟨a, ha⟩
      have hcast : ((m.toNat : ℕ) : ℂ) = (m : ℂ) := by exact_mod_cast Int.toNat_of_nonneg hnon
      apply oma_even_rat hp hq hqp hζ a ha m.toNat (by omega) z
      rw [hcast]
      exact (oma_radius hp.pos hζ m z).mp hz
    · rintro ⟨hm', h⟩
      have hn : m.toNat ≠ 0 := by omega
      have hnp : ¬ p ∣ m.toNat := by
        intro hd
        apply hnot
        exact (Int.toNat_of_nonneg hm'.le) ▸ (Int.natCast_dvd_natCast.mpr hd)
      obtain ⟨z, hz⟩ := oma_product hp hp2 hζ m.toNat hn hnp h
      refine ⟨z, (oma_radius hp.pos hζ m z).mpr ?_⟩
      rwa [show ((m.toNat : ℕ) : ℂ) = (m : ℂ) by exact_mod_cast Int.toNat_of_nonneg hm'.le] at hz
