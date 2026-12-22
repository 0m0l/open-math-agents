import OMAStatements.S_mo_503717

open OMA.S_mo_503717 TrivSqZeroExt
open scoped Pointwise

namespace OMA.P_mo_503717

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

abbrev V := ℤ_[2]
abbrev K := ℚ_[2]
abbrev A := TrivSqZeroExt V V
abbrev C := TrivSqZeroExt K K

def π : V := 2
def τ : K := algebraMap V K π

lemma π_ne : π ≠ 0 := NeZero.ne (2 : V)
lemma τ_ne : τ ≠ 0 := by
  change (2 : K) ≠ 0
  norm_num

lemma baseComplete : IsAdicComplete (Ideal.span {π}) V := by
  rw [show Ideal.span {π} = IsLocalRing.maximalIdeal V from
    PadicInt.maximalIdeal_eq_span_p.symm]
  infer_instance

lemma smodEq_coordinates (n : ℕ) (x y : A) :
    x ≡ y [SMOD ((Ideal.span {π}) ^ n • ⊤ : Submodule V A)] ↔
      x.fst ≡ y.fst [SMOD ((Ideal.span {π}) ^ n • ⊤ : Submodule V V)] ∧
      x.snd ≡ y.snd [SMOD ((Ideal.span {π}) ^ n • ⊤ : Submodule V V)] := by
  simp only [SModEq.sub_mem, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨⟨z.fst, congrArg fst hz⟩, ⟨z.snd, congrArg snd hz⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨⟨a, b⟩, TrivSqZeroExt.ext ha hb⟩

lemma algebraComplete : IsAdicComplete (Ideal.span {π}) A := by
  refine { toIsHausdorff := ⟨?_⟩, toIsPrecomplete := ⟨?_⟩ }
  · intro x h
    apply TrivSqZeroExt.ext
    · exact IsHausdorff.haus baseComplete.toIsHausdorff x.fst
        (fun n => ((smodEq_coordinates n x 0).mp (h n)).1)
    · exact IsHausdorff.haus baseComplete.toIsHausdorff x.snd
        (fun n => ((smodEq_coordinates n x 0).mp (h n)).2)
  · intro f hf
    obtain ⟨a, ha⟩ := IsPrecomplete.prec baseComplete.toIsPrecomplete
      (f := fun n => (f n).fst)
      (fun {m n} h => ((smodEq_coordinates m (f m) (f n)).mp (hf h)).1)
    obtain ⟨b, hb⟩ := IsPrecomplete.prec baseComplete.toIsPrecomplete
      (f := fun n => (f n).snd)
      (fun {m n} h => ((smodEq_coordinates m (f m) (f n)).mp (hf h)).2)
    exact ⟨⟨a, b⟩, fun n => (smodEq_coordinates n (f n) ⟨a, b⟩).mpr ⟨ha n, hb n⟩⟩

lemma algebraTopFiniteType : TopFiniteType V A π := by
  let e : MvPolynomial (Fin 1) V →ₐ[V] A := MvPolynomial.aeval (fun _ => inr 1)
  refine ⟨algebraComplete, 1, e, ?_⟩
  suffices he : Function.Surjective e from Ideal.Quotient.mk_surjective.comp he
  intro x
  refine ⟨MvPolynomial.C x.fst + MvPolynomial.C x.snd * MvPolynomial.X 0, ?_⟩
  simp only [e, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    TrivSqZeroExt.algebraMap_eq_inl, inl_mul_inr, smul_eq_mul, mul_one]
  exact x.inl_fst_add_inr_snd_eq

def embed : A →+* C where
  toFun x := ⟨algebraMap V K x.fst, algebraMap V K x.snd⟩
  map_zero' := TrivSqZeroExt.ext (map_zero _) (map_zero _)
  map_one' := TrivSqZeroExt.ext (map_one _) (map_zero _)
  map_add' x y := TrivSqZeroExt.ext (map_add _ _ _) (map_add _ _ _)
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · exact map_mul _ _ _
    · change algebraMap V K (x.fst * y.snd + x.snd * y.fst) =
        algebraMap V K x.fst * algebraMap V K y.snd +
          algebraMap V K x.snd * algebraMap V K y.fst
      rw [map_add, map_mul, map_mul]

local instance : Algebra A C := embed.toAlgebra

lemma embed_injective : Function.Injective (algebraMap A C) := by
  intro x y h
  have hi := IsFractionRing.injective V K
  exact TrivSqZeroExt.ext (hi (congrArg fst h)) (hi (congrArg snd h))

lemma embed_π : algebraMap A C (algebraMap V A π) = inl τ := by
  exact TrivSqZeroExt.ext rfl (map_zero _)

lemma clear_denominators (x : K) : ∃ (n : ℕ) (a : V), x * τ ^ n = algebraMap V K a := by
  by_cases hx : x = 0
  · exact ⟨0, 0, by simp [hx]⟩
  obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt 2 (inv_pos.mpr (norm_pos_iff.mpr hx))
  have hnorm : ‖x * τ ^ n‖ ≤ 1 := by
    rw [norm_mul, show ‖τ ^ n‖ = (2 : ℝ) ^ (-(n : ℤ)) from Padic.norm_p_pow n]
    calc
      _ ≤ ‖x‖ * ‖x‖⁻¹ := mul_le_mul_of_nonneg_left hn.le (norm_nonneg _)
      _ = 1 := mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx)
  exact ⟨n, ⟨x * τ ^ n, hnorm⟩, rfl⟩

lemma clear_larger {x : K} {n k : ℕ} (hn : n ≤ k) {a : V}
    (ha : x * τ ^ n = algebraMap V K a) :
    x * τ ^ k = algebraMap V K (a * π ^ (k - n)) := by
  rw [map_mul, map_pow, ← ha, mul_assoc]
  change x * τ ^ k = x * (τ ^ n * τ ^ (k - n))
  rw [← pow_add, Nat.add_sub_of_le hn]

lemma localization : IsLocalization.Away (algebraMap V A π) C := by
  refine IsLocalization.Away.mk _ ?_ ?_ ?_
  · rw [embed_π]
    exact (isUnit_iff_ne_zero.mpr τ_ne).map (inlHom K K)
  · intro x
    obtain ⟨n, a, ha⟩ := clear_denominators x.fst
    obtain ⟨m, b, hb⟩ := clear_denominators x.snd
    let k := max n m
    refine ⟨k, ⟨a * π ^ (k - n), b * π ^ (k - m)⟩, ?_⟩
    rw [embed_π, inl_pow]
    apply TrivSqZeroExt.ext
    · exact clear_larger (le_max_left n m) ha
    · change x.fst * 0 + x.snd * τ ^ k = algebraMap V K (b * π ^ (k - m))
      simpa only [mul_zero, zero_add] using clear_larger (le_max_right n m) hb
  · intro a b h
    exact ⟨0, by rw [embed_injective h]⟩

abbrev B := integralClosure A C

def ε (z : K) : B :=
  ⟨inr z, by
    refine ⟨Polynomial.X ^ 2, Polynomial.monic_X_pow 2, ?_⟩
    simp [pow_two]⟩

def t : B := algebraMap A B (algebraMap V A π)

lemma first_integral (b : B) : ∃ a : V, algebraMap V K a = (b : C).fst := by
  have h := IsIntegral.map_of_comp_eq (fstHom V V V).toRingHom
    (fstHom K K K).toRingHom (RingHom.ext fun _ => rfl)
    (show IsIntegral A (b : C) from b.property)
  exact IsIntegrallyClosed.isIntegral_iff.mp h

lemma pow_mul_ε (n : ℕ) (z : K) : t ^ n * ε z = ε (τ ^ n * z) := by
  apply Subtype.ext
  change (algebraMap A C (algebraMap V A π)) ^ n * inr z = inr (τ ^ n * z)
  rw [embed_π, inl_pow, inl_mul_inr, smul_eq_mul]

lemma mul_ε_one (b : B) : ε 1 * b = ε (b : C).fst := by
  apply Subtype.ext
  apply TrivSqZeroExt.ext
  · simp [ε]
  · change (0 : K) * (b : C).snd + 1 * (b : C).fst = _
    simp [ε]

lemma saturation_bound {R : Type} [CommRing R] (r : R) (J : Ideal R)
    (h : (saturation r (J : Submodule R R)).FG) :
    ∃ n : ℕ, ∀ x ∈ saturation r (J : Submodule R R), r ^ n * x ∈ J := by
  let stages : ℕ →o Submodule R R :=
    { toFun := fun n => Submodule.comap (LinearMap.lsmul R R (r ^ n)) J
      monotone' := by
        intro a b hab x hx
        change r ^ a • x ∈ J at hx
        change r ^ b • x ∈ J
        rw [← Nat.sub_add_cancel hab, pow_add, mul_smul]
        exact J.smul_mem _ hx }
  obtain ⟨n, hn⟩ := h.stabilizes_of_iSup_eq stages rfl
  exact ⟨n, fun x hx => show x ∈ stages n from hn ▸ hx⟩

lemma not_adhesive_of_multiple {R : Type} [CommRing R] (r : R) (J : Ideal R)
    (h : ∀ n : ℕ, ∃ x : R, r ^ (n + 1) * x ∈ J ∧ r ^ n * x ∉ J) :
    ¬ Adhesive R r := by
  intro hr
  obtain ⟨n, hn⟩ := saturation_bound r J (hr R (J : Submodule R R))
  obtain ⟨x, hpos, hneg⟩ := h n
  have hx : x ∈ saturation r (J : Submodule R R) :=
    Submodule.mem_iSup_of_mem (n + 1) hpos
  exact hneg (hn x hx)

def J : Ideal B := Ideal.span {ε 1}

lemma ε_integral_coefficient (z : K) (hz : ε z ∈ J) :
    ∃ a : V, algebraMap V K a = z := by
  obtain ⟨b, hb⟩ : ε 1 ∣ ε z := Ideal.mem_span_singleton.mp hz
  have hs := congrArg (fun x : B => (x : C).snd) (hb.trans (mul_ε_one b))
  obtain ⟨a, ha⟩ := first_integral b
  exact ⟨a, ha.trans hs.symm⟩

lemma no_inverse_coefficient (r : K) (hr : τ * r = 1) : ε r ∉ J := by
  intro h
  obtain ⟨a, ha⟩ := ε_integral_coefficient r h
  have hmap : algebraMap V K (π * a) = algebraMap V K 1 := by
    rw [map_mul, ha, map_one]
    exact hr
  have hunit : π * a = 1 := IsFractionRing.injective V K hmap
  exact PadicInt.p_nonunit (isUnit_iff_dvd_one.mpr ⟨a, hunit.symm⟩)

lemma multiple (n : ℕ) : ∃ x : B, t ^ (n + 1) * x ∈ J ∧ t ^ n * x ∉ J := by
  let z : K := (τ ^ (n + 1))⁻¹
  have hz : τ ^ (n + 1) * z = 1 := mul_inv_cancel₀ (pow_ne_zero _ τ_ne)
  refine ⟨ε z, ?_, ?_⟩
  · rw [pow_mul_ε, hz]
    exact Ideal.subset_span (Set.mem_singleton _)
  · rw [pow_mul_ε]
    apply no_inverse_coefficient
    rwa [← mul_assoc, ← pow_succ']

lemma not_adhesive : ¬ Adhesive B t :=
  not_adhesive_of_multiple t J multiple

lemma counterexample (h : type_of% @OMA.S_mo_503717.main) : False := by
  let _ := localization
  exact not_adhesive (h V A C π (IsDiscreteValuationRing.ringKrullDim_eq_one V)
    π_ne PadicInt.p_nonunit algebraTopFiniteType).1.1

end

end OMA.P_mo_503717

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_503717.main) :=
  OMA.P_mo_503717.counterexample
