import OMAStatements.S_mo_364760
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_364760

open Polynomial

theorem coeff_one_mul' {R : Type} [CommRing R] (p q : Polynomial R) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
  simp

theorem ff_mul (p q : Qtu) (hp : InFlatFamily p) (hq : InFlatFamily q) :
    InFlatFamily (p * q) := by
  unfold InFlatFamily at *
  rw [coeff_one_mul', Polynomial.coeff_add, Polynomial.mul_coeff_zero,
    Polynomial.mul_coeff_zero, hp, hq]
  ring

theorem proj_mul (p q : Qtu) : specFiberProj (p * q) = specFiberProj p * specFiberProj q := by
  simp [specFiberProj, Polynomial.map_mul]

theorem nilp_mul (p q : Qtu) (hp : InFlatFamily p) (hq : InFlatFamily q) :
    specFiberNilp (p * q) = (specFiberProj p).coeff 0 * specFiberNilp q +
      specFiberNilp p * (specFiberProj q).coeff 0 := by
  unfold InFlatFamily at hp hq
  simp only [specFiberNilp, specFiberProj, coeff_one_mul', Polynomial.coeff_add,
    Polynomial.coeff_map, coeff_one_mul', hp, hq]
  simp [Polynomial.coeff_zero_eq_eval_zero]

theorem proj_cusp (p : Qtu) (hp : InFlatFamily p) : InCuspidalCubic (specFiberProj p) := by
  unfold InCuspidalCubic specFiberProj
  unfold InFlatFamily at hp
  rw [Polynomial.coeff_map]
  simpa [Polynomial.coeff_zero_eq_eval_zero] using hp

theorem ker_t (p : Qtu) (hp : InFlatFamily p) :
    (specFiberProj p = 0 ∧ specFiberNilp p = 0 ↔ ∃ r : Qtu, InFlatFamily r ∧ p = famT * r) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hd : Polynomial.C (Polynomial.X : Polynomial ℚ) ∣ p := by
      rw [Polynomial.C_dvd_iff_dvd_coeff]
      intro i
      rw [Polynomial.X_dvd_iff]
      have := congrArg (fun f => Polynomial.coeff f i) h1
      simpa [specFiberProj, Polynomial.coeff_map] using this
    obtain ⟨r, rfl⟩ := hd
    refine ⟨r, ?_, rfl⟩
    unfold InFlatFamily
    unfold specFiberNilp at h2
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_mul] at h2
    exact h2
  · rintro ⟨r, hr, rfl⟩
    unfold InFlatFamily at hr
    refine ⟨?_, ?_⟩
    · simp [specFiberProj, famT, Polynomial.map_mul]
    · simp only [specFiberNilp, famT]
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
      exact hr

theorem exists_lift (q : Polynomial ℚ) (c : ℚ) (hq : InCuspidalCubic q) :
    ∃ p : Qtu, InFlatFamily p ∧ specFiberProj p = q ∧ specFiberNilp p = c := by
  unfold InCuspidalCubic at hq
  refine ⟨q.map Polynomial.C + Polynomial.C (Polynomial.C c * Polynomial.X) * Polynomial.X,
    ?_, ?_, ?_⟩
  · unfold InFlatFamily
    simp [Polynomial.coeff_map, hq]
  · unfold specFiberProj
    rw [Polynomial.map_add, Polynomial.map_map]
    have e : (Polynomial.constantCoeff.comp Polynomial.C : ℚ →+* ℚ) = RingHom.id ℚ := by
      ext; simp
    rw [e, Polynomial.map_id]
    simp
  · unfold specFiberNilp
    simp [Polynomial.coeff_map, hq]

theorem gen_surj (t0 : ℚ) (ht : t0 ≠ 0) (q : Polynomial ℚ) :
    ∃ p : Qtu, InFlatFamily p ∧ evalAt t0 p = q := by
  refine ⟨(q - Polynomial.C (q.coeff 1) * Polynomial.X).map Polynomial.C +
    Polynomial.C (Polynomial.C (q.coeff 1 / t0) * Polynomial.X) * Polynomial.X, ?_, ?_⟩
  · unfold InFlatFamily
    simp [Polynomial.coeff_map]
  · unfold evalAt
    rw [Polynomial.map_add, Polynomial.map_map]
    have e : ((Polynomial.evalRingHom t0).comp Polynomial.C : ℚ →+* ℚ) = RingHom.id ℚ := by
      ext; simp
    rw [e, Polynomial.map_id]
    simp only [Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C, Polynomial.coe_evalRingHom,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [div_mul_cancel₀ _ ht]
    ring

theorem gen_ker (t0 : ℚ) (ht : t0 ≠ 0) (p : Qtu) (hp : InFlatFamily p) :
    (evalAt t0 p = 0 ↔ ∃ r : Qtu, InFlatFamily r ∧
      p = (famT - Polynomial.C (Polynomial.C t0)) * r) := by
  have hT : famT - Polynomial.C (Polynomial.C t0) =
      Polynomial.C (Polynomial.X - Polynomial.C t0) := by
    simp [famT]
  rw [hT]
  constructor
  · intro h
    have hd : Polynomial.C (Polynomial.X - Polynomial.C t0) ∣ p := by
      rw [Polynomial.C_dvd_iff_dvd_coeff]
      intro i
      rw [Polynomial.dvd_iff_isRoot]
      have := congrArg (fun f => Polynomial.coeff f i) h
      simpa [evalAt, Polynomial.coeff_map] using this
    obtain ⟨r, rfl⟩ := hd
    refine ⟨r, ?_, rfl⟩
    unfold InFlatFamily at hp ⊢
    rw [Polynomial.coeff_C_mul, Polynomial.mul_coeff_zero] at hp
    simp at hp
    rcases hp with hp | hp
    · exact absurd hp ht
    · exact hp
  · rintro ⟨r, _, rfl⟩
    unfold evalAt
    rw [Polynomial.map_mul]
    simp


theorem dims_les (HK HX HC : CohomologyPair) (L : CohomologyLES HK HX HC)
    (hK : IsLengthOneSkyscraper HK) : h0 HX = h0 HC + 1 ∧ h1 HX = h1 HC := by
  obtain ⟨hK0, hK1⟩ := hK
  unfold h0 h1 at *
  have hsub : Subsingleton HK.H1 := Module.finrank_zero_iff.mp hK1
  constructor
  · have rn := LinearMap.finrank_range_add_finrank_ker L.p0
    have hr : LinearMap.range L.p0 = ⊤ := by
      rw [L.exact_at_HC0]
      ext x
      simp only [LinearMap.mem_ker, Submodule.mem_top, iff_true]
      exact Subsingleton.elim _ _
    have hk : LinearMap.ker L.p0 = LinearMap.range L.i0 := L.exact_at_HX0.symm
    rw [hr, hk, LinearMap.finrank_range_of_inj L.i0_injective, finrank_top] at rn
    omega
  · have rn := LinearMap.finrank_range_add_finrank_ker L.p1
    have hr : LinearMap.range L.p1 = ⊤ := LinearMap.range_eq_top.mpr L.p1_surjective
    have hk : LinearMap.ker L.p1 = LinearMap.range L.i1 := L.exact_at_HX1.symm
    have hle := LinearMap.finrank_range_le L.i1
    rw [hr, hk, finrank_top] at rn
    omega

abbrev pairOf (A B : Type) [AddCommGroup A] [Module ℚ A] [FiniteDimensional ℚ A]
    [AddCommGroup B] [Module ℚ B] [FiniteDimensional ℚ B] : CohomologyPair :=
  ⟨A, B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance⟩

theorem h0_fin (a b : ℕ) : h0 (pairOf (Fin a → ℚ) (Fin b → ℚ)) = a :=
  Module.finrank_fin_fun ℚ

theorem h1_fin (a b : ℕ) : h1 (pairOf (Fin a → ℚ) (Fin b → ℚ)) = b :=
  Module.finrank_fin_fun ℚ

noncomputable def lesOf (a b : ℕ) :
    CohomologyLES (pairOf (Fin 1 → ℚ) (Fin 0 → ℚ))
      (pairOf ((Fin 1 → ℚ) × (Fin a → ℚ)) (Fin b → ℚ)) (pairOf (Fin a → ℚ) (Fin b → ℚ)) where
  i0 := LinearMap.inl ℚ (Fin 1 → ℚ) (Fin a → ℚ)
  p0 := LinearMap.snd ℚ (Fin 1 → ℚ) (Fin a → ℚ)
  delta := 0
  i1 := 0
  p1 := LinearMap.id
  i0_injective := LinearMap.inl_injective
  exact_at_HX0 := LinearMap.range_inl ℚ _ _
  exact_at_HC0 := by
    unfold IsExactAt
    rw [LinearMap.ker_zero, LinearMap.range_eq_top]
    exact LinearMap.snd_surjective
  exact_at_HK1 := by
    unfold IsExactAt
    ext x
    simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.zero_apply]
    exact ⟨fun _ => trivial, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
  exact_at_HX1 := by
    unfold IsExactAt
    rw [LinearMap.range_zero, LinearMap.ker_id]
  p1_surjective := Function.surjective_id

theorem realize :
    ∃ (HK HX0 HC HXt : ℤ → CohomologyPair),
      (∀ m : ℤ, Nonempty (CohomologyLES (HK m) (HX0 m) (HC m))) ∧
      (∀ m : ℤ, IsLengthOneSkyscraper (HK m)) ∧
      IsPlaneCubicCohomology HC ∧
      IsTwistedCubicCohomology HXt := by
  let a : ℤ → ℕ := fun m => if m = 0 then 1 else (3 * m).toNat
  let b : ℤ → ℕ := fun m => if m = 0 then 1 else (-3 * m).toNat
  refine ⟨fun _ => pairOf (Fin 1 → ℚ) (Fin 0 → ℚ),
    fun m => pairOf ((Fin 1 → ℚ) × (Fin (a m) → ℚ)) (Fin (b m) → ℚ),
    fun m => pairOf (Fin (a m) → ℚ) (Fin (b m) → ℚ),
    fun m => pairOf (Fin (3 * m + 1).toNat → ℚ) (Fin (-3 * m - 1).toNat → ℚ),
    fun m => ⟨lesOf (a m) (b m)⟩, fun m => ⟨h0_fin 1 0, h1_fin 1 0⟩, ?_, ?_⟩
  · simp only [IsPlaneCubicCohomology, h0_fin, h1_fin, a, b]
    refine ⟨⟨rfl, rfl⟩, ?_, ?_⟩
    · intro m hm
      rw [if_neg (by omega), if_neg (by omega)]
      omega
    · intro m hm
      rw [if_neg (by omega), if_neg (by omega)]
      omega
  · simp only [IsTwistedCubicCohomology, h0_fin, h1_fin]
    refine ⟨?_, ?_⟩
    · intro m hm
      constructor <;> first | trivial | omega
    · intro m hm
      constructor <;> first | trivial | omega

end OMA.S_mo_364760

open OMA.S_mo_364760 in
theorem OMA.solution : type_of% @OMA.S_mo_364760.main := by
  refine ⟨?_, ?_, realize⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [InFlatFamily]
    · simp [InFlatFamily, Polynomial.coeff_one]
    · simp [InFlatFamily, famT]
    · simp [InFlatFamily, famX, Polynomial.coeff_X_pow]
    · simp [InFlatFamily, famY, Polynomial.coeff_X_pow]
    · simp [InFlatFamily, famZ]
    · intro p q hp hq
      unfold InFlatFamily at hp hq
      refine ⟨?_, ?_, ff_mul p q hp hq⟩
      · simp [InFlatFamily, hp, hq]
      · simp [InFlatFamily, hp]
    · simp only [famX, famY]; ring
    · simp only [famT, famX, famY, famZ]; ring
    · simp only [famT, famX, famY, famZ]; ring
    · simp only [famT, famY, famZ]; ring
    · intro p hp h
      have hT : famT ≠ 0 := by simp [famT, Polynomial.X_ne_zero]
      exact (mul_eq_zero.mp h).resolve_left hT
    · intro p q hp hq
      refine ⟨proj_cusp p hp, ?_, ker_t p hp⟩
      rw [proj_mul, nilp_mul p q hp hq]
      rfl
    · exact exists_lift
    · simp [specFiberProj, famZ]
    · simp [specFiberNilp, famZ]
    · simp [specFiberProj, specFiberNilp, famZ, specialFiberMul]
    · simp [specFiberProj, specFiberNilp, famZ, famX, specialFiberMul, Polynomial.coeff_X_pow]
    · simp [specFiberProj, specFiberNilp, famZ, famY, specialFiberMul, Polynomial.coeff_X_pow]
    · intro t0 ht
      exact ⟨gen_surj t0 ht, fun p hp => gen_ker t0 ht p hp⟩
  · intro HK HX0 HC HXt hL hK hC hT
    have hD : ∀ m, h0 (HX0 m) = h0 (HC m) + 1 ∧ h1 (HX0 m) = h1 (HC m) := fun m =>
      dims_les _ _ _ (hL m).some (hK m)
    obtain ⟨⟨hc00, hc10⟩, hcp, hcn⟩ := hC
    obtain ⟨htp, htn⟩ := hT
    obtain ⟨ht00, ht10⟩ := htp 0 le_rfl
    obtain ⟨hx00, hx10⟩ := hD 0
    simp only [mul_zero, zero_add] at ht00
    refine ⟨hD, by omega, by omega, by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
    · intro m
      obtain ⟨hx0, hx1⟩ := hD m
      unfold chi
      rcases lt_trichotomy m 0 with hm | hm | hm
      · obtain ⟨a1, a2⟩ := hcn m (by omega)
        obtain ⟨b1, b2⟩ := htn m (by omega)
        constructor <;> omega
      · subst hm
        constructor <;> omega
      · obtain ⟨a1, a2⟩ := hcp m (by omega)
        obtain ⟨b1, b2⟩ := htp m (by omega)
        constructor <;> omega
    · intro m hm
      obtain ⟨hx0, hx1⟩ := hD m
      obtain ⟨a1, a2⟩ := hcp m hm
      obtain ⟨b1, b2⟩ := htp m (by omega)
      constructor <;> omega
    · intro m hm
      obtain ⟨hx0, hx1⟩ := hD m
      rcases lt_or_eq_of_le hm with hm | hm
      · obtain ⟨a1, a2⟩ := hcn m (by omega)
        obtain ⟨b1, b2⟩ := htn m (by omega)
        constructor <;> omega
      · subst hm
        constructor <;> omega
