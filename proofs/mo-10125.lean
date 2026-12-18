import OMAStatements.S_mo_10125

-- Problem: Ring-valued points of locally ringed spaces (MathOverflow 10125)
-- Statement: statements/mo-10125.lean (declaration OMA.S_mo_10125.main)

noncomputable section

namespace Mo10125Proof

universe u

def affinePoint {B R : Type*} [CommRing B] [CommRing R] (p : B →+* R) : Prop :=
  ∀ b, ¬ IsUnit b → IsNilpotent (p b)

open TrivSqZeroExt

private abbrev D := PowerSeries ℚ
private abbrev K := FractionRing D
private abbrev A := TrivSqZeroExt D D
private abbrev B := TrivSqZeroExt D K

private theorem local_extension {M : Type*} [AddCommGroup M] [Module D M]
    [Module Dᵐᵒᵖ M] [IsCentralScalar D M] : IsLocalRing (TrivSqZeroExt D M) where
  isUnit_or_isUnit_of_add_one h := by
    simp only [isUnit_iff_isUnit_fst]
    apply IsLocalRing.isUnit_or_isUnit_of_add_one
    exact congrArg fst h

private def f : A →+* B :=
  (TrivSqZeroExt.map (Algebra.linearMap D K)).toRingHom

private def g : A →+* B :=
  (TrivSqZeroExt.map (0 : D →ₗ[D] K)).toRingHom

private theorem local_map (h : D →ₗ[D] K) :
    IsLocalHom (TrivSqZeroExt.map h).toRingHom where
  map_nonunit a hu := by
    apply (isUnit_iff_isUnit_fst (x := a)).2
    have hunit := (isUnit_iff_isUnit_fst (x := TrivSqZeroExt.map h a)).1 hu
    simpa only [fst_map] using hunit

private theorem maps_ne : f ≠ g := by
  intro he
  have h := congrArg (fun k : A →+* B => (k (inr 1)).snd) he
  simp [f, g] at h

private def t : D := PowerSeries.X

private theorem t_nonunit : ¬ IsUnit (inl t : B) := by
  intro h
  have hunit := (isUnit_inl_iff (R := D) (M := K) (r := t)).1 h
  have hc := (PowerSeries.isUnit_iff_constantCoeff (φ := t)).1 hunit
  simp [t] at hc

private theorem t_nonzero : algebraMap D K t ≠ 0 := by
  intro h
  apply PowerSeries.X_ne_zero (R := ℚ)
  exact (IsFractionRing.injective D K) (h.trans (map_zero (algebraMap D K)).symm)

private theorem kills_second {R : Type u} [CommRing R] (p : B →+* R)
    (hp : affinePoint (B := B) (R := R) p) (k : K) : p (inr k) = 0 := by
  obtain ⟨n, hn⟩ := hp (inl t) t_nonunit
  let b : K := algebraMap D K t ^ n
  have hb : b ≠ 0 := pow_ne_zero _ t_nonzero
  have hd : (inl t : B) ^ n * inr (b⁻¹ * k) = inr k := calc
    _ = inl (t ^ n) * inr (b⁻¹ * k) :=
      congrArg (fun x : B => x * inr (b⁻¹ * k)) (inl_pow t n)
    _ = inr ((t ^ n) • (b⁻¹ * k)) := inl_mul_inr (R := D) (M := K) _ _
    _ = inr k := by
      have hpow : algebraMap D K (t ^ n) = b := map_pow (algebraMap D K) t n
      rw [Algebra.smul_def, hpow, ← mul_assoc, mul_inv_cancel₀ hb, one_mul]
  calc
    p (inr k) = p ((inl t : B) ^ n * inr (b⁻¹ * k)) := congrArg p hd.symm
    _ = p (inl t) ^ n * p (inr (b⁻¹ * k)) :=
      (map_mul p _ _).trans (congrArg (fun x : R => x * p (inr (b⁻¹ * k))) (map_pow p _ _))
    _ = 0 := by rw [hn, zero_mul]

private theorem p_first {R : Type u} [CommRing R] (p : B →+* R)
    (hp : affinePoint (B := B) (R := R) p) (b : B) : p b = p (inl b.fst) := by
  calc
    p b = p (inl b.fst + inr b.snd) := congrArg p (inl_fst_add_inr_snd_eq b).symm
    _ = p (inl b.fst) := by rw [map_add, kills_second p hp, add_zero]

private theorem agrees {R : Type u} [CommRing R] (p : B →+* R)
    (hp : affinePoint (B := B) (R := R) p) : p.comp f = p.comp g := by
  apply RingHom.ext
  intro a
  change p (f a) = p (g a)
  rw [p_first p hp (f a), p_first p hp (g a)]
  simp [f, g]

end Mo10125Proof

open Mo10125Proof in
theorem OMA.solution : type_of% @OMA.S_mo_10125.main := by
  refine ⟨CommRingCat.of A, CommRingCat.of B, local_extension, local_extension, ?_⟩
  refine ⟨f, g, maps_ne, local_map (Algebra.linearMap D K), local_map (0 : D →ₗ[D] K), ?_⟩
  intro R φ hφ
  refine agrees φ (fun b hb => hφ b ?_)
  exact (@IsLocalRing.mem_maximalIdeal B _ local_extension b).2 (mem_nonunits_iff.mpr hb)
