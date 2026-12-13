import OMAStatements.S_mo_134324

open OMA.S_mo_134324
open scoped TensorProduct QuadraticAlgebra

namespace OMA.P_mo_134324

abbrev B := QuadraticAlgebra A (t ^ 3) 0
abbrev L := QuadraticAlgebra K (algebraMap A K (t ^ 3)) 0

lemma nonsquare (z : K) : z ^ 2 ≠ algebraMap A K (t ^ 3) + 0 * z := by
  intro h
  simp only [zero_mul, add_zero] at h
  obtain ⟨x, y, hy, hz⟩ := IsFractionRing.div_surjective A z
  have hy' : y ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hy
  have hyK : algebraMap A K y ≠ 0 := by simpa using (IsFractionRing.injective A K).ne hy'
  rw [← hz, div_pow, div_eq_iff (pow_ne_zero _ hyK), ← map_pow, ← map_pow, ← map_mul] at h
  have he := IsFractionRing.injective A K h
  have ht : t ≠ 0 := PowerSeries.X_ne_zero
  have hx : x ≠ 0 := by
    intro hx
    simp [hx, ht, hy'] at he
  have ox : x.order ≠ ⊤ := PowerSeries.order_eq_top.not.mpr hx
  have oy : y.order ≠ ⊤ := PowerSeries.order_eq_top.not.mpr hy'
  have oyy : y.order + y.order ≠ ⊤ := by simp [oy]
  have hh := congrArg (fun a : A => a.order) he
  change (x^2).order = (t^3 * y^2).order at hh
  rw [PowerSeries.order_mul, show (t^3).order = 3 from PowerSeries.order_X_pow 3]
    at hh
  simp only [pow_two, PowerSeries.order_mul] at hh
  have hnat := congrArg ENat.toNat hh
  rw [ENat.toNat_add ox ox, ENat.toNat_add (by decide : (3 : ℕ∞) ≠ ⊤) oyy,
    ENat.toNat_add oy oy] at hnat
  change x.order.toNat + x.order.toNat = 3 + (y.order.toNat + y.order.toNat) at hnat
  omega

lemma root_sq : (QuadraticAlgebra.omega : B) * QuadraticAlgebra.omega =
    algebraMap A B (t ^ 3) := by
  simp [QuadraticAlgebra.omega_mul_omega_eq_algebraMap]

noncomputable def incl : B →ₐ[A] L where
  toFun z := ⟨algebraMap A K z.re, algebraMap A K z.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp
  commutes' r := by
    change (⟨algebraMap A K r, algebraMap A K 0⟩ : L) = ⟨algebraMap A K r, 0⟩
    simp

lemma incl_injective : Function.Injective incl := by
  intro x y h
  apply QuadraticAlgebra.ext
  · exact IsFractionRing.injective A K (congrArg QuadraticAlgebra.re h)
  · exact IsFractionRing.injective A K (congrArg QuadraticAlgebra.im h)

lemma generic : HasGaloisEtaleGenericFiber B := by
  letI : Fact (∀ z : K, z ^ 2 ≠ algebraMap A K (t ^ 3) + 0 * z) := ⟨nonsquare⟩
  letI : CharZero A := algebraRat.charZero A
  letI : CharZero K := IsFractionRing.charZero_of_isFractionRing (K := K) A
  letI : Algebra.IsQuadraticExtension K L := ⟨QuadraticAlgebra.finrank_eq_two _ _⟩
  letI : Module.Finite K L := QuadraticAlgebra.instFinite _ _
  letI : Module.FinitePresentation K L := Module.finitePresentation_of_finite K L
  letI : Algebra.FormallyEtale K L := Algebra.FormallyEtale.of_isSeparable K L
  let F : K ⊗[A] B →ₐ[K] L := AlgHom.liftEquiv A K B L incl
  let r : K ⊗[A] B := Algebra.TensorProduct.includeRight QuadraticAlgebra.omega
  have hr : r * r = (algebraMap A K (t ^ 3)) • 1 + (0 : K) • r := by
    change Algebra.TensorProduct.includeRight (R := A) (A := K) QuadraticAlgebra.omega *
      Algebra.TensorProduct.includeRight QuadraticAlgebra.omega = _
    rw [← map_mul, root_sq, AlgHom.commutes]
    simp [← Algebra.algebraMap_eq_smul_one, ← IsScalarTower.algebraMap_apply]
  let G : L →ₐ[K] K ⊗[A] B := QuadraticAlgebra.lift ⟨r, hr⟩
  refine ⟨L, inferInstance, inferInstance, ⟨AlgEquiv.ofAlgHom F G ?_ ?_⟩,
    inferInstance, ⟨inferInstance, inferInstance⟩⟩
  · apply QuadraticAlgebra.algHom_ext
    simp [F, G, r, Algebra.TensorProduct.includeRight_apply, incl, QuadraticAlgebra.omega]
  · apply Algebra.TensorProduct.ext_ring
    apply QuadraticAlgebra.algHom_ext
    simp [F, G, r, Algebra.TensorProduct.includeRight_apply, incl, QuadraticAlgebra.omega]

abbrev Q (m : ℕ) := B ⧸ truncIdeal B (m+1)
noncomputable def q (m : ℕ) : B →ₐ[A] Q m := Ideal.Quotient.mkₐ A _
noncomputable def w (m : ℕ) : Q m := q m QuadraticAlgebra.omega

lemma w_sq (m : ℕ) : w m * w m = algebraMap A (Q m) (t ^ 3) := by
  rw [w, ← map_mul, root_sq, AlgHom.commutes]

noncomputable def scale (m : ℕ) (c : A)
    (hc : algebraMap A (Q m) c * w m * (algebraMap A (Q m) c * w m) =
      algebraMap A (Q m) (t ^ 3)) : Q m →ₐ[A] Q m := by
  let f : B →ₐ[A] Q m := QuadraticAlgebra.lift
    ⟨algebraMap A (Q m) c * w m, by simpa [← Algebra.algebraMap_eq_smul_one] using hc⟩
  refine Ideal.Quotient.liftₐ _ f ?_
  intro a ha
  rw [truncIdeal, Ideal.mem_span_singleton] at ha
  obtain ⟨b, rfl⟩ := ha
  have hzero : q m ((algebraMap A B t) ^ (m+1)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  simpa [map_mul, map_pow, AlgHom.commutes] using
    congrArg (fun z : Q m => z * f b) hzero

lemma scale_w (m : ℕ) (c : A) (hc) :
    scale m c hc (w m) = algebraMap A (Q m) c * w m := by
  let z := algebraMap A (Q m) c * w m
  have hz : z * z = (t^3 : A) • (1 : Q m) + (0 : A) • z := by
    simpa [z, ← Algebra.algebraMap_eq_smul_one] using hc
  change (QuadraticAlgebra.lift ⟨z, hz⟩ : B →ₐ[A] Q m) QuadraticAlgebra.omega = z
  simp

lemma scale_cond (m : ℕ) (c : A)
    (h : algebraMap A (Q m) c * algebraMap A (Q m) (t^3) =
      algebraMap A (Q m) (t^3)) :
    algebraMap A (Q m) c * w m * (algebraMap A (Q m) c * w m) =
      algebraMap A (Q m) (t^3) := by
  calc
    _ = algebraMap A (Q m) c * (algebraMap A (Q m) c * (w m * w m)) := by ring
    _ = _ := by rw [w_sq, h, h]

lemma no_div (m : ℕ) :
    ¬ t^(m+1) ∣ (PowerSeries.C (2 : ℚ) : A) + t^m := by
  rintro ⟨b, hb⟩
  have hh := congrArg (PowerSeries.coeff m) hb
  simp [t, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_C, Nat.lt_succ_self] at hh
  split at hh <;> norm_num at hh

lemma nonlift (m : ℕ) :
    ∃ e : Q m ≃ₐ[A] Q m, ¬ LiftsAt B (m+1) e := by
  let u : A := 1 + t^m
  have hu : IsUnit u := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    cases m <;> simp [u, t, pow_succ]
  obtain ⟨v, hv⟩ := hu
  have hzero : (algebraMap A (Q m) t)^(m+1) = 0 := by
    change (q m (algebraMap A B t))^(m+1) = 0
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hfix : algebraMap A (Q m) u * algebraMap A (Q m) (t^3) =
      algebraMap A (Q m) (t^3) := by
    simp only [u, map_add, map_one, map_pow, add_mul, one_mul, add_eq_left, ← pow_add]
    rw [show m + 3 = (m+1)+2 by omega, pow_add, hzero, zero_mul]
  have hfix' : algebraMap A (Q m) (↑v⁻¹ : A) * algebraMap A (Q m) (t^3) =
      algebraMap A (Q m) (t^3) := by
    nth_rw 1 [← hfix]
    rw [← mul_assoc, ← map_mul, ← hv, Units.inv_mul, map_one, one_mul]
  let f := scale m u (scale_cond m u hfix)
  let g := scale m (↑v⁻¹ : A) (scale_cond m _ hfix')
  have hfg : f.comp g = AlgHom.id A (Q m) := by
    apply Ideal.Quotient.algHom_ext
    apply QuadraticAlgebra.algHom_ext
    change f (g (w m)) = w m
    rw [show g (w m) = algebraMap A (Q m) (↑v⁻¹ : A) * w m from scale_w ..,
      map_mul, AlgHom.commutes, show f (w m) = algebraMap A (Q m) u * w m from scale_w ..,
      ← mul_assoc, ← map_mul, ← hv, Units.inv_mul, map_one, one_mul]
  have hgf : g.comp f = AlgHom.id A (Q m) := by
    apply Ideal.Quotient.algHom_ext
    apply QuadraticAlgebra.algHom_ext
    change g (f (w m)) = w m
    rw [show f (w m) = algebraMap A (Q m) u * w m from scale_w ..,
      map_mul, AlgHom.commutes, show g (w m) = algebraMap A (Q m) (↑v⁻¹ : A) * w m from scale_w ..,
      ← mul_assoc, ← map_mul, ← hv, Units.mul_inv, map_one, one_mul]
  let e := AlgEquiv.ofAlgHom f g hfg hgf
  refine ⟨e, ?_⟩
  rintro ⟨F, hF⟩
  letI : Fact (∀ z : K, z ^ 2 ≠ algebraMap A K (t ^ 3) + 0 * z) := ⟨nonsquare⟩
  have hsq : incl (F QuadraticAlgebra.omega) ^ 2 = incl (QuadraticAlgebra.omega : B) ^ 2 := by
    simp only [pow_two, ← map_mul, root_sq, AlgEquiv.commutes]
  have hpm : F QuadraticAlgebra.omega = QuadraticAlgebra.omega ∨
      F QuadraticAlgebra.omega = -QuadraticAlgebra.omega := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact Or.inl (incl_injective h)
    · exact Or.inr (incl_injective (by simpa only [map_neg] using h))
  have hh := hF QuadraticAlgebra.omega
  change q m (F QuadraticAlgebra.omega) = f (w m) at hh
  rw [show f (w m) = algebraMap A (Q m) u * w m from scale_w ..] at hh
  rw [w, ← AlgHom.commutes (q m) u, ← map_mul] at hh
  have hd := Ideal.Quotient.eq.mp hh
  rw [truncIdeal, Ideal.mem_span_singleton, ← map_pow, QuadraticAlgebra.algebraMap_dvd_iff] at hd
  rcases hpm with h | h
  · rw [h] at hd
    have he : ((QuadraticAlgebra.omega : B) - algebraMap A B u * QuadraticAlgebra.omega).im = -(t^m) := by
      simp only [QuadraticAlgebra.im_sub, QuadraticAlgebra.im_mul, QuadraticAlgebra.omega_im,
        QuadraticAlgebra.omega_re, QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im]
      dsimp [u]
      ring
    rw [he] at hd
    have hh' : t^(m+1) ∣ t^m := dvd_neg.mp hd.2
    obtain ⟨b, hb⟩ := hh'
    have hc := congrArg (PowerSeries.coeff m) hb
    simp [t, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow_mul', Nat.lt_succ_self] at hc
  · rw [h] at hd
    have he : (-QuadraticAlgebra.omega - algebraMap A B u * QuadraticAlgebra.omega : B).im =
        -((PowerSeries.C (2 : ℚ) : A) + t^m) := by
      simp only [QuadraticAlgebra.im_sub, QuadraticAlgebra.im_neg, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.omega_im, QuadraticAlgebra.omega_re,
        QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im, map_ofNat]
      dsimp [u]
      ring
    rw [he] at hd
    have hh' : t^(m+1) ∣ (PowerSeries.C (2 : ℚ) : A) + t^m := dvd_neg.mp hd.2
    exact no_div m hh'

end OMA.P_mo_134324

open OMA.P_mo_134324 in
theorem OMA.solution : type_of% @OMA.S_mo_134324.main := by
  refine ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, generic, ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  exact nonlift m
