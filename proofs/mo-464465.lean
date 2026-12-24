import OMAStatements.S_mo_464465
import Mathlib

namespace OMA_H_S
open Polynomial

lemma unit_lift {A : Type*} [CommRing A] (I : Ideal A) (hI : I ≤ Ideal.jacobson ⊥) (x : A)
    (hx : IsUnit (Ideal.Quotient.mk I x)) : IsUnit x := by
  obtain ⟨y, hy⟩ := hx.exists_right_inv
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul, ← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq] at hy
  have := Ideal.mem_jacobson_bot.mp (hI hy) 1
  rw [mul_one, sub_add_cancel] at this
  exact isUnit_of_mul_isUnit_left this

end OMA_H_S

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_464465.main := by
  intro R _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A _ _ I _ p h hp f₀ hu
    have hj : I ≤ Ideal.jacobson ⊥ := HenselianRing.jac
    let g₀ : AdjoinRoot p →ₐ[R] A ⧸ I :=
      f₀.comp (IsScalarTower.toAlgHom R (AdjoinRoot p) (Localization.Away (AdjoinRoot.mk p h)))
    obtain ⟨a₀, ha₀⟩ := Ideal.Quotient.mk_surjective (g₀ (AdjoinRoot.root p))
    have ev : ∀ q : R[X], Ideal.Quotient.mk I (aeval a₀ q) = g₀ (AdjoinRoot.mk p q) := by
      intro q
      have e : (Ideal.Quotient.mkₐ R I).comp (aeval a₀) = g₀.comp (AdjoinRoot.mkₐ p) := by
        apply Polynomial.algHom_ext
        simpa using ha₀
      exact DFunLike.congr_fun e q
    have ev' : ∀ (a : A) (q : R[X]), (q.map (algebraMap R A)).eval a = aeval a q := by
      intro a q
      rw [eval_map, aeval_def]
    have h1 : (p.map (algebraMap R A)).eval a₀ ∈ I := by
      rw [ev', ← Ideal.Quotient.eq_zero_iff_mem, ev, AdjoinRoot.mk_self, map_zero]
    have h2 : IsUnit (Ideal.Quotient.mk I ((p.map (algebraMap R A)).derivative.eval a₀)) := by
      rw [derivative_map, ev', ev]
      exact hu
    obtain ⟨a, ha, haI⟩ := HenselianRing.is_henselian (I := I) _ (hp.map _) a₀ h1 h2
    have haroot : aeval a p = 0 := by
      rw [← ev']
      exact ha
    let g : AdjoinRoot p →ₐ[R] A := AdjoinRoot.liftAlgHom p (Algebra.ofId R A) a (by
      rw [aeval_def] at haroot
      exact haroot)
    have hg : (Ideal.Quotient.mkₐ R I).comp g = g₀ := by
      apply AdjoinRoot.algHom_ext
      simp only [AlgHom.comp_apply, g, AdjoinRoot.liftAlgHom_root, Ideal.Quotient.mkₐ_eq_mk]
      rw [← ha₀, Ideal.Quotient.eq]
      convert haI using 2
      exact AdjoinRoot.liftAlgHom_root _ _ _ _
    have hunit : IsUnit (g (AdjoinRoot.mk p h)) := by
      apply OMA_H_S.unit_lift I hj
      have := DFunLike.congr_fun hg (AdjoinRoot.mk p h)
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at this
      rw [this]
      exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (AdjoinRoot.mk p h)) (AdjoinRoot.mk p h)).map f₀
    have hs : ∀ y : Submonoid.powers (AdjoinRoot.mk p h), IsUnit (g y) := by
      rintro ⟨y, n, rfl⟩
      simp only [map_pow]
      exact hunit.pow n
    let f : Localization.Away (AdjoinRoot.mk p h) →ₐ[R] A :=
      IsLocalization.liftAlgHom (M := Submonoid.powers (AdjoinRoot.mk p h)) (f := g) hs
    refine ⟨f, ?_⟩
    apply IsLocalization.algHom_ext (Submonoid.powers (AdjoinRoot.mk p h))
    apply AlgHom.ext
    intro z
    have := DFunLike.congr_fun hg z
    have e2 : f (algebraMap (AdjoinRoot p) (Localization.Away (AdjoinRoot.mk p h)) z) = g z :=
      IsLocalization.lift_eq _ _
    change Ideal.Quotient.mkₐ R I (f (algebraMap (AdjoinRoot p) (Localization.Away (AdjoinRoot.mk p h)) z)) = _
    rw [e2]
    exact this
  · intro A S _ _ _ _ I _ _
    refine ⟨inferInstance, fun g => ?_⟩
    have le : ∀ n : ℕ, I ^ (n+1) ≤ I ^ n := fun n => Ideal.pow_le_pow_right n.le_succ
    have step : ∀ (n : ℕ) (φ : S →ₐ[R] A ⧸ I ^ (n+1)), ∃ ψ : S →ₐ[R] A ⧸ I ^ (n+2),
        (Ideal.Quotient.factorₐ R (le (n+1))).comp ψ = φ := by
      intro n φ
      have hs : Function.Surjective (Ideal.Quotient.factorₐ R (le (n+1))) :=
        Ideal.Quotient.factor_surjective (le (n+1))
      have hn : IsNilpotent (RingHom.ker (Ideal.Quotient.factorₐ R (le (n+1)) : A ⧸ I^(n+2) →+* A ⧸ I^(n+1))) := by
        have : RingHom.ker (Ideal.Quotient.factorₐ R (le (n+1)) : A ⧸ I^(n+2) →+* A ⧸ I^(n+1))
            = (I^(n+1)).map (Ideal.Quotient.mk (I^(n+2))) :=
          Ideal.Quotient.factor_ker (le (n+1))
        rw [this]
        refine ⟨2, ?_⟩
        rw [← Ideal.map_pow, ← pow_mul, Ideal.zero_eq_bot, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
        exact Ideal.pow_le_pow_right (by omega)
      exact ⟨Algebra.FormallySmooth.liftOfSurjective φ _ hs hn,
        Algebra.FormallySmooth.comp_liftOfSurjective φ _ hs hn⟩
    have e1 : I = I ^ (0+1) := by simp
    let h : ∀ n : ℕ, S →ₐ[R] A ⧸ I ^ (n+1) := fun n =>
      Nat.rec ((Ideal.quotientEquivAlgOfEq R e1).toAlgHom.comp g)
        (fun n φ => Classical.choose (step n φ)) n
    have hh : ∀ n, (Ideal.Quotient.factorₐ R (le (n+1))).comp (h (n+1)) = h n :=
      fun n => Classical.choose_spec (step n (h n))
    let F : ∀ n : ℕ, S →+* A ⧸ I ^ n := fun n =>
      (Ideal.Quotient.factor (le n)).comp (h n).toRingHom
    have hF1 : ∀ n, (Ideal.Quotient.factorPow I n.le_succ).comp (F (n+1)) = F n := by
      intro n
      apply RingHom.ext
      intro s
      have := DFunLike.congr_fun (hh n) s
      change Ideal.Quotient.factor (le n) (Ideal.Quotient.factor (le (n+1)) (h (n+1) s)) = Ideal.Quotient.factor (le n) (h n s)
      rw [← this]
      rfl
    have hF : ∀ {m n : ℕ} (hle : m ≤ n), (Ideal.Quotient.factorPow I hle).comp (F n) = F m := by
      intro m n hle
      induction n, hle using Nat.le_induction with
      | base =>
        apply RingHom.ext
        intro s
        obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (F m s)
        simp [← hx]
      | succ n hmn ih =>
        apply RingHom.ext
        intro s
        have a1 := DFunLike.congr_fun (hF1 n) s
        have b1 := DFunLike.congr_fun ih s
        simp only [RingHom.comp_apply] at a1 b1 ⊢
        rw [← b1, ← a1]
        obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (F (n+1) s)
        rw [← hx]
        simp
    let L := IsAdicComplete.liftRingHom I F hF
    have hL : ∀ n s, Ideal.Quotient.mk (I^n) (L s) = F n s := fun n s =>
      IsAdicComplete.mk_liftRingHom I F hF n s
    have hc : ∀ r : R, L (algebraMap R S r) = algebraMap R A r := by
      intro r
      have : ∀ n, L (algebraMap R S r) - algebraMap R A r ∈ I ^ n := by
        intro n
        rw [← Ideal.Quotient.eq, hL]
        simp only [F, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
        rfl
      rw [← sub_eq_zero]
      apply IsHausdorff.haus (inferInstance : IsHausdorff I A)
      intro n
      rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
      exact this n
    refine ⟨{ L with commutes' := hc }, ?_⟩
    apply AlgHom.ext
    intro s
    have h1 := hL 1 s
    have h2 : F 1 s = Ideal.Quotient.factor (le 1) (h 1 s) := rfl
    have h3 := DFunLike.congr_fun (hh 0) s
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (g s)
    have h4 : h 0 s = Ideal.Quotient.mk (I^(0+1)) x := by
      change Ideal.quotientEquivAlgOfEq R e1 (g s) = _
      rw [← hx]
      rfl
    change Ideal.Quotient.mk I (L s) = g s
    rw [← hx, Ideal.Quotient.eq]
    have h5 : Ideal.Quotient.mk (I^1) (L s) = Ideal.Quotient.mk (I^1) x := by
      rw [h1, h2]
      change Ideal.Quotient.factorₐ R (le 1) (h 1 s) = _
      exact h3.trans h4
    rw [Ideal.Quotient.eq, pow_one] at h5
    exact h5
  · intro A S _ _ _ _ I hI _ g
    have hn : IsNilpotent (RingHom.ker (Ideal.Quotient.mkₐ R I : A →+* A ⧸ I)) := by
      have : RingHom.ker (Ideal.Quotient.mkₐ R I : A →+* A ⧸ I) = I := Ideal.mk_ker
      rwa [this]
    exact ⟨Algebra.FormallySmooth.liftOfSurjective g _ (Ideal.Quotient.mkₐ_surjective R I) hn,
      Algebra.FormallySmooth.comp_liftOfSurjective g _ (Ideal.Quotient.mkₐ_surjective R I) hn⟩
  · intro A _ I _ n v hv
    have hj : I ≤ Ideal.jacobson ⊥ := HenselianRing.jac
    choose w hw using fun i => Ideal.Quotient.mk_surjective (v i)
    refine ⟨w, hw, ?_⟩
    have h1 : (1 : A ⧸ I) ∈ Ideal.span (Set.range v) := by rw [hv]; trivial
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp h1
    choose d hd using fun i => Ideal.Quotient.mk_surjective (c i)
    have hu : IsUnit (∑ i, d i * w i) := by
      apply OMA_H_S.unit_lift I hj
      simp only [map_sum, map_mul, hd, hw, hc]
      exact isUnit_one
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_span_range_iff_exists_fun.mpr ⟨d, rfl⟩) hu
  · refine ⟨X^2 + 1, by monicity!, 2, ?_, ?_, ?_⟩
    · exact Ideal.mem_span_singleton.mpr (by norm_num)
    · apply IsUnit.of_mul_eq_one (Ideal.Quotient.mk _ 4)
      rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span ({5} : Set ℤ))), Ideal.Quotient.eq]
      exact Ideal.mem_span_singleton.mpr (by norm_num [derivative_X_pow])
    · rintro ⟨a, ha⟩
      simp [IsRoot] at ha
      nlinarith [sq_nonneg a]
