import OMAStatements.S_mo_213224
import Mathlib

open OMA.S_mo_213224

theorem OMA.solution : type_of% @OMA.S_mo_213224.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R M _ _ _ pi
    exact ⟨LinearMap.ker_eq_bot.symm, (Submodule.ker_mkQ _).symm, Submodule.mkQ_surjective _⟩
  · intro R _ _ r pi hpi
    refine ⟨?_, ?_⟩
    · intro a b hab
      funext i
      have hi : pi * a i = pi * b i := congrFun hab i
      exact mul_left_cancel₀ hpi hi
    · let q : R →ₗ[R] (R ⧸ Ideal.span {pi}) := (Ideal.span {pi}).mkQ
      let φ : (Fin r → R) →ₗ[R] (Fin r → (R ⧸ Ideal.span {pi})) :=
        { toFun := fun v i => q (v i)
          map_add' := fun a b => funext fun i => map_add q (a i) (b i)
          map_smul' := fun c a => funext fun i => map_smul q c (a i) }
      have hsurj : Function.Surjective φ := fun w => by
        have h : ∀ i : Fin r, ∃ x : R, q x = w i := fun i => Submodule.mkQ_surjective _ (w i)
        choose x hx using h
        exact ⟨x, funext hx⟩
      have hker : LinearMap.ker φ = LinearMap.range (mulPi (M := Fin r → R) pi) := by
        ext v
        simp only [LinearMap.mem_ker, LinearMap.mem_range]
        constructor
        · intro hv
          have hd : ∀ i : Fin r, ∃ a : R, pi * a = v i := fun i => by
            have hi : v i ∈ Ideal.span {pi} := by
              have := congrFun hv i
              exact (Submodule.Quotient.mk_eq_zero _).mp this
            obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hi
            exact ⟨a, ha.symm⟩
          choose a ha using hd
          exact ⟨a, funext ha⟩
        · rintro ⟨a, rfl⟩
          funext i
          change q (pi * a i) = 0
          rw [show q (pi * a i) = Ideal.Quotient.mk (Ideal.span {pi}) (pi * a i) from rfl,
            Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.mem_span_singleton.mpr ⟨a i, rfl⟩
      exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (φ.quotKerEquivOfSurjective hsurj)⟩
  · intro K _ r
    simp
  · intro R _ pi h1
    have hkill : ∀ x : R ⧸ Ideal.span {pi}, pi • x = 0 := by
      intro x
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk (Ideal.span {pi}) (pi * a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton.mpr ⟨a, rfl⟩
    refine ⟨?_, hkill, ?_, fun _ x => ⟨0, fun hx => by rw [smul_zero] at hx; exact hx⟩⟩
    · intro hinj
      have h0 : mulPi (M := R ⧸ Ideal.span {pi}) pi 1 = mulPi (M := R ⧸ Ideal.span {pi}) pi 0 := by
        change pi • (1 : R ⧸ Ideal.span {pi}) = pi • (0 : R ⧸ Ideal.span {pi})
        rw [hkill 1, smul_zero]
      have h10 : (1 : R ⧸ Ideal.span {pi}) = 0 := hinj h0
      exact h1 ((Ideal.Quotient.eq_zero_iff_mem).mp h10)
    · refine ⟨fun f g => ?_⟩
      ext m
      have hpi_u : IsUnit (algebraMap R (Localization.Away pi) pi) :=
        IsLocalization.Away.algebraMap_isUnit pi
      obtain ⟨u, hu⟩ := hpi_u
      let m' : Localization.Away pi := (u⁻¹ : (Localization.Away pi)ˣ) * m
      have hm : pi • m' = m := by
        rw [Algebra.smul_def, ← hu]
        change (u : Localization.Away pi) * ((u⁻¹ : (Localization.Away pi)ˣ) * m) = m
        rw [← mul_assoc, Units.mul_inv, one_mul]
      rw [← hm, map_smul, map_smul, hkill (f m'), hkill (g m')]
  · intro Ps Peta hev
    have hsub : Ps - Peta = 0 := by
      by_contra hne
      have hfin : ((Ps - Peta).roots.toFinset : Set ℚ).Finite := Finset.finite_toSet _
      have hinf : (Set.range (Nat.cast : ℕ → ℚ)).Infinite :=
        Set.infinite_range_of_injective Nat.cast_injective
      obtain ⟨q, ⟨n, rfl⟩, hnot⟩ := (hinf.sdiff hfin).nonempty
      have hroot : (Ps - Peta).IsRoot (n : ℚ) := by
        rw [Polynomial.IsRoot, Polynomial.eval_sub, hev n, sub_self]
      exact hnot (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hroot))
    have heq : Ps = Peta := sub_eq_zero.mp hsub
    rw [heq]
    exact ⟨rfl, rfl, rfl⟩
  · intro Hs Heta _ _ _ _ phi pairS pairE hS clS hE clE hh hpair
    rw [← hh, ← hpair clS hS, map_sub, LinearMap.sub_apply, sub_eq_zero]
