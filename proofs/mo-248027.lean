import OMAStatements.S_mo_248027
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_248027.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: TrivSqZeroExt characterization of FormallyUnramified / Smooth / Etale
    intro k A B _ _ _ _ _ _ _
    have hUnram :
        Algebra.FormallyUnramified A B ↔
          ∀ (R M : Type) [CommRing R] [Algebra k R]
            [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]
            [Module k M] [IsScalarTower k R M],
            Function.Injective
              (fun g : B →ₐ[k] TrivSqZeroExt R M =>
                (g.comp (IsScalarTower.toAlgHom k A B),
                 (TrivSqZeroExt.fstHom k R M).comp g)) := by
      constructor
      · intro hU R M _ _ _ _ _ _ _ _ g₁ g₂ hg
        have hcomp : g₁.comp (IsScalarTower.toAlgHom k A B) =
            g₂.comp (IsScalarTower.toAlgHom k A B) := congrArg Prod.fst hg
        have hfst : (TrivSqZeroExt.fstHom k R M).comp g₁ =
            (TrivSqZeroExt.fstHom k R M).comp g₂ := congrArg Prod.snd hg
        let _ : Algebra A (TrivSqZeroExt R M) :=
          (g₁.comp (IsScalarTower.toAlgHom k A B)).toRingHom.toAlgebra
        let g₁A : B →ₐ[A] TrivSqZeroExt R M :=
          { toRingHom := g₁.toRingHom
            commutes' := fun _ => rfl }
        let g₂A : B →ₐ[A] TrivSqZeroExt R M :=
          { toRingHom := g₂.toRingHom
            commutes' := fun a => by
              change g₂ (algebraMap A B a) = g₁ (algebraMap A B a)
              exact (AlgHom.congr_fun hcomp a).symm }
        have hq :
            (Ideal.Quotient.mkₐ A (TrivSqZeroExt.kerIdeal R M)).comp g₁A =
              (Ideal.Quotient.mkₐ A (TrivSqZeroExt.kerIdeal R M)).comp g₂A := by
          ext b
          change Ideal.Quotient.mk (TrivSqZeroExt.kerIdeal R M) (g₁ b) =
            Ideal.Quotient.mk (TrivSqZeroExt.kerIdeal R M) (g₂ b)
          rw [Ideal.Quotient.eq, TrivSqZeroExt.kerIdeal, RingHom.mem_ker]
          change (g₁ b - g₂ b).fst = 0
          rw [TrivSqZeroExt.fst_sub, sub_eq_zero]
          exact AlgHom.congr_fun hfst b
        have heqA : g₁A = g₂A :=
          Algebra.FormallyUnramified.comp_injective
            (TrivSqZeroExt.kerIdeal R M) (TrivSqZeroExt.kerIdeal_sq R M) hq
        apply AlgHom.ext; intro b
        exact AlgHom.congr_fun heqA b
      · intro hinj
        have hD : (KaehlerDifferential.D A B : B → Ω[B⁄A]) = 0 := by
          letI : Module Bᵐᵒᵖ Ω[B⁄A] :=
            { smul := fun b x => b.unop • x
              one_smul := fun x => one_smul B x
              mul_smul := fun a b x => by
                change (b.unop * a.unop) • x = a.unop • (b.unop • x)
                rw [mul_comm, mul_smul]
              smul_zero := fun b => smul_zero b.unop
              smul_add := fun b x y => smul_add b.unop x y
              add_smul := fun a b x => add_smul a.unop b.unop x
              zero_smul := fun x => zero_smul B x }
          haveI : IsCentralScalar B Ω[B⁄A] := ⟨fun _ _ => rfl⟩
          haveI : IsScalarTower k B Ω[B⁄A] :=
            ⟨fun c b x => by
              rw [Algebra.smul_def, mul_smul, IsScalarTower.algebraMap_apply k A B c,
                  algebraMap_smul, algebraMap_smul]⟩
          let gD : B →ₐ[k] TrivSqZeroExt B Ω[B⁄A] :=
            { toFun := fun b => TrivSqZeroExt.inl b + TrivSqZeroExt.inr (KaehlerDifferential.D A B b)
              map_one' := by
                apply TrivSqZeroExt.ext <;> simp
              map_mul' := fun b₁ b₂ => by
                apply TrivSqZeroExt.ext
                · simp [TrivSqZeroExt.fst_mul]
                · simp [TrivSqZeroExt.snd_mul, Derivation.leibniz]
              map_zero' := by
                apply TrivSqZeroExt.ext <;> simp
              map_add' := fun b₁ b₂ => by
                apply TrivSqZeroExt.ext
                · simp
                · simp [map_add]
              commutes' := fun c => by
                rw [IsScalarTower.algebraMap_apply k A B c, Derivation.map_algebraMap,
                    TrivSqZeroExt.inr_zero, add_zero, ← IsScalarTower.algebraMap_apply k A B c]
                exact (TrivSqZeroExt.inlAlgHom k B Ω[B⁄A]).commutes c }
          let g0 : B →ₐ[k] TrivSqZeroExt B Ω[B⁄A] :=
            TrivSqZeroExt.inlAlgHom k B Ω[B⁄A]
          have hpair :
              (gD.comp (IsScalarTower.toAlgHom k A B),
               (TrivSqZeroExt.fstHom k B Ω[B⁄A]).comp gD) =
              (g0.comp (IsScalarTower.toAlgHom k A B),
               (TrivSqZeroExt.fstHom k B Ω[B⁄A]).comp g0) := by
            apply Prod.ext
            · apply AlgHom.ext; intro a; apply TrivSqZeroExt.ext
              · simp [gD, g0]
              · simp [gD, g0]
            · apply AlgHom.ext; intro b; simp [gD, g0]
          have hEq : gD = g0 := hinj B Ω[B⁄A] hpair
          funext b
          have := congrArg TrivSqZeroExt.snd (AlgHom.congr_fun hEq b)
          simpa [gD, g0] using this
        refine ⟨?_⟩
        refine Subsingleton.intro fun x y => ?_
        have hzero : ∀ z : Ω[B⁄A], z = 0 := by
          intro z
          have hz : z ∈ (⊤ : Submodule B Ω[B⁄A]) := Submodule.mem_top
          rw [← KaehlerDifferential.span_range_derivation] at hz
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
          · rintro _ ⟨b, rfl⟩
            exact congrFun hD b
          · rfl
          · intro u v _ _ hu hv; simp [hu, hv]
          · intro b u _ hu; simp [hu]
        rw [hzero x, hzero y]
    have hSmooth :
        Algebra.FormallySmooth A B →
          ∀ (R M : Type) [CommRing R] [Algebra k R]
            [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]
            [Module k M] [IsScalarTower k R M],
            Function.Surjective
              (fun g : B →ₐ[k] TrivSqZeroExt R M =>
                (⟨(g.comp (IsScalarTower.toAlgHom k A B),
                   (TrivSqZeroExt.fstHom k R M).comp g), rfl⟩ :
                  {p : (A →ₐ[k] TrivSqZeroExt R M) × (B →ₐ[k] R) //
                    (TrivSqZeroExt.fstHom k R M).comp p.1 =
                      p.2.comp (IsScalarTower.toAlgHom k A B)})) := by
      intro hS R M _ _ _ _ _ _ _ _ ⟨⟨h, x⟩, hx⟩
      let _ : Algebra A (TrivSqZeroExt R M) := h.toRingHom.toAlgebra
      let xQ : B →ₐ[A] TrivSqZeroExt R M ⧸ TrivSqZeroExt.kerIdeal R M :=
        { toRingHom :=
            (Ideal.Quotient.mk (TrivSqZeroExt.kerIdeal R M)).comp
              ((TrivSqZeroExt.inlAlgHom k R M).comp x).toRingHom
          commutes' := fun a => by
            change Ideal.Quotient.mk (TrivSqZeroExt.kerIdeal R M)
                (TrivSqZeroExt.inl (x (algebraMap A B a))) =
              Ideal.Quotient.mk (TrivSqZeroExt.kerIdeal R M) (h a)
            rw [Ideal.Quotient.eq, TrivSqZeroExt.kerIdeal, RingHom.mem_ker]
            change (TrivSqZeroExt.inl (x (algebraMap A B a)) - h a).fst = 0
            rw [TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_inl, sub_eq_zero]
            exact (AlgHom.congr_fun hx a).symm }
      obtain ⟨gA, hgA⟩ :=
        Algebra.FormallySmooth.exists_lift (TrivSqZeroExt.kerIdeal R M)
          ⟨2, TrivSqZeroExt.kerIdeal_sq R M⟩ xQ
      let g : B →ₐ[k] TrivSqZeroExt R M :=
        { toRingHom := gA.toRingHom
          commutes' := fun c => by
            change gA (algebraMap k B c) = algebraMap k (TrivSqZeroExt R M) c
            rw [IsScalarTower.algebraMap_apply k A B c, gA.commutes]
            exact h.commutes c }
      refine ⟨g, Subtype.ext (Prod.ext ?_ ?_)⟩
      · apply AlgHom.ext; intro a
        exact gA.commutes a
      · apply AlgHom.ext; intro b
        have hb := AlgHom.congr_fun hgA b
        change Ideal.Quotient.mk (TrivSqZeroExt.kerIdeal R M) (gA b) =
          Ideal.Quotient.mk (TrivSqZeroExt.kerIdeal R M) (TrivSqZeroExt.inl (x b)) at hb
        rw [Ideal.Quotient.eq, TrivSqZeroExt.kerIdeal, RingHom.mem_ker] at hb
        change (gA b - TrivSqZeroExt.inl (x b)).fst = 0 at hb
        rw [TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_inl, sub_eq_zero] at hb
        exact hb
    refine ⟨hUnram, hSmooth, ?_⟩
    intro hE R M _ _ _ _ _ _ _ _
    obtain ⟨hU, hS⟩ :=
      Algebra.FormallyEtale.iff_formallyUnramified_and_formallySmooth.mp hE
    refine ⟨?_, hSmooth hS R M⟩
    intro g₁ g₂ hg
    exact (hUnram.mp hU) R M (congrArg Subtype.val hg)
  · -- Part 2: Counterexample to T_x M ~= T_{f(x)} N x_N M (comment [3])
    intro k _ x
    refine ⟨fun e => ?_⟩
    let g0 : Polynomial k →ₐ[k] DualNumber k := Polynomial.aeval (0 : DualNumber k)
    let g1 : Polynomial k →ₐ[k] DualNumber k := Polynomial.aeval (DualNumber.eps : DualNumber k)
    have hg0 : (TrivSqZeroExt.fstHom k k k).comp g0 = x := by
      apply Polynomial.algHom_ext
      simp [g0, x]
    have hg1 : (TrivSqZeroExt.fstHom k k k).comp g1 = x := by
      apply Polynomial.algHom_ext
      simp [g1, x, DualNumber.fst_eps]
    have hsub : Subsingleton
        {h : k →ₐ[k] DualNumber k //
          (TrivSqZeroExt.fstHom k k k).comp h =
            x.comp (Algebra.ofId k (Polynomial k))} := by
      refine Subsingleton.intro fun a b => Subtype.ext ?_
      exact Subsingleton.elim a.val b.val
    have heq : (⟨g0, hg0⟩ : {g : Polynomial k →ₐ[k] DualNumber k //
        (TrivSqZeroExt.fstHom k k k).comp g = x}) = ⟨g1, hg1⟩ :=
      e.injective (Subsingleton.elim _ _)
    have hval := congrArg (fun p => TrivSqZeroExt.snd (p.val Polynomial.X)) heq
    simp [g0, g1, DualNumber.snd_eps] at hval
  · -- Part 3: Spec Q[X]/(X^2) -> Spec Q[X]/(X^3)
    set I3 : Ideal (Polynomial ℚ) := Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 3}
    set I2 : Ideal (Polynomial ℚ) := Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 2}
    set A := Polynomial ℚ ⧸ I3
    set B := Polynomial ℚ ⧸ I2
    have hle : I3 ≤ I2 := by
      rw [Ideal.span_singleton_le_span_singleton]
      exact ⟨Polynomial.X, by ring⟩
    let φ : A →ₐ[ℚ] B :=
      Ideal.Quotient.liftₐ I3 (Ideal.Quotient.mkₐ ℚ I2) (fun p hp => by
        change Ideal.Quotient.mk I2 p = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact hle hp)
    have hφX : φ (Ideal.Quotient.mk I3 Polynomial.X) = Ideal.Quotient.mk I2 Polynomial.X := rfl
    refine ⟨φ, hφX, fun x => ⟨?_, ?_, ?_⟩⟩
    · -- (a) Bijective on DualNumber Q-tangent spaces at every Q-point
      have hxX : x (Ideal.Quotient.mk I2 Polynomial.X) = 0 := by
        have hsq : x (Ideal.Quotient.mk I2 Polynomial.X) ^ 2 = 0 := by
          rw [← map_pow]
          have hm : (Ideal.Quotient.mk I2 Polynomial.X) ^ 2 = 0 := by
            rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
            exact Ideal.subset_span rfl
          rw [hm, map_zero]
        exact pow_eq_zero_iff (by norm_num : 2 ≠ 0) |>.mp hsq
      constructor
      · intro g₁ g₂ hg
        apply Subtype.ext
        apply AlgHom.ext
        intro b
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
        have heqX : g₁.val (Ideal.Quotient.mk I2 Polynomial.X) =
            g₂.val (Ideal.Quotient.mk I2 Polynomial.X) := by
          have := AlgHom.congr_fun (congrArg Subtype.val hg) (Ideal.Quotient.mk I3 Polynomial.X)
          exact this
        have hcomp : g₁.val.comp (Ideal.Quotient.mkₐ ℚ I2) =
            g₂.val.comp (Ideal.Quotient.mkₐ ℚ I2) := by
          apply Polynomial.algHom_ext
          exact heqX
        exact AlgHom.congr_fun hcomp p
      · intro ⟨h, hh⟩
        set c : ℚ := TrivSqZeroExt.snd (h (Ideal.Quotient.mk I3 Polynomial.X))
        have hhX : h (Ideal.Quotient.mk I3 Polynomial.X) = c • DualNumber.eps := by
          have hfst : TrivSqZeroExt.fst (h (Ideal.Quotient.mk I3 Polynomial.X)) = 0 := by
            have := AlgHom.congr_fun hh (Ideal.Quotient.mk I3 Polynomial.X)
            change TrivSqZeroExt.fst (h (Ideal.Quotient.mk I3 Polynomial.X)) =
              x (φ (Ideal.Quotient.mk I3 Polynomial.X)) at this
            rw [this, hφX, hxX]
          ext
          · simp [hfst, DualNumber.fst_eps]
          · simp [c, DualNumber.snd_eps]
        have hce2 : (c • DualNumber.eps : DualNumber ℚ) ^ 2 = 0 := by
          rw [smul_pow, DualNumber.eps_pow_two, smul_zero]
        let g : B →ₐ[ℚ] DualNumber ℚ :=
          Ideal.Quotient.liftₐ I2 (Polynomial.aeval (c • DualNumber.eps : DualNumber ℚ))
            (fun p hp => by
              rw [Ideal.mem_span_singleton] at hp
              rcases hp with ⟨q, rfl⟩
              simp [map_mul, map_pow, hce2])
        have hg_fst : (TrivSqZeroExt.fstHom ℚ ℚ ℚ).comp g = x := by
          apply AlgHom.ext
          intro b
          obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
          have hcomp :
              ((TrivSqZeroExt.fstHom ℚ ℚ ℚ).comp g).comp (Ideal.Quotient.mkₐ ℚ I2) =
                x.comp (Ideal.Quotient.mkₐ ℚ I2) := by
            apply Polynomial.algHom_ext
            have hgX : g (Ideal.Quotient.mk I2 Polynomial.X) = c • DualNumber.eps := by
              change Ideal.Quotient.lift I2 (Polynomial.aeval (c • DualNumber.eps : DualNumber ℚ)).toRingHom _
                  (Ideal.Quotient.mk I2 Polynomial.X) = c • DualNumber.eps
              simp [Ideal.Quotient.lift_mk]
            change (g (Ideal.Quotient.mk I2 Polynomial.X)).fst = x (Ideal.Quotient.mk I2 Polynomial.X)
            rw [hgX, hxX]; simp [DualNumber.fst_eps]
          exact AlgHom.congr_fun hcomp p
        refine ⟨⟨g, hg_fst⟩, Subtype.ext ?_⟩
        apply AlgHom.ext
        intro a
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
        have hcomp :
            (g.comp φ).comp (Ideal.Quotient.mkₐ ℚ I3) =
              h.comp (Ideal.Quotient.mkₐ ℚ I3) := by
          apply Polynomial.algHom_ext
          change g (Ideal.Quotient.mk I2 Polynomial.X) = h (Ideal.Quotient.mk I3 Polynomial.X)
          have hgX : g (Ideal.Quotient.mk I2 Polynomial.X) = c • DualNumber.eps := by
            change Ideal.Quotient.lift I2 (Polynomial.aeval (c • DualNumber.eps : DualNumber ℚ)).toRingHom _
                (Ideal.Quotient.mk I2 Polynomial.X) = c • DualNumber.eps
            simp [Ideal.Quotient.lift_mk]
          rw [hgX, hhX]
        exact AlgHom.congr_fun hcomp p
    · -- (b) FormallyUnramified, not FormallySmooth, not FormallyEtale
      letI : Algebra A B := φ.toRingHom.toAlgebra
      have hsurj : Function.Surjective φ := by
        intro b
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
        exact ⟨Ideal.Quotient.mk I3 p, rfl⟩
      have hU : Algebra.FormallyUnramified A B :=
        Algebra.FormallyUnramified.of_surjective (AlgHom.id A A |> fun _ =>
          { toRingHom := φ.toRingHom
            commutes' := fun _ => rfl }) hsurj
      have hnotS : ¬ Algebra.FormallySmooth A B := by
        intro hS
        set J : Ideal A := Ideal.span {(Ideal.Quotient.mk I3 Polynomial.X : A) ^ 2}
        have hJ2 : J ^ 2 = ⊥ := by
          rw [sq, Ideal.span_mul_span]
          have hz : ((Ideal.Quotient.mk I3 Polynomial.X : A) ^ 2) *
              ((Ideal.Quotient.mk I3 Polynomial.X : A) ^ 2) = 0 := by
            have h3 : (Ideal.Quotient.mk I3 Polynomial.X : A) ^ 3 = 0 := by
              rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
              exact Ideal.subset_span rfl
            calc (Ideal.Quotient.mk I3 Polynomial.X : A) ^ 2 *
                    (Ideal.Quotient.mk I3 Polynomial.X : A) ^ 2
                = (Ideal.Quotient.mk I3 Polynomial.X : A) ^ 3 *
                    Ideal.Quotient.mk I3 Polynomial.X := by ring
              _ = 0 := by rw [h3, zero_mul]
          rw [Set.singleton_mul_singleton, hz]
          exact Ideal.span_singleton_eq_bot.mpr rfl
        let qB : B →ₐ[A] A ⧸ J :=
          { toRingHom :=
              Ideal.Quotient.lift I2
                ((Ideal.Quotient.mk J).comp (Ideal.Quotient.mk I3))
                (fun p hp => by
                  rw [Ideal.mem_span_singleton] at hp
                  rcases hp with ⟨q, rfl⟩
                  change Ideal.Quotient.mk J (Ideal.Quotient.mk I3 (Polynomial.X ^ 2 * q)) = 0
                  rw [Ideal.Quotient.eq_zero_iff_mem, map_mul]
                  refine J.mul_mem_right _ ?_
                  rw [map_pow]
                  exact Ideal.subset_span rfl)
            commutes' := fun a => by
              obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
              rfl }
        obtain ⟨l, _⟩ := Algebra.FormallySmooth.exists_lift J ⟨2, hJ2⟩ qB
        have hlX : l (Ideal.Quotient.mk I2 Polynomial.X) = Ideal.Quotient.mk I3 Polynomial.X :=
          l.commutes (Ideal.Quotient.mk I3 Polynomial.X)
        have hzero : (Ideal.Quotient.mk I3 Polynomial.X : A) ^ 2 = 0 := by
          rw [← hlX, ← map_pow]
          have h2 : (Ideal.Quotient.mk I2 Polynomial.X : B) ^ 2 = 0 := by
            rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
            exact Ideal.subset_span rfl
          rw [h2, map_zero]
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hzero
        rcases hzero with ⟨q, hq⟩
        have hcoeff := congrArg (fun p : Polynomial ℚ => p.coeff 2) hq
        have hdeg : (Polynomial.X ^ 3 * q).coeff 2 = 0 := by
          rw [Polynomial.coeff_X_pow_mul']
          simp
        rw [Polynomial.coeff_X_pow, if_pos rfl, hdeg] at hcoeff
        norm_num at hcoeff
      have hnotE : ¬ Algebra.FormallyEtale A B := fun hE =>
        hnotS (Algebra.FormallyEtale.iff_formallyUnramified_and_formallySmooth.mp hE).2
      exact ⟨hU, hnotS, hnotE⟩
    · -- (c) Not surjective on DualNumber B-points
      intro hsurj
      set tB : B := Ideal.Quotient.mk I2 Polynomial.X
      have htB2 : tB ^ 2 = 0 := by
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span rfl
      set v : DualNumber B := TrivSqZeroExt.inl tB + DualNumber.eps
      have hv3 : v ^ 3 = 0 := by
        have hvf : v.fst = tB := by
          change (TrivSqZeroExt.inl tB + DualNumber.eps).fst = tB
          rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, DualNumber.fst_eps, add_zero]
        have hvs : v.snd = 1 := by
          change (TrivSqZeroExt.inl tB + DualNumber.eps).snd = 1
          rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, DualNumber.snd_eps, zero_add]
        have hv2f : (v ^ 2).fst = 0 := by
          rw [pow_two, TrivSqZeroExt.fst_mul, hvf, ← pow_two, htB2]
        have hv2s : (v ^ 2).snd = tB + tB := by
          rw [pow_two, TrivSqZeroExt.snd_mul, hvf, hvs, op_smul_eq_smul]
          change tB * 1 + tB * 1 = tB + tB
          simp
        rw [pow_succ]
        apply TrivSqZeroExt.ext
        · rw [TrivSqZeroExt.fst_mul, hv2f, zero_mul]; rfl
        · rw [TrivSqZeroExt.snd_mul, hv2f, hv2s, hvf, hvs, op_smul_eq_smul]
          change (0 : B) * 1 + tB * (tB + tB) = 0
          rw [zero_mul, zero_add, mul_add, ← pow_two, htB2, add_zero]
      let h : A →ₐ[ℚ] DualNumber B :=
        Ideal.Quotient.liftₐ I3 (Polynomial.aeval v) (fun p hp => by
          rw [Ideal.mem_span_singleton] at hp
          rcases hp with ⟨q, rfl⟩
          simp [map_mul, map_pow, hv3])
      have hhX : h (Ideal.Quotient.mk I3 Polynomial.X) = v := by
        change Ideal.Quotient.lift I3 (Polynomial.aeval v).toRingHom _
            (Ideal.Quotient.mk I3 Polynomial.X) = v
        simp [Ideal.Quotient.lift_mk]
      have hcompat :
          (TrivSqZeroExt.fstHom ℚ B B).comp h = (AlgHom.id ℚ B).comp φ := by
        apply AlgHom.ext
        intro a
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
        have hcomp :
            ((TrivSqZeroExt.fstHom ℚ B B).comp h).comp (Ideal.Quotient.mkₐ ℚ I3) =
              ((AlgHom.id ℚ B).comp φ).comp (Ideal.Quotient.mkₐ ℚ I3) := by
          apply Polynomial.algHom_ext
          change (h (Ideal.Quotient.mk I3 Polynomial.X)).fst = φ (Ideal.Quotient.mk I3 Polynomial.X)
          rw [hhX, hφX]
          change (TrivSqZeroExt.inl tB + DualNumber.eps).fst = tB
          rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, DualNumber.fst_eps, add_zero]
        exact AlgHom.congr_fun hcomp p
      obtain ⟨g, hg⟩ := hsurj ⟨(h, AlgHom.id ℚ B), hcompat⟩
      have hg_comp : g.comp φ = h := congrArg (fun p => p.val.1) hg
      have hgX : g tB = v := by
        have := AlgHom.congr_fun hg_comp (Ideal.Quotient.mk I3 Polynomial.X)
        change g (φ (Ideal.Quotient.mk I3 Polynomial.X)) =
          h (Ideal.Quotient.mk I3 Polynomial.X) at this
        rw [hφX, hhX] at this
        exact this
      have hv2_zero : v ^ 2 = 0 := by
        rw [← hgX, ← map_pow, htB2, map_zero]
      have hsnd := congrArg TrivSqZeroExt.snd hv2_zero
      simp [v, sq, DualNumber.fst_eps, DualNumber.snd_eps] at hsnd
      have h2tB : (2 : B) * tB = 0 := by
        rw [two_mul]; exact hsnd
      have h2p : Ideal.Quotient.mk I2 ((2 : Polynomial ℚ) * Polynomial.X) = 0 := by
        rw [map_mul, map_ofNat]; exact h2tB
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h2p
      rcases h2p with ⟨q, hq⟩
      have hc := congrArg (fun p : Polynomial ℚ => p.coeff 1) hq
      have hr : (Polynomial.X ^ 2 * q).coeff 1 = 0 := by
        rw [Polynomial.coeff_X_pow_mul']
        simp
      have hl : ((2 : Polynomial ℚ) * Polynomial.X).coeff 1 = 2 := by
        simp
      rw [hl, hr] at hc
      norm_num at hc
