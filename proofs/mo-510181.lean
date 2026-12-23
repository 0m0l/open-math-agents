import OMAStatements.S_mo_510181
import Mathlib.RingTheory.LocalRing.ResidueField.Instances
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.TensorProduct.Nontrivial

open scoped TensorProduct
open OMA.S_mo_510181

namespace CycleDescent

variable {A B : Type*} [CommRing A] [CommRing B]

lemma dim (p : PrimeSpectrum A) :
    ringKrullDim (A ⧸ p.asIdeal) = ↑(Order.coheight p) := by
  let f := Ideal.Quotient.mk p.asIdeal
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  have e : PrimeSpectrum.comap f ⊥ = p :=
    PrimeSpectrum.ext (Ideal.mk_ker (I := p.asIdeal))
  unfold ringKrullDim
  rw [← Order.coheight_bot_eq_krullDim,
    Order.coheight_eq_of_strictMono _ (RingHom.strictMono_comap_of_surjective hf) _ ⊥, e]
  intro a b h
  have hk : RingHom.ker f ≤ b.asIdeal :=
    le_trans (Ideal.comap_mono (show ⊥ ≤ a.asIdeal from bot_le)) h.le
  let c : PrimeSpectrum (A ⧸ p.asIdeal) :=
    ⟨_, Ideal.map_isPrime_of_surjective hf hk⟩
  have hc : PrimeSpectrum.comap f c = b :=
    PrimeSpectrum.ext ((Ideal.comap_map_of_surjective f hf b.asIdeal).trans (sup_eq_left.mpr hk))
  refine ⟨c, ?_, hc⟩
  rw [← hc] at h
  exact (Ideal.orderEmbeddingOfSurjective f hf).lt_iff_lt.mp h

lemma integral [Algebra A B] [Algebra.IsIntegral A B] :
    PreservesPrimeKrullDim (algebraMap A B) := by
  intro p
  rw [dim, dim]
  congr 1
  refine Order.coheight_eq_of_strictMono _ (fun {x y} h =>
    Ideal.IsIntegral.comap_lt_comap (I := x.asIdeal) (J := y.asIdeal) h) ?_ p
  intro a b h
  obtain ⟨Q, hQ, hp, ho⟩ := Ideal.exists_ideal_over_prime_of_isIntegral b.asIdeal a.asIdeal h.le
  have eq : PrimeSpectrum.comap (algebraMap A B) ⟨Q, hp⟩ = b := PrimeSpectrum.ext ho
  exact ⟨⟨Q, hp⟩, lt_of_le_of_ne hQ (fun he => h.ne (by rw [he, eq])), eq⟩

variable [Algebra A B]

lemma liftPair {T : Type*} [CommRing T] (f g : B →+* T)
    (h : ∀ a, f (algebraMap A B a) = g (algebraMap A B a)) :
    ∃ l : B ⊗[A] B →+* T, l.comp (proj₁ A B) = f ∧ l.comp (proj₂ A B) = g := by
  let := (f.comp (algebraMap A B)).toAlgebra
  let u : B →ₐ[A] T := ⟨f, fun _ => rfl⟩
  let v : B →ₐ[A] T := ⟨g, fun a => (h a).symm⟩
  let l := Algebra.TensorProduct.lift (R := A) u v (fun _ _ => Commute.all _ _)
  refine ⟨l.toRingHom, ?_, ?_⟩
  · ext b
    change l (b ⊗ₜ[A] 1) = u b
    simp [l]
  · ext b
    change l (1 ⊗ₜ[A] b) = v b
    simp [l]

lemma pair {K L M : Type*} [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M]
    (k : A →+* K) (f : B →+* L) (g : B →+* M)
    (hf : ∀ a, algebraMap K L (k a) = f (algebraMap A B a))
    (hg : ∀ a, algebraMap K M (k a) = g (algebraMap A B a)) :
    ∃ z : PrimeSpectrum (B ⊗[A] B),
      (PrimeSpectrum.comap (proj₁ A B) z).asIdeal = RingHom.ker f ∧
      (PrimeSpectrum.comap (proj₂ A B) z).asIdeal = RingHom.ker g := by
  let i : L →ₐ[K] L ⊗[K] M := Algebra.TensorProduct.includeLeft
  let j : M →ₐ[K] L ⊗[K] M := Algebra.TensorProduct.includeRight
  obtain ⟨l, hl, hr⟩ := liftPair (A := A) (i.toRingHom.comp f) (j.toRingHom.comp g)
    (fun a => by simp only [RingHom.comp_apply, ← hf, ← hg, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, AlgHom.commutes])
  obtain ⟨p⟩ := PrimeSpectrum.nonempty_iff_nontrivial.mpr
    (Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain K L M
      (algebraMap K L).injective (algebraMap K M).injective)
  refine ⟨PrimeSpectrum.comap l p, ?_, ?_⟩
  · rw [PrimeSpectrum.comap_asIdeal, PrimeSpectrum.comap_asIdeal, Ideal.comap_comap, hl,
      ← Ideal.comap_comap, Ideal.eq_bot_of_prime (p.asIdeal.comap i.toRingHom)]
    rfl
  · rw [PrimeSpectrum.comap_asIdeal, PrimeSpectrum.comap_asIdeal, Ideal.comap_comap, hr,
      ← Ideal.comap_comap, Ideal.eq_bot_of_prime (p.asIdeal.comap j.toRingHom)]
    rfl

lemma fiber (x y : PrimeSpectrum B)
    (h : PrimeSpectrum.comap (algebraMap A B) x = PrimeSpectrum.comap (algebraMap A B) y) :
    ∃ z : PrimeSpectrum (B ⊗[A] B),
      PrimeSpectrum.comap (proj₁ A B) z = x ∧ PrimeSpectrum.comap (proj₂ A B) z = y := by
  let p := (PrimeSpectrum.comap (algebraMap A B) x).asIdeal
  let := (Ideal.ResidueField.map p x.asIdeal (algebraMap A B) rfl).toAlgebra
  let := (Ideal.ResidueField.map p y.asIdeal (algebraMap A B)
    (congrArg PrimeSpectrum.asIdeal h)).toAlgebra
  obtain ⟨z, hx, hy⟩ := pair (algebraMap A p.ResidueField)
    (algebraMap B x.asIdeal.ResidueField) (algebraMap B y.asIdeal.ResidueField)
    (Ideal.ResidueField.map_algebraMap p x.asIdeal _ rfl)
    (Ideal.ResidueField.map_algebraMap p y.asIdeal _ (congrArg PrimeSpectrum.asIdeal h))
  exact ⟨z, PrimeSpectrum.ext (hx.trans x.asIdeal.ker_algebraMap_residueField),
    PrimeSpectrum.ext (hy.trans y.asIdeal.ker_algebraMap_residueField)⟩

lemma square :
    (proj₁ A B).comp (algebraMap A B) = (proj₂ A B).comp (algebraMap A B) := by
  ext a
  change algebraMap A B a ⊗ₜ[A] (1 : B) = (1 : B) ⊗ₜ[A] algebraMap A B a
  simpa only [Algebra.smul_def, mul_one] using
    (TensorProduct.smul_tmul (R := A) a (1 : B) (1 : B))

lemma rightDim [Algebra.IsIntegral A B] : PreservesPrimeKrullDim (proj₂ A B) := by
  let e := (Algebra.TensorProduct.comm A B B).toRingEquiv
  have hi : (proj₁ A B).IsIntegral := fun x =>
    Algebra.IsIntegral.isIntegral (R := B) x
  have he : e.toRingHom.IsIntegral := RingHom.isIntegral_of_surjective _ e.surjective
  have eq : proj₂ A B = e.toRingHom.comp (proj₁ A B) := by
    ext b
    exact (Algebra.TensorProduct.comm_tmul A b (1 : B)).symm
  have h : (proj₂ A B).IsIntegral := eq.symm ▸ RingHom.IsIntegral.trans _ _ hi he
  let := (proj₂ A B).toAlgebra
  have : Algebra.IsIntegral B (B ⊗[A] B) := ⟨h⟩
  exact integral (A := B) (B := B ⊗[A] B)

end CycleDescent

open CycleDescent

theorem OMA.solution : type_of% @OMA.S_mo_510181.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B _ _ _ q hs hd hf d₁ f₁ d₂ f₂
    let π := comapDimPrime (algebraMap A B) q hd
    have sur : Function.Surjective π := by
      intro p
      obtain ⟨x, hx⟩ := hs p.val
      refine ⟨⟨x, (hd x).trans ?_⟩, Subtype.ext hx⟩
      rw [hx]
      exact p.property
    have inj : Function.Injective (cyclePullback (algebraMap A B) q hd hf) := by
      intro α β h
      ext p
      obtain ⟨x, rfl⟩ := sur p
      exact DFunLike.congr_fun h x
    refine ⟨inj, ?_, ?_⟩
    · intro α
      ext z
      change α (π (comapDimPrime (proj₁ A B) q d₁ z)) =
        α (π (comapDimPrime (proj₂ A B) q d₂ z))
      apply congrArg α
      apply Subtype.ext
      change PrimeSpectrum.comap ((proj₁ A B).comp (algebraMap A B)) z.val =
        PrimeSpectrum.comap ((proj₂ A B).comp (algebraMap A B)) z.val
      rw [square]
    · intro β h
      have constant : ∀ x y, π x = π y → β x = β y := by
        intro x y he
        obtain ⟨z, hx, hy⟩ := fiber (A := A) x.val y.val (congrArg Subtype.val he)
        let w : DimPrime (B ⊗[A] B) q := ⟨z, (d₁ z).trans (by rw [hx]; exact x.property)⟩
        have h₁ : comapDimPrime (proj₁ A B) q d₁ w = x := Subtype.ext hx
        have h₂ : comapDimPrime (proj₂ A B) q d₂ w = y := Subtype.ext hy
        have hw : β (comapDimPrime (proj₁ A B) q d₁ w) =
            β (comapDimPrime (proj₂ A B) q d₂ w) := DFunLike.congr_fun h w
        rwa [h₁, h₂] at hw
      obtain ⟨s, hs'⟩ := sur.hasRightInverse
      let α := Finsupp.comapDomain s β hs'.injective.injOn
      have ha : cyclePullback (algebraMap A B) q hd hf α = β := by
        ext x
        exact constant (s (π x)) x (hs' (π x))
      exact ⟨α, ha, fun _ e => inj (e.trans ha.symm)⟩
  · intro A B _ _ _ _
    refine ⟨integral, ?_, integral (A := B) (B := B ⊗[A] B), rightDim⟩
    intro hi p
    obtain ⟨Q, _, hp, hQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p.asIdeal
      (⊥ : Ideal B) (by rw [Ideal.comap_bot_of_injective _ hi]; exact bot_le)
    exact ⟨⟨Q, hp⟩, PrimeSpectrum.ext hQ⟩
  · intro A B C _ _ _ f g q df ff dg fg di fi dc fc
    refine ⟨?_, ?_, ?_⟩
    · intro α
      ext p
      rfl
    · intro α
      ext p
      rfl
    · intro p₀ p
      change (comapDimPrime f q df p = p₀ →
        (Finsupp.single p₀ (1 : ℤ)) (comapDimPrime f q df p) = 1) ∧
        (comapDimPrime f q df p ≠ p₀ →
        (Finsupp.single p₀ (1 : ℤ)) (comapDimPrime f q df p) = 0)
      exact ⟨fun h => by rw [h, Finsupp.single_eq_same],
        fun h => Finsupp.single_eq_of_ne h⟩
