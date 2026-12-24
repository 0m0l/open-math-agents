import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Transport for the one root case.  Here `g = (X - e) q` with `q` an irreducible quadratic.
Two algebra maps leave `AdjoinRoot g`: `ψ` (evaluation at `e`, to `K`) and `φ` (to the
quadratic field `K[X]/(q)`).  They are jointly injective, and the idempotent `mk (v q)` of the
Bezout relation separates them, so `O` is `ℚ[T] × O₂` and ideals of `O` are fixed by their two
images.  The first factor is a principal ideal ring.  Finite two-torsion of `ClassGroup O₂`
gives finitely many representatives.
-/

open Polynomial
open scoped Classical nonZeroDivisors

namespace OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3

theorem ideal_le_of_maps {O B₁ B₂ : Type*} [CommRing O] [CommRing B₁] [CommRing B₂]
    (α : O →+* B₁) (β : O →+* B₂) (hinj : ∀ x, α x = 0 → β x = 0 → x = 0)
    (hα : Function.Surjective α) (hβ : Function.Surjective β) (ε : O)
    (h1 : α ε = 1) (h0 : β ε = 0) (I J : Ideal O)
    (hA : I.map α ≤ J.map α) (hB : I.map β ≤ J.map β) : I ≤ J := by
  intro x hx
  obtain ⟨j, hj, hjx⟩ := (Ideal.mem_map_iff_of_surjective α hα).1 (hA (Ideal.mem_map_of_mem α hx))
  obtain ⟨k, hk, hkx⟩ := (Ideal.mem_map_iff_of_surjective β hβ).1 (hB (Ideal.mem_map_of_mem β hx))
  have hx' : x = ε * j + (1 - ε) * k := by
    rw [← sub_eq_zero]
    apply hinj
    · simp only [map_sub, map_add, map_mul, map_one, h1, hjx, one_mul, sub_self, zero_mul,
        add_zero]
    · simp only [map_sub, map_add, map_mul, map_one, h0, hkx, zero_mul, sub_zero, one_mul,
        zero_add, sub_self]
  rw [hx']
  exact J.add_mem (J.mul_mem_left _ hj) (J.mul_mem_left _ hk)

theorem ideal_eq_of_maps {O B₁ B₂ : Type*} [CommRing O] [CommRing B₁] [CommRing B₂]
    (α : O →+* B₁) (β : O →+* B₂) (hinj : ∀ x, α x = 0 → β x = 0 → x = 0)
    (hα : Function.Surjective α) (hβ : Function.Surjective β) (ε : O)
    (h1 : α ε = 1) (h0 : β ε = 0) (I J : Ideal O)
    (hA : I.map α = J.map α) (hB : I.map β = J.map β) : I = J :=
  le_antisymm (ideal_le_of_maps α β hinj hα hβ ε h1 h0 I J hA.le hB.le)
    (ideal_le_of_maps α β hinj hα hβ ε h1 h0 J I hA.ge hB.ge)

theorem map_span_mul {O B : Type*} [CommRing O] [CommRing B] (σ : O →+* B) (x : O)
    (I : Ideal O) : (Ideal.span {x} * I).map σ = Ideal.span {σ x} * I.map σ := by
  rw [Ideal.map_mul, Ideal.map_span, Set.image_singleton]

theorem map_comap_top {O B₁ B₂ : Type*} [CommRing O] [CommRing B₁] [CommRing B₂]
    (α : O →+* B₁) (β : O →+* B₂) (ε : O) (h1 : α ε = 1) (h0 : β ε = 0) (J : Ideal B₂) :
    (J.comap β).map α = ⊤ := by
  rw [Ideal.eq_top_iff_one, ← h1]
  apply Ideal.mem_map_of_mem
  rw [Ideal.mem_comap, h0]
  exact J.zero_mem

theorem final_step {O B₁ B₂ : Type*} [CommRing O] [CommRing B₁] [IsPrincipalIdealRing B₁]
    [CommRing B₂] (α : O →+* B₁) (β : O →+* B₂) (hinj : ∀ x, α x = 0 → β x = 0 → x = 0)
    (hlift : ∀ r s, ∃ x, α x = r ∧ β x = s)
    (a : Ideal O) (z : O) (ha : a ^ 2 = Ideal.span {z}) (hz : α z ≠ 0)
    (J : Ideal B₂) (x y : B₂) (hxy : Ideal.span {x} * J = Ideal.span {y} * a.map β) :
    ∃ f h : O, α f = 1 ∧ β f = y ∧ α h ≠ 0 ∧ β h = x ∧
      Ideal.span {f} * a = Ideal.span {h} * J.comap β := by
  have hα : Function.Surjective α := fun r => (hlift r 0).imp fun _ h => h.1
  have hβ : Function.Surjective β := fun s => (hlift 0 s).imp fun _ h => h.2
  obtain ⟨ε, h1, h0⟩ := hlift 1 0
  set c₁ := Submodule.IsPrincipal.generator (a.map α) with hc₁
  have hspan₁ : Ideal.span {c₁} = a.map α := Ideal.span_singleton_generator _
  have hc₁0 : c₁ ≠ 0 := by
    intro hc0
    have hsq : (a.map α) ^ 2 = Ideal.span {α z} := by
      rw [← Ideal.map_pow, ha, Ideal.map_span, Set.image_singleton]
    have hm : α z ∈ (a.map α) ^ 2 := by rw [hsq]; exact Ideal.subset_span rfl
    rw [← hspan₁, hc0, Ideal.span_singleton_eq_bot.2 rfl] at hm
    have hm' := Ideal.pow_le_self two_ne_zero hm
    rw [Ideal.mem_bot] at hm'
    exact hz hm'
  obtain ⟨f, hf1, hf2⟩ := hlift 1 y
  obtain ⟨h, hh1, hh2⟩ := hlift c₁ x
  refine ⟨f, h, hf1, hf2, by rw [hh1]; exact hc₁0, hh2, ?_⟩
  apply ideal_eq_of_maps α β hinj hα hβ ε h1 h0
  · rw [map_span_mul, map_span_mul, map_comap_top α β ε h1 h0, Ideal.mul_top, hf1, hh1,
      Ideal.span_singleton_one, Ideal.top_mul, hspan₁]
  · rw [map_span_mul, map_span_mul, Ideal.map_comap_of_surjective _ hβ, hf2, hh2, hxy]

theorem core
    (hcls : ∀ (L : Type) [Field L] [Algebra (RatFunc ℚ) L] [Algebra ℚ[X] L]
      [IsScalarTower ℚ[X] (RatFunc ℚ) L] [FiniteDimensional (RatFunc ℚ) L],
      Module.finrank (RatFunc ℚ) L = 2 →
        Set.Finite {c : ClassGroup (integralClosure ℚ[X] L) | c ^ 2 = 1})
    (g : (RatFunc ℚ)[X]) (e : RatFunc ℚ) (q : (RatFunc ℚ)[X]) (hgq : g = (X - C e) * q)
    (hqm : q.Monic) (hq2 : q.natDegree = 2) (hqr : q.roots = 0) :
    ∃ S : Finset (Ideal (integralClosure ℚ[X] (AdjoinRoot g))),
      ∀ (z : integralClosure ℚ[X] (AdjoinRoot g)) (a : Ideal (integralClosure ℚ[X] (AdjoinRoot g))),
        IsUnit (z : AdjoinRoot g) → a ^ 2 = Ideal.span {z} →
        ∃ b ∈ S, ∃ f h : integralClosure ℚ[X] (AdjoinRoot g),
          IsUnit (f : AdjoinRoot g) ∧ IsUnit (h : AdjoinRoot g) ∧
          Ideal.span {f} * a = Ideal.span {h} * b := by
  have hirr : Irreducible q :=
    (hqm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).2 hqr
  have : Fact (Irreducible q) := ⟨hirr⟩
  let : Field (AdjoinRoot q) := AdjoinRoot.instField
  have : FiniteDimensional (RatFunc ℚ) (AdjoinRoot q) :=
    (AdjoinRoot.powerBasis hqm.ne_zero).finite
  have hrank : Module.finrank (RatFunc ℚ) (AdjoinRoot q) = 2 := by
    rw [(AdjoinRoot.powerBasis hqm.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hq2]
  have : IsDedekindDomain (integralClosure ℚ[X] (AdjoinRoot q)) :=
    integralClosure.isDedekindDomain ℚ[X] (RatFunc ℚ) (AdjoinRoot q)
  have hT := hcls (AdjoinRoot q) hrank
  have hcop : IsCoprime (X - C e) q := by
    have : IsCoprime q (X - C e) := (Irreducible.coprime_iff_not_dvd hirr).2 (fun hd => by
      have := Polynomial.natDegree_le_of_dvd hd (X_sub_C_ne_zero e)
      rw [natDegree_X_sub_C, hq2] at this
      omega)
    exact this.symm
  obtain ⟨u, v, huv⟩ := hcop
  have hgψ : g.eval₂ ((IsScalarTower.toAlgHom ℚ[X] (RatFunc ℚ) (RatFunc ℚ) :
      RatFunc ℚ →+* RatFunc ℚ)) e = 0 := by
    rw [hgq, eval₂_mul]
    simp
  have hgφ : g.eval₂ ((IsScalarTower.toAlgHom ℚ[X] (RatFunc ℚ) (AdjoinRoot q) :
      RatFunc ℚ →+* AdjoinRoot q)) (AdjoinRoot.root q) = 0 := by
    rw [hgq, eval₂_mul]
    have : q.eval₂ ((IsScalarTower.toAlgHom ℚ[X] (RatFunc ℚ) (AdjoinRoot q) :
      RatFunc ℚ →+* AdjoinRoot q)) (AdjoinRoot.root q) = 0 := AdjoinRoot.eval₂_root q
    rw [this, mul_zero]
  let ψ : AdjoinRoot g →ₐ[ℚ[X]] RatFunc ℚ := AdjoinRoot.liftAlgHom g _ e hgψ
  let φ : AdjoinRoot g →ₐ[ℚ[X]] AdjoinRoot q := AdjoinRoot.liftAlgHom g _ _ hgφ
  have hψmk : ∀ p, ψ (AdjoinRoot.mk g p) = p.eval e := by
    intro p
    simp only [ψ, AdjoinRoot.liftAlgHom_mk]
    rfl
  have hφmk : ∀ p, φ (AdjoinRoot.mk g p) = AdjoinRoot.mk q p := by
    intro p
    simp only [φ, AdjoinRoot.liftAlgHom_mk]
    rw [← AdjoinRoot.aeval_eq, aeval_def]
    rfl
  have hψof : ∀ r, ψ (AdjoinRoot.of g r) = r := by
    intro r
    simp only [ψ, AdjoinRoot.liftAlgHom_of]
    rfl
  have hφof : ∀ r, φ (AdjoinRoot.of g r) = AdjoinRoot.of q r := by
    intro r
    simp only [φ, AdjoinRoot.liftAlgHom_of]
    rfl
  have hinjA : ∀ w : AdjoinRoot g, ψ w = 0 → φ w = 0 → w = 0 := by
    intro w
    induction w using AdjoinRoot.induction_on with
    | ih p =>
      intro h1 h2
      rw [hψmk] at h1
      rw [hφmk, AdjoinRoot.mk_eq_zero] at h2
      have h1' : (X - C e) ∣ p := dvd_iff_isRoot.2 h1
      rw [AdjoinRoot.mk_eq_zero, hgq]
      exact (IsCoprime.mul_dvd ⟨u, v, huv⟩ h1' h2)
  let ε : AdjoinRoot g := AdjoinRoot.mk g (v * q)
  have hε1 : ψ ε = 1 := by
    have h := congrArg (fun p => p.eval e) huv
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, mul_zero, zero_add,
      eval_one] at h
    simp only [ε, hψmk, eval_mul, h]
  have hε0 : φ ε = 0 := by
    simp only [ε, hφmk, AdjoinRoot.mk_eq_zero]
    exact dvd_mul_left q v
  have hint : ∀ x : AdjoinRoot g, ∀ p₁ p₂ : ℚ[X][X], p₁.Monic → p₂.Monic →
      aeval (ψ x) p₁ = 0 → aeval (φ x) p₂ = 0 → IsIntegral ℚ[X] x := by
    intro x p₁ p₂ hp₁ hp₂ h1 h2
    refine ⟨p₁ * p₂, hp₁.mul hp₂, ?_⟩
    rw [← aeval_def]
    apply hinjA
    · rw [← Polynomial.aeval_algHom_apply, map_mul, h1, zero_mul]
    · rw [← Polynomial.aeval_algHom_apply, map_mul, h2, mul_zero]
  have hint0 : ∀ x : AdjoinRoot g, ψ x = 0 → IsIntegral ℚ[X] (φ x) → IsIntegral ℚ[X] x := by
    intro x h1 h2
    obtain ⟨p₂, hm, hp⟩ := h2
    exact hint x X p₂ (monic_X) hm (by rw [h1, aeval_X]) (by rw [aeval_def]; exact hp)
  have hint1 : ∀ x : AdjoinRoot g, φ x = 0 → IsIntegral ℚ[X] (ψ x) → IsIntegral ℚ[X] x := by
    intro x h2 h1
    obtain ⟨p₁, hm, hp⟩ := h1
    exact hint x p₁ X hm (monic_X) (by rw [aeval_def]; exact hp) (by rw [h2, aeval_X])
  have hεint : IsIntegral ℚ[X] ε :=
    hint ε (X - 1) X (monic_X_sub_C 1) monic_X
      (by rw [hε1]; simp) (by rw [hε0, aeval_X])
  -- the rings
  let α := ψ.mapIntegralClosure
  let β := φ.mapIntegralClosure
  have hαc : ∀ x, (α x : RatFunc ℚ) = ψ (x : AdjoinRoot g) := fun x => rfl
  have hβc : ∀ x, (β x : AdjoinRoot q) = φ (x : AdjoinRoot g) := fun x => rfl
  have hinjO : ∀ x : integralClosure ℚ[X] (AdjoinRoot g),
      α.toRingHom x = 0 → β.toRingHom x = 0 → x = 0 := by
    intro x h1 h2
    apply Subtype.ext
    apply hinjA
    · exact congrArg Subtype.val h1
    · exact congrArg Subtype.val h2
  let εO : integralClosure ℚ[X] (AdjoinRoot g) := ⟨ε, hεint⟩
  have hεO1 : α εO = 1 := Subtype.ext hε1
  have hεO0 : β εO = 0 := Subtype.ext hε0
  have hlift2 : ∀ s : integralClosure ℚ[X] (AdjoinRoot q),
      ∃ x : integralClosure ℚ[X] (AdjoinRoot g), α x = 0 ∧ β x = s := by
    intro s
    obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective (s : AdjoinRoot q)
    have h1 : ψ ((1 - ε) * AdjoinRoot.mk g p) = 0 := by
      rw [map_mul, map_sub, map_one, hε1, sub_self, zero_mul]
    have h2 : φ ((1 - ε) * AdjoinRoot.mk g p) = s := by
      rw [map_mul, map_sub, map_one, hε0, sub_zero, one_mul, hφmk, hp]
    refine ⟨⟨_, hint0 _ h1 (by rw [h2]; exact s.2)⟩, Subtype.ext h1, Subtype.ext h2⟩
  have hlift1 : ∀ r : integralClosure ℚ[X] (RatFunc ℚ),
      ∃ x : integralClosure ℚ[X] (AdjoinRoot g), α x = r ∧ β x = 0 := by
    intro r
    have h1 : ψ (ε * AdjoinRoot.of g (r : RatFunc ℚ)) = r := by
      rw [map_mul, hε1, one_mul, hψof]
    have h2 : φ (ε * AdjoinRoot.of g (r : RatFunc ℚ)) = 0 := by
      rw [map_mul, hε0, zero_mul]
    refine ⟨⟨_, hint1 _ h2 (by rw [h1]; exact r.2)⟩, Subtype.ext h1, Subtype.ext h2⟩
  have hlift : ∀ r s, ∃ x : integralClosure ℚ[X] (AdjoinRoot g), α x = r ∧ β x = s := by
    intro r s
    obtain ⟨x₁, h11, h12⟩ := hlift1 r
    obtain ⟨x₂, h21, h22⟩ := hlift2 s
    exact ⟨x₁ + x₂, by rw [map_add, h11, h21, add_zero], by rw [map_add, h12, h22, zero_add]⟩
  have hαs : Function.Surjective α.toRingHom := fun r => by
    obtain ⟨x, hx, -⟩ := hlift r 0
    exact ⟨x, hx⟩
  have hβs : Function.Surjective β.toRingHom := fun s => by
    obtain ⟨x, -, hx⟩ := hlift 0 s
    exact ⟨x, hx⟩
  have hunit : ∀ w : AdjoinRoot g, ψ w ≠ 0 → φ w ≠ 0 → IsUnit w := by
    intro w h1 h2
    obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective (φ w)⁻¹
    refine isUnit_iff_exists_inv.2 ⟨ε * AdjoinRoot.of g (ψ w)⁻¹ + (1 - ε) * AdjoinRoot.mk g p, ?_⟩
    rw [← sub_eq_zero]
    apply hinjA
    · rw [map_sub, map_mul, map_add, map_mul, map_mul, map_sub, map_one, hε1, hψof, sub_self,
        zero_mul, add_zero, one_mul, mul_inv_cancel₀ h1, sub_self]
    · rw [map_sub, map_mul, map_add, map_mul, map_mul, map_sub, map_one, hε0, hφmk, hp,
        zero_mul, zero_add, sub_zero, one_mul, mul_inv_cancel₀ h2, sub_self]
  -- the first factor is a principal ideal ring
  have hsurj1 : Function.Surjective (algebraMap ℚ[X] (integralClosure ℚ[X] (RatFunc ℚ))) := by
    intro x
    obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℚ[X]) (K := RatFunc ℚ)).1 x.2
    exact ⟨y, Subtype.ext hy⟩
  have : IsPrincipalIdealRing (integralClosure ℚ[X] (RatFunc ℚ)) :=
    IsPrincipalIdealRing.of_surjective _ hsurj1
  -- representatives
  let rep : ClassGroup (integralClosure ℚ[X] (AdjoinRoot q)) →
      Ideal (integralClosure ℚ[X] (AdjoinRoot q)) :=
    fun c => ((ClassGroup.mk0_surjective (R := integralClosure ℚ[X] (AdjoinRoot q)) c).choose : Ideal _)
  have hrep : ∀ c, ClassGroup.mk0 (ClassGroup.mk0_surjective (R := integralClosure ℚ[X] (AdjoinRoot q)) c).choose = c :=
    fun c => (ClassGroup.mk0_surjective (R := integralClosure ℚ[X] (AdjoinRoot q)) c).choose_spec
  refine ⟨hT.toFinset.image (fun c => Ideal.comap β.toRingHom (rep c)), ?_⟩
  intro z a hz ha
  have hz1 : ψ (z : AdjoinRoot g) ≠ 0 := (hz.map ψ).ne_zero
  have hz2 : φ (z : AdjoinRoot g) ≠ 0 := (hz.map φ).ne_zero
  -- second component
  have ha₂ : (a.map β.toRingHom) ^ 2 = Ideal.span {β.toRingHom z} := by
    rw [← Ideal.map_pow, ha, Ideal.map_span, Set.image_singleton]
  have ha₂0 : a.map β.toRingHom ≠ ⊥ := by
    intro h0
    have hm : β.toRingHom z ∈ (a.map β.toRingHom) ^ 2 := by
      rw [ha₂]; exact Ideal.subset_span rfl
    rw [h0] at hm
    have hm' := Ideal.pow_le_self two_ne_zero hm
    rw [Ideal.mem_bot] at hm'
    exact hz2 (congrArg Subtype.val hm')
  let I₂ : (Ideal (integralClosure ℚ[X] (AdjoinRoot q)))⁰ :=
    ⟨a.map β.toRingHom, mem_nonZeroDivisors_of_ne_zero ha₂0⟩
  have hI₂sq : I₂ ^ 2 = ⟨Ideal.span {β.toRingHom z}, by
      rw [← ha₂]; exact pow_mem I₂.2 2⟩ := Subtype.ext (by simp only [SubmonoidClass.coe_pow]; exact ha₂)
  have hc : ClassGroup.mk0 I₂ ^ 2 = 1 := by
    rw [← map_pow, hI₂sq, ClassGroup.mk0_eq_one_iff]
    exact ⟨⟨_, rfl⟩⟩
  have hcT : ClassGroup.mk0 I₂ ∈ hT.toFinset := by
    rw [Set.Finite.mem_toFinset]; exact hc
  obtain ⟨x, y, hx, hy, hxy⟩ := ClassGroup.mk0_eq_mk0_iff.1 ((hrep (ClassGroup.mk0 I₂)).trans rfl)
  -- first component, transported to ℚ[X]
  have hinj1 : Function.Injective (algebraMap ℚ[X] (integralClosure ℚ[X] (RatFunc ℚ))) :=
    fun r s hrs => IsFractionRing.injective ℚ[X] (RatFunc ℚ) (congrArg Subtype.val hrs)
  let e₁ := RingEquiv.ofBijective (algebraMap ℚ[X] (integralClosure ℚ[X] (RatFunc ℚ)))
    ⟨hinj1, hsurj1⟩
  let α' : integralClosure ℚ[X] (AdjoinRoot g) →+* ℚ[X] := e₁.symm.toRingHom.comp α.toRingHom
  have hαe : ∀ w, α.toRingHom w = e₁ (α' w) := fun w => (e₁.apply_symm_apply _).symm
  have hα' : ∀ w : integralClosure ℚ[X] (AdjoinRoot g), ψ (w : AdjoinRoot g) = algebraMap ℚ[X] (RatFunc ℚ) (α' w) := by
    intro w
    have h := congrArg Subtype.val (hαe w)
    exact h
  have hinj' : ∀ w, α' w = 0 → β.toRingHom w = 0 → w = 0 := by
    intro w h1 h2
    apply hinjO w _ h2
    rw [hαe, h1, map_zero]
  have hlift' : ∀ r s, ∃ w, α' w = r ∧ β.toRingHom w = s := by
    intro r s
    obtain ⟨w, h1, h2⟩ := hlift (e₁ r) s
    refine ⟨w, ?_, h2⟩
    change e₁.symm (α.toRingHom w) = r
    have h1' : α.toRingHom w = e₁ r := h1
    rw [h1', e₁.symm_apply_apply]
  have hz1' : α' z ≠ 0 := by
    intro h0
    apply hz1
    rw [hα', h0, map_zero]
  obtain ⟨f, h, hf1, hf2, hh1, hh2, heq⟩ :=
    final_step α' β.toRingHom hinj' hlift' a z ha hz1' _ x y hxy
  refine ⟨Ideal.comap β.toRingHom (rep (ClassGroup.mk0 I₂)),
    Finset.mem_image_of_mem _ hcT, f, h, ?_, ?_, heq⟩
  · apply hunit
    · rw [hα', hf1, map_one]; exact one_ne_zero
    · rw [← hβc]
      intro h0
      apply hy
      rw [← hf2]
      exact Subtype.ext h0
  · apply hunit
    · rw [hα']
      intro h0
      apply hh1
      apply IsFractionRing.injective ℚ[X] (RatFunc ℚ)
      rw [h0, map_zero]
    · rw [← hβc]
      intro h0
      apply hx
      rw [← hh2]
      exact Subtype.ext h0


end OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3

open OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3 in
theorem OMA.solution :
    OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro hcls P hP g hcard
  have hg : g = X ^ 3 + C (OMA.S_arxiv_2009_08622.genericCurve P).a₄ * X +
      C (OMA.S_arxiv_2009_08622.genericCurve P).a₆ := rfl
  have hmon : g.Monic := by rw [hg]; monicity!
  have hdeg : g.natDegree = 3 := by rw [hg]; compute_degree!
  obtain ⟨e, he⟩ := Multiset.card_eq_one.1 hcard
  have hroot : g.IsRoot e :=
    (mem_roots hmon.ne_zero).1 (by rw [he]; exact Multiset.mem_singleton_self e)
  have hgq : g = (X - C e) * (g /ₘ (X - C e)) :=
    ((mul_divByMonic_eq_iff_isRoot).2 hroot).symm
  have hqm : (g /ₘ (X - C e)).Monic :=
    (monic_X_sub_C e).of_mul_monic_left (by rw [← hgq]; exact hmon)
  have hq2 : (g /ₘ (X - C e)).natDegree = 2 := by
    have h := (monic_X_sub_C e).natDegree_mul hqm
    rw [← hgq, hdeg, natDegree_X_sub_C] at h
    omega
  have hqr : (g /ₘ (X - C e)).roots = 0 := by
    have h := roots_mul (p := X - C e) (q := g /ₘ (X - C e)) (by rw [← hgq]; exact hmon.ne_zero)
    rw [← hgq, he, roots_X_sub_C] at h
    have hc := congrArg Multiset.card h
    rw [Multiset.card_add, Multiset.card_singleton] at hc
    exact Multiset.card_eq_zero.1 (by omega)
  exact core hcls g e _ hgq hqm hq2 hqr
