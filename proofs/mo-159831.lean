import OMAStatements.S_mo_159831
import Mathlib

open DualNumber TrivSqZeroExt OMA.S_mo_159831

def jMap (k A : Type*) [Field k] [CommRing A] [Algebra k A] : A →ₗ[k] coneRing k A where
  toFun := coneIncl k A
  map_add' a b := by ext <;> simp [coneIncl]
  map_smul' c a := by ext <;> simp [coneIncl]

def sndK (k R : Type*) [Field k] [CommRing R] [Algebra k R] : DualNumber R →ₗ[k] R where
  toFun := snd
  map_add' := snd_add
  map_smul' c x := snd_smul c x

def inrK (k R : Type*) [Field k] [CommRing R] [Algebra k R] : R →ₗ[k] DualNumber R where
  toFun := inr
  map_add' a b := (inr_add R a b)
  map_smul' c x := (inr_smul R c x)

theorem fst_phi_j {k A R : Type*} [Field k] [CommRing A] [Algebra k A] [CommRing R]
    [Algebra k R] (φ : coneRing k A →ₐ[k] DualNumber R) (hφ : φ (coneEps k A) = ε) (b : A) :
    fst (φ (jMap k A b)) = 0 := by
  have h0 : coneEps k A * jMap k A b = 0 := by
    ext <;> simp [coneIncl, coneEps, jMap]
  have h1 := congrArg φ h0
  rw [map_mul, hφ, map_zero] at h1
  have h2 := congrArg snd h1
  simpa [DualNumber.snd_mul] using h2

theorem decomp {k A : Type*} [Field k] [CommRing A] [Algebra k A] (x : coneRing k A) :
    x = algebraMap k (coneRing k A) x.1.1 + jMap k A x.1.2.snd := by
  obtain ⟨⟨c, d⟩, hx⟩ := x
  change algebraMap k A c = d.fst at hx
  ext
  · simp [coneIncl, jMap]
  · simp [coneIncl, jMap, Prod.algebraMap_apply, TrivSqZeroExt.algebraMap_eq_inl', hx]
  · simp [coneIncl, jMap, Prod.algebraMap_apply, TrivSqZeroExt.algebraMap_eq_inl']

theorem phi_formula {k A R : Type*} [Field k] [CommRing A] [Algebra k A] [CommRing R]
    [Algebra k R] (φ : coneRing k A →ₐ[k] DualNumber R) (hφ : φ (coneEps k A) = ε)
    (x : coneRing k A) :
    φ x = algebraMap k (DualNumber R) x.1.1 + inr (snd (φ (jMap k A x.1.2.snd))) := by
  have e : φ x = φ (algebraMap k _ x.1.1 + jMap k A x.1.2.snd) := congrArg φ (decomp x)
  rw [e, map_add, AlgHom.commutes]
  congr 1
  have hf := fst_phi_j φ hφ x.1.2.snd
  ext
  · simp [hf]
  · simp

noncomputable def theEquiv (k A R : Type*) [Field k] [CommRing A] [Algebra k A] [CommRing R]
    [Algebra k R] : {φ : coneRing k A →ₐ[k] DualNumber R // φ (coneEps k A) = ε} ≃
      {y : A →ₗ[k] R // y 1 = 1} := by
  refine {
    toFun := fun φ => ⟨sndK k R ∘ₗ φ.1.toLinearMap ∘ₗ jMap k A, ?_⟩
    invFun := fun y => ⟨AlgHom.ofLinearMap
        ((Algebra.linearMap k (DualNumber R)) ∘ₗ (LinearMap.fst k k (DualNumber A)) ∘ₗ
            (coneRing k A).val.toLinearMap +
          inrK k R ∘ₗ y.1 ∘ₗ
            sndK k A ∘ₗ (LinearMap.snd k k (DualNumber A)) ∘ₗ
            (coneRing k A).val.toLinearMap) ?_ ?_, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · obtain ⟨φ, hφ⟩ := φ
    have : jMap k A 1 = coneEps k A := by ext <;> simp [coneIncl, jMap, coneEps]
    simp [sndK, this, hφ]
  · simp [sndK, inrK]
  · rintro ⟨⟨c, d⟩, hx⟩ ⟨⟨c', d'⟩, hx'⟩
    change algebraMap k A c = d.fst at hx
    change algebraMap k A c' = d'.fst at hx'
    simp [sndK, inrK, ← hx, ← hx', Algebra.smul_def]
    ext <;> simp [Algebra.algebraMap_eq_smul_one]
  · simp [sndK, inrK, coneEps, y.2]
  · rintro ⟨φ, hφ⟩
    apply Subtype.ext
    apply AlgHom.ext
    intro x
    symm
    refine (phi_formula φ hφ x).trans ?_
    rfl
  · rintro ⟨y, hy⟩
    apply Subtype.ext
    apply LinearMap.ext
    intro b
    simp [sndK, inrK, jMap, coneIncl]

theorem OMA.solution : type_of% @OMA.S_mo_159831.main := by
  intro k _ A _ _ R _ _
  have hF : ∀ φ, restr k A R φ = ⇑(theEquiv k A R φ).1 := fun φ => rfl
  refine ⟨?_, ?_⟩
  · intro φ ψ h
    rw [hF, hF] at h
    exact (theEquiv k A R).injective (Subtype.ext (LinearMap.coe_injective h))
  · ext y
    constructor
    · rintro ⟨φ, rfl⟩
      rw [hF]
      exact ⟨(theEquiv k A R φ).1.isLinear, (theEquiv k A R φ).2⟩
    · rintro ⟨hl, h1⟩
      refine ⟨(theEquiv k A R).symm ⟨hl.mk' y, h1⟩, ?_⟩
      rw [hF, Equiv.apply_symm_apply]
      rfl
