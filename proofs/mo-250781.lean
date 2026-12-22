import OMAStatements.S_mo_250781
import Mathlib
-- Credit: @pankajarm
namespace OMA.X210w8C

open OMA.S_mo_250781

lemma card_mul_one (a b : Cardinal) (h : a * b = 1) : a = 1 := by
  have hb : b ≠ 0 := by rintro rfl; simp at h
  have ha : a ≠ 0 := by rintro rfl; simp at h
  have h1 : (1 : Cardinal) ≤ b := Cardinal.one_le_iff_ne_zero.2 hb
  have : a ≤ 1 := by
    calc a = a * 1 := (mul_one a).symm
      _ ≤ a * b := by gcongr
      _ = 1 := h
  rcases Cardinal.le_one_iff.1 this with h0 | h0
  · exact absurd h0 ha
  · exact h0

lemma part1 : ∀ (k : Type) [Field k]
        (Obj : Type) (Hom : Obj → Obj → Type)
        (idHom : ∀ X, Hom X X)
        (compHom : ∀ {X Y Z}, Hom X Y → Hom Y Z → Hom X Z)
        (revHom : ∀ {X Y}, Hom X Y → Hom Y X)
        (tens : Obj → Obj → Obj) (unitObj : Obj) (revObj : Obj → Obj)
        (cylEval : ∀ X, Hom (tens X (revObj X)) unitObj)
        (ZObj : Obj → Type) [∀ X, AddCommGroup (ZObj X)] [∀ X, Module k (ZObj X)]
        (ZUnit : ZObj unitObj ≃ₗ[k] k)
        (ZTens : ∀ X Y, ZObj (tens X Y) ≃ₗ[k] TensorProduct k (ZObj X) (ZObj Y))
        (ZHom : ∀ {X Y}, Hom X Y → ZObj X →ₗ[k] ZObj Y),
      IsLinearFunctor k Hom idHom compHom ZObj ZHom →
      IsCobordismInvariant k Hom idHom compHom revHom ZObj ZHom →
        (∀ {X Y} (f : Hom X Y), Function.Bijective (ZHom f)) ∧
        (∀ X, Module.finrank k (ZObj X) = 1) ∧
        (∀ X, Nonempty (Hom unitObj X) → Nonempty (ZObj X ≃ₗ[k] k)) ∧
        (partitionScalar k Hom unitObj ZObj ZUnit ZHom (idHom unitObj) = 1 ∧
         (∀ w₁ w₂ : Hom unitObj unitObj,
           partitionScalar k Hom unitObj ZObj ZUnit ZHom (compHom w₁ w₂) =
             partitionScalar k Hom unitObj ZObj ZUnit ZHom w₁ *
             partitionScalar k Hom unitObj ZObj ZUnit ZHom w₂) ∧
         (∀ w : Hom unitObj unitObj,
           IsUnit (partitionScalar k Hom unitObj ZObj ZUnit ZHom w) ∧
           partitionScalar k Hom unitObj ZObj ZUnit ZHom (revHom w) *
             partitionScalar k Hom unitObj ZObj ZUnit ZHom w = 1)) := by
  intro k _ Obj Hom idHom compHom revHom tens unitObj revObj cylEval ZObj _ _ ZUnit ZTens ZHom
    hF hC
  obtain ⟨hid, hcomp⟩ := hF
  obtain ⟨hc1, hc2⟩ := hC
  have bij : ∀ {X Y} (f : Hom X Y), Function.Bijective (ZHom f) := by
    intro X Y f
    have e1 := hc1 f
    have e2 := hc2 f
    rw [hcomp, hid] at e1 e2
    constructor
    · intro a b hab
      have := congrArg (ZHom (revHom f)) hab
      have h1 := LinearMap.congr_fun e1 a
      have h2 := LinearMap.congr_fun e1 b
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1 h2
      rw [← h1, ← h2, this]
    · intro b
      refine ⟨ZHom (revHom f) b, ?_⟩
      have h1 := LinearMap.congr_fun e2 b
      simpa using h1
  have ps : ∀ w : Hom unitObj unitObj, ∀ c : k,
      ZUnit (ZHom w (c • ZUnit.symm 1)) = c * partitionScalar k Hom unitObj ZObj ZUnit ZHom w := by
    intro w c
    rw [map_smul, map_smul, smul_eq_mul]
    rfl
  have mulp : ∀ w₁ w₂ : Hom unitObj unitObj,
      partitionScalar k Hom unitObj ZObj ZUnit ZHom (compHom w₁ w₂) =
        partitionScalar k Hom unitObj ZObj ZUnit ZHom w₁ *
        partitionScalar k Hom unitObj ZObj ZUnit ZHom w₂ := by
    intro w₁ w₂
    have : ZHom w₁ (ZUnit.symm 1) =
        partitionScalar k Hom unitObj ZObj ZUnit ZHom w₁ • ZUnit.symm 1 := by
      apply ZUnit.injective
      rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
      rfl
    have hc : partitionScalar k Hom unitObj ZObj ZUnit ZHom (compHom w₁ w₂) =
        ZUnit (ZHom w₂ (ZHom w₁ (ZUnit.symm 1))) := by
      unfold partitionScalar; rw [hcomp]; rfl
    rw [hc, this]
    exact ps w₂ _
  have pid : partitionScalar k Hom unitObj ZObj ZUnit ZHom (idHom unitObj) = 1 := by
    unfold partitionScalar
    rw [hid]
    simp
  refine ⟨bij, ?_, ?_, pid, mulp, ?_⟩
  · intro X
    let e : ZObj (tens X (revObj X)) ≃ₗ[k] ZObj unitObj :=
      LinearEquiv.ofBijective (ZHom (cylEval X)) (bij _)
    let e2 : TensorProduct k (ZObj X) (ZObj (revObj X)) ≃ₗ[k] k :=
      ((ZTens X (revObj X)).symm.trans e).trans ZUnit
    have hr := e2.rank_eq
    rw [rank_tensorProduct', Module.rank_self] at hr
    exact Module.finrank_eq_of_rank_eq (by rw [card_mul_one _ _ hr]; rfl)
  · rintro X ⟨f⟩
    exact ⟨((LinearEquiv.ofBijective (ZHom f) (bij f)).symm).trans ZUnit⟩
  · intro w
    have h : partitionScalar k Hom unitObj ZObj ZUnit ZHom w *
        partitionScalar k Hom unitObj ZObj ZUnit ZHom (revHom w) = 1 := by
      rw [← mulp, ← pid]
      unfold partitionScalar
      rw [hc1 w]
    refine ⟨isUnit_iff_ne_zero.2 (left_ne_zero_of_mul_eq_one h), ?_⟩
    rw [mul_comm]; exact h

theorem solution' : type_of% @OMA.S_mo_250781.main := by
  refine ⟨part1, ?_, ?_, ?_⟩
  · intro k A _ _ _ ε hε
    obtain ⟨h1, h2⟩ := hε
    have am : ∀ a : A, algebraMap k A (ε a) = a := by
      intro a
      rw [Algebra.algebraMap_eq_smul_one]
      exact h1 a
    have ea : ∀ c : k, ε (algebraMap k A c) = c := by
      intro c
      rw [Algebra.algebraMap_eq_smul_one, map_smul, h2, smul_eq_mul, mul_one]
    refine ⟨?_, ?_, am, ea⟩
    · intro a ha
      have := ha 1
      rw [mul_one] at this
      rw [← am a, this, map_zero]
    · refine ⟨AlgEquiv.ofBijective (Algebra.ofId k A) ⟨?_, ?_⟩⟩
      · intro c d hcd
        have := congrArg ε hcd
        simp only [Algebra.ofId_apply] at this
        rwa [ea, ea] at this
      · intro a
        exact ⟨ε a, by simp only [Algebra.ofId_apply]; exact am a⟩
  · intro k _ _
    constructor
    · intro a ha
      have e1 := ha (1, 0)
      have e2 := ha (0, 1)
      change (a * (1, 0)).1 + (a * (1, 0)).2 = 0 at e1
      change (a * (0, 1)).1 + (a * (0, 1)).2 = 0 at e2
      simp at e1 e2
      exact Prod.ext e1 e2
    · rintro ⟨ε, h1, _⟩
      have := h1 (1, 0)
      have a1 := congrArg Prod.fst this
      have a2 := congrArg Prod.snd this
      simp at a1 a2
      rw [a1] at a2
      exact one_ne_zero a2
  · intro k _
    constructor
    · intro a ha
      simpa using ha 1
    · constructor
      · intro a; simp
      · simp

end OMA.X210w8C

theorem OMA.solution : type_of% @OMA.S_mo_250781.main := OMA.X210w8C.solution'
