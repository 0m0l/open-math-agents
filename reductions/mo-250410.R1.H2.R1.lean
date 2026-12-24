import OMAReductions.R_mo_250410_R1

-- Reduction mo-250410.R1.H2.R1 of step mo-250410.R1.H2
-- Credit: @qixingyiguan

namespace OMA.R_mo_250410_R1_H2_R1

open OMA.S_mo_250410 (IsRepFinite IsIndecomposable IsPrimitiveIdempotent leftMul)

/- The two obstructions below concern the vertex space E alone.
   One rules out covering E by two cyclic modules. The other says that
   every plane (or smaller space) misses some nonzero cyclic orbit in E
   away from zero. Separate the low-dimensional range where 2 dim A < 30. -/

def H1 : Prop :=
  ∀ (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A] [FiniteDimensional K A],
    Module.finrank K A < 15 →
    (∀ (S : Type) [AddCommGroup S] [Module A S] [Module K S] [IsScalarTower K A S],
      IsSimpleModule A S → Module.finrank K S = 1) →
    IsRepFinite A →
    ∀ (M : Type) [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M],
      Module.Finite A M → IsIndecomposable A M →
      (∃ U V : Submodule A M, ¬ U ≤ V ∧ ¬ V ≤ U) →
      ∀ e : A, IsPrimitiveIdempotent e →
        let E := LinearMap.range (leftMul K (M := M) e)
        (∀ x y : M, ∃ z ∈ E, ∀ a b : A, a • x + b • y ≠ z) →
        (∀ W : Submodule K M, Module.finrank K W ≤ 2 →
          ∃ z ∈ E, z ≠ 0 ∧ ∀ a : A, a • z ∈ W → a • z = 0) →
        Module.finrank K E ≤ 2 * Module.finrank K A

def H2 : Prop :=
  ∀ (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A] [FiniteDimensional K A],
    Module.finrank K A ≥ 15 →
    (∀ (S : Type) [AddCommGroup S] [Module A S] [Module K S] [IsScalarTower K A S],
      IsSimpleModule A S → Module.finrank K S = 1) →
    IsRepFinite A →
    ∀ (M : Type) [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M],
      Module.Finite A M → IsIndecomposable A M →
      (∃ U V : Submodule A M, ¬ U ≤ V ∧ ¬ V ≤ U) →
      ∀ e : A, IsPrimitiveIdempotent e →
        let E := LinearMap.range (leftMul K (M := M) e)
        (∀ x y : M, ∃ z ∈ E, ∀ a b : A, a • x + b • y ≠ z) →
        (∀ W : Submodule K M, Module.finrank K W ≤ 2 →
          ∃ z ∈ E, z ≠ 0 ∧ ∀ a : A, a • z ∈ W → a • z = 0) →
        Module.finrank K E ≤ 2 * Module.finrank K A

section
variable {K A M : Type} [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]
  [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M]
  [FiniteDimensional K M]

/-- A vertex may be covered even when the two elements do not generate M. -/
lemma pair_bound (E : Submodule K M) (x y : M)
    (h : ∀ z ∈ E, ∃ a b : A, a • x + b • y = z) :
    Module.finrank K E ≤ 2 * Module.finrank K A := by
  let f := ((LinearMap.toSpanSingleton A M x).restrictScalars K).coprod
    ((LinearMap.toSpanSingleton A M y).restrictScalars K)
  have hle : E ≤ LinearMap.range f := by
    intro z hz
    obtain ⟨a, b, hab⟩ := h z hz
    exact ⟨(a, b), hab⟩
  calc
    _ ≤ Module.finrank K (LinearMap.range f) := Submodule.finrank_mono hle
    _ ≤ Module.finrank K (A × A) := LinearMap.finrank_range_le f
    _ = _ := by rw [Module.finrank_prod, two_mul]

/-- Project onto W and record the projection of every translate.
    The orbit intersection condition makes this record injective. -/
lemma orbit_bound (E W : Submodule K M)
    (h : ∀ z ∈ E, z ≠ 0 → ∃ a : A, a • z ∈ W ∧ a • z ≠ 0) :
    Module.finrank K E ≤ Module.finrank K A * Module.finrank K W := by
  obtain ⟨p, hp⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  let F : E →ₗ[K] (A →ₗ[K] W) :=
    { toFun := fun x => p.comp ((LinearMap.toSpanSingleton A M (x : M)).restrictScalars K)
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro a
        change p (a • ((x : M) + (y : M))) = p (a • (x : M)) + p (a • (y : M))
        rw [smul_add, map_add]
      map_smul' := by
        intro c x
        apply LinearMap.ext
        intro a
        change p (a • (c • (x : M))) = c • p (a • (x : M))
        rw [smul_comm a c, map_smul] }
  have hi : Function.Injective F := by
    intro x y hxy
    by_contra hne
    have hn : ((x - y : E) : M) ≠ 0 := by
      change (x : M) - (y : M) ≠ 0
      exact sub_ne_zero.mpr (fun eq => hne (Subtype.ext eq))
    obtain ⟨a, ha, hna⟩ := h _ (x - y).property hn
    let w : W := ⟨a • ((x - y : E) : M), ha⟩
    have hw : p (w : M) = w := DFunLike.congr_fun hp w
    have hz : F (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hz' : p (w : M) = 0 := DFunLike.congr_fun hz a
    exact hna (congrArg (fun t : W => (t : M)) (hw.symm.trans hz'))
  have hb := LinearMap.finrank_le_finrank_of_injective hi
  rwa [Module.finrank_linearMap] at hb

end

theorem main : H1 → H2 → OMA.R_mo_250410_R1.H2 := by
  classical
  intro hs hl K _ A _ _ _ hsplit hrep M _ _ _ _ hfin hind hcross e he
  letI : Module.Finite A M := hfin
  letI : Module.Finite K M := Module.Finite.trans A M
  let E := LinearMap.range (leftMul K (M := M) e)
  change Module.finrank K E ≤ 2 * Module.finrank K A
  by_cases hpair : ∀ x y : M, ∃ z ∈ E, ∀ a b : A, a • x + b • y ≠ z
  · by_cases hmiss : ∀ W : Submodule K M, Module.finrank K W ≤ 2 →
        ∃ z ∈ E, z ≠ 0 ∧ ∀ a : A, a • z ∈ W → a • z = 0
    · rcases lt_or_ge (Module.finrank K A) 15 with hd | hd
      · exact hs K A hd hsplit hrep M hfin hind hcross e he hpair hmiss
      · exact hl K A hd hsplit hrep M hfin hind hcross e he hpair hmiss
    · push Not at hmiss
      obtain ⟨W, hw, h⟩ := hmiss
      exact (orbit_bound (A := A) E W h).trans
        ((Nat.mul_le_mul_left _ hw).trans_eq (Nat.mul_comm _ 2))
  · push Not at hpair
    obtain ⟨x, y, h⟩ := hpair
    exact pair_bound (A := A) E x y h

end OMA.R_mo_250410_R1_H2_R1
