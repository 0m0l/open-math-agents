import Mathlib.Topology.Instances.Real.Lemmas

namespace OMA.S_mo_135738

/-!
# Multipointed d-spaces, multipointed Moore d-spaces, and flows (`mo-135738`)

We formalize the three categories and two functors studied in `mo-135738`:
1. **Multipointed d-spaces** (`MultipointedDSpace`, morphisms `DSpaceHom`): a topological space
   `|X|`, a subset of states `X⁰ ⊆ |X|`, and a set `ℙ^top X` of continuous execution paths
   `[0, 1] → |X|` with endpoints in `X⁰`, closed under non-decreasing continuous bijections
   `[0, 1] ≅⁺ [0, 1]` and reparametrized concatenation `[0, 1] ≅⁺ [0, 2] → |X|`.
2. **Multipointed Moore d-spaces** (`MooreDSpace`, morphisms `MooreDSpaceHom`): a topological
   space `|X|`, a subset of states `X⁰ ⊆ |X|`, and a set `ℙ^Moore X` of continuous execution
   paths `[0, ℓ] → |X|` (`ℓ > 0`) with endpoints in `X⁰`, closed under non-decreasing continuous
   bijections `[0, ℓ] ≅⁺ [0, ℓ]` and strict Moore concatenation `[0, ℓ₁ + ℓ₂] → |X|`.
3. **Flows** (`Flow`, morphisms `FlowHom`): a set of states `X⁰`, a topological space
   `ℙ_{α,β} X` of paths for each pair `(α, β)`, and an associative continuous composition
   `∗ : ℙ_{α,β} X × ℙ_{β,γ} X → ℙ_{α,γ} X`.

We prove:
- **Normalization–denormalization adjunction** (Item 4): `N ⊣ D` between `MooreDSpace` and
  `MultipointedDSpace` via a natural bijection `DSpaceHom (normalize X) Y ≃ MooreDSpaceHom X (denormalize Y)`.
- **No right adjoint for the forgetful functor to flows** (Item 5): For every functorial
  topological lift `U : MooreDSpace → Flow` of `( |X|, X⁰, ℙ^Moore X ) ↦ ( X⁰, ℙ^Moore X, ∗ )`,
  `U` fails to preserve coequalizers (hence fails to preserve colimits) and therefore admits no
  right adjoint; moreover, such functorial lifts exist.
-/

/-- A non-decreasing continuous bijection `[0, a] ≅⁺ [0, b]`. -/
structure Reparam (a b : ℝ) where
  toFun : Set.Icc (0 : ℝ) a → Set.Icc (0 : ℝ) b
  continuous_toFun : Continuous toFun
  monotone_toFun : Monotone toFun
  bijective_toFun : Function.Bijective toFun

/-- Composition of reparametrizations. -/
def Reparam.comp {a b c : ℝ} (r₁ : Reparam a b) (r₂ : Reparam b c) : Reparam a c where
  toFun := r₂.toFun ∘ r₁.toFun
  continuous_toFun := r₂.continuous_toFun.comp r₁.continuous_toFun
  monotone_toFun := r₂.monotone_toFun.comp r₁.monotone_toFun
  bijective_toFun := r₂.bijective_toFun.comp r₁.bijective_toFun

/-- Linear scaling reparametrization `[0, a] ≅⁺ [0, b]` for `a, b > 0`. -/
noncomputable def Reparam.scale {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Reparam a b where
  toFun t := ⟨(b / a) * t.1,
    mul_nonneg (div_nonneg hb.le ha.le) t.2.1,
    by
      have h1 : (b / a) * t.1 ≤ (b / a) * a :=
        mul_le_mul_of_nonneg_left t.2.2 (div_nonneg hb.le ha.le)
      rwa [div_mul_cancel₀ b ha.ne'] at h1⟩
  continuous_toFun := (continuous_const.mul continuous_subtype_val).subtype_mk _
  monotone_toFun x y h := mul_le_mul_of_nonneg_left (show x.1 ≤ y.1 from h) (div_nonneg hb.le ha.le)
  bijective_toFun := by
    refine ⟨?_, ?_⟩
    · intro x y h
      have hval : (b / a) * x.1 = (b / a) * y.1 := congrArg Subtype.val h
      have hpos : b / a ≠ 0 := div_ne_zero hb.ne' ha.ne'
      exact Subtype.ext (mul_left_cancel₀ hpos hval)
    · intro y
      refine ⟨⟨(a / b) * y.1,
        mul_nonneg (div_nonneg ha.le hb.le) y.2.1,
        by
          have h1 : (a / b) * y.1 ≤ (a / b) * b :=
            mul_le_mul_of_nonneg_left y.2.2 (div_nonneg ha.le hb.le)
          rwa [div_mul_cancel₀ a hb.ne'] at h1⟩, ?_⟩
      apply Subtype.ext
      change (b / a) * ((a / b) * y.1) = y.1
      rw [← mul_assoc, div_mul_div_comm, mul_comm b a, div_self (mul_ne_zero ha.ne' hb.ne'),
        one_mul]

/-- Concatenation of two reparametrizations `[0, a₁] ≅⁺ [0, b₁]` and `[0, a₂] ≅⁺ [0, b₂]` into
`[0, a₁ + a₂] ≅⁺ [0, b₁ + b₂]`. -/
noncomputable def Reparam.concat {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (r₁ : Reparam a₁ b₁) (r₂ : Reparam a₂ b₂) : Reparam (a₁ + a₂) (b₁ + b₂) :=
  have hr_zero : ∀ {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (r : Reparam u v),
      r.toFun ⟨0, le_rfl, hu⟩ = ⟨0, le_rfl, hv⟩ := by
    intro u v hu hv r
    rcases r.bijective_toFun.2 ⟨0, le_rfl, hv⟩ with ⟨x, hx⟩
    have hle : (r.toFun ⟨0, le_rfl, hu⟩).1 ≤ (r.toFun x).1 := r.monotone_toFun x.2.1
    rw [hx] at hle
    exact Subtype.ext (le_antisymm hle (r.toFun ⟨0, le_rfl, hu⟩).2.1)
  have hr_end : ∀ {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (r : Reparam u v),
      r.toFun ⟨u, hu, le_rfl⟩ = ⟨v, hv, le_rfl⟩ := by
    intro u v hu hv r
    rcases r.bijective_toFun.2 ⟨v, hv, le_rfl⟩ with ⟨x, hx⟩
    have hle : (r.toFun x).1 ≤ (r.toFun ⟨u, hu, le_rfl⟩).1 := r.monotone_toFun x.2.2
    rw [hx] at hle
    exact Subtype.ext (le_antisymm (r.toFun ⟨u, hu, le_rfl⟩).2.2 hle)
  let clampL : Set.Icc (0 : ℝ) (a₁ + a₂) → Set.Icc (0 : ℝ) a₁ :=
    fun t => ⟨min t.1 a₁, le_min t.2.1 ha₁.le, min_le_right _ _⟩
  let clampR : Set.Icc (0 : ℝ) (a₁ + a₂) → Set.Icc (0 : ℝ) a₂ :=
    fun t => ⟨max (t.1 - a₁) 0, le_max_right _ _,
      max_le (sub_le_iff_le_add'.mpr t.2.2) ha₂.le⟩
  let fL : Set.Icc (0 : ℝ) (a₁ + a₂) → Set.Icc (0 : ℝ) (b₁ + b₂) :=
    fun t => ⟨(r₁.toFun (clampL t)).1, (r₁.toFun (clampL t)).2.1,
      (r₁.toFun (clampL t)).2.2.trans (le_add_of_nonneg_right hb₂.le)⟩
  let fR : Set.Icc (0 : ℝ) (a₁ + a₂) → Set.Icc (0 : ℝ) (b₁ + b₂) :=
    fun t => ⟨b₁ + (r₂.toFun (clampR t)).1,
      add_nonneg hb₁.le (r₂.toFun (clampR t)).2.1,
      add_le_add (le_refl b₁) (r₂.toFun (clampR t)).2.2⟩
  let f : Set.Icc (0 : ℝ) (a₁ + a₂) → Set.Icc (0 : ℝ) (b₁ + b₂) :=
    fun t => if t.1 ≤ a₁ then fL t else fR t
  have hcontL : Continuous fL :=
    (continuous_subtype_val.comp
      (r₁.continuous_toFun.comp ((continuous_subtype_val.min continuous_const).subtype_mk _))).subtype_mk _
  have hcontR : Continuous fR :=
    (continuous_const.add (continuous_subtype_val.comp
      (r₂.continuous_toFun.comp
        (((continuous_subtype_val.sub continuous_const).max continuous_const).subtype_mk _)))).subtype_mk _
  have hmatch : ∀ t : Set.Icc (0 : ℝ) (a₁ + a₂), t.1 = a₁ → fL t = fR t := by
    intro t ht
    apply Subtype.ext
    have hcL : clampL t = ⟨a₁, ha₁.le, le_rfl⟩ := by
      apply Subtype.ext; change min t.1 a₁ = a₁; rw [ht, min_self]
    have hcR : clampR t = ⟨0, le_rfl, ha₂.le⟩ := by
      apply Subtype.ext; change max (t.1 - a₁) 0 = 0; rw [ht, sub_self, max_self]
    change (r₁.toFun (clampL t)).1 = b₁ + (r₂.toFun (clampR t)).1
    rw [hcL, hcR, hr_end ha₁.le hb₁.le r₁, hr_zero ha₂.le hb₂.le r₂]
    exact (add_zero b₁).symm
  { toFun := f
    continuous_toFun :=
      Continuous.if_le hcontL hcontR continuous_subtype_val continuous_const hmatch
    monotone_toFun := by
      intro x y hxy
      have hxy' : x.1 ≤ y.1 := hxy
      change (if x.1 ≤ a₁ then fL x else fR x).1 ≤ (if y.1 ≤ a₁ then fL y else fR y).1
      split_ifs with hx hy hy
      · exact r₁.monotone_toFun (min_le_min_right a₁ hxy')
      · exact (r₁.toFun (clampL x)).2.2.trans (le_add_of_nonneg_right (r₂.toFun (clampR y)).2.1)
      · exact False.elim (hx (hxy'.trans hy))
      · exact add_le_add (le_refl b₁)
          (r₂.monotone_toFun (max_le_max_right (0 : ℝ) (sub_le_sub_right hxy' a₁)))
    bijective_toFun := by
      refine ⟨?_, ?_⟩
      · intro x y hxy
        have hval : (if x.1 ≤ a₁ then fL x else fR x).1 = (if y.1 ≤ a₁ then fL y else fR y).1 :=
          congrArg Subtype.val hxy
        split_ifs at hval with hx hy hy
        · have heq := r₁.bijective_toFun.1 (Subtype.ext hval)
          have hm : min x.1 a₁ = min y.1 a₁ := congrArg Subtype.val heq
          rw [min_eq_left hx, min_eq_left hy] at hm
          exact Subtype.ext hm
        · exfalso
          have hygt : 0 < y.1 - a₁ := sub_pos.mpr (lt_of_not_ge hy)
          have hne : clampR y ≠ ⟨0, le_rfl, ha₂.le⟩ := by
            intro hc
            have hv : max (y.1 - a₁) 0 = 0 := congrArg Subtype.val hc
            rw [max_eq_left hygt.le] at hv
            exact hygt.ne' hv
          have hrpos : 0 < (r₂.toFun (clampR y)).1 := by
            refine lt_of_le_of_ne (r₂.toFun (clampR y)).2.1 ?_
            intro hz
            have hrz : r₂.toFun (clampR y) = r₂.toFun ⟨0, le_rfl, ha₂.le⟩ := by
              rw [hr_zero ha₂.le hb₂.le r₂]
              exact Subtype.ext hz.symm
            exact hne (r₂.bijective_toFun.1 hrz)
          have hlt : (fL x).1 < (fR y).1 :=
            lt_of_le_of_lt (r₁.toFun (clampL x)).2.2 (lt_add_of_pos_right b₁ hrpos)
          exact hlt.ne hval
        · exfalso
          have hxgt : 0 < x.1 - a₁ := sub_pos.mpr (lt_of_not_ge hx)
          have hne : clampR x ≠ ⟨0, le_rfl, ha₂.le⟩ := by
            intro hc
            have hv : max (x.1 - a₁) 0 = 0 := congrArg Subtype.val hc
            rw [max_eq_left hxgt.le] at hv
            exact hxgt.ne' hv
          have hrpos : 0 < (r₂.toFun (clampR x)).1 := by
            refine lt_of_le_of_ne (r₂.toFun (clampR x)).2.1 ?_
            intro hz
            have hrz : r₂.toFun (clampR x) = r₂.toFun ⟨0, le_rfl, ha₂.le⟩ := by
              rw [hr_zero ha₂.le hb₂.le r₂]
              exact Subtype.ext hz.symm
            exact hne (r₂.bijective_toFun.1 hrz)
          have hlt : (fL y).1 < (fR x).1 :=
            lt_of_le_of_lt (r₁.toFun (clampL y)).2.2 (lt_add_of_pos_right b₁ hrpos)
          exact hlt.ne' hval
        · have heq := r₂.bijective_toFun.1 (Subtype.ext (add_left_cancel hval))
          have hm : max (x.1 - a₁) 0 = max (y.1 - a₁) 0 := congrArg Subtype.val heq
          have hx0 : 0 ≤ x.1 - a₁ := sub_nonneg.mpr (le_of_not_ge hx)
          have hy0 : 0 ≤ y.1 - a₁ := sub_nonneg.mpr (le_of_not_ge hy)
          rw [max_eq_left hx0, max_eq_left hy0] at hm
          exact Subtype.ext (sub_left_inj.mp hm)
      · intro y
        by_cases hy : y.1 ≤ b₁
        · rcases r₁.bijective_toFun.2 ⟨y.1, y.2.1, hy⟩ with ⟨x, hx⟩
          refine ⟨⟨x.1, x.2.1, x.2.2.trans (le_add_of_nonneg_right ha₂.le)⟩, ?_⟩
          apply Subtype.ext
          change (if x.1 ≤ a₁ then fL _ else fR _).1 = y.1
          rw [if_pos x.2.2]
          have hcL : clampL ⟨x.1, x.2.1, x.2.2.trans (le_add_of_nonneg_right ha₂.le)⟩ = x := by
            apply Subtype.ext; exact min_eq_left x.2.2
          change (r₁.toFun (clampL _)).1 = y.1
          rw [hcL, hx]
        · have hygt : b₁ < y.1 := lt_of_not_ge hy
          rcases r₂.bijective_toFun.2
              ⟨y.1 - b₁, sub_nonneg.mpr hygt.le, sub_le_iff_le_add'.mpr y.2.2⟩ with ⟨x, hx⟩
          have hxpos : 0 < x.1 := by
            refine lt_of_le_of_ne x.2.1 ?_
            intro hz
            have hxz : x = ⟨0, le_rfl, ha₂.le⟩ := Subtype.ext hz.symm
            rw [hxz, hr_zero ha₂.le hb₂.le r₂] at hx
            have h0 : (0 : ℝ) = y.1 - b₁ := congrArg Subtype.val hx
            exact (sub_pos.mpr hygt).ne h0
          refine ⟨⟨a₁ + x.1, add_nonneg ha₁.le x.2.1, add_le_add (le_refl a₁) x.2.2⟩, ?_⟩
          apply Subtype.ext
          change (if a₁ + x.1 ≤ a₁ then fL _ else fR _).1 = y.1
          rw [if_neg (not_le.mpr (lt_add_of_pos_right a₁ hxpos))]
          have hcR : clampR ⟨a₁ + x.1, add_nonneg ha₁.le x.2.1, add_le_add (le_refl a₁) x.2.2⟩ = x := by
            apply Subtype.ext
            change max (a₁ + x.1 - a₁) 0 = x.1
            rw [add_sub_cancel_left, max_eq_left x.2.1]
          change b₁ + (r₂.toFun (clampR _)).1 = y.1
          rw [hcR, hx]
          exact add_sub_cancel b₁ y.1 }

/-- A continuous execution path `[0, 1] → X` in a topological space `X`. -/
structure UnitPath (X : Type) [TopologicalSpace X] where
  toFun : Set.Icc (0 : ℝ) 1 → X
  continuous_toFun : Continuous toFun

/-- Start point of a unit path. -/
def UnitPath.start {X : Type} [TopologicalSpace X] (p : UnitPath X) : X :=
  p.toFun ⟨0, le_rfl, zero_le_one⟩

/-- End point of a unit path. -/
def UnitPath.finish {X : Type} [TopologicalSpace X] (p : UnitPath X) : X :=
  p.toFun ⟨1, zero_le_one, le_rfl⟩

/-- Reparametrization of a unit path along `[0, 1] ≅⁺ [0, 1]`. -/
def UnitPath.reparam {X : Type} [TopologicalSpace X]
    (p : UnitPath X) (r : Reparam 1 1) : UnitPath X where
  toFun := p.toFun ∘ r.toFun
  continuous_toFun := p.continuous_toFun.comp r.continuous_toFun

/-- Post-composition of a unit path with a continuous map. -/
def UnitPath.postcomp {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p : UnitPath X) (f : X → Y) (hf : Continuous f) : UnitPath Y where
  toFun := f ∘ p.toFun
  continuous_toFun := hf.comp p.continuous_toFun

/-- Concatenation of two matching unit paths on `[0, 1 + 1]`, reparametrized along
`r : [0, 1] ≅⁺ [0, 1 + 1]`. -/
noncomputable def concatUnitPath {X : Type} [TopologicalSpace X]
    (p q : UnitPath X) (h : p.finish = q.start) (r : Reparam 1 (1 + 1)) : UnitPath X :=
  let clampL : Set.Icc (0 : ℝ) (1 + 1) → Set.Icc (0 : ℝ) 1 :=
    fun t => ⟨min t.1 1, le_min t.2.1 zero_le_one, min_le_right _ _⟩
  let clampR : Set.Icc (0 : ℝ) (1 + 1) → Set.Icc (0 : ℝ) 1 :=
    fun t => ⟨max (t.1 - 1) 0, le_max_right _ _,
      max_le (sub_le_iff_le_add'.mpr t.2.2) zero_le_one⟩
  let cat : Set.Icc (0 : ℝ) (1 + 1) → X :=
    fun t => if t.1 ≤ 1 then p.toFun (clampL t) else q.toFun (clampR t)
  have hcat : Continuous cat :=
    Continuous.if_le
      (p.continuous_toFun.comp ((continuous_subtype_val.min continuous_const).subtype_mk _))
      (q.continuous_toFun.comp
        (((continuous_subtype_val.sub continuous_const).max continuous_const).subtype_mk _))
      continuous_subtype_val continuous_const
      (fun t ht => by
        have hcL : clampL t = ⟨1, zero_le_one, le_rfl⟩ := by
          apply Subtype.ext; change min t.1 1 = 1; rw [ht, min_self]
        have hcR : clampR t = ⟨0, le_rfl, zero_le_one⟩ := by
          apply Subtype.ext; change max (t.1 - 1) 0 = 0; rw [ht, sub_self, max_self]
        rw [hcL, hcR]
        exact h)
  { toFun := cat ∘ r.toFun
    continuous_toFun := hcat.comp r.continuous_toFun }

/-- A continuous Moore execution path `[0, ℓ] → X` of positive length `ℓ > 0`. -/
structure MoorePath (X : Type) [TopologicalSpace X] where
  len : ℝ
  len_pos : 0 < len
  toFun : Set.Icc (0 : ℝ) len → X
  continuous_toFun : Continuous toFun

/-- Start point of a Moore path. -/
def MoorePath.start {X : Type} [TopologicalSpace X] (p : MoorePath X) : X :=
  p.toFun ⟨0, le_rfl, p.len_pos.le⟩

/-- End point of a Moore path. -/
def MoorePath.finish {X : Type} [TopologicalSpace X] (p : MoorePath X) : X :=
  p.toFun ⟨p.len, p.len_pos.le, le_rfl⟩

/-- Reparametrization of a Moore path along `[0, ℓ] ≅⁺ [0, ℓ]`. -/
def MoorePath.reparam {X : Type} [TopologicalSpace X]
    (p : MoorePath X) (r : Reparam p.len p.len) : MoorePath X where
  len := p.len
  len_pos := p.len_pos
  toFun := p.toFun ∘ r.toFun
  continuous_toFun := p.continuous_toFun.comp r.continuous_toFun

/-- Reparametrization of a Moore path to a unit path along `[0, 1] ≅⁺ [0, p.len]`. -/
def MoorePath.toUnit {X : Type} [TopologicalSpace X]
    (p : MoorePath X) (r : Reparam 1 p.len) : UnitPath X where
  toFun := p.toFun ∘ r.toFun
  continuous_toFun := p.continuous_toFun.comp r.continuous_toFun

/-- Post-composition of a Moore path with a continuous map. -/
def MoorePath.postcomp {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p : MoorePath X) (f : X → Y) (hf : Continuous f) : MoorePath Y where
  len := p.len
  len_pos := p.len_pos
  toFun := f ∘ p.toFun
  continuous_toFun := hf.comp p.continuous_toFun

/-- Strict concatenation of two matching Moore paths of lengths `ℓ₁, ℓ₂` into a Moore path of
length `ℓ₁ + ℓ₂`. -/
noncomputable def concatMoorePath {X : Type} [TopologicalSpace X]
    (p q : MoorePath X) (h : p.finish = q.start) : MoorePath X :=
  let clampL : Set.Icc (0 : ℝ) (p.len + q.len) → Set.Icc (0 : ℝ) p.len :=
    fun t => ⟨min t.1 p.len, le_min t.2.1 p.len_pos.le, min_le_right _ _⟩
  let clampR : Set.Icc (0 : ℝ) (p.len + q.len) → Set.Icc (0 : ℝ) q.len :=
    fun t => ⟨max (t.1 - p.len) 0, le_max_right _ _,
      max_le (sub_le_iff_le_add'.mpr t.2.2) q.len_pos.le⟩
  { len := p.len + q.len
    len_pos := add_pos p.len_pos q.len_pos
    toFun := fun t => if t.1 ≤ p.len then p.toFun (clampL t) else q.toFun (clampR t)
    continuous_toFun :=
      Continuous.if_le
        (p.continuous_toFun.comp ((continuous_subtype_val.min continuous_const).subtype_mk _))
        (q.continuous_toFun.comp
          (((continuous_subtype_val.sub continuous_const).max continuous_const).subtype_mk _))
        continuous_subtype_val continuous_const
        (fun t ht => by
          have hcL : clampL t = ⟨p.len, p.len_pos.le, le_rfl⟩ := by
            apply Subtype.ext; change min t.1 p.len = p.len; rw [ht, min_self]
          have hcR : clampR t = ⟨0, le_rfl, q.len_pos.le⟩ := by
            apply Subtype.ext; change max (t.1 - p.len) 0 = 0; rw [ht, sub_self, max_self]
          rw [hcL, hcR]
          exact h) }

/-- A multipointed d-space (`mo-135738`, item 1). -/
structure MultipointedDSpace where
  Carrier : Type
  top : TopologicalSpace Carrier
  states : Set Carrier
  paths : Set (@UnitPath Carrier top)
  endpoints_mem : ∀ p ∈ paths, p.start ∈ states ∧ p.finish ∈ states
  reparam_closed : ∀ p ∈ paths, ∀ r : Reparam 1 1, p.reparam r ∈ paths
  concat_closed : ∀ p ∈ paths, ∀ q ∈ paths, (h : p.finish = q.start) →
    ∀ r : Reparam 1 (1 + 1), @concatUnitPath Carrier top p q h r ∈ paths

/-- A morphism of multipointed d-spaces. -/
instance (X : MultipointedDSpace) : TopologicalSpace X.Carrier := X.top

structure DSpaceHom (X Y : MultipointedDSpace) where
  toFun : X.Carrier → Y.Carrier
  continuous_toFun : @Continuous X.Carrier Y.Carrier X.top Y.top toFun
  map_states : ∀ x ∈ X.states, toFun x ∈ Y.states
  map_paths : ∀ p ∈ X.paths, @UnitPath.postcomp X.Carrier Y.Carrier X.top Y.top p toFun continuous_toFun ∈ Y.paths

/-- Composition of morphisms of multipointed d-spaces. -/
def DSpaceHom.comp {X Y Z : MultipointedDSpace} (f : DSpaceHom X Y) (g : DSpaceHom Y Z) :
    DSpaceHom X Z where
  toFun := g.toFun ∘ f.toFun
  continuous_toFun := g.continuous_toFun.comp f.continuous_toFun
  map_states _ hx := g.map_states _ (f.map_states _ hx)
  map_paths p hp := g.map_paths _ (f.map_paths p hp)

/-- A multipointed Moore d-space (`mo-135738`, item 3). -/
structure MooreDSpace where
  Carrier : Type
  top : TopologicalSpace Carrier
  states : Set Carrier
  paths : Set (@MoorePath Carrier top)
  endpoints_mem : ∀ p ∈ paths, p.start ∈ states ∧ p.finish ∈ states
  reparam_closed : ∀ p ∈ paths, ∀ r : Reparam p.len p.len, p.reparam r ∈ paths
  concat_closed : ∀ p ∈ paths, ∀ q ∈ paths, (h : p.finish = q.start) →
    @concatMoorePath Carrier top p q h ∈ paths

/-- A morphism of multipointed Moore d-spaces. -/
instance (X : MooreDSpace) : TopologicalSpace X.Carrier := X.top

structure MooreDSpaceHom (X Y : MooreDSpace) where
  toFun : X.Carrier → Y.Carrier
  continuous_toFun : @Continuous X.Carrier Y.Carrier X.top Y.top toFun
  map_states : ∀ x ∈ X.states, toFun x ∈ Y.states
  map_paths : ∀ p ∈ X.paths, @MoorePath.postcomp X.Carrier Y.Carrier X.top Y.top p toFun continuous_toFun ∈ Y.paths

/-- Composition of morphisms of multipointed Moore d-spaces. -/
def MooreDSpaceHom.comp {X Y Z : MooreDSpace} (f : MooreDSpaceHom X Y) (g : MooreDSpaceHom Y Z) :
    MooreDSpaceHom X Z where
  toFun := g.toFun ∘ f.toFun
  continuous_toFun := g.continuous_toFun.comp f.continuous_toFun
  map_states _ hx := g.map_states _ (f.map_states _ hx)
  map_paths p hp := g.map_paths _ (f.map_paths p hp)

/-- The normalization functor `N : MooreDSpace → MultipointedDSpace` (`mo-135738`, item 4). -/
def normalize (X : MooreDSpace) : MultipointedDSpace where
  Carrier := X.Carrier
  top := X.top
  states := X.states
  paths := { q | ∃ p ∈ X.paths, ∃ r : Reparam 1 p.len, q = @MoorePath.toUnit X.Carrier X.top p r }
  endpoints_mem := by
    rintro q ⟨p, hp, r, rfl⟩
    have hr0 : r.toFun ⟨0, le_rfl, zero_le_one⟩ = ⟨0, le_rfl, p.len_pos.le⟩ := by
      rcases r.bijective_toFun.2 ⟨0, le_rfl, p.len_pos.le⟩ with ⟨x, hx⟩
      have hle : (r.toFun ⟨0, le_rfl, zero_le_one⟩).1 ≤ (r.toFun x).1 := r.monotone_toFun x.2.1
      rw [hx] at hle
      exact Subtype.ext (le_antisymm hle (r.toFun ⟨0, le_rfl, zero_le_one⟩).2.1)
    have hr1 : r.toFun ⟨1, zero_le_one, le_rfl⟩ = ⟨p.len, p.len_pos.le, le_rfl⟩ := by
      rcases r.bijective_toFun.2 ⟨p.len, p.len_pos.le, le_rfl⟩ with ⟨x, hx⟩
      have hle : (r.toFun x).1 ≤ (r.toFun ⟨1, zero_le_one, le_rfl⟩).1 := r.monotone_toFun x.2.2
      rw [hx] at hle
      exact Subtype.ext (le_antisymm (r.toFun ⟨1, zero_le_one, le_rfl⟩).2.2 hle)
    have hend := X.endpoints_mem p hp
    exact ⟨by change p.toFun (r.toFun ⟨0, le_rfl, zero_le_one⟩) ∈ X.states; rw [hr0]; exact hend.1,
      by change p.toFun (r.toFun ⟨1, zero_le_one, le_rfl⟩) ∈ X.states; rw [hr1]; exact hend.2⟩
  reparam_closed := by
    rintro q ⟨p, hp, r, rfl⟩ r'
    exact ⟨p, hp, r'.comp r, rfl⟩
  concat_closed := by
    rintro q₁ ⟨p₁, hp₁, r₁, rfl⟩ q₂ ⟨p₂, hp₂, r₂, rfl⟩ h r
    have hr1_end : r₁.toFun ⟨1, zero_le_one, le_rfl⟩ = ⟨p₁.len, p₁.len_pos.le, le_rfl⟩ := by
      rcases r₁.bijective_toFun.2 ⟨p₁.len, p₁.len_pos.le, le_rfl⟩ with ⟨x, hx⟩
      have hle : (r₁.toFun x).1 ≤ (r₁.toFun ⟨1, zero_le_one, le_rfl⟩).1 := r₁.monotone_toFun x.2.2
      rw [hx] at hle
      exact Subtype.ext (le_antisymm (r₁.toFun ⟨1, zero_le_one, le_rfl⟩).2.2 hle)
    have hr2_zero : r₂.toFun ⟨0, le_rfl, zero_le_one⟩ = ⟨0, le_rfl, p₂.len_pos.le⟩ := by
      rcases r₂.bijective_toFun.2 ⟨0, le_rfl, p₂.len_pos.le⟩ with ⟨x, hx⟩
      have hle : (r₂.toFun ⟨0, le_rfl, zero_le_one⟩).1 ≤ (r₂.toFun x).1 := r₂.monotone_toFun x.2.1
      rw [hx] at hle
      exact Subtype.ext (le_antisymm hle (r₂.toFun ⟨0, le_rfl, zero_le_one⟩).2.1)
    have hp_match : p₁.finish = p₂.start := by
      have h' : p₁.toFun (r₁.toFun ⟨1, zero_le_one, le_rfl⟩) =
          p₂.toFun (r₂.toFun ⟨0, le_rfl, zero_le_one⟩) := h
      rwa [hr1_end, hr2_zero] at h'
    let r₁₂ : Reparam (1 + 1) (p₁.len + p₂.len) :=
      Reparam.concat zero_lt_one zero_lt_one p₁.len_pos p₂.len_pos r₁ r₂
    refine ⟨@concatMoorePath X.Carrier X.top p₁ p₂ hp_match, X.concat_closed p₁ hp₁ p₂ hp₂ hp_match, r.comp r₁₂, ?_⟩
    have hU : ∀ {a b : @UnitPath X.Carrier X.top}, a.toFun = b.toFun → a = b := by
      rintro ⟨_, _⟩ ⟨_, _⟩ rfl; rfl
    apply hU
    funext t
    change (if (r.toFun t).1 ≤ 1 then _ else _) =
      (if (r₁₂.toFun (r.toFun t)).1 ≤ p₁.len then _ else _)
    by_cases ht : (r.toFun t).1 ≤ 1
    · have hr12L : (r₁₂.toFun (r.toFun t)).1 =
          (r₁.toFun ⟨min (r.toFun t).1 1, le_min (r.toFun t).2.1 zero_le_one, min_le_right _ _⟩).1 := by
        dsimp only [r₁₂, Reparam.concat]
        rw [if_pos ht]
      have hle : (r₁₂.toFun (r.toFun t)).1 ≤ p₁.len := by
        rw [hr12L]; exact (r₁.toFun _).2.2
      rw [if_pos ht, if_pos hle]
      dsimp only [MoorePath.toUnit, Function.comp]
      congr 1
      apply Subtype.ext
      change (r₁.toFun _).1 = min (r₁₂.toFun (r.toFun t)).1 p₁.len
      rw [hr12L, min_eq_left (r₁.toFun _).2.2]
    · have htgt : 0 < (r.toFun t).1 - 1 := sub_pos.mpr (lt_of_not_ge ht)
      let u2 : Set.Icc (0 : ℝ) 1 := ⟨max ((r.toFun t).1 - 1) 0, le_max_right _ _,
          max_le (sub_le_iff_le_add'.mpr (r.toFun t).2.2) zero_le_one⟩
      have hne : u2 ≠ ⟨0, le_rfl, zero_le_one⟩ := by
        intro hc
        have hv : max ((r.toFun t).1 - 1) 0 = 0 := congrArg Subtype.val hc
        rw [max_eq_left htgt.le] at hv
        exact htgt.ne' hv
      have hr2pos : 0 < (r₂.toFun u2).1 := by
        refine lt_of_le_of_ne (r₂.toFun u2).2.1 ?_
        intro hz
        have hrz : r₂.toFun u2 = r₂.toFun ⟨0, le_rfl, zero_le_one⟩ := by
          rw [hr2_zero]; exact Subtype.ext hz.symm
        exact hne (r₂.bijective_toFun.1 hrz)
      have hr12R : (r₁₂.toFun (r.toFun t)).1 =
          p₁.len + (r₂.toFun ⟨max ((r.toFun t).1 - 1) 0, le_max_right _ _,
            max_le (sub_le_iff_le_add'.mpr (r.toFun t).2.2) zero_le_one⟩).1 := by
        dsimp only [r₁₂, Reparam.concat]
        rw [if_neg ht]
      have hgt : ¬ (r₁₂.toFun (r.toFun t)).1 ≤ p₁.len := by
        rw [hr12R]
        exact not_le.mpr (lt_add_of_pos_right p₁.len hr2pos)
      rw [if_neg ht, if_neg hgt]
      dsimp only [MoorePath.toUnit, Function.comp]
      congr 1
      apply Subtype.ext
      change (r₂.toFun _).1 = max ((r₁₂.toFun (r.toFun t)).1 - p₁.len) 0
      rw [hr12R, add_sub_cancel_left, max_eq_left (r₂.toFun _).2.1]

/-- Action of `normalize` on morphisms. -/
def normalizeMap {X Y : MooreDSpace} (f : MooreDSpaceHom X Y) :
    DSpaceHom (normalize X) (normalize Y) where
  toFun := f.toFun
  continuous_toFun := f.continuous_toFun
  map_states := f.map_states
  map_paths := by
    rintro q ⟨p, hp, r, rfl⟩
    exact ⟨@MoorePath.postcomp X.Carrier Y.Carrier X.top Y.top p f.toFun f.continuous_toFun, f.map_paths p hp, r, rfl⟩

/-- The denormalization functor `D : MultipointedDSpace → MooreDSpace` (`mo-135738`, item 4). -/
def denormalize (Y : MultipointedDSpace) : MooreDSpace where
  Carrier := Y.Carrier
  top := Y.top
  states := Y.states
  paths := { p | ∃ q ∈ Y.paths, ∃ r : Reparam p.len 1, p.toFun = q.toFun ∘ r.toFun }
  endpoints_mem := by
    rintro p ⟨q, hq, r, hfun⟩
    have hr0 : r.toFun ⟨0, le_rfl, p.len_pos.le⟩ = ⟨0, le_rfl, zero_le_one⟩ := by
      rcases r.bijective_toFun.2 ⟨0, le_rfl, zero_le_one⟩ with ⟨x, hx⟩
      have hle : (r.toFun ⟨0, le_rfl, p.len_pos.le⟩).1 ≤ (r.toFun x).1 := r.monotone_toFun x.2.1
      rw [hx] at hle
      exact Subtype.ext (le_antisymm hle (r.toFun ⟨0, le_rfl, p.len_pos.le⟩).2.1)
    have hr1 : r.toFun ⟨p.len, p.len_pos.le, le_rfl⟩ = ⟨1, zero_le_one, le_rfl⟩ := by
      rcases r.bijective_toFun.2 ⟨1, zero_le_one, le_rfl⟩ with ⟨x, hx⟩
      have hle : (r.toFun x).1 ≤ (r.toFun ⟨p.len, p.len_pos.le, le_rfl⟩).1 := r.monotone_toFun x.2.2
      rw [hx] at hle
      exact Subtype.ext (le_antisymm (r.toFun ⟨p.len, p.len_pos.le, le_rfl⟩).2.2 hle)
    have hend := Y.endpoints_mem q hq
    exact ⟨by change p.toFun ⟨0, le_rfl, p.len_pos.le⟩ ∈ Y.states; rw [hfun]; dsimp; rw [hr0]; exact hend.1,
      by change p.toFun ⟨p.len, p.len_pos.le, le_rfl⟩ ∈ Y.states; rw [hfun]; dsimp; rw [hr1]; exact hend.2⟩
  reparam_closed := by
    rintro p ⟨q, hq, r, hfun⟩ r'
    refine ⟨q, hq, r'.comp r, ?_⟩
    funext t
    change p.toFun (r'.toFun t) = q.toFun (r.toFun (r'.toFun t))
    rw [hfun]; rfl
  concat_closed := by
    rintro p₁ ⟨q₁, hq₁, r₁, hfun1⟩ p₂ ⟨q₂, hq₂, r₂, hfun2⟩ h
    have hr1_end : r₁.toFun ⟨p₁.len, p₁.len_pos.le, le_rfl⟩ = ⟨1, zero_le_one, le_rfl⟩ := by
      rcases r₁.bijective_toFun.2 ⟨1, zero_le_one, le_rfl⟩ with ⟨x, hx⟩
      have hle : (r₁.toFun x).1 ≤ (r₁.toFun ⟨p₁.len, p₁.len_pos.le, le_rfl⟩).1 := r₁.monotone_toFun x.2.2
      rw [hx] at hle
      exact Subtype.ext (le_antisymm (r₁.toFun ⟨p₁.len, p₁.len_pos.le, le_rfl⟩).2.2 hle)
    have hr2_zero : r₂.toFun ⟨0, le_rfl, p₂.len_pos.le⟩ = ⟨0, le_rfl, zero_le_one⟩ := by
      rcases r₂.bijective_toFun.2 ⟨0, le_rfl, zero_le_one⟩ with ⟨x, hx⟩
      have hle : (r₂.toFun ⟨0, le_rfl, p₂.len_pos.le⟩).1 ≤ (r₂.toFun x).1 := r₂.monotone_toFun x.2.1
      rw [hx] at hle
      exact Subtype.ext (le_antisymm hle (r₂.toFun ⟨0, le_rfl, p₂.len_pos.le⟩).2.1)
    have hq_match : q₁.finish = q₂.start := by
      have h' : p₁.toFun ⟨p₁.len, p₁.len_pos.le, le_rfl⟩ = p₂.toFun ⟨0, le_rfl, p₂.len_pos.le⟩ := h
      rw [hfun1, hfun2] at h'
      dsimp at h'
      rwa [hr1_end, hr2_zero] at h'
    have h2pos : (0 : ℝ) < 1 + 1 := add_pos zero_lt_one zero_lt_one
    let s : Reparam 1 (1 + 1) := Reparam.scale zero_lt_one h2pos
    let sinv : Reparam (1 + 1) 1 := Reparam.scale h2pos zero_lt_one
    let r₁₂ : Reparam (p₁.len + p₂.len) (1 + 1) :=
      Reparam.concat p₁.len_pos p₂.len_pos zero_lt_one zero_lt_one r₁ r₂
    refine ⟨@concatUnitPath Y.Carrier Y.top q₁ q₂ hq_match s, Y.concat_closed q₁ hq₁ q₂ hq₂ hq_match s,
      r₁₂.comp sinv, ?_⟩
    have hs_inv : ∀ u : Set.Icc (0 : ℝ) (1 + 1), s.toFun (sinv.toFun u) = u := by
      intro u
      apply Subtype.ext
      dsimp only [s, sinv, Reparam.scale]
      rw [← mul_assoc, div_mul_div_comm, mul_one, one_mul, div_self h2pos.ne', one_mul]
    funext t
    dsimp only [concatMoorePath, concatUnitPath, Reparam.comp, Function.comp]
    simp only [hs_inv]
    rw [hfun1, hfun2]
    by_cases ht : t.1 ≤ p₁.len
    · have hr12L : (r₁₂.toFun t).1 =
          (r₁.toFun ⟨min t.1 p₁.len, le_min t.2.1 p₁.len_pos.le, min_le_right _ _⟩).1 := by
        dsimp only [r₁₂, Reparam.concat]
        rw [if_pos ht]
      have hle : (r₁₂.toFun t).1 ≤ 1 := by
        rw [hr12L]; exact (r₁.toFun _).2.2
      rw [if_pos ht, if_pos hle]
      dsimp only [Function.comp]
      congr 1
      apply Subtype.ext
      change (r₁.toFun _).1 = min (r₁₂.toFun t).1 1
      rw [hr12L, min_eq_left (r₁.toFun _).2.2]
    · have htgt : 0 < t.1 - p₁.len := sub_pos.mpr (lt_of_not_ge ht)
      let u2 : Set.Icc (0 : ℝ) p₂.len := ⟨max (t.1 - p₁.len) 0, le_max_right _ _,
          max_le (sub_le_iff_le_add'.mpr t.2.2) p₂.len_pos.le⟩
      have hne : u2 ≠ ⟨0, le_rfl, p₂.len_pos.le⟩ := by
        intro hc
        have hv : max (t.1 - p₁.len) 0 = 0 := congrArg Subtype.val hc
        rw [max_eq_left htgt.le] at hv
        exact htgt.ne' hv
      have hr2pos : 0 < (r₂.toFun u2).1 := by
        refine lt_of_le_of_ne (r₂.toFun u2).2.1 ?_
        intro hz
        have hrz : r₂.toFun u2 = r₂.toFun ⟨0, le_rfl, p₂.len_pos.le⟩ := by
          rw [hr2_zero]; exact Subtype.ext hz.symm
        exact hne (r₂.bijective_toFun.1 hrz)
      have hr12R : (r₁₂.toFun t).1 =
          1 + (r₂.toFun ⟨max (t.1 - p₁.len) 0, le_max_right _ _,
            max_le (sub_le_iff_le_add'.mpr t.2.2) p₂.len_pos.le⟩).1 := by
        dsimp only [r₁₂, Reparam.concat]
        rw [if_neg ht]
      have hgt : ¬ (r₁₂.toFun t).1 ≤ 1 := by
        rw [hr12R]
        exact not_le.mpr (lt_add_of_pos_right 1 hr2pos)
      rw [if_neg ht, if_neg hgt]
      dsimp only [Function.comp]
      congr 1
      apply Subtype.ext
      change (r₂.toFun _).1 = max ((r₁₂.toFun t).1 - 1) 0
      rw [hr12R, add_sub_cancel_left, max_eq_left (r₂.toFun _).2.1]

/-- Action of `denormalize` on morphisms. -/
def denormalizeMap {X Y : MultipointedDSpace} (f : DSpaceHom X Y) :
    MooreDSpaceHom (denormalize X) (denormalize Y) where
  toFun := f.toFun
  continuous_toFun := f.continuous_toFun
  map_states := f.map_states
  map_paths := by
    rintro p ⟨q, hq, r, hfun⟩
    refine ⟨@UnitPath.postcomp X.Carrier Y.Carrier X.top Y.top q f.toFun f.continuous_toFun, f.map_paths q hq, r, ?_⟩
    funext t
    change f.toFun (p.toFun t) = f.toFun (q.toFun (r.toFun t))
    rw [hfun]; rfl

/-- A flow: a small semicategory enriched over topological spaces (`mo-135738`, item 2). -/
structure Flow where
  States : Type
  Path : States → States → Type
  top : ∀ α β, TopologicalSpace (Path α β)
  comp : ∀ {α β γ}, Path α β → Path β γ → Path α γ
  continuous_comp : ∀ {α β γ},
    @Continuous (Path α β × Path β γ) (Path α γ)
      (@instTopologicalSpaceProd _ _ (top α β) (top β γ)) (top α γ)
      (fun xy => comp xy.1 xy.2)
  comp_assoc : ∀ {α β γ δ} (p : Path α β) (q : Path β γ) (r : Path γ δ),
    comp (comp p q) r = comp p (comp q r)

/-- A morphism of flows. -/
structure FlowHom (X Y : Flow) where
  mapState : X.States → Y.States
  mapPath : ∀ {α β}, X.Path α β → Y.Path (mapState α) (mapState β)
  continuous_mapPath : ∀ {α β},
    @Continuous (X.Path α β) (Y.Path (mapState α) (mapState β))
      (X.top α β) (Y.top (mapState α) (mapState β)) (mapPath (α := α) (β := β))
  map_comp : ∀ {α β γ} (p : X.Path α β) (q : X.Path β γ),
    mapPath (X.comp p q) = Y.comp (mapPath p) (mapPath q)

/-- Composition of morphisms of flows. -/
def FlowHom.comp {X Y Z : Flow} (f : FlowHom X Y) (g : FlowHom Y Z) : FlowHom X Z where
  mapState := g.mapState ∘ f.mapState
  mapPath p := g.mapPath (f.mapPath p)
  continuous_mapPath {α β} :=
    @Continuous.comp _ _ _ (X.top α β) (Y.top _ _) (Z.top _ _) _ _
      g.continuous_mapPath f.continuous_mapPath
  map_comp p q := by rw [f.map_comp, g.map_comp]

/-- Execution paths in a multipointed Moore d-space `X` between two states `α, β ∈ X⁰`. -/
def MoorePathBetween (X : MooreDSpace) (α β : X.states) : Type :=
  { p : @MoorePath X.Carrier X.top // p ∈ X.paths ∧ p.start = α.1 ∧ p.finish = β.1 }

/-- Strict concatenation of Moore paths between matching states. -/
noncomputable def moorePathBetweenConcat {X : MooreDSpace} {α β γ : X.states}
    (p : MoorePathBetween X α β) (q : MoorePathBetween X β γ) : MoorePathBetween X α γ :=
  ⟨@concatMoorePath X.Carrier X.top p.1 q.1 (p.2.2.2.trans q.2.2.1.symm),
    X.concat_closed p.1 p.2.1 q.1 q.2.1 (p.2.2.2.trans q.2.2.1.symm),
    by
      change (if (0 : ℝ) ≤ p.1.len then p.1.toFun _ else _) = α.1
      rw [if_pos p.1.len_pos.le]
      refine (congrArg p.1.toFun (Subtype.ext ?_)).trans p.2.2.1
      exact min_eq_left p.1.len_pos.le,
    by
      change (if p.1.len + q.1.len ≤ p.1.len then _ else q.1.toFun _) = γ.1
      rw [if_neg (not_le.mpr (lt_add_of_pos_right p.1.len q.1.len_pos))]
      refine (congrArg q.1.toFun (Subtype.ext ?_)).trans q.2.2.2
      change max (p.1.len + q.1.len - p.1.len) 0 = q.1.len
      rw [add_sub_cancel_left, max_eq_left q.1.len_pos.le]⟩

/-- A functorial topological lift of the forgetful functor `U : MooreDSpace → Flow` sending
`(|X|, X⁰, ℙ^Moore X)` to `(X⁰, ℙ^Moore X, ∗)` (`mo-135738`, item 5), parameterized by any
compatible topology on `ℙ^Moore_{α,β} X`. -/
structure ForgetfulFlowLift where
  pathTop : ∀ (X : MooreDSpace) (α β : X.states), TopologicalSpace (MoorePathBetween X α β)
  continuous_concat : ∀ (X : MooreDSpace) (α β γ : X.states),
    @Continuous (MoorePathBetween X α β × MoorePathBetween X β γ) (MoorePathBetween X α γ)
      (@instTopologicalSpaceProd _ _ (pathTop X α β) (pathTop X β γ)) (pathTop X α γ)
      (fun xy => moorePathBetweenConcat xy.1 xy.2)
  continuous_map : ∀ {X Y : MooreDSpace} (f : MooreDSpaceHom X Y) (α β : X.states),
    @Continuous (MoorePathBetween X α β)
      (MoorePathBetween Y ⟨f.toFun α.1, f.map_states α.1 α.2⟩
        ⟨f.toFun β.1, f.map_states β.1 β.2⟩)
      (pathTop X α β)
      (pathTop Y ⟨f.toFun α.1, f.map_states α.1 α.2⟩ ⟨f.toFun β.1, f.map_states β.1 β.2⟩)
      (fun p => ⟨@MoorePath.postcomp X.Carrier Y.Carrier X.top Y.top p.1 f.toFun f.continuous_toFun,
        f.map_paths p.1 p.2.1, congrArg f.toFun p.2.2.1, congrArg f.toFun p.2.2.2⟩)

/-- Object action of a forgetful functor lift `U : MooreDSpace → Flow`. -/
noncomputable def ForgetfulFlowLift.obj (U : ForgetfulFlowLift) (X : MooreDSpace) : Flow where
  States := X.states
  Path := MoorePathBetween X
  top := U.pathTop X
  comp {α β γ} p q := moorePathBetweenConcat p q
  continuous_comp {α β γ} := U.continuous_concat X α β γ
  comp_assoc {α β γ δ} p q r := by
    apply Subtype.ext
    change (moorePathBetweenConcat (moorePathBetweenConcat p q) r).1 =
      (moorePathBetweenConcat p (moorePathBetweenConcat q r)).1
    set pq := moorePathBetweenConcat p q
    set qr := moorePathBetweenConcat q r
    have hlen : pq.1.len + r.1.len = p.1.len + qr.1.len := add_assoc p.1.len q.1.len r.1.len
    cases hL : (moorePathBetweenConcat pq r).1 with | mk l1 hl1 f1 hf1 =>
    cases hR : (moorePathBetweenConcat p qr).1 with | mk l2 hl2 f2 hf2 =>
    have hl1_eq : l1 = p.1.len + q.1.len + r.1.len := congrArg MoorePath.len hL.symm
    have hl2_eq : l2 = p.1.len + (q.1.len + r.1.len) := congrArg MoorePath.len hR.symm
    have hl : l1 = l2 := hl1_eq.trans (hlen.trans hl2_eq.symm)
    subst hl
    congr 1
    funext t
    have hf1_eq : f1 t = (moorePathBetweenConcat pq r).1.toFun
        ⟨t.1, t.2.1, hl1_eq ▸ t.2.2⟩ := by cases hL; rfl
    have hf2_eq : f2 t = (moorePathBetweenConcat p qr).1.toFun
        ⟨t.1, t.2.1, hl2_eq ▸ t.2.2⟩ := by cases hR; rfl
    rw [hf1_eq, hf2_eq]
    change (if t.1 ≤ p.1.len + q.1.len then
        (if min t.1 (p.1.len + q.1.len) ≤ p.1.len then p.1.toFun _ else q.1.toFun _)
      else r.1.toFun _) =
      (if t.1 ≤ p.1.len then p.1.toFun _ else
        (if max (t.1 - p.1.len) 0 ≤ q.1.len then q.1.toFun _ else r.1.toFun _))
    by_cases ht1 : t.1 ≤ p.1.len
    · have ht12 : t.1 ≤ p.1.len + q.1.len := ht1.trans (le_add_of_nonneg_right q.1.len_pos.le)
      rw [if_pos ht12, min_eq_left ht12, if_pos ht1, if_pos ht1]
      congr 1
      apply Subtype.ext
      change min (min t.1 (p.1.len + q.1.len)) p.1.len = min t.1 p.1.len
      rw [min_eq_left ht12]
    · rw [if_neg ht1]
      have htp : 0 ≤ t.1 - p.1.len := sub_nonneg.mpr (le_of_not_ge ht1)
      by_cases ht2 : t.1 ≤ p.1.len + q.1.len
      · have hsub : max (t.1 - p.1.len) 0 ≤ q.1.len := by
          rw [max_eq_left htp]; exact sub_le_iff_le_add'.mpr ht2
        rw [if_pos ht2, min_eq_left ht2, if_neg ht1, if_pos hsub]
        congr 1
        apply Subtype.ext
        change max (min t.1 (p.1.len + q.1.len) - p.1.len) 0 = min (max (t.1 - p.1.len) 0) q.1.len
        rw [min_eq_left ht2, max_eq_left htp, min_eq_left (sub_le_iff_le_add'.mpr ht2)]
      · have hsub : ¬ max (t.1 - p.1.len) 0 ≤ q.1.len := by
          rw [max_eq_left htp]
          exact not_le.mpr (lt_sub_iff_add_lt'.mpr (lt_of_not_ge ht2))
        rw [if_neg ht2, if_neg hsub]
        congr 1
        apply Subtype.ext
        change max (t.1 - (p.1.len + q.1.len)) 0 = max (max (t.1 - p.1.len) 0 - q.1.len) 0
        rw [max_eq_left htp, sub_add_eq_sub_sub]

/-- Morphism action of a forgetful functor lift `U : MooreDSpace → Flow`. -/
def ForgetfulFlowLift.map (U : ForgetfulFlowLift) {X Y : MooreDSpace} (f : MooreDSpaceHom X Y) :
    FlowHom (U.obj X) (U.obj Y) where
  mapState α := ⟨f.toFun α.1, f.map_states α.1 α.2⟩
  mapPath p :=
    ⟨@MoorePath.postcomp X.Carrier Y.Carrier X.top Y.top p.1 f.toFun f.continuous_toFun, f.map_paths p.1 p.2.1,
      congrArg f.toFun p.2.2.1, congrArg f.toFun p.2.2.2⟩
  continuous_mapPath {α β} := U.continuous_map f α β
  map_comp {α β γ} p q := by
    apply Subtype.ext
    have hM : ∀ {l : ℝ} {hl1 hl2 : 0 < l}
        {f1 f2 : Set.Icc (0 : ℝ) l → Y.Carrier}
        {hf1 : Continuous f1} {hf2 : Continuous f2},
        (∀ t, f1 t = f2 t) →
        (⟨l, hl1, f1, hf1⟩ : @MoorePath Y.Carrier Y.top) = ⟨l, hl2, f2, hf2⟩ := by
      intro l hl1 hl2 f1 f2 hf1 hf2 h
      congr 1; funext t; exact h t
    refine hM fun t => ?_
    change f.toFun (if t.1 ≤ p.1.len then p.1.toFun _ else q.1.toFun _) =
      (if t.1 ≤ p.1.len then f.toFun (p.1.toFun _) else f.toFun (q.1.toFun _))
    split_ifs <;> rfl

/-- Coequalizer predicate in `MooreDSpace`. -/
def IsCoequalizerMoore {A B Q : MooreDSpace}
    (f g : MooreDSpaceHom A B) (q : MooreDSpaceHom B Q) : Prop :=
  MooreDSpaceHom.comp f q = MooreDSpaceHom.comp g q ∧
  ∀ {Z : MooreDSpace} (h : MooreDSpaceHom B Z),
    MooreDSpaceHom.comp f h = MooreDSpaceHom.comp g h →
    ∃ (u : MooreDSpaceHom Q Z),
      MooreDSpaceHom.comp q u = h ∧
      ∀ (u' : MooreDSpaceHom Q Z), MooreDSpaceHom.comp q u' = h → u' = u

/-- Coequalizer predicate in `Flow`. -/
def IsCoequalizerFlow {A B Q : Flow}
    (f g : FlowHom A B) (q : FlowHom B Q) : Prop :=
  FlowHom.comp f q = FlowHom.comp g q ∧
  ∀ {Z : Flow} (h : FlowHom B Z),
    FlowHom.comp f h = FlowHom.comp g h →
    ∃ (u : FlowHom Q Z),
      FlowHom.comp q u = h ∧
      ∀ (u' : FlowHom Q Z), FlowHom.comp q u' = h → u' = u

/-- Existence of a right adjoint to a forgetful functor lift `U : MooreDSpace → Flow`. -/
def HasRightAdjoint (U : ForgetfulFlowLift) : Prop :=
  ∃ (R : Flow → MooreDSpace)
    (toAdj : ∀ (X : MooreDSpace) (Z : Flow), FlowHom (U.obj X) Z → MooreDSpaceHom X (R Z))
    (fromAdj : ∀ (X : MooreDSpace) (Z : Flow), MooreDSpaceHom X (R Z) → FlowHom (U.obj X) Z),
    (∀ X Z φ, fromAdj X Z (toAdj X Z φ) = φ) ∧
    (∀ X Z ψ, toAdj X Z (fromAdj X Z ψ) = ψ) ∧
    (∀ {X₁ X₂ : MooreDSpace} (Z : Flow) (f : MooreDSpaceHom X₁ X₂) (φ : FlowHom (U.obj X₂) Z),
      toAdj X₁ Z (FlowHom.comp (U.map f) φ) = MooreDSpaceHom.comp f (toAdj X₂ Z φ))

/-- Main theorem for `mo-135738`:
1. The normalization and denormalization functors form an adjunction `N ⊣ D` between
   multipointed Moore d-spaces and multipointed d-spaces.
2. For every functorial topological lift `U : MooreDSpace → Flow` of the forgetful functor
   `(|X|, X⁰, ℙ^Moore X) ↦ (X⁰, ℙ^Moore X, ∗)`, `U` does not preserve coequalizers and admits
   no right adjoint.
3. Such functorial topological lifts `U` exist. -/
theorem main :
    (∃ (toAdj : ∀ (X : MooreDSpace) (Y : MultipointedDSpace),
          DSpaceHom (normalize X) Y → MooreDSpaceHom X (denormalize Y))
       (fromAdj : ∀ (X : MooreDSpace) (Y : MultipointedDSpace),
          MooreDSpaceHom X (denormalize Y) → DSpaceHom (normalize X) Y),
      (∀ X Y f, fromAdj X Y (toAdj X Y f) = f) ∧
      (∀ X Y g, toAdj X Y (fromAdj X Y g) = g) ∧
      (∀ {X₁ X₂ : MooreDSpace} {Y₁ Y₂ : MultipointedDSpace}
          (u : MooreDSpaceHom X₁ X₂) (v : DSpaceHom Y₁ Y₂) (f : DSpaceHom (normalize X₂) Y₁),
        toAdj X₁ Y₂ (DSpaceHom.comp (DSpaceHom.comp (normalizeMap u) f) v) =
          MooreDSpaceHom.comp (MooreDSpaceHom.comp u (toAdj X₂ Y₁ f)) (denormalizeMap v))) ∧
    (∀ (U : ForgetfulFlowLift),
      (∃ (A B Q : MooreDSpace) (f g : MooreDSpaceHom A B) (q : MooreDSpaceHom B Q),
        IsCoequalizerMoore f g q ∧ ¬ IsCoequalizerFlow (U.map f) (U.map g) (U.map q)) ∧
      ¬ HasRightAdjoint U) ∧
    Nonempty ForgetfulFlowLift := by
  sorry

end OMA.S_mo_135738
