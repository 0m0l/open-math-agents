import Mathlib

/-!
A compact Kähler manifold with a faithful smooth transitive action
of a nonreductive Lie group.

Source: https://mathoverflow.net/questions/468903

The compact complex manifold is the flat square torus. Its coordinate charts
are local inverses of the quotient map with Gaussian-integer fibers. In the
atlas the metric and its fundamental form have constant coordinates. The group
is the orientation-preserving Euclidean motion group times a circle, acting by
rotations of the two coordinates and a shear in the second coordinate.

The vector translations in the motion group form a closed connected abelian
normal subgroup. The last-coordinate mixed derivative of the commutator in
the identity chart computes a component of the Lie bracket between the
rotation tangent and a tangent to this subgroup. Its nonvanishing witnesses
that the abelian ideal is not central, proving nonreductivity.
-/

open scoped Topology Manifold ContDiff
open Set Filter Function

namespace OMA.S_mo_468903

noncomputable section

abbrev C := AddCircle (1 : ℝ)

abbrev Torus := C × C

abbrev E := (ℝ × ℝ) × ℂ

def rot (a : C) : ℂ := (AddCircle.toCircle a : Circle)

def phase (a : ℝ) : ℂ := Complex.exp ((↑(2 * Real.pi * a) : ℂ) * Complex.I)

structure Motion where
  a : C
  b : C
  v : ℂ

def act (g : Motion) (p : Torus) : Torus :=
  (g.a + p.1, g.b + p.2 + (↑((g.v * star (rot (g.a + p.1))).re) : C))

instance : Group Motion where
  mul g h := ⟨g.a + h.a, g.b + h.b, g.v + rot g.a * h.v⟩
  one := ⟨0, 0, 0⟩
  inv g := ⟨-g.a, -g.b, -(rot (-g.a) * g.v)⟩
  mul_assoc g h k := by
    have ra (a b : C) : rot (a+b) = rot a * rot b := by
      simp [rot, AddCircle.toCircle_add]
    change Motion.mk (g.a+h.a+k.a) (g.b+h.b+k.b) (g.v+rot g.a*h.v+rot (g.a+h.a)*k.v) =
      Motion.mk (g.a+(h.a+k.a)) (g.b+(h.b+k.b)) (g.v+rot g.a*(h.v+rot h.a*k.v))
    congr 1
    · exact add_assoc _ _ _
    · exact add_assoc _ _ _
    · rw [ra]; ring
  one_mul g := by
    change Motion.mk (0+g.a) (0+g.b) (0+rot 0*g.v) = g
    simp [rot]
  mul_one g := by
    change Motion.mk (g.a+0) (g.b+0) (g.v+rot g.a*0) = g
    simp
  inv_mul_cancel g := by
    change Motion.mk (-g.a+g.a) (-g.b+g.b) (-(rot (-g.a)*g.v)+rot (-g.a)*g.v) = Motion.mk 0 0 0
    simp

def gproj (p : E) : Motion := ⟨(p.1.1 : C), (p.1.2 : C), p.2⟩

def tproj (z : ℂ) : Torus := ((z.re : C), (z.im : C))

def ccoord (x y : ℝ) : ℂ := ⟨x,y⟩

def liftMul (p : E × E) : E :=
  ((p.1.1.1 + p.2.1.1, p.1.1.2 + p.2.1.2), p.1.2 + phase p.1.1.1 * p.2.2)

def liftInv (p : E) : E := ((-p.1.1, -p.1.2), -(phase (-p.1.1) * p.2))

def liftAct (p : E × ℂ) : ℂ :=
  ccoord (p.1.1.1 + p.2.re) (p.1.1.2 + p.2.im +
    (p.1.2 * star (phase (p.1.1.1 + p.2.re))).re)

instance : TopologicalSpace Motion :=
  TopologicalSpace.induced (fun g : Motion ↦ ((g.a,g.b),g.v)) inferInstance

def motionHomeo : Motion ≃ₜ ((C × C) × ℂ) where
  toFun g := ((g.a,g.b),g.v)
  invFun p := ⟨p.1.1,p.1.2,p.2⟩
  left_inv _ := rfl
  right_inv p := by rcases p with ⟨⟨_,_⟩,_⟩; rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.2 (by
    exact continuous_id)

def circleLocal : IsLocalHomeomorph ((↑) : ℝ → C) :=
  AddCircle.isLocalHomeomorph_coe (1 : ℝ)

def prodLocal {A B A' B' : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace A'] [TopologicalSpace B'] {f : A → A'} {g : B → B'}
    (hf : IsLocalHomeomorph f) (hg : IsLocalHomeomorph g) :
    IsLocalHomeomorph (fun p : A × B ↦ (f p.1,g p.2)) := by
  intro x
  obtain ⟨ef,hx,hfe⟩ := hf x.1
  obtain ⟨eg,hy,hge⟩ := hg x.2
  exact ⟨ef.prod eg, ⟨hx,hy⟩, by simp only [hfe,hge]; rfl⟩

def torusLocal : IsLocalHomeomorph tproj := by
  exact (prodLocal circleLocal circleLocal).comp Complex.equivRealProdCLM.toHomeomorph.isLocalHomeomorph

def motionLocal : IsLocalHomeomorph gproj :=
  motionHomeo.symm.isLocalHomeomorph.comp
    (prodLocal (prodLocal circleLocal circleLocal) (Homeomorph.refl ℂ).isLocalHomeomorph)

def circleSurj : Function.Surjective ((↑) : ℝ → C) := QuotientAddGroup.mk_surjective

def torusSurj : Function.Surjective tproj := by
  rintro ⟨x,y⟩
  obtain ⟨r,rfl⟩ := circleSurj x
  obtain ⟨s,rfl⟩ := circleSurj y
  exact ⟨⟨r,s⟩,rfl⟩

def motionSurj : Function.Surjective gproj := by
  rintro ⟨x,y,v⟩
  obtain ⟨r,rfl⟩ := circleSurj x
  obtain ⟨s,rfl⟩ := circleSurj y
  exact ⟨((r,s),v),rfl⟩

instance torusAtlas : ChartedSpace ℂ Torus where
  atlas := Set.range torusLocal.localInverseAt
  chartAt p := torusLocal.localInverseAt (Classical.choose (torusSurj p))
  mem_chart_source p := by
    have h := torusLocal.apply_self_mem_localInverseAt_source (x := Classical.choose (torusSurj p))
    rw [Classical.choose_spec (torusSurj p)] at h
    exact h
  chart_mem_atlas p := Set.mem_range_self _


def flatMetric (u v : ℂ) : ℝ := (star u * v).re

open scoped Topology in
def flatArea : ℂ [⋀^Fin 2]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    (Complex.reCLM.smulRight (ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ
      (0 : Fin 1) Complex.imCLM))

def rotation (s : ℝ) : Motion := gproj ((s,0),0)

def translation (v : ℂ) : Motion := gproj ((0,0),v)

def comm (g h : Motion) : Motion := g*h*g⁻¹*h⁻¹

instance motionAtlas : ChartedSpace E Motion where
  atlas := Set.range motionLocal.localInverseAt
  chartAt p := motionLocal.localInverseAt (Classical.choose (motionSurj p))
  mem_chart_source p := by
    have h := motionLocal.apply_self_mem_localInverseAt_source (x := Classical.choose (motionSurj p))
    rw [Classical.choose_spec (motionSurj p)] at h
    exact h
  chart_mem_atlas p := Set.mem_range_self _


theorem main :
    CompactSpace Torus ∧ ConnectedSpace Torus ∧ IsManifold 𝓘(ℂ,ℂ) ∞ Torus ∧
    (∀ z w : ℂ, tproj z = tproj w ↔ ∃ m n : ℤ, z - w = ccoord (m : ℝ) (n : ℝ)) ∧
    (∀ u v : ℂ, flatMetric u v = inner ℝ u v) ∧
    (∀ e e' : OpenPartialHomeomorph Torus ℂ, e ∈ atlas ℂ Torus → e' ∈ atlas ℂ Torus →
      ∀ z ∈ (e.symm.trans e').source,
        fderiv ℝ (e.symm.trans e' : ℂ → ℂ) z = ContinuousLinearMap.id ℝ ℂ) ∧
    (∀ u : ℂ, u ≠ 0 → 0 < flatMetric u u) ∧
    (∀ u v : ℂ, flatMetric (Complex.I*u) (Complex.I*v) = flatMetric u v ∧
      flatArea ![u,v] = flatMetric (Complex.I*u) v) ∧
    (∀ z : ℂ, extDeriv (fun _ : ℂ ↦ flatArea) z = 0) ∧
    LieGroup 𝓘(ℝ,E) ∞ Motion ∧
    Function.Injective translation ∧ IsConnected (Set.range translation) ∧
    IsClosed (Set.range translation) ∧
    (∀ v w : ℂ, translation (v+w) = translation v * translation w) ∧
    (∀ g : Motion, ∀ v : ℂ, g * translation v * g⁻¹ = translation (rot g.a * v)) ∧
    (deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦
      (extChartAt 𝓘(ℝ,E) (1 : Motion) (comm (rotation s) (translation (↑t : ℂ)))).2) 0) 0 ≠ 0) ∧
    (∀ p, act 1 p = p) ∧ (∀ g h p, act (g*h) p = act g (act h p)) ∧
    ContMDiff (𝓘(ℝ,E).prod 𝓘(ℝ,ℂ)) 𝓘(ℝ,ℂ) ∞ (fun p : Motion × Torus ↦ act p.1 p.2) ∧
    (∀ g, (∀ p, act g p = p) → g = 1) ∧ (∀ p q, ∃ g, act g p = q) := by
  sorry

end
end OMA.S_mo_468903
