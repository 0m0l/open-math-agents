import OMAStatements.S_mo_272171
import Mathlib.Tactic

namespace OMA.P_mo_272171

open OMA.S_mo_272171

theorem mem_sq (v : Plane) : v ∈ squareLattice ↔ (∃ m : ℤ, (m : ℝ) = v.1) ∧ ∃ n : ℤ, (n : ℝ) = v.2 := by
  simp [squareLattice, AddSubgroup.mem_prod, AddSubgroup.mem_zmultiples_iff]

theorem dual_eq : dualLattice squareLattice = squareLattice := by
  ext v
  constructor
  · intro hv
    rw [mem_sq]
    obtain ⟨k, hk⟩ := hv (1, 0) ((mem_sq _).2 ⟨⟨1, by simp⟩, ⟨0, by simp⟩⟩)
    obtain ⟨k', hk'⟩ := hv (0, 1) ((mem_sq _).2 ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩)
    simp [dot] at hk hk'
    exact ⟨⟨k, hk.symm⟩, ⟨k', hk'.symm⟩⟩
  · intro hv u hu
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := (mem_sq _).1 hv
    obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := (mem_sq _).1 hu
    refine ⟨m * a + n * b, ?_⟩
    simp only [dot, ← ha, ← hb, ← hm, ← hn]; push_cast; ring

theorem disc : IsDiscrete ((squareLattice : AddSubgroup Plane) : Set Plane) := by
  have h1 : IsDiscrete (Set.univ : Set (AddSubgroup.zmultiples (1:ℝ) × AddSubgroup.zmultiples (1:ℝ))) :=
    IsDiscrete.univ
  have h2 := h1.image (Topology.IsInducing.subtypeVal.prodMap Topology.IsInducing.subtypeVal)
  convert h2 using 1
  ext v
  simp [squareLattice, AddSubgroup.mem_prod]

theorem qloc : IsLocalHomeomorph (q squareLattice) :=
  (AddSubgroup.isAddQuotientCoveringMap_of_comm _ disc).isCoveringMap.isLocalHomeomorph

theorem prod_right {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] {f : Y → Z}
    (hf : IsLocalHomeomorph f) : IsLocalHomeomorph (fun v : Plane × Y => (v.1, f v.2)) := by
  refine IsLocalHomeomorph.mk _ fun v => ?_
  obtain ⟨e, he, hfe⟩ := hf v.2
  refine ⟨(OpenPartialHomeomorph.refl Plane).prod e, ?_, ?_⟩
  · simp [he]
  · intro w hw
    simp only [OpenPartialHomeomorph.prod_source, Set.mem_prod] at hw
    simp [hfe]

theorem prod_left {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] {f : Y → Z}
    (hf : IsLocalHomeomorph f) : IsLocalHomeomorph (fun v : Y × Plane => (f v.1, v.2)) := by
  refine IsLocalHomeomorph.mk _ fun v => ?_
  obtain ⟨e, he, hfe⟩ := hf v.1
  refine ⟨e.prod (OpenPartialHomeomorph.refl Plane), ?_, ?_⟩
  · simp [he]
  · intro w hw
    simp only [OpenPartialHomeomorph.prod_source, Set.mem_prod] at hw
    simp [hfe]

def I : Cover →ₗ[ℝ] Cover where
  toFun v := (-v.2, v.1)
  map_add' u v := by ext <;> simp <;> ring
  map_smul' c v := by ext <;> simp

def J : Cover →ₗ[ℝ] Cover where
  toFun v := ((-v.1.2, v.1.1), (v.2.2, -v.2.1))
  map_add' u v := by ext <;> simp <;> ring
  map_smul' c v := by ext <;> simp

def K : Cover →ₗ[ℝ] Cover where
  toFun v := ((-v.2.2, v.2.1), (-v.1.2, v.1.1))
  map_add' u v := by ext <;> simp <;> ring
  map_smul' c v := by ext <;> simp

theorem hk : FlatHyperkahler I J K := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    by_contra hneg
    apply hv
    simp only [metric, dot] at hneg
    have a1 : v.1.1 = 0 := by nlinarith [sq_nonneg v.1.1, sq_nonneg v.1.2, sq_nonneg v.2.1, sq_nonneg v.2.2]
    have a2 : v.1.2 = 0 := by nlinarith [sq_nonneg v.1.1, sq_nonneg v.1.2, sq_nonneg v.2.1, sq_nonneg v.2.2]
    have a3 : v.2.1 = 0 := by nlinarith [sq_nonneg v.1.1, sq_nonneg v.1.2, sq_nonneg v.2.1, sq_nonneg v.2.2]
    have a4 : v.2.2 = 0 := by nlinarith [sq_nonneg v.1.1, sq_nonneg v.1.2, sq_nonneg v.2.1, sq_nonneg v.2.2]
    ext <;> simp [a1, a2, a3, a4]
  · intro v
    refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [I, J, K]
  · intro v
    refine ⟨?_, ?_⟩ <;> ext <;> simp [I, J, K]
  · intro u v
    refine ⟨?_, ?_, ?_⟩ <;> simp [I, J, K, metric, dot] <;> ring
  · intro u v
    simp [I, metric, omega, dot]; ring

def s : Cover ≃ₗ[ℝ] Cover where
  toFun v := (v.2, -v.1)
  invFun v := (-v.2, v.1)
  map_add' u v := by ext <;> simp <;> ring
  map_smul' c v := by ext <;> simp
  left_inv v := by simp
  right_inv v := by simp

end OMA.P_mo_272171

open OMA.S_mo_272171 OMA.P_mo_272171 in
/-- The square lattice is self-dual and discrete, so the quotient is a covering; explicit quaternionic structure, and the mirror map (x,t) ↦ (t,-x) lifts to the symplectic swap (a,b) ↦ (b,-a). -/
theorem OMA.solution : type_of% @OMA.S_mo_272171.main := by
  intro L Ldual
  have hL : Ldual = L := dual_eq
  have hLdef : L = squareLattice := rfl
  clear_value Ldual L
  subst Ldual
  subst hLdef
  have hq : IsLocalHomeomorph (q squareLattice) := qloc
  refine ⟨rfl, hq, prod_right hq, prod_right hq, prod_left hq, ?_, ⟨I, J, K, hk⟩, ?_, ?_⟩
  · intro ℓ a
    exact (hasFDerivAt_id a).add_const ℓ
  · intro u v
    refine ⟨?_, ?_, ?_⟩ <;> simp [omega, volume, dot] <;> ring
  · refine ⟨(Homeomorph.prodComm _ _).trans
      (Homeomorph.prodCongr (Homeomorph.refl _) (Homeomorph.neg Plane)), s, ?_, ?_⟩
    · intro v
      rfl
    · intro u v
      simp [s, omega, dot]; ring
