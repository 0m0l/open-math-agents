import OMAStatements.S_mo_402224
import Mathlib

namespace OMA.MO402224

open RootPairing

abbrev V2 := ℚ × ℚ

def dotB : V2 →ₗ[ℚ] V2 →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun v w => v.1 * w.1 + v.2 * w.2)
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)

theorem dotB_apply (v w : V2) : dotB v w = v.1 * w.1 + v.2 * w.2 := rfl

instance : dotB.IsPerfPair := by
  refine LinearMap.IsPerfPair.of_injective ?_ ?_
  · intro v w h
    have h1 := LinearMap.congr_fun h (1, 0)
    have h2 := LinearMap.congr_fun h (0, 1)
    simp [dotB_apply] at h1 h2
    exact Prod.ext h1 h2
  · intro v w h
    have h1 := LinearMap.congr_fun h (1, 0)
    have h2 := LinearMap.congr_fun h (0, 1)
    simp [dotB_apply] at h1 h2
    exact Prod.ext h1 h2

def rootF : Fin 6 → V2 := ![(1, 0), (0, 1), (1, 1), (-1, 0), (0, -1), (-1, -1)]

def corootF : Fin 6 → V2 := ![(2, -1), (-1, 2), (1, 1), (-2, 1), (1, -2), (-1, -1)]

def permT : Fin 6 → Fin 6 → Fin 6 :=
  ![![3, 2, 1, 0, 5, 4], ![2, 4, 0, 5, 1, 3], ![4, 3, 5, 1, 0, 2],
    ![3, 2, 1, 0, 5, 4], ![2, 4, 0, 5, 1, 3], ![4, 3, 5, 1, 0, 2]]

def reflP (i : Fin 6) : Equiv.Perm (Fin 6) :=
  ⟨permT i, permT i, by revert i; decide, by revert i; decide⟩

theorem rootF_inj : Function.Injective rootF := by decide

theorem corootF_inj : Function.Injective corootF := by decide

theorem refl_root : ∀ i j : Fin 6,
    rootF j - ((rootF j).1 * (corootF i).1 + (rootF j).2 * (corootF i).2) • rootF i =
      rootF (permT i j) := by
  decide +kernel

theorem refl_coroot : ∀ i j : Fin 6,
    corootF j - ((rootF i).1 * (corootF j).1 + (rootF i).2 * (corootF j).2) • corootF i =
      corootF (permT i j) := by
  decide +kernel

noncomputable def P : RootPairing (Fin 6) ℚ V2 V2 where
  toLinearMap := dotB
  root := ⟨rootF, rootF_inj⟩
  coroot := ⟨corootF, corootF_inj⟩
  root_coroot_two := by
    have : ∀ i : Fin 6, (rootF i).1 * (corootF i).1 + (rootF i).2 * (corootF i).2 = 2 := by
      decide +kernel
    intro i
    exact this i
  reflectionPerm := reflP
  reflectionPerm_root := fun i j => refl_root i j
  reflectionPerm_coroot := fun i j => refl_coroot i j

theorem P_root (i : Fin 6) : P.root i = rootF i := rfl

theorem P_coroot (i : Fin 6) : P.coroot i = corootF i := rfl

theorem P_pairing (i j : Fin 6) :
    P.pairing i j = (rootF i).1 * (corootF j).1 + (rootF i).2 * (corootF j).2 := rfl

instance : P.IsRootSystem where
  span_root_eq_top := by
    refine Submodule.eq_top_iff'.2 fun v => ?_
    have hv : v = v.1 • P.root 0 + v.2 • P.root 1 := by
      rw [P_root, P_root]
      ext <;> simp [rootF]
    rw [hv]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  span_coroot_eq_top := by
    refine Submodule.eq_top_iff'.2 fun v => ?_
    have hv : v = ((2 * v.1 + v.2) / 3) • P.coroot 0 + ((v.1 + 2 * v.2) / 3) • P.coroot 1 := by
      rw [P_coroot, P_coroot]
      ext <;> simp [corootF] <;> ring
    rw [hv]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

theorem li_of_det (u v : V2) (h : u.1 * v.2 - u.2 * v.1 ≠ 0) :
    LinearIndependent ℚ ![u, v] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have e1 : s * u.1 + t * v.1 = 0 := by simpa using congrArg Prod.fst hst
  have e2 : s * u.2 + t * v.2 = 0 := by simpa using congrArg Prod.snd hst
  have hs : s * (u.1 * v.2 - u.2 * v.1) = 0 := by linear_combination v.2 * e1 - v.1 * e2
  have ht : t * (u.1 * v.2 - u.2 * v.1) = 0 := by linear_combination u.1 * e2 - u.2 * e1
  exact ⟨(mul_eq_zero.1 hs).resolve_right h, (mul_eq_zero.1 ht).resolve_right h⟩

theorem red_tab : ∀ i j : Fin 6, i ≠ j →
    rootF i = -rootF j ∨ (rootF i).1 * (rootF j).2 - (rootF i).2 * (rootF j).1 ≠ 0 := by
  decide +kernel

instance : P.IsReduced := by
  rw [isReduced_iff']
  intro i j hij hdep
  rcases red_tab i j hij with h | h
  · exact h
  · exact absurd (li_of_det _ _ h) hdep

def intTab : Fin 6 → Fin 6 → ℤ :=
  ![![2, -1, 1, -2, 1, -1], ![-1, 2, 1, 1, -2, -1], ![1, 1, 2, -1, -1, -2],
    ![-2, 1, -1, 2, -1, 1], ![1, -2, -1, -1, 2, 1], ![-1, -1, -2, 1, 1, 2]]

theorem int_tab : ∀ i j : Fin 6,
    ((intTab i j : ℤ) : ℚ) = (rootF i).1 * (corootF j).1 + (rootF i).2 * (corootF j).2 := by
  decide +kernel

instance : P.IsCrystallographic :=
  ⟨fun i j => ⟨intTab i j, by rw [P_pairing, ← int_tab]; rfl⟩⟩

theorem root_eqs : rootF 2 = rootF 0 + rootF 1 ∧ -rootF 3 = rootF 0 ∧ -rootF 4 = rootF 1 ∧
    -rootF 5 = rootF 0 + rootF 1 := by decide +kernel

theorem coroot_eqs : corootF 2 = corootF 0 + corootF 1 ∧ -corootF 3 = corootF 0 ∧
    -corootF 4 = corootF 1 ∧ -corootF 5 = corootF 0 + corootF 1 := by decide +kernel

noncomputable def b : P.Base where
  support := {0, 1}
  linearIndepOn_root := by
    rw [Finset.coe_insert, Finset.coe_singleton, LinearIndepOn.pair_iff _ (by decide)]
    exact LinearIndependent.pair_iff.1 (li_of_det (rootF 0) (rootF 1) (by decide +kernel))
  linearIndepOn_coroot := by
    rw [Finset.coe_insert, Finset.coe_singleton, LinearIndepOn.pair_iff _ (by decide)]
    exact LinearIndependent.pair_iff.1 (li_of_det (corootF 0) (corootF 1) (by decide +kernel))
  root_mem_or_neg_mem := by
    intro i
    have h0 : P.root 0 ∈ AddSubmonoid.closure (P.root '' ((({0, 1} : Finset (Fin 6))) : Set (Fin 6))) :=
      AddSubmonoid.subset_closure ⟨0, by simp, rfl⟩
    have h1 : P.root 1 ∈ AddSubmonoid.closure (P.root '' ((({0, 1} : Finset (Fin 6))) : Set (Fin 6))) :=
      AddSubmonoid.subset_closure ⟨1, by simp, rfl⟩
    obtain ⟨e2, e3, e4, e5⟩ := root_eqs
    fin_cases i
    · exact Or.inl h0
    · exact Or.inl h1
    · left; show rootF 2 ∈ _; rw [e2]; exact add_mem h0 h1
    · right; show -rootF 3 ∈ _; rw [e3]; exact h0
    · right; show -rootF 4 ∈ _; rw [e4]; exact h1
    · right; show -rootF 5 ∈ _; rw [e5]; exact add_mem h0 h1
  coroot_mem_or_neg_mem := by
    intro i
    have h0 : P.coroot 0 ∈ AddSubmonoid.closure (P.coroot '' ((({0, 1} : Finset (Fin 6))) : Set (Fin 6))) :=
      AddSubmonoid.subset_closure ⟨0, by simp, rfl⟩
    have h1 : P.coroot 1 ∈ AddSubmonoid.closure (P.coroot '' ((({0, 1} : Finset (Fin 6))) : Set (Fin 6))) :=
      AddSubmonoid.subset_closure ⟨1, by simp, rfl⟩
    obtain ⟨e2, e3, e4, e5⟩ := coroot_eqs
    fin_cases i
    · exact Or.inl h0
    · exact Or.inl h1
    · left; show corootF 2 ∈ _; rw [e2]; exact add_mem h0 h1
    · right; show -corootF 3 ∈ _; rw [e3]; exact h0
    · right; show -corootF 4 ∈ _; rw [e4]; exact h1
    · right; show -corootF 5 ∈ _; rw [e5]; exact add_mem h0 h1

def negP : Equiv.Perm (Fin 6) := ⟨![3, 4, 5, 0, 1, 2], ![3, 4, 5, 0, 1, 2], by decide, by decide⟩

theorem neg_root : ∀ i : Fin 6, -rootF i = rootF (negP i) := by decide +kernel

theorem neg_coroot : ∀ i : Fin 6, -corootF i = corootF (negP.symm i) := by decide +kernel

noncomputable def tau : P.Aut where
  weightMap := -LinearMap.id
  coweightMap := -LinearMap.id
  indexEquiv := negP
  weight_coweight_transpose := by
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    simp [map_neg]
  root_weightMap := by
    funext i
    exact neg_root i
  coroot_coweightMap := by
    funext i
    exact neg_coroot i
  bijective_weightMap := ⟨fun a c h => by simpa using h, fun a => ⟨-a, by simp⟩⟩
  bijective_coweightMap := ⟨fun a c h => by simpa using h, fun a => ⟨-a, by simp⟩⟩

theorem tau_sq : tau ^ 2 = 1 := by
  rw [sq]
  ext x <;> simp [tau]
  revert x
  decide

noncomputable def wW : P.weylGroup :=
  ⟨Equiv.reflection P 0 * Equiv.reflection P 1 * Equiv.reflection P 0,
    mul_mem (mul_mem (P.reflection_mem_weylGroup 0) (P.reflection_mem_weylGroup 1))
      (P.reflection_mem_weylGroup 0)⟩

theorem hw : b.support.map ((wW.val * tau).indexEquiv.toEmbedding) = b.support := by
  decide +kernel

theorem orbit_key : ∀ i ∈ b.support,
    ({i, (wW.val * tau).indexEquiv i} : Finset (Fin 6)) = {0, 1} := by
  decide +kernel

theorem comm_of_subsingleton {B : Type*} [Subsingleton B] (i0 : B) (M : CoxeterMatrix B)
    (x y : M.Group) : x * y = y * x := by
  have hr : Set.range M.simple = {M.simple i0} := by
    ext g
    constructor
    · rintro ⟨i, rfl⟩
      rw [Subsingleton.elim i i0]
      rfl
    · rintro rfl
      exact ⟨i0, rfl⟩
  have htop : Subgroup.closure {M.simple i0} = ⊤ := by
    rw [← hr]
    exact PresentedGroup.closure_range_of _
  obtain ⟨n, rfl⟩ := Subgroup.mem_closure_singleton.1 (htop ▸ Subgroup.mem_top x)
  obtain ⟨m, rfl⟩ := Subgroup.mem_closure_singleton.1 (htop ▸ Subgroup.mem_top y)
  exact zpow_mul_comm _ _ _

end OMA.MO402224

open OMA.MO402224 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_402224.main) := by
  intro hmain
  obtain ⟨e⟩ := hmain (Fin 6) V2 V2 P b tau tau_sq wW hw
  have hsub : Subsingleton (OMA.S_mo_402224.Orbit P b (wW.val * tau).indexEquiv) := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨x, i, hi⟩ := x
    obtain ⟨y, j, hj⟩ := y
    apply Subtype.ext
    simp only
    rw [← hi, ← hj]
    dsimp only
    rw [orbit_key i.1 i.2, orbit_key j.1 j.2]
  have i0 : OMA.S_mo_402224.Orbit P b (wW.val * tau).indexEquiv :=
    ⟨_, ⟨0, by decide +kernel⟩, rfl⟩
  have mem : ∀ k : Fin 6, k = 0 ∨ k = 1 →
      reflP k ∈ OMA.S_mo_402224.fixedWeylGroup P tau := by
    intro k hk
    refine ⟨⟨⟨RootPairing.Equiv.reflection P k, P.reflection_mem_weylGroup k⟩, rfl⟩, ?_⟩
    show reflP k ∈ Subgroup.centralizer {negP}
    rw [Subgroup.mem_centralizer_singleton_iff]
    rcases hk with rfl | rfl <;> decide
  have hc := comm_of_subsingleton i0 _ (e ⟨reflP 0, mem 0 (Or.inl rfl)⟩)
    (e ⟨reflP 1, mem 1 (Or.inr rfl)⟩)
  rw [← map_mul, ← map_mul] at hc
  have h2 := congrArg Subtype.val (e.injective hc)
  simp only [Subgroup.coe_mul] at h2
  revert h2
  decide
