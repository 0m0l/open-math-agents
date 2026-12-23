import OMAStatements.S_mo_406194
import Mathlib
-- Credit: @pankajarm
open CategoryTheory

namespace OMA.X274w3C

open OMA.S_mo_406194

theorem next_eq (n : ℕ) : (ComplexShape.down ℕ).next n = n - 1 := by
  cases n <;> simp

theorem chain_comm_apply {C D : Chains} (f : C ⟶ D) (i j : ℕ) (x : C.X i) :
    D.d i j (f.f i x) = f.f j (C.d i j x) := by
  have h := f.comm i j
  exact congrArg (fun g => g.hom x) h

theorem dd_apply (C : Chains) (i j k : ℕ) (x : C.X i) :
    C.d j k (C.d i j x) = 0 := by
  have h := C.d_comp_d i j k
  rw [← ConcreteCategory.comp_apply, h]
  rfl

theorem homotopy_cycle {C D : Chains} (e : HomotopyEquiv C D) (n : ℕ) (z : C.X n)
    (hz : C.d n (n-1) z = 0) :
    e.inv.f n (e.hom.f n z) = z + C.d (n+1) n (e.homotopyHomInvId.hom n (n+1) z) := by
  have h := e.homotopyHomInvId.comm n
  rw [prevD_eq _ (show (ComplexShape.down ℕ).Rel (n+1) n from rfl)] at h
  have h2 := congrArg (fun g => g.hom z) h
  have hz' : C.d n ((ComplexShape.down ℕ).next n) z = 0 := by rw [next_eq]; exact hz
  simp only [dNext, AddMonoidHom.mk'_apply] at h2
  simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, ModuleCat.hom_comp,
    ModuleCat.hom_add, LinearMap.add_apply, LinearMap.comp_apply, ModuleCat.hom_id,
    LinearMap.id_apply] at h2
  rw [h2]
  have : (ModuleCat.Hom.hom (C.d n ((ComplexShape.down ℕ).next n))) z = 0 := hz'
  rw [this, map_zero, zero_add, add_comm]

open Classical in
noncomputable def coef {C : Chains} {n : ℕ} {z : C.X n} (hF : Fundamental C n z)
    (c : C.X n) : ℤ :=
  if h : C.d n (n-1) c = 0 then Classical.choose (hF.2 c h).exists else 0

theorem coef_spec {C : Chains} {n : ℕ} {z : C.X n} (hF : Fundamental C n z)
    (c : C.X n) (h : C.d n (n-1) c = 0) :
    ∃ y : C.X (n+1), c = coef hF c • z + C.d (n+1) n y := by
  unfold coef
  rw [dif_pos h]
  exact Classical.choose_spec (hF.2 c h).exists

theorem coef_eq {C : Chains} {n : ℕ} {z : C.X n} (hF : Fundamental C n z)
    (c : C.X n) (k : ℤ) (y : C.X (n+1)) (hc : c = k • z + C.d (n+1) n y) :
    coef hF c = k := by
  have h : C.d n (n-1) c = 0 := by
    rw [hc, map_add, map_zsmul, hF.1, dd_apply, add_zero]
    exact zsmul_zero k
  exact (hF.2 c h).unique (coef_spec hF c h) ⟨y, hc⟩

theorem gen {C D : Chains} (e : HomotopyEquiv C D) (n : ℕ)
    (hp : HasProjectiveImage (C.d n (n-1)).hom)
    (z : C.X n) (hF : Fundamental C n z) : Representatives e n z := by
  have hz := hF.1
  obtain ⟨s, hs⟩ := @Module.projective_lifting_property ℤ _
    (LinearMap.range (C.d n (n-1)).hom) _ (Submodule.module _) (C.X n) _ _
    (LinearMap.range (C.d n (n-1)).hom) _ (Submodule.module _) hp
    (C.d n (n-1)).hom.rangeRestrict
    (@LinearMap.id ℤ (LinearMap.range (C.d n (n-1)).hom) _ _ (Submodule.module _))
    (LinearMap.surjective_rangeRestrict _)
  have hs' : ∀ y, C.d n (n-1) (s y) = y.val := by
    intro y
    have := congrArg (fun g => (g y).val) hs
    simpa using this
  let cyc : D.X n → C.X n := fun x =>
    e.inv.f n x - s ((C.d n (n-1)).hom.rangeRestrict (e.inv.f n x))
  have hcyc : ∀ x, C.d n (n-1) (cyc x) = 0 := by
    intro x
    simp only [cyc, map_sub]
    rw [hs']
    simp
  have hcyc_add : ∀ x x', cyc (x + x') = cyc x + cyc x' := by
    intro x x'
    simp only [cyc, map_add]
    abel
  let w : D.X n →+ ℤ := AddMonoidHom.mk' (fun x => coef hF (cyc x)) (by
    intro x x'
    obtain ⟨y, hy⟩ := coef_spec hF (cyc x) (hcyc x)
    obtain ⟨y', hy'⟩ := coef_spec hF (cyc x') (hcyc x')
    apply coef_eq hF _ _ (y + y')
    rw [hcyc_add]
    conv_lhs => rw [hy, hy']
    rw [add_zsmul, map_add]
    abel)
  have hrr0 : ∀ c : C.X n, C.d n (n-1) c = 0 →
      (C.d n (n-1)).hom.rangeRestrict c = 0 := by
    intro c hc
    apply Subtype.ext
    simpa using hc
  refine ⟨?_, ⟨_, homotopy_cycle e n z hz⟩, s.toAddMonoidHom, w, hs', ?_, ?_, ?_⟩
  · rw [chain_comm_apply]
    have : (ModuleCat.Hom.hom (C.d n (n - 1))) z = 0 := hz
    simp [this]
  · intro x
    exact coef_spec hF (cyc x) (hcyc x)
  · intro t
    show coef hF (cyc _) = 0
    apply coef_eq hF _ 0 (e.inv.f (n+1) t)
    simp only [cyc]
    rw [← chain_comm_apply, hrr0 _ (dd_apply _ _ _ _ _), map_zero, sub_zero, zero_smul,
      zero_add]
  · show coef hF (cyc _) = 1
    apply coef_eq hF _ 1 (e.homotopyHomInvId.hom n (n+1) z)
    simp only [cyc]
    rw [homotopy_cycle e n z hz]
    rw [hrr0]
    · simp
    · rw [map_add, dd_apply]
      have : (ModuleCat.Hom.hom (C.d n (n - 1))) z = 0 := hz
      simp [this]

theorem allParts : ∀ (G : Type) [Group G] (P : Cover G) (n : ℕ)
    (_hp : HasProjectiveImage ((down P).d n (n-1)).hom)
    (z : (down P).X n), Fundamental (down P) n z → Representatives (compareBar P) n z :=
  fun _ _ P n hp z hF => gen (compareBar P) n hp z hF

end OMA.X274w3C

theorem OMA.solution : type_of% @OMA.S_mo_406194.main := OMA.X274w3C.allParts
