import OMAStatements.S_mo_464331

open OMA.S_mo_464331
open Set Filter Topology

namespace OMA.P_mo_464331

abbrev E := EuclideanSpace ℝ (Fin 3)
noncomputable def L : (ℝ × ℝ) →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.basisFun (Fin 3) ℝ 0) +
  (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.basisFun (Fin 3) ℝ 1)

lemma L0 (x : ℝ × ℝ) : L x 0 = x.1 := by
  simp [L, EuclideanSpace.basisFun_apply, PiLp.single_apply]
lemma L1 (x : ℝ × ℝ) : L x 1 = x.2 := by
  simp [L, EuclideanSpace.basisFun_apply, PiLp.single_apply]
lemma L2 (x : ℝ × ℝ) : L x 2 = 0 := by
  simp [L, EuclideanSpace.basisFun_apply, PiLp.single_apply]
lemma Linj : Function.Injective L := by
  intro x y h
  apply Prod.ext
  · simpa only [L0] using congrArg (fun w : E => w 0) h
  · simpa only [L1] using congrArg (fun w : E => w 1) h
lemma Lemb : IsClosedEmbedding L :=
  LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr Linj)

def Q : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioi 0
def C : Set (ℝ × ℝ) := Ici 0 ×ˢ Ici 0
noncomputable def S : Set E := L '' Q
lemma clS : closure S = L '' C := by
  rw [S, Lemb.closure_image_eq, Q, C, closure_prod_eq, closure_Ioi]
lemma Ccoord (p : E) (h : p ∈ closure S) (i : Fin 3) : 0 ≤ p i := by
  rw [clS] at h
  obtain ⟨x, hx, rfl⟩ := h
  fin_cases i
  · exact L0 x ▸ hx.1
  · exact L1 x ▸ hx.2
  · simp [L2]

noncomputable def H : halfPlane ≃ₜ C where
  toFun x := ⟨(max x.1.1 0 + x.1.2, max (-x.1.1) 0 + x.1.2), by
    have hx : 0 ≤ x.1.2 := x.2
    exact ⟨add_nonneg (le_max_right _ _) hx, add_nonneg (le_max_right _ _) hx⟩⟩
  invFun x := ⟨(x.1.1 - x.1.2, min x.1.1 x.1.2), by
    change 0 ≤ min x.1.1 x.1.2
    exact le_min (show 0 ≤ x.1.1 from x.2.1) (show 0 ≤ x.1.2 from x.2.2)⟩
  left_inv x := by
    apply Subtype.ext
    apply Prod.ext <;> dsimp
    · rcases le_total x.1.1 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rcases le_total x.1.1 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith), zero_add, min_eq_left (by linarith)]
      · rw [max_eq_left h, max_eq_right (by linarith), zero_add, min_eq_right (by linarith)]
  right_inv x := by
    apply Subtype.ext
    apply Prod.ext <;> dsimp
    · rcases le_total x.1.1 x.1.2 with h | h
      · rw [max_eq_right (by linarith), min_eq_left h, zero_add]
      · rw [max_eq_left (by linarith), min_eq_right h]; ring
    · rcases le_total x.1.1 x.1.2 with h | h
      · rw [max_eq_left (by linarith), min_eq_left h]; ring
      · rw [max_eq_right (by linarith), min_eq_right h, zero_add]
  continuous_toFun := by
    apply Continuous.subtype_mk
    fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    fun_prop

lemma two_tangents (U : Set (ℝ × ℝ)) (hU : IsOpen U) (x : ℝ × ℝ)
    (hx : x ∈ U ∩ halfPlane) (v : ℝ × ℝ) (hv : v.2 = 0) :
    v ∈ posTangentConeAt (U ∩ halfPlane) x := by
  apply mem_posTangentConeAt_of_frequently_mem
  have hc : Continuous (fun t : ℝ => x + t • v) := by fun_prop
  have he : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), x + t • v ∈ U :=
    hc.continuousAt.eventually (hU.mem_nhds (by simpa using hx.1))
  apply (he.filter_mono nhdsWithin_le_nhds).frequently.mono
  intro t ht
  refine ⟨ht, ?_⟩
  have hx2 : 0 ≤ x.2 := hx.2
  simpa [halfPlane, hv] using hx2

end OMA.P_mo_464331

open OMA.P_mo_464331

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_464331.main) := by
  intro h
  let n : E := EuclideanSpace.basisFun (Fin 3) ℝ 2
  have hn : S.Nonempty := ⟨L (1,1), ⟨(1,1), by norm_num [Q], rfl⟩⟩
  have hcon : IsConnected S :=
    ((isConnected_Ioi (a := (0 : ℝ))).prod (isConnected_Ioi (a := (0 : ℝ)))).image L L.continuous.continuousOn
  have hor : IsOrientedC1Surface S (fun _ => n) := by
    refine ⟨?_, continuous_const, ?_, ?_⟩
    · intro p hp
      refine ⟨Q, univ, L, (Lemb.isEmbedding.homeomorphImage Q).trans
        (Homeomorph.setCongr (univ_inter S).symm), isOpen_Ioi.prod isOpen_Ioi,
        isOpen_univ, mem_univ p, fun x => rfl, L.contDiff.contDiffOn, ?_⟩
      intro x hx
      rw [L.hasFDerivAt.fderiv]
      exact Linj
    · intro p
      simp [n]
    · intro p U W φ hU hW ⟨e, he⟩ hd x hx hφ v
      have hz (y : ℝ × ℝ) (hy : y ∈ U) : φ y 2 = 0 := by
        have hm : φ y ∈ S := by rw [← he ⟨y,hy⟩]; exact (e ⟨y,hy⟩).2.2
        obtain ⟨z, hz, hzφ⟩ := hm
        rw [← hzφ, L2]
      let P : E →L[ℝ] ℝ := PiLp.proj 2 _ 2
      have hmin : IsLocalMin (fun y => φ y 2) x := by
        apply IsMinOn.isLocalMin _ (hU.mem_nhds hx)
        intro y hy
        change φ x 2 ≤ φ y 2
        rw [hz x hx, hz y hy]
      have hf := P.hasFDerivAt.comp x ((hd.differentiableOn_one x hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
      have hh := hmin.hasFDerivAt_eq_zero hf
      have hh' := congrArg (fun f : (ℝ × ℝ) →L[ℝ] ℝ => f v) hh
      change inner ℝ (EuclideanSpace.basisFun (Fin 3) ℝ 2) _ = 0
      rw [EuclideanSpace.basisFun_inner]
      exact hh'
  have hc0 : IsEmbeddedC0SurfaceWithBoundary (closure S) := by
    intro p hp
    refine ⟨univ, univ, (Homeomorph.setCongr (univ_inter halfPlane)).trans (H.trans
      ((Lemb.isEmbedding.homeomorphImage C).trans (Homeomorph.setCongr (by rw [univ_inter, clS])))),
      isOpen_univ, isOpen_univ, mem_univ p⟩
  have h1 := h S (fun _ => n) hn hcon hor hc0 ⟨fun _ => n, continuous_const, fun _ => rfl⟩
  have hzero : (0 : E) ∈ closure S := by
    rw [clS]
    exact ⟨0, by change (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 0; exact ⟨le_rfl, le_rfl⟩, L.map_zero⟩
  obtain ⟨U,W,φ,e,hU,hW,h0,he,hd⟩ := h1 0 hzero
  let x := e.symm ⟨0,h0,hzero⟩
  have hx0 : φ x.1 = 0 := by rw [← he x]; exact congrArg Subtype.val (e.apply_symm_apply _)
  let D := fderivWithin ℝ φ (U ∩ halfPlane) x.1
  have hD : HasFDerivWithinAt φ D (U ∩ halfPlane) x.1 :=
    ((hd x.1 x.2).1.differentiableWithinAt (by norm_num)).hasFDerivWithinAt
  have ht := two_tangents U hU x.1 x.2 (1,0) rfl
  have ht' := two_tangents U hU x.1 x.2 (-(1,0)) (by simp)
  have hk : D (1,0) = 0 := by
    apply PiLp.ext
    intro i
    let P : E →L[ℝ] ℝ := PiLp.proj 2 _ i
    have hmin : IsMinOn (fun y => φ y i) (U ∩ halfPlane) x.1 := by
      intro y hy
      change φ x.1 i ≤ φ y i
      rw [hx0]
      exact Ccoord _ (by rw [← he ⟨y,hy⟩]; exact (e ⟨y,hy⟩).2.2) _
    have h := hmin.localize.hasFDerivWithinAt_eq_zero (P.hasFDerivAt.comp_hasFDerivWithinAt x.1 hD) ht ht'
    exact h
  have hbad := (hd x.1 x.2).2 (hk.trans D.map_zero.symm)
  exact one_ne_zero (congrArg Prod.fst hbad)
