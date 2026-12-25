import OMAStatements.S_mo_272171

namespace OMA_Helpers
open OMA.S_mo_272171

lemma sq_eq : (squareLattice : Set Plane) =
    (Prod.map (Int.cast : ℤ → ℝ) (Int.cast : ℤ → ℝ)) '' Set.univ := by
  ext ⟨a, b⟩
  simp only [squareLattice, AddSubgroup.coe_prod, Set.mem_prod, SetLike.mem_coe,
    AddSubgroup.mem_zmultiples_iff, Set.image_univ, Set.mem_range, Prod.exists, Prod.map,
    Prod.mk.injEq, zsmul_eq_mul, mul_one]
  exact ⟨fun ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ => ⟨m, n, hm, hn⟩, fun ⟨m, n, hm, hn⟩ => ⟨⟨m, hm⟩, ⟨n, hn⟩⟩⟩

lemma sq_disc : IsDiscrete (squareLattice : Set Plane) := by
  rw [sq_eq]
  exact IsDiscrete.univ.image
    (Int.isClosedEmbedding_coe_real.isInducing.prodMap Int.isClosedEmbedding_coe_real.isInducing)

lemma hq : IsLocalHomeomorph (q squareLattice) :=
  (squareLattice.isAddQuotientCoveringMap_of_comm sq_disc).isCoveringMap.isLocalHomeomorph

lemma dual_eq : dualLattice squareLattice = squareLattice := by
  ext ⟨a, b⟩
  simp only [squareLattice, AddSubgroup.mem_prod, AddSubgroup.mem_zmultiples_iff,
    zsmul_eq_mul, mul_one]
  constructor
  · intro h
    obtain ⟨m, hm⟩ := h (1, 0) (AddSubgroup.mem_prod.2 ⟨⟨1, by simp⟩, ⟨0, by simp⟩⟩)
    obtain ⟨n, hn⟩ := h (0, 1) (AddSubgroup.mem_prod.2 ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩)
    exact ⟨⟨m, by simp [dot] at hm; linarith⟩, ⟨n, by simp [dot] at hn; linarith⟩⟩
  · rintro ⟨⟨m, rfl⟩, ⟨n, rfl⟩⟩ u hu
    simp only [squareLattice, AddSubgroup.mem_prod, AddSubgroup.mem_zmultiples_iff,
      zsmul_eq_mul, mul_one] at hu
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hu
    exact ⟨i * m + j * n, by simp [dot, ← hi, ← hj]⟩

lemma lh_left {X : Type*} [TopologicalSpace X] {f : Plane → X} (hf : IsLocalHomeomorph f) :
    IsLocalHomeomorph (fun v : Cover => (v.1, f v.2)) := by
  intro x
  obtain ⟨e, hx, he⟩ := hf x.2
  refine ⟨(OpenPartialHomeomorph.refl Plane).prod e, ?_, ?_⟩
  · simp [hx]
  · funext v; simp [he]

lemma lh_right {X : Type*} [TopologicalSpace X] {f : Plane → X} (hf : IsLocalHomeomorph f) :
    IsLocalHomeomorph (fun v : Cover => (f v.1, v.2)) := by
  intro x
  obtain ⟨e, hx, he⟩ := hf x.1
  refine ⟨e.prod (OpenPartialHomeomorph.refl Plane), ?_, ?_⟩
  · simp [hx]
  · funext v; simp [he]

def Imap : Cover →ₗ[ℝ] Cover where
  toFun v := ((-v.2.1, -v.2.2), (v.1.1, v.1.2))
  map_add' a b := by ext <;> simp <;> ring
  map_smul' c a := by ext <;> simp

def Jmap : Cover →ₗ[ℝ] Cover where
  toFun v := ((-v.1.2, v.1.1), (v.2.2, -v.2.1))
  map_add' a b := by ext <;> simp <;> ring
  map_smul' c a := by ext <;> simp

lemma hk : FlatHyperkahler Imap Jmap (Imap ∘ₗ Jmap) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hv
    simp only [metric, dot]
    by_contra h
    apply hv
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
    have hc : c = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
    have hd : d = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
    subst ha hb hc hd; rfl
  · intro v; refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [Imap, Jmap]
  · intro v; refine ⟨rfl, ?_⟩; ext <;> simp [Imap, Jmap]
  · intro u v; refine ⟨?_, ?_, ?_⟩ <;> simp [Imap, Jmap, metric, dot] <;> ring
  · intro u v; simp [Imap, metric, omega, dot]; ring

end OMA_Helpers

open OMA_Helpers OMA.S_mo_272171 in
theorem OMA.solution : type_of% @OMA.S_mo_272171.main := by
  intro L Ldual
  have hd : Ldual = L := dual_eq
  have hqL : IsLocalHomeomorph (q L) := hq
  refine ⟨hd, hqL, lh_left hqL, hd ▸ lh_left hqL, lh_right hqL,
    fun l a => (hasFDerivAt_id a).add_const l, ⟨_, _, _, hk⟩, ?_, ?_⟩
  · intro u v
    refine ⟨?_, ?_, ?_⟩ <;> simp [omega, volume, dot] <;> ring
  · clear_value Ldual L
    subst hd
    refine ⟨(Homeomorph.prodComm _ _).trans
      (Homeomorph.prodCongr (Homeomorph.refl _) (Homeomorph.neg Plane)),
      (LinearEquiv.prodComm ℝ Plane Plane).trans
        (LinearEquiv.prodCongr (LinearEquiv.refl ℝ Plane) (LinearEquiv.neg ℝ)), ?_, ?_⟩
    · intro v; rfl
    · intro u v; simp [omega, dot]; ring
