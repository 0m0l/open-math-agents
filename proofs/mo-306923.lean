import OMAStatements.S_mo_306923

open Set Topology unitInterval OMA.S_mo_306923

namespace OMA.P_mo_306923

theorem glue {A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y]
    {S T : Set A} (hS : IsClosed S) (hT : IsClosed T) (cover : ∀ a, a ∈ S ∨ a ∈ T)
    (f : C(S, Y)) (g : C(T, Y)) (agree : ∀ a (hs : a ∈ S) (ht : a ∈ T), f ⟨a, hs⟩ = g ⟨a, ht⟩) :
    ∃ F : C(A, Y), (∀ a hs, F a = f ⟨a, hs⟩) ∧ (∀ a ht, F a = g ⟨a, ht⟩) := by
  classical
  let F (a : A) := if h : a ∈ S then f ⟨a, h⟩ else g ⟨a, (cover a).resolve_left h⟩
  have left (a) (h : a ∈ S) : F a = f ⟨a, h⟩ := dif_pos h
  have right (a) (h : a ∈ T) : F a = g ⟨a, h⟩ := by
    by_cases hs : a ∈ S
    · exact (left a hs).trans (agree a hs h)
    · exact dif_neg hs
  have hf : ContinuousOn F S := continuousOn_iff_continuous_domRestrict.mpr
    (f.continuous.congr fun a => (left a.1 a.2).symm)
  have hg : ContinuousOn F T := continuousOn_iff_continuous_domRestrict.mpr
    (g.continuous.congr fun a => (right a.1 a.2).symm)
  have hu : S ∪ T = univ := eq_univ_of_forall cover
  exact ⟨⟨F, continuousOn_univ.mp (hu ▸ hf.union_of_isClosed hg hS hT)⟩, left, right⟩

theorem rimClosed (n : ℕ) : IsClosed (rim n) := by
  have h : rim n = ⋃ i : Fin n, {x : Cube n | x i = 0} ∪ {x : Cube n | x i = 1} := by
    ext x
    simp [rim]
  rw [h]
  exact isClosed_iUnion_of_finite fun i =>
    (isClosed_eq (continuous_apply i) continuous_const).union
      (isClosed_eq (continuous_apply i) continuous_const)

theorem hornClosed (n : ℕ) : IsClosed (horn n) :=
  (isClosed_eq continuous_fst continuous_const).union ((rimClosed n).preimage continuous_snd)

def topFace (n : ℕ) : C(Cube n, boundary n) :=
  ⟨fun x => ⟨(1, x), Or.inr rfl⟩, (continuous_const.prodMk continuous_id).subtype_mk _⟩

theorem extend {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {p : C(E, X)} (hp : Serre p) {n : ℕ}
    (B : C(I × boundary n, X)) (u : C(boundary n, E)) (v : C(I × horn n, E))
    (hu : ∀ b, p (u b) = B (0, b))
    (hv : ∀ t z, p (v (t, z)) = B (t, hornInclusion n z))
    (huv : ∀ z, u (hornInclusion n z) = v (0, z)) :
    ∃ L : C(I × boundary n, E), (∀ t b, p (L (t, b)) = B (t, b)) ∧
      (∀ b, L (0, b) = u b) ∧ (∀ t z, L (t, hornInclusion n z) = v (t, z)) := by
  let A : Set (horn n) := {z | z.1.1 = 0}
  let S : Set (horn n) := {z | z.1.2 ∈ rim n}
  let a : C(A, E) := u.comp ((topFace n).comp ⟨fun z => z.1.1.2, by fun_prop⟩)
  let b : C(S, E) := v.comp ⟨fun z => (z.1.1.1, ⟨(1, z.1.1.2), Or.inr z.2⟩),
    (by fun_prop : Continuous fun z : S => z.1.1.1).prodMk
      ((by fun_prop : Continuous fun z : S => ((1 : I), z.1.1.2)).subtype_mk _)⟩
  obtain ⟨w, wa, wb⟩ := glue (S := A) (T := S) (isClosed_eq (by fun_prop) continuous_const)
    ((rimClosed n).preimage (by fun_prop)) (fun z => z.2) a b (by
      intro z hz hr
      change u (topFace n z.1.2) = v (z.1.1, ⟨(1, z.1.2), Or.inr hr⟩)
      change z.1.1 = 0 at hz
      rw [hz]
      exact huv ⟨(1, z.1.2), Or.inr hr⟩)
  let base : C(Cylinder n, X) := B.comp ⟨fun z => (z.1, topFace n z.2),
    continuous_fst.prodMk ((topFace n).continuous.comp continuous_snd)⟩
  obtain ⟨W, WP, WW⟩ := hp.1 n base w (by
    intro z
    rcases z.2 with hz | hr
    · rw [wa z hz]
      change p (u (topFace n z.1.2)) = B (z.1.1, topFace n z.1.2)
      rw [hz]
      exact hu _
    · rw [wb z hr]
      exact hv _ ⟨(1, z.1.2), Or.inr hr⟩)
  let H : Set (I × boundary n) := {z | z.2.1 ∈ horn n}
  let T : Set (I × boundary n) := {z | z.2.1.1 = 1}
  let l : C(H, E) := v.comp ⟨fun z => (z.1.1, ⟨z.1.2.1, z.2⟩),
    (by fun_prop : Continuous fun z : H => z.1.1).prodMk (continuous_subtype_val.comp
      (continuous_snd.comp continuous_subtype_val) |>.subtype_mk _)⟩
  let r : C(T, E) := W.comp ⟨fun z => (z.1.1, z.1.2.1.2), by fun_prop⟩
  obtain ⟨L, LH, LT⟩ := glue (S := H) (T := T) ((hornClosed n).preimage (by fun_prop))
    (isClosed_eq (by fun_prop) continuous_const) (fun z => z.2.2) l r (by
      rintro ⟨t, ⟨⟨j, x⟩, _⟩⟩ hh ht
      change j = 1 at ht
      subst j
      have hr : x ∈ rim n := hh.resolve_left (by simp)
      exact ((WW ⟨(t, x), Or.inr hr⟩).trans (wb _ hr)).symm)
  have top (t) (z : boundary n) (h : z.1.1 = 1) :
      L (t, z) = W (t, z.1.2) ∧ z = topFace n z.1.2 :=
    ⟨LT (t, z) h, Subtype.ext (Prod.ext h rfl)⟩
  refine ⟨L, ?_, ?_, fun t z => LH (t, hornInclusion n z) z.2⟩
  · intro t z
    rcases z.2 with h | h
    · rw [LH (t, z) h]
      exact hv t ⟨z.1, h⟩
    · obtain ⟨hl, hz⟩ := top t z h
      rw [hl, WP]
      exact congrArg (fun b => B (t, b)) hz.symm
  · intro z
    rcases z.2 with h | h
    · exact (LH (0, z) h).trans (huv ⟨z.1, h⟩).symm
    · obtain ⟨hl, hz⟩ := top 0 z h
      exact hl.trans ((WW ⟨(0, z.1.2), Or.inl rfl⟩).trans ((wa _ rfl).trans (congrArg u hz.symm)))

theorem radialContinuous (n : ℕ) : Continuous (fun z : I × Cylinder n => radial n z.1 z.2) := by
  have h : Continuous fun z : I × I => radialCoord z.1 z.2 := by
    apply Continuous.subtype_mk
    change Continuous fun z : I × I => (1 - (z.1 : ℝ)) * (z.2 : ℝ) + (z.1 : ℝ) / 2
    fun_prop
  exact (h.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
    (continuous_pi fun i => h.comp (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd.snd)))

@[simp] theorem radialZero (n) (z : Cylinder n) : radial n 0 z = z := by
  apply Prod.ext
  · apply Subtype.ext
    simp [radial, radialCoord]
  · funext i
    apply Subtype.ext
    simp [radial, radialCoord]

@[simp] theorem radialOne (n) (z : Cylinder n) : radial n 1 z = center n := by
  apply Prod.ext
  · apply Subtype.ext
    simp [radial, radialCoord, OMA.S_mo_306923.center, OMA.S_mo_306923.midpoint]
  · funext i
    apply Subtype.ext
    simp [radial, radialCoord, OMA.S_mo_306923.center, OMA.S_mo_306923.midpoint]

abbrev lower (n) : C(horn n, horn n) :=
  ⟨fun z => ⟨(0, z.1.2), Or.inl rfl⟩, (continuous_const.prodMk (continuous_snd.comp
    continuous_subtype_val)).subtype_mk _⟩

noncomputable def contract (n) :
    (ContinuousMap.id (horn n)).Homotopy (ContinuousMap.const _ (hornCorner n)) :=
  ContinuousMap.Homotopy.trans (f₁ := lower n)
    { toFun := fun z => ⟨(σ z.1 * z.2.1.1, z.2.1.2), z.2.2.imp
        (fun h => by simp [h]) id⟩
      continuous_toFun := ((continuous_symm.comp continuous_fst).mul
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)) |>.prodMk
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      map_zero_left := by intro x; apply Subtype.ext; simp
      map_one_left := by intro x; apply Subtype.ext; simp [lower] }
    { toFun := fun z => ⟨(0, fun i => σ z.1 * z.2.1.2 i), Or.inl rfl⟩
      continuous_toFun := (continuous_const.prodMk (continuous_pi fun i =>
        (continuous_symm.comp continuous_fst).mul ((continuous_apply i).comp
          (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))).subtype_mk _
      map_zero_left := by intro x; apply Subtype.ext; simp [lower]
      map_one_left := by intro x; apply Subtype.ext; simp [hornCorner, corner] }

end OMA.P_mo_306923

open OMA.P_mo_306923

theorem OMA.solution : type_of% @OMA.S_mo_306923.main := by
  intro E X _ _ p hp n φ s hs f
  let R : C(I × Cylinder n, X) := φ.comp ⟨fun z => radial n z.1 z.2, radialContinuous n⟩
  let B : C(I × boundary n, X) := R.comp ⟨fun z => (z.1, z.2.1), by fun_prop⟩
  have zero (b : boundary n) : B (0, b) = φ b.1 := congrArg φ (radialZero n b.1)
  have one (b : boundary n) : B (1, b) = φ (center n) := congrArg φ (radialOne n b.1)
  have iffProof : Prescribes p φ s f ↔
      ∃ L : HornLift p φ s, ∃ h : p (L.lift (1, hornCorner n)) = φ (center n),
        Joined (f (boundaryCorner n)) ⟨L.lift (1, hornCorner n), h⟩ := by
    constructor
    · rintro ⟨u, l, g, _, us, lp, l0, l1, ⟨H⟩⟩
      let L : HornLift p φ s :=
        ⟨l.comp ⟨fun z => (z.1, hornInclusion n z.2),
          continuous_fst.prodMk ((hornInclusion n).continuous.comp continuous_snd)⟩,
          fun t z => lp t (hornInclusion n z), fun z => (l0 _).trans (us z)⟩
      refine ⟨L, (lp 1 (boundaryCorner n)).trans (one (boundaryCorner n)), ⟨?_⟩⟩
      have he : g (boundaryCorner n) = ⟨L.lift (1, hornCorner n), (lp 1 (boundaryCorner n)).trans (one (boundaryCorner n))⟩ :=
        Subtype.ext (l1 _).symm
      exact he ▸ (H.evalAt (boundaryCorner n)).symm
    · rintro ⟨L, hc, ⟨q⟩⟩
      let e : C(horn n, Fiber p (φ (center n))) :=
        ⟨fun z => ⟨L.lift (1, z), (L.projects 1 z).trans (one (hornInclusion n z))⟩,
          (L.lift.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
      let a := f.comp (hornInclusion n)
      let hom (k : C(horn n, Fiber p (φ (center n)))) :
          k.Homotopy (ContinuousMap.const _ (k (hornCorner n))) :=
        (ContinuousMap.Homotopy.refl k).comp (contract n)
      let Q : (ContinuousMap.const (horn n) (a (hornCorner n))).Homotopy
          (ContinuousMap.const _ (e (hornCorner n))) :=
        ⟨q.toContinuousMap.comp ⟨Prod.fst, continuous_fst⟩, fun _ => q.source, fun _ => q.target⟩
      let H := ((hom a).trans Q).trans (hom e).symm
      obtain ⟨U, UP, U0, UH⟩ := extend hp (ContinuousMap.const _ (φ (center n)))
        ⟨fun b => (f b).1, continuous_subtype_val.comp f.continuous⟩
        ⟨fun z => (H z).1, continuous_subtype_val.comp H.continuous⟩
        (fun b => (f b).2) (fun t z => (H (t, z)).2)
        (fun z => (congrArg Subtype.val (H.map_zero_left z)).symm)
      let G : (f.Homotopy ⟨fun b => ⟨U (1, b), UP 1 b⟩,
          (U.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩) :=
        ⟨⟨fun z => ⟨U z, UP z.1 z.2⟩, U.continuous.subtype_mk _⟩,
          fun b => Subtype.ext (U0 b), fun _ => rfl⟩
      let rev (A : Type) [TopologicalSpace A] : C(I × A, I × A) :=
        ⟨fun z => (σ z.1, z.2), (continuous_symm.comp continuous_fst).prodMk continuous_snd⟩
      obtain ⟨V, VP, V0, VH⟩ := extend hp (B.comp (rev (boundary n)))
        ⟨fun b => U (1, b), U.continuous.comp (continuous_const.prodMk continuous_id)⟩
        (L.lift.comp (rev (horn n))) (fun b => (UP 1 b).trans (by simpa [rev] using (one b).symm))
        (fun t z => L.projects (σ t) z) (by
          intro z
          exact (UH 1 z).trans (by simpa [rev, e] using congrArg Subtype.val (H.map_one_left z)))
      let F := V.comp (rev (boundary n))
      have FP (t) (b : boundary n) : p (F (t, b)) = B (t, b) := by
        simpa [F, rev] using VP (σ t) b
      refine ⟨⟨fun b => F (0, b), F.continuous.comp (continuous_const.prodMk continuous_id)⟩,
        F, _, fun b => (FP 0 b).trans (zero b), ?_, FP, fun _ => rfl, ?_, ⟨G.symm⟩⟩
      · intro z
        exact (by simpa [F, rev] using VH 1 z : F (0, hornInclusion n z) = L.lift (0, z)).trans
          (L.initial z)
      · intro b
        simpa [F, rev] using V0 b
  refine ⟨iffProof, fun connected => iffProof.mpr ?_⟩
  obtain ⟨u, up, us⟩ := hp.1 n φ s hs
  obtain ⟨l, lp, l0⟩ := hp.2 n R u (fun z => (up z).trans (congrArg φ (radialZero n z)).symm)
  let L : HornLift p φ s :=
    ⟨l.comp ⟨fun z => (z.1, z.2.1), by fun_prop⟩, fun t z => lp (t, z.1),
      fun z => (l0 z.1).trans (us z)⟩
  exact ⟨L, (L.projects 1 (hornCorner n)).trans (one (boundaryCorner n)), connected _ _⟩
