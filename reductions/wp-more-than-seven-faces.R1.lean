import OMAStatements.S_wp_more_than_seven_faces

/-! Glue the disks according to an abstract edge pairing. The spatial map
descends through the pairing and compactness makes the descent an embedding.
Thus local charts need only be built on the abstract quotient. -/

namespace OMA.R_wp_more_than_seven_faces_R1

open OMA.S_wp_more_than_seven_faces

-- Spatial realization with prescribed coincidences and one-sided side tests.
def H1 : Prop :=
  let Disk := ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
  ∃ (n : ℕ) (_ : 7 < n) (r : Setoid (Fin n × Disk)) (p : Fin n × Disk → E3),
  let seam := fun i j : Fin n => {x : Disk | ∃ y, r.r (i, x) (j, y)}
  let patch := fun i : Fin n => Set.range fun x => p (i, x)
  (
    (∀ i x y, r.r (i, x) (i, y) → x = y) ∧
    (∀ i (x : Disk), ‖x.val‖ = 1 ↔ ∃ j, i ≠ j ∧ x ∈ seam i j) ∧
    (∀ i j, i ≠ j → Nonempty (↥(seam i j) ≃ₜ ↥(Set.Icc (0 : ℝ) 1))) ∧
    (∀ i j k, i ≠ j → i ≠ k → j ≠ k → (seam i j ∩ seam i k).Subsingleton)) ∧
    Continuous p ∧ (∀ a b, r.r a b ↔ p a = p b) ∧
    (∀ i, Coplanar ℝ (patch i) ∧ ∃ T : Finset (Fin 3 → E3),
      patch i = ⋃ t ∈ T, convexHull ℝ (Set.range t)) ∧
    (∀ i j, i ≠ j → ¬ Coplanar ℝ (patch i ∪ patch j) ∧
      IsWholeSide (patch i) ((fun x => p (i, x)) '' seam i j))

-- Intrinsic chart problem for finite disk gluings with closed relation.
def H2 : Prop :=
  let Disk := ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
  ∀ (n : ℕ) (r : Setoid (Fin n × Disk)),
  let seam := fun i j : Fin n => {x : Disk | ∃ y, r.r (i, x) (j, y)}
  (
    (∀ i x y, r.r (i, x) (i, y) → x = y) ∧
    (∀ i (x : Disk), ‖x.val‖ = 1 ↔ ∃ j, i ≠ j ∧ x ∈ seam i j) ∧
    (∀ i j, i ≠ j → Nonempty (↥(seam i j) ≃ₜ ↥(Set.Icc (0 : ℝ) 1))) ∧
    (∀ i j k, i ≠ j → i ≠ k → j ≠ k → (seam i j ∩ seam i k).Subsingleton)) →
    IsClosed {z : (Fin n × Disk) × (Fin n × Disk) | r.r z.1 z.2} →
    ∀ x : Quotient r, ∃ V : Set (Quotient r), IsOpen V ∧ x ∈ V ∧
      Nonempty (↥V ≃ₜ EuclideanSpace ℝ (Fin 2))

theorem main : H1 → H2 → type_of% @OMA.S_wp_more_than_seven_faces.main := by
  intro build charts
  let Disk := ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
  obtain ⟨n, hn, r, p, hr, hp, ker, faces, sides⟩ := build
  let seam := fun i j : Fin n => {x : Disk | ∃ y, r.r (i, x) (j, y)}
  let patch := fun i : Fin n => Set.range fun x => p (i, x)

  have closed : IsClosed {z : (Fin n × Disk) × (Fin n × Disk) | r.r z.1 z.2} := by
    simp only [ker]
    exact isClosed_eq (hp.comp continuous_fst) (hp.comp continuous_snd)
  have edge (i j : Fin n) :
      (fun x => p (i, x)) '' seam i j = patch i ∩ patch j := by
    ext a
    constructor
    · rintro ⟨x, ⟨y, h⟩, rfl⟩
      exact ⟨⟨x, rfl⟩, ⟨y, ((ker _ _).mp h).symm⟩⟩
    · rintro ⟨⟨x, rfl⟩, ⟨y, h⟩⟩
      exact ⟨x, ⟨y, (ker _ _).mpr h.symm⟩, rfl⟩
  refine ⟨n, hn, patch, ?_, fun i j h => (sides i j h).1, ?_, ?_⟩
  · intro i
    have hc : Continuous (fun x : Disk => p (i, x)) :=
      hp.comp (continuous_const.prodMk continuous_id)
    have hi : Function.Injective (fun x : Disk => p (i, x)) :=
      fun x y h => hr.1 i x y ((ker _ _).mpr h)
    exact ⟨(faces i).1, (faces i).2, ⟨(hc.isClosedEmbedding hi).isEmbedding.toHomeomorph.symm⟩⟩
  · intro i j h
    constructor
    · rw [← edge]
      exact (sides i j h).2
    · rw [Set.inter_comm, ← edge]
      exact (sides j i h.symm).2
  · let q : Quotient r → E3 := Quotient.lift p (fun a b => (ker a b).mp)
    have qc : Continuous q := isQuotientMap_quotient_mk'.continuous_iff.mpr hp
    have qi : Function.Injective q := by
      intro a b
      induction a using Quotient.inductionOn with
      | _ x =>
        induction b using Quotient.inductionOn with
        | _ y => exact fun h => Quotient.sound ((ker x y).mpr h)
    have emb := (qc.isClosedEmbedding qi).isEmbedding
    have cover : (⋃ i, patch i) = Set.range q := by
      ext a
      rw [Set.mem_iUnion]
      constructor
      · rintro ⟨i, x, rfl⟩
        exact ⟨Quotient.mk r (i, x), rfl⟩
      · rintro ⟨z, rfl⟩
        induction z using Quotient.inductionOn with
        | _ x => exact ⟨x.1, x.2, rfl⟩
    rw [cover]
    rintro _ ⟨z, rfl⟩
    obtain ⟨V, hv, hz, ⟨chart⟩⟩ := charts n r hr closed z
    obtain ⟨U, hu, hpre⟩ := emb.isInducing.isOpen_iff.mp hv
    have he : Topology.IsEmbedding (V.domRestrict q) :=
      emb.comp Topology.IsEmbedding.subtypeVal
    have eq : Set.range (V.domRestrict q) = Set.range q ∩ U := by
      rw [Set.range_domRestrict, ← hpre, Set.image_preimage_eq_inter_range, Set.inter_comm]
    refine ⟨U, hu, show z ∈ q ⁻¹' U from hpre.symm ▸ hz, ?_⟩
    exact ⟨(Homeomorph.setCongr eq.symm).trans (he.toHomeomorph.symm.trans chart)⟩

end OMA.R_wp_more_than_seven_faces_R1
