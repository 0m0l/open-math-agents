import OMAReductions.R_erdos_132_R1_H2_R1_H2_R2

/-!
# Rare distances for points on a circle with optional center (`erdos-132.R1.H2.R1.H2.R2.H1`)

Two distinct circles in `ℝ²` intersect in at most two points. Removing the optional center `o`
leaves `B = A.erase o` on the circle of radius `r` around `o` with `|B| ≥ 2k + 2`:
- Every distance `d ≠ r` occurs at most twice from any `x ∈ B` and never from `o`, giving
  `pairMultiplicity A d ≤ |B| ≤ |A|`.
- Fixing any `p ∈ B`, the `|B| - 1 ≥ 2k + 1` points of `B.erase p` realize at least `k + 1`
  distinct distances from `p`; dropping at most the radius `r` leaves at least `k` rare distances.

Credit: @DPS0340
Shorter proof by @i-qedaudit using uniqueness of the triangle circumcenter.
-/

open Finset OMA.S_erdos_132

namespace Erdos132Circle

/-- Three distinct cospherical points form a triangle spanning the plane,
so two circles containing them would have the same circumcenter. -/
lemma circle_inter_le_two (o p : EuclideanSpace ℝ (Fin 2)) (hpo : p ≠ o) (r d : ℝ)
    (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (hS : ∀ x ∈ S, dist x o = r ∧ dist x p = d) : S.card ≤ 2 := by
  by_contra! many
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp many
  have cs : EuclideanGeometry.Cospherical (S : Set _) := ⟨o,r,fun x hx => (hS x hx).1⟩
  let T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 :=
    ⟨![x,y,z],cs.affineIndependent_of_mem_of_ne hx hy hz hxy hxz hyz⟩
  have span := T.span_eq_top finrank_euclideanSpace_fin
  have center (w) (s : ℝ) (h : ∀ a ∈ S, dist a w = s) : w = T.circumcenter := by
    refine T.eq_circumcenter_of_dist_eq (by rw [span]; trivial) (r := s) ?_
    intro i
    fin_cases i <;> first | exact h x hx | exact h y hy | exact h z hz
  exact hpo ((center p d (fun a ha => (hS a ha).2)).trans
    (center o r (fun a ha => (hS a ha).1)).symm)

lemma card_le_erase_add_one {α : Type*} [DecidableEq α] (s : Finset α) (a : α) :
    s.card ≤ (s.erase a).card+1 := by
  by_cases h : a ∈ s
  · rw [card_erase_add_one h]
  · simp [erase_eq_of_notMem h]

end Erdos132Circle

theorem OMA.solution : OMA.R_erdos_132_R1_H2_R1_H2_R2.H1 := by
  classical
  intro A o r onCircle k hk
  let B := A.erase o
  have point {x} (hx : x ∈ B) : x ≠ o ∧ dist x o = r := by
    obtain ⟨ne,mem⟩ := mem_erase.mp hx
    exact ⟨ne,(onCircle x mem).resolve_left ne⟩
  have capped (p) (hp : p ∈ B) (d : ℝ) (S : Finset _) (sub : S ⊆ B)
      (distance : ∀ x ∈ S, dist p x = d) : S.card ≤ 2 :=
    Erdos132Circle.circle_inter_le_two o p (point hp).1 r d S
      (fun x hx => ⟨(point (sub hx)).2,(dist_comm x p).trans (distance x hx)⟩)
  have nB : 2*k+2 ≤ B.card := by
    have := Erdos132Circle.card_le_erase_add_one A o
    change 2*k+2 ≤ (A.erase o).card
    omega
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < B.card by omega)
  let C := B.erase p
  let D := C.image (dist p)
  have nC : C.card = B.card-1 := card_erase_of_mem hp
  have nD : k+1 ≤ D.card := by
    have rows : C.card = ∑ d ∈ D, (C.filter (fun q => dist p q = d)).card :=
      card_eq_sum_card_image (dist p) C
    have lim : (∑ d ∈ D, (C.filter (fun q => dist p q = d)).card) ≤ ∑ _d ∈ D, 2 :=
      sum_le_sum fun d _ => capped p hp d _ ((filter_subset _ _).trans (erase_subset _ _))
        (fun q hq => (mem_filter.mp hq).2)
    simp only [sum_const,smul_eq_mul] at lim
    omega
  have rare : D.erase r ⊆ rareDistances A := by
    intro d hd
    obtain ⟨ne,hdD⟩ := mem_erase.mp hd
    obtain ⟨q,hq,eq⟩ := mem_image.mp hdD
    have realized : d ∈ A.offDiag.image (fun z => dist z.1 z.2) :=
      mem_image.mpr ⟨(p,q),mem_offDiag.mpr ⟨(mem_erase.mp hp).2,
        (mem_erase.mp (mem_erase.mp hq).2).2,(mem_erase.mp hq).1.symm⟩,eq⟩
    refine mem_filter.mpr ⟨realized,OMA.R_erdos_132_R1.multiplicity_pos realized,?_⟩
    let F := A.offDiag.filter (fun z => dist z.1 z.2 = d)
    let Y := fun x => (B.filter (fun y => dist x y = d)).image (fun y => (x,y))
    have avoid {x y} (hy : y ∈ A) (hxy : x ≠ y) (e : dist x y = d) : x ≠ o := by
      intro h
      subst x
      exact ne (e.symm.trans ((dist_comm o y).trans ((onCircle y hy).resolve_left hxy.symm)))
    have sub : F ⊆ B.biUnion Y := by
      rintro ⟨x,y⟩ h
      obtain ⟨hoff,e⟩ := mem_filter.mp h
      obtain ⟨hx,hy,hxy⟩ := mem_offDiag.mp hoff
      have hxB := mem_erase.mpr ⟨avoid hy hxy e,hx⟩
      have hyB := mem_erase.mpr ⟨avoid hx hxy.symm ((dist_comm y x).trans e),hy⟩
      exact mem_biUnion.mpr ⟨x,hxB,mem_image.mpr ⟨y,mem_filter.mpr ⟨hyB,e⟩,rfl⟩⟩
    have two : F.card ≤ B.card*2 := (card_le_card sub).trans
      (card_biUnion_le_card_mul B Y 2 (fun x hx => card_image_le.trans
        (capped x hx d _ (filter_subset _ _) (fun y hy => (mem_filter.mp hy).2))))
    have size : B.card ≤ A.card := card_erase_le
    change F.card/2 ≤ A.card
    omega
  have rem := Erdos132Circle.card_le_erase_add_one D r
  have bound := card_le_card rare
  omega
