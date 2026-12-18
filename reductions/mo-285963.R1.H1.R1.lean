import OMAReductions.R_mo_285963_R1

/-!
Source: karpasi, Two possible generalizations of a theorem of Kotlov about the
Hamming cube, https://mathoverflow.net/questions/285963.
Credit: Sudharsan Rajendiran (statement) and @UlteriorAI (parent reduction).

Fix the coordinates outside the union of the two directions and project away
their shared free coordinates. Intact cubes and their common facets lift back
by restoring these shared coordinates as free coordinates. The remaining
directions are complementary and both have size equal to the exchange distance.
-/

namespace OMA.R_mo_285963_R1_H1_R1

open OMA.S_mo_285963

/-- Three exchanges reduce to complementary three-dimensional directions on six axes. -/
def H1 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A D : Finset ι),
    A.card = 3 → D.card = 3 → Disjoint A D → A ∪ D = Finset.univ →
    ∀ (S : Finset (ι → Bool)) (w : ι → Bool),
      let cubeOn (F : Finset ι) (x : ι → Bool) : Set (ι → Bool) :=
        {y | ∀ i, i ∉ F → y i = x i}
      let intact (C : Set (ι → Bool)) : Prop :=
        (∃ (F : Finset ι) (z : ι → Bool), F.card = 3 ∧ C = cubeOn F z) ∧
          ∀ y ∈ C, y ∉ S
      let facetOn (C C' : Set (ι → Bool)) : Prop :=
        intact C ∧ intact C' ∧
          ∃ (F : Finset ι) (z : ι → Bool), F.card = 2 ∧ cubeOn F z ⊆ C ∧ cubeOn F z ⊆ C'
      (∀ u ∈ S, ∀ v ∈ S, v ∈ cubeOn A u → u = v) →
      (∀ y ∈ cubeOn A w, y ∉ S) →
      ∃ x, intact (cubeOn D x) ∧ Relation.ReflTransGen facetOn (cubeOn A w) (cubeOn D x)

/-- Larger exchanges reduce to two complementary directions of equal size. -/
def H2 : Prop :=
  ∀ r : ℕ, 4 ≤ r → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A D : Finset ι),
    A.card = r → D.card = r → Disjoint A D → A ∪ D = Finset.univ →
    ∀ (S : Finset (ι → Bool)) (w : ι → Bool),
      let cubeOn (F : Finset ι) (x : ι → Bool) : Set (ι → Bool) :=
        {y | ∀ i, i ∉ F → y i = x i}
      let intact (C : Set (ι → Bool)) : Prop :=
        (∃ (F : Finset ι) (z : ι → Bool), F.card = r ∧ C = cubeOn F z) ∧
          ∀ y ∈ C, y ∉ S
      let facetOn (C C' : Set (ι → Bool)) : Prop :=
        intact C ∧ intact C' ∧
          ∃ (F : Finset ι) (z : ι → Bool), F.card = r - 1 ∧ cubeOn F z ⊆ C ∧ cubeOn F z ⊆ C'
      (∀ u ∈ S, ∀ v ∈ S, v ∈ cubeOn A u → u = v) →
      (∀ y ∈ cubeOn A w, y ∉ S) →
      ∃ x, intact (cubeOn D x) ∧ Relation.ReflTransGen facetOn (cubeOn A w) (cubeOn D x)

theorem main : H1 → H2 → OMA.R_mo_285963_R1.H1 := by
  classical
  intro h6 hlarge n k _ _ S _ A hA htrans w hw D hD hr
  let U := A ∩ D
  let E := (A \ D) ∪ (D \ A)
  let e : E ↪ Fin n := Function.Embedding.subtype (· ∈ E)
  let M : Finset E := Finset.univ.filter fun i => (i : Fin n) ∈ A
  let N := Finset.univ \ M
  let r := M.card
  let proj (z : Fin n → Bool) : E → Bool := fun i => z i
  let extend (x : E → Bool) (i : Fin n) : Bool := if h : i ∈ E then x ⟨i, h⟩ else w i
  let cut := S.filter fun z => ∀ i ∉ A ∪ D, z i = w i
  let obs := cut.image proj
  let cubeOn (C : Finset E) (x : E → Bool) : Set (E → Bool) :=
    {y | ∀ i, i ∉ C → y i = x i}
  let intact (C : Set (E → Bool)) : Prop :=
    (∃ (F : Finset E) (z : E → Bool), F.card = r ∧ C = cubeOn F z) ∧
      ∀ y ∈ C, y ∉ obs
  let facetOn (C C' : Set (E → Bool)) : Prop :=
    intact C ∧ intact C' ∧
      ∃ (F : Finset E) (z : E → Bool), F.card = r - 1 ∧ cubeOn F z ⊆ C ∧ cubeOn F z ⊆ C'
  let lift (C : Set (E → Bool)) : Set (Fin n → Bool) :=
    {z | (∀ i ∉ A ∪ D, z i = w i) ∧ proj z ∈ C}
  let fullDirection (C : Finset E) := U ∪ C.map e

  have hsplit (i : Fin n) : i ∈ A ∪ D ↔ i ∈ U ∨ i ∈ E := by
    simp only [U, E, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hdisj : Disjoint U E := by
    refine Finset.disjoint_left.2 fun i hi hj => ?_
    simp only [U, E, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at hi hj
    tauto
  have hM (i : E) : i ∈ M ↔ (i : Fin n) ∈ A := by simp [M]
  have hN (i : E) : i ∈ N ↔ (i : Fin n) ∈ D := by
    have he := i.property
    simp only [E, Finset.mem_union, Finset.mem_sdiff] at he
    simp only [N, Finset.mem_sdiff, Finset.mem_univ, true_and, hM]
    tauto
  have hmap (C : Finset E) (Q : Finset (Fin n)) (h : ∀ i : E, i ∈ C ↔ (i : Fin n) ∈ Q) :
      C.map e = E ∩ Q := by
    ext i
    constructor
    · intro hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
      exact Finset.mem_inter.mpr ⟨j.property, (h j).mp hj⟩
    · intro hi
      obtain ⟨he, hq⟩ := Finset.mem_inter.mp hi
      exact Finset.mem_map.mpr ⟨⟨i, he⟩, (h ⟨i, he⟩).mpr hq, rfl⟩
  have hmapM : M.map e = A \ D := by
    rw [hmap M A hM]
    ext i
    simp only [E, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    tauto
  have hfullM : fullDirection M = A := by
    change U ∪ M.map e = A
    rw [hmapM]
    ext i
    simp only [U, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hfullN : fullDirection N = D := by
    change U ∪ N.map e = D
    rw [hmap N D hN]
    ext i
    simp only [U, E, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hcard (C : Finset E) : (fullDirection C).card = U.card + C.card := by
    have hsub : C.map e ⊆ E := by
      intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
      exact j.property
    change (U ∪ C.map e).card = U.card + C.card
    rw [Finset.card_union_of_disjoint (hdisj.mono_right hsub), Finset.card_map]
  have hUr : U.card + r = k := by
    change U.card + M.card = k
    rw [← hcard M, hfullM, hA]
  have hNr : N.card = r := by
    have h := hcard N
    rw [hfullN, hD] at h
    omega
  have hr' : 3 ≤ r := by
    rw [← hmapM, Finset.card_map] at hr
    exact hr

  have agreeOffA {x y : Fin n → Bool} (hx : ∀ i ∉ A ∪ D, x i = w i)
      (hy : ∀ i ∉ A ∪ D, y i = w i) (h : proj x ∈ cubeOn M (proj y)) : x ∈ cube A y := by
    intro i hiA
    by_cases hiD : i ∈ D
    · let j : E := ⟨i, Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hiD, hiA⟩))⟩
      exact h j (fun hj => hiA ((hM j).mp hj))
    · have hnot : i ∉ A ∪ D := by simp [hiA, hiD]
      exact (hx i hnot).trans (hy i hnot).symm
  have hobs : ∀ u ∈ obs, ∀ v ∈ obs, v ∈ cubeOn M u → u = v := by
    intro u hu v hv hm
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hxS, hxC⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyS, hyC⟩ := Finset.mem_filter.mp hy
    exact congrArg proj (htrans x hxS y hyS (agreeOffA hyC hxC hm))
  have hstart : ∀ y ∈ cubeOn M (proj w), y ∉ obs := by
    intro y hy hyobs
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hyobs
    obtain ⟨hzS, hzC⟩ := Finset.mem_filter.mp hz
    exact hw z (agreeOffA hzC (fun _ _ => rfl) hy) hzS

  have fullMem {C : Finset E} {i : E} (hi : i ∈ C) : (i : Fin n) ∈ fullDirection C :=
    Finset.mem_union.mpr (Or.inr (Finset.mem_map.mpr ⟨i, hi, rfl⟩))
  have fullNonmem {C : Finset E} {i : E} (hi : i ∉ C) : (i : Fin n) ∉ fullDirection C := by
    intro hf
    rcases Finset.mem_union.mp hf with hu | hm
    · exact Finset.disjoint_left.mp hdisj hu i.property
    · obtain ⟨j, hj, hj'⟩ := Finset.mem_map.mp hm
      exact hi (Subtype.ext (show (j : Fin n) = (i : Fin n) from hj') ▸ hj)
  have fullSub (C : Finset E) : fullDirection C ⊆ A ∪ D := by
    intro i hi
    apply (hsplit i).mpr
    rcases Finset.mem_union.mp hi with hu | hm
    · exact Or.inl hu
    · obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hm
      exact Or.inr j.property
  have liftCube (C : Finset E) (x : E → Bool) :
      lift (cubeOn C x) = cube (fullDirection C) (extend x) := by
    ext z
    constructor
    · rintro ⟨hfix, hz⟩ i hi
      by_cases he : i ∈ E
      · have hc : (⟨i, he⟩ : E) ∉ C := fun hc => hi (fullMem hc)
        simpa [proj, extend, he] using hz ⟨i, he⟩ hc
      · have hu : i ∉ U := fun hu => hi (Finset.mem_union.mpr (Or.inl hu))
        have hnot : i ∉ A ∪ D := fun h => ((hsplit i).mp h).elim hu he
        simpa [extend, he] using hfix i hnot
    · intro hz
      refine ⟨?_, ?_⟩
      · intro i hi
        have he : i ∉ E := fun he => hi ((hsplit i).mpr (Or.inr he))
        simpa [extend, he] using hz i (fun h => hi (fullSub C h))
      · intro j hj
        simpa [proj, extend, j.property] using hz j (fullNonmem hj)
  have liftOff (C : Set (E → Bool)) (h : intact C) : IsKCubeOff S k (lift C) := by
    obtain ⟨⟨F, x, hF, rfl⟩, hoff⟩ := h
    refine ⟨⟨fullDirection F, extend x, ?_, liftCube F x⟩, ?_⟩
    · rw [hcard F, hF]; exact hUr
    · rintro z ⟨hzC, hz⟩ hzS
      exact hoff (proj z) hz (Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hzS, hzC⟩, rfl⟩)
  have liftAdj (C C' : Set (E → Bool)) (h : facetOn C C') : FacetAdj S k (lift C) (lift C') := by
    obtain ⟨hC, hC', F, x, hF, hsub, hsub'⟩ := h
    refine ⟨liftOff C hC, liftOff C' hC', fullDirection F, extend x, ?_, ?_, ?_⟩
    · rw [hcard F, hF]
      omega
    · rw [← liftCube]
      rintro z ⟨hz, hm⟩
      exact ⟨hz, hsub hm⟩
    · rw [← liftCube]
      rintro z ⟨hz, hm⟩
      exact ⟨hz, hsub' hm⟩
  have liftReach {C C' : Set (E → Bool)} (h : Relation.ReflTransGen facetOn C C') :
      Relation.ReflTransGen (FacetAdj S k) (lift C) (lift C') := by
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact ih.tail (liftAdj _ _ hstep)

  have hMN : Disjoint M N := Finset.disjoint_left.mpr fun i hi hj => (Finset.mem_sdiff.mp hj).2 hi
  have hAll : M ∪ N = Finset.univ := by
    ext i
    simp [N]
  have hExtend : extend (proj w) = w := by
    funext i
    by_cases he : i ∈ E <;> simp [extend, proj, he]
  have hroute : ∃ x, intact (cubeOn N x) ∧
      Relation.ReflTransGen facetOn (cubeOn M (proj w)) (cubeOn N x) := by
    by_cases he : r = 3
    · have hM3 : M.card = 3 := he
      have hN3 : N.card = 3 := hNr.trans he
      simpa only [intact, facetOn, cubeOn, he] using
        h6 E M N hM3 hN3 hMN hAll obs (proj w) hobs hstart
    · exact hlarge r (by omega) E M N rfl hNr hMN hAll obs (proj w) hobs hstart
  obtain ⟨x, hx, hpath⟩ := hroute
  refine ⟨extend x, ?_, ?_⟩
  · simpa only [liftCube, hfullN] using liftOff _ hx
  · simpa only [liftCube, hfullM, hfullN, hExtend] using liftReach hpath

end OMA.R_mo_285963_R1_H1_R1
