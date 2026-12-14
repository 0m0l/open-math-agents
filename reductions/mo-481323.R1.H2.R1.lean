import OMAReductions.R_mo_481323_R1

/-! The diagonal edge parity handles the odd cases. A coordinate contraction
handles the case where every vertex has both kinds of adjacent-quadrant edges. -/

namespace QuadrantContraction

private theorem inward_nonneg {x : ℝ} (h : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ min x (1-x) := le_min h.1 (sub_nonneg.mpr h.2)

private theorem inward_le_half (x : ℝ) : min x (1-x) ≤ 1/2 := by
  by_cases h : x < 1/2
  · exact (min_le_left _ _).trans h.le
  · exact (min_le_right _ _).trans (by linarith)

private theorem same_half_sq_le {x y M : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (same : x < 1/2 ↔ y < 1/2)
    (hX : min x (1-x) ≤ M) (hY : min y (1-y) ≤ M) : (x-y)^2 ≤ M^2 := by
  have bound (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a ≤ M) (hb' : b ≤ M) :
      (a-b)^2 ≤ M^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ M+a-b by linarith) (show 0 ≤ M-a+b by linarith)]
  by_cases h : x < 1/2
  · have h' := same.mp h
    rw [min_eq_left (by linarith)] at hX hY
    exact bound x y hx.1 hy.1 hX hY
  · have h' := mt same.mpr h
    rw [min_eq_right (by linarith)] at hX hY
    have he := bound (1-x) (1-y) (by linarith [hx.2]) (by linarith [hy.2]) hX hY
    nlinarith only [he]

private theorem inward_sum_le_other_sq {a b c d : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (same : c < 1/2 ↔ d < 1/2) (energy : (a-b)^2+(c-d)^2=1) :
    min a (1-a)+min b (1-b) ≤ (c-d)^2 := by
  have other := same_half_sq_le hc hd same (inward_le_half c) (inward_le_half d)
  have opposite : ¬ (a < 1/2 ↔ b < 1/2) := by
    intro h
    have := same_half_sq_le ha hb h (inward_le_half a) (inward_le_half b)
    nlinarith only [this,other,energy]
  by_cases h : a < 1/2
  · have h' : ¬ b < 1/2 := fun hb' => opposite ⟨fun _ => hb',fun _ => h⟩
    rw [min_eq_left (by linarith), min_eq_right (by linarith)]
    have H : 0 ≤ b-a := by linarith
    have H' : 0 ≤ 1-(b-a) := by linarith [ha.1,hb.2]
    nlinarith only [mul_nonneg H H',energy]
  · have h' : b < 1/2 := by
      by_contra h''
      exact opposite ⟨fun ha' => (h ha').elim,fun hb' => (h'' hb').elim⟩
    rw [min_eq_right (by linarith), min_eq_left (by linarith)]
    have H : 0 ≤ a-b := by linarith
    have H' : 0 ≤ 1-(a-b) := by linarith [ha.2,hb.1]
    nlinarith only [mul_nonneg H H',energy]

/-- Any finite set in the unit square in which every point has a unit neighbor
sharing each of its two half-coordinate labels consists entirely of corners. -/
theorem corners_of_two_kinds {n : ℕ} (hn : 0 < n) (v : Fin n → Fin 2 → ℝ)
    (hsq : ∀ i a, v i a ∈ Set.Icc 0 1)
    (hnbr : ∀ i a, ∃ j, (v i a < 1/2 ↔ v j a < 1/2) ∧
      ((v i 0-v j 0)^2+(v i 1-v j 1)^2=1)) :
    ∀ i a, v i a = 0 ∨ v i a = 1 := by
  let f (ia : Fin n × Fin 2) : ℝ := min (v ia.1 ia.2) (1-v ia.1 ia.2)
  have hne : (Finset.univ : Finset (Fin n × Fin 2)).Nonempty := ⟨(⟨0,hn⟩,0),Finset.mem_univ _⟩
  obtain ⟨ia, _, hmax⟩ := Finset.exists_max_image Finset.univ f hne
  let M := f ia
  have hM0 : 0 ≤ M := inward_nonneg (hsq ia.1 ia.2)
  have hMhalf : M ≤ 1/2 := inward_le_half _
  have ple (i : Fin n) (a : Fin 2) : min (v i a) (1-v i a) ≤ M := hmax (i,a) (Finset.mem_univ _)
  have shrink (i : Fin n) (a : Fin 2) : f (i,a) ≤ M^2 := by
    fin_cases a
    · obtain ⟨j,hs,he⟩ := hnbr i 1
      have hle := inward_sum_le_other_sq (hsq i 0) (hsq j 0) (hsq i 1) (hsq j 1) hs he
      have hother := same_half_sq_le (hsq i 1) (hsq j 1) hs (ple i 1) (ple j 1)
      exact (le_add_of_nonneg_right (inward_nonneg (hsq j 0))).trans (hle.trans hother)
    · obtain ⟨j,hs,he⟩ := hnbr i 0
      have hle := inward_sum_le_other_sq (hsq i 1) (hsq j 1) (hsq i 0) (hsq j 0) hs
        (by rwa [add_comm])
      have hother := same_half_sq_le (hsq i 0) (hsq j 0) hs (ple i 0) (ple j 0)
      exact (le_add_of_nonneg_right (inward_nonneg (hsq j 1))).trans (hle.trans hother)
  have hself : M ≤ M^2 := by simpa [M] using shrink ia.1 ia.2
  have hz : M=0 := by nlinarith only [hself,hM0,mul_nonneg hM0 (sub_nonneg.mpr hMhalf)]
  intro i a
  have hmin : min (v i a) (1-v i a) = 0 := le_antisymm (hz ▸ ple i a) (inward_nonneg (hsq i a))
  by_cases h : v i a ≤ 1-v i a
  · exact Or.inl (by simpa [min_eq_left h] using hmin)
  · rw [min_eq_right (le_of_not_ge h)] at hmin
    exact Or.inr (by linarith)

end QuadrantContraction

namespace QuadrantContraction

open OMA.S_mo_481323

/-- Every change of the two-color checkerboard label contributes to an
adjacent-quadrant edge. Such changes have even parity on a closed walk. -/
theorem diagonal_parity {n : ℕ} (color : Fin n → Fin 4)
    (hdiff : ∀ i, color i ≠ color (finRotate n i)) :
    let m (a b : Fin 4) : ZMod 2 := ∑ i : Fin n, if
      (color i=a ∧ color (finRotate n i)=b) ∨
      (color i=b ∧ color (finRotate n i)=a) then 1 else 0
    m 0 3 + m 1 2 = (n : ZMod 2) := by
  let hit (a b x y : Fin 4) : ZMod 2 :=
    if (x=a ∧ y=b) ∨ (x=b ∧ y=a) then 1 else 0
  let label (x : Fin 4) : ZMod 2 := if x=0 ∨ x=3 then 0 else 1
  let m (a b : Fin 4) := ∑ i : Fin n, hit a b (color i) (color (finRotate n i))
  change m 0 3 + m 1 2 = (n : ZMod 2)
  have edge : ∀ x y : Fin 4, x ≠ y → hit 0 3 x y + hit 1 2 x y + (label x+label y) = 1 := by decide
  have hs : (∑ i : Fin n, (hit 0 3 (color i) (color (finRotate n i)) +
      hit 1 2 (color i) (color (finRotate n i)) + (label (color i)+label (color (finRotate n i))))) =
      ∑ _i : Fin n, (1 : ZMod 2) := Finset.sum_congr rfl (fun i _ => edge _ _ (hdiff i))
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at hs
  rw [Equiv.sum_comp (finRotate n) (fun i => label (color i)), CharTwo.add_self_eq_zero, add_zero] at hs
  exact hs

end QuadrantContraction

namespace QuadrantContraction

open OMA.S_mo_481323

private theorem unit_energy {x y : Plane} (h : dist x y = 1) :
    (x 0-y 0)^2+(x 1-y 1)^2=1 := by
  have he := EuclideanSpace.dist_sq_eq x y
  rw [h, Fin.sum_univ_two] at he
  simpa only [Real.dist_eq, sq_abs, one_pow] using he.symm

private theorem equal_of_same_half {x y : ℝ} (hx : x=0 ∨ x=1) (hy : y=0 ∨ y=1)
    (h : x < 1/2 ↔ y < 1/2) : x=y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> (first | rfl | norm_num at h)

private theorem sq_sub_corner {x y : ℝ} (hx : x=0 ∨ x=1) (hy : y=0 ∨ y=1)
    (hne : x ≠ y) : (x-y)^2=1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> (first | exact (hne rfl).elim | norm_num)

private theorem shared_coordinate {x y : Plane} (hx : ∀ a, x a=0 ∨ x a=1)
    (hy : ∀ a, y a=0 ∨ y a=1) (hl : dist x y = 1) : ∃ a, x a=y a := by
  by_contra! h
  have h0 := sq_sub_corner (hx 0) (hy 0) (h 0)
  have h1 := sq_sub_corner (hx 1) (hy 1) (h 1)
  linarith only [h0,h1,unit_energy hl]

private theorem coordinate_or_other (a b u : Fin 2) (hab : a ≠ b) : u=a ∨ u=b := by
  have fact : ∀ a b u : Fin 2, a ≠ b → u=a ∨ u=b := by decide
  exact fact a b u hab

private theorem frontier_iff (x : Plane) : x ∈ frontier unitSquare ↔
    (∀ a, x a ∈ Set.Icc 0 1) ∧ (∃ a, x a=0 ∨ x a=1) := by
  let e := PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)
  have he : unitSquare = e ⁻¹' Set.pi Set.univ (fun _ : Fin 2 => Set.Icc (0 : ℝ) 1) := by
    apply Set.ext
    intro y
    change (∀ a, y a ∈ Set.Icc (0 : ℝ) 1) ↔ e y ∈ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1)
    simp only [Set.mem_pi, Set.mem_univ, true_implies]
    rfl
  rw [he, ← e.preimage_frontier, Set.mem_preimage, frontier,
    closure_pi_set, interior_pi_set Set.finite_univ]
  simp only [isClosed_Icc.closure_eq]
  simp only [Set.mem_sdiff, Set.mem_pi, Set.mem_univ, true_implies, interior_Icc]
  change ((∀ a, x a ∈ Set.Icc (0 : ℝ) 1) ∧ ¬ ∀ a, x a ∈ Set.Ioo (0 : ℝ) 1) ↔ _
  constructor
  · rintro ⟨hs,hi⟩
    push Not at hi
    obtain ⟨a,ha⟩ := hi
    refine ⟨hs,a,?_⟩
    have ⟨h0,h1⟩ := hs a
    simp only [Set.mem_Ioo, not_and_or, not_lt] at ha
    exact ha.elim (fun h => Or.inl (le_antisymm h h0)) (fun h => Or.inr (le_antisymm h1 h))
  · rintro ⟨hs,a,ha⟩
    refine ⟨hs,fun h => ?_⟩
    have hi := h a
    rcases ha with h|h <;> simp [h] at hi

private theorem in_side_of_face {x A B : Plane} {a b : Fin 2} (hab : a ≠ b)
    (hA : A a=x a) (hB : B a=x a) (ha : A b=0) (hb : B b=1)
    (hxb : x b ∈ Set.Icc 0 1) : x ∈ segment ℝ A B := by
  refine ⟨1-x b,x b,sub_nonneg.mpr hxb.2,hxb.1,by ring,?_⟩
  apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
  funext u
  change ((1-x b) • A + x b • B) u = x u
  rcases coordinate_or_other a b u hab with rfl | rfl
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hA, hB]
    ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ha, hb, mul_zero, mul_one, zero_add]

/-- If every vertex has an actual polygon edge sharing each half-coordinate
label, every side lies on the boundary and every face is used. -/
theorem outline_of_two_kinds {n : ℕ} (hn : 0 < n) (v : Fin n → Plane)
    (hsq : ∀ i, v i ∈ unitSquare)
    (hlen : ∀ i, dist (v i) (v (finRotate n i)) = 1)
    (hnbr : ∀ i a, ∃ j, (finRotate n i = j ∨ finRotate n j = i) ∧
      (v i a < 1/2 ↔ v j a < 1/2)) : (⋃ i, side v i) = frontier unitSquare := by
  have hnbr' (i : Fin n) (a : Fin 2) : ∃ j, (finRotate n i = j ∨ finRotate n j = i) ∧
      (v i a < 1/2 ↔ v j a < 1/2) ∧ dist (v i) (v j) = 1 := by
    obtain ⟨j,hij,hhalf⟩ := hnbr i a
    refine ⟨j,hij,hhalf,?_⟩
    rcases hij with rfl | hji
    · exact hlen i
    · rw [dist_comm, ← hji]
      exact hlen j
  have corners := corners_of_two_kinds hn (fun i a => v i a) hsq (fun i a => by
    obtain ⟨j,_,hhalf,he⟩ := hnbr' i a
    exact ⟨j,hhalf,unit_energy he⟩)
  have neighbour (i : Fin n) (a b : Fin 2) (hab : a ≠ b) :
      ∃ j, (finRotate n i = j ∨ finRotate n j = i) ∧ (v i a=v j a) ∧ v i b ≠ v j b := by
    obtain ⟨j,hij,hhalf,he⟩ := hnbr' i a
    have hs := equal_of_same_half (corners i a) (corners j a) hhalf
    refine ⟨j,hij,hs,fun ht => ?_⟩
    have hEq (u : Fin 2) : v i u = v j u := by
      rcases coordinate_or_other a b u hab with rfl|rfl
      · exact hs
      · exact ht
    have he' := unit_energy he
    rw [hEq 0,hEq 1] at he'
    norm_num at he'
  ext x
  rw [frontier_iff]
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    let j := finRotate n i
    obtain ⟨a,ha⟩ := shared_coordinate (corners i) (corners j) (hlen i)
    obtain ⟨r,s,hr,hs,hrs,he⟩ := hi
    have hxform (u : Fin 2) : r*v i u+s*v j u=x u := by
      simpa only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] using congrArg (fun z : Plane => z u) he
    have hxa : x a=v i a := by rw [← hxform a, ← ha, ← add_mul, hrs, one_mul]
    refine ⟨?_,a,hxa ▸ corners i a⟩
    intro u
    have ⟨hlo,hhi⟩ := hsq i u
    have ⟨hlo',hhi'⟩ := hsq j u
    exact ⟨by nlinarith only [hxform u,mul_nonneg hr hlo,mul_nonneg hs hlo'],
      by nlinarith only [hxform u,hrs,mul_nonneg hr (sub_nonneg.mpr hhi),
        mul_nonneg hs (sub_nonneg.mpr hhi')]⟩
  · rintro ⟨hx,a,ha⟩
    let b : Fin 2 := if a=0 then 1 else 0
    have hab : a ≠ b := by fin_cases a <;> decide
    let i₀ : Fin n := ⟨0,hn⟩
    have H : ∃ i, v i a=x a := by
      by_cases h : v i₀ a=x a
      · exact ⟨i₀,h⟩
      · obtain ⟨j,_,_,hj⟩ := neighbour i₀ b a hab.symm
        refine ⟨j,?_⟩
        rcases corners i₀ a with h0|h0 <;> rcases corners j a with h1|h1 <;>
          rcases ha with h2|h2 <;> simp_all
    obtain ⟨i,hi⟩ := H
    obtain ⟨j,hij,hj,hne⟩ := neighbour i a b hab
    have hj' : v j a=x a := hj.symm.trans hi
    have hmem : x ∈ segment ℝ (v i) (v j) := by
      rcases corners i b with h0|h0 <;> rcases corners j b with h1|h1
      · exact (hne (h0.trans h1.symm)).elim
      · exact in_side_of_face hab hi hj' h0 h1 (hx b)
      · rw [segment_symm]
        exact in_side_of_face hab hj' hi h1 h0 (hx b)
      · exact (hne (h0.trans h1.symm)).elim
    apply Set.mem_iUnion.mpr
    rcases hij with hij|hji
    · refine ⟨i,?_⟩
      simpa only [side,hij] using hmem
    · refine ⟨j,?_⟩
      rwa [side, hji, segment_symm]

end QuadrantContraction

namespace OMA.R_mo_481323_R1_H2_R1

open OMA.S_mo_481323 QuadrantContraction


/-- Both opposite-quadrant pairs are used oddly. -/
def H1 : Prop := ∀ n : ℕ, 3 ≤ n → ∀ v : Fin n → Plane,
  Function.Injective v → (∀ i, v i ∈ unitSquare) →
  (∀ i, dist (v i) (v (finRotate n i)) = 1) →
  (∀ i j, i ≠ j → side v i ∩ side v j ⊆ endpoints v i ∩ endpoints v j) →
  (⋃ i, side v i) ≠ frontier unitSquare →
  let corner (x : Plane) : Fin 4 :=
    if x 0 < 1/2 then (if x 1 < 1/2 then 0 else 1)
    else (if x 1 < 1/2 then 2 else 3)
  let m (a b : Fin 4) : ZMod 2 := ∑ i : Fin n, if
    (corner (v i) = a ∧ corner (v (finRotate n i)) = b) ∨
    (corner (v i) = b ∧ corner (v (finRotate n i)) = a) then 1 else 0
  m 0 3=1 → m 1 2=1 →
  ∃ a, ∀ b, m a b=0


/-- Some opposite-quadrant edge exists, and both opposite pairs are used evenly. -/
def H2 : Prop := ∀ n : ℕ, 3 ≤ n → ∀ v : Fin n → Plane,
  Function.Injective v → (∀ i, v i ∈ unitSquare) →
  (∀ i, dist (v i) (v (finRotate n i)) = 1) →
  (∀ i j, i ≠ j → side v i ∩ side v j ⊆ endpoints v i ∩ endpoints v j) →
  (⋃ i, side v i) ≠ frontier unitSquare →
  let corner (x : Plane) : Fin 4 :=
    if x 0 < 1/2 then (if x 1 < 1/2 then 0 else 1)
    else (if x 1 < 1/2 then 2 else 3)
  let m (a b : Fin 4) : ZMod 2 := ∑ i : Fin n, if
    (corner (v i) = a ∧ corner (v (finRotate n i)) = b) ∨
    (corner (v i) = b ∧ corner (v (finRotate n i)) = a) then 1 else 0
  m 0 3=0 → m 1 2=0 →
  (∃ i : Fin n,
    (corner (v i)=0 ∧ corner (v (finRotate n i))=3) ∨
    (corner (v i)=3 ∧ corner (v (finRotate n i))=0) ∨
    (corner (v i)=1 ∧ corner (v (finRotate n i))=2) ∨
    (corner (v i)=2 ∧ corner (v (finRotate n i))=1)) →
  ∃ a, ∀ b, m a b=0


/-- There are no opposite-quadrant edges and some vertex lacks one of the two adjacent types. -/
def H3 : Prop := ∀ n : ℕ, 3 ≤ n → ∀ v : Fin n → Plane,
  Function.Injective v → (∀ i, v i ∈ unitSquare) →
  (∀ i, dist (v i) (v (finRotate n i)) = 1) →
  (∀ i j, i ≠ j → side v i ∩ side v j ⊆ endpoints v i ∩ endpoints v j) →
  (⋃ i, side v i) ≠ frontier unitSquare →
  let corner (x : Plane) : Fin 4 :=
    if x 0 < 1/2 then (if x 1 < 1/2 then 0 else 1)
    else (if x 1 < 1/2 then 2 else 3)
  let m (a b : Fin 4) : ZMod 2 := ∑ i : Fin n, if
    (corner (v i) = a ∧ corner (v (finRotate n i)) = b) ∨
    (corner (v i) = b ∧ corner (v (finRotate n i)) = a) then 1 else 0
  ¬ (∃ i : Fin n,
    (corner (v i)=0 ∧ corner (v (finRotate n i))=3) ∨
    (corner (v i)=3 ∧ corner (v (finRotate n i))=0) ∨
    (corner (v i)=1 ∧ corner (v (finRotate n i))=2) ∨
    (corner (v i)=2 ∧ corner (v (finRotate n i))=1)) →
  ¬ (∀ i a, ∃ j, (finRotate n i=j ∨ finRotate n j=i) ∧
    (v i a < 1/2 ↔ v j a < 1/2)) →
  ∃ a, ∀ b, m a b=0


theorem main : H1 → H2 → H3 → OMA.R_mo_481323_R1.H2 := by
  intro bothOdd evenWithDiagonal noDiagonal n hn v hinj hsq hlen hsimple hframe
  let corner (x : Plane) : Fin 4 :=
    if x 0 < 1/2 then (if x 1 < 1/2 then 0 else 1)
    else (if x 1 < 1/2 then 2 else 3)
  let m (a b : Fin 4) : ZMod 2 := ∑ i : Fin n, if
    (corner (v i) = a ∧ corner (v (finRotate n i)) = b) ∨
    (corner (v i) = b ∧ corner (v (finRotate n i)) = a) then 1 else 0
  change ∃ a, ∀ b, m a b=0
  have different (i : Fin n) : corner (v i) ≠ corner (v (finRotate n i)) :=
    OMA.R_mo_481323_R1.quadrant_separation _ _ (hsq i) (hsq _) (hlen i)
  have hparity : m 0 3 + m 1 2 = (n : ZMod 2) := diagonal_parity (fun i => corner (v i)) different
  have mixed (h : m 0 3 + m 1 2 = 1) : ∃ a, ∀ b, m a b=0 := by
    rw [hparity] at h
    exact ((OMA.R_mo_481323_R1.cyclic_quadrant_pairs (fun i => corner (v i)) different).mp
      (ZMod.natCast_eq_one_iff_odd.mp h)).2
  have bit : ∀ a : ZMod 2, a=0 ∨ a=1 := by decide
  rcases bit (m 0 3) with h₀ | h₀ <;> rcases bit (m 1 2) with h₁ | h₁
  · by_cases hd : ∃ i : Fin n,
    (corner (v i)=0 ∧ corner (v (finRotate n i))=3) ∨
    (corner (v i)=3 ∧ corner (v (finRotate n i))=0) ∨
    (corner (v i)=1 ∧ corner (v (finRotate n i))=2) ∨
    (corner (v i)=2 ∧ corner (v (finRotate n i))=1)
    · exact evenWithDiagonal n hn v hinj hsq hlen hsimple hframe h₀ h₁ hd
    · have hno : ¬ (∀ i a, ∃ j, (finRotate n i=j ∨ finRotate n j=i) ∧
    (v i a < 1/2 ↔ v j a < 1/2)) := fun h =>
        hframe (outline_of_two_kinds (by omega) v hsq hlen h)
      exact noDiagonal n hn v hinj hsq hlen hsimple hframe hd hno
  · exact mixed (by rw [h₀,h₁]; norm_num)
  · exact mixed (by rw [h₀,h₁]; norm_num)
  · exact bothOdd n hn v hinj hsq hlen hsimple hframe h₀ h₁

end OMA.R_mo_481323_R1_H2_R1
