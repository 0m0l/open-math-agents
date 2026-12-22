import OMAStatements.S_mo_323991

open OMA.S_mo_323991

open scoped BigOperators Simplicial
open MulOpposite CategoryTheory

noncomputable section

private abbrev sizes : Fin 1 → ℕ := fun _ => 2
private abbrev G := BlockGroup sizes
private abbrev Cover := AddCircle (2 : ℝ)

private def transposition : G := fun _ => Equiv.swap 0 1

private theorem flip_mul_flip : transposition * transposition = 1 := by
  funext i
  change Equiv.swap (0 : Fin 2) 1 * Equiv.swap 0 1 = 1
  decide

private theorem group_cases (g : G) : g = 1 ∨ g = transposition := by
  have h : g 0 = 1 ∨ g 0 = Equiv.swap 0 1 :=
    (by decide : ∀ p : Equiv.Perm (Fin 2), p = 1 ∨ p = Equiv.swap 0 1) (g 0)
  rcases h with h | h
  · left
    funext i
    have : i = 0 := Subsingleton.elim _ _
    subst i
    exact h
  · right
    funext i
    have : i = 0 := Subsingleton.elim _ _
    subst i
    exact h

private abbrev halfTurn : Cover := ((1 : ℝ) : Cover)

private theorem halfTurn_add : halfTurn + halfTurn = 0 := by
  change ((↑(1 : ℝ) : AddCircle (2 : ℝ)) + ↑(1 : ℝ)) = 0
  rw [← AddCircle.coe_add]
  rw [show (1 : ℝ) + 1 = 2 by norm_num, AddCircle.coe_period]

private theorem halfTurn_ne : halfTurn ≠ 0 := by
  let : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
  exact mt ((AddCircle.coe_eq_zero_iff_of_mem_Ico (p := (2 : ℝ)) (a := 1)
    (by norm_num)).mp) (by norm_num)

private def translation (g : G) : Cover :=
  if g 0 = 1 then 0 else halfTurn

private theorem flip_value : translation transposition = halfTurn := by
  have h : transposition 0 ≠ 1 := by change Equiv.swap (0 : Fin 2) 1 ≠ 1; decide
  simp [translation, h]

private theorem one_value : translation 1 = 0 := by simp [translation]

private theorem translation_mul (g h : G) :
    translation (g * h) = translation g + translation h := by
  rcases group_cases g with rfl | rfl <;> rcases group_cases h with rfl | rfl <;>
    simp [one_value, flip_value, flip_mul_flip, halfTurn_add]

local instance coverAction : MulAction Gᵐᵒᵖ Cover where
  smul g x := translation g.unop + x
  one_smul x := by change translation 1 + x = x; simp [one_value]
  mul_smul g h x := by
    change translation (h.unop * g.unop) + x = translation g.unop + (translation h.unop + x)
    rw [translation_mul]
    ac_rfl

private theorem flip_smul (x : Cover) : op transposition • x = halfTurn + x := by
  change translation transposition + x = _
  rw [flip_value]

local instance coverContinuous : ContinuousConstSMul Gᵐᵒᵖ Cover where
  continuous_const_smul _g := continuous_const.add continuous_id

local instance coverFree : IsCancelSMul Gᵐᵒᵖ Cover := by
  rw [isCancelSMul_iff_eq_one_of_smul_eq]
  intro g x he
  have ht : translation g.unop = 0 := add_right_cancel (b := x) (he.trans (zero_add x).symm)
  rcases group_cases g.unop with h | h
  · exact MulOpposite.unop_injective h
  · rw [h, flip_value] at ht
    exact (halfTurn_ne ht).elim

private abbrev Base := Orbit sizes Cover
private def project : C(Cover, Base) := projection sizes Cover

private theorem isCover : IsCoveringMap (project : Cover → Base) := by
  classical
  let : Finite Gᵐᵒᵖ := Finite.of_equiv G MulOpposite.opEquiv
  exact (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
    (G := Gᵐᵒᵖ) (E := Cover)).isCoveringMap

private def intervalEdge : Simplex Cover 1 :=
  ⟨fun u => ((u.val 1 : ℝ) : Cover),
    by
      exact (AddCircle.continuous_mk' (2 : ℝ)).comp
        ((continuous_apply (1 : Fin 2)).comp continuous_subtype_val)⟩

private def loop : Simplex Base 1 := project.comp intervalEdge

private abbrev vertex0 : stdSimplex ℝ (Fin 1) := stdSimplex.vertex 0

private theorem face0_interval (t : stdSimplex ℝ (Fin 1)) :
    face intervalEdge 0 t = halfTurn := by
  have ht : t = vertex0 := Subsingleton.elim _ _
  subst t
  change (((stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) vertex0).val 1 : ℝ) : Cover) = _
  rw [stdSimplex.map_vertex]
  change ((Pi.single (M := fun _ => ℝ) (1 : Fin 2) (1 : ℝ) 1 : ℝ) : Cover) = halfTurn
  rw [Pi.single_eq_same]

private theorem face1_interval (t : stdSimplex ℝ (Fin 1)) :
    face intervalEdge 1 t = 0 := by
  have ht : t = vertex0 := Subsingleton.elim _ _
  subst t
  change (((stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) vertex0).val 1 : ℝ) : Cover) = _
  rw [stdSimplex.map_vertex]
  change ((Pi.single (M := fun _ => ℝ) (0 : Fin 2) (1 : ℝ) 1 : ℝ) : Cover) = 0
  rw [Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), AddCircle.coe_zero]

private theorem project_halfTurn : project halfTurn = project 0 := by
  apply Quotient.sound
  exact ⟨op transposition, by change op transposition • (0 : Cover) = halfTurn; rw [flip_smul, add_zero]⟩

private theorem loop_faces : face loop 0 = face loop 1 := by
  ext t
  change project (face intervalEdge 0 t) = project (face intervalEdge 1 t)
  rw [face0_interval, face1_interval, project_halfTurn]

private theorem lift_exists (s : Simplex Base 1) :
    ∃ F : Simplex Cover 1, project.comp F = s := by
  let : ContractibleSpace (stdSimplex ℝ (Fin 2)) :=
    (convex_stdSimplex ℝ (Fin 2)).contractibleSpace ⟨_, (stdSimplex.vertex 0 : stdSimplex ℝ (Fin 2)).property⟩
  let : LocallyPathConnectedSpace (stdSimplex ℝ (Fin 2)) :=
    (convex_stdSimplex ℝ (Fin 2)).locallyPathConnectedSpace
  obtain ⟨x, hx⟩ := Quotient.exists_rep (s (stdSimplex.vertex 0))
  obtain ⟨F, ⟨_, hF⟩, _⟩ := isCover.existsUnique_continuousMap_lifts
    s (stdSimplex.vertex 0) x hx
  exact ⟨F, ContinuousMap.ext fun u => congrFun hF u⟩

private def chosenLift (s : Simplex Base 1) : Simplex Cover 1 :=
  (lift_exists s).choose

private theorem chosenLift_correct (s : Simplex Base 1) : project.comp (chosenLift s) = s :=
  (lift_exists s).choose_spec

private def translateEdge (g : Gᵐᵒᵖ) : Simplex Cover 1 :=
  (⟨(g • ·), continuous_const_smul _⟩ : C(Cover, Cover)).comp intervalEdge

private theorem lifted_loop_is_translate (F : Simplex Cover 1)
    (hF : project.comp F = loop) : ∃ g, F = translateEdge g := by
  let u : stdSimplex ℝ (Fin 2) := stdSimplex.vertex 0
  have hpoint : project (F u) = project (intervalEdge u) :=
    DFunLike.congr_fun hF u
  obtain ⟨g, hg⟩ := Quotient.exact hpoint
  have hcomp : (project : Cover → Base) ∘ F = project ∘ translateEdge g := by
    funext t
    change project (F t) = project (g • intervalEdge t)
    rw [show project (F t) = project (intervalEdge t) from DFunLike.congr_fun hF t]
    exact Quotient.sound ⟨g⁻¹, inv_smul_smul _ _⟩
  have hp : F u = translateEdge g u := hg.symm
  exact ⟨g, ContinuousMap.ext (congrFun
    (isCover.eq_of_comp_eq F.continuous (translateEdge g).continuous hcomp u hp))⟩

private def loopCycle : singCycles ℚ Base 1 :=
  ⟨Finsupp.single loop 1, by
    let sx := (TopCat.toSSetObjEquiv (TopCat.of Base) (.op ⦋1⦌)).symm loop
    have hs : (singularSet Base).δ (0 : Fin 2) sx = (singularSet Base).δ (1 : Fin 2) sx := by
      apply (TopCat.toSSetObjEquiv (TopCat.of Base) (.op ⦋0⦌)).injective
      exact loop_faces
    rw [singCycles, LinearMap.mem_ker]
    change (singularComplex ℚ Base).d 1 ((ComplexShape.down ℕ).next 1)
      (singularEntry ℚ Base 1 (Finsupp.single loop 1)) = 0
    rw [show (ComplexShape.down ℕ).next 1 = 0 from (ComplexShape.down ℕ).next_eq' (by decide)]
    simp only [singularEntry, Finsupp.linearCombination_single, one_smul]
    change (((singularSet Base).ιChainComplex (R := ModuleCat.of ℚ ℚ) sx ≫ (singularComplex ℚ Base).d 1 0)) (1 : ℚ) = 0
    rw [SSet.ιChainComplex_d, Fin.sum_univ_two, hs]
    simp⟩

private theorem adjacent_is_flip (a : Adjacent sizes) : a.perm = transposition := by
  rcases group_cases a.perm with h | h
  · have he := DFunLike.congr_fun (congrFun h a.block) a.left
    have he' : a.right = a.left := by
      simpa [Adjacent.perm, Equiv.swap_apply_left] using he
    have hn := a.next
    rw [he'] at hn
    omega
  · exact h

private def pointWeight (x : Cover) : ℚ :=
  open Classical in if x = 0 then 1 else if x = halfTurn then -1 else 0

private theorem pointWeight_flip (x : Cover) :
    pointWeight (halfTurn + x) = -pointWeight x := by
  by_cases h0 : x = 0
  · subst x
    rw [add_zero, pointWeight, if_neg halfTurn_ne, if_pos rfl]
    simp [pointWeight]
  by_cases h1 : x = halfTurn
  · subst x
    rw [halfTurn_add, pointWeight, if_pos rfl, pointWeight, if_neg halfTurn_ne, if_pos rfl]
    norm_num
  have h2 : halfTurn + x ≠ 0 := fun h => h1 (add_left_cancel (h.trans halfTurn_add.symm))
  have h3 : halfTurn + x ≠ halfTurn :=
    fun h => h0 (add_left_cancel (h.trans (add_zero halfTurn).symm))
  simp [pointWeight, h0, h1, h2, h3]

private def cellWeight (c : Cell Cover) : ℚ :=
  match c with
  | ⟨0, s⟩ => pointWeight (s vertex0)
  | ⟨_ + 1, _⟩ => 0

private theorem cellWeight_flip (c : Cell Cover) :
    cellWeight (shiftedHead transposition c) = -cellWeight c := by
  rcases c with ⟨n,s⟩
  cases n with
  | zero =>
    change pointWeight (op transposition • s vertex0) = -pointWeight (s vertex0)
    rw [flip_smul, pointWeight_flip]
  | succ n => simp [cellWeight, shiftedHead]

private def basisWeight (w : Word sizes Cover Base) : ℚ :=
  open Classical in if ∀ j, (w.tail j).1 = 1 then cellWeight w.head else 0

private def weight : Total sizes ℚ Cover Base →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ basisWeight

private theorem weight_single (w : Word sizes Cover Base) :
    weight (Finsupp.single w 1) = basisWeight w := by simp [weight]

private theorem weight_balance (a : Adjacent sizes) (w : Word sizes Cover Base) :
    weight (balance a w) = 0 := by
  have he : (∀ j, (w.tail (a.swapSlot j)).1 = 1) ↔ ∀ j, (w.tail j).1 = 1 := by
    constructor
    · intro h j
      obtain ⟨i,t⟩ := j
      simpa [Adjacent.swapSlot] using h ⟨i, (a.perm i).symm t⟩
    · intro h j
      exact h _
  rw [balance, map_sub, map_smul, weight_single, weight_single]
  change (if ∀ j, (w.tail j).1 = 1 then cellWeight (shiftedHead a.perm w.head) else 0) -
    _ • (if ∀ j, (w.tail (a.swapSlot j)).1 = 1 then cellWeight w.head else 0) = 0
  by_cases h : ∀ j, (w.tail j).1 = 1
  · rw [if_pos h, if_pos (he.mpr h), h a.firstSlot, h a.secondSlot, adjacent_is_flip, cellWeight_flip]
    simp
  · rw [if_neg h, if_neg (mt he.mp h), smul_zero, sub_zero]

private theorem relation_weight_zero (c : Total sizes ℚ Cover Base)
    (h : c ∈ relations) : weight c = 0 := by
  have hle : relations ≤ LinearMap.ker weight := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, w, rfl⟩
    exact weight_balance a w
  exact hle h

private def liftedWord (F : Simplex Cover 1) : Word sizes Cover Base :=
  ⟨⟨1, F⟩, fun _ => ⟨1, loop⟩⟩

private theorem lift_value (L : Simplex Base 1 → Simplex Cover 1) :
    liftTensor (p := fun _ => 1) L loopCycle.val (fun _ => loopCycle.val) =
      Finsupp.single (liftedWord (L loop)) 1 := by
  classical
  simp only [liftTensor, loopCycle, Finsupp.sum_single_index,
    Finsupp.support_single _ one_ne_zero, Fintype.piFinset_singleton,
    Finset.sum_singleton, Finsupp.single_eq_same, Finset.prod_const_one, mul_one,
    liftedWord, Finsupp.single_zero]

private theorem weight_lifted_tail_face (F : Simplex Cover 1) (j : Slot sizes) :
    weight (faceSum (R := ℚ)
      (fun c => Finsupp.single
        { liftedWord F with tail := Function.update (liftedWord F).tail j c } 1)
      ((liftedWord F).tail j)) = 0 := by
  classical
  simp [liftedWord, faceSum, weight_single, basisWeight, cellWeight]

private theorem pointWeight_halfTurn : pointWeight halfTurn = -1 := by
  rw [pointWeight, if_neg halfTurn_ne, if_pos rfl]

private theorem weight_lifted_boundary (F : Simplex Cover 1) :
    weight (totalD (Finsupp.single (liftedWord F) 1)) =
      pointWeight (face F 0 vertex0) - pointWeight (face F 1 vertex0) := by
  classical
  simp only [totalD, Finsupp.linearCombination_single, one_smul, map_add, map_sum,
    map_smul, weight_lifted_tail_face, smul_zero, Finset.sum_const_zero, add_zero]
  simp [liftedWord, faceSum, Fin.sum_univ_two, weight_single, basisWeight, cellWeight,
    sub_eq_add_neg]

private theorem weight_ne_zero_for_lift (F : Simplex Cover 1)
    (hF : project.comp F = loop) : weight (totalD (Finsupp.single (liftedWord F) 1)) ≠ 0 := by
  obtain ⟨g, rfl⟩ := lifted_loop_is_translate F hF
  rw [weight_lifted_boundary]
  change pointWeight (g • face intervalEdge 0 vertex0) -
    pointWeight (g • face intervalEdge 1 vertex0) ≠ 0
  rw [face0_interval, face1_interval]
  rcases group_cases g.unop with h | h
  · have : g = 1 := MulOpposite.unop_injective h
    rw [this, one_smul, one_smul, pointWeight_halfTurn]
    norm_num [pointWeight]
  · have : g = op transposition := MulOpposite.unop_injective h
    rw [this, flip_smul, flip_smul, halfTurn_add, add_zero, pointWeight_halfTurn]
    norm_num [pointWeight]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323991.main) := by
  intro h
  obtain ⟨f, hf⟩ := h 1 sizes ℚ Cover Base 1 (fun _ => 1) chosenLift chosenLift_correct
  obtain ⟨ha, _⟩ := hf loopCycle (fun _ => loopCycle)
  have hd : totalD (liftTensor (p := fun _ => 1) chosenLift loopCycle.val (fun _ => loopCycle.val))
      ∈ relations := ha.2
  rw [lift_value] at hd
  exact weight_ne_zero_for_lift _ (chosenLift_correct loop) (relation_weight_zero _ hd)

end
