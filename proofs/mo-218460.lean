import OMAStatements.S_mo_218460

-- Problem: Sharp isoperimetry in the discrete Heisenberg group
-- Upstream: formal-conjectures statements/mo-218460.lean:0 (declaration OMA.S_mo_218460.main)
-- Credit: @magician-blue

namespace OMA.Mo218460

open OMA.S_mo_218460
open Filter
open scoped BigOperators Topology

def xCoord (point : Heisenberg) : ℤ := point.right.toAdd
def yCoord (point : Normal) : ℤ := point.toAdd.1
def zCoord (point : Normal) : ℤ := point.toAdd.2

theorem xCoord_mul (point step : Heisenberg) :
    xCoord (point * step) = xCoord point + xCoord step := rfl

theorem yCoord_mul (point step : Heisenberg) :
    yCoord (point * step).left = yCoord point.left + yCoord step.left := rfl

theorem zCoord_mul (point step : Heisenberg) :
    zCoord (point * step).left = zCoord point.left + zCoord step.left +
      xCoord point * yCoord step.left := by
  simp only [xCoord, yCoord, zCoord]
  change _ + (_ + _ * _) = _
  rw [← add_assoc]

@[simp] theorem mem_productSet {leftSet : Finset Normal} {rightSet : Finset Horizontal}
    {point : Heisenberg} : point ∈ productSet leftSet rightSet ↔
      point.left ∈ leftSet ∧ point.right ∈ rightSet := by
  simp only [productSet, Finset.mem_image]
  constructor
  · rintro ⟨pair, hpair, rfl⟩
    exact Finset.mem_product.mp hpair
  · intro hpoint
    exact ⟨(point.left, point.right), Finset.mem_product.mpr hpoint, by cases point; rfl⟩

@[simp] theorem card_productSet (leftSet : Finset Normal) (rightSet : Finset Horizontal) :
    (productSet leftSet rightSet).card = leftSet.card * rightSet.card := by
  unfold productSet
  rw [Finset.card_image_of_injective]
  · exact Finset.card_product _ _
  · intro pair other heq
    exact Prod.ext (congrArg SemidirectProduct.left heq) (congrArg SemidirectProduct.right heq)

section DirectedBoundary

variable {α : Type*} [DecidableEq α]

def outSet (shift : Equiv.Perm α) (vertices : Finset α) : Finset α :=
  vertices.filter (fun point => shift point ∉ vertices)

def dirBoundary (shift : Equiv.Perm α) (vertices : Finset α) : ℕ :=
  (outSet shift vertices).card

theorem dirBoundary_symm (shift : Equiv.Perm α) (vertices : Finset α) :
    dirBoundary shift.symm vertices = dirBoundary shift vertices := by
  have hcard : (vertices.filter (fun point => shift.symm point ∈ vertices)).card =
      (vertices.filter (fun point => shift point ∈ vertices)).card := by
    apply Finset.card_bij (fun point _ => shift.symm point)
    · intro point hpoint
      simp only [Finset.mem_filter] at hpoint ⊢
      simpa only [Equiv.apply_symm_apply] using hpoint.symm
    · intro point _ other _ heq
      exact shift.symm.injective heq
    · intro point hpoint
      simp only [Finset.mem_filter] at hpoint
      exact ⟨shift point, by simpa [and_comm] using hpoint, shift.symm_apply_apply point⟩
  have first := Finset.card_filter_add_card_filter_not
    (s := vertices) (fun point => shift.symm point ∈ vertices)
  have second := Finset.card_filter_add_card_filter_not
    (s := vertices) (fun point => shift point ∈ vertices)
  unfold dirBoundary outSet
  omega

theorem outSet_filter_subset (shift : Equiv.Perm α) (vertices : Finset α)
    (keep : α → Prop) [DecidablePred keep]
    (hforward : ∀ point, point ∈ vertices → shift point ∈ vertices →
      keep point → keep (shift point)) :
    outSet shift (vertices.filter keep) ⊆ outSet shift vertices := by
  simp only [outSet, Finset.subset_iff, Finset.mem_filter]
  rintro point ⟨⟨hpoint, hkeep⟩, hexit⟩
  exact ⟨hpoint, fun hnext => hexit ⟨hnext, hforward point hpoint hnext hkeep⟩⟩

theorem dirBoundary_filter_le (shift : Equiv.Perm α) (vertices : Finset α)
    (keep : α → Prop) [DecidablePred keep]
    (hmono : (∀ point, point ∈ vertices → shift point ∈ vertices →
      keep point → keep (shift point)) ∨
      (∀ point, point ∈ vertices → shift point ∈ vertices →
      keep (shift point) → keep point)) :
    dirBoundary shift (vertices.filter keep) ≤ dirBoundary shift vertices := by
  rcases hmono with hforward | hbackward
  · exact Finset.card_le_card (outSet_filter_subset shift vertices keep hforward)
  · rw [← dirBoundary_symm shift (vertices.filter keep), ← dirBoundary_symm shift vertices]
    apply Finset.card_le_card (outSet_filter_subset shift.symm vertices keep ?_)
    intro point hpoint hprev hkeep
    apply hbackward (shift.symm point) hprev
    · simpa only [Equiv.apply_symm_apply] using hpoint
    · simpa only [Equiv.apply_symm_apply] using hkeep

theorem dirBoundary_filter_lt (shift : Equiv.Perm α) (vertices : Finset α)
    (keep : α → Prop) [DecidablePred keep]
    (hforward : ∀ point, point ∈ vertices → shift point ∈ vertices →
      keep point → keep (shift point))
    (witness : α) (hwitness : witness ∈ vertices)
    (hcut : ¬ keep witness) (hexit : shift witness ∉ vertices) :
    dirBoundary shift (vertices.filter keep) < dirBoundary shift vertices := by
  apply Finset.card_lt_card
  refine (outSet_filter_subset shift vertices keep hforward).ssubset_of_ne ?_
  intro heq
  have hmem : witness ∈ outSet shift vertices := Finset.mem_filter.mpr ⟨hwitness, hexit⟩
  rw [← heq] at hmem
  exact hcut (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).2

theorem dirBoundary_filter_split (shift : Equiv.Perm α) (vertices : Finset α)
    (side : α → Prop) [DecidablePred side] (hside : ∀ point, side (shift point) ↔ side point) :
    dirBoundary shift (vertices.filter side) +
      dirBoundary shift (vertices.filter fun point => ¬side point) = dirBoundary shift vertices := by
  have filter_out (pred : α → Prop) [DecidablePred pred]
      (hinv : ∀ point, pred (shift point) ↔ pred point) :
      outSet shift (vertices.filter pred) = (outSet shift vertices).filter pred := by
    ext point
    simp only [outSet, Finset.mem_filter, hinv]
    tauto
  unfold dirBoundary
  rw [filter_out side hside, filter_out (fun point => ¬side point) (fun point => not_congr (hside point))]
  exact Finset.card_filter_add_card_filter_not side

theorem dirBoundary_filter_sides (shift : Equiv.Perm α) (vertices : Finset α)
    (keep side : α → Prop) [DecidablePred keep] [DecidablePred side]
    (hside : ∀ point, side (shift point) ↔ side point)
    (hforward : ∀ point, side point → keep point → keep (shift point))
    (hbackward : ∀ point, ¬side point → keep (shift point) → keep point) :
    dirBoundary shift (vertices.filter keep) ≤ dirBoundary shift vertices ∧
    ∀ witness ∈ vertices, side witness → ¬keep witness → shift witness ∉ vertices →
      dirBoundary shift (vertices.filter keep) < dirBoundary shift vertices := by
  have forward : ∀ point, point ∈ vertices.filter side → shift point ∈ vertices.filter side →
      keep point → keep (shift point) := fun point hpoint _ => hforward point (Finset.mem_filter.mp hpoint).2
  have backward : ∀ point, point ∈ (vertices.filter fun point => ¬side point) →
      shift point ∈ (vertices.filter fun point => ¬side point) → keep (shift point) → keep point :=
    fun point hpoint _ => hbackward point (Finset.mem_filter.mp hpoint).2
  have hpos := dirBoundary_filter_le shift (vertices.filter side) keep (Or.inl forward)
  have hneg := dirBoundary_filter_le shift (vertices.filter fun point => ¬side point) keep (Or.inr backward)
  have hsplit := dirBoundary_filter_split shift (vertices.filter keep) side hside
  rw [Finset.filter_comm keep side, Finset.filter_comm keep (fun point => ¬side point)] at hsplit
  have htotal := dirBoundary_filter_split shift vertices side hside
  refine ⟨by omega, ?_⟩
  intro witness hwitness hsign hcut hexit
  have hlt := dirBoundary_filter_lt shift (vertices.filter side) keep forward witness
    (Finset.mem_filter.mpr ⟨hwitness, hsign⟩) hcut
    (fun h => hexit (Finset.mem_filter.mp h).1)
  omega

end DirectedBoundary

def rightStep (step : Heisenberg) : Equiv.Perm Heisenberg := Equiv.mulRight step

@[simp] theorem rightStep_apply (step point : Heisenberg) : rightStep step point = point * step := rfl

theorem boundarySize_eq_sum (generators vertices : Finset Heisenberg) :
    boundarySize generators vertices = ∑ step ∈ generators, dirBoundary (rightStep step) vertices := by
  change (((vertices ×ˢ generators).filter fun edge => edge.1 * edge.2 ∉ vertices).card) = _
  rw [Finset.card_filter, Finset.sum_product, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro step _
  change _ = (vertices.filter fun point => point * step ∉ vertices).card
  rw [Finset.card_filter]

def Optimal (generators : Finset Heisenberg) (ratio : ℝ) (vertices : Finset Heisenberg) : Prop :=
  Admissible generators ratio vertices ∧
    ∀ other, Admissible generators ratio other → vertices.card ≤ other.card

theorem optimal_cut_bound {generators vertices smaller : Finset Heisenberg} {ratio : ℝ}
    (hopt : Optimal generators ratio vertices) (hproper : smaller ⊂ vertices) (hne : smaller.Nonempty) :
    (boundarySize generators vertices : ℝ) - boundarySize generators smaller <
      ratio * ((vertices.card : ℝ) - smaller.card) := by
  have hn := Finset.card_lt_card hproper
  have hout : ratio * (smaller.card : ℝ) < boundarySize generators smaller :=
    lt_of_not_ge (fun h => (not_le_of_gt hn) (hopt.2 smaller ⟨hne, h⟩))
  linarith [hopt.1.2]

def height (vertical slope : ℤ) (point : Normal) : ℤ :=
  vertical * zCoord point - slope * yCoord point

def heightIncrement (vertical slope : ℤ) (step point : Heisenberg) : ℤ :=
  vertical * (zCoord step.left + xCoord point * yCoord step.left) - slope * yCoord step.left

theorem height_mul (vertical slope : ℤ) (point step : Heisenberg) :
    height vertical slope (point * step).left =
      height vertical slope point.left + heightIncrement vertical slope step point := by
  simp only [height, heightIncrement, zCoord_mul, yCoord_mul]
  ring

def keepTailCut (level vertical slope top : ℤ) (point : Heisenberg) : Prop :=
  xCoord point < level ∨ height vertical slope point.left < top

instance (level vertical slope top : ℤ) : DecidablePred (keepTailCut level vertical slope top) :=
  fun _point => inferInstanceAs (Decidable (_ ∨ _))

theorem normal_tailCut_compare (vertices : Finset Heisenberg) (step : Heisenberg)
    (level vertical slope top : ℤ) (hstep : xCoord step = 0) :
    let keep := keepTailCut level vertical slope top
    dirBoundary (rightStep step) (vertices.filter keep) ≤ dirBoundary (rightStep step) vertices ∧
    ∀ witness ∈ vertices, heightIncrement vertical slope step witness = 0 →
      ¬keep witness → witness * step ∉ vertices →
      dirBoundary (rightStep step) (vertices.filter keep) < dirBoundary (rightStep step) vertices := by
  dsimp only
  have hx (point : Heisenberg) : xCoord (point * step) = xCoord point := by simp [xCoord_mul, hstep]
  let side (point : Heisenberg) : Prop := heightIncrement vertical slope step point ≤ 0
  let _ : DecidablePred side := fun _point => inferInstanceAs (Decidable (_ ≤ _))
  have hinv (point : Heisenberg) : side (rightStep step point) ↔ side point := by
    simp only [side, heightIncrement, rightStep_apply, hx]
  have hfor (point : Heisenberg) (hs : side point) :
      keepTailCut level vertical slope top point → keepTailCut level vertical slope top (rightStep step point) := by
    simp only [keepTailCut, rightStep_apply, hx, height_mul]
    change heightIncrement vertical slope step point ≤ 0 at hs
    omega
  have hback (point : Heisenberg) (hs : ¬side point) :
      keepTailCut level vertical slope top (rightStep step point) → keepTailCut level vertical slope top point := by
    simp only [keepTailCut, rightStep_apply, hx, height_mul]
    change ¬heightIncrement vertical slope step point ≤ 0 at hs
    omega
  obtain ⟨hle, hlt⟩ := dirBoundary_filter_sides (rightStep step) vertices
    (keepTailCut level vertical slope top) side hinv hfor hback
  exact ⟨hle, fun witness hw hzero => hlt witness hw (le_of_eq hzero)⟩

theorem horizontal_tailCut_le (vertices : Finset Heisenberg) (step : Heisenberg)
    (level vertical slope top : ℤ) (hstep : step.left = 1) :
    dirBoundary (rightStep step) (vertices.filter (keepTailCut level vertical slope top)) ≤
      dirBoundary (rightStep step) vertices := by
  have hleft (point : Heisenberg) : (point * step).left = point.left := by
    simp [SemidirectProduct.mul_left, hstep]
  apply dirBoundary_filter_le
  rcases le_total (xCoord step) 0 with hneg | hpos
  · refine Or.inl (fun point _ _ => ?_)
    simp only [keepTailCut, rightStep_apply, xCoord_mul, hleft]
    omega
  · refine Or.inr (fun point _ _ => ?_)
    simp only [keepTailCut, rightStep_apply, xCoord_mul, hleft]
    omega

theorem tailCut_boundary_lt {generators vertices : Finset Heisenberg} {step witness : Heisenberg}
    {level vertical slope top : ℤ}
    (hpure : ∀ move ∈ generators, xCoord move = 0 ∨ move.left = 1)
    (hstep : step ∈ generators) (hnormal : xCoord step = 0) (hwitness : witness ∈ vertices)
    (hzero : heightIncrement vertical slope step witness = 0)
    (hcut : ¬keepTailCut level vertical slope top witness) (hexit : witness * step ∉ vertices) :
    boundarySize generators (vertices.filter (keepTailCut level vertical slope top)) <
      boundarySize generators vertices := by
  rw [boundarySize_eq_sum, boundarySize_eq_sum]
  apply Finset.sum_lt_sum
  · intro move hmove
    rcases hpure move hmove with hnormal' | hhorizontal
    · exact (normal_tailCut_compare vertices move level vertical slope top hnormal').1
    · exact horizontal_tailCut_le vertices move level vertical slope top hhorizontal
  · exact ⟨step, hstep, (normal_tailCut_compare vertices step level vertical slope top hnormal).2
      witness hwitness hzero hcut hexit⟩

theorem tailCut_card {leftSet : Finset Normal} {rightSet : Finset Horizontal}
    {level vertical slope top : ℤ} (hmax : ∀ point ∈ leftSet, height vertical slope point ≤ top) :
    let vertices := productSet leftSet rightSet
    (vertices.filter (keepTailCut level vertical slope top)).card +
      (leftSet.filter (fun point => height vertical slope point = top)).card *
        (rightSet.filter (fun point => level ≤ point.toAdd)).card = vertices.card := by
  dsimp only
  have hfilter : ((productSet leftSet rightSet).filter fun point =>
      ¬keepTailCut level vertical slope top point) =
      productSet (leftSet.filter (fun point => height vertical slope point = top))
        (rightSet.filter (fun point => level ≤ point.toAdd)) := by
    ext point
    simp only [Finset.mem_filter, mem_productSet, keepTailCut, xCoord]
    by_cases hmem : point.left ∈ leftSet
    · have hle := hmax point.left hmem
      simp only [hmem, true_and, not_or, not_lt, le_antisymm_iff, hle, Finset.mem_filter, mem_productSet]
      tauto
    · simp [hmem]
  have h := Finset.card_filter_add_card_filter_not (s := productSet leftSet rightSet)
    (keepTailCut level vertical slope top)
  rwa [hfilter, card_productSet] at h

theorem optimal_product_support_face {generators : Finset Heisenberg}
    {leftSet : Finset Normal} {rightSet : Finset Horizontal} {step : Heisenberg}
    {slice : Horizontal} {ratio : ℝ} {top : ℤ}
    (hopt : Optimal generators ratio (productSet leftSet rightSet))
    (hpure : ∀ move ∈ generators, xCoord move = 0 ∨ move.left = 1)
    (hstep : step ∈ generators) (hnormal : xCoord step = 0) (hy : 0 < yCoord step.left)
    (hslice : slice ∈ rightSet) (hbelow : ∃ below ∈ rightSet, below.toAdd < slice.toAdd)
    (hmax : ∀ point ∈ leftSet, height (yCoord step.left)
      (zCoord step.left + slice.toAdd * yCoord step.left) point ≤ top)
    (hface : (leftSet.filter (fun point => height (yCoord step.left)
      (zCoord step.left + slice.toAdd * yCoord step.left) point = top)).Nonempty) :
    1 < ratio * ((leftSet.filter (fun point => height (yCoord step.left)
      (zCoord step.left + slice.toAdd * yCoord step.left) point = top)).card *
        (rightSet.filter (fun point => slice.toAdd ≤ point.toAdd)).card : ℝ) := by
  let vertical := yCoord step.left
  let slope := zCoord step.left + slice.toAdd * yCoord step.left
  let cap := leftSet.filter (fun point => height vertical slope point = top)
  let keep := keepTailCut slice.toAdd vertical slope top
  let vertices := productSet leftSet rightSet
  obtain ⟨corner, hcorner, hmaxY⟩ := Finset.exists_max_image cap yCoord hface
  have hc := Finset.mem_filter.mp hcorner
  let witness : Heisenberg := ⟨corner, slice⟩
  have hw : witness ∈ vertices := mem_productSet.mpr ⟨hc.1, hslice⟩
  have hz : heightIncrement vertical slope step witness = 0 := by
    change vertical * (zCoord step.left + slice.toAdd * yCoord step.left) - slope * yCoord step.left = 0
    simp only [vertical, slope]
    ring
  have hcut : ¬keep witness := by
    change ¬(slice.toAdd < slice.toAdd ∨ height vertical slope corner < top)
    simp [hc.2]
  have hexit : witness * step ∉ vertices := by
    intro hmem
    have hcap : (witness * step).left ∈ cap := by
      apply Finset.mem_filter.mpr
      refine ⟨(mem_productSet.mp hmem).1, ?_⟩
      rw [height_mul, hz, add_zero]
      exact hc.2
    have hle := hmaxY _ hcap
    rw [yCoord_mul] at hle
    change yCoord corner + yCoord step.left ≤ yCoord corner at hle
    omega
  have hlt : boundarySize generators (vertices.filter keep) < boundarySize generators vertices :=
    tailCut_boundary_lt hpure hstep hnormal hw hz hcut hexit
  have hproper : vertices.filter keep ⊂ vertices := by
    refine (Finset.filter_subset _ _).ssubset_of_ne ?_
    intro heq
    have hkept : witness ∈ vertices.filter keep := by rwa [heq]
    exact hcut (Finset.mem_filter.mp hkept).2
  obtain ⟨below, hbelowMem, hbelowLt⟩ := hbelow
  have hne : (vertices.filter keep).Nonempty :=
    ⟨⟨corner, below⟩, Finset.mem_filter.mpr ⟨mem_productSet.mpr ⟨hc.1, hbelowMem⟩, Or.inl hbelowLt⟩⟩
  have hbound := optimal_cut_bound hopt hproper hne
  have hcard := tailCut_card (rightSet := rightSet) (level := slice.toAdd) hmax
  have hcardR := congrArg (fun count : ℕ => (count : ℝ)) hcard
  push_cast at hcardR
  change (vertices.filter keep).card +
    (cap.card : ℝ) * (rightSet.filter (fun point => slice.toAdd ≤ point.toAdd)).card =
      (vertices.card : ℝ) at hcardR
  have hdiff : (vertices.card : ℝ) - (vertices.filter keep).card =
      (cap.card : ℝ) * (rightSet.filter (fun point => slice.toAdd ≤ point.toAdd)).card := by linarith
  change (boundarySize generators vertices : ℝ) - boundarySize generators (vertices.filter keep) <
    ratio * ((vertices.card : ℝ) - (vertices.filter keep).card) at hbound
  rw [hdiff] at hbound
  have hgain : (boundarySize generators (vertices.filter keep) : ℝ) + 1 ≤
      boundarySize generators vertices := by exact_mod_cast Nat.succ_le_of_lt hlt
  change 1 < ratio * ((cap.card : ℝ) * (rightSet.filter (fun point => slice.toAdd ≤ point.toAdd)).card)
  linarith

@[simp] theorem xCoord_one : xCoord (1 : Heisenberg) = 0 := rfl

@[simp] theorem xCoord_inv (step : Heisenberg) : xCoord step⁻¹ = -xCoord step := rfl

@[simp] theorem rightStep_symm_apply (step point : Heisenberg) :
    (rightStep step).symm point = point * step⁻¹ := rfl

theorem erase_boundary_lt_of_exits {generators vertices : Finset Heisenberg}
    {witness step : Heisenberg} (hstep : step ∈ generators) (hwitness : witness ∈ vertices)
    (hexit : witness * step ∉ vertices) (hexitInv : witness * step⁻¹ ∉ vertices)
    (hall : ∀ move ∈ generators, move = 1 ∨ witness * move ∉ vertices ∨ witness * move⁻¹ ∉ vertices) :
    boundarySize generators (vertices.erase witness) < boundarySize generators vertices := by
  let keep (point : Heisenberg) : Prop := point ≠ witness
  let _ : DecidablePred keep := fun _point => inferInstanceAs (Decidable (_ ≠ _))
  have herase : vertices.erase witness = vertices.filter keep := by ext point; simp [keep, and_comm]
  have hforward (move : Heisenberg) (hprev : witness * move⁻¹ ∉ vertices) :
      ∀ point, point ∈ vertices → rightStep move point ∈ vertices → keep point → keep (rightStep move point) := by
    intro point hp _ _ heq
    have h := congrArg (· * move⁻¹) heq
    simp only [rightStep_apply, mul_inv_cancel_right] at h
    exact hprev (h ▸ hp)
  have hbackward (move : Heisenberg) (hnext : witness * move ∉ vertices) :
      ∀ point, point ∈ vertices → rightStep move point ∈ vertices → keep (rightStep move point) → keep point := by
    intro point _ hnextMem _ heq
    have h : point = witness := heq
    exact hnext (h ▸ hnextMem)
  rw [herase, boundarySize_eq_sum, boundarySize_eq_sum]
  apply Finset.sum_lt_sum
  · intro move hmove
    apply dirBoundary_filter_le
    rcases hall move hmove with hidentity | hnext | hprev
    · subst move
      exact Or.inl (by simp)
    · exact Or.inr (hbackward move hnext)
    · exact Or.inl (hforward move hprev)
  · exact ⟨step, hstep, dirBoundary_filter_lt (rightStep step) vertices keep
      (hforward step hexitInv) witness hwitness (not_not.mpr rfl) hexit⟩

def normalLex (point : Normal) : ℤ ×ₗ ℤ := toLex point.toAdd

theorem normalLex_injective : Function.Injective normalLex :=
  fun _ _ heq => toLex.injective heq

@[simp] theorem normalLex_one : normalLex 1 = 0 := rfl

theorem normalLex_mul (point other : Normal) : normalLex (point * other) = normalLex point + normalLex other := rfl

theorem left_inv_ne_one (step : Heisenberg) (hstep : step.left ≠ 1) : step⁻¹.left ≠ 1 := by
  intro heq
  rw [SemidirectProduct.inv_left, ← map_one (shearAction step.right⁻¹)] at heq
  exact hstep (inv_eq_one.mp ((shearAction step.right⁻¹).injective heq))

theorem mixed_corner {leftSet : Finset Normal} {rightSet : Finset Horizontal} {step : Heisenberg}
    (hleft : leftSet.Nonempty) (hright : rightSet.Nonempty)
    (hstepx : xCoord step < 0) (hstepleft : step.left ≠ 1) :
    ∃ witness ∈ productSet leftSet rightSet,
      witness * step ∉ productSet leftSet rightSet ∧
      witness * step⁻¹ ∉ productSet leftSet rightSet ∧
      ∀ move : Heisenberg, move = 1 ∨ witness * move ∉ productSet leftSet rightSet ∨
        witness * move⁻¹ ∉ productSet leftSet rightSet := by
  obtain ⟨outer, houter, hmaxX⟩ := Finset.exists_max_image rightSet Multiplicative.toAdd hright
  let displacement := shearAction outer step.left
  have hdis : normalLex displacement ≠ 0 := by
    intro heq
    apply hstepleft
    apply (shearAction outer).injective
    rw [map_one]
    apply normalLex_injective
    simpa using heq
  let key (point : Normal) := if 0 < normalLex displacement then normalLex point else -normalLex point
  have hkey_mul (point other : Normal) : key (point * other) = key point + key other := by
    simp only [key, normalLex_mul]
    split <;> simp [add_comm]
  have hkey_pos : 0 < key displacement := by
    rcases lt_or_gt_of_ne hdis with hneg | hpos
    · have hnot : ¬0 < normalLex displacement := not_lt_of_gt hneg
      simp [key, hnot, hneg]
    · simp [key, hpos]
  have hkey_inj : Function.Injective key := by
    intro point other heq
    by_cases hpos : 0 < normalLex displacement
    · exact normalLex_injective (by simpa [key, hpos] using heq)
    · exact normalLex_injective (by simpa [key, hpos] using heq)
  have hkey_one : key 1 = 0 := by simp [key]
  obtain ⟨corner, hcorner, hmaxA⟩ := Finset.exists_max_image leftSet key hleft
  let witness : Heisenberg := ⟨corner, outer⟩
  let vertices := productSet leftSet rightSet
  have hw : witness ∈ vertices := mem_productSet.mpr ⟨hcorner, houter⟩
  have houtX (move : Heisenberg) (hmovex : 0 < xCoord move) : witness * move ∉ vertices := by
    intro hmem
    have hle : xCoord (witness * move) ≤ xCoord witness := hmaxX _ (mem_productSet.mp hmem).2
    rw [xCoord_mul] at hle
    omega
  have houtA (move : Heisenberg) (hpos : 0 < key (shearAction outer move.left)) :
      witness * move ∉ vertices := by
    intro hmem
    have hle := hmaxA _ (mem_productSet.mp hmem).1
    change key (corner * shearAction outer move.left) ≤ key corner at hle
    rw [hkey_mul] at hle
    exact (not_lt_of_ge hle) (lt_add_of_pos_right _ hpos)
  refine ⟨witness, hw, houtA step hkey_pos, houtX step⁻¹ (by simp; omega), ?_⟩
  intro move
  by_cases hidentity : move = 1
  · exact Or.inl hidentity
  refine Or.inr ?_
  rcases lt_trichotomy (xCoord move) 0 with hneg | hzero | hpos
  · exact Or.inr (houtX move⁻¹ (by simp; omega))
  · have hrightOne : move.right = 1 := hzero
    have hleftNe : move.left ≠ 1 := by
      intro heq
      apply hidentity
      exact SemidirectProduct.ext heq hrightOne
    have hdelta : key (shearAction outer move.left) ≠ 0 := by
      intro heq
      apply hleftNe
      apply (shearAction outer).injective
      apply hkey_inj
      rwa [map_one, hkey_one]
    rcases lt_or_gt_of_ne hdelta with hneg | hpos
    · right
      apply houtA
      have hsum : key (shearAction outer move.left) + key (shearAction outer move⁻¹.left) = 0 := by
        rw [← hkey_mul, ← map_mul, SemidirectProduct.inv_left, hrightOne, inv_one,
          map_one, MulAut.one_apply, mul_inv_cancel, map_one, hkey_one]
      rw [eq_neg_of_add_eq_zero_right hsum]
      exact neg_pos.mpr hneg
    · exact Or.inl (houtA move hpos)
  · exact Or.inl (houtX move hpos)

theorem optimal_product_pure {generators : Finset Heisenberg}
    {leftSet : Finset Normal} {rightSet : Finset Horizontal} {ratio : ℝ}
    (hopt : Optimal generators ratio (productSet leftSet rightSet)) (hsmall : ratio < 1)
    (hsym : ∀ move ∈ generators, move⁻¹ ∈ generators) :
    ∀ move ∈ generators, xCoord move = 0 ∨ move.left = 1 := by
  intro move hmove
  by_contra! hmix
  have hinward : ∃ step ∈ generators, xCoord step < 0 ∧ step.left ≠ 1 := by
    rcases lt_or_gt_of_ne hmix.1 with hneg | hpos
    · exact ⟨move, hmove, hneg, hmix.2⟩
    · exact ⟨move⁻¹, hsym move hmove, by simp; omega, left_inv_ne_one move hmix.2⟩
  obtain ⟨step, hstep, hstepx, hstepleft⟩ := hinward
  let vertices := productSet leftSet rightSet
  obtain ⟨base, hbase⟩ := hopt.1.1
  obtain ⟨hleft, hright⟩ := mem_productSet.mp hbase
  obtain ⟨witness, hwitness, hexit, hexitInv, hall⟩ :=
    mixed_corner ⟨base.left, hleft⟩ ⟨base.right, hright⟩ hstepx hstepleft
  have hlt : boundarySize generators (vertices.erase witness) < boundarySize generators vertices :=
    erase_boundary_lt_of_exits hstep hwitness hexit hexitInv (fun gen _ => hall gen)
  have hproper := Finset.erase_ssubset hwitness
  have hcards : (vertices.erase witness).card + 1 = vertices.card :=
    Finset.card_erase_add_one hwitness
  have hcardsR : ((vertices.erase witness).card : ℝ) + 1 = vertices.card := by exact_mod_cast hcards
  have hdiff : (vertices.card : ℝ) - (vertices.erase witness).card = 1 := by linarith
  have hgain : (boundarySize generators (vertices.erase witness) : ℝ) + 1 ≤
      boundarySize generators vertices := by exact_mod_cast Nat.succ_le_of_lt hlt
  by_cases hne : (vertices.erase witness).Nonempty
  · have hbound := optimal_cut_bound hopt hproper hne
    change (boundarySize generators vertices : ℝ) - boundarySize generators (vertices.erase witness) <
      ratio * ((vertices.card : ℝ) - (vertices.erase witness).card) at hbound
    rw [hdiff, mul_one] at hbound
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.zero_add] at hcards
    have hadm := hopt.1.2
    change (boundarySize generators vertices : ℝ) ≤ ratio * (vertices.card : ℝ) at hadm
    rw [← hcards, Nat.cast_one, mul_one] at hadm
    linarith [show (0 : ℝ) ≤ boundarySize generators (vertices.erase witness) by positivity]

def supportFace (leftSet : Finset Normal) (vertical slope : ℤ) : Finset Normal :=
  leftSet.filter fun point => ∀ other ∈ leftSet, height vertical slope other ≤ height vertical slope point

theorem supportFace_nonempty {leftSet : Finset Normal} (hleft : leftSet.Nonempty) (vertical slope : ℤ) :
    (supportFace leftSet vertical slope).Nonempty := by
  obtain ⟨point, hmem, hmax⟩ := Finset.exists_max_image leftSet (height vertical slope) hleft
  exact ⟨point, Finset.mem_filter.mpr ⟨hmem, hmax⟩⟩

theorem supportFace_eq_filter {leftSet : Finset Normal} {vertical slope : ℤ} {point : Normal}
    (hpoint : point ∈ supportFace leftSet vertical slope) :
    supportFace leftSet vertical slope =
      leftSet.filter (fun other => height vertical slope other = height vertical slope point) := by
  have hpoint' := Finset.mem_filter.mp hpoint
  ext other
  constructor
  · intro hm
    have h := Finset.mem_filter.mp hm
    exact Finset.mem_filter.mpr ⟨h.1, le_antisymm (hpoint'.2 _ h.1) (h.2 _ hpoint'.1)⟩
  · intro hm
    obtain ⟨hm, heq⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_filter.mpr ⟨hm, fun third ht => heq ▸ hpoint'.2 third ht⟩

theorem supportFace_y_inj {leftSet : Finset Normal} {vertical slope : ℤ} (hvertical : 0 < vertical) :
    (supportFace leftSet vertical slope : Set Normal).InjOn yCoord := by
  intro point hpoint other hother hy
  have hz : zCoord point = zCoord other := by
    have heq : height vertical slope other = height vertical slope point := by
      have h := Finset.mem_coe.mp hother
      rw [supportFace_eq_filter (Finset.mem_coe.mp hpoint)] at h
      exact (Finset.mem_filter.mp h).2
    simp only [height, hy, sub_left_inj] at heq
    exact (mul_left_cancel₀ hvertical.ne' heq).symm
  exact Prod.ext hy hz

theorem supportFace_antitone_y {leftSet : Finset Normal} {vertical slopeFirst slopeSecond : ℤ}
    {point other : Normal} (hslope : slopeFirst < slopeSecond)
    (hpoint : point ∈ supportFace leftSet vertical slopeFirst)
    (hother : other ∈ supportFace leftSet vertical slopeSecond) : yCoord other ≤ yCoord point := by
  obtain ⟨hp, hmaxP⟩ := Finset.mem_filter.mp hpoint
  obtain ⟨ho, hmaxO⟩ := Finset.mem_filter.mp hother
  have hfirst := hmaxP other ho
  have hsecond := hmaxO point hp
  change height vertical slopeFirst other ≤ height vertical slopeFirst point at hfirst
  change height vertical slopeSecond point ≤ height vertical slopeSecond other at hsecond
  simp only [height] at hfirst hsecond
  by_contra! hlt
  nlinarith only [hfirst, hsecond, mul_pos (sub_pos.mpr hslope) (sub_pos.mpr hlt)]

def faceCore (leftSet : Finset Normal) (vertical slope : ℤ) : Finset Normal :=
  let face := supportFace leftSet vertical slope
  face.filter fun point => ∃ other ∈ face, yCoord point < yCoord other

theorem faceCore_card_add_one {leftSet : Finset Normal} {vertical slope : ℤ}
    (hleft : leftSet.Nonempty) (hvertical : 0 < vertical) :
    (faceCore leftSet vertical slope).card + 1 = (supportFace leftSet vertical slope).card := by
  let face := supportFace leftSet vertical slope
  obtain ⟨corner, hcorner, hmax⟩ := Finset.exists_max_image face yCoord
    (supportFace_nonempty hleft vertical slope)
  have heq : faceCore leftSet vertical slope = face.erase corner := by
    ext point
    simp only [faceCore, Finset.mem_filter, Finset.mem_erase, ← show face = supportFace leftSet vertical slope from rfl]
    constructor
    · rintro ⟨hpoint, other, hother, hlt⟩
      exact ⟨fun heq => (not_lt_of_ge (hmax _ hother)) (heq ▸ hlt), hpoint⟩
    · intro ⟨hne, hpoint⟩
      have hlt : yCoord point < yCoord corner := lt_of_le_of_ne (hmax _ hpoint)
        (fun heq => hne (supportFace_y_inj hvertical hpoint hcorner heq))
      exact ⟨hpoint, corner, hcorner, hlt⟩
  rw [heq]
  exact Finset.card_erase_add_one hcorner

theorem supportFace_sum_bound {leftSet : Finset Normal} {levels : Finset ℤ}
    {vertical intercept lower upper : ℤ} (hleft : leftSet.Nonempty) (hvertical : 0 < vertical)
    (hspan : ∀ point ∈ leftSet, lower ≤ yCoord point ∧ yCoord point ≤ upper) :
    ∑ level ∈ levels, (supportFace leftSet vertical (intercept + level * vertical)).card ≤
      (upper + 1 - lower).toNat + levels.card := by
  let faces (level : ℤ) := supportFace leftSet vertical (intercept + level * vertical)
  let cores (level : ℤ) := faceCore leftSet vertical (intercept + level * vertical)
  have fromCore {level : ℤ} {point : Normal} (h : point ∈ cores level) :
      point ∈ faces level ∧ ∃ other ∈ faces level, yCoord point < yCoord other := Finset.mem_filter.mp h
  have hseparated {level next : ℤ} {point other : Normal} (hlt : level < next)
      (hpoint : point ∈ cores level) (hother : other ∈ cores next) : yCoord other < yCoord point := by
    obtain ⟨_, after, hafter, hy⟩ := fromCore hother
    have hslope : intercept + level * vertical < intercept + next * vertical := by
      exact add_lt_add_right (mul_lt_mul_of_pos_right hlt hvertical) _
    exact hy.trans_le (supportFace_antitone_y hslope (fromCore hpoint).1 hafter)
  have hpack : (levels.sigma cores).card ≤ (Finset.Icc lower upper).card := by
    apply Finset.card_le_card_of_injOn (fun (item : Sigma (fun _ : ℤ => Normal)) => yCoord item.2)
    · intro item hitem
      have hmem := (fromCore (Finset.mem_sigma.mp hitem).2).1
      exact Finset.mem_Icc.mpr (hspan _ (Finset.mem_filter.mp hmem).1)
    · rintro ⟨level, point⟩ hp ⟨next, other⟩ ho heq
      have hpoint := (Finset.mem_sigma.mp hp).2
      have hother := (Finset.mem_sigma.mp ho).2
      change yCoord point = yCoord other at heq
      rcases lt_trichotomy level next with hlt | heqlvl | hgt
      · exact ((hseparated hlt hpoint hother).ne heq.symm).elim
      · subst next
        have hnorm : point = other := supportFace_y_inj hvertical (fromCore hpoint).1 (fromCore hother).1 heq
        subst other
        rfl
      · exact ((hseparated hgt hother hpoint).ne heq).elim
  rw [Finset.card_sigma, Int.card_Icc] at hpack
  change ∑ level ∈ levels, (faces level).card ≤ _
  calc
    ∑ level ∈ levels, (faces level).card = ∑ level ∈ levels, ((cores level).card + 1) := by
      exact Finset.sum_congr rfl fun level _ =>
        (faceCore_card_add_one (slope := intercept + level * vertical) hleft hvertical).symm
    _ = (∑ level ∈ levels, (cores level).card) + levels.card := by
      simp [Finset.sum_add_distrib]
    _ ≤ _ := Nat.add_le_add_right hpack _

def yHom : Heisenberg →* Horizontal where
  toFun point := Multiplicative.ofAdd (yCoord point.left)
  map_one' := rfl
  map_mul' := yCoord_mul

theorem exists_positive_generator {generators : Finset Heisenberg} (coord : Heisenberg →* Horizontal)
    (hsym : ∀ move ∈ generators, move⁻¹ ∈ generators)
    (hgen : Subgroup.closure (generators : Set Heisenberg) = ⊤)
    (hnontrivial : ∃ point, coord point ≠ 1) :
    ∃ move ∈ generators, 0 < (coord move).toAdd := by
  have hnonzero : ∃ move ∈ generators, coord move ≠ 1 := by
    by_contra! hzero
    have hsub : Subgroup.closure (generators : Set Heisenberg) ≤ coord.ker := by
      rw [Subgroup.closure_le]
      exact hzero
    obtain ⟨point, hp⟩ := hnontrivial
    exact hp (hsub (by simp [hgen]))
  obtain ⟨move, hm, hne⟩ := hnonzero
  have hne' : (coord move).toAdd ≠ 0 := hne
  rcases lt_or_gt_of_ne hne' with hneg | hpos
  · refine ⟨move⁻¹, hsym move hm, ?_⟩
    rw [map_inv]
    exact neg_pos.mpr hneg
  · exact ⟨move, hm, hpos⟩

theorem exists_positive_horizontal {generators : Finset Heisenberg}
    (hsym : ∀ move ∈ generators, move⁻¹ ∈ generators)
    (hgen : Subgroup.closure (generators : Set Heisenberg) = ⊤)
    (hpure : ∀ move ∈ generators, xCoord move = 0 ∨ move.left = 1) :
    ∃ move ∈ generators, 0 < xCoord move ∧ move.left = 1 := by
  obtain ⟨move, hm, hpos⟩ := exists_positive_generator SemidirectProduct.rightHom hsym hgen
    ⟨⟨1, Multiplicative.ofAdd 1⟩, by change (1 : ℤ) ≠ 0; decide⟩
  exact ⟨move, hm, hpos, (hpure move hm).resolve_left (ne_of_gt hpos)⟩

theorem exists_positive_normal {generators : Finset Heisenberg}
    (hsym : ∀ move ∈ generators, move⁻¹ ∈ generators)
    (hgen : Subgroup.closure (generators : Set Heisenberg) = ⊤)
    (hpure : ∀ move ∈ generators, xCoord move = 0 ∨ move.left = 1) :
    ∃ move ∈ generators, xCoord move = 0 ∧ 0 < yCoord move.left := by
  obtain ⟨move, hm, hpos⟩ := exists_positive_generator yHom hsym hgen
    ⟨⟨Multiplicative.ofAdd (1, 0), 1⟩, by change (1 : ℤ) ≠ 0; decide⟩
  have hy : 0 < yCoord move.left := hpos
  exact ⟨move, hm, (hpure move hm).resolve_right (fun heq => by simp [heq, yCoord] at hy), hy⟩

theorem rightSet_lower_bound {generators : Finset Heisenberg}
    {leftSet : Finset Normal} {rightSet : Finset Horizontal} {step : Heisenberg} {ratio : ℝ}
    (hadm : Admissible generators ratio (productSet leftSet rightSet))
    (hstep : step ∈ generators) (hpos : 0 < xCoord step) :
    1 ≤ ratio * (rightSet.card : ℝ) := by
  obtain ⟨base, hb⟩ := hadm.1
  obtain ⟨hleft, hright⟩ := mem_productSet.mp hb
  obtain ⟨outer, houter, hmax⟩ := Finset.exists_max_image rightSet Multiplicative.toAdd ⟨base.right, hright⟩
  have hsub : productSet leftSet {outer} ⊆ outSet (rightStep step) (productSet leftSet rightSet) := by
    intro point hp
    obtain ⟨hpl, hpr⟩ := mem_productSet.mp hp
    rw [Finset.mem_singleton] at hpr
    refine Finset.mem_filter.mpr ⟨mem_productSet.mpr ⟨hpl, hpr.symm ▸ houter⟩, ?_⟩
    intro hnext
    have hle : xCoord (point * step) ≤ xCoord point := by
      rw [show xCoord point = outer.toAdd from congrArg Multiplicative.toAdd hpr]
      exact hmax _ (mem_productSet.mp hnext).2
    rw [xCoord_mul] at hle
    omega
  have hdir := Finset.card_le_card hsub
  simp only [card_productSet, Finset.card_singleton, mul_one] at hdir
  have hbound : dirBoundary (rightStep step) (productSet leftSet rightSet) ≤
      boundarySize generators (productSet leftSet rightSet) := by
    rw [boundarySize_eq_sum]
    exact Finset.single_le_sum (f := fun move => dirBoundary (rightStep move) (productSet leftSet rightSet))
      (fun _ _ => Nat.zero_le _) hstep
  have hposA : 0 < (leftSet.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨base.left, hleft⟩
  apply le_of_mul_le_mul_left (a := (leftSet.card : ℝ)) _ hposA
  calc
    (leftSet.card : ℝ) * 1 = leftSet.card := mul_one _
    _ ≤ boundarySize generators (productSet leftSet rightSet) := by exact_mod_cast hdir.trans hbound
    _ ≤ ratio * ((productSet leftSet rightSet).card : ℝ) := hadm.2
    _ = _ := by rw [card_productSet, Nat.cast_mul]; ring

theorem ordered_tail_card (rightSet : Finset Horizontal) (index : Fin rightSet.card) :
    (rightSet.filter (fun point => (rightSet.orderEmbOfFin rfl index).toAdd ≤ point.toAdd)).card =
      rightSet.card - index.val := by
  let ordered := rightSet.orderIsoOfFin rfl
  rw [← Fin.card_Ici index]
  symm
  apply Finset.card_bij (fun other _ => (ordered other).val)
  · intro other hother
    refine Finset.mem_filter.mpr ⟨(ordered other).property, ?_⟩
    exact ordered.monotone (Finset.mem_Ici.mp hother)
  · intro first _ second _ heq
    exact ordered.injective (Subtype.ext heq)
  · intro point hpoint
    obtain ⟨hmem, hle⟩ := Finset.mem_filter.mp hpoint
    let item : (↑rightSet : Set Horizontal) := ⟨point, hmem⟩
    obtain ⟨other, hother⟩ := ordered.surjective item
    have heq : (ordered other).val = point := congrArg Subtype.val hother
    refine ⟨other, Finset.mem_Ici.mpr ?_, heq⟩
    apply ordered.le_iff_le.mp
    change (ordered index).val ≤ (ordered other).val
    rw [heq]
    exact hle

theorem harmonic_le_of_optimal_product {generators : Finset Heisenberg}
    {leftSet : Finset Normal} {rightSet : Finset Horizontal} {step : Heisenberg}
    {ratio : ℝ} {lower upper : ℤ} {count : ℕ}
    (hopt : Optimal generators ratio (productSet leftSet rightSet))
    (hpure : ∀ move ∈ generators, xCoord move = 0 ∨ move.left = 1)
    (hstep : step ∈ generators) (hnormal : xCoord step = 0) (hy : 0 < yCoord step.left)
    (hcount : count < rightSet.card)
    (hspan : ∀ point ∈ leftSet, lower ≤ yCoord point ∧ yCoord point ≤ upper) :
    (∑ index : Fin count, (1 : ℝ) / ((index.val : ℝ) + 1)) ≤
      ratio * ((upper : ℝ) + 1 - lower + count) := by
  obtain ⟨base, hb⟩ := hopt.1.1
  have hleft : leftSet.Nonempty := ⟨base.left, (mem_productSet.mp hb).1⟩
  have hlu : lower ≤ upper := (hspan _ (mem_productSet.mp hb).1).1.trans (hspan _ (mem_productSet.mp hb).1).2
  let index (rank : Fin count) : Fin rightSet.card := ⟨rightSet.card - 1 - rank.val, by omega⟩
  let selected (rank : Fin count) := rightSet.orderEmbOfFin rfl (index rank)
  let level (rank : Fin count) := (selected rank).toAdd
  have hlevel : Function.Injective level := by
    intro first second heq
    have hs : selected first = selected second := heq
    have hi : index first = index second := (rightSet.orderEmbOfFin rfl).injective hs
    have hv := congrArg Fin.val hi
    change rightSet.card - 1 - first.val = rightSet.card - 1 - second.val at hv
    exact Fin.ext (by omega)
  let levels := Finset.univ.image level
  let vertical := yCoord step.left
  let intercept := zCoord step.left
  let faces (lev : ℤ) := supportFace leftSet vertical (intercept + lev * vertical)
  have hlocal (rank : Fin count) : (1 : ℝ) / ((rank.val : ℝ) + 1) ≤
      ratio * ((faces (level rank)).card : ℝ) := by
    have hmem : selected rank ∈ rightSet := rightSet.orderEmbOfFin_mem rfl _
    let first : Fin rightSet.card := ⟨0, by omega⟩
    have hbelow : ∃ below ∈ rightSet, below.toAdd < (selected rank).toAdd := by
      refine ⟨rightSet.orderEmbOfFin rfl first, rightSet.orderEmbOfFin_mem rfl _, ?_⟩
      have hlt : first < index rank := by change 0 < rightSet.card - 1 - rank.val; omega
      exact (rightSet.orderEmbOfFin rfl).strictMono hlt
    obtain ⟨corner, hcorner⟩ := supportFace_nonempty hleft vertical (intercept + level rank * vertical)
    have hmax := (Finset.mem_filter.mp hcorner).2
    have hface := supportFace_eq_filter hcorner
    have hne := supportFace_nonempty hleft vertical (intercept + level rank * vertical)
    rw [hface] at hne
    have hineq := optimal_product_support_face hopt hpure hstep hnormal hy hmem hbelow hmax hne
    change 1 < ratio * ((_ : ℕ) * ((rightSet.filter fun point =>
      (rightSet.orderEmbOfFin rfl (index rank)).toAdd ≤ point.toAdd).card) : ℝ) at hineq
    rw [← hface, ordered_tail_card] at hineq
    have hindex : rightSet.card - (index rank).val = rank.val + 1 := by
      change rightSet.card - (rightSet.card - 1 - rank.val) = rank.val + 1
      omega
    rw [hindex] at hineq
    apply le_of_lt ((div_lt_iff₀ (by positivity : 0 < (rank.val : ℝ) + 1)).2 ?_)
    simpa [faces, mul_assoc] using hineq
  have hpack := supportFace_sum_bound (levels := levels) (intercept := intercept) hleft hy hspan
  change ∑ lev ∈ levels, (faces lev).card ≤ (upper + 1 - lower).toNat + levels.card at hpack
  simp only [levels, Finset.sum_image hlevel.injOn, Finset.card_image_of_injective _ hlevel,
    Finset.card_univ, Fintype.card_fin] at hpack
  have hpackR : (↑(∑ rank : Fin count, (faces (level rank)).card) : ℝ) ≤
      (((upper + 1 - lower).toNat + count : ℕ) : ℝ) := by exact_mod_cast hpack
  have hcast : (((upper + 1 - lower).toNat : ℕ) : ℝ) = (upper : ℝ) + 1 - lower := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    push_cast
    rfl
  push_cast at hpackR
  rw [hcast] at hpackR
  have hratio : 0 ≤ ratio := by
    have hpos : 0 < ((productSet leftSet rightSet).card : ℝ) := by exact_mod_cast hopt.1.1.card_pos
    exact nonneg_of_mul_nonneg_left (le_trans (by positivity) hopt.1.2) hpos
  calc
    _ ≤ ∑ rank : Fin count, ratio * ((faces (level rank)).card : ℝ) :=
      Finset.sum_le_sum (fun rank _ => hlocal rank)
    _ = ratio * ∑ rank : Fin count, ((faces (level rank)).card : ℝ) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hpackR hratio

def UniformWidthBound : Prop :=
  ∀ generators : Finset Heisenberg,
    (∀ move ∈ generators, move⁻¹ ∈ generators) → Subgroup.closure (generators : Set Heisenberg) = ⊤ →
    (∀ move ∈ generators, xCoord move = 0 ∨ move.left = 1) →
    ∃ bound : ℝ, ∀ (leftSet : Finset Normal) (rightSet : Finset Horizontal) (ratio : ℝ),
      0 < ratio → ratio < 1 → Optimal generators ratio (productSet leftSet rightSet) →
      ∃ lower upper : ℤ, (∀ point ∈ leftSet, lower ≤ yCoord point ∧ yCoord point ≤ upper) ∧
        ratio * ((upper : ℝ) + 1 - lower) ≤ bound

theorem not_main_of_width_bound (hwidth : UniformWidthBound) : ¬(type_of% @OMA.S_mo_218460.main) := by
  rintro ⟨generators, ratios, hsym, hgen, hpos, hlim, hopt⟩
  obtain ⟨index, hsmall⟩ := (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))).exists
  obtain ⟨leftSet, rightSet, hopt'⟩ := hopt index
  have hpure := optimal_product_pure (show Optimal generators (ratios index) (productSet leftSet rightSet) from hopt')
    hsmall hsym
  obtain ⟨hstep, hstepMem, hx, _⟩ := exists_positive_horizontal hsym hgen hpure
  obtain ⟨nstep, nstepMem, hn, hy⟩ := exists_positive_normal hsym hgen hpure
  obtain ⟨bound, hb⟩ := hwidth generators hsym hgen hpure
  obtain ⟨count, hcount⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
    (eventually_gt_atTop (bound + 1))).exists
  have hcount' : bound + 1 < ∑ rank : Fin count, (1 : ℝ) / ((rank.val : ℝ) + 1) := by
    rw [← Fin.sum_univ_eq_sum_range (fun rank : ℕ => (1 : ℝ) / ((rank : ℝ) + 1))] at hcount
    exact hcount
  let boundRatio : ℝ := min 1 (1 / ((count : ℝ) + 1))
  have hboundRatio : 0 < boundRatio := by positivity
  obtain ⟨index', hratio⟩ := (hlim.eventually (gt_mem_nhds hboundRatio)).exists
  have hratio' : ratios index' < 1 := hratio.trans_le (min_le_left _ _)
  have hprod : ratios index' * (count : ℝ) < 1 := by
    have hlt : ratios index' < 1 / ((count : ℝ) + 1) := hratio.trans_le (min_le_right _ _)
    have := (lt_div_iff₀ (by positivity : 0 < (count : ℝ) + 1)).1 hlt
    linarith [hpos index']
  obtain ⟨leftSet', rightSet', hopt''⟩ := hopt index'
  have hbest : Optimal generators (ratios index') (productSet leftSet' rightSet') := hopt''
  have hcard := rightSet_lower_bound hbest.1 hstepMem hx
  have hlt : count < rightSet'.card := by
    by_contra! hle
    have hleR : (rightSet'.card : ℝ) ≤ count := by exact_mod_cast hle
    have := mul_le_mul_of_nonneg_left hleR (hpos index').le
    linarith
  obtain ⟨lower, upper, hspan, hwidth'⟩ := hb leftSet' rightSet' (ratios index')
    (hpos index') hratio' hbest
  have hharm := harmonic_le_of_optimal_product hbest hpure nstepMem hn hy hlt hspan
  linarith only [hharm, hwidth', hcount', hprod]

theorem dirBoundary_right_mul_le (vertices : Finset Heisenberg) (first second : Heisenberg) :
    dirBoundary (rightStep (first * second)) vertices ≤
      dirBoundary (rightStep first) vertices + dirBoundary (rightStep second) vertices := by
  have hsub : outSet (rightStep (first * second)) vertices ⊆
      outSet (rightStep first) vertices ∪
        (outSet (rightStep second) vertices).map (rightStep first).symm.toEmbedding := by
    intro point hp
    obtain ⟨hmem, hout⟩ := Finset.mem_filter.mp hp
    apply Finset.mem_union.mpr
    by_cases hfirst : point * first ∈ vertices
    · right
      refine Finset.mem_map.mpr ⟨point * first, Finset.mem_filter.mpr ⟨hfirst, ?_⟩, ?_⟩
      · simpa only [rightStep_apply, mul_assoc] using hout
      · change (point * first) * first⁻¹ = point
        simp
    · exact Or.inl (Finset.mem_filter.mpr ⟨hmem, hfirst⟩)
  unfold dirBoundary
  apply (Finset.card_le_card hsub).trans
  simpa only [Finset.card_map] using Finset.card_union_le
    (outSet (rightStep first) vertices) ((outSet (rightStep second) vertices).map (rightStep first).symm.toEmbedding)

theorem dirBoundary_right_inv (vertices : Finset Heisenberg) (step : Heisenberg) :
    dirBoundary (rightStep step⁻¹) vertices = dirBoundary (rightStep step) vertices := by
  have h : rightStep step⁻¹ = (rightStep step).symm := Equiv.ext (fun _ => rfl)
  rw [h, dirBoundary_symm]

theorem dirBoundary_right_pow_le (vertices : Finset Heisenberg) (step : Heisenberg) (power : ℕ) :
    dirBoundary (rightStep (step ^ power)) vertices ≤ power * dirBoundary (rightStep step) vertices := by
  induction power with
  | zero => simp [dirBoundary, outSet]
  | succ power ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (dirBoundary_right_mul_le vertices (step ^ power) step).trans (Nat.add_le_add_right ih _)

theorem dirBoundary_le_boundarySize {vertices generators : Finset Heisenberg} {step : Heisenberg}
    (hstep : step ∈ generators) : dirBoundary (rightStep step) vertices ≤ boundarySize generators vertices := by
  rw [boundarySize_eq_sum]
  exact Finset.single_le_sum (f := fun move => dirBoundary (rightStep move) vertices)
    (fun _ _ => Nat.zero_le _) hstep

theorem boundarySize_eq_sum_left (generators vertices : Finset Heisenberg) :
    boundarySize generators vertices = ∑ point ∈ vertices, (generators.filter fun step => point * step ∉ vertices).card := by
  change (((vertices ×ˢ generators).filter fun edge => edge.1 * edge.2 ∉ vertices).card) = _
  simp only [Finset.card_filter, Finset.sum_product]

theorem expansion_from_translations {vertices generators translations : Finset Heisenberg} {cost : ℕ}
    (hne : translations.Nonempty) (hmany : 2 * vertices.card ≤ translations.card)
    (hcost : ∀ step ∈ translations, dirBoundary (rightStep step) vertices ≤ cost * boundarySize generators vertices) :
    vertices.card ≤ 2 * cost * boundarySize generators vertices := by
  have hrow (point : Heisenberg) : translations.card ≤
      2 * (translations.filter fun step => point * step ∉ vertices).card := by
    have hin : (translations.filter fun step => point * step ∈ vertices).card ≤ vertices.card := by
      exact Finset.card_le_card_of_injOn (point * ·) (fun _ h => (Finset.mem_filter.mp h).2)
        (fun _ _ _ _ => mul_left_cancel)
    have hsum := Finset.card_filter_add_card_filter_not (s := translations) (fun step => point * step ∈ vertices)
    omega
  have hlower : vertices.card * translations.card ≤ 2 * boundarySize translations vertices := by
    rw [boundarySize_eq_sum_left, Finset.mul_sum]
    calc
      vertices.card * translations.card = ∑ _point ∈ vertices, translations.card := by simp
      _ ≤ _ := Finset.sum_le_sum (fun point _ => hrow point)
  have hupper : boundarySize translations vertices ≤ translations.card * (cost * boundarySize generators vertices) := by
    rw [boundarySize_eq_sum]
    calc
      _ ≤ ∑ _step ∈ translations, cost * boundarySize generators vertices := Finset.sum_le_sum hcost
      _ = _ := by simp
  apply le_of_mul_le_mul_left (a := translations.card) _ hne.card_pos
  calc
    translations.card * vertices.card = vertices.card * translations.card := mul_comm _ _
    _ ≤ 2 * boundarySize translations vertices := hlower
    _ ≤ 2 * (translations.card * (cost * boundarySize generators vertices)) := Nat.mul_le_mul_left _ hupper
    _ = _ := by ring

@[simp] theorem yCoord_one : yCoord (1 : Normal) = 0 := rfl

@[simp] theorem zCoord_one : zCoord (1 : Normal) = 0 := rfl

theorem yCoord_inv (point : Heisenberg) : yCoord point⁻¹.left = -yCoord point.left := by
  have h := yCoord_mul point point⁻¹
  rw [mul_inv_cancel, SemidirectProduct.one_left, yCoord_one] at h
  omega

theorem zCoord_inv (point : Heisenberg) :
    zCoord point⁻¹.left = -zCoord point.left + xCoord point * yCoord point.left := by
  have h := zCoord_mul point point⁻¹
  rw [mul_inv_cancel, SemidirectProduct.one_left, zCoord_one, yCoord_inv, mul_neg] at h
  omega

theorem xCoord_pow (step : Heisenberg) (power : ℕ) : xCoord (step ^ power) = (power : ℤ) * xCoord step := by
  induction power with
  | zero => simp
  | succ power ih => rw [pow_succ, xCoord_mul, ih, Nat.cast_succ]; ring

theorem yCoord_pow (step : Heisenberg) (power : ℕ) : yCoord (step ^ power).left = (power : ℤ) * yCoord step.left := by
  induction power with
  | zero => simp
  | succ power ih => rw [pow_succ, yCoord_mul, ih, Nat.cast_succ]; ring

def commShift (first second : Heisenberg) : Heisenberg := first * second * first⁻¹ * second⁻¹

@[simp] theorem xCoord_commShift (first second : Heisenberg) : xCoord (commShift first second) = 0 := by
  simp only [commShift, xCoord_mul, xCoord_inv]
  ring

@[simp] theorem yCoord_commShift (first second : Heisenberg) : yCoord (commShift first second).left = 0 := by
  simp only [commShift, yCoord_mul, yCoord_inv]
  ring

theorem zCoord_commShift (first second : Heisenberg) :
    zCoord (commShift first second).left =
      xCoord first * yCoord second.left - xCoord second * yCoord first.left := by
  simp only [commShift, zCoord_mul, xCoord_mul, yCoord_inv, zCoord_inv, xCoord_inv]
  ring

theorem dirBoundary_commShift_le (vertices : Finset Heisenberg) (first second : Heisenberg) :
    dirBoundary (rightStep (commShift first second)) vertices ≤
      2 * (dirBoundary (rightStep first) vertices + dirBoundary (rightStep second) vertices) := by
  have hone := dirBoundary_right_mul_le vertices (first * second * first⁻¹) second⁻¹
  have htwo := dirBoundary_right_mul_le vertices (first * second) first⁻¹
  have hthree := dirBoundary_right_mul_le vertices first second
  rw [dirBoundary_right_inv] at hone htwo
  unfold commShift
  omega

def packedShift (first second : Heisenberg) {scale : ℕ}
    (digits : (Fin scale × Fin scale) × (Fin scale × Fin scale)) : Heisenberg :=
  (first ^ digits.1.1.val * second ^ digits.1.2.val) *
    commShift (first ^ scale) (second ^ digits.2.1.val) * commShift first (second ^ digits.2.2.val)

theorem packedShift_injective {first second : Heisenberg} {scale : ℕ}
    (hfirst : yCoord first.left = 0) (hsecond : xCoord second = 0)
    (hx : xCoord first ≠ 0) (hy : yCoord second.left ≠ 0) :
    Function.Injective (packedShift first second (scale := scale)) := by
  rintro ⟨⟨initX, initY⟩, ⟨digitHi, digitLo⟩⟩ ⟨⟨otherX, otherY⟩, ⟨otherHi, otherLo⟩⟩ heq
  have hxEq := congrArg xCoord heq
  have hyEq := congrArg (fun point : Heisenberg => yCoord point.left) heq
  simp only [packedShift, xCoord_mul, xCoord_commShift, xCoord_pow, hsecond, mul_zero, add_zero] at hxEq
  simp only [packedShift, yCoord_mul, yCoord_commShift, yCoord_pow, hfirst, mul_zero, zero_add, add_zero] at hyEq
  have hinitX : initX = otherX := Fin.ext (by exact_mod_cast mul_right_cancel₀ hx hxEq)
  have hinitY : initY = otherY := Fin.ext (by exact_mod_cast mul_right_cancel₀ hy hyEq)
  subst otherX
  subst otherY
  have hzEq := congrArg (fun point : Heisenberg => zCoord point.left) heq
  simp only [packedShift, zCoord_mul, yCoord_commShift, mul_zero, add_zero, zCoord_commShift,
    xCoord_pow, yCoord_pow, hfirst, hsecond, sub_zero] at hzEq
  have hfac : ((scale : ℤ) * (digitHi.val : ℤ) + (digitLo.val : ℤ)) =
      (scale : ℤ) * (otherHi.val : ℤ) + (otherLo.val : ℤ) := by
    apply mul_right_cancel₀ (mul_ne_zero hx hy)
    linear_combination hzEq
  have hn : scale * digitHi.val + digitLo.val = scale * otherHi.val + otherLo.val := by exact_mod_cast hfac
  have hlowN := congrArg (· % scale) hn
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt digitLo.isLt, Nat.mod_eq_of_lt otherLo.isLt] at hlowN
  have hlow := Fin.ext hlowN
  subst otherLo
  have hlN : scale * digitHi.val = scale * otherHi.val := Nat.add_right_cancel hn
  have hhi : digitHi = otherHi := Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega) hlN)
  subst otherHi
  rfl

theorem packedShift_boundary_le {vertices generators : Finset Heisenberg} {first second : Heisenberg}
    {scale : ℕ} (hfirst : first ∈ generators) (hsecond : second ∈ generators)
    (digits : (Fin scale × Fin scale) × (Fin scale × Fin scale)) :
    dirBoundary (rightStep (packedShift first second digits)) vertices ≤
      (8 * scale) * boundarySize generators vertices := by
  let bound := boundarySize generators vertices
  have hx (power : ℕ) : dirBoundary (rightStep (first ^ power)) vertices ≤ power * bound :=
    (dirBoundary_right_pow_le vertices first power).trans
      (Nat.mul_le_mul_left power (dirBoundary_le_boundarySize hfirst))
  have hy (power : ℕ) : dirBoundary (rightStep (second ^ power)) vertices ≤ power * bound :=
    (dirBoundary_right_pow_le vertices second power).trans
      (Nat.mul_le_mul_left power (dirBoundary_le_boundarySize hsecond))
  rcases digits with ⟨⟨initX, initY⟩, ⟨digitHi, digitLo⟩⟩
  have hinit := dirBoundary_right_mul_le vertices (first ^ initX.val) (second ^ initY.val)
  have hhi := dirBoundary_commShift_le vertices (first ^ scale) (second ^ digitHi.val)
  have hlo := dirBoundary_commShift_le vertices first (second ^ digitLo.val)
  have hsingle : dirBoundary (rightStep first) vertices ≤ bound := dirBoundary_le_boundarySize hfirst
  have hh := dirBoundary_right_mul_le vertices (first ^ initX.val * second ^ initY.val)
    (commShift (first ^ scale) (second ^ digitHi.val))
  have hh' := dirBoundary_right_mul_le vertices
    ((first ^ initX.val * second ^ initY.val) * commShift (first ^ scale) (second ^ digitHi.val))
    (commShift first (second ^ digitLo.val))
  have hle : dirBoundary (rightStep (packedShift first second ⟨⟨initX, initY⟩, ⟨digitHi, digitLo⟩⟩)) vertices ≤
      initX.val * bound + initY.val * bound + 2 * (scale * bound + digitHi.val * bound) +
        2 * (bound + digitLo.val * bound) := by
    unfold packedShift
    dsimp only
    have hxInit := hx initX.val
    have hyInit := hy initY.val
    have hxScale := hx scale
    have hyHi := hy digitHi.val
    have hyLo := hy digitLo.val
    omega
  apply hle.trans
  have hd : initX.val + initY.val + 2 * (scale + digitHi.val) + 2 * (1 + digitLo.val) ≤ 8 * scale := by omega
  calc
    _ = (initX.val + initY.val + 2 * (scale + digitHi.val) + 2 * (1 + digitLo.val)) * bound := by ring
    _ ≤ _ := Nat.mul_le_mul_right bound hd

theorem scale_isoperimetry {vertices generators : Finset Heisenberg} {first second : Heisenberg} {scale : ℕ}
    (hfirst : first ∈ generators) (hsecond : second ∈ generators)
    (hfirstY : yCoord first.left = 0) (hsecondX : xCoord second = 0)
    (hx : xCoord first ≠ 0) (hy : yCoord second.left ≠ 0)
    (hscale : 0 < scale) (hfit : 2 * vertices.card ≤ scale ^ 4) :
    vertices.card ≤ 16 * scale * boundarySize generators vertices := by
  let translations := Finset.univ.image (packedShift first second (scale := scale))
  have hcard : translations.card = scale ^ 4 := by
    rw [Finset.card_image_of_injective _ (packedShift_injective hfirstY hsecondX hx hy)]
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    ring
  have hne : translations.Nonempty := Finset.card_pos.mp (by rw [hcard]; positivity)
  have hout := expansion_from_translations (vertices := vertices) (generators := generators)
    hne (by rwa [hcard]) (cost := 8 * scale) (by
    intro move hmove
    obtain ⟨digits, _, rfl⟩ := Finset.mem_image.mp hmove
    exact packedShift_boundary_le hfirst hsecond digits)
  simpa [← Nat.mul_assoc] using hout

theorem isoperimetry_pow {vertices generators : Finset Heisenberg} {first second : Heisenberg}
    (hfirst : first ∈ generators) (hsecond : second ∈ generators)
    (hfirstY : yCoord first.left = 0) (hsecondX : xCoord second = 0)
    (hx : xCoord first ≠ 0) (hy : yCoord second.left ≠ 0) (hne : vertices.Nonempty) :
    (vertices.card : ℝ) ^ (3 / 4 : ℝ) ≤ 48 * (boundarySize generators vertices : ℝ) := by
  let mass : ℝ := vertices.card
  let root : ℝ := mass ^ (1 / 4 : ℝ)
  have hmass : 1 ≤ mass := by
    change (1 : ℝ) ≤ (vertices.card : ℝ)
    exact_mod_cast (show 1 ≤ vertices.card from hne.card_pos)
  have hmassPos : 0 < mass := lt_of_lt_of_le zero_lt_one hmass
  have hroot : 1 ≤ root := Real.one_le_rpow hmass (by norm_num)
  have hrootPos : 0 < root := lt_of_lt_of_le zero_lt_one hroot
  have hfour : root ^ (4 : ℕ) = mass := by
    dsimp only [root]
    rw [← Real.rpow_mul_natCast hmassPos.le]
    norm_num
  let scale := ⌈2 * root⌉₊
  have hscaleLo : 2 * root ≤ (scale : ℝ) := Nat.le_ceil _
  have hscaleHi : (scale : ℝ) ≤ 3 * root := by
    have := Nat.ceil_lt_add_one (a := 2 * root) (by positivity)
    change (scale : ℝ) < 2 * root + 1 at this
    linarith
  have hscaleR : 0 < (scale : ℝ) := by linarith
  have hscale : 0 < scale := by exact_mod_cast hscaleR
  have hfit : 2 * vertices.card ≤ scale ^ 4 := by
    have hfitR : 2 * mass ≤ (scale : ℝ) ^ (4 : ℕ) := calc
      _ ≤ (2 * root) ^ (4 : ℕ) := by rw [mul_pow, hfour]; norm_num; linarith
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hscaleLo _
    change 2 * (vertices.card : ℝ) ≤ (scale : ℝ) ^ (4 : ℕ) at hfitR
    exact_mod_cast hfitR
  have hiso := scale_isoperimetry hfirst hsecond hfirstY hsecondX hx hy hscale hfit
  have hisoR : mass ≤ 16 * (scale : ℝ) * (boundarySize generators vertices : ℝ) := by
    change (vertices.card : ℝ) ≤ _
    exact_mod_cast hiso
  have hpow : root * mass ^ (3 / 4 : ℝ) = mass := by
    dsimp only [root]
    rw [← Real.rpow_add hmassPos]
    norm_num
  apply le_of_mul_le_mul_left (a := root) _ hrootPos
  change root * mass ^ (3 / 4 : ℝ) ≤ root * (48 * (boundarySize generators vertices : ℝ))
  rw [hpow]
  have hp := mul_le_mul_of_nonneg_right hscaleHi (show (0 : ℝ) ≤ boundarySize generators vertices by positivity)
  exact hisoR.trans (by nlinarith only [hp])

def stepRadius (generators : Finset Heisenberg) : ℕ :=
  1 + generators.sup fun step => max (xCoord step).natAbs (max (yCoord step.left).natAbs (zCoord step.left).natAbs)

theorem stepRadius_pos (generators : Finset Heisenberg) : 0 < stepRadius generators := by unfold stepRadius; omega

theorem coord_le_stepRadius {generators : Finset Heisenberg} {step : Heisenberg} (hstep : step ∈ generators) :
    |xCoord step| ≤ (stepRadius generators : ℤ) ∧
    |yCoord step.left| ≤ (stepRadius generators : ℤ) ∧
    |zCoord step.left| ≤ (stepRadius generators : ℤ) := by
  have hs : max (xCoord step).natAbs (max (yCoord step.left).natAbs (zCoord step.left).natAbs) ≤ stepRadius generators :=
    (Finset.le_sup (f := fun move => max (xCoord move).natAbs
      (max (yCoord move.left).natAbs (zCoord move.left).natAbs)) hstep).trans (by unfold stepRadius; omega)
  rcases max_le_iff.mp hs with ⟨hx, hyz⟩
  rcases max_le_iff.mp hyz with ⟨hy, hz⟩
  simpa only [Int.natCast_natAbs] using And.intro
    (show ((xCoord step).natAbs : ℤ) ≤ stepRadius generators from by exact_mod_cast hx)
    (And.intro (show ((yCoord step.left).natAbs : ℤ) ≤ stepRadius generators from by exact_mod_cast hy)
      (show ((zCoord step.left).natAbs : ℤ) ≤ stepRadius generators from by exact_mod_cast hz))

def fromCoords : (ℤ × ℤ) × ℤ ≃ Heisenberg where
  toFun point := ⟨Multiplicative.ofAdd point.1, Multiplicative.ofAdd point.2⟩
  invFun point := (point.left.toAdd, point.right.toAdd)
  left_inv _ := rfl
  right_inv := by rintro ⟨_, _⟩; rfl

noncomputable def coordBox (xbase ybase zbase : ℤ) (xlen ylen zlen : ℕ) : Finset Heisenberg :=
  (((Finset.Ico ybase (ybase + ylen)) ×ˢ (Finset.Ico zbase (zbase + zlen))) ×ˢ
    (Finset.Ico xbase (xbase + xlen))).map fromCoords.toEmbedding

theorem mem_coordBox {xbase ybase zbase : ℤ} {xlen ylen zlen : ℕ} {point : Heisenberg} :
    point ∈ coordBox xbase ybase zbase xlen ylen zlen ↔
      (xbase ≤ xCoord point ∧ xCoord point < xbase + xlen) ∧
      (ybase ≤ yCoord point.left ∧ yCoord point.left < ybase + ylen) ∧
      (zbase ≤ zCoord point.left ∧ zCoord point.left < zbase + zlen) := by
  rw [coordBox, Finset.mem_map_equiv]
  simp only [Finset.mem_product, Finset.mem_Ico]
  change ((ybase ≤ yCoord point.left ∧ yCoord point.left < ybase + ylen) ∧
      (zbase ≤ zCoord point.left ∧ zCoord point.left < zbase + zlen)) ∧
      (xbase ≤ xCoord point ∧ xCoord point < xbase + xlen) ↔ _
  tauto

theorem card_coordBox (xbase ybase zbase : ℤ) (xlen ylen zlen : ℕ) :
    (coordBox xbase ybase zbase xlen ylen zlen).card = xlen * ylen * zlen := by
  simp only [coordBox, Finset.card_map, Finset.card_product, Int.card_Ico]
  simp [mul_comm, mul_left_comm]

noncomputable def cubicBox (scale : ℕ) : Finset Heisenberg := coordBox 0 0 0 scale scale (scale ^ 2)

theorem card_cubicBox (scale : ℕ) : (cubicBox scale).card = scale ^ 4 := by
  rw [cubicBox, card_coordBox]; ring

theorem cubicBox_boundary {generators : Finset Heisenberg} {scale : ℕ}
    (hscale : 2 * stepRadius generators ≤ scale) :
    (boundarySize generators (cubicBox scale) : ℝ) ≤
      8 * (generators.card : ℝ) * (stepRadius generators : ℝ) * (scale : ℝ) ^ 3 := by
  let radius := stepRadius generators
  let inner := scale - 2 * radius
  let core := coordBox radius radius ((radius : ℤ) * scale) inner inner (inner ^ 2)
  have hri : (inner : ℤ) = scale - 2 * (radius : ℤ) := by
    unfold inner
    push_cast [Nat.cast_sub (show 2 * radius ≤ scale from hscale)]
    rfl
  have hscaleI : 2 * (radius : ℤ) ≤ scale := by exact_mod_cast hscale
  have htop : (radius : ℤ) * scale + (inner : ℤ) ^ 2 + (radius : ℤ) * scale ≤ (scale : ℤ) ^ 2 := by
    rw [hri]
    nlinarith only [mul_nonneg (show (0 : ℤ) ≤ radius by positivity) (sub_nonneg.mpr hscaleI)]
  have hcore (point : Heisenberg) (hp : point ∈ core) : point ∈ cubicBox scale := by
    rcases mem_coordBox.mp hp with ⟨⟨hxl, hxu⟩, ⟨hyl, hyu⟩, ⟨hzl, hzu⟩⟩
    apply mem_coordBox.mpr
    push_cast at hzu ⊢
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨?_, ?_⟩⟩
    · exact (mul_nonneg (by positivity) (by positivity)).trans hzl
    · nlinarith only [hzu, htop, (show (0 : ℤ) ≤ (radius : ℤ) * scale by positivity)]
  have hcoreStep (step : Heisenberg) (hstep : step ∈ generators) (point : Heisenberg) (hp : point ∈ core) :
      point * step ∈ cubicBox scale := by
    rcases mem_coordBox.mp hp with ⟨⟨hxl, hxu⟩, ⟨hyl, hyu⟩, ⟨hzl, hzu⟩⟩
    rcases coord_le_stepRadius hstep with ⟨hx, hy, hz⟩
    change |xCoord step| ≤ (radius : ℤ) at hx
    change |yCoord step.left| ≤ (radius : ℤ) at hy
    change |zCoord step.left| ≤ (radius : ℤ) at hz
    have hx0 : 0 ≤ xCoord point := by omega
    have hx1 : xCoord point ≤ (scale : ℤ) - 1 := by omega
    have hdz : |zCoord step.left + xCoord point * yCoord step.left| ≤ (radius : ℤ) * scale := calc
      _ ≤ |zCoord step.left| + |xCoord point * yCoord step.left| := abs_add_le _ _
      _ ≤ (radius : ℤ) + ((scale : ℤ) - 1) * radius := by
        rw [abs_mul, abs_of_nonneg hx0]
        exact add_le_add hz (mul_le_mul hx1 hy (abs_nonneg _) (hx0.trans hx1))
      _ = _ := by ring
    obtain ⟨hxlo, hxhi⟩ := abs_le.mp hx
    obtain ⟨hylo, hyhi⟩ := abs_le.mp hy
    obtain ⟨hzlo, hzhi⟩ := abs_le.mp hdz
    apply mem_coordBox.mpr
    push_cast at hzu ⊢
    rw [xCoord_mul, yCoord_mul, zCoord_mul, add_assoc]
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, ?_⟩⟩
    linarith only [hzu, htop, hzhi]
  have hcoreCard : core.card = inner ^ 4 := by rw [card_coordBox]; ring
  have hpointwise (step : Heisenberg) (hstep : step ∈ generators) :
      (dirBoundary (rightStep step) (cubicBox scale) : ℝ) ≤
        8 * (radius : ℝ) * (scale : ℝ) ^ 3 := by
    have hdis : Disjoint (outSet (rightStep step) (cubicBox scale)) core := by
      apply Finset.disjoint_left.mpr
      intro point hout hc
      exact (Finset.mem_filter.mp hout).2 (hcoreStep step hstep point hc)
    have hsub : outSet (rightStep step) (cubicBox scale) ∪ core ⊆ cubicBox scale :=
      Finset.union_subset (Finset.filter_subset _ _) hcore
    have hcards := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdis, hcoreCard, card_cubicBox] at hcards
    have hcardsR : (dirBoundary (rightStep step) (cubicBox scale) : ℝ) + (inner : ℝ) ^ 4 ≤ (scale : ℝ) ^ 4 := by
      unfold dirBoundary
      exact_mod_cast hcards
    have hinner : (inner : ℝ) ≤ scale := by exact_mod_cast Nat.sub_le scale (2 * radius)
    have hdiff : (scale : ℝ) - inner = 2 * (radius : ℝ) := by exact_mod_cast (show (scale : ℤ) - inner = 2 * (radius : ℤ) by omega)
    have hpow2 : (inner : ℝ)^2 ≤ (scale : ℝ)^2 := pow_le_pow_left₀ (by positivity) hinner _
    have hu : (scale : ℝ)^2 - (inner : ℝ)^2 ≤ 4 * (radius : ℝ) * scale := by
      rw [← show ((scale : ℝ) + inner) * ((scale : ℝ) - inner) = (scale : ℝ)^2 - (inner : ℝ)^2 by ring, hdiff]
      nlinarith only [mul_le_mul_of_nonneg_left hinner (show (0 : ℝ) ≤ radius by positivity)]
    have hh := mul_le_mul hu (show (scale : ℝ)^2 + (inner : ℝ)^2 ≤ 2 * (scale : ℝ)^2 by linarith)
      (show (0 : ℝ) ≤ (scale : ℝ)^2 + (inner : ℝ)^2 by positivity)
      (show (0 : ℝ) ≤ 4 * (radius : ℝ) * scale by positivity)
    nlinarith only [hcardsR, hh]
  rw [boundarySize_eq_sum, Nat.cast_sum]
  calc
    _ ≤ ∑ _step ∈ generators, 8 * (radius : ℝ) * (scale : ℝ)^3 := Finset.sum_le_sum hpointwise
    _ = _ := by simp; ring

theorem optimal_volume_bound (generators : Finset Heisenberg) :
    ∃ bound : ℝ, 0 < bound ∧ ∀ (vertices : Finset Heisenberg) (ratio : ℝ),
      0 < ratio → ratio < 1 → Optimal generators ratio vertices →
      (vertices.card : ℝ) ≤ (bound / ratio) ^ (4 : ℕ) := by
  let radius := stepRadius generators
  let coeff : ℝ := 8 * generators.card * radius + 2 * radius + 1
  have hcoeff : 0 < coeff := by positivity
  refine ⟨coeff + 1, by positivity, ?_⟩
  intro vertices ratio hpos hsmall hopt
  let scale := ⌈coeff / ratio⌉₊
  have hle : coeff / ratio ≤ (scale : ℝ) := Nat.le_ceil _
  have hle' : coeff ≤ (scale : ℝ) * ratio := (div_le_iff₀ hpos).1 hle
  have hscalePos : 0 < (scale : ℝ) := (div_pos hcoeff hpos).trans_le hle
  have hscalePosN : 0 < scale := by exact_mod_cast hscalePos
  have hscale : 2 * radius ≤ scale := by
    have htmp := mul_le_mul_of_nonneg_left hsmall.le hscalePos.le
    have h := show 0 ≤ (8 * generators.card * radius : ℝ) by positivity
    have hcast : 2 * (radius : ℝ) ≤ scale := by dsimp only [coeff] at hle'; linarith
    exact_mod_cast hcast
  have hcard := card_cubicBox scale
  have hadm : Admissible generators ratio (cubicBox scale) := by
    refine ⟨Finset.card_pos.mp (by rw [hcard]; positivity), ?_⟩
    have hc : (8 * generators.card * radius : ℝ) ≤ ratio * (scale : ℝ) := by
      dsimp only [coeff] at hle'
      nlinarith only [hle', show 0 ≤ (radius : ℝ) by positivity]
    have hmul := mul_le_mul_of_nonneg_right hc (show 0 ≤ (scale : ℝ)^3 by positivity)
    rw [hcard, Nat.cast_pow]
    exact (cubicBox_boundary hscale).trans (by nlinarith only [hmul])
  have hvol : (vertices.card : ℝ) ≤ (scale : ℝ) ^ (4 : ℕ) := by
    exact_mod_cast (show vertices.card ≤ scale ^ 4 from hcard ▸ hopt.2 _ hadm)
  have hceil : (scale : ℝ) < coeff / ratio + 1 := Nat.ceil_lt_add_one (by positivity)
  have hupper : (scale : ℝ) ≤ (coeff + 1) / ratio := by
    apply (le_div_iff₀ hpos).2
    have hmul := mul_lt_mul_of_pos_right hceil hpos
    rw [add_mul, div_mul_cancel₀ _ hpos.ne', one_mul] at hmul
    linarith
  exact hvol.trans (pow_le_pow_left₀ hscalePos.le hupper _)

section Partition

variable {α : Type*} [DecidableEq α]

def crossSet (shift : Equiv.Perm α) (first second : Finset α) : Finset α :=
  first.filter fun point => shift point ∈ second

theorem dirBoundary_cut_identity (shift : Equiv.Perm α) (vertices : Finset α)
    (keep : α → Prop) [DecidablePred keep] :
    let first := vertices.filter keep
    let second := vertices.filter (fun point => ¬keep point)
    dirBoundary shift first + dirBoundary shift second = dirBoundary shift vertices +
      (crossSet shift first second).card + (crossSet shift second first).card := by
  have out_split (pred : α → Prop) [DecidablePred pred] :
      outSet shift (vertices.filter pred) = ((outSet shift vertices).filter pred) ∪
        crossSet shift (vertices.filter pred) (vertices.filter (fun point => ¬pred point)) := by
    ext point
    simp only [outSet, crossSet, Finset.mem_filter, Finset.mem_union]
    tauto
  have out_disjoint (pred : α → Prop) [DecidablePred pred] :
      Disjoint ((outSet shift vertices).filter pred)
        (crossSet shift (vertices.filter pred) (vertices.filter (fun point => ¬pred point))) := by
    apply Finset.disjoint_left.mpr
    simp only [outSet, crossSet, Finset.mem_filter]
    tauto
  dsimp only
  unfold dirBoundary
  rw [out_split keep, Finset.card_union_of_disjoint (out_disjoint keep)]
  rw [out_split (fun point => ¬keep point), Finset.card_union_of_disjoint (out_disjoint (fun point => ¬keep point))]
  have hdouble : (vertices.filter fun point => ¬¬keep point) = vertices.filter keep := by
    ext point; simp
  rw [hdouble]
  have hs := Finset.card_filter_add_card_filter_not (s := outSet shift vertices) keep
  omega

theorem crossSet_card_le_of_mapsTo {shift : Equiv.Perm α} {first second ring : Finset α}
    (hmaps : ∀ point ∈ first, shift point ∈ second → shift point ∈ ring) :
    (crossSet shift first second).card ≤ ring.card := by
  exact Finset.card_le_card_of_injOn shift (fun point hp =>
    hmaps point (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2) shift.injective.injOn

end Partition

theorem boundary_cut_shell_le (generators vertices shell : Finset Heisenberg)
    (keep : Heisenberg → Prop) [DecidablePred keep]
    (hout : ∀ step ∈ generators, ∀ point ∈ vertices, point * step ∈ vertices →
      keep point → ¬keep (point * step) → point * step ∈ shell)
    (hin : ∀ step ∈ generators, ∀ point ∈ vertices, point * step ∈ vertices →
      ¬keep point → keep (point * step) → point ∈ shell) :
    let first := vertices.filter keep
    let second := vertices.filter (fun point => ¬keep point)
    boundarySize generators first + boundarySize generators second ≤
      boundarySize generators vertices + 2 * generators.card * shell.card := by
  dsimp only
  simp only [boundarySize_eq_sum, ← Finset.sum_add_distrib, show 2 * generators.card * shell.card =
    ∑ _step ∈ generators, 2 * shell.card by simp; ring]
  apply Finset.sum_le_sum
  intro step hstep
  rw [dirBoundary_cut_identity]
  have hco : (crossSet (rightStep step) (vertices.filter keep) (vertices.filter fun point => ¬keep point)).card ≤ shell.card := by
    apply crossSet_card_le_of_mapsTo
    intro point hp hn
    exact hout step hstep point (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hn).1
      (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hn).2
  have hci : (crossSet (rightStep step) (vertices.filter fun point => ¬keep point) (vertices.filter keep)).card ≤ shell.card := by
    apply Finset.card_le_card
    intro point hp
    have ⟨hp, hn⟩ := Finset.mem_filter.mp hp
    exact hin step hstep point (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hn).1
      (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hn).2
  omega

theorem optimal_cut_shell_le {generators vertices : Finset Heisenberg} {ratio : ℝ}
    (hopt : Optimal generators ratio vertices) (keep : Heisenberg → Prop) [DecidablePred keep]
    (shell : Finset Heisenberg)
    (hout : ∀ step ∈ generators, ∀ point ∈ vertices, point * step ∈ vertices →
      keep point → ¬keep (point * step) → point * step ∈ shell)
    (hin : ∀ step ∈ generators, ∀ point ∈ vertices, point * step ∈ vertices →
      ¬keep point → keep (point * step) → point ∈ shell) :
    (boundarySize generators (vertices.filter keep) : ℝ) ≤
      ratio * ((vertices.filter keep).card : ℝ) + 2 * (generators.card : ℝ) * (shell.card : ℝ) := by
  let first := vertices.filter keep
  let second := vertices.filter (fun point => ¬keep point)
  have hextra : 0 ≤ (2 : ℝ) * generators.card * shell.card := by positivity
  rcases first.eq_empty_or_nonempty with hfirst | hfirst
  · change (boundarySize generators first : ℝ) ≤ ratio * (first.card : ℝ) + _
    simpa [hfirst, boundarySize] using hextra
  · obtain ⟨point, hp⟩ := hfirst
    rcases second.eq_empty_or_nonempty with hsecond | hsecond
    · have heq : first = vertices := by
        apply Finset.Subset.antisymm (Finset.filter_subset _ _)
        intro other ho
        refine Finset.mem_filter.mpr ⟨ho, ?_⟩
        by_contra hn
        have : other ∈ second := Finset.mem_filter.mpr ⟨ho, hn⟩
        simp [hsecond] at this
      change (boundarySize generators first : ℝ) ≤ ratio * (first.card : ℝ) + _
      rw [heq]
      linarith only [hopt.1.2, hextra]
    · have hproper : second ⊂ vertices := by
        apply (Finset.filter_subset _ _).ssubset_of_ne
        intro heq
        have hm : point ∈ second := by
          change point ∈ vertices.filter (fun point => ¬keep point)
          rw [heq]
          exact (Finset.mem_filter.mp hp).1
        exact (Finset.mem_filter.mp hm).2 (Finset.mem_filter.mp hp).2
      have hbest := optimal_cut_bound hopt hproper hsecond
      have hcard : (first.card : ℝ) + (second.card : ℝ) = vertices.card := by
        exact_mod_cast Finset.card_filter_add_card_filter_not (s := vertices) keep
      have hn := boundary_cut_shell_le generators vertices shell keep hout hin
      have hb : (boundarySize generators first : ℝ) + boundarySize generators second ≤
        boundarySize generators vertices + 2 * (generators.card : ℝ) * shell.card := by exact_mod_cast hn
      have hcard' : (vertices.card : ℝ) - second.card = first.card := by linarith
      rw [hcard'] at hbest
      linarith only [hbest, hb]

def ySlab (vertices : Finset Heisenberg) (center width : ℤ) : Finset Heisenberg :=
  vertices.filter fun point => |yCoord point.left - center| ≤ width

theorem slab_boundary_le {generators vertices : Finset Heisenberg} {ratio : ℝ}
    (hopt : Optimal generators ratio vertices) (center : ℤ) (index : ℕ) :
    let radius : ℤ := stepRadius generators
    let first := ySlab vertices center (radius * index)
    let next := ySlab vertices center (radius * (index + 1))
    (boundarySize generators first : ℝ) ≤ ratio * (first.card : ℝ) +
      2 * (generators.card : ℝ) * ((next.card : ℝ) - first.card) := by
  dsimp only
  let radius : ℤ := stepRadius generators
  let keep (point : Heisenberg) : Prop := |yCoord point.left - center| ≤ radius * index
  let _ : DecidablePred keep := fun _point => inferInstanceAs (Decidable (_ ≤ _))
  let first := vertices.filter keep
  let next := ySlab vertices center (radius * (index + 1))
  let shell := next.filter fun point => ¬keep point
  have hbound (step : Heisenberg) (hstep : step ∈ generators) (point : Heisenberg) :
      |yCoord (point * step).left - yCoord point.left| ≤ radius := by
    rw [yCoord_mul, add_sub_cancel_left]
    exact (coord_le_stepRadius hstep).2.1
  have hm (point other : Heisenberg) (hnear : |yCoord other.left - yCoord point.left| ≤ radius)
      (hp : keep point) : |yCoord other.left - center| ≤ radius * (index + 1) := by
    change |yCoord point.left - center| ≤ radius * index at hp
    calc
      _ = |(yCoord other.left - yCoord point.left) + (yCoord point.left - center)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ radius + radius * index := add_le_add hnear hp
      _ = _ := by ring
  have hopt' := optimal_cut_shell_le hopt keep shell (by
    intro step hstep point _ hn hkeep hcut
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hn, hm point _ (hbound step hstep point) hkeep⟩, hcut⟩) (by
    intro step hstep point hp _ hcut hkeep
    have hnear := hbound step hstep point
    rw [abs_sub_comm] at hnear
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp, hm (point * step) _ hnear hkeep⟩, hcut⟩)
  have hfirst : next.filter keep = first := by
    ext point
    simp only [next, ySlab, first, Finset.mem_filter, keep]
    have hrad : 0 ≤ radius := by positivity
    constructor
    · tauto
    · rintro ⟨hp, hk⟩
      exact ⟨⟨hp, hk.trans (by linarith)⟩, hk⟩
  have hcard := Finset.card_filter_add_card_filter_not (s := next) keep
  rw [hfirst] at hcard
  have hcardR : (first.card : ℝ) + (shell.card : ℝ) = next.card := by exact_mod_cast hcard
  have hdiff : (shell.card : ℝ) = (next.card : ℝ) - first.card := by linarith
  rw [hdiff] at hopt'
  exact hopt'

def densityConstant (generators : Finset Heisenberg) : ℝ := 3000 * (generators.card + 1 : ℝ)

theorem slab_volume_lower {generators vertices : Finset Heisenberg} {ratio : ℝ}
    (hopt : Optimal generators ratio vertices) (hpos : 0 < ratio) (hsmall : ratio < 1)
    (hiso : ∀ piece : Finset Heisenberg, piece.Nonempty →
      (piece.card : ℝ) ^ (3 / 4 : ℝ) ≤ 48 * (boundarySize generators piece : ℝ))
    (point : Heisenberg) (hpoint : point ∈ vertices) (index : ℕ) (hindex : (index : ℝ) * ratio ≤ 1) :
    (((index : ℝ) + 1) / densityConstant generators) ^ (4 : ℕ) ≤
      ((ySlab vertices (yCoord point.left) ((stepRadius generators : ℤ) * index)).card : ℝ) := by
  let constant := densityConstant generators
  have hconstant : 3000 ≤ constant := by unfold constant densityConstant; linarith [show (0 : ℝ) ≤ generators.card by positivity]
  have hcpos : 0 < constant := by linarith
  let slab (idx : ℕ) := ySlab vertices (yCoord point.left) ((stepRadius generators : ℤ) * idx)
  have hne (idx : ℕ) : (slab idx).Nonempty :=
    ⟨point, Finset.mem_filter.mpr ⟨hpoint, by rw [sub_self, abs_zero]; positivity⟩⟩
  change (((index : ℝ) + 1) / constant) ^ (4 : ℕ) ≤ ((slab index).card : ℝ)
  induction index with
  | zero =>
    have hc : (1 : ℝ) / constant ≤ 1 := (div_le_iff₀ hcpos).2 (by linarith)
    have hcard : (1 : ℝ) ≤ (slab 0).card := by exact_mod_cast (show 1 ≤ (slab 0).card from (hne 0).card_pos)
    simpa using (pow_le_pow_left₀ (by positivity) hc 4).trans (by simpa using hcard)
  | succ index ih =>
    have hind : (index : ℝ) * ratio ≤ 1 := by
      rw [Nat.cast_succ, add_mul, one_mul] at hindex
      linarith
    have hprev := ih hind
    let near : ℝ := ((index : ℝ) + 1) / constant
    let far : ℝ := ((index : ℝ) + 2) / constant
    have hnear : 0 < near := by positivity
    have hfar : 0 < far := by positivity
    change near ^ (4 : ℕ) ≤ ((slab index).card : ℝ) at hprev
    rw [Nat.cast_succ, add_assoc, show (1 : ℝ) + 1 = 2 by norm_num]
    change far ^ (4 : ℕ) ≤ ((slab (index + 1)).card : ℝ)
    by_contra! hfail
    let mass : ℝ := (slab index).card
    let root : ℝ := mass ^ (1 / 4 : ℝ)
    have hmass : 0 < mass := by
      change (0 : ℝ) < ((slab index).card : ℝ)
      exact_mod_cast (hne index).card_pos
    have hroot : 0 < root := Real.rpow_pos_of_pos hmass _
    have hfour : root ^ (4 : ℕ) = mass := by dsimp only [root]; rw [← Real.rpow_mul_natCast hmass.le]; norm_num
    have hthree : root ^ (3 : ℕ) = mass ^ (3 / 4 : ℝ) := by
      dsimp only [root]; rw [← Real.rpow_mul_natCast hmass.le]; congr 1; norm_num
    have hslabSub : slab index ⊆ slab (index + 1) := by
      intro vertex hv
      obtain ⟨hv, hdist⟩ := Finset.mem_filter.mp hv
      refine Finset.mem_filter.mpr ⟨hv, hdist.trans ?_⟩
      push_cast
      exact mul_le_mul_of_nonneg_left (by omega) (by positivity)
    have hmassLe : mass ≤ ((slab (index + 1)).card : ℝ) := by
      change ((slab index).card : ℝ) ≤ ((slab (index + 1)).card : ℝ)
      exact_mod_cast Finset.card_le_card hslabSub
    have hnearLe : near ≤ root := by
      by_contra! hlt
      have := pow_lt_pow_left₀ hlt hroot.le (by decide : (4 : ℕ) ≠ 0)
      rw [hfour] at this
      exact (not_lt_of_ge hprev) this
    have hrootLe : root ≤ far := by
      by_contra! hlt
      have := pow_lt_pow_left₀ hlt hfar.le (by decide : (4 : ℕ) ≠ 0)
      rw [hfour] at this
      linarith
    have hratioFar : 96 * ratio * far ≤ 1 := by
      dsimp only [far]
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hcpos).2
      rw [Nat.cast_succ, add_mul, one_mul] at hindex
      nlinarith only [hindex, hsmall, hconstant]
    have hmassCost : 96 * ratio * mass ≤ root ^ (3 : ℕ) := by
      have hratioRoot := (mul_le_mul_of_nonneg_left hrootLe (show 0 ≤ 96 * ratio by positivity)).trans hratioFar
      have hm := mul_le_mul_of_nonneg_right hratioRoot (show 0 ≤ root ^ (3 : ℕ) by positivity)
      rw [← hfour]
      nlinarith only [hm]
    have hboundary := slab_boundary_le hopt (yCoord point.left) index
    change (boundarySize generators (slab index) : ℝ) ≤ ratio * mass +
      2 * (generators.card : ℝ) * (((slab (index + 1)).card : ℝ) - mass) at hboundary
    have hcurrent := hiso (slab index) (hne index)
    change mass ^ (3 / 4 : ℝ) ≤ 48 * (boundarySize generators (slab index) : ℝ) at hcurrent
    rw [← hthree] at hcurrent
    have hgrow : near ^ (3 : ℕ) ≤ 192 * (generators.card : ℝ) * (((slab (index + 1)).card : ℝ) - mass) := by
      have hpow := pow_le_pow_left₀ hnear.le hnearLe 3
      linarith only [hpow, hboundary, hcurrent, hmassCost]
    have hfarDouble : far ≤ 2 * near := by dsimp only [near, far]; rw [← mul_div_assoc]; gcongr; linarith
    have hfarSq : far ^ (2 : ℕ) ≤ (2 * near) ^ (2 : ℕ) := pow_le_pow_left₀ hfar.le hfarDouble 2
    have hdiff : far - near = 1 / constant := by dsimp only [near, far]; rw [← sub_div]; congr 1; ring
    have hdelta : far ^ (4 : ℕ) - near ^ (4 : ℕ) ≤ (15 / constant) * near ^ (3 : ℕ) := by
      rw [show far ^ (4 : ℕ) - near ^ (4 : ℕ) = (far - near) * ((far + near) * (far^2 + near^2)) by ring,
        hdiff, show (15 / constant) * near ^ (3 : ℕ) = (1 / constant) * ((3 * near) * (5 * near^2)) by ring]
      gcongr <;> linarith
    have hfactor : (192 * (generators.card : ℝ)) * (15 / constant) ≤ 1 := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hcpos).2
      dsimp only [constant, densityConstant]
      linarith [show (0 : ℝ) ≤ generators.card by positivity]
    have hmult : 0 ≤ (192 : ℝ) * generators.card := by positivity
    have hmul := mul_le_mul_of_nonneg_left hdelta hmult
    have hf := mul_le_mul_of_nonneg_right hfactor (show 0 ≤ near ^ (3 : ℕ) by positivity)
    have hstrict : ((slab (index + 1)).card : ℝ) - mass < far ^ (4 : ℕ) - near ^ (4 : ℕ) := by linarith
    have hpos' : 0 < (192 : ℝ) * generators.card := by
      have hn : (0 : ℝ) < near ^ (3 : ℕ) := by positivity
      by_contra! hnot
      have hnon := mul_nonpos_of_nonpos_of_nonneg hnot (sub_nonneg.mpr hmassLe)
      linarith only [hgrow, hn, hnon]
    have hbad := mul_lt_mul_of_pos_left hstrict hpos'
    nlinarith only [hgrow, hmul, hf, hbad]

theorem optimal_y_near {generators vertices : Finset Heisenberg} {ratio : ℝ}
    (hopt : Optimal generators ratio vertices) {first last : Heisenberg}
    (hfirst : first ∈ vertices) (hlast : last ∈ vertices)
    {target : ℤ} (hlo : yCoord first.left ≤ target) (hhi : target ≤ yCoord last.left) :
    ∃ point ∈ vertices, target ≤ yCoord point.left ∧ yCoord point.left ≤ target + stepRadius generators := by
  let radius : ℤ := stepRadius generators
  have hr : 0 ≤ radius := by positivity
  rcases hlo.eq_or_lt with heq | hlt
  · exact ⟨first, hfirst, heq.ge, by omega⟩
  by_contra! hgap
  let keep (point : Heisenberg) : Prop := yCoord point.left < target
  let _ : DecidablePred keep := fun _point => inferInstanceAs (Decidable (_ < _))
  have no_cross (step : Heisenberg) (hs : step ∈ generators) (point : Heisenberg)
      (hp : point ∈ vertices) (hn : point * step ∈ vertices) :
      keep point ↔ keep (point * step) := by
    have hstep : |yCoord step.left| ≤ radius := (coord_le_stepRadius hs).2.1
    obtain ⟨hstepLo, hstepHi⟩ := abs_le.mp hstep
    change (yCoord point.left < target ↔ yCoord (point * step).left < target)
    constructor
    · intro hk
      by_contra! hfail
      have hgap' := hgap _ hn hfail
      rw [yCoord_mul] at hgap' hfail
      omega
    · intro hk
      by_contra! hfail
      have hgap' := hgap _ hp hfail
      rw [yCoord_mul] at hk
      omega
  have hbound := optimal_cut_shell_le hopt keep ∅ (by
    intro step hs point hp hn hk hf
    exact (hf ((no_cross step hs point hp hn).1 hk)).elim) (by
    intro step hs point hp hn hk hf
    exact (hk ((no_cross step hs point hp hn).2 hf)).elim)
  have hne : (vertices.filter keep).Nonempty := ⟨first, Finset.mem_filter.mpr ⟨hfirst, hlt⟩⟩
  have hsub : vertices.filter keep ⊂ vertices := by
    apply (Finset.filter_subset _ _).ssubset_of_ne
    intro heq
    have hl : last ∈ vertices.filter keep := by rwa [heq]
    exact (not_lt_of_ge hhi) (Finset.mem_filter.mp hl).2
  exact (not_le_of_gt (Finset.card_lt_card hsub)) (hopt.2 _ ⟨hne, by simpa using hbound⟩)

theorem optimal_y_width {generators : Finset Heisenberg}
    (hiso : ∀ piece : Finset Heisenberg, piece.Nonempty →
      (piece.card : ℝ) ^ (3 / 4 : ℝ) ≤ 48 * (boundarySize generators piece : ℝ)) :
    ∃ bound : ℝ, ∀ (vertices : Finset Heisenberg) (ratio : ℝ),
      0 < ratio → ratio < 1 → Optimal generators ratio vertices →
      ∃ lower upper : ℤ, (∀ point ∈ vertices, lower ≤ yCoord point.left ∧ yCoord point.left ≤ upper) ∧
        ratio * ((upper : ℝ) + 1 - lower) ≤ bound := by
  obtain ⟨vol, hvolPos, hvol⟩ := optimal_volume_bound generators
  let radius : ℤ := stepRadius generators
  let constant := densityConstant generators
  have hconstant : 0 < constant := by unfold constant densityConstant; positivity
  obtain ⟨count, hcount⟩ := exists_nat_gt ((vol * constant) ^ (4 : ℕ))
  refine ⟨(count : ℝ) * (3 * (radius : ℝ) + 1) + 1, ?_⟩
  intro vertices ratio hpos hsmall hopt
  let width := ⌊1 / ratio⌋₊
  have hwidth : (width : ℝ) ≤ 1 / ratio := Nat.floor_le (by positivity)
  have hwidthProd : (width : ℝ) * ratio ≤ 1 := (le_div_iff₀ hpos).1 hwidth
  have hwidthUp : 1 / ratio < (width : ℝ) + 1 := Nat.lt_floor_add_one _
  let stride : ℤ := radius * (2 * width + 1) + 1
  have hr : 0 ≤ radius := by positivity
  have hstride : 0 < stride := by dsimp [stride]; positivity
  obtain ⟨first, hfirst, hlo⟩ := Finset.exists_min_image vertices (fun point => yCoord point.left) hopt.1.1
  obtain ⟨last, hlast, hhi⟩ := Finset.exists_max_image vertices (fun point => yCoord point.left) hopt.1.1
  let lower := yCoord first.left
  let upper := yCoord last.left
  have hshort : upper - lower < stride * count := by
    by_contra! hlong
    let target (idx : Fin count) : ℤ := lower + stride * (idx.val : ℤ)
    have hfind (idx : Fin count) : ∃ center ∈ vertices,
        target idx ≤ yCoord center.left ∧ yCoord center.left ≤ target idx + radius := by
      apply optimal_y_near hopt hfirst hlast
      · dsimp [lower, target]
        exact le_add_of_nonneg_right (by positivity)
      · have hk : (idx.val : ℤ) ≤ count := by exact_mod_cast idx.isLt.le
        dsimp only [target]
        have hm := mul_le_mul_of_nonneg_left hk hstride.le
        change stride * (count : ℤ) ≤ upper - lower at hlong
        linarith
    choose centers hcenters hnear using hfind
    let slabs (idx : Fin count) := ySlab vertices (yCoord (centers idx).left) (radius * width)
    have separated (firstIdx lastIdx : Fin count) (hlt : firstIdx < lastIdx) :
        Disjoint (slabs firstIdx) (slabs lastIdx) := by
      apply Finset.disjoint_left.mpr
      intro point hpointFirst hpointLast
      have hpf := abs_le.mp (Finset.mem_filter.mp hpointFirst).2
      have hpl := abs_le.mp (Finset.mem_filter.mp hpointLast).2
      have hfl : (firstIdx.val : ℤ) + 1 ≤ lastIdx.val := by exact_mod_cast (show firstIdx.val + 1 ≤ lastIdx.val from hlt)
      have hd := mul_le_mul_of_nonneg_left hfl hstride.le
      have hsep : target firstIdx + stride ≤ target lastIdx := by dsimp only [target]; linarith
      have hcloseFirst := (hnear firstIdx).2
      have hcloseLast := (hnear lastIdx).1
      dsimp only [stride] at hsep
      linarith only [hsep, hcloseFirst, hcloseLast, hpf.2, hpl.1]
    have hd : ((Finset.univ : Finset (Fin count)) : Set (Fin count)).PairwiseDisjoint slabs := by
      intro firstIdx _ lastIdx _ hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact separated _ _ hlt
      · exact (separated _ _ hgt).symm
    have hpack : (∑ idx : Fin count, (slabs idx).card) ≤ vertices.card := by
      rw [← Finset.card_biUnion hd]
      apply Finset.card_le_card
      intro point hp
      obtain ⟨idx, _, hp'⟩ := Finset.mem_biUnion.mp hp
      exact (Finset.mem_filter.mp hp').1
    have hpackR : (∑ idx : Fin count, ((slabs idx).card : ℝ)) ≤ vertices.card := by exact_mod_cast hpack
    have hlower : (count : ℝ) * (((width : ℝ) + 1) / constant) ^ (4 : ℕ) ≤
        ∑ idx : Fin count, ((slabs idx).card : ℝ) := by
      have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin count))) (fun idx _ =>
        slab_volume_lower hopt hpos hsmall hiso (centers idx) (hcenters idx) width hwidthProd)
      simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] using h
    have hbase : 1 / (ratio * constant) ≤ ((width : ℝ) + 1) / constant := by
      rw [div_mul_eq_div_div]
      exact div_le_div_of_nonneg_right hwidthUp.le hconstant.le
    have hpow := pow_le_pow_left₀ (show 0 ≤ 1 / (ratio * constant) by positivity) hbase 4
    have hwrong := ((mul_le_mul_of_nonneg_left hpow (show (0 : ℝ) ≤ count by positivity)).trans hlower).trans
      (hpackR.trans (hvol vertices ratio hpos hsmall hopt))
    have hbad := mul_lt_mul_of_pos_right hcount (show 0 < (1 / (ratio * constant)) ^ (4 : ℕ) by positivity)
    have heq : (vol * constant) ^ (4 : ℕ) * (1 / (ratio * constant)) ^ (4 : ℕ) = (vol / ratio) ^ (4 : ℕ) := by
      rw [← mul_pow]
      congr 1
      field_simp [hpos.ne', hconstant.ne']
    rw [heq] at hbad
    exact (not_lt_of_ge hwrong) hbad
  refine ⟨lower, upper, fun point hp => ⟨hlo point hp, hhi point hp⟩, ?_⟩
  have hshortR : (upper : ℝ) - lower < (stride : ℝ) * count := by exact_mod_cast hshort
  have hstrideR : (stride : ℝ) = (radius : ℝ) * (2 * (width : ℝ) + 1) + 1 := by
    dsimp only [stride]
    push_cast
    rfl
  have hmul := mul_lt_mul_of_pos_left hshortR hpos
  have hbounded : ratio * (stride : ℝ) ≤ 3 * (radius : ℝ) + 1 := by
    rw [hstrideR]
    have hwidth' : ratio * (2 * (width : ℝ) + 1) ≤ 3 := by nlinarith only [hwidthProd, hsmall]
    have hm := mul_le_mul_of_nonneg_left hwidth' (show 0 ≤ (radius : ℝ) by exact_mod_cast hr)
    nlinarith only [hm, hsmall]
  have hm := mul_le_mul_of_nonneg_right hbounded (show (0 : ℝ) ≤ count by positivity)
  nlinarith only [hmul, hm, hsmall]

theorem uniform_width_bound : UniformWidthBound := by
  intro generators hsym hgen hpure
  obtain ⟨first, hfirst, hx, hfirstLeft⟩ := exists_positive_horizontal hsym hgen hpure
  obtain ⟨second, hsecond, hsecondX, hy⟩ := exists_positive_normal hsym hgen hpure
  have hfirstY : yCoord first.left = 0 := by rw [hfirstLeft, yCoord_one]
  obtain ⟨bound, hbound⟩ := optimal_y_width (fun piece hp =>
    isoperimetry_pow (vertices := piece) hfirst hsecond hfirstY hsecondX hx.ne' hy.ne' hp)
  refine ⟨bound, ?_⟩
  intro leftSet rightSet ratio hpos hsmall hopt
  obtain ⟨lower, upper, hwidth, hineq⟩ := hbound _ ratio hpos hsmall hopt
  obtain ⟨base, hb⟩ := hopt.1.1
  refine ⟨lower, upper, ?_, hineq⟩
  intro point hp
  exact hwidth (⟨point, base.right⟩ : Heisenberg) (mem_productSet.mpr ⟨hp, (mem_productSet.mp hb).2⟩)

end OMA.Mo218460

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_218460.main) :=
  OMA.Mo218460.not_main_of_width_bound OMA.Mo218460.uniform_width_bound

