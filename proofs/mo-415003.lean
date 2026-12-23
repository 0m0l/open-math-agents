import OMAStatements.S_mo_415003
import Mathlib

open OMA.S_mo_415003 Finset
namespace SignedMatrixCount
open Classical

private theorem signed_ext {n} {x y : Signed n} (hp : x.perm = y.perm)
    (hs : ∀ i, x.sign i = y.sign i) : x = y :=
  (signedEquiv n).injective (Prod.ext hp (funext hs))

private instance signedGroup (n : ℕ) : Group (Signed n) where
  one := ⟨1, fun _ => 1⟩
  mul g h := ⟨g.perm * h.perm, fun i => g.sign i * h.sign (g.perm.symm i)⟩
  inv g := ⟨g.perm.symm, fun i => (g.sign (g.perm i))⁻¹⟩
  one_mul g := signed_ext (one_mul _) (fun _ => one_mul _)
  mul_one g := signed_ext (mul_one _) (fun _ => mul_one _)
  mul_assoc g h k := signed_ext (mul_assoc _ _ _) (fun _ => mul_assoc _ _ _)
  inv_mul_cancel g := signed_ext (inv_mul_cancel _) (fun i => inv_mul_cancel _)

private theorem dir_one {z n} (v : Direction z n) : colDirection (1 : Signed n) v = v := by
  induction v using Quotient.inductionOn with
  | _ x =>
    change direction _ = direction x
    apply congrArg direction
    funext i
    change (1 : ℤˣ) • x i = x i
    exact one_smul _ _

private theorem dir_mul {z n} (g h : Signed n) (v : Direction z n) :
    colDirection (g*h) v = colDirection g (colDirection h v) := by
  induction v using Quotient.inductionOn with
  | _ x =>
    change direction _ = direction _
    apply congrArg direction
    funext i
    exact mul_smul _ _ _

private theorem transform_nonsingular {z n} (A : Square z n) (hA : (intMatrix A).det ≠ 0)
    (r c : Signed n) : (intMatrix (transform r c A)).det ≠ 0 := by
  let P : Matrix (Fin n) (Fin n) ℤ := ((intMatrix A).submatrix id c.perm.symm).submatrix r.perm.symm id
  change (Matrix.of fun i j => (r.sign i : ℤ) * ((c.sign j : ℤ) * P i j)).det ≠ 0
  let Q : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => (c.sign j : ℤ) * P i j
  change (Matrix.of fun i j => (r.sign i : ℤ) * Q i j).det ≠ 0
  rw [Matrix.det_mul_column (fun i => (r.sign i : ℤ)) Q]
  dsimp only [Q]
  rw [
    Matrix.det_mul_row _ P]
  dsimp only [P]
  rw [Matrix.det_permute, Matrix.det_permute']
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => (r.sign i).ne_zero)
    (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => (c.sign i).ne_zero)
      (mul_ne_zero (Units.ne_zero _) (mul_ne_zero (Units.ne_zero _) hA)))

private theorem directions_injective {z n} (A : Square z n) (hA : (intMatrix A).det ≠ 0) :
    Function.Injective (fun i => direction (A i)) := by
  intro i j hij
  by_contra hne
  obtain ⟨u,hu⟩ := Quotient.exact hij
  have row : intMatrix A i = (u : ℤ) • intMatrix A j := by
    funext k
    exact (congrArg (fun v : Row z n => (v k).val) hu).symm
  apply (Matrix.linearIndependent_rows_of_det_ne_zero hA).notMem_span i
  rw [row]
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨j, Ne.symm hne, rfl⟩

open Classical in
private noncomputable def rows {z n} (A : Square z n) : Finset (Direction z n) :=
  univ.image (fun i => direction (A i))

private theorem rep_rows {z n} (s : Finset (Direction z n)) (h : s.card = n) :
    rows (representativeMatrix s h) = s := by
  classical
  let e := s.equivFinOfCardEq h
  have hd (i : Fin n) : direction (representativeMatrix s h i) = ((e.symm i).val) :=
    Quotient.out_eq _
  ext v
  simp only [rows, mem_image, mem_univ, true_and, hd]
  exact ⟨fun ⟨i,hi⟩ => hi ▸ (e.symm i).property,
    fun hv => ⟨e ⟨v,hv⟩, congrArg Subtype.val (e.symm_apply_apply _)⟩⟩

private theorem rep_injective {z n} (s : Finset (Direction z n)) (h : s.card = n) :
    Function.Injective (fun i => direction (representativeMatrix s h i)) := by
  let e := s.equivFinOfCardEq h
  have hd (i : Fin n) : direction (representativeMatrix s h i) = ((e.symm i).val) :=
    Quotient.out_eq _
  intro i j hij
  change direction (representativeMatrix s h i) = direction (representativeMatrix s h j) at hij
  exact e.symm.injective (Subtype.ext ((hd i).symm.trans (hij.trans (hd j))))

private theorem rows_transform {z n} (A : Square z n) (r c : Signed n) :
    rows (transform r c A) = (rows A).image (colDirection c) := by
  classical
  have hd (i : Fin n) : direction (transform r c A i) =
      colDirection c (direction (A (r.perm.symm i))) :=
    Quotient.sound ⟨r.sign i, rfl⟩
  ext v
  simp only [rows, image_image, mem_image, mem_univ, true_and, Function.comp_apply, hd]
  exact ⟨fun ⟨i,hi⟩ => ⟨_,hi⟩, fun ⟨i,hi⟩ => ⟨r.perm i, by simpa using hi⟩⟩

/-- If the transformed set of directions agrees, recover a signed permutation
of the rows by matching each target row to its unique direction. -/
private theorem match_rows {z n} (A B : Square z n) (c : Signed n)
    (hinj : Function.Injective (fun i => direction (B i)))
    (heq : (rows A).image (colDirection c) = rows B) :
    ∃ r, transform r c A = B := by
  classical
  have source (i : Fin n) : ∃ j, direction (B i) = direction (col c (A j)) := by
    have hm : direction (B i) ∈ rows B := mem_image_of_mem _ (mem_univ i)
    rw [← heq] at hm
    simp only [rows, image_image, mem_image, mem_univ, true_and, Function.comp_apply] at hm
    obtain ⟨j,hj⟩ := hm
    exact ⟨j,hj.symm⟩
  choose a ha using source
  have inj : Function.Injective a := by
    intro i j hij
    apply hinj
    change direction (B i) = direction (B j)
    rw [ha i, ha j, hij]
  let e := Equiv.ofBijective a ((Finite.injective_iff_bijective).mp inj)
  have signs (i : Fin n) : ∃ u : ℤˣ, ∀ j, u • (col c (A (a i)) j) = B i j := by
    obtain ⟨u,hu⟩ := Quotient.exact (ha i)
    exact ⟨u,fun j => congrFun hu j⟩
  choose u hu using signs
  exact ⟨⟨e.symm,u⟩, Matrix.ext fun i j => hu i j⟩

private theorem valid_basis {z n} (A : Square z n) (hA : (intMatrix A).det ≠ 0) :
    basisTest (rows A) := by
  classical
  have h : (rows A).card = n := by
    simp [rows, card_image_of_injective _ (directions_injective A hA)]
  refine ⟨h,?_⟩
  have hmatch : (rows A).image (colDirection (1 : Signed n)) =
      rows (representativeMatrix (rows A) h) := by rw [rep_rows, show (colDirection (1 : Signed n) : Direction z n → _) = id from funext dir_one, image_id]
  obtain ⟨r,hr⟩ := match_rows A _ 1 (rep_injective _ _) hmatch
  exact hr ▸ transform_nonsingular A hA r 1

private abbrev Bases (z : Bool) (n : ℕ) := {s : Finset (Direction z n) // basisTest s}

private theorem image_basis {z n} (g : Signed n) (s : Bases z n) :
    basisTest (s.val.image (colDirection g)) := by
  obtain ⟨h,hn⟩ := s.property
  have hv := valid_basis _ (transform_nonsingular _ hn (1 : Signed n) g)
  rwa [rows_transform, rep_rows] at hv

private noncomputable instance baseAction {z n} : MulAction (Signed n) (Bases z n) where
  smul g s := ⟨s.val.image (colDirection g), image_basis g s⟩
  one_smul s := Subtype.ext (by
    change s.val.image (colDirection (1 : Signed n)) = s.val
    rw [show (colDirection (1 : Signed n) : Direction z n → _) = id from funext dir_one, image_id])
  mul_smul g h s := Subtype.ext (by
    change s.val.image (colDirection (g*h)) = (s.val.image (colDirection h)).image (colDirection g)
    rw [image_image]
    exact congrArg (fun f => s.val.image f) (funext (dir_mul g h)))

private abbrev Orbits (z : Bool) (n : ℕ) := MulAction.orbitRel.Quotient (Signed n) (Bases z n)

private noncomputable def classEquiv (z : Bool) (n : ℕ) : Classes z n ≃ Orbits z n := by
  classical
  let b (A : Valid z n) : Bases z n := ⟨rows A.val,valid_basis _ A.property⟩
  let f : Classes z n → Orbits z n := Quot.lift (fun A => ⟦b A⟧) (by
    intro A B hab
    obtain ⟨r,c,h⟩ := hab
    apply Quotient.sound
    refine ⟨c⁻¹, ?_⟩
    apply (inv_smul_eq_iff).mpr
    apply Subtype.ext
    change rows B.val = (rows A.val).image (colDirection c)
    rw [← h, rows_transform])
  apply Equiv.ofBijective f
  constructor
  · intro A B
    induction A using Quot.inductionOn with
    | _ A =>
      induction B using Quot.inductionOn with
      | _ B =>
        intro h
        change (⟦b A⟧ : Orbits z n) = ⟦b B⟧ at h
        obtain ⟨c,hc⟩ := Quotient.exact h
        have heq : (rows B.val).image (colDirection c) = rows A.val :=
          congrArg Subtype.val hc
        obtain ⟨r,hr⟩ := match_rows B.val A.val c (directions_injective _ A.property) heq
        exact (Quot.sound ⟨r,c,hr⟩).symm
  · intro y
    induction y using Quotient.inductionOn with
    | _ s =>
      obtain ⟨h,hn⟩ := s.property
      let A : Valid z n := ⟨representativeMatrix s.val h,hn⟩
      refine ⟨Quot.mk _ A, congrArg Quotient.mk'' (show b A = s from ?_)⟩
      exact Subtype.ext (rep_rows _ _)

end SignedMatrixCount

open SignedMatrixCount in
theorem OMA.solution : type_of% @OMA.S_mo_415003.main := by
  classical
  intro n z
  let : Fintype (Bases z n) := Fintype.ofFinite _
  let : Fintype (Orbits z n) := Fintype.ofFinite _
  let (g : Signed n) : Fintype (MulAction.fixedBy (Bases z n) g) := Fintype.ofFinite _
  have fixed (g : Signed n) : fixedBasisCount z g =
      Fintype.card (MulAction.fixedBy (Bases z n) g) := by
    let e : {s : Finset (Direction z n) // basisTest s ∧ s.image (colDirection g) = s} ≃
        MulAction.fixedBy (Bases z n) g :=
      { toFun := fun s => ⟨⟨s.val,s.property.1⟩, Subtype.ext s.property.2⟩
        invFun := fun s => ⟨s.val.val,s.val.property,congrArg Subtype.val s.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (Nat.card_congr e).trans (Nat.card_eq_fintype_card)
  have card : Fintype.card (Signed n) = 2^n * n.factorial := by
    rw [Fintype.card_congr (signedEquiv n)]
    simp [Fintype.card_units_int, Fintype.card_perm, mul_comm]
  rw [Nat.card_congr (classEquiv z n), Nat.card_eq_fintype_card, ← card]
  simp_rw [fixed]
  rw [MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group,
    Nat.mul_div_cancel _ Fintype.card_pos]
