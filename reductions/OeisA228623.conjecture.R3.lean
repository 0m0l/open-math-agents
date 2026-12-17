import FormalConjectures.OEIS.«228623»

/-! The exceptional prime pair `(3, 2n-3)` links six residue classes by three edges.
The isolated class, the two-class component and the three-class path give explicit
factors in neighboring stride-six Toeplitz minors. No invertibility assumption is used. -/

-- uses note #584918

namespace OMA.R_OeisA228623_conjecture_R3

open Matrix

private theorem translate (n row col offset : ℕ) :
    (if (n+(row+offset)-(col+offset)).Prime ∧ (n+(col+offset)-(row+offset)).Prime
      then (1 : ℤ) else 0) = (if (n+row-col).Prime ∧ (n+col-row).Prime then 1 else 0) := by
  simp only [show n+(row+offset)-(col+offset) = n+row-col by omega,
    show n+(col+offset)-(row+offset) = n+col-row by omega]

private theorem one_edge {Left Right : Type*} [Fintype Left] [Fintype Right]
    [DecidableEq Left] [DecidableEq Right] (left : Matrix Left Left ℤ) (right : Matrix Right Right ℤ)
    (first : Left) (last : Right) :
    (fromBlocks left (single first last 1) (single last first 1) right).det = left.det * right.det -
      (left.updateRow first (Pi.single first 1)).det * (right.updateRow last (Pi.single last 1)).det := by
  let bottom := fromBlocks left 0 (single last first 1) right
  let top : Left ⊕ Right := .inl first
  let tip : Left ⊕ Right := .inr last
  let unit : Left ⊕ Right → ℤ := Pi.single tip 1
  have expand : fromBlocks left (single first last 1) (single last first 1) right =
      bottom.updateRow top (bottom top + unit) := by
    ext row col
    rcases row with row | row <;> rcases col with col | col
    all_goals simp [bottom,top,tip,unit,updateRow_apply,single_apply,Pi.single_apply,eq_comm]
    all_goals grind
  let cross := bottom.updateRow top unit
  let arm : Matrix Left Right ℤ := fun row col => if row = first then right last col else 0
  have exchanged : cross.submatrix (Equiv.swap top tip) id = fromBlocks
      (left.updateRow first (Pi.single first 1)) arm 0 (right.updateRow last (Pi.single last 1)) := by
    ext row col
    rcases row with row | row <;> rcases col with col | col
    all_goals first | by_cases hr : row = first | by_cases hr : row = last
    all_goals first | subst row | have hr' := Ne.symm hr
    all_goals simp [*,cross,bottom,top,tip,unit,arm,submatrix_apply,Equiv.swap_apply_def,
      fromBlocks,updateRow_apply,single_apply,Pi.single_apply,eq_comm]
  have exchangeDet := congrArg Matrix.det exchanged
  rw [det_permute,Equiv.Perm.sign_swap (by simp [top,tip]),det_fromBlocks_zero₂₁] at exchangeDet
  rw [expand,det_updateRow_add,updateRow_eq_self]
  change bottom.det + cross.det = _
  simp only [bottom,det_fromBlocks_zero₁₂]
  simp at exchangeDet
  linarith

private theorem mark_edge {Left Right : Type*} [DecidableEq Left] [DecidableEq Right]
    (left : Matrix Left Left ℤ) (right : Matrix Right Right ℤ)
    (first other : Left) (last : Right) (distinct : first ≠ other) :
    (fromBlocks left (single first last 1) (single last first 1) right).updateRow
        (.inl other) (Pi.single (.inl other) 1) =
      fromBlocks (left.updateRow other (Pi.single other 1)) (single first last 1) (single last first 1) right := by
  ext row col
  rcases row with row | row <;> rcases col with col | col
  all_goals simp [updateRow_apply,Pi.single_apply,single_apply,eq_comm]
  all_goals grind

private theorem principal_minor {size : ℕ} (base : Matrix (Fin (size+1)) (Fin (size+1)) ℤ)
    (point : Fin (size+1)) : (base.updateRow point (Pi.single point 1)).det =
      (base.submatrix point.succAbove point.succAbove).det := by
  rw [← adjugate_apply,adjugate_fin_succ_eq_det_submatrix,pow_add,← mul_pow]; simp

private theorem exceptional_entry (n row col : ℕ) (hn : 3 < n) (ho : Odd n) (hthree : n%3 ≠ 0)
    (hr : row < n) (hc : col < n) (hd : row%6 ≠ col%6) (he : (2*n-3).Prime) :
    (if (n+row-col).Prime ∧ (n+col-row).Prime then (1 : ℤ) else 0) =
      if row+(n-3)=col ∨ col+(n-3)=row then 1 else 0 := by
  by_cases endpoint : row+(n-3)=col ∨ col+(n-3)=row
  · rw [if_pos endpoint]
    apply if_pos
    have small : Nat.Prime 3 := by decide
    rcases endpoint with hh | hh
    · simpa [show n+row-col = 3 by omega,show n+col-row = 2*n-3 by omega] using And.intro small he
    · simpa [show n+col-row = 3 by omega,show n+row-col = 2*n-3 by omega] using And.intro he small
  · rw [if_neg endpoint]
    apply if_neg
    rintro ⟨hp,hq⟩
    obtain ⟨half,hh⟩ := ho
    have htwo : row%2 = col%2 := by
      by_contra diff
      have p := (Nat.dvd_prime hp (m := 2)).mp (by omega)
      have q := (Nat.dvd_prime hq (m := 2)).mp (by omega)
      omega
    have p : ¬3 ∣ n+row-col := by
      intro divis; have := (Nat.dvd_prime hp).mp divis; omega
    have q : ¬3 ∣ n+col-row := by
      intro divis; have := (Nat.dvd_prime hq).mp divis; omega
    have nonzero (x : ℕ) (h : ¬3 ∣ x) : (x : ZMod 3) ≠ 0 := by rwa [Ne,ZMod.natCast_eq_zero_iff]
    have p' := nonzero _ p
    have q' := nonzero _ q
    push_cast [Nat.cast_sub (by omega : col ≤ n+row),Nat.cast_sub (by omega : row ≤ n+col)] at p' q'
    have rule : ∀ x u v : ZMod 3, x ≠ 0 → x+u-v ≠ 0 → x+v-u ≠ 0 → u=v := by decide
    have same := rule n row col (nonzero _ (by omega)) p' q'
    exact hd ((Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 2 3)).mp
      ⟨htwo,(ZMod.natCast_eq_natCast_iff _ _ _).mp same⟩)

private theorem parity_factor (half : ℕ) :
    let n := 2*half+1
    let d := fun size : ℕ => (Matrix.of (fun row col : Fin size =>
      if (n+2*row.val-2*col.val).Prime ∧ (n+2*col.val-2*row.val).Prime then (1 : ℤ) else 0)).det
    OeisA228623.a n = d (half+1)*d half := by
  let n := 2*half+1
  let entry := fun row col : ℕ => if (n+row-col).Prime ∧ (n+col-row).Prime then (1 : ℤ) else 0
  let toe := fun size : ℕ => Matrix.of (fun row col : Fin size => entry (2*row.val) (2*col.val))
  let original : Matrix (Fin n) (Fin n) ℤ := fun row col => entry row.val col.val
  let index : Fin (half+1) ⊕ Fin half → Fin n := Sum.elim
    (fun row => ⟨2*row.val,by have := row.isLt; dsimp [n]; omega⟩)
    (fun row => ⟨2*row.val+1,by have := row.isLt; dsimp [n]; omega⟩)
  let layout := Equiv.ofBijective index (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    constructor
    · intro row col equality
      have values := congrArg Fin.val equality
      cases row <;> cases col <;> simp [index,Fin.ext_iff] at values ⊢ <;> omega
    · simp [n]; omega)
  have cross (row col : Fin n) (diff : row.val%2 ≠ col.val%2) : entry row.val col.val = 0 := by
    apply if_neg
    rintro ⟨hp,hq⟩
    have hr := row.isLt; have hc := col.isLt
    dsimp only [n] at *
    have p := (Nat.dvd_prime hp (m := 2)).mp (by omega)
    have q := (Nat.dvd_prime hq (m := 2)).mp (by omega)
    omega
  have rep : original.submatrix layout layout = fromBlocks (toe (half+1)) 0 0 (toe half) := by
    ext row col
    change entry (index row).val (index col).val = _
    rcases row with row | row <;> rcases col with col | col
    · rfl
    · exact cross _ _ (by dsimp [index]; omega)
    · exact cross _ _ (by dsimp [index]; omega)
    · exact translate n (2*row.val) (2*col.val) 1
  change original.det = (toe (half+1)).det*(toe half).det
  rw [← det_submatrix_equiv_self layout original,rep,det_fromBlocks_zero₂₁]

set_option maxHeartbeats 4000000 in
theorem exceptional_factorization (size : ℕ) (wide : Bool) :
    let n := 6*(size+1) + if wide then 5 else 1
    let side := size + if wide then 1 else 0
    let d := fun length : ℕ => (Matrix.of (fun row col : Fin length =>
      if (n+6*row.val-6*col.val).Prime ∧ (n+6*col.val-6*row.val).Prime then (1 : ℤ) else 0)).det
    (2*n-3).Prime → OeisA228623.a n = d (size+1) * (d (side+1)^2-d side^2) *
      (d (size+2)*d (side+1)^2 - 2*d (size+1)*d (side+1)*d side + d size*d side^2) := by
  dsimp only
  intro he
  let n := 6*(size+1) + if wide then 5 else 1
  let side := size + if wide then 1 else 0
  let entry := fun row col : ℕ => if (n+row-col).Prime ∧ (n+col-row).Prime then (1 : ℤ) else 0
  let toe := fun length : ℕ => Matrix.of (fun row col : Fin length => entry (6*row.val) (6*col.val))
  let wing := toe (side+1)
  let middle := toe (size+2)
  let pair := fromBlocks wing (single 0 (Fin.last side) 1) (single (Fin.last side) 0 1) wing
  let inner := fromBlocks middle (single 0 (Fin.last side) 1) (single (Fin.last side) 0 1) wing
  let tip : Fin (size+2) ⊕ Fin (side+1) := .inl (Fin.last (size+1))
  let path := fromBlocks wing (single 0 tip 1) (single tip 0 1) inner
  let band := fromBlocks (toe (size+1)) 0 0 (fromBlocks pair 0 0 path)
  let slots := Fin (size+1) ⊕ ((Fin (side+1) ⊕ Fin (side+1)) ⊕ (Fin (side+1) ⊕ (Fin (size+2) ⊕ Fin (side+1))))
  let position : slots → ℕ := fun
    | .inl idx => 6*idx.val + if wide then 5 else 3
    | .inr (.inl (.inl idx)) => 6*idx.val + 1
    | .inr (.inl (.inr idx)) => 6*idx.val + if wide then 3 else 5
    | .inr (.inr (.inl idx)) => 6*idx.val + if wide then 0 else 2
    | .inr (.inr (.inr (.inl idx))) => 6*idx.val + if wide then 2 else 0
    | .inr (.inr (.inr (.inr idx))) => 6*idx.val + 4
  let index : slots → Fin n := fun slot => ⟨position slot,by
    cases wide <;> rcases slot with idx | ((idx | idx) | (idx | (idx | idx)))
    all_goals have hi := idx.isLt; simp [position,n,side] at hi ⊢ <;> omega⟩
  let layout := Equiv.ofBijective index (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    constructor
    · intro row col equality
      have pixels : position row = position col := congrArg Fin.val equality
      clear equality
      rcases row with row | ((row | row) | (row | (row | row))) <;>
        rcases col with col | ((col | col) | (col | (col | col)))
      all_goals dsimp only [position] at pixels
      all_goals cases wide <;> simp [slots,side,Fin.ext_iff] at pixels ⊢ <;> omega
    · cases wide <;> simp [slots,n,side] <;> omega)
  let original : Matrix (Fin n) (Fin n) ℤ := fun row col => entry row.val col.val
  have cross (row col : ℕ) (hr : row < n) (hc : col < n) (hd : row%6 ≠ col%6) :
      entry row col = if row+(n-3)=col ∨ col+(n-3)=row then 1 else 0 :=
    exceptional_entry n row col (by cases wide <;> simp [n] <;> omega)
      (by cases wide <;> simp [n,Nat.odd_iff] <;> omega)
      (by cases wide <;> simp [n] <;> omega) hr hc hd he
  have rep : original.submatrix layout layout = band := by
    ext row col
    change entry (position row) (position col) = _
    cases wide <;> rcases row with row | ((row | row) | (row | (row | row))) <;>
      rcases col with col | ((col | col) | (col | (col | col)))
    all_goals have hr := row.isLt; have hc := col.isLt
    all_goals dsimp only [band,pair,path,inner,tip,fromBlocks,Matrix.single,Matrix.of_apply,
      Sum.elim_inl,Sum.elim_inr,Matrix.zero_apply,position]
    all_goals simp [side,Fin.ext_iff] at hr hc ⊢
    all_goals first | exact translate n _ _ _ | rfl | skip
    all_goals rw [cross _ _ (by simp [n]; omega) (by simp [n]; omega) (by omega)]
    all_goals simp only [n,side,Bool.false_eq_true,if_false,if_true,Nat.add_zero]
    all_goals split_ifs <;> omega
  have trimFirst (length : ℕ) : ((toe (length+1)).updateRow 0 (Pi.single 0 1)).det = (toe length).det := by
    rw [principal_minor,Fin.succAbove_zero]
    congr 1; ext row col
    simpa [toe,entry,submatrix_apply,Nat.mul_succ] using translate n (6*row.val) (6*col.val) 6
  have trimLast (length : ℕ) : ((toe (length+1)).updateRow (Fin.last length) (Pi.single (Fin.last length) 1)).det =
      (toe length).det := by rw [principal_minor,Fin.succAbove_last]; rfl
  have trimBoth (length : ℕ) : (((toe (length+2)).updateRow (Fin.last (length+1))
      (Pi.single (Fin.last (length+1)) 1)).updateRow 0 (Pi.single 0 1)).det = (toe length).det := by
    rw [principal_minor,Fin.succAbove_zero,← trimLast length]
    congr 1; ext row col
    simp only [submatrix_apply,updateRow_apply,Fin.succ_eq_last_succ,Pi.single_apply]
    split_ifs <;> first | rfl | (simpa [toe,entry,Nat.mul_succ] using translate n (6*row.val) (6*col.val) 6)
  have distinct : (0 : Fin (size+2)) ≠ Fin.last (size+1) := by
    intro equality; have := congrArg Fin.val equality; simp at this
  have bandValue : band.det = (toe (size+1)).det * ((toe (side+1)).det^2-(toe side).det^2) *
    ((toe (size+2)).det*(toe (side+1)).det^2-2*(toe (size+1)).det*(toe (side+1)).det*(toe side).det+
      (toe size).det*(toe side).det^2) := by
    simp only [band,pair,path,inner,tip,wing,middle,det_fromBlocks_zero₂₁,one_edge,mark_edge _ _ _ _ _ distinct,
      trimFirst,trimLast,trimBoth]
    ring
  exact (det_submatrix_equiv_self layout original).symm.trans ((congrArg Matrix.det rep).trans bandValue)

def H1 : Prop := ∀ half : ℕ, let n := 2*half+1
  120 < n → (n%3 = 0 ∨ ¬(2*n-3).Prime) →
  let d := fun size : ℕ => (Matrix.of (fun row col : Fin size =>
    if (n+2*row.val-2*col.val).Prime ∧ (n+2*col.val-2*row.val).Prime then (1 : ℤ) else 0)).det
  d (half+1) ≠ 0 ∧ d half ≠ 0

def H2 : Prop := ∀ (size : ℕ) (wide : Bool),
  let n := 6*(size+1) + if wide then 5 else 1
  let side := size + if wide then 1 else 0
  120 < n → (2*n-3).Prime →
  let d := fun length : ℕ => (Matrix.of (fun row col : Fin length =>
    if (n+6*row.val-6*col.val).Prime ∧ (n+6*col.val-6*row.val).Prime then (1 : ℤ) else 0)).det
  d (size+1) ≠ 0 ∧ d (side+1)^2 ≠ d side^2

def H3 : Prop := ∀ (size : ℕ) (wide : Bool),
  let n := 6*(size+1) + if wide then 5 else 1
  let side := size + if wide then 1 else 0
  120 < n → (2*n-3).Prime →
  let d := fun length : ℕ => (Matrix.of (fun row col : Fin length =>
    if (n+6*row.val-6*col.val).Prime ∧ (n+6*col.val-6*row.val).Prime then (1 : ℤ) else 0)).det
  d (size+2)*d (side+1)^2 - 2*d (size+1)*d (side+1)*d side + d size*d side^2 ≠ 0

theorem main : H1 → H2 → H3 → type_of% @OeisA228623.conjecture := by
  intro regular pairs paths n hn ho
  obtain ⟨half,hh⟩ := ho
  by_cases exceptional : n%3 ≠ 0 ∧ (2*n-3).Prime
  · have dispatch (size : ℕ) (wide : Bool) (hnat : n = 6*(size+1) + if wide then 5 else 1) :
        OeisA228623.a n ≠ 0 := by
      rw [hnat] at hn exceptional ⊢
      rw [exceptional_factorization size wide exceptional.2]
      obtain ⟨solo,pair⟩ := pairs size wide hn exceptional.2
      exact mul_ne_zero (mul_ne_zero solo (sub_ne_zero.mpr pair)) (paths size wide hn exceptional.2)
    have hthird := exceptional.1
    have residues : n%6=1 ∨ n%6=5 := by omega
    rcases residues with one | five
    · apply dispatch (n/6-1) false; simp; omega
    · apply dispatch (n/6-1) true; simp; omega
  · have hreg : n%3=0 ∨ ¬(2*n-3).Prime := by tauto
    have value : n=2*half+1 := by omega
    rw [value] at hn hreg ⊢
    rw [parity_factor]
    exact mul_ne_zero (regular half hn hreg).1 (regular half hn hreg).2

end OMA.R_OeisA228623_conjecture_R3
