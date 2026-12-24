import OMAStatements.S_mo_242174
import Mathlib

-- Problem: mo-242174
-- Upstream: https://mathoverflow.net/questions/242174
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open CategoryTheory OMA.S_mo_242174
namespace OMA.Aux_mo_242174

lemma regroup {X Y Z X' Y' Z' : Obj} (f : SignHom X X') (g : SignHom Y Y') (h : SignHom Z Z') :
    (tensorHom (tensorHom f g) h).mask = (tensorHom f (tensorHom g h)).mask := by
  funext i
  simp only [tensorHom, tensorObj, concatMask]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

def bits : Fin 5 → Signs :=
  ![(true,false,true,false), (true,false,false,true), (false,true,false,true),
    (true,true,false,true), (true,false,true,true)]

lemma edge (A B C D : Obj) (e : Fin 5) (i : ℕ) :
    edgeMask A B C D e i = blockMask A B C D (bits e) i := by
  fin_cases e <;>
    simp [edgeMask, bits, tensorHom, tensorObj, assocIso, signIso, identity,
      concatMask, assocMask, blockMask] <;>
    apply Bool.eq_iff_iff.mpr <;> simp <;> omega

lemma pent (A B C D : Obj) : MonoidalCategory.Pentagon A B C D := by
  apply SignHom.ext_mask
  funext i
  change (edgeMask A B C D 0 i ^^ (edgeMask A B C D 1 i ^^ edgeMask A B C D 2 i)) =
      (edgeMask A B C D 3 i ^^ edgeMask A B C D 4 i)
  simp only [edge, blockMask]
  split_ifs <;> rfl

abbrev mon : MonoidalCategory Obj where
  toMonoidalCategoryStruct := signTensor
  tensorHom_def := by
    intro X Y U V f g
    apply SignHom.ext_mask
    funext i
    change concatMask X.length f.mask g.mask i =
      (concatMask X.length f.mask (fun _ => false) i ^^
        concatMask Y.length (fun _ => false) g.mask i)
    simp only [concatMask, f.sameLength]
    split <;> simp
  id_tensorHom_id := by
    intro X Y
    apply SignHom.ext_mask
    funext i
    change concatMask X.length (fun _ => false) (fun _ => false) i = false
    simp [concatMask]
  tensorHom_comp_tensorHom := by
    intro X Y Z U V W f g h k
    apply SignHom.ext_mask
    funext i
    change (concatMask X.length f.mask g.mask i ^^ concatMask Y.length h.mask k.mask i) =
      (concatMask X.length (compose f h).mask (compose g k).mask i)
    simp only [concatMask, compose, f.sameLength]
    split <;> rfl
  whiskerLeft_id := by
    intro X Y
    apply SignHom.ext_mask
    funext i
    change concatMask X.length (fun _ => false) (fun _ => false) i = false
    simp [concatMask]
  id_whiskerRight := by
    intro X Y
    apply SignHom.ext_mask
    funext i
    change concatMask X.length (fun _ => false) (fun _ => false) i = false
    simp [concatMask]
  associator_naturality := by
    intro X Y Z U V W f g h
    apply SignHom.ext_mask
    funext i
    change ((tensorHom (tensorHom f g) h).mask i ^^ assocMask U.length V.length W.length i) =
      (assocMask X.length Y.length Z.length i ^^ (tensorHom f (tensorHom g h)).mask i)
    rw [regroup, f.sameLength, g.sameLength, h.sameLength, Bool.xor_comm]
  leftUnitor_naturality := by
    intro X Y f
    apply SignHom.ext_mask
    funext i
    change (concatMask 0 (fun _ => false) f.mask i ^^ decide (i < Y.length)) =
      (decide (i < X.length) ^^ f.mask i)
    simp [concatMask, f.sameLength, Bool.xor_comm]
  rightUnitor_naturality := by
    intro X Y f
    apply SignHom.ext_mask
    funext i
    change (concatMask X.length f.mask (fun _ => false) i ^^ decide (i < Y.length)) =
      (decide (i < X.length) ^^ f.mask i)
    rw [← f.sameLength, Bool.xor_comm]
    unfold concatMask
    split
    · rfl
    · rw [f.outside i (by omega)]
  pentagon := pent
  triangle := by
    intro X Y
    apply SignHom.ext_mask
    funext i
    change (assocMask X.length 0 Y.length i ^^
      concatMask X.length (fun _ => false) (fun j => decide (j < Y.length)) i) =
      concatMask X.length (fun j => decide (j < X.length)) (fun _ => false) i
    unfold assocMask concatMask
    split_ifs <;> simp_all
    apply Bool.eq_iff_iff.mpr
    simp
    omega

lemma blockX (A B C D : Obj) (s t : Signs) (i : ℕ) :
    blockMask A B C D (xorSigns s t) i =
      (blockMask A B C D s i ^^ blockMask A B C D t i) := by
  unfold blockMask xorSigns
  split_ifs <;> rfl

def encode : List (Fin 5) → Signs
  | [] => (false,false,false,false)
  | e :: w => xorSigns (bits e) (encode w)

lemma words (A B C D : Obj) (w : List (Fin 5)) :
    wordMask A B C D w = blockMask A B C D (encode w) := by
  induction w with
  | nil =>
    funext i
    simp [wordMask, encode, blockMask]
  | cons e w ih =>
    funext i
    rw [wordMask, ih, edge, encode, blockX]

lemma onto : Function.Surjective encode := by
  rintro ⟨a,b,c,d⟩
  refine ⟨(if a then [1,0,4] else []) ++ (if b then [2,0,4] else []) ++
    (if c then [1,4] else []) ++ (if d then [0,4] else []), ?_⟩
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

lemma gen : generated = Set.range signFamily := by
  unfold generated
  simp_rw [words]
  apply Set.Subset.antisymm
  · rintro _ ⟨w,rfl⟩
    exact ⟨encode w,rfl⟩
  · rintro _ ⟨s,rfl⟩
    obtain ⟨w,rfl⟩ := onto s
    exact ⟨w,rfl⟩

lemma inj (A B C D : Obj) (ha : 0 < A.length) (hb : 0 < B.length)
    (hc : 0 < C.length) (hd : 0 < D.length) :
    Function.Injective (fun s => signFamily s A B C D) := by
  intro s t h
  have eq (i : ℕ) (hi : i < A.length + B.length + C.length + D.length) :
      blockMask A B C D s i = blockMask A B C D t i := by
    have e := congrArg (fun p : Equiv.Perm (Tuple (Flat A B C D)) =>
      p (fun _ => 1) ⟨i,hi⟩) h
    change (if blockMask A B C D s i then -(1 : ℤ) else 1) =
      (if blockMask A B C D t i then -(1 : ℤ) else 1) at e
    cases hs : blockMask A B C D s i <;> cases ht : blockMask A B C D t i <;>
      first | rfl | norm_num [hs, ht] at e
  have e₁ := eq 0 (by omega)
  have e₂ := eq A.length (by omega)
  have e₃ := eq (A.length + B.length) (by omega)
  have e₄ := eq (A.length + B.length + C.length) (by omega)
  simp [blockMask, ha, hb, hc, hd, show ¬ A.length + B.length + C.length < A.length by omega] at e₁ e₂ e₃ e₄
  exact Prod.ext e₁ (Prod.ext e₂ (Prod.ext e₃ e₄))

end OMA.Aux_mo_242174

open OMA.Aux_mo_242174

theorem OMA.solution : type_of% @OMA.S_mo_242174.main := by
  refine ⟨⟨mon, rfl⟩, ?_, @regroup, ?_, pent, gen, ?_, inj, ?_⟩
  · intro X Y Z
    simp [tensorObj, Nat.add_assoc]
  · intro X Y f g x y
    funext i
    change Fin (X.length + Y.length) at i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [act, tensorHom, concatMask, j.isLt]
    · simp [act, tensorHom, concatMask]
  · intro A B C D s t
    apply Equiv.ext
    intro x
    funext i
    change act (blockMask A B C D (xorSigns s t)) x i =
      act (blockMask A B C D s) (act (blockMask A B C D t) x) i
    unfold act
    rw [blockX]
    cases blockMask A B C D s i <;> cases blockMask A B C D t i <;> simp
  · have hi : Function.Injective signFamily := by
      intro s t h
      apply inj ⟨1⟩ ⟨1⟩ ⟨1⟩ ⟨1⟩ (by decide) (by decide) (by decide) (by decide)
      exact congrArg (fun p : FourMaps => p ⟨1⟩ ⟨1⟩ ⟨1⟩ ⟨1⟩) h
    rw [gen, Set.ncard_range_of_injective hi, Nat.card_eq_fintype_card]
    decide
