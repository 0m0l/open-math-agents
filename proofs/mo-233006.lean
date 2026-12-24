import OMAStatements.S_mo_233006
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

open OMA.S_mo_233006

namespace OMA_mo_233006

/-! ### Section 0: Raw-to-Typeclass Bridge for `IsCommRing` and `IsRModule` -/

private abbrev toCommRing {R : Type} {z o : R} {addR : R → R → R} {negR : R → R}
    {mulR : R → R → R} (hR : IsCommRing R z o addR negR mulR) : CommRing R where
  add := addR
  add_assoc := hR.1
  zero := z
  zero_add := hR.2.2.1
  add_zero a := (hR.2.1 a z).trans (hR.2.2.1 a)
  nsmul := @nsmulRec R ⟨z⟩ ⟨addR⟩
  add_comm := hR.2.1
  neg := negR
  zsmul := @zsmulRec R ⟨z⟩ ⟨addR⟩ ⟨negR⟩ (@nsmulRec R ⟨z⟩ ⟨addR⟩)
  neg_add_cancel := hR.2.2.2.1
  mul := mulR
  mul_assoc := hR.2.2.2.2.1
  one := o
  one_mul := hR.2.2.2.2.2.2.1
  mul_one a := (hR.2.2.2.2.2.1 a o).trans (hR.2.2.2.2.2.2.1 a)
  left_distrib := hR.2.2.2.2.2.2.2
  right_distrib a b c := by
    change mulR (addR a b) c = addR (mulR a c) (mulR b c)
    rw [hR.2.2.2.2.2.1, hR.2.2.2.2.2.2.2, hR.2.2.2.2.2.1 c a, hR.2.2.2.2.2.1 c b]
  zero_mul a := by
    change mulR z a = z
    have h1 : addR (mulR z a) (mulR z a) = mulR z a := by
      have hrd : mulR (addR z z) a = addR (mulR z a) (mulR z a) := by
        rw [hR.2.2.2.2.2.1, hR.2.2.2.2.2.2.2, hR.2.2.2.2.2.1 a z]
      rw [← hrd, hR.2.2.1]
    have h2 := congrArg (addR (negR (mulR z a))) h1
    rw [← hR.1, hR.2.2.2.1, hR.2.2.1] at h2
    exact h2
  mul_zero a := by
    change mulR a z = z
    rw [hR.2.2.2.2.2.1]
    have h1 : addR (mulR z a) (mulR z a) = mulR z a := by
      have hrd : mulR (addR z z) a = addR (mulR z a) (mulR z a) := by
        rw [hR.2.2.2.2.2.1, hR.2.2.2.2.2.2.2, hR.2.2.2.2.2.1 a z]
      rw [← hrd, hR.2.2.1]
    have h2 := congrArg (addR (negR (mulR z a))) h1
    rw [← hR.1, hR.2.2.2.1, hR.2.2.1] at h2
    exact h2
  mul_comm := hR.2.2.2.2.2.1

private abbrev toAddCommGroup {R : Type} {o : R} {addR mulR : R → R → R}
    {M : Type} {zM : M} {addM : M → M → M} {negM : M → M} {smulM : R → M → M}
    (hM : IsRModule R o addR mulR M zM addM negM smulM) : AddCommGroup M where
  add := addM
  add_assoc := hM.1
  zero := zM
  zero_add := hM.2.2.1
  add_zero a := (hM.2.1 a zM).trans (hM.2.2.1 a)
  nsmul := @nsmulRec M ⟨zM⟩ ⟨addM⟩
  add_comm := hM.2.1
  neg := negM
  zsmul := @zsmulRec M ⟨zM⟩ ⟨addM⟩ ⟨negM⟩ (@nsmulRec M ⟨zM⟩ ⟨addM⟩)
  neg_add_cancel := hM.2.2.2.1

private abbrev toModule {R : Type} {z o : R} {addR : R → R → R} {negR : R → R} {mulR : R → R → R}
    (hR : IsCommRing R z o addR negR mulR)
    {M : Type} {zM : M} {addM : M → M → M} {negM : M → M} {smulM : R → M → M}
    (hM : IsRModule R o addR mulR M zM addM negM smulM) :
    @Module R M (toCommRing hR).toSemiring (toAddCommGroup hM).toAddCommMonoid :=
  letI : CommRing R := toCommRing hR
  letI : AddCommGroup M := toAddCommGroup hM
  { smul := smulM
    one_smul := hM.2.2.2.2.2.2.2
    mul_smul := hM.2.2.2.2.2.2.1
    smul_zero := fun a => by
      have h1 : addM (smulM a zM) (smulM a zM) = smulM a zM := by
        rw [← hM.2.2.2.2.1, hM.2.2.1]
      have h2 := congrArg (addM (negM (smulM a zM))) h1
      rw [← hM.1, hM.2.2.2.1, hM.2.2.1] at h2
      exact h2
    smul_add := hM.2.2.2.2.1
    add_smul := hM.2.2.2.2.2.1
    zero_smul := fun u => by
      have h1 : addM (smulM z u) (smulM z u) = smulM z u := by
        rw [← hM.2.2.2.2.2.1, hR.2.2.1]
      have h2 := congrArg (addM (negM (smulM z u))) h1
      rw [← hM.1, hM.2.2.2.1, hM.2.2.1] at h2
      exact h2 }

private lemma rlinear_zero {R M N : Type} {z o : R} {addR : R → R → R} {negR : R → R} {mulR : R → R → R}
    (_hR : IsCommRing R z o addR negR mulR)
    {zM : M} {addM : M → M → M} {negM : M → M} {smulM : R → M → M}
    (hM : IsRModule R o addR mulR M zM addM negM smulM)
    {zN : N} {addN : N → N → N} {negN : N → N} {smulN : R → N → N}
    (hN : IsRModule R o addR mulR N zN addN negN smulN)
    {f : M → N} (hf : IsRLinear addM smulM addN smulN f) : f zM = zN := by
  have h1 : addN (f zM) (f zM) = f zM := by rw [← hf.1, hM.2.2.1]
  have h2 := congrArg (addN (negN (f zM))) h1
  rw [← hN.1, hN.2.2.2.1, hN.2.2.1] at h2
  exact h2

private lemma rlinear_neg {R M N : Type} {z o : R} {addR : R → R → R} {negR : R → R} {mulR : R → R → R}
    (hR : IsCommRing R z o addR negR mulR)
    {zM : M} {addM : M → M → M} {negM : M → M} {smulM : R → M → M}
    (hM : IsRModule R o addR mulR M zM addM negM smulM)
    {zN : N} {addN : N → N → N} {negN : N → N} {smulN : R → N → N}
    (hN : IsRModule R o addR mulR N zN addN negN smulN)
    {f : M → N} (hf : IsRLinear addM smulM addN smulN f) (x : M) : f (negM x) = negN (f x) := by
  have h1 : addN (f (negM x)) (f x) = zN := by
    rw [← hf.1, hM.2.2.2.1]
    exact rlinear_zero hR hM hN hf
  have h2 := congrArg (fun u => addN u (negN (f x))) h1
  rw [hN.1, hN.2.1 (f x) (negN (f x)), hN.2.2.2.1, hN.2.1 (f (negM x)) zN, hN.2.2.1, hN.2.2.1] at h2
  exact h2

private lemma listSum_map_linear {R M N : Type} {z o : R} {addR : R → R → R} {negR : R → R} {mulR : R → R → R}
    (hR : IsCommRing R z o addR negR mulR)
    {zM : M} {addM : M → M → M} {negM : M → M} {smulM : R → M → M}
    (hM : IsRModule R o addR mulR M zM addM negM smulM)
    {zN : N} {addN : N → N → N} {negN : N → N} {smulN : R → N → N}
    (hN : IsRModule R o addR mulR N zN addN negN smulN)
    {f : M → N} (hf : IsRLinear addM smulM addN smulN f) (l : List M) :
    f (listSum zM addM l) = listSum zN addN (l.map f) := by
  induction l with
  | nil => exact rlinear_zero hR hM hN hf
  | cons x xs ih =>
      simp only [listSum, List.map]
      rw [hf.1, ih]

private lemma listSum_add {M : Type} {zM : M} {addM : M → M → M} {negM : M → M}
    {R : Type} {o : R} {addR mulR : R → R → R} {smulM : R → M → M}
    (hM : IsRModule R o addR mulR M zM addM negM smulM)
    {α : Type} (l : List α) (f g : α → M) :
    listSum zM addM (l.map (fun x => addM (f x) (g x))) =
    addM (listSum zM addM (l.map f)) (listSum zM addM (l.map g)) := by
  let : AddCommGroup M := toAddCommGroup hM
  induction l with
  | nil => exact (hM.2.2.1 zM).symm
  | cons x xs ih =>
      simp only [List.map, listSum]
      rw [ih]
      change (f x + g x) + (listSum zM addM (xs.map f) + listSum zM addM (xs.map g)) =
        (f x + listSum zM addM (xs.map f)) + (g x + listSum zM addM (xs.map g))
      abel

private lemma koszulSign_eq_one_or_neg {R : Type} (o : R) (negR : R → R) (m n : Int) :
    (m.natAbs % 2 = 0 ∨ n.natAbs % 2 = 0 → koszulSign o negR m n = o) ∧
    (m.natAbs % 2 = 1 ∧ n.natAbs % 2 = 1 → koszulSign o negR m n = negR o) := by
  unfold koszulSign
  constructor
  · rintro (hm | hn)
    · simp [hm]
    · simp [hn]
  · rintro ⟨hm, hn⟩; simp [hm, hn]

/-! ### Part 1: Koszul Opposite DG-Algebra and Enveloping Action -/

private lemma part1
    (R : Type) (z o : R) (addR : R → R → R) (negR : R → R) (mulR : R → R → R)
    (A : Type) (zA oA : A) (addA : A → A → A) (negA : A → A)
    (smulA : R → A → A) (mulA : A → A → A) (dA : A → A)
    (isHomog : Int → A → Prop) (evenP oddP : A → A)
    (hR : IsCommRing R z o addR negR mulR)
    (hDG : IsDGAlgebra R o addR negR mulR A zA oA addA negA smulA mulA dA isHomog evenP oddP) :
    let mulOp := dgOpMul addA negA mulA evenP oddP
    let envAct := dgEnvAct addA negA mulA evenP oddP
    IsDGAlgebra R o addR negR mulR A zA oA addA negA smulA mulOp dA isHomog evenP oddP ∧
    (∀ x y, dgOpMul addA negA mulOp evenP oddP x y = mulA x y) ∧
    (∀ m n x y, isHomog m x → isHomog n y →
      mulOp x y = smulA (koszulSign o negR m n) (mulA y x)) ∧
    (∀ x, envAct oA oA x = x) ∧
    (∀ p1 q1 p2 q2 r a1 b1 a2 b2 x,
      isHomog p1 a1 → isHomog q1 b1 → isHomog p2 a2 → isHomog q2 b2 → isHomog r x →
      envAct a1 b1 (envAct a2 b2 x) =
        smulA (koszulSign o negR q1 p2) (envAct (mulA a1 a2) (mulOp b1 b2) x)) ∧
    (∀ p q r a b x,
      isHomog p a → isHomog q b → isHomog r x →
      dA (envAct a b x) =
        addA (addA (envAct (dA a) b x)
                   (smulA (koszulSign o negR p 1) (envAct a (dA b) x)))
             (smulA (koszulSign o negR (p + q) 1) (envAct a b (dA x)))) := by
  let : CommRing R := toCommRing hR
  rcases hDG with ⟨hAlg, hd_lin, hdd, hH_zero, hH_add, hH_smul, hH_one, hH_d, hH_mul, hLeib_hom,
    heven_lin, hodd_lin, hsplit, hproj_e, hH_even, hH_odd, hP_mul, hP_d, hLeib_par⟩
  rcases hAlg with ⟨hMod, hMul_bil, hMul_assoc, hOne_mul, hMul_one⟩
  let : AddCommGroup A := toAddCommGroup hMod
  let : Module R A := toModule hR hMod
  -- Basic helpers for `A`
  have hmul_add_l : ∀ x y w, mulA (x + y) w = mulA x w + mulA y w := fun x y w => (hMul_bil.2 w).1 x y
  have hmul_add_r : ∀ x y w, mulA x (y + w) = mulA x y + mulA x w := fun x y w => (hMul_bil.1 x).1 y w
  have hmul_zero_l : ∀ x, mulA 0 x = 0 := fun x => rlinear_zero hR hMod hMod (hMul_bil.2 x)
  have hmul_zero_r : ∀ x, mulA x 0 = 0 := fun x => rlinear_zero hR hMod hMod (hMul_bil.1 x)
  have hmul_neg_l : ∀ x y, mulA (-x) y = -(mulA x y) := fun x y => rlinear_neg hR hMod hMod (hMul_bil.2 y) x
  have hmul_neg_r : ∀ x y, mulA x (-y) = -(mulA x y) := fun x y => rlinear_neg hR hMod hMod (hMul_bil.1 x) y
  have heven_zero : evenP 0 = 0 := rlinear_zero hR hMod hMod heven_lin
  have hodd_zero : oddP 0 = 0 := rlinear_zero hR hMod hMod hodd_lin
  have hodd_even : ∀ x, oddP (evenP x) = 0 := fun x => by
    have h1 := hsplit (evenP x)
    rw [(hproj_e x).1] at h1
    have h2 : evenP x + oddP (evenP x) = evenP x + 0 := h1.trans (add_zero _).symm
    exact add_left_cancel h2
  have hodd_odd : ∀ x, oddP (oddP x) = oddP x := fun x => by
    have h1 := hsplit (oddP x)
    rw [(hproj_e x).2, hMod.2.2.1] at h1
    exact h1
  have hmul_split : ∀ x y, mulA x y =
      mulA (evenP x) (evenP y) + mulA (evenP x) (oddP y) +
      mulA (oddP x) (evenP y) + mulA (oddP x) (oddP y) := fun x y => by
    conv_lhs => rw [← hsplit x, ← hsplit y]
    change mulA (evenP x + oddP x) (evenP y + oddP y) = _
    rw [hmul_add_l, hmul_add_r, hmul_add_r]; abel
  have heven_one : evenP oA = oA ∧ oddP oA = 0 := hH_even 0 oA hH_one (by decide)
  have hneg_smul : ∀ x : A, smulA (negR o) x = -x := fun x => by
    have h1 : addA (smulA (negR o) x) (smulA o x) = zA := by
      rw [← hMod.2.2.2.2.2.1, hR.2.2.2.1]
      have h0 : addA (smulA z x) (smulA z x) = smulA z x := by rw [← hMod.2.2.2.2.2.1, hR.2.2.1]
      have h2 := congrArg (addA (negA (smulA z x))) h0
      rw [← hMod.1, hMod.2.2.2.1, hMod.2.2.1] at h2; exact h2
    rw [hMod.2.2.2.2.2.2.2] at h1
    have h2 : smulA (negR o) x + x = -x + x := h1.trans (neg_add_cancel x).symm
    exact add_right_cancel h2
  have hone_smul' : ∀ x : A, smulA o x = x := hMod.2.2.2.2.2.2.2
  -- Parity of `dgOpMul`
  let mulOp := dgOpMul addA negA mulA evenP oddP
  let envAct := dgEnvAct addA negA mulA evenP oddP
  have hOp_even_odd : ∀ x y,
      evenP (mulOp x y) = addA (mulOp (evenP x) (evenP y)) (mulOp (oddP x) (oddP y)) ∧
      oddP (mulOp x y) = addA (mulOp (evenP x) (oddP y)) (mulOp (oddP x) (evenP y)) := by
    intro x y
    have hzadd' : ∀ w, addA w 0 = w := fun w => by rw [hMod.2.1]; exact hMod.2.2.1 w
    have haddz' : ∀ w, addA 0 w = w := hMod.2.2.1
    have hzl : ∀ u, mulA zA u = zA := hmul_zero_l
    have hzr : ∀ u, mulA u zA = zA := hmul_zero_r
    have hpe : ∀ u v, evenP (mulA (evenP u) (evenP v)) = mulA (evenP u) (evenP v) := fun u v => by
      rw [(hP_mul _ _).1, (hproj_e u).1, (hproj_e v).1, hodd_even, hodd_even, hmul_zero_l, hzadd']
    have hpo : ∀ u v, evenP (mulA (oddP u) (oddP v)) = mulA (oddP u) (oddP v) := fun u v => by
      rw [(hP_mul _ _).1, (hproj_e u).2, (hproj_e v).2, hodd_odd, hodd_odd, hzl, hMod.2.2.1]
    have hpeo : ∀ u v, evenP (mulA (evenP u) (oddP v)) = 0 := fun u v => by
      rw [(hP_mul _ _).1, (hproj_e u).1, (hproj_e v).2, hodd_even, hodd_odd, hzr, hmul_zero_l, hMod.2.2.1]
    have hpoe : ∀ u v, evenP (mulA (oddP u) (evenP v)) = 0 := fun u v => by
      rw [(hP_mul _ _).1, (hproj_e u).2, (hproj_e v).1, hodd_odd, hodd_even, hzl, hmul_zero_r, hMod.2.2.1]
    have ho_ee : ∀ u v, oddP (mulA (evenP u) (evenP v)) = 0 := fun u v => by
      rw [(hP_mul _ _).2, (hproj_e u).1, (hproj_e v).1, hodd_even, hodd_even, hmul_zero_r, hmul_zero_l, haddz']
    have ho_oo : ∀ u v, oddP (mulA (oddP u) (oddP v)) = 0 := fun u v => by
      rw [(hP_mul _ _).2, (hproj_e u).2, (hproj_e v).2, hodd_odd, hodd_odd, hzl, hzr, hMod.2.2.1]; rfl
    have ho_eo : ∀ u v, oddP (mulA (evenP u) (oddP v)) = mulA (evenP u) (oddP v) := fun u v => by
      rw [(hP_mul _ _).2, (hproj_e u).1, (hproj_e v).2, hodd_even, hodd_odd, hmul_zero_l, hzadd']
    have ho_oe : ∀ u v, oddP (mulA (oddP u) (evenP v)) = mulA (oddP u) (evenP v) := fun u v => by
      rw [(hP_mul _ _).2, (hproj_e u).2, (hproj_e v).1, hodd_odd, hodd_even, hmul_zero_r, haddz']
    have heven_neg : ∀ u, evenP (negA u) = negA (evenP u) := rlinear_neg hR hMod hMod heven_lin
    have hodd_neg : ∀ u, oddP (negA u) = negA (oddP u) := rlinear_neg hR hMod hMod hodd_lin
    have hzl : ∀ u, mulA zA u = zA := hmul_zero_l
    have hzr : ∀ u, mulA u zA = zA := hmul_zero_r
    constructor
    · dsimp only [mulOp, dgOpMul]
      rw [heven_lin.1, heven_lin.1, heven_lin.1, heven_neg]
      simp only [hpe, hpoe, hpeo, hpo, (hproj_e x).1, (hproj_e x).2, (hproj_e y).1, (hproj_e y).2,
        hodd_even, hodd_odd, hzl, hzr, hmul_zero_l, hmul_zero_r]
      change (mulA (evenP y) (evenP x) + 0) + (0 + -mulA (oddP y) (oddP x)) =
        ((mulA (evenP y) (evenP x) + 0) + (0 + -0)) + ((0 + 0) + (0 + -mulA (oddP y) (oddP x)))
      abel
    · dsimp only [mulOp, dgOpMul]
      rw [hodd_lin.1, hodd_lin.1, hodd_lin.1, hodd_neg]
      simp only [ho_ee, ho_oe, ho_eo, ho_oo, (hproj_e x).1, (hproj_e x).2, (hproj_e y).1, (hproj_e y).2,
        hodd_even, hodd_odd, hzl, hzr, hmul_zero_l, hmul_zero_r]
      change (0 + mulA (oddP y) (evenP x)) + (mulA (evenP y) (oddP x) + -0) =
        ((0 + mulA (oddP y) (evenP x)) + (0 + -0)) + ((0 + 0) + (mulA (evenP y) (oddP x) + -0))
      abel
  -- Homogeneity formula for `mulOp`
  have hOp_hom : ∀ m n x y, isHomog m x → isHomog n y →
      mulOp x y = smulA (koszulSign o negR m n) (mulA y x) := by
    intro m n x y hx hy
    have hm : m.natAbs % 2 = 0 ∨ m.natAbs % 2 = 1 := by omega
    have hn : n.natAbs % 2 = 0 ∨ n.natAbs % 2 = 1 := by omega
    have hzl : ∀ u, mulA zA u = zA := hmul_zero_l
    have hzr : ∀ u, mulA u zA = zA := hmul_zero_r
    rcases hm with hm | hm <;> rcases hn with hn | hn
    · rcases hH_even m x hx hm with ⟨hxe, hxo⟩
      rcases hH_even n y hy hn with ⟨hye, hyo⟩
      rw [(koszulSign_eq_one_or_neg o negR m n).1 (Or.inl hm), hone_smul']
      dsimp only [mulOp, dgOpMul]
      simp only [hxe, hxo, hye, hyo, hzl, hzr]
      change (mulA y x + 0) + (0 + -0) = mulA y x; abel
    · rcases hH_even m x hx hm with ⟨hxe, hxo⟩
      rcases hH_odd n y hy hn with ⟨hye, hyo⟩
      rw [(koszulSign_eq_one_or_neg o negR m n).1 (Or.inl hm), hone_smul']
      dsimp only [mulOp, dgOpMul]
      simp only [hxe, hxo, hye, hyo, hzl, hzr]
      change (0 + mulA y x) + (0 + -0) = mulA y x; abel
    · rcases hH_odd m x hx hm with ⟨hxe, hxo⟩
      rcases hH_even n y hy hn with ⟨hye, hyo⟩
      rw [(koszulSign_eq_one_or_neg o negR m n).1 (Or.inr hn), hone_smul']
      dsimp only [mulOp, dgOpMul]
      simp only [hxe, hxo, hye, hyo, hzl, hzr]
      change (0 + 0) + (mulA y x + -0) = mulA y x; abel
    · rcases hH_odd m x hx hm with ⟨hxe, hxo⟩
      rcases hH_odd n y hy hn with ⟨hye, hyo⟩
      rw [(koszulSign_eq_one_or_neg o negR m n).2 ⟨hm, hn⟩, hneg_smul]
      dsimp only [mulOp, dgOpMul]
      simp only [hxe, hxo, hye, hyo, hzl, hzr]
      change (0 + 0) + (0 + -mulA y x) = -mulA y x; abel
  -- Bilinearity of `mulOp`
  have hOp_bil : IsRBilinear addA smulA addA smulA addA smulA mulOp := by
    constructor
    · intro x
      constructor
      · intro y1 y2
        dsimp only [mulOp, dgOpMul]
        rw [heven_lin.1, hodd_lin.1]
        change ((mulA (evenP y1 + evenP y2) (evenP x) + mulA (oddP y1 + oddP y2) (evenP x)) +
          (mulA (evenP y1 + evenP y2) (oddP x) + -mulA (oddP y1 + oddP y2) (oddP x))) = _
        rw [hmul_add_l, hmul_add_l, hmul_add_l, hmul_add_l]
        change ((mulA (evenP y1) (evenP x) + mulA (evenP y2) (evenP x)) +
          (mulA (oddP y1) (evenP x) + mulA (oddP y2) (evenP x))) +
          ((mulA (evenP y1) (oddP x) + mulA (evenP y2) (oddP x)) +
          -(mulA (oddP y1) (oddP x) + mulA (oddP y2) (oddP x))) =
          ((mulA (evenP y1) (evenP x) + mulA (oddP y1) (evenP x)) +
          (mulA (evenP y1) (oddP x) + -mulA (oddP y1) (oddP x))) +
          ((mulA (evenP y2) (evenP x) + mulA (oddP y2) (evenP x)) +
          (mulA (evenP y2) (oddP x) + -mulA (oddP y2) (oddP x)))
        abel
      · intro a y
        dsimp only [mulOp, dgOpMul]
        rw [heven_lin.2, hodd_lin.2]
        have hsn : ∀ (r : R) (u : A), smulA r (negA u) = negA (smulA r u) := fun r u =>
          rlinear_neg hR hMod hMod ⟨hMod.2.2.2.2.1 r, fun s w => by
            rw [← hMod.2.2.2.2.2.2.1, ← hMod.2.2.2.2.2.2.1, hR.2.2.2.2.2.1]⟩ u
        simp only [fun u v => (hMul_bil.2 v).2 a u, hMod.2.2.2.2.1, hsn]
    · intro y
      constructor
      · intro x1 x2
        dsimp only [mulOp, dgOpMul]
        rw [heven_lin.1, hodd_lin.1]
        change ((mulA (evenP y) (evenP x1 + evenP x2) + mulA (oddP y) (evenP x1 + evenP x2)) +
          (mulA (evenP y) (oddP x1 + oddP x2) + -mulA (oddP y) (oddP x1 + oddP x2))) = _
        rw [hmul_add_r, hmul_add_r, hmul_add_r, hmul_add_r]
        change ((mulA (evenP y) (evenP x1) + mulA (evenP y) (evenP x2)) +
          (mulA (oddP y) (evenP x1) + mulA (oddP y) (evenP x2))) +
          ((mulA (evenP y) (oddP x1) + mulA (evenP y) (oddP x2)) +
          -(mulA (oddP y) (oddP x1) + mulA (oddP y) (oddP x2))) =
          ((mulA (evenP y) (evenP x1) + mulA (oddP y) (evenP x1)) +
          (mulA (evenP y) (oddP x1) + -mulA (oddP y) (oddP x1))) +
          ((mulA (evenP y) (evenP x2) + mulA (oddP y) (evenP x2)) +
          (mulA (evenP y) (oddP x2) + -mulA (oddP y) (oddP x2)))
        abel
      · intro a x
        dsimp only [mulOp, dgOpMul]
        rw [heven_lin.2, hodd_lin.2]
        have hsn : ∀ (r : R) (u : A), smulA r (negA u) = negA (smulA r u) := fun r u =>
          rlinear_neg hR hMod hMod ⟨hMod.2.2.2.2.1 r, fun s w => by
            rw [← hMod.2.2.2.2.2.2.1, ← hMod.2.2.2.2.2.2.1, hR.2.2.2.2.2.1]⟩ u
        simp only [fun u v => (hMul_bil.1 u).2 a v, hMod.2.2.2.2.1, hsn]
  -- Associativity of `mulOp`
  have hOp_assoc : ∀ x y w, mulOp (mulOp x y) w = mulOp x (mulOp y w) := by
    intro x y w
    have hzl : ∀ u, mulA zA u = zA := hmul_zero_l
    have hzr : ∀ u, mulA u zA = zA := hmul_zero_r
    have he_xy : evenP (mulOp x y) = mulA (evenP y) (evenP x) + -mulA (oddP y) (oddP x) := by
      rw [(hOp_even_odd x y).1]
      dsimp only [mulOp, dgOpMul]
      simp only [(hproj_e x).1, (hproj_e x).2, (hproj_e y).1, (hproj_e y).2,
        hodd_even, hodd_odd, hzl, hzr, hmul_zero_l, hmul_zero_r]
      change ((mulA (evenP y) (evenP x) + 0) + (0 + -0)) + ((0 + 0) + (0 + -mulA (oddP y) (oddP x))) = _
      abel
    have ho_xy : oddP (mulOp x y) = mulA (oddP y) (evenP x) + mulA (evenP y) (oddP x) := by
      rw [(hOp_even_odd x y).2]
      dsimp only [mulOp, dgOpMul]
      simp only [(hproj_e x).1, (hproj_e x).2, (hproj_e y).1, (hproj_e y).2,
        hodd_even, hodd_odd, hzl, hzr, hmul_zero_l, hmul_zero_r]
      change ((0 + mulA (oddP y) (evenP x)) + (0 + -0)) + ((0 + 0) + (mulA (evenP y) (oddP x) + -0)) = _
      abel
    have he_yw : evenP (mulOp y w) = mulA (evenP w) (evenP y) + -mulA (oddP w) (oddP y) := by
      rw [(hOp_even_odd y w).1]
      dsimp only [mulOp, dgOpMul]
      simp only [(hproj_e y).1, (hproj_e y).2, (hproj_e w).1, (hproj_e w).2,
        hodd_even, hodd_odd, hzl, hzr, hmul_zero_l, hmul_zero_r]
      change ((mulA (evenP w) (evenP y) + 0) + (0 + -0)) + ((0 + 0) + (0 + -mulA (oddP w) (oddP y))) = _
      abel
    have ho_yw : oddP (mulOp y w) = mulA (oddP w) (evenP y) + mulA (evenP w) (oddP y) := by
      rw [(hOp_even_odd y w).2]
      dsimp only [mulOp, dgOpMul]
      simp only [(hproj_e y).1, (hproj_e y).2, (hproj_e w).1, (hproj_e w).2,
        hodd_even, hodd_odd, hzl, hzr, hmul_zero_l, hmul_zero_r]
      change ((0 + mulA (oddP w) (evenP y)) + (0 + -0)) + ((0 + 0) + (mulA (evenP w) (oddP y) + -0)) = _
      abel
    change addA (addA (mulA (evenP w) (evenP (mulOp x y))) (mulA (oddP w) (evenP (mulOp x y))))
      (addA (mulA (evenP w) (oddP (mulOp x y))) (negA (mulA (oddP w) (oddP (mulOp x y))))) =
      addA (addA (mulA (evenP (mulOp y w)) (evenP x)) (mulA (oddP (mulOp y w)) (evenP x)))
      (addA (mulA (evenP (mulOp y w)) (oddP x)) (negA (mulA (oddP (mulOp y w)) (oddP x))))
    rw [he_xy, ho_xy, he_yw, ho_yw]
    change ((mulA (evenP w) (mulA (evenP y) (evenP x) + -mulA (oddP y) (oddP x)) +
      mulA (oddP w) (mulA (evenP y) (evenP x) + -mulA (oddP y) (oddP x))) +
      (mulA (evenP w) (mulA (oddP y) (evenP x) + mulA (evenP y) (oddP x)) +
      -mulA (oddP w) (mulA (oddP y) (evenP x) + mulA (evenP y) (oddP x)))) =
      ((mulA (mulA (evenP w) (evenP y) + -mulA (oddP w) (oddP y)) (evenP x) +
      mulA (mulA (oddP w) (evenP y) + mulA (evenP w) (oddP y)) (evenP x)) +
      (mulA (mulA (evenP w) (evenP y) + -mulA (oddP w) (oddP y)) (oddP x) +
      -mulA (mulA (oddP w) (evenP y) + mulA (evenP w) (oddP y)) (oddP x)))
    rw [hmul_add_r, hmul_add_r, hmul_add_r, hmul_add_r,
      hmul_add_l, hmul_add_l, hmul_add_l, hmul_add_l,
      hmul_neg_r, hmul_neg_r, hmul_neg_l, hmul_neg_l,
      hMul_assoc, hMul_assoc, hMul_assoc, hMul_assoc, hMul_assoc, hMul_assoc, hMul_assoc, hMul_assoc]
    abel
  -- Unit laws for `mulOp`
  have hOp_one_l : ∀ x, mulOp oA x = x := fun x => by
    dsimp only [mulOp, dgOpMul]
    rw [heven_one.1, heven_one.2, hMul_one, hMul_one, hmul_zero_r, hmul_zero_r]
    change (evenP x + oddP x) + (0 + -0) = x
    have h0 : (evenP x + oddP x) + (0 + -0) = evenP x + oddP x := by abel
    rw [h0]; exact hsplit x
  have hOp_one_r : ∀ x, mulOp x oA = x := fun x => by
    dsimp only [mulOp, dgOpMul]
    rw [heven_one.1, heven_one.2, hOne_mul, hOne_mul, hmul_zero_l, hmul_zero_l]
    change (evenP x + 0) + (oddP x + -0) = x
    have h0 : (evenP x + 0) + (oddP x + -0) = evenP x + oddP x := by abel
    rw [h0]; exact hsplit x
  -- Parity-split Leibniz rule for `mulOp`
  have hOp_leib_par : ∀ x y,
      dA (mulOp x y) =
        addA (mulOp (dA x) y) (addA (mulOp (evenP x) (dA y)) (negA (mulOp (oddP x) (dA y)))) := by
    intro x y
    have hd_neg : ∀ u, dA (negA u) = negA (dA u) := rlinear_neg hR hMod hMod hd_lin
    have hzl : ∀ w, mulA zA w = zA := hmul_zero_l
    have hzr : ∀ w, mulA w zA = zA := hmul_zero_r
    dsimp only [mulOp, dgOpMul]
    rw [hd_lin.1, hd_lin.1, hd_lin.1, hd_neg,
      hLeib_par (evenP y) (evenP x), hLeib_par (oddP y) (evenP x),
      hLeib_par (evenP y) (oddP x), hLeib_par (oddP y) (oddP x)]
    simp only [(hproj_e x).1, (hproj_e x).2, (hproj_e y).1, (hproj_e y).2,
      hodd_even, hodd_odd, (hP_d x).1, (hP_d x).2, (hP_d y).1, (hP_d y).2,
      hzl, hzr, hmul_zero_l, hmul_zero_r]
    change ((mulA (dA (evenP y)) (evenP x) + (mulA (evenP y) (dA (evenP x)) + -0)) +
      (mulA (dA (oddP y)) (evenP x) + (0 + -mulA (oddP y) (dA (evenP x))))) +
      ((mulA (dA (evenP y)) (oddP x) + (mulA (evenP y) (dA (oddP x)) + -0)) +
      -(mulA (dA (oddP y)) (oddP x) + (0 + -mulA (oddP y) (dA (oddP x))))) =
      (((mulA (evenP y) (dA (oddP x)) + mulA (oddP y) (dA (oddP x))) +
      (mulA (evenP y) (dA (evenP x)) + -mulA (oddP y) (dA (evenP x)))) +
      (((mulA (dA (oddP y)) (evenP x) + mulA (dA (evenP y)) (evenP x)) + (0 + -0)) +
      -((0 + 0) + (mulA (dA (oddP y)) (oddP x) + -mulA (dA (evenP y)) (oddP x)))))
    abel
  -- Homogeneous Leibniz rule for `mulOp`
  have hOp_leib_hom : ∀ m x y, isHomog m x →
      dA (mulOp x y) = addA (mulOp (dA x) y) (smulA (koszulSign o negR m 1) (mulOp x (dA y))) := by
    intro m x y hx
    rw [hOp_leib_par x y]
    have hm : m.natAbs % 2 = 0 ∨ m.natAbs % 2 = 1 := by omega
    rcases hm with hm | hm
    · rcases hH_even m x hx hm with ⟨hxe, hxo⟩
      rw [(koszulSign_eq_one_or_neg o negR m 1).1 (Or.inl hm), hone_smul', hxe, hxo]
      have hz : mulOp zA (dA y) = zA := rlinear_zero hR hMod hMod (hOp_bil.2 (dA y))
      rw [hz]; change mulOp (dA x) y + (mulOp x (dA y) + -0) = mulOp (dA x) y + mulOp x (dA y); abel
    · rcases hH_odd m x hx hm with ⟨hxe, hxo⟩
      rw [(koszulSign_eq_one_or_neg o negR m 1).2 ⟨hm, by decide⟩, hneg_smul, hxe, hxo]
      have hz : mulOp zA (dA y) = zA := rlinear_zero hR hMod hMod (hOp_bil.2 (dA y))
      rw [hz]; change mulOp (dA x) y + (0 + -mulOp x (dA y)) = mulOp (dA x) y + -mulOp x (dA y); abel
  -- Assemble all 6 conjuncts of Part 1
  refine ⟨?_, ?_, hOp_hom, ?_, ?_, ?_⟩
  · -- `IsDGAlgebra` for `mulOp`
    refine ⟨⟨hMod, hOp_bil, hOp_assoc, hOp_one_l, hOp_one_r⟩, hd_lin, hdd,
      hH_zero, hH_add, hH_smul, hH_one, hH_d, ?_, hOp_leib_hom,
      heven_lin, hodd_lin, hsplit, hproj_e, hH_even, hH_odd, hOp_even_odd, hP_d, hOp_leib_par⟩
    intro m n x y hx hy
    change isHomog (m + n) (mulOp x y)
    rw [hOp_hom m n x y hx hy]
    have hcomm : m + n = n + m := Int.add_comm m n
    rw [hcomm]
    exact hH_smul _ _ _ (hH_mul n m y x hy hx)
  · -- `(A^op)^op = A`
    intro x y
    dsimp only [dgOpMul]
    have he_e : ∀ u v, mulOp (evenP u) (evenP v) = mulA (evenP v) (evenP u) := fun u v => by
      dsimp only [mulOp, dgOpMul]
      rw [(hproj_e u).1, (hproj_e v).1, hodd_even, hodd_even]
      simp only [hmul_zero_l, hmul_zero_r]
      change (mulA (evenP v) (evenP u) + 0) + (0 + -0) = _; abel
    have hzl : ∀ w, mulA zA w = zA := hmul_zero_l
    have hzr : ∀ w, mulA w zA = zA := hmul_zero_r
    have hnz : negA zA = zA := by
      have h := hMod.2.2.2.1 zA
      rw [hMod.2.1, hMod.2.2.1] at h; exact h
    have hzadd : ∀ w, addA w zA = w := fun w => by rw [hMod.2.1, hMod.2.2.1]
    have ho_e : ∀ u v, mulOp (oddP u) (evenP v) = mulA (evenP v) (oddP u) := fun u v => by
      dsimp only [mulOp, dgOpMul]
      rw [(hproj_e u).2, (hproj_e v).1, hodd_odd, hodd_even]
      simp only [hzr, hmul_zero_l]
      change (0 + 0) + (mulA (evenP v) (oddP u) + -0) = _; abel
    have he_o : ∀ u v, mulOp (evenP u) (oddP v) = mulA (oddP v) (evenP u) := fun u v => by
      dsimp only [mulOp, dgOpMul]
      rw [(hproj_e u).1, (hproj_e v).2, hodd_even, hodd_odd]
      simp only [hzl, hmul_zero_r]
      change (0 + mulA (oddP v) (evenP u)) + (0 + -0) = _; abel
    have ho_o : ∀ u v, mulOp (oddP u) (oddP v) = -mulA (oddP v) (oddP u) := fun u v => by
      dsimp only [mulOp, dgOpMul]
      rw [(hproj_e u).2, (hproj_e v).2, hodd_odd, hodd_odd]
      simp only [hzl, hzr, hMod.2.2.1]; rfl
    change ((mulOp (evenP y) (evenP x) + mulOp (oddP y) (evenP x)) +
      (mulOp (evenP y) (oddP x) + -mulOp (oddP y) (oddP x))) = mulA x y
    rw [he_e, ho_e, he_o, ho_o, hmul_split x y]; abel
  · -- `envAct oA oA x = x`
    intro x
    dsimp only [envAct, dgEnvAct]
    rw [heven_one.1, heven_one.2, hOne_mul, hMul_one, hMul_one, hmul_zero_r, hmul_zero_r]
    change (evenP x + 0) + (oddP x + -0) = x
    have h0 : (evenP x + 0) + (oddP x + -0) = evenP x + oddP x := by abel
    rw [h0]; exact hsplit x
  · -- Enveloping action associativity
    intro p1 q1 p2 q2 r a1 b1 a2 b2 x ha1 hb1 ha2 hb2 hx
    -- Helper: `envAct a b x = (-1)^(q*r) a x b` for homogeneous `b` (deg q) and `x` (deg r)
    have henv_hom : ∀ q r a b x, isHomog q b → isHomog r x →
        envAct a b x = smulA (koszulSign o negR q r) (mulA a (mulA x b)) := by
      intro q r a b x hb hx
      have hq : q.natAbs % 2 = 0 ∨ q.natAbs % 2 = 1 := by omega
      have hr : r.natAbs % 2 = 0 ∨ r.natAbs % 2 = 1 := by omega
      have hzl : ∀ u, mulA zA u = zA := hmul_zero_l
      have hzr : ∀ u, mulA u zA = zA := hmul_zero_r
      have hnz : negA zA = zA := by
        have h := hMod.2.2.2.1 zA
        rw [hMod.2.1, hMod.2.2.1] at h; exact h
      have hzadd : ∀ u, addA u zA = u := fun u => by rw [hMod.2.1, hMod.2.2.1]
      rcases hq with hq | hq <;> rcases hr with hr | hr
      · rcases hH_even q b hb hq with ⟨hbe, hbo⟩
        rcases hH_even r x hx hr with ⟨hxe, hxo⟩
        rw [(koszulSign_eq_one_or_neg o negR q r).1 (Or.inl hq), hone_smul']
        dsimp only [envAct, dgEnvAct]; simp only [hbe, hbo, hxe, hxo, hzl, hzr, hnz, hMod.2.2.1, hzadd]
      · rcases hH_even q b hb hq with ⟨hbe, hbo⟩
        rcases hH_odd r x hx hr with ⟨hxe, hxo⟩
        rw [(koszulSign_eq_one_or_neg o negR q r).1 (Or.inl hq), hone_smul']
        dsimp only [envAct, dgEnvAct]; simp only [hbe, hbo, hxe, hxo, hzl, hzr, hnz, hMod.2.2.1, hzadd]
      · rcases hH_odd q b hb hq with ⟨hbe, hbo⟩
        rcases hH_even r x hx hr with ⟨hxe, hxo⟩
        rw [(koszulSign_eq_one_or_neg o negR q r).1 (Or.inr hr), hone_smul']
        dsimp only [envAct, dgEnvAct]; simp only [hbe, hbo, hxe, hxo, hzl, hzr, hnz, hMod.2.2.1, hzadd]
      · rcases hH_odd q b hb hq with ⟨hbe, hbo⟩
        rcases hH_odd r x hx hr with ⟨hxe, hxo⟩
        rw [(koszulSign_eq_one_or_neg o negR q r).2 ⟨hq, hr⟩, hneg_smul]
        dsimp only [envAct, dgEnvAct]; simp only [hbe, hbo, hxe, hxo, hzl, hzr, hMod.2.2.1]
        exact hmul_neg_r a (mulA x b)
    have hact2_hom : isHomog (p2 + (r + q2)) (envAct a2 b2 x) := by
      rw [henv_hom q2 r a2 b2 x hb2 hx]
      exact hH_smul _ _ _ (hH_mul p2 (r + q2) a2 (mulA x b2) ha2 (hH_mul r q2 x b2 hx hb2))
    have hmulOp_hom : isHomog (q1 + q2) (mulOp b1 b2) := by
      rw [hOp_hom q1 q2 b1 b2 hb1 hb2]
      rw [Int.add_comm q1 q2]
      exact hH_smul _ _ _ (hH_mul q2 q1 b2 b1 hb2 hb1)
    change envAct a1 b1 (envAct a2 b2 x) =
      smulA (koszulSign o negR q1 p2) (envAct (mulA a1 a2) (mulOp b1 b2) x)
    rw [henv_hom q1 (p2 + (r + q2)) a1 b1 (envAct a2 b2 x) hb1 hact2_hom,
      henv_hom q2 r a2 b2 x hb2 hx,
      henv_hom (q1 + q2) r (mulA a1 a2) (mulOp b1 b2) x hmulOp_hom hx,
      hOp_hom q1 q2 b1 b2 hb1 hb2]
    have hms_l : ∀ (s : R) (u v : A), mulA (smulA s u) v = smulA s (mulA u v) :=
      fun s u v => (hMul_bil.2 v).2 s u
    have hms_r : ∀ (s : R) (u v : A), mulA u (smulA s v) = smulA s (mulA u v) :=
      fun s u v => (hMul_bil.1 u).2 s v
    simp only [hms_l, hms_r, ← hMod.2.2.2.2.2.2.1]
    rw [hMul_assoc a1 a2, hMul_assoc a2 (mulA x b2) b1, hMul_assoc x b2 b1]
    congr 1
    suffices h : koszulSign o negR q1 (p2 + (r + q2)) * koszulSign o negR q2 r =
        koszulSign o negR q1 p2 * (koszulSign o negR (q1 + q2) r * koszulSign o negR q1 q2) from h
    -- Sign identity: (-1)^(q1*(p2+r+q2)) * (-1)^(q2*r) = (-1)^(q1*p2) * (-1)^((q1+q2)*r) * (-1)^(q1*q2)
    have hsign : ∀ (k1 k2 : Int), koszulSign o negR k1 k2 =
        if (k1.natAbs * k2.natAbs) % 2 == 1 then -1 else 1 := fun k1 k2 => by
      unfold koszulSign
      have h1 : k1.natAbs % 2 = 0 ∨ k1.natAbs % 2 = 1 := by omega
      have h2 : k2.natAbs % 2 = 0 ∨ k2.natAbs % 2 = 1 := by omega
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · have : (k1.natAbs * k2.natAbs) % 2 = 0 := by rw [Nat.mul_mod, h1, h2]
        simp [h1, h2, this]; rfl
      · have : (k1.natAbs * k2.natAbs) % 2 = 0 := by rw [Nat.mul_mod, h1, h2]
        simp [h1, h2, this]; rfl
      · have : (k1.natAbs * k2.natAbs) % 2 = 0 := by rw [Nat.mul_mod, h1, h2]
        simp [h1, h2, this]; rfl
      · have : (k1.natAbs * k2.natAbs) % 2 = 1 := by rw [Nat.mul_mod, h1, h2]
        simp [h1, h2, this]; rfl
    have hpar_add : ∀ (u v : Int), (u + v).natAbs % 2 = (u.natAbs + v.natAbs) % 2 := fun u v => by
      omega
    rw [hsign, hsign, hsign, hsign, hsign]
    have hp2 : p2.natAbs % 2 = 0 ∨ p2.natAbs % 2 = 1 := by omega
    have hq1 : q1.natAbs % 2 = 0 ∨ q1.natAbs % 2 = 1 := by omega
    have hq2 : q2.natAbs % 2 = 0 ∨ q2.natAbs % 2 = 1 := by omega
    have hr : r.natAbs % 2 = 0 ∨ r.natAbs % 2 = 1 := by omega
    have hA : (q1.natAbs * (p2 + (r + q2)).natAbs) % 2 = (q1.natAbs % 2 * ((p2.natAbs % 2 + (r.natAbs % 2 + q2.natAbs % 2)) % 2)) % 2 := by
      rw [Nat.mul_mod, hpar_add, Nat.add_mod, hpar_add, Nat.add_mod]
      congr 2; omega
    have hB : (q2.natAbs * r.natAbs) % 2 = (q2.natAbs % 2 * (r.natAbs % 2)) % 2 := Nat.mul_mod _ _ _
    have hC : (q1.natAbs * p2.natAbs) % 2 = (q1.natAbs % 2 * (p2.natAbs % 2)) % 2 := Nat.mul_mod _ _ _
    have hD : ((q1 + q2).natAbs * r.natAbs) % 2 = (((q1.natAbs % 2 + q2.natAbs % 2) % 2) * (r.natAbs % 2)) % 2 := by
      rw [Nat.mul_mod, hpar_add, Nat.add_mod]
    have hE : (q1.natAbs * q2.natAbs) % 2 = (q1.natAbs % 2 * (q2.natAbs % 2)) % 2 := Nat.mul_mod _ _ _
    rw [hA, hB, hC, hD, hE]
    rcases hp2 with hp2 | hp2 <;> rcases hq1 with hq1 | hq1 <;> rcases hq2 with hq2 | hq2 <;> rcases hr with hr | hr <;>
      simp [hp2, hq1, hq2, hr]
  · -- Graded Leibniz rule for `envAct`
    intro p q r a b x ha hb hx
    have henv_hom : ∀ q r a b x, isHomog q b → isHomog r x →
        envAct a b x = smulA (koszulSign o negR q r) (mulA a (mulA x b)) := by
      intro q r a b x hb hx
      have hq : q.natAbs % 2 = 0 ∨ q.natAbs % 2 = 1 := by omega
      have hr : r.natAbs % 2 = 0 ∨ r.natAbs % 2 = 1 := by omega
      have hzl : ∀ u, mulA zA u = zA := hmul_zero_l
      have hzr : ∀ u, mulA u zA = zA := hmul_zero_r
      have hnz : negA zA = zA := by
        have h := hMod.2.2.2.1 zA
        rw [hMod.2.1, hMod.2.2.1] at h; exact h
      have hzadd : ∀ u, addA u zA = u := fun u => by rw [hMod.2.1, hMod.2.2.1]
      rcases hq with hq | hq <;> rcases hr with hr | hr
      · rcases hH_even q b hb hq with ⟨hbe, hbo⟩
        rcases hH_even r x hx hr with ⟨hxe, hxo⟩
        rw [(koszulSign_eq_one_or_neg o negR q r).1 (Or.inl hq), hone_smul']
        dsimp only [envAct, dgEnvAct]; simp only [hbe, hbo, hxe, hxo, hzl, hzr, hnz, hMod.2.2.1, hzadd]
      · rcases hH_even q b hb hq with ⟨hbe, hbo⟩
        rcases hH_odd r x hx hr with ⟨hxe, hxo⟩
        rw [(koszulSign_eq_one_or_neg o negR q r).1 (Or.inl hq), hone_smul']
        dsimp only [envAct, dgEnvAct]; simp only [hbe, hbo, hxe, hxo, hzl, hzr, hnz, hMod.2.2.1, hzadd]
      · rcases hH_odd q b hb hq with ⟨hbe, hbo⟩
        rcases hH_even r x hx hr with ⟨hxe, hxo⟩
        rw [(koszulSign_eq_one_or_neg o negR q r).1 (Or.inr hr), hone_smul']
        dsimp only [envAct, dgEnvAct]; simp only [hbe, hbo, hxe, hxo, hzl, hzr, hnz, hMod.2.2.1, hzadd]
      · rcases hH_odd q b hb hq with ⟨hbe, hbo⟩
        rcases hH_odd r x hx hr with ⟨hxe, hxo⟩
        rw [(koszulSign_eq_one_or_neg o negR q r).2 ⟨hq, hr⟩, hneg_smul]
        dsimp only [envAct, dgEnvAct]; simp only [hbe, hbo, hxe, hxo, hzl, hzr, hMod.2.2.1]
        exact hmul_neg_r a (mulA x b)
    change dA (envAct a b x) =
      addA (addA (envAct (dA a) b x) (smulA (koszulSign o negR p 1) (envAct a (dA b) x)))
           (smulA (koszulSign o negR (p + q) 1) (envAct a b (dA x)))
    rw [henv_hom q r a b x hb hx, henv_hom q r (dA a) b x hb hx,
      henv_hom (q + 1) r a (dA b) x (hH_d q b hb) hx,
      henv_hom q (r + 1) a b (dA x) hb (hH_d r x hx)]
    rw [hd_lin.2, hLeib_hom p a (mulA x b) ha, hLeib_hom r x b hx,
      (hMul_bil.1 a).1, (hMul_bil.1 a).2]
    simp only [hMod.2.2.2.2.1, ← hMod.2.2.2.2.2.2.1]
    -- Match the 3 terms by sign identities!
    have hsign : ∀ (k1 k2 : Int), koszulSign o negR k1 k2 =
        if (k1.natAbs * k2.natAbs) % 2 == 1 then -1 else 1 := fun k1 k2 => by
      unfold koszulSign
      have h1 : k1.natAbs % 2 = 0 ∨ k1.natAbs % 2 = 1 := by omega
      have h2 : k2.natAbs % 2 = 0 ∨ k2.natAbs % 2 = 1 := by omega
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · have : (k1.natAbs * k2.natAbs) % 2 = 0 := by rw [Nat.mul_mod, h1, h2]
        simp [h1, h2, this]; rfl
      · have : (k1.natAbs * k2.natAbs) % 2 = 0 := by rw [Nat.mul_mod, h1, h2]
        simp [h1, h2, this]; rfl
      · have : (k1.natAbs * k2.natAbs) % 2 = 0 := by rw [Nat.mul_mod, h1, h2]
        simp [h1, h2, this]; rfl
      · have : (k1.natAbs * k2.natAbs) % 2 = 1 := by rw [Nat.mul_mod, h1, h2]
        simp [h1, h2, this]; rfl
    have hpar_add : ∀ (u v : Int), (u + v).natAbs % 2 = (u.natAbs + v.natAbs) % 2 := fun u v => by omega
    have hs1 : koszulSign o negR q r * koszulSign o negR p 1 =
        koszulSign o negR (p + q) 1 * koszulSign o negR q (r + 1) := by
      rw [hsign, hsign, hsign, hsign]
      have hp : p.natAbs % 2 = 0 ∨ p.natAbs % 2 = 1 := by omega
      have hq : q.natAbs % 2 = 0 ∨ q.natAbs % 2 = 1 := by omega
      have hr : r.natAbs % 2 = 0 ∨ r.natAbs % 2 = 1 := by omega
      have h1 : (q.natAbs * r.natAbs) % 2 = (q.natAbs % 2 * (r.natAbs % 2)) % 2 := Nat.mul_mod _ _ _
      have h2 : (p.natAbs * (1 : Int).natAbs) % 2 = p.natAbs % 2 := by simp
      have h3 : ((p + q).natAbs * (1 : Int).natAbs) % 2 = (p.natAbs % 2 + q.natAbs % 2) % 2 := by
        simp [hpar_add, Nat.add_mod]
      have h4 : (q.natAbs * (r + 1).natAbs) % 2 = (q.natAbs % 2 * ((r.natAbs % 2 + 1) % 2)) % 2 := by
        rw [Nat.mul_mod, hpar_add, Nat.add_mod]; rfl
      rw [h1, h2, h3, h4]
      rcases hp with hp | hp <;> rcases hq with hq | hq <;> rcases hr with hr | hr <;> simp [hp, hq, hr]
    have hs2 : koszulSign o negR q r * (koszulSign o negR p 1 * koszulSign o negR r 1) =
        koszulSign o negR p 1 * koszulSign o negR (q + 1) r := by
      rw [hsign, hsign, hsign, hsign]
      have hp : p.natAbs % 2 = 0 ∨ p.natAbs % 2 = 1 := by omega
      have hq : q.natAbs % 2 = 0 ∨ q.natAbs % 2 = 1 := by omega
      have hr : r.natAbs % 2 = 0 ∨ r.natAbs % 2 = 1 := by omega
      have h1 : (q.natAbs * r.natAbs) % 2 = (q.natAbs % 2 * (r.natAbs % 2)) % 2 := Nat.mul_mod _ _ _
      have h2 : (p.natAbs * (1 : Int).natAbs) % 2 = p.natAbs % 2 := by simp
      have h3 : (r.natAbs * (1 : Int).natAbs) % 2 = r.natAbs % 2 := by simp
      have h4 : ((q + 1).natAbs * r.natAbs) % 2 = (((q.natAbs % 2 + 1) % 2) * (r.natAbs % 2)) % 2 := by
        rw [Nat.mul_mod, hpar_add, Nat.add_mod]; rfl
      rw [h1, h2, h3, h4]
      rcases hp with hp | hp <;> rcases hq with hq | hq <;> rcases hr with hr | hr <;> simp [hp, hq, hr]
    have hfinal :
        addA (smulA (koszulSign o negR q r) (mulA (dA a) (mulA x b)))
          (addA (smulA (mulR (koszulSign o negR q r) (koszulSign o negR p 1)) (mulA a (mulA (dA x) b)))
            (smulA (mulR (koszulSign o negR q r) (mulR (koszulSign o negR p 1) (koszulSign o negR r 1)))
              (mulA a (mulA x (dA b))))) =
        addA (addA (smulA (koszulSign o negR q r) (mulA (dA a) (mulA x b)))
            (smulA (mulR (koszulSign o negR p 1) (koszulSign o negR (q + 1) r)) (mulA a (mulA x (dA b)))))
          (smulA (mulR (koszulSign o negR (p + q) 1) (koszulSign o negR q (r + 1)))
            (mulA a (mulA (dA x) b))) := by
      have hs1' : mulR (koszulSign o negR q r) (koszulSign o negR p 1) =
          mulR (koszulSign o negR (p + q) 1) (koszulSign o negR q (r + 1)) := hs1
      have hs2' : mulR (koszulSign o negR q r) (mulR (koszulSign o negR p 1) (koszulSign o negR r 1)) =
          mulR (koszulSign o negR p 1) (koszulSign o negR (q + 1) r) := hs2
      rw [hs1', hs2']
      rw [hMod.2.1 (smulA (mulR (koszulSign o negR (p + q) 1) (koszulSign o negR q (r + 1))) (mulA a (mulA (dA x) b))),
        ← hMod.1]
    exact hfinal

/-! ### Part 2: Properness and Smoothness Dualizability Criteria -/

private lemma part2
    (R : Type) (z o : R) (addR : R → R → R) (negR : R → R) (mulR : R → R → R)
    (A : Type) (zA oA : A) (addA : A → A → A) (negA : A → A)
    (smulA : R → A → A) (mulA : A → A → A)
    (hR : IsCommRing R z o addR negR mulR)
    (hAlg : IsRAlgebra R o addR mulR A zA oA addA negA smulA mulA) :
    (∀ (basis : List (A × (A → R))),
      HasFiniteDualBasis zA addA smulA addR mulR basis →
      (∀ (alpha : A → R), IsRLinear addA smulA addR mulR alpha →
        ∀ x : A, listSum z addR (basis.map (fun p => mulR (alpha p.1) (p.2 x))) = alpha x) ∧
      (∀ (M : Type) (zM : M) (addM : M → M → M) (negM : M → M) (smulM : R → M → M),
        IsRModule R o addR mulR M zM addM negM smulM →
        ∀ (f : A → M), IsRLinear addA smulA addM smulM f →
          ∀ x : A, listSum zM addM (basis.map (fun p => smulM (p.2 x) (f p.1))) = f x)) ∧
    (∀ (sep : List (A × A)),
      HasSeparabilityIdempotent o addR mulR zA oA addA smulA mulA sep →
      ∀ (M : Type) (zM : M) (addM : M → M → M) (negM : M → M) (smulM : R → M → M)
        (lAct : A → M → M) (rAct : M → A → M) (D : A → M),
        IsABimodule o addR mulR oA addA smulA mulA zM addM negM smulM lAct rAct →
        IsDerivation addA smulA mulA addM smulM lAct rAct D →
        ∃ m : M, ∀ a : A, D a = addM (lAct a m) (negM (rAct m a))) := by
  let : CommRing R := toCommRing hR
  have hR_mod : IsRModule R o addR mulR R z addR negR mulR :=
    ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2.2.2.2,
     fun a b u => by change (a + b) * u = a * u + b * u; ring,
     hR.2.2.2.2.1, hR.2.2.2.2.2.2.1⟩
  constructor
  · intro basis hbasis
    constructor
    · intro alpha halpha x
      have h1 := congrArg alpha (hbasis.2 x)
      rw [listSum_map_linear hR hAlg.1 hR_mod halpha, List.map_map] at h1
      rw [← h1]
      congr 1; apply List.map_congr_left; intro p _
      dsimp only [Function.comp]
      rw [halpha.2, hR.2.2.2.2.2.1]
    · intro M zM addM negM smulM hM f hf x
      have h1 := congrArg f (hbasis.2 x)
      rw [listSum_map_linear hR hAlg.1 hM hf, List.map_map] at h1
      rw [← h1]
      congr 1; apply List.map_congr_left; intro p _
      dsimp only [Function.comp]
      rw [hf.2]
  · intro sep hsep M zM addM negM smulM lAct rAct D hBi hD
    let : AddCommGroup M := toAddCommGroup hBi.1
    let : Module R M := toModule hR hBi.1
    -- Define `m := ∑ lAct p.1 (D p.2)`
    let m : M := listSum zM addM (sep.map (fun p => lAct p.1 (D p.2)))
    refine ⟨m, fun a => ?_⟩
    -- Apply separability to `B x y := lAct x (D y)`
    have hB_bil : IsRBilinear addA smulA addA smulA addM smulM (fun x y => lAct x (D y)) := by
      constructor
      · intro x; exact ⟨fun y1 y2 => by dsimp only; rw [hD.1.1, (hBi.2.1.1 x).1],
                        fun c y => by dsimp only; rw [hD.1.2, (hBi.2.1.1 x).2]⟩
      · intro y; exact hBi.2.1.2 (D y)
    have hsep_a := hsep.2 M zM addM negM smulM (fun x y => lAct x (D y)) hBi.1 hB_bil a
    -- LHS: `∑ lAct (a * p.1) (D p.2) = lAct a m`
    have hLHS : listSum zM addM (sep.map (fun p => lAct (mulA a p.1) (D p.2))) = lAct a m := by
      dsimp only [m]
      rw [listSum_map_linear hR hBi.1 hBi.1 (hBi.2.1.1 a), List.map_map]
      congr 1; apply List.map_congr_left; intro p _
      exact hBi.2.2.2.1 a p.1 (D p.2)
    -- RHS: `∑ lAct p.1 (D (p.2 * a)) = D a + rAct m a`
    have hRHS : listSum zM addM (sep.map (fun p => lAct p.1 (D (mulA p.2 a)))) = addM (D a) (rAct m a) := by
      have hstep : sep.map (fun p => lAct p.1 (D (mulA p.2 a))) =
          sep.map (fun p => addM (lAct (mulA p.1 p.2) (D a)) (rAct (lAct p.1 (D p.2)) a)) := by
        apply List.map_congr_left; intro p _
        rw [hD.2, (hBi.2.1.1 p.1).1, hBi.2.2.2.1, hBi.2.2.2.2.2.2.2]
      rw [hstep, listSum_add hBi.1]
      congr 1
      · have h1 := congrArg (fun u => lAct u (D a)) hsep.1
        rw [listSum_map_linear hR hAlg.1 hBi.1 (hBi.2.1.2 (D a)), List.map_map, hBi.2.2.2.2.1] at h1
        exact h1
      · dsimp only [m]
        rw [listSum_map_linear hR hBi.1 hBi.1 (hBi.2.2.1.2 a), List.map_map]
        rfl
    rw [hLHS, hRHS] at hsep_a
    change lAct a m = D a + rAct m a at hsep_a
    change D a = lAct a m + -rAct m a
    rw [hsep_a]; abel

/-! ### Part 3: Smoothness vs. Properness Trichotomy -/

private lemma finSum_zero {M : Type} {zM : M} {addM : M → M → M} {negM : M → M}
    {R : Type} {o : R} {addR mulR : R → R → R} {smulM : R → M → M}
    (hM : IsRModule R o addR mulR M zM addM negM smulM) :
    ∀ (n : Nat), finSum zM addM (fun _ : Fin n => zM) = zM
  | 0 => rfl
  | k + 1 => by
      dsimp only [finSum]
      rw [finSum_zero hM k]
      exact hM.2.2.1 zM

private lemma finSum_add {M : Type} {zM : M} {addM : M → M → M} {negM : M → M}
    {R : Type} {o : R} {addR mulR : R → R → R} {smulM : R → M → M}
    (hM : IsRModule R o addR mulR M zM addM negM smulM) :
    ∀ {n : Nat} (f g : Fin n → M),
      finSum zM addM (fun i => addM (f i) (g i)) = addM (finSum zM addM f) (finSum zM addM g)
  | 0, _, _ => (hM.2.2.1 zM).symm
  | k + 1, f, g => by
      let : AddCommGroup M := toAddCommGroup hM
      dsimp only [finSum]
      rw [finSum_add hM (fun i => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) (fun i => g ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)]
      change (f ⟨0, _⟩ + g ⟨0, _⟩) + (finSum zM addM (fun i => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) +
        finSum zM addM (fun i => g ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) =
        (f ⟨0, _⟩ + finSum zM addM (fun i => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) +
        (g ⟨0, _⟩ + finSum zM addM (fun i => g ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩))
      abel

private lemma finSum_smul {R M : Type} {z o : R} {addR : R → R → R} {negR : R → R} {mulR : R → R → R}
    (hR : IsCommRing R z o addR negR mulR)
    {zM : M} {addM : M → M → M} {negM : M → M} {smulM : R → M → M}
    (hM : IsRModule R o addR mulR M zM addM negM smulM) (a : R) :
    ∀ {n : Nat} (f : Fin n → M),
      finSum zM addM (fun i => smulM a (f i)) = smulM a (finSum zM addM f)
  | 0, _ => by
      dsimp only [finSum]
      have h1 : addM (smulM a zM) (smulM a zM) = smulM a zM := by rw [← hM.2.2.2.2.1, hM.2.2.1]
      have h2 := congrArg (addM (negM (smulM a zM))) h1
      rw [← hM.1, hM.2.2.2.1, hM.2.2.1] at h2
      exact h2.symm
  | k + 1, f => by
      dsimp only [finSum]
      rw [finSum_smul hR hM a, hM.2.2.2.2.1]

private lemma finSum_comm {M : Type} {zM : M} {addM : M → M → M} {negM : M → M}
    {R : Type} {o : R} {addR mulR : R → R → R} {smulM : R → M → M}
    (hM : IsRModule R o addR mulR M zM addM negM smulM) :
    ∀ {m n : Nat} (f : Fin m → Fin n → M),
      finSum zM addM (fun i => finSum zM addM (fun j => f i j)) =
      finSum zM addM (fun j => finSum zM addM (fun i => f i j))
  | 0, n, _ => (finSum_zero hM n).symm
  | m + 1, n, f => by
      dsimp only [finSum]
      rw [finSum_comm hM (fun i j => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ j), ← finSum_add hM]

private lemma finSum_single {M : Type} {zM : M} {addM : M → M → M} {negM : M → M}
    {R : Type} {o : R} {addR mulR : R → R → R} {smulM : R → M → M}
    (hM : IsRModule R o addR mulR M zM addM negM smulM) :
    ∀ {n : Nat} (i : Fin n) (x : M),
      finSum zM addM (fun j : Fin n => if j.1 == i.1 then x else zM) = x
  | 0, i, _ => False.elim (Nat.not_lt_zero _ i.2)
  | k + 1, ⟨0, _⟩, x => by
      let : AddCommGroup M := toAddCommGroup hM
      dsimp only [finSum]
      have h1 : (fun j : Fin k => if j.1 + 1 == 0 then x else zM) = fun _ => zM := rfl
      rw [h1, finSum_zero hM k]
      change x + 0 = x; exact add_zero x
  | k + 1, ⟨m + 1, hm⟩, x => by
      dsimp only [finSum]
      have h0 : (if (0 : Nat) == m + 1 then x else zM) = zM := rfl
      rw [h0, hM.2.2.1]
      have hbeq : (fun i : Fin k => if (i.1 + 1 == m + 1) = true then x else zM) =
          (fun i : Fin k => if (i.1 == m) = true then x else zM) := funext fun i => by simp
      rw [hbeq]
      exact finSum_single hM ⟨m, Nat.lt_of_succ_lt_succ hm⟩ x

private lemma finSum_eq_listSum {M : Type} (zM : M) (addM : M → M → M) :
    ∀ {n : Nat} (f : Fin n → M),
      finSum zM addM f = listSum zM addM ((List.finRange n).map f)
  | 0, _ => rfl
  | k + 1, f => by
      simp only [List.finRange_succ, List.map_cons, List.map_map, finSum, listSum]
      congr 1
      exact finSum_eq_listSum zM addM (fun i => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)

private lemma part3a
    (R : Type) (z o : R) (addR : R → R → R) (negR : R → R) (mulR : R → R → R)
    (hR : IsCommRing R z o addR negR mulR)
    (n : Nat) (hn : 0 < n) :
    IsDGAlgebra R o addR negR mulR (Mat R n) (matZero z n) (matOne z o n)
      (matAdd addR) (matNeg negR) (matSmul mulR) (matMul z addR mulR)
      (fun _ => matZero z n) (fun k M => k = 0 ∨ M = matZero z n) id (fun _ => matZero z n) ∧
    (∃ basis : List (Mat R n × (Mat R n → R)),
      HasFiniteDualBasis (matZero z n) (matAdd addR) (matSmul mulR) addR mulR basis) ∧
    (∃ sep : List (Mat R n × Mat R n),
      HasSeparabilityIdempotent o addR mulR (matZero z n) (matOne z o n) (matAdd addR)
        (matSmul mulR) (matMul z addR mulR) sep) := by
  let : CommRing R := toCommRing hR
  have hR_mod : IsRModule R o addR mulR R z addR negR mulR :=
    ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2.2.2.2,
     fun a b u => by change (a + b) * u = a * u + b * u; ring,
     hR.2.2.2.2.1, hR.2.2.2.2.2.2.1⟩
  have hMat_mod : IsRModule R o addR mulR (Mat R n) (matZero z n) (matAdd addR) (matNeg negR) (matSmul mulR) := by
    refine ⟨fun u v w => funext fun i => funext fun j => hR.1 _ _ _,
            fun u v => funext fun i => funext fun j => hR.2.1 _ _,
            fun u => funext fun i => funext fun j => hR.2.2.1 _,
            fun u => funext fun i => funext fun j => hR.2.2.2.1 _,
            fun a u v => funext fun i => funext fun j => hR.2.2.2.2.2.2.2 _ _ _,
            fun a b u => funext fun i => funext fun j => by change (a + b) * u i j = a * u i j + b * u i j; ring,
            fun a b u => funext fun i => funext fun j => hR.2.2.2.2.1 _ _ _,
            fun u => funext fun i => funext fun j => hR.2.2.2.2.2.2.1 _⟩
  let : AddCommGroup (Mat R n) := toAddCommGroup hMat_mod
  let : Module R (Mat R n) := toModule hR hMat_mod
  -- Elementary matrices `E_{a, b}`
  let E : Fin n → Fin n → Mat R n := fun a b i j => if i.1 == a.1 && j.1 == b.1 then o else z
  have hmatMul_bil : IsRBilinear (matAdd addR (n := n)) (matSmul mulR (n := n))
      (matAdd addR (n := n)) (matSmul mulR (n := n))
      (matAdd addR (n := n)) (matSmul mulR (n := n)) (matMul z addR mulR (n := n)) := by
    constructor
    · intro A
      refine ⟨fun B C => funext fun i => funext fun j => ?_, fun c B => funext fun i => funext fun j => ?_⟩
      · dsimp only [matMul, matAdd]
        rw [← finSum_add hR_mod]
        congr 1; funext k; exact hR.2.2.2.2.2.2.2 _ _ _
      · dsimp only [matMul, matSmul]
        rw [← finSum_smul hR hR_mod c]
        congr 1; funext k; change A i k * (c * B k j) = c * (A i k * B k j); ring
    · intro B
      refine ⟨fun A C => funext fun i => funext fun j => ?_, fun c A => funext fun i => funext fun j => ?_⟩
      · dsimp only [matMul, matAdd]
        rw [← finSum_add hR_mod]
        congr 1; funext k; change (A i k + C i k) * B k j = A i k * B k j + C i k * B k j; ring
      · dsimp only [matMul, matSmul]
        rw [← finSum_smul hR hR_mod c]
        congr 1; funext k; exact hR.2.2.2.2.1 _ _ _
  have hmatMul_assoc : ∀ A B C : Mat R n,
      matMul z addR mulR (matMul z addR mulR A B) C = matMul z addR mulR A (matMul z addR mulR B C) := by
    intro A B C; funext i j
    dsimp only [matMul]
    have h1 : ∀ k : Fin n, mulR (finSum z addR (fun l => mulR (A i l) (B l k))) (C k j) =
        finSum z addR (fun l => mulR (mulR (A i l) (B l k)) (C k j)) := fun k => by
      rw [hR.2.2.2.2.2.1, ← finSum_smul hR hR_mod (C k j)]
      congr 1; funext l; exact hR.2.2.2.2.2.1 _ _
    have h2 : ∀ l : Fin n, mulR (A i l) (finSum z addR (fun k => mulR (B l k) (C k j))) =
        finSum z addR (fun k => mulR (A i l) (mulR (B l k) (C k j))) := fun l =>
      (finSum_smul hR hR_mod (A i l) _).symm
    simp_rw [h1, h2]
    rw [finSum_comm hR_mod]
    congr 1; funext l; congr 1; funext k; exact hR.2.2.2.2.1 _ _ _
  have hmatOne_mul : ∀ A : Mat R n, matMul z addR mulR (matOne z o n) A = A := by
    intro A; funext i j; dsimp only [matMul, matOne]
    have h1 : (fun k : Fin n => mulR (if i.1 == k.1 then o else z) (A k j)) =
        (fun k : Fin n => if k.1 == i.1 then A i j else z) := by
      funext k
      by_cases hk : k.1 = i.1
      · have hki : k = i := Fin.ext hk
        subst hki; simp [hR.2.2.2.2.2.2.1]
      · have hik : ¬ i.1 = k.1 := fun h => hk h.symm
        simp [hk, hik]; exact zero_mul _
    rw [h1, finSum_single hR_mod i (A i j)]
  have hmatMul_one : ∀ A : Mat R n, matMul z addR mulR A (matOne z o n) = A := by
    intro A; funext i j; dsimp only [matMul, matOne]
    have h1 : (fun k : Fin n => mulR (A i k) (if k.1 == j.1 then o else z)) =
        (fun k : Fin n => if k.1 == j.1 then A i j else z) := by
      funext k
      by_cases hk : k.1 = j.1
      · have hkj : k = j := Fin.ext hk
        subst hkj; simp; exact mul_one _
      · simp [hk]; exact mul_zero _
    rw [h1, finSum_single hR_mod j (A i j)]
  have hsmul0 : ∀ a : R, matSmul mulR a (matZero z n) = matZero z n := fun a => funext fun _ => funext fun _ => mul_zero a
  refine ⟨?_, ?_, ?_⟩
  · -- `IsDGAlgebra` for `Mat R n`
    refine ⟨⟨hMat_mod, hmatMul_bil, hmatMul_assoc, hmatOne_mul, hmatMul_one⟩,
      ⟨fun _ _ => (hMat_mod.2.2.1 _).symm, fun a _ => (hsmul0 a).symm⟩,
      fun _ => rfl, fun _ => Or.inr rfl,
      fun m x y hx hy => by rcases hx with rfl | rfl; exact Or.inl rfl; rcases hy with rfl | rfl; exact Or.inl rfl; exact Or.inr (hMat_mod.2.2.1 _),
      fun m a x hx => by rcases hx with rfl | rfl; exact Or.inl rfl; exact Or.inr (hsmul0 a),
      Or.inl rfl, fun _ _ _ => Or.inr rfl,
      fun m k x y hx hy => by
        rcases hx with rfl | rfl
        · rcases hy with rfl | rfl; exact Or.inl rfl; exact Or.inr (rlinear_zero hR hMat_mod hMat_mod (hmatMul_bil.1 x))
        · exact Or.inr (rlinear_zero hR hMat_mod hMat_mod (hmatMul_bil.2 y)),
      fun m x y _ => by
        have h1 := rlinear_zero hR hMat_mod hMat_mod (hmatMul_bil.2 y)
        have h2 := rlinear_zero hR hMat_mod hMat_mod (hmatMul_bil.1 x)
        dsimp only; rw [h1, h2, hsmul0, hMat_mod.2.2.1],
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩,
      ⟨fun _ _ => (hMat_mod.2.2.1 _).symm, fun a _ => (hsmul0 a).symm⟩,
      fun x => by dsimp only [id]; exact funext fun i => funext fun j => add_zero (x i j),
      fun x => ⟨rfl, rfl⟩,
      fun _ _ _ _ => ⟨rfl, rfl⟩,
      fun k x hx hk => by
        rcases hx with rfl | rfl
        · simp at hk
        · exact ⟨rfl, rfl⟩,
      fun x y => ⟨by
          have h1 := rlinear_zero hR hMat_mod hMat_mod (hmatMul_bil.2 (matZero z n))
          dsimp only [id]; rw [h1]; exact funext fun i => funext fun j => (add_zero _).symm,
        by
          have h1 := rlinear_zero hR hMat_mod hMat_mod (hmatMul_bil.1 x)
          have h2 := rlinear_zero hR hMat_mod hMat_mod (hmatMul_bil.2 y)
          dsimp only [id]; rw [h1, h2]; exact (hMat_mod.2.2.1 _).symm⟩,
      fun _ => ⟨rfl, rfl⟩,
      fun x y => by
        have h1 := rlinear_zero hR hMat_mod hMat_mod (hmatMul_bil.2 y)
        have h2 := rlinear_zero hR hMat_mod hMat_mod (hmatMul_bil.1 x)
        have h3 := rlinear_zero hR hMat_mod hMat_mod (hmatMul_bil.2 (matZero z n))
        dsimp only [id]; rw [h1, h2, h3]
        exact funext fun _ => funext fun _ => by change (0 : R) = 0 + (0 + -0); ring⟩
  · -- Finite dual basis: `(E a b, fun M => M a b)` over `(a, b) ∈ Fin n × Fin n`
    let pairs : List (Fin n × Fin n) := (List.finRange n).flatMap (fun a => (List.finRange n).map (fun b => (a, b)))
    let basis : List (Mat R n × (Mat R n → R)) := pairs.map (fun ab => (E ab.1 ab.2, fun M => M ab.1 ab.2))
    refine ⟨basis, ?_, ?_⟩
    · intro p hp
      rcases List.mem_map.mp hp with ⟨ab, _, rfl⟩
      exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    · intro M
      funext i j
      -- Evaluate `(listSum ... ) i j`
      have heval : ∀ l : List (Mat R n), (listSum (matZero z n) (matAdd addR) l) i j =
          listSum z addR (l.map (fun X => X i j)) := fun l => by
        induction l with
        | nil => rfl
        | cons x xs ih => simp only [listSum, List.map, matAdd, ih]
      have hflat : ∀ (l1 : List (Fin n)) (f : Fin n → List R),
          listSum z addR (l1.flatMap f) = listSum z addR (l1.map (fun a => listSum z addR (f a))) := fun l1 f => by
        induction l1 with
        | nil => rfl
        | cons a as ih =>
            simp only [List.flatMap_cons, List.map_cons, listSum]
            have happ : ∀ u v : List R, listSum z addR (u ++ v) = addR (listSum z addR u) (listSum z addR v) := by
              intro u v; induction u with
              | nil => exact (hR.2.2.1 _).symm
              | cons x xs ihu => simp only [List.cons_append, listSum, ihu, hR.1]
            rw [happ, ih]
      rw [heval, List.map_map, List.map_map]
      dsimp only [pairs]
      rw [List.map_flatMap, hflat]
      have hinner : ∀ a : Fin n,
          listSum z addR (((List.finRange n).map (fun b => (a, b))).map
            ((fun X : Mat R n => X i j) ∘ (fun p : Mat R n × (Mat R n → R) => matSmul mulR (p.2 M) p.1) ∘
              (fun ab : Fin n × Fin n => (E ab.1 ab.2, fun M => M ab.1 ab.2)))) =
          if a.1 == i.1 then M i j else z := by
        intro a
        rw [List.map_map, ← finSum_eq_listSum]
        by_cases ha : a.1 = i.1
        · have hai : a = i := Fin.ext ha
          subst hai
          have hfn : (fun b : Fin n => mulR (M a b) (if a.1 == a.1 && j.1 == b.1 then o else z)) =
              (fun b : Fin n => if b.1 == j.1 then M a j else z) := by
            funext b
            by_cases hb : b.1 = j.1
            · have hbj : b = j := Fin.ext hb
              subst hbj; simp; exact mul_one _
            · have hjb : ¬ j.1 = b.1 := fun h => hb h.symm
              simp [hb, hjb]; exact mul_zero _
          change finSum z addR (fun b : Fin n => mulR (M a b) (if a.1 == a.1 && j.1 == b.1 then o else z)) = _
          rw [hfn, finSum_single hR_mod j (M a j)]; simp
        · have hia : ¬ i.1 = a.1 := fun h => ha h.symm
          have hfn : (fun b : Fin n => mulR (M a b) (if i.1 == a.1 && j.1 == b.1 then o else z)) =
              (fun _ : Fin n => z) := by
            funext b; simp [hia]; exact mul_zero _
          change finSum z addR (fun b : Fin n => mulR (M a b) (if i.1 == a.1 && j.1 == b.1 then o else z)) = _
          rw [hfn, finSum_zero hR_mod]; simp [ha]
      have hmap : (List.finRange n).map (fun a => listSum z addR (((List.finRange n).map (fun b => (a, b))).map
            (((fun X : Mat R n => X i j) ∘ (fun p : Mat R n × (Mat R n → R) => matSmul mulR (p.2 M) p.1)) ∘
              (fun ab : Fin n × Fin n => (E ab.1 ab.2, fun M => M ab.1 ab.2))))) =
          (List.finRange n).map (fun a => if a.1 == i.1 then M i j else z) :=
        List.map_congr_left fun a _ => hinner a
      rw [hmap, ← finSum_eq_listSum, finSum_single hR_mod i (M i j)]
  · -- Separability idempotent: `sep = [(E i 0, E 0 i) | i : Fin n]`
    let i0 : Fin n := ⟨0, hn⟩
    let sep : List (Mat R n × Mat R n) := (List.finRange n).map (fun i => (E i i0, E i0 i))
    refine ⟨sep, ?_, ?_⟩
    · -- `∑_i E i 0 * E 0 i = matOne`
      funext a b
      have heval : ∀ l : List (Mat R n), (listSum (matZero z n) (matAdd addR) l) a b =
          listSum z addR (l.map (fun X => X a b)) := fun l => by
        induction l with
        | nil => rfl
        | cons x xs ih => simp only [listSum, List.map, matAdd, ih]
      rw [heval, List.map_map, List.map_map, ← finSum_eq_listSum]
      have hterm : ∀ i : Fin n, (matMul z addR mulR (E i i0) (E i0 i)) a b =
          if i.1 == a.1 then (if a.1 == b.1 then o else z) else z := by
        intro i
        dsimp only [matMul, E]
        have hfn : (fun k : Fin n => mulR (if a.1 == i.1 && k.1 == i0.1 then o else z)
            (if k.1 == i0.1 && b.1 == i.1 then o else z)) =
            (fun k : Fin n => if k.1 == i0.1 then (if i.1 == a.1 then (if a.1 == b.1 then o else z) else z) else z) := by
          funext k
          by_cases hk : k.1 = i0.1
          · by_cases hi : i.1 = a.1
            · by_cases hab : a.1 = b.1
              · simp [hk, hi, hab]; exact mul_one _
              · have hba : ¬ b.1 = a.1 := fun h => hab h.symm
                simp [hk, hi, hab, hba]; exact mul_zero _
            · have hai : ¬ a.1 = i.1 := fun h => hi h.symm
              simp [hk, hi, hai]; exact zero_mul _
          · simp [hk]; exact zero_mul _
        rw [hfn, finSum_single hR_mod i0]
      change finSum z addR (fun i : Fin n => (matMul z addR mulR (E i i0) (E i0 i)) a b) = _
      simp_rw [hterm]
      exact finSum_single hR_mod a _
    · -- Separability identity: `∑_i B (A * E i 0) (E 0 i) = ∑_i B (E i 0) (E 0 i * A)`
      intro M zM addM negM smulM B hM hB A
      -- Express `A * E i 0 = ∑_k A k i • E k 0` and `E 0 i * A = ∑_k A i k • E 0 k`
      have hAE : ∀ i : Fin n, matMul z addR mulR A (E i i0) =
          listSum (matZero z n) (matAdd addR) ((List.finRange n).map (fun k => matSmul mulR (A k i) (E k i0))) := by
        intro i; funext a b
        have heval : ∀ l : List (Mat R n), (listSum (matZero z n) (matAdd addR) l) a b =
            listSum z addR (l.map (fun X => X a b)) := fun l => by
          induction l with
          | nil => rfl
          | cons x xs ih => simp only [listSum, List.map, matAdd, ih]
        rw [heval, List.map_map, ← finSum_eq_listSum]
        dsimp only [matMul, E, matSmul]
        have h1 : (fun k : Fin n => mulR (A a k) (if k.1 == i.1 && b.1 == i0.1 then o else z)) =
            (fun k : Fin n => if k.1 == i.1 then (if b.1 == i0.1 then A a i else z) else z) := by
          funext k
          by_cases hk : k.1 = i.1
          · have hki : k = i := Fin.ext hk
            subst hki; by_cases hb : b.1 = i0.1 <;> simp [hb]
            · exact mul_one _
            · exact mul_zero _
          · simp [hk]; exact mul_zero _
        have h2 : (fun k : Fin n => mulR (A k i) (if a.1 == k.1 && b.1 == i0.1 then o else z)) =
            (fun k : Fin n => if k.1 == a.1 then (if b.1 == i0.1 then A a i else z) else z) := by
          funext k
          by_cases hk : k.1 = a.1
          · have hka : k = a := Fin.ext hk
            subst hka; by_cases hb : b.1 = i0.1 <;> simp [hb]
            · exact mul_one _
            · exact mul_zero _
          · have hak : ¬ a.1 = k.1 := fun h => hk h.symm
            simp [hk, hak]; exact mul_zero _
        change finSum z addR (fun k : Fin n => mulR (A a k) (if k.1 == i.1 && b.1 == i0.1 then o else z)) =
          finSum z addR (fun k : Fin n => mulR (A k i) (if a.1 == k.1 && b.1 == i0.1 then o else z))
        rw [h1, h2, finSum_single hR_mod i, finSum_single hR_mod a]
      have hEA : ∀ i : Fin n, matMul z addR mulR (E i0 i) A =
          listSum (matZero z n) (matAdd addR) ((List.finRange n).map (fun k => matSmul mulR (A i k) (E i0 k))) := by
        intro i; funext a b
        have heval : ∀ l : List (Mat R n), (listSum (matZero z n) (matAdd addR) l) a b =
            listSum z addR (l.map (fun X => X a b)) := fun l => by
          induction l with
          | nil => rfl
          | cons x xs ih => simp only [listSum, List.map, matAdd, ih]
        rw [heval, List.map_map, ← finSum_eq_listSum]
        dsimp only [matMul, E, matSmul]
        have h1 : (fun k : Fin n => mulR (if a.1 == i0.1 && k.1 == i.1 then o else z) (A k b)) =
            (fun k : Fin n => if k.1 == i.1 then (if a.1 == i0.1 then A i b else z) else z) := by
          funext k
          by_cases hk : k.1 = i.1
          · have hki : k = i := Fin.ext hk
            subst hki; by_cases ha : a.1 = i0.1 <;> simp [ha]
            · exact one_mul _
            · exact zero_mul _
          · simp [hk]; exact zero_mul _
        have h2 : (fun k : Fin n => mulR (A i k) (if a.1 == i0.1 && b.1 == k.1 then o else z)) =
            (fun k : Fin n => if k.1 == b.1 then (if a.1 == i0.1 then A i b else z) else z) := by
          funext k
          by_cases hk : k.1 = b.1
          · have hkb : k = b := Fin.ext hk
            subst hkb; by_cases ha : a.1 = i0.1 <;> simp [ha]
            · exact mul_one _
            · exact mul_zero _
          · have hbk : ¬ b.1 = k.1 := fun h => hk h.symm
            simp [hk, hbk]; exact mul_zero _
        change finSum z addR (fun k : Fin n => mulR (if a.1 == i0.1 && k.1 == i.1 then o else z) (A k b)) =
          finSum z addR (fun k : Fin n => mulR (A i k) (if a.1 == i0.1 && b.1 == k.1 then o else z))
        rw [h1, h2, finSum_single hR_mod i, finSum_single hR_mod b]
      dsimp only [sep]
      rw [List.map_map, List.map_map, ← finSum_eq_listSum, ← finSum_eq_listSum]
      have hL : ∀ i : Fin n, B (matMul z addR mulR A (E i i0)) (E i0 i) =
          finSum zM addM (fun k : Fin n => smulM (A k i) (B (E k i0) (E i0 i))) := fun i => by
        rw [hAE i, listSum_map_linear hR hMat_mod hM (hB.2 (E i0 i)), List.map_map, ← finSum_eq_listSum]
        congr 1; funext k; exact (hB.2 (E i0 i)).2 (A k i) (E k i0)
      have hR' : ∀ k : Fin n, B (E k i0) (matMul z addR mulR (E i0 k) A) =
          finSum zM addM (fun i : Fin n => smulM (A k i) (B (E k i0) (E i0 i))) := fun k => by
        rw [hEA k, listSum_map_linear hR hMat_mod hM (hB.1 (E k i0)), List.map_map, ← finSum_eq_listSum]
        congr 1; funext i; exact (hB.1 (E k i0)).2 (A k i) (E i0 i)
      change finSum zM addM (fun i : Fin n => B (matMul z addR mulR A (E i i0)) (E i0 i)) =
        finSum zM addM (fun k : Fin n => B (E k i0) (matMul z addR mulR (E i0 k) A))
      simp_rw [hL, hR']
      exact finSum_comm hM _

private lemma part3b
    (R : Type) (z o : R) (addR : R → R → R) (negR : R → R) (mulR : R → R → R)
    (hR : IsCommRing R z o addR negR mulR) (hnt : o ≠ z) :
    IsDGAlgebra R o addR negR mulR (DualNum R) (dnZero z) (dnOne z o)
      (dnAdd addR) (dnNeg negR) (dnSmul mulR) (dnMul addR mulR)
      (fun _ => dnZero z) (fun k u => k = 0 ∨ u = dnZero z) id (fun _ => dnZero z) ∧
    (∃ basis : List (DualNum R × (DualNum R → R)),
      HasFiniteDualBasis (dnZero z) (dnAdd addR) (dnSmul mulR) addR mulR basis) ∧
    (∀ sep : List (DualNum R × DualNum R),
      ¬ HasSeparabilityIdempotent o addR mulR (dnZero z) (dnOne z o) (dnAdd addR)
          (dnSmul mulR) (dnMul addR mulR) sep) := by
  let : CommRing R := toCommRing hR
  have hDN_mod : IsRModule R o addR mulR (DualNum R) (dnZero z) (dnAdd addR) (dnNeg negR) (dnSmul mulR) := by
    refine ⟨fun u v w => Prod.ext (hR.1 _ _ _) (hR.1 _ _ _),
            fun u v => Prod.ext (hR.2.1 _ _) (hR.2.1 _ _),
            fun u => Prod.ext (hR.2.2.1 _) (hR.2.2.1 _),
            fun u => Prod.ext (hR.2.2.2.1 _) (hR.2.2.2.1 _),
            fun a u v => Prod.ext (hR.2.2.2.2.2.2.2 _ _ _) (hR.2.2.2.2.2.2.2 _ _ _),
            fun a b u => Prod.ext (by change (a + b) * u.1 = a * u.1 + b * u.1; ring)
                                  (by change (a + b) * u.2 = a * u.2 + b * u.2; ring),
            fun a b u => Prod.ext (hR.2.2.2.2.1 _ _ _) (hR.2.2.2.2.1 _ _ _),
            fun u => Prod.ext (hR.2.2.2.2.2.2.1 _) (hR.2.2.2.2.2.2.1 _)⟩
  have hDN_bil : IsRBilinear (dnAdd addR) (dnSmul mulR) (dnAdd addR) (dnSmul mulR)
      (dnAdd addR) (dnSmul mulR) (dnMul addR mulR) := by
    refine ⟨fun u => ⟨fun v w => Prod.ext (by change u.1 * (v.1 + w.1) = u.1 * v.1 + u.1 * w.1; ring)
                        (by change u.1 * (v.2 + w.2) + u.2 * (v.1 + w.1) = (u.1 * v.2 + u.2 * v.1) + (u.1 * w.2 + u.2 * w.1); ring),
                      fun c v => Prod.ext (by change u.1 * (c * v.1) = c * (u.1 * v.1); ring)
                        (by change u.1 * (c * v.2) + u.2 * (c * v.1) = c * (u.1 * v.2 + u.2 * v.1); ring)⟩,
            fun v => ⟨fun u w => Prod.ext (by change (u.1 + w.1) * v.1 = u.1 * v.1 + w.1 * v.1; ring)
                        (by change (u.1 + w.1) * v.2 + (u.2 + w.2) * v.1 = (u.1 * v.2 + u.2 * v.1) + (w.1 * v.2 + w.2 * v.1); ring),
                      fun c u => Prod.ext (by change (c * u.1) * v.1 = c * (u.1 * v.1); ring)
                        (by change (c * u.1) * v.2 + (c * u.2) * v.1 = c * (u.1 * v.2 + u.2 * v.1); ring)⟩⟩
  have hDN_alg : IsRAlgebra R o addR mulR (DualNum R) (dnZero z) (dnOne z o) (dnAdd addR) (dnNeg negR)
      (dnSmul mulR) (dnMul addR mulR) :=
    ⟨hDN_mod, hDN_bil,
     fun u v w => Prod.ext (by change u.1 * v.1 * w.1 = u.1 * (v.1 * w.1); ring)
       (by change (u.1 * v.1) * w.2 + (u.1 * v.2 + u.2 * v.1) * w.1 = u.1 * (v.1 * w.2 + v.2 * w.1) + u.2 * (v.1 * w.1); ring),
     fun u => Prod.ext (one_mul _) (by change 1 * u.2 + 0 * u.1 = u.2; ring),
     fun u => Prod.ext (mul_one _) (by change u.1 * 0 + u.2 * 1 = u.2; ring)⟩
  let : AddCommGroup (DualNum R) := toAddCommGroup hDN_mod
  let : Module R (DualNum R) := toModule hR hDN_mod
  have hsmul0 : ∀ a : R, dnSmul mulR a (dnZero z) = dnZero z := fun a => Prod.ext (mul_zero a) (mul_zero a)
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨hDN_alg,
      ⟨fun _ _ => (hDN_mod.2.2.1 _).symm, fun a _ => (hsmul0 a).symm⟩,
      fun _ => rfl, fun _ => Or.inr rfl,
      fun m x y hx hy => by rcases hx with rfl | rfl; exact Or.inl rfl; rcases hy with rfl | rfl; exact Or.inl rfl; exact Or.inr (hDN_mod.2.2.1 _),
      fun m a x hx => by rcases hx with rfl | rfl; exact Or.inl rfl; exact Or.inr (hsmul0 a),
      Or.inl rfl, fun _ _ _ => Or.inr rfl,
      fun m k x y hx hy => by
        rcases hx with rfl | rfl
        · rcases hy with rfl | rfl; exact Or.inl rfl; exact Or.inr (rlinear_zero hR hDN_mod hDN_mod (hDN_bil.1 x))
        · exact Or.inr (rlinear_zero hR hDN_mod hDN_mod (hDN_bil.2 y)),
      fun m x y _ => by
        have h1 := rlinear_zero hR hDN_mod hDN_mod (hDN_bil.2 y)
        have h2 := rlinear_zero hR hDN_mod hDN_mod (hDN_bil.1 x)
        dsimp only; rw [h1, h2, hsmul0, hDN_mod.2.2.1],
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩,
      ⟨fun _ _ => (hDN_mod.2.2.1 _).symm, fun a _ => (hsmul0 a).symm⟩,
      fun x => by dsimp only [id]; exact Prod.ext (add_zero x.1) (add_zero x.2),
      fun _ => ⟨rfl, rfl⟩,
      fun _ _ _ _ => ⟨rfl, rfl⟩,
      fun k x hx hk => by rcases hx with rfl | rfl; simp at hk; exact ⟨rfl, rfl⟩,
      fun x y => ⟨by
          have h1 := rlinear_zero hR hDN_mod hDN_mod (hDN_bil.2 (dnZero z))
          dsimp only [id]; rw [h1]; exact Prod.ext (add_zero _).symm (add_zero _).symm,
        by
          have h1 := rlinear_zero hR hDN_mod hDN_mod (hDN_bil.1 x)
          have h2 := rlinear_zero hR hDN_mod hDN_mod (hDN_bil.2 y)
          dsimp only [id]; rw [h1, h2]; exact (hDN_mod.2.2.1 _).symm⟩,
      fun _ => ⟨rfl, rfl⟩,
      fun x y => by
        have h1 := rlinear_zero hR hDN_mod hDN_mod (hDN_bil.2 y)
        have h2 := rlinear_zero hR hDN_mod hDN_mod (hDN_bil.1 x)
        have h3 := rlinear_zero hR hDN_mod hDN_mod (hDN_bil.2 (dnZero z))
        dsimp only [id]; rw [h1, h2, h3]
        exact Prod.ext (by change (0 : R) = 0 + (0 + -0); ring) (by change (0 : R) = 0 + (0 + -0); ring)⟩
  · -- 2-element dual basis `[((1, 0), Prod.fst), ((0, 1), Prod.snd)]`
    refine ⟨[((o, z), Prod.fst), ((z, o), Prod.snd)], ?_, ?_⟩
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    · intro u
      simp only [List.map, listSum]
      apply Prod.ext
      · change u.1 * 1 + (u.2 * 0 + 0) = u.1; ring
      · change u.1 * 0 + (u.2 * 1 + 0) = u.2; ring
  · -- Not smooth: use Part 2 with `D(a, b) = (0, b)`!
    intro sep hsep
    have hBi : IsABimodule o addR mulR (dnOne z o) (dnAdd addR) (dnSmul mulR) (dnMul addR mulR)
        (dnZero z) (dnAdd addR) (dnNeg negR) (dnSmul mulR) (dnMul addR mulR) (dnMul addR mulR) :=
      ⟨hDN_mod, hDN_bil, hDN_bil, hDN_alg.2.2.1, hDN_alg.2.2.2.1,
       fun m a b => (hDN_alg.2.2.1 m a b).symm, hDN_alg.2.2.2.2,
       fun a m b => (hDN_alg.2.2.1 a m b).symm⟩
    let D : DualNum R → DualNum R := fun u => (z, u.2)
    have hD : IsDerivation (dnAdd addR) (dnSmul mulR) (dnMul addR mulR)
        (dnAdd addR) (dnSmul mulR) (dnMul addR mulR) (dnMul addR mulR) D := by
      refine ⟨⟨fun u v => Prod.ext (by change (0 : R) = 0 + 0; ring) rfl,
               fun a u => Prod.ext (by change (0 : R) = a * 0; ring) rfl⟩,
              fun u v => Prod.ext (by change (0 : R) = u.1 * 0 + 0 * v.1; ring)
                (by change u.1 * v.2 + u.2 * v.1 = (u.1 * v.2 + u.2 * 0) + (0 * v.2 + u.2 * v.1); ring)⟩
    rcases (part2 R z o addR negR mulR (DualNum R) (dnZero z) (dnOne z o) (dnAdd addR) (dnNeg negR)
      (dnSmul mulR) (dnMul addR mulR) hR hDN_alg).2 sep hsep (DualNum R) (dnZero z) (dnAdd addR)
      (dnNeg negR) (dnSmul mulR) (dnMul addR mulR) (dnMul addR mulR) D hBi hD with ⟨m, hm⟩
    have h1 := congrArg Prod.snd (hm (z, o))
    change (1 : R) = (0 * m.2 + 1 * m.1) + -(m.1 * 1 + m.2 * 0) at h1
    have h2 : (0 * m.2 + 1 * m.1) + -(m.1 * 1 + m.2 * 0) = (0 : R) := by ring
    rw [h2] at h1
    exact hnt h1

private lemma part3c
    (R : Type) (z o : R) (addR : R → R → R) (negR : R → R) (mulR : R → R → R)
    (hR : IsCommRing R z o addR negR mulR) (hnt : o ≠ z) :
    (∀ (P : BiPoly R z),
      (∀ i j, biMulXSubYFn z addR negR P.1 i j = z) → ∀ i j, P.1 i j = z) ∧
    (∀ (P : BiPoly R z) (k : Nat),
      biDiagCoeff z addR (biMulXSubYFn z addR negR P.1) k = z) ∧
    (∀ (Q : BiPoly R z),
      (∀ k : Nat, biDiagCoeff z addR Q.1 k = z) →
      ∃ P : BiPoly R z, ∀ i j : Nat, biMulXSubYFn z addR negR P.1 i j = Q.1 i j) ∧
    (∀ (addP : Poly R z → Poly R z → Poly R z) (smulP : R → Poly R z → Poly R z),
      (∀ p q, addP (Quot.mk (PolyRel z) p) (Quot.mk (PolyRel z) q) =
        Quot.mk (PolyRel z) (polyAddList addR p q)) →
      (∀ a p, smulP a (Quot.mk (PolyRel z) p) =
        Quot.mk (PolyRel z) (polySmulList mulR a p)) →
      ∀ (basis : List (Poly R z × (Poly R z → R))),
        ¬ HasFiniteDualBasis (Quot.mk (PolyRel z) []) addP smulP addR mulR basis) := by
  let : CommRing R := toCommRing hR
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Injectivity of `(x - y) * _`
    intro P hP i j
    induction j generalizing i with
    | zero => exact hP (i + 1) 0
    | succ j ih =>
        have h1 : P.1 i (j + 1) + -(P.1 (i + 1) j) = 0 := hP (i + 1) (j + 1)
        rw [ih (i + 1)] at h1
        change P.1 i (j + 1) + -(0 : R) = 0 at h1
        have h2 : P.1 i (j + 1) + -(0 : R) = P.1 i (j + 1) := by ring
        rwa [h2] at h1
  · -- `mu ((x - y) * P) = 0` (telescoping sum)
    intro P k
    cases k with
    | zero => rfl
    | succ k =>
        unfold biDiagCoeff
        -- Show `natSum (fun r => biMulXSubYFn P r (k + 1 - r)) m = -P.1 m (k - m)` for `m ≤ k`
        have htele : ∀ m : Nat, m ≤ k →
            natSum z addR (fun r => biMulXSubYFn z addR negR P.1 r (k + 1 - r)) m = negR (P.1 m (k - m)) := by
          intro m hm
          induction m with
          | zero => rfl
          | succ m ih =>
              dsimp only [natSum]
              rw [ih (Nat.le_of_succ_le hm)]
              have hsub : k + 1 - (m + 1) = (k - (m + 1)) + 1 := by omega
              have hsub2 : k - m = (k - (m + 1)) + 1 := by omega
              rw [hsub, hsub2]
              dsimp only [biMulXSubYFn]
              change -P.1 m (k - (m + 1) + 1) + (P.1 m (k - (m + 1) + 1) + -P.1 (m + 1) (k - (m + 1))) =
                -P.1 (m + 1) (k - (m + 1))
              ring
        dsimp only [natSum]
        rw [htele k (Nat.le_refl k), Nat.sub_self, Nat.sub_self]
        dsimp only [biMulXSubYFn]
        change -P.1 k 0 + P.1 k 0 = 0; ring
  · -- Exactness: `mu Q = 0 → ∃ P, (x - y) * P = Q`
    intro Q hQ
    let Pfn : Nat → Nat → R := fun i j => negR (natSum z addR (fun r => Q.1 r (i + j + 1 - r)) i)
    have hP_supp : ∃ D : Nat, ∀ i j : Nat, D < i + j → Pfn i j = z := by
      rcases Q.2 with ⟨D, hD⟩
      refine ⟨D, fun i j hij => ?_⟩
      dsimp only [Pfn]
      have hzero : ∀ m : Nat, m ≤ i → natSum z addR (fun r => Q.1 r (i + j + 1 - r)) m = z := by
        intro m hm
        induction m with
        | zero => exact hD 0 (i + j + 1) (by omega)
        | succ m ih =>
            dsimp only [natSum]
            rw [ih (Nat.le_of_succ_le hm), hD (m + 1) (i + j + 1 - (m + 1)) (by omega)]
            exact hR.2.2.1 z
      rw [hzero i (Nat.le_refl i)]
      change -(0 : R) = 0; ring
    refine ⟨⟨Pfn, hP_supp⟩, fun i j => ?_⟩
    cases i with
    | zero =>
        cases j with
        | zero => exact (hQ 0).symm
        | succ j =>
            dsimp only [biMulXSubYFn, Pfn, natSum]
            rw [Nat.zero_add, Nat.sub_zero]
            change -(-(Q.1 0 (j + 1))) = Q.1 0 (j + 1); ring
    | succ i =>
        cases j with
        | zero =>
            dsimp only [biMulXSubYFn, Pfn]
            have h1 := hQ (i + 1)
            unfold biDiagCoeff at h1
            dsimp only [natSum] at h1
            rw [Nat.sub_self] at h1
            have hsum_eq : natSum z addR (fun r => Q.1 r (i + 0 + 1 - r)) i =
                natSum z addR (fun r => Q.1 r (i + 1 - r)) i := by rfl
            rw [hsum_eq]
            change -(natSum z addR (fun r => Q.1 r (i + 1 - r)) i) = Q.1 (i + 1) 0
            change natSum z addR (fun r => Q.1 r (i + 1 - r)) i + Q.1 (i + 1) 0 = 0 at h1
            exact (eq_neg_of_add_eq_zero_right h1).symm
        | succ j =>
            dsimp only [biMulXSubYFn, Pfn]
            have hidx : i + (j + 1) + 1 = (i + 1) + j + 1 := by omega
            rw [hidx]
            dsimp only [natSum]
            have hsub : i + 1 + j + 1 - (i + 1) = j + 1 := by omega
            rw [hsub]
            change -(natSum z addR (fun r => Q.1 r (i + 1 + j + 1 - r)) i) +
              -(-(natSum z addR (fun r => Q.1 r (i + 1 + j + 1 - r)) i + Q.1 (i + 1) (j + 1))) =
              Q.1 (i + 1) (j + 1)
            ring
  · -- `R[x]` has no finite dual basis
    intro addP smulP haddP hsmulP basis hbasis
    -- Well-defined coefficient extraction `evalCoeff : Poly R z → Nat → R`
    let evalCoeff : Poly R z → Nat → R :=
      fun p n => Quot.lift (fun l => polyCoeff z l n) (fun _ _ h => h n) p
    have heval_add : ∀ x y n, evalCoeff (addP x y) n = addR (evalCoeff x n) (evalCoeff y n) := by
      intro x y n
      induction x using Quot.ind with | _ l1 =>
      induction y using Quot.ind with | _ l2 =>
      rw [haddP]
      change polyCoeff z (polyAddList addR l1 l2) n = addR (polyCoeff z l1 n) (polyCoeff z l2 n)
      induction l1 generalizing l2 n with
      | nil =>
          dsimp only [polyAddList, polyCoeff]
          exact (hR.2.2.1 _).symm
      | cons a l1 ih =>
          cases l2 with
          | nil =>
              dsimp only [polyAddList, polyCoeff]
              change polyCoeff z (a :: l1) n = polyCoeff z (a :: l1) n + 0; exact (add_zero _).symm
          | cons b l2 =>
              cases n with
              | zero => rfl
              | succ n => exact ih n l2
    have heval_smul : ∀ a x n, evalCoeff (smulP a x) n = mulR a (evalCoeff x n) := by
      intro a x n
      induction x using Quot.ind with | _ l =>
      rw [hsmulP]
      change polyCoeff z (polySmulList mulR a l) n = mulR a (polyCoeff z l n)
      induction l generalizing n with
      | nil =>
          dsimp only [polySmulList, polyCoeff]
          exact (mul_zero a).symm
      | cons b l ih =>
          cases n with
          | zero => rfl
          | succ n => exact ih n
    have hcoeff_bound : ∀ p : Poly R z, ∃ N : Nat, ∀ k : Nat, N ≤ k → evalCoeff p k = z := by
      intro p
      induction p using Quot.ind with | _ l =>
      refine ⟨l.length, fun k hk => ?_⟩
      change polyCoeff z l k = z
      induction l generalizing k with
      | nil => rfl
      | cons a l ih =>
          cases k with
          | zero => simp at hk
          | succ k => exact ih k (Nat.le_of_succ_le_succ hk)
    -- Uniform bound `N` for all `p ∈ basis`
    have hunif : ∃ N : Nat, ∀ p ∈ basis, evalCoeff p.1 N = z := by
      have hall : ∀ l : List (Poly R z × (Poly R z → R)), ∃ N : Nat, ∀ p ∈ l, ∀ k, N ≤ k → evalCoeff p.1 k = z := by
        intro l
        induction l with
        | nil => exact ⟨0, fun _ hp => False.elim (List.not_mem_nil hp)⟩
        | cons x xs ih =>
            rcases hcoeff_bound x.1 with ⟨N1, hN1⟩
            rcases ih with ⟨N2, hN2⟩
            refine ⟨max N1 N2, fun p hp k hk => ?_⟩
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact hN1 k (Nat.le_trans (Nat.le_max_left _ _) hk)
            · exact hN2 p hp' k (Nat.le_trans (Nat.le_max_right _ _) hk)
      rcases hall basis with ⟨N, hN⟩
      exact ⟨N, fun p hp => hN p hp N (Nat.le_refl N)⟩
    rcases hunif with ⟨N, hN⟩
    -- Construct `X^N` as `List.replicate N z ++ [o]`
    let monom : List R := List.replicate N z ++ [o]
    have hmonom_all : ∀ k, polyCoeff z (List.replicate k z ++ [o]) k = o := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => exact ih
    have hmonom : polyCoeff z monom N = o := hmonom_all N
    let xN : Poly R z := Quot.mk (PolyRel z) monom
    have hsum_zero : ∀ l : List (Poly R z × (Poly R z → R)),
        (∀ p ∈ l, evalCoeff p.1 N = z) →
        evalCoeff (listSum (Quot.mk (PolyRel z) []) addP (l.map (fun p => smulP (p.2 xN) p.1))) N = z := by
      intro l hl
      induction l with
      | nil => rfl
      | cons p ps ih =>
          simp only [List.map_cons, listSum]
          rw [heval_add, heval_smul, hl p (List.mem_cons_self ..),
            ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))]
          change p.2 xN * 0 + 0 = 0; ring
    have h1 := congrArg (fun p => evalCoeff p N) (hbasis.2 xN)
    have h2 : z = o := (hsum_zero basis hN).symm.trans (h1.trans hmonom)
    exact hnt h2.symm

end OMA_mo_233006

theorem OMA.solution : type_of% @OMA.S_mo_233006.main := by
  refine ⟨OMA_mo_233006.part1, OMA_mo_233006.part2, ?_⟩
  intro R z o addR negR mulR hR hnt
  exact ⟨OMA_mo_233006.part3a R z o addR negR mulR hR,
         OMA_mo_233006.part3b R z o addR negR mulR hR hnt,
         OMA_mo_233006.part3c R z o addR negR mulR hR hnt⟩
