import OMAReductions.R_mo_79272_R1

-- Credit: @evstki
open OMA.S_mo_79272
private def dualB (n : Nat) (K F : Mat n n) : Mat (n*2) (2*n) :=
  by
    exact matMul (matSwap 2 n) (matMul
      (fun i j => f17Mul 15 (f17Sum (fun a : Fin 8 => f17Sum (fun b : Fin 8 =>
        f17Mul (f17Pow 9 (a.val * b.val))
          (matKron (matPow fundMod.actK a.val) (matPow K b.val) i j)))))
      (matAdd (matId (2*n)) (matSmul 8 (matKron fundMod.actE F))))
private def dk : Mat 2 2 := fun i j => if i = j then if i = 0 then 9 else 2 else 0
private def df : Mat 2 2 := fun i j => if i = 0 ∧ j = 1 then 4 else 0
private def crossM (a b c : F17) : Mat 4 4 := fun i j =>
  match i.val, j.val with
  | 0,0 | 3,3 => a
  | 1,2 | 2,1 => b
  | 2,2 => c
  | _,_ => 0

private def bv : Mat 4 4 := u4sl2BraidMat fundMod fundMod
private def tv : Mat 2 2 := u4sl2TwistMat fundMod
private theorem braidV : u4sl2BraidMat fundMod fundMod = crossM 2 9 4 := by
  change bv = crossM 2 9 4
  funext i j; revert i j; decide +kernel

private theorem braidD : dualB 2 dk df = (fun i j => if i.val = 0 ∧ j.val = 3 then 16 else crossM 9 2 0 i j) := by
  funext i j; revert i j; decide +kernel

private theorem twistV : u4sl2TwistMat fundMod = matSmul 8 (matId 2) := by
  change tv = matSmul 8 (matId 2)
  funext i j; revert i j; decide +kernel
private theorem extH {X Y} {f g : U4Sl2Hom X Y} (h : f.mat = g.mat) : f = g := by
  cases f; cases g; congr

private theorem mulH {m k n a b c} {A : Mat m k} {B : Mat k n}
    {D : Mat a b} {E : Mat b c} (x : m = a) (y : k = b) (z : n = c)
    (p : HEq A D) (q : HEq B E) : HEq (matMul A B) (matMul D E) := by
  subst a b c; cases p; cases q; rfl

private theorem kronH {m k n l a b c d} {A : Mat m k} {B : Mat n l}
    {D : Mat a b} {E : Mat c d} (x : m = a) (y : k = b) (z : n = c) (w : l = d)
    (p : HEq A D) (q : HEq B E) : HEq (matKron A B) (matKron D E) := by
  subst a b c d; cases p; cases q; rfl

private theorem dualH {n} {K F : Mat n n} (h : n = 2)
    (p : HEq K dk) (q : HEq F df) : HEq (dualB n K F) (dualB 2 dk df) := by
  subst n; cases p; cases q; rfl

private def scalar (x : F17) : Mat 1 1 := fun _ _ => x
private theorem units (X : U4Sl2Mod) (h : X = trivMod) :
    ∃ s : F17 → U4Sl2Hom X X, (∀ x, HEq (s x).mat (scalar x)) ∧
      ∀ t, ∃ x, s x = t := by
  subst X
  have k : ∀ x, matMul (scalar x) (matId 1) = matMul (matId 1) (scalar x) := by
    intro x; funext i j; revert x i j; decide +kernel
  have z : ∀ x, matMul (scalar x) (matZero 1 1) = matMul (matZero 1 1) (scalar x) := by
    intro x; funext i j; revert x i j; decide +kernel
  refine ⟨fun x => ⟨scalar x, k x, z x, z x⟩, fun _ => HEq.rfl, ?_⟩
  intro t
  refine ⟨t.mat (0 : Fin 1) (0 : Fin 1), extH ?_⟩
  funext i j
  have e : ∀ a : Fin 1, a = 0 := by decide
  rw [e i, e j]; rfl

private def entry (f : U4Sl2Hom fundMod fundMod) := f.mat (0 : Fin 2) (0 : Fin 2)

private theorem schur (f : U4Sl2Hom fundMod fundMod) :
    f.mat = matSmul (entry f) (matId 2) := by
  let A : Mat 2 2 := f.mat
  have e (i j : Fin 2) := congrFun (congrFun f.commE i) j
  have g := congrFun (congrFun f.commF (0 : Fin 2)) (0 : Fin 2)
  have a := e 0 0
  have b := e 0 1
  have r : ∀ x, f17Mul x 1 = x ∧ f17Mul 1 x = x ∧ f17Mul x 0 = 0 ∧
      f17Mul 0 x = 0 ∧ f17Add 0 x = x ∧ f17Add x 0 = x := by decide
  change f17Add (f17Add 0 (f17Mul (A 0 0) 0)) (f17Mul (A 0 1) 0) =
    f17Add (f17Add 0 (f17Mul 0 (A 0 0))) (f17Mul 1 (A 1 0)) at a
  change f17Add (f17Add 0 (f17Mul (A 0 0) 1)) (f17Mul (A 0 1) 0) =
    f17Add (f17Add 0 (f17Mul 0 (A 0 1))) (f17Mul 1 (A 1 1)) at b
  change f17Add (f17Add 0 (f17Mul (A 0 0) 0)) (f17Mul (A 0 1) 1) =
    f17Add (f17Add 0 (f17Mul 0 (A 0 0))) (f17Mul 0 (A 1 0)) at g
  simp only [r] at a b g
  have two : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  change A = matSmul (A 0 0) (matId 2)
  funext i j
  rcases two i with rfl | rfl <;> rcases two j with rfl | rfl
  · exact (r _).1.symm
  · exact g.trans (r _).2.2.1.symm
  · exact a.symm.trans (r _).2.2.1.symm
  · exact b.symm.trans (r _).1.symm

private theorem inverseV (A : Mat 2 2) (h : matMul (matSmul 8 (matId 2)) A = matId 2) :
    A = matSmul 15 (matId 2) := by
  have check : ∀ (i j : Fin 2) (x y : F17),
      f17Add (f17Add 0 (f17Mul (matSmul 8 (matId 2) i 0) x))
        (f17Mul (matSmul 8 (matId 2) i 1) y) = matId 2 i j →
      (if i = 0 then x else y) = matSmul 15 (matId 2) i j := by decide +kernel
  funext i j
  have p := check i j (A 0 j) (A 1 j) (congrFun (congrFun h i) j)
  have two : ∀ t : Fin 2, t = 0 ∨ t = 1 := by decide
  rcases two i with rfl | rfl <;> exact p

private def re : Mat 1 4 := fun _ j => if j = 0 then 4 else if j = 3 then 13 else 0
private def co : Mat 4 1 := u4sl2CoevMat fundMod
private def partialV (A : Mat 4 4) : Mat 2 2 :=
  matMul (matId 2) (matMul (matKron (matId 2) re)
    (matMul (matId 8) (matMul (matKron A (matId 2))
      (matMul (matId 8) (matMul (matKron (matId 2) co) (matId 2))))))

theorem OMA.solution : OMA.R_mo_79272_R1.H2 := by
  intro C hp
  obtain ⟨hu, ht, hd, hb, hw, he, hc, hi, hm, hk, ha, hl, hr, hdual⟩ := hp
  have u : C.unitObj.dim = 1 := congrArg U4Sl2Mod.dim hu
  have d : (C.dual fundMod).dim = 2 := hd _
  have t : (C.tensorObj fundMod fundMod).dim = 4 := ht _ _
  have mul {X Y Z : U4Sl2Mod} {g : U4Sl2Hom Y Z} {f : U4Sl2Hom X Y}
      {m k n} {A : Mat m k} {B : Mat k n}
      (p : HEq g.mat A) (q : HEq f.mat B) (x : Z.dim = m) (y : Y.dim = k) (z : X.dim = n) :
      HEq (C.comp g f).mat (matMul A B) :=
    (heq_of_eq (hm g f)).trans (mulH x y z p q)
  have kron {X Y Z W : U4Sl2Mod} {f : U4Sl2Hom X Y} {g : U4Sl2Hom Z W}
      {m k n l} {A : Mat m k} {B : Mat n l}
      (p : HEq f.mat A) (q : HEq g.mat B) (x : Y.dim = m) (y : X.dim = k)
      (z : W.dim = n) (w : Z.dim = l) :
      HEq (C.tensorHom f g).mat (matKron A B) :=
    (hk f g).trans (kronH x y z w p q)
  have idV : HEq (C.id fundMod).mat (matId 2) := heq_of_eq (hi _)
  have ident (X : U4Sl2Mod) {n} (h : X.dim = n) : HEq (C.id X).mat (matId n) := by
    subst n; exact heq_of_eq (hi _)
  have idD := ident _ d
  have idT := ident _ t
  have tw := (hw fundMod).trans twistV
  have inv := congrArg U4Sl2Hom.mat (C.twist fundMod).hom_inv
  rw [hm, tw, hi] at inv
  have neg := inverseV _ inv
  have K : (fun i j : Fin 2 => matPow fundMod.actK 7 j i) = dk := by
    funext i j; revert i j; decide +kernel
  have F : (fun i j : Fin 2 => f17Neg (matMul (matPow fundMod.actK 2) fundMod.actF j i)) = df := by
    funext i j; revert i j; decide +kernel
  have bd : HEq (C.braid fundMod (C.dual fundMod)).hom.mat (dualB 2 dk df) :=
    (hb _ _).trans (dualH d ((hdual fundMod).1.trans (heq_of_eq K))
      ((hdual fundMod).2.2.trans (heq_of_eq F)))
  have vd : (C.tensorObj fundMod (C.dual fundMod)).dim = 4 := by rw [ht, d]; rfl
  have dv : (C.tensorObj (C.dual fundMod) fundMod).dim = 4 := by rw [ht, d]; rfl
  have rev : HEq (rightEv C fundMod).mat re := by
    have p := mul (he fundMod) (mul (bd.trans (heq_of_eq braidD))
      (kron (heq_of_eq tw) idD rfl rfl d d) dv vd vd) u dv vd
    refine p.trans (heq_of_eq ?_)
    change (matMul (u4sl2EvMat fundMod) (matMul (fun i j : Fin 4 => if i.val = 0 ∧ j.val = 3 then 16 else crossM 9 2 0 i j) (matKron (matSmul 8 (matId 2)) (matId 2)))) = re
    funext i j; revert i j; decide +kernel
  have cv : HEq (C.coev fundMod).mat co := hc _
  obtain ⟨s, hs, sur⟩ := units _ hu
  have act (x : F17) : (scalarAct C fundMod (s x) (C.id fundMod)).mat =
      matSmul x (matId 2) := by
    have l : (C.tensorObj C.unitObj fundMod).dim = 2 := by rw [ht, u]; rfl
    have p := mul (hl fundMod).1 (mul (kron (hs x) idV u u rfl rfl)
      (hl fundMod).2 l l rfl) rfl l rfl
    refine (eq_of_heq p).trans ?_
    clear p
    change matMul (matId 2) (matMul (matKron (scalar x) (matId 2)) (matId 2)) = matSmul x (matId 2)
    funext i j; revert x i j; decide +kernel
  refine ⟨⟨fun f => s (entry f), ?_, ?_⟩, ?_, ?_⟩
  · intro f
    exact extH ((act _).trans (schur f).symm)
  · intro a
    obtain ⟨x, rfl⟩ := sur a
    apply congrArg s
    unfold entry
    rw [act]
    revert x; decide +kernel
  · have zero : HEq (qdim C fundMod).mat (matZero 1 1) := by
      refine (mul rev (mul (kron idV idD rfl rfl d d) cv vd vd u) u vd u).trans (heq_of_eq ?_)
      funext i j; revert i j; decide +kernel
    intro a
    obtain ⟨x, rfl⟩ := sur a
    constructor
    · apply extH
      refine eq_of_heq ((mul (hs x) zero u u u).trans ((heq_of_eq ?_).trans zero.symm))
      funext i j; revert x i j; decide +kernel
    · apply extH
      refine eq_of_heq ((mul zero (hs x) u u u).trans ((heq_of_eq ?_).trans zero.symm))
      funext i j; revert x i j; decide +kernel
  · have r : (C.tensorObj fundMod C.unitObj).dim = 2 := by rw [ht, u]; rfl
    have l8 : (C.tensorObj (C.tensorObj fundMod fundMod) (C.dual fundMod)).dim = 8 := by
      rw [ht, t, d]
    have r8 : (C.tensorObj fundMod (C.tensorObj fundMod (C.dual fundMod))).dim = 8 := by
      rw [ht, vd]; rfl
    have ai := ha fundMod fundMod (C.dual fundMod)
    have ide : HEq (matId (fundMod.dim * fundMod.dim * (C.dual fundMod).dim)) (matId 8) := by
      rw [d]; rfl
    have ptr {f : U4Sl2Hom (C.tensorObj fundMod fundMod) (C.tensorObj fundMod fundMod)}
        {A : Mat 4 4} (p : HEq f.mat A) : (ptrRight C fundMod fundMod f).mat = partialV A :=
      eq_of_heq (mul (hr fundMod).1
        (mul (kron idV rev rfl rfl u vd)
          (mul (ai.1.trans ide)
            (mul (kron p idD t t d d)
              (mul (ai.2.trans ide)
                (mul (kron idV cv rfl rfl vd u) (hr fundMod).2 r8 r rfl)
                l8 r8 rfl) l8 l8 rfl) r8 l8 rfl) r r8 rfl) rfl r rfl)
    have b := (hb fundMod fundMod).trans (heq_of_eq braidV)
    have b2 := mul b (mul b idT t t t) t t t
    have b3 := mul b b2 t t t
    have h1 : entry (evalTangle11 C fundMod unknot0) = 1 := by
      change (C.id fundMod).mat (0 : Fin 2) (0 : Fin 2) = 1
      rw [hi]; rfl
    have h0 : entry (evalTangle11 C fundMod unlink2_0) = 0 := by
      exact (congrArg (fun A : Mat 2 2 => A 0 0) (ptr idT)).trans (by decide +kernel)
    have h15 : entry (evalTangle11 C fundMod hopfLink0) = 15 := by
      exact (congrArg (fun A : Mat 2 2 => A 0 0) (ptr b2)).trans (by decide +kernel)
    have h14 : entry (evalTangle11 C fundMod trefoil0) = 14 := by
      have n := heq_of_eq neg
      have p := mul (mul n (mul n n rfl rfl rfl) rfl rfl rfl)
        (heq_of_eq (ptr b3)) rfl rfl rfl
      exact (congrArg (fun A : Mat 2 2 => A 0 0) (eq_of_heq p)).trans (by decide +kernel)
    have sep {f g} {x y : F17} (a : entry f = x) (b' : entry g = y) (ne : x ≠ y) : f ≠ g :=
      fun e => ne (a.symm.trans ((congrArg entry e).trans b'))
    exact ⟨sep h1 h0 (by decide), sep h1 h15 (by decide), sep h1 h14 (by decide),
      sep h0 h15 (by decide), sep h0 h14 (by decide), sep h15 h14 (by decide)⟩
