import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1
import Mathlib

/-
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0 (SPDX-License-Identifier: Apache-2.0).
Adapted from merged upstream proofs in the open-math-agents repository
(https://github.com/lefttosolve2/open-math-agents).
-/

open SimpleGraph
open scoped Classical

namespace M3A9Dag

def half : ℕ := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowM : ℕ := 0xfffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffff
def colE : ℕ := 0x4000008000010000020000040000080000100000200000400000800001000002000004000008000010000020000040000080000100000200000400000800001
def colM : ℕ := 0x8000010000020000040000080000100000200000400000800001000002000004000008000010000020000040000080000100000200000400000800001000002000004000008000010000020000040000080000100000200000400000800001000002000004000008000010000020000040000080000100000200000400000800001

def force (N : ℕ) (k : ℕ → Bool) : Bool := Nat.rec (k 0) (fun m _ => k (Nat.succ m)) N
def cas {α : Type} (b : Bool) (x y : α) : α := Bool.rec y x b
def read (b c : ℕ) (k : ℕ → ℕ → Bool) : Bool :=
  force (Nat.mod c b) fun d => force (Nat.div c b) fun c => k d c

def no (a b : ℕ) : ℕ :=
  Nat.lor (Nat.shiftLeft 1 (Nat.add (Nat.mul 23 a) b)) (Nat.shiftLeft 1 (Nat.add (Nat.mul 23 b) a))
def ed (a b : ℕ) : ℕ := Nat.shiftLeft (no a b) 529
def clr (J d : ℕ) : ℕ := Nat.xor J (Nat.land J d)

def res (t u a b : ℕ) : ℕ := Nat.lor (clr t (no a b)) (clr u (ed a b))
def conv (J x y z : ℕ) : ℕ := Nat.lor (Nat.lor (clr J (no y z)) (ed x y)) (ed x z)
def auto (x y J : ℕ) : ℕ :=
  Nat.lor (clr J (Nat.lor
    (Nat.shiftLeft (Nat.mod (Nat.land (Nat.shiftRight J (Nat.add 529 (Nat.mul 23 x)))
      (Nat.shiftRight J (Nat.mul 23 y))) 8388608) (Nat.mul 23 y))
    (Nat.shiftLeft (Nat.land (Nat.land (Nat.shiftRight J (Nat.add 529 x)) (Nat.shiftRight J y)) colE) y)))
    (ed x y)

def dsw (m a b J : ℕ) : ℕ :=
  (fun d => Nat.xor J (Nat.xor (Nat.shiftLeft d a) (Nat.shiftLeft d b)))
    (Nat.land (Nat.xor (Nat.shiftRight J a) (Nat.shiftRight J b)) m)
def swp (a b J : ℕ) : ℕ :=
  cas (Nat.beq a b) J (dsw colM a b (dsw rowM (Nat.mul 23 a) (Nat.mul 23 b) J))
def relab (r m : ℕ) : ℕ → ℕ → (ℕ → ℕ → Bool) → Bool :=
  Nat.rec (fun c J k => k c J) (fun i ih c J k => read r c fun g c =>
    cas (Nat.beq g 0) (read (Nat.sub 23 i) c fun d c => force (swp i (Nat.add i d) J) fun J => ih c J k) (ih c J k)) m

def get (t : BinaryTree ℕ) : ℕ → (ℕ → Bool) → Bool :=
  BinaryTree.rec (fun _ _ => false) (fun s _ _ l r i k => cas (Nat.beq i 0) (k s) <|
    cas (Nat.beq (Nat.mod i 2) 0) (r (Nat.pred (Nat.div i 2)) k) (l (Nat.div i 2) k)) t
def put (J : ℕ) (t : BinaryTree ℕ) : ℕ → (BinaryTree ℕ → Bool) → Bool :=
  BinaryTree.rec (fun _ k => k (.node J .nil .nil)) (fun s a b l r i k => cas (Nat.beq i 0) (k (.node J a b)) <|
    cas (Nat.beq (Nat.mod i 2) 0) (r (Nat.pred (Nat.div i 2)) fun b => k (.node s a b)) <|
      l (Nat.div i 2) fun a => k (.node s a b)) t
def pop (st : List ℕ) (k : ℕ → List ℕ → Bool) : Bool := List.rec false (fun J st _ => k J st) st

def expl (x y f : ℕ) : ℕ → ℕ → (ℕ → ℕ → Bool) → Bool :=
  Nat.rec (fun c J k => k c J) (fun _ ih c J k => read 23 c fun z c =>
    force (conv J x y z) fun J => ih c J k) f
def pre (x y J : ℕ) (k : ℕ → Bool) : Bool := force (auto x y J) fun J => force (auto y x J) k
def cnt (e b f c : ℕ) (k : ℕ → ℕ → Bool) : Bool :=
  cas (Nat.beq f e) (read b c k) (k f c)

def copy (u x y a b t : ℕ) (k : ℕ → Bool) : Bool :=
  force (swp x a u) fun v => force (swp (cas (Nat.beq y a) x y) b v) fun v =>
    force (res t v a b) k
def targ (u x y f : ℕ) : ℕ → ℕ → (ℕ → ℕ → Bool) → Bool :=
  Nat.rec (fun c t k => k c t) (fun _ ih c t k => read 47 c fun d c =>
    cas (Nat.blt d 23) (copy u x y d y t fun t => ih c t k) <|
    cas (Nat.blt d 46) (copy u x y x (Nat.sub d 23) t fun t => ih c t k) <|
    read 23 c fun a c => read 23 c fun b c => copy u x y a b t fun t => ih c t k) f
def top (i : ℕ) : ℕ → ℕ → (ℕ → Bool) → Bool :=
  Nat.rec (fun _ d k => k d) (fun i ih J d k => force (Nat.shiftRight J (Nat.shiftLeft 1 i)) fun H =>
    cas (Nat.beq H 0) (ih J d k) (force (Nat.add d (Nat.shiftLeft 1 i)) fun d => ih H d k)) i
def pair (g c u t : ℕ) (k : ℕ → ℕ → ℕ → Bool) : Bool :=
  cas (Nat.beq g 1) (force (Nat.land (Nat.shiftRight u 529) (Nat.mod t half)) fun J => top 10 J 0 fun d =>
      read 23 d fun y d => read 23 d fun x _ => k x y c) (read 23 c fun x c => read 23 c fun y c => k x y c)

def clean (J z : ℕ) : Bool :=
  and (Nat.beq (Nat.land (Nat.shiftRight J (Nat.mul 23 z)) rowM) 0)
    (Nat.beq (Nat.land (Nat.shiftRight J z) colM) 0)
def cover (a b J i : ℕ) : ℕ → ℕ → (ℕ → ℕ → Bool) → Bool :=
  Nat.rec (fun c R k => k c R) (fun z ih c R k => read 4 c fun d c =>
    cas (Nat.beq d 0) (force (Nat.lor R (no a z)) fun R => ih c R k) <|
    cas (Nat.beq d 1) (force (Nat.lor R (no b z)) fun R => ih c R k) <|
    cas (Nat.beq d 2) (cas (clean J z) (ih c R k) false) <|
    cas (or (Nat.beq z a) (Nat.beq z b)) (ih c R k) false) i

def place (r m i c : ℕ) (st : List ℕ) (tr : BinaryTree ℕ) (ix : ℕ)
    (k : ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool) : Bool :=
  get tr i fun J => relab r m c J fun c J => k c (List.cons J st) tr ix
def opC (c : ℕ) (st : List ℕ) (tr : BinaryTree ℕ) (ix : ℕ)
    (k : ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool) : Bool :=
  pop st fun u st => pop st fun t st => read 56 c fun h c =>
  pair (Nat.mod (Nat.div h 4) 2) c u t fun x y c => pre x y u fun u =>
  cnt 1 23 (Nat.mod h 2) c fun f c => expl x y f c u fun c u =>
  cnt 1 23 (Nat.mod (Nat.div h 2) 2) c fun f c => expl y x f c u fun c u =>
  force (res t u x y) fun t => cnt 6 529 (Nat.div h 8) c fun f c =>
  targ u x y f c t fun c t => k c (List.cons t st) tr ix
def opM (c : ℕ) (st : List ℕ) (tr : BinaryTree ℕ) (ix : ℕ)
    (k : ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool) : Bool :=
  pop st fun u st => read 23 c fun a c => read 23 c fun b c => read 23 c fun w c =>
  pre a w u fun u => pre b w u fun u =>
  read 23 c fun f c => expl a w f c u fun c u => read 23 c fun f c => expl b w f c u fun c u =>
  force (clr (clr u (ed a w)) (ed b w)) fun J =>
  cas (and (clean J w) (and (not (Nat.beq a b)) (and (not (Nat.beq a w)) (not (Nat.beq b w)))))
    (cover a b J 23 c (Nat.lor J (no a b)) fun c R => k c (List.cons R st) tr ix) false
def opX (c : ℕ) (st : List ℕ) (tr : BinaryTree ℕ) (ix : ℕ)
    (k : ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool) : Bool :=
  read 4 c fun o c => cas (Nat.beq o 0)
      (pop st fun J _ => put J tr ix fun tr => force (Nat.succ ix) fun ix => k c st tr ix) <|
    cas (Nat.beq o 1) (pop st fun J st => read 23 c fun x c => read 23 c fun y c => read 23 c fun z c =>
      force (conv J x y z) fun J => k c (List.cons J st) tr ix) <|
    cas (Nat.beq o 2) (opM c st tr ix k) (pop st fun _ st => k c st tr ix)
def step (P m c : ℕ) (st : List ℕ) (tr : BinaryTree ℕ) (ix : ℕ)
    (k : ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool) : Bool :=
  read 4 c fun o c => cas (Nat.beq o 0) (read P c fun i c => place 1 m i c st tr ix k) <|
    cas (Nat.beq o 1) (opC c st tr ix k) <|
    cas (Nat.beq o 2) (read ix c fun i c => place 2 22 i c st tr ix k) (opX c st tr ix k)
def run (P m f : ℕ) : ℕ → List ℕ → BinaryTree ℕ → ℕ → (ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool) → Bool :=
  Nat.rec (fun _ _ _ _ _ => false) (fun _ ih c st tr ix k => cas (Nat.beq c 1) (k c st tr ix) <|
    step P m c st tr ix fun c st tr ix => ih c st tr ix k) f
def runs (P m : ℕ) (cs : List ℕ) : List ℕ → BinaryTree ℕ → ℕ → (List ℕ → Bool) → Bool :=
  List.rec (fun st _ _ k => k st) (fun c _ ih st tr ix k =>
    run P m 400 c st tr ix fun _ st tr ix => ih st tr ix k) cs
def load (l : List ℕ) : BinaryTree ℕ → ℕ → (BinaryTree ℕ → ℕ → Bool) → Bool :=
  List.rec (fun tr ix k => k tr ix) (fun J _ ih tr ix k => force J fun J => put J tr ix fun tr =>
    force (Nat.succ ix) fun ix => ih tr ix k) l
def check (P m : ℕ) (S cs rs : List ℕ) : Bool :=
  load S .nil 0 fun tr ix => runs P m cs [] tr ix fun st =>
    List.isEqv st rs fun s r => Nat.beq (Nat.lor s r) r

def Imp (C : SimpleGraph (Fin 23)) (F : ℕ → Prop) (J : ℕ) : Prop := ¬ ∃ f : Fin 23 ≃ Fin 23,
  (∀ x y : Fin 23, J.testBit (23 * x + y) = true → ¬ C.Adj (f x) (f y)) ∧
  (∀ x y : Fin 23, J.testBit (529 + (23 * x + y)) = true → C.Adj (f x) (f y)) ∧
  (∀ p < 0, ∀ y : Fin 23, J.testBit (2 * 529 + (23 * p + y)) = true → True) ∧
  ∀ p, J.testBit (2 * 529 + 23 * 0 + p) = true → F p

theorem check_sound {C : SimpleGraph (Fin 23)} (hC : C.CliqueFree 3)
    (hM : ∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) {F : ℕ → Prop} {S cs rs : List ℕ}
    (hS : ∀ J ∈ S, Imp C F J) (h : check 1 12 S cs rs = true) : ∀ J ∈ rs, Imp C F J :=
  M3A9DagSound.sound (n := 23) (q := 529) (r := 0) (w := 8388608) (half := half) (v := 47) (s := 10) (h₀ := 56) (fuel := 400) (rowM := rowM) (colE := colE) (colM := colM) (by norm_num) (by norm_num) (by norm_num)
    C hC hM (fun _ _ => True) F (Imp C F) (fun _ => Iff.rfl)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (force := force) (fun _ => rfl) (fun _ _ => rfl) (cas := cas) (fun _ _ => rfl) (fun _ _ => rfl)
    (read := read) (fun _ _ _ => rfl)
    (no := no) (ed := ed) (clr := clr) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (res := res) (conv := conv) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (auto := auto) (fun _ _ _ => rfl)
    (dsw := dsw) (fun _ _ _ _ => rfl) (swp := swp) (fun _ _ _ => rfl)
    (relab := relab) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (get := get) (fun _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (put := put) (fun _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (pop := pop) (fun _ => rfl) (fun _ _ _ => rfl)
    (expl := expl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (pre := pre) (fun _ _ _ _ => rfl)
    (cnt := cnt) (fun _ _ _ _ _ => rfl) (copy := copy) (fun _ _ _ _ _ _ _ => rfl)
    (targ := targ) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl)
    (top := top) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (pair := pair) (fun _ _ _ _ _ => rfl)
    (clean := clean) (fun _ _ => rfl) (cover := cover) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl)
    (place := place) (fun _ _ _ _ _ _ _ _ => rfl) (opC := opC) (opM := opM) (opX := opX)
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (l := 22) (by norm_num)
    (step := step) (fun _ _ _ _ _ _ _ => rfl) (run := run) (fun _ _ _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ _ _ => rfl) (runs := runs) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ => rfl)
    (load := load) (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (check := check) (fun _ _ _ _ _ => rfl)
    (by norm_num) hS h

end M3A9Dag


section LeafData

private def T_st : ℕ := 0xfee002efc0067f800cbf001e760028b4007e6800f82000fc2003d80007c8000fe8
private def N_st : ℕ := 0xff8002ff0006fe000efc001ef8003ef0007ee000fec001fe8003fe
private def K_st : ℕ := 0x7fc000ff8001ff001c0000380000700000e00001c0000380000700000e00001c00000000000000000000000000000000000000000000000000000000000000000000c00002800006000000ff0002fe0006fc000ef8001ef0003ee0007ec000fe8001fe

private def P_0 : ℕ := 0x40000000000000000000000000000000000000000000000000000000000003fe0007fc0000000000000300000600000c0000180000300000600000c00001800003000000000000000000000000000000000000000000000000000000000000000800002000000ff8002ff8006ff000efe001efc003ef8007ef000fee001fec003fe8003fe
private def P_1 : ℕ := 0x80000000000000000000000000000000000000000000000000000000000003fe0007fc0000000000000300000600000c0000180000300000600000c00001800003000000000000000000000000000000000000000000000000000000000000000800002000000ff0002ff8006ff000efe001efc003ef8007ef000fee001fec001fe8003fe
private def P_2 : ℕ := 0x100000000000000000000000000000000000000000000000000000000000003fe0007fc0000000000000300000600000c0000180000300000600000c00001800003000000000000000000000000000000000000000000000000000000000000000800002000000ff4002ff0006ff000efe001efc003ef8007ef000fee001fec001fe8005fe
private def P_3 : ℕ := 0x200000000000000000000000000000000000000000000000000000000000003fe0007fc0000000000000300000600000c0000180000300000600000c00001800003000000000000000000000000000000000000000000000000000000000000000800002000000ff8002ff0006ff000efe001efc003ef8007ef000fee001fec003fe8001fe
private def P_4 : ℕ := 0x400000000000000000000000000000000000000000000000000000000000003fe0007fc0000000000000300000600000c0000180000300000600000c00001800003000000000000000000000000000000000000000000000000000000000000000800002000000fe0002ff8006ff000efe001efc003ef8007ef000fee000fec001fe8003fe
private def P_5 : ℕ := 0x800000000000000000000000000000000000000000000000000000000000003fe0007fc0000000000000300000600000c0000180000300000600000c00001800003000000000000000000000000000000000000000000000000000000000000000800002000000ff0002ff0006ff000efe001efc003ef8007ef000fee001fec001fe8001fe
private def P_6 : ℕ := 0x1000000000000000000000000000000000000000000000000000000000000003fe0007fc0000000000000300000600000c0000180000300000600000c00001800003000000000000000000000000000000000000000000000000000000000000000800002000000fe4002ff0006ff000efe001efc003ef8007ef000fee000fec001fe8005fe
private def P_7 : ℕ := 0x2000000000000000000000000000000000000000000000000000000000000003fe0007fc0000000000000300000600000c0000180000300000600000c00001800003000000000000000000000000000000000000000000000000000000000000000800002000000fc0002ff8006ff000efe001efc003ef8007ef0007ee000fec001fe8003fe
private def P_8 : ℕ := 0x4000000000000000000000000000000000000000000000000000000000000003fe0007fc0000000000000300000600000c0000180000300000600000c00001800003000000000000000000000000000000000000000000000000000000000000000800002000000ff0002fe0006ff000efe001efc003ef8007ef000fee001fec000fe8001fe
private def P_9 : ℕ := 0x8000000000000000000000000000000000000000000000000000000000000003fe0007fc0000000000000300000600000c0000180000300000600000c00001800003000000000000000000000000000000000000000000000000000000000000000800002000000fe0002ff0006ff000efe001efc003ef8007ef000fee000fec001fe8001fe
private def P_10 : ℕ := 0x10000000000000000000000000000000000000000000000000000000000000003fe0007fc0000000000000300000600000c0000180000300000600000c00001800003000000000000000000000000000000000000000000000000000000000000000800002000000fe8002fe0006ff000efe001efc003ef8007ef000fee000fec002fe8001fe
private def P_11 : ℕ := 0x20000000000000000000000000000000000000000000000000000000000000003fe0007fc0000000000000300000600000c0000180000300000600000c00001800003000000000000000000000000000000000000000000000000000000000000000800002000000fc4002ff0006ff000efe001efc003ef8007ef0007ee000fec001fe8005fe
private def P_12 : ℕ := 0x40000000000000000000000000000000000000000000000000000000000000003fe0007fc0000000000000300000600000c0000180000300000600000c00001800003000000000000000000000000000000000000000000000000000000000000000800002000000fcc002fe0006ff000efe001efc003ef8007ef0007ee000fec002fe8005fe
private def P_13 : ℕ := 0x80000000000000000000000000000000000000000000000000000000000000003fe0007fc0000000000000300000600000c0000180000300000600000c00001800003000000000000000000000000000000000000000000000000000000000000000800002000000fe0002fe0006ff000efe001efc003ef8007ef000fee000fec000fe8001fe
private def P_14 : ℕ := 0x100000000000000000000000000000000000000000000000000000000000000003fe0007fc0000000000000300000600000c0000180000300000600000c00001800003000000000000000000000000000000000000000000000000000000000000000800002000000fc8002fe0006ff000efe001efc003ef8007ef0007ee000fec002fe8001fe
private def P_15 : ℕ := 0x200000000000000000000000000000000000000000000000000000000000000003fe0007fc0000000000000300000600000c0000180000300000600000c00001800003000000000000000000000000000000000000000000000000000000000000000800002000000f84002ff0006ff000efe001efc003ef8003ef0007ee000fec001fe8005fe
private def P_16 : ℕ := 0x400000000000000000000000000000000000000000000000000000000000000003fe0007fc0000000000000300000600000c0000180000300000600000c00001800003000000000000000000000000000000000000000000000000000000000000000800002000000f8c002fe0006ff000efe001efc003ef8003ef0007ee000fec002fe8005fe
private def P_17 : ℕ := 0x800000000000000000000000000000000000000000000000000000000000000003fe0007fc0000000000000300000600000c0000180000300000600000c00001800003000000000000000000000000000000000000000000000000000000000000000800002000000fc0002ff0006ff000efe001efc003ef8007ef0007ee000fec001fe8001fe
private def P_18 : ℕ := 0x1000000000000000000000000000000000000000000000000000000000000000003fe0007fc0000000000000300000600000c0000180000300000600000c00001800003000000000000000000000000000000000000000000000000000000000000000800002000000fc0002fe0006ff000efe001efc003ef8007ef0007ee000fec000fe8001fe
private def P_19 : ℕ := 0x2000000000000000000000000000000000000000000000000000000000000000003fe0007fc0000000000000300000600000c0000180000300000600000c00001800003000000000000000000000000000000000000000000000000000000000000000800002000000fe0002fc0006ff000efe001efc003ef8007ef000fee0007ec000fe8001fe
private def P_20 : ℕ := 0x4000000000000000000000000000000000000000000000000000000000000000003fe0007fc0000000000000300000600000c0000180000300000600000c00001800003000000000000000000000000000000000000000000000000000000000000000800002000000f0c002fe0006ff000efe001efc001ef8003ef0007ee000fec002fe8005fe
private def P_21 : ℕ := 0x8000000000000000000000000000000000000000000000000000000000000000003fe0007fc0000000000000300000600000c0000180000300000600000c00001800003000000000000000000000000000000000000000000000000000000000000000800002000000f1c002fc0006ff000efe001efc001ef8003ef0007ee0017ec002fe8005fe
private def P_22 : ℕ := 0x10000000000000000000000000000000000000000000000000000000000000000003fe0007fc0000000000000300000600000c0000180000300000600000c00001800003000000000000000000000000000000000000000000000000000000000000000800002000000f88002fe0006ff000efe001efc003ef8003ef0007ee000fec002fe8001fe
private def P_23 : ℕ := 0x20000000000000000000000000000000000000000000000000000000000000000003fe0007fc0000000000000300000600000c0000180000300000600000c00001800003000000000000000000000000000000000000000000000000000000000000000800002000000fd0002fc0006ff000efe001efc003ef8007ef0007ee0017ec000fe8001fe
private def P_24 : ℕ := 0x40000000000000000000000000000000000000000000000000000000000000000003fe0007fc0000000000000300000600000c0000180000300000600000c00001800003000000000000000000000000000000000000000000000000000000000000000800002000000f98002fc0006ff000efe001efc003ef8003ef0007ee0017ec002fe8001fe
private def P_25 : ℕ := 0x80000000000000000000000000000000000000000000000000000000000000000003fe0007fc0000000000000300000600000c0000180000300000600000c00001800003000000000000000000000000000000000000000000000000000000000000000800002000000e1c002fc0006ff000efe000efc001ef8003ef0007ee0017ec002fe8005fe
private def P_26 : ℕ := 0x100000000000000000000000000000000000000000000000000000000000000000003fe0007fc0000000000000300000600000c0000180000300000600000c00001800003000000000000000000000000000000000000000000000000000000000000000800002000000fc0002fc0006ff000efe001efc003ef8007ef0007ee0007ec000fe8001fe
private def P_27 : ℕ := 0x200000000000000000000000000000000000000000000000000000000000000000003fe0007fc0000000000000300000600000c0000180000300000600000c00001800003000000000000000000000000000000000000000000000000000000000000000800002000000f90002fc0006ff000efe001efc003ef8003ef0007ee0017ec000fe8001fe
private def P_28 : ℕ := 0x400000000000000000000000000000000000000000000000000000000000000000003fe0007fc0000000000000300000600000c0000180000300000600000c00001800003000000000000000000000000000000000000000000000000000000000000000800002000000f18002fc0006ff000efe001efc001ef8003ef0007ee0017ec002fe8001fe
private def P_29 : ℕ := 0x800000000000000000000000000000000000000000000000000000000000000000003fe0007fc0000000000000300000600000c0000180000300000600000c00001800003000000000000000000000000000000000000000000000000000000000000000800002000000c3c002f80006ff0006fe000efc001ef8003ef000bee0017ec002fe8005fe
private def P_30 : ℕ := 0x1000000000000000000000000000000000000000000000000000000000000000000003fe0007fc0000000000000300000600000c0000180000300000600000c00001800003000000000000000000000000000000000000000000000000000000000000000800002000000e38002f80006ff000efe000efc001ef8003ef000bee0017ec002fe8001fe
private def P_31 : ℕ := 0x2000000000000000000000000000000000000000000000000000000000000000000003fe0007fc0000000000000300000600000c0000180000300000600000c00001800003000000000000000000000000000000000000000000000000000000000000000800002000000f30002f80006ff000efe001efc001ef8003ef000bee0017ec000fe8001fe
private def P_32 : ℕ := 0x4000000000000000000000000000000000000000000000000000000000000000000003fe0007fc0000000000000300000600000c0000180000300000600000c00001800003000000000000000000000000000000000000000000000000000000000000000800002000000fa0002f80006ff000efe001efc003ef8003ef000bee0007ec000fe8001fe
private def P_33 : ℕ := 0x8000000000000000000000000000000000000000000000000000000000000000000003fe0007fc0000000000000300000600000c0000180000300000600000c00001800003000000000000000000000000000000000000000000000000000000000000000800002000000fc0002f80006ff000efe001efc003ef8007ef0003ee0007ec000fe8001fe

private def keysL : List (ℕ × ℕ × ℕ) := [(0, 1, 0), (0, 2, 0), (1, 1, 0), (1, 1, 1), (0, 3, 0), (1, 2, 1), (1, 2, 0), (0, 4, 0), (2, 2, 2), (1, 3, 1), (2, 2, 1), (1, 3, 0), (2, 2, 0), (2, 3, 2), (2, 3, 1), (1, 4, 0), (2, 3, 0), (1, 4, 1), (2, 4, 2), (3, 3, 3), (2, 4, 0), (3, 3, 0), (2, 4, 1), (3, 3, 2), (3, 3, 1), (3, 4, 0), (3, 4, 3), (3, 4, 2), (3, 4, 1), (4, 4, 0), (4, 4, 1), (4, 4, 2), (4, 4, 3), (4, 4, 4)]
private def keyFn (i : ℕ) : ℕ × ℕ × ℕ := keysL.getD i (0, 0, 0)
private def PL : List ℕ := [P_0, P_1, P_2, P_3, P_4, P_5, P_6, P_7, P_8, P_9, P_10, P_11, P_12, P_13, P_14, P_15, P_16, P_17, P_18, P_19, P_20, P_21, P_22, P_23, P_24, P_25, P_26, P_27, P_28, P_29, P_30, P_31, P_32, P_33]
private def PFn (i : ℕ) : ℕ := PL.getD i 0
private def S : List ℕ := T_st :: N_st :: ((List.range 34).map PFn ++ [K_st])

private def R_0 : ℕ := 0x7ffffffc0000000000000000000000000000000000000000000000000000000000003fe0007fc0007800000f00300000700000e00001c0000380000680000d00001a00003400000000000000000000000000000000000000000000000000000000000000e00002c00006c3c00ef80006ff0006fe000efc001ef8003ef000bee0017ec002fe8005fe

private def RFn : ℕ × ℕ × ℕ → ℕ
  | (4, 4, 0) => R_0
  | _ => 0

private def grp : List (ℕ × ℕ × ℕ) := [(4, 4, 0)]

private def ucEmb : Fin 3 ↪ Fin 23 := ⟨fun a => ⟨9 + a.val, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; simp at this; omega)⟩
private def vcEmb : Fin 9 ↪ Fin 23 := ⟨fun b => ⟨b.val, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; simp at this; omega)⟩

set_option maxHeartbeats 0 in
private theorem chk_0 : M3A9Dag.check 1 12 S [0x86b05a074c311996c5f9cb112a3db3c0098a44bbd8ea16c15664d29e598527490fac9cf774c70edbabbd2231c7db9db39d9bc5e9e7aba771121bd4208220aa2035ac7546340213bf4164f70016f02f0e501f09ef55d4ba28f4c43518f3348e0788d49d74fd0d629bbd7972623188435ac8a3187b92f69ffd68c6b10cfdbc9d2401186541df8c3473b7ea28f3a0639c15ca515427d57e52308f8fd2927f70351405ec2bcdde80b69b4d9ad9bc79222f9f446f463b922b6f52a5ea0615ba9d34aea82d3e9fe82caf3ce203dfa135f7055c2bde244846bdb01855315a3cca5a92eb713f35b144755970da0ba077b2fa3d25eeb79ddccb402f51b13edc356288da7bc16f7df51b614fb5c3aa88c9671e43cf198b2546989f2a697feb6f1d323e1f0d3e2a6aec131aadcb669a64113528f605c4f56906b7914ef138de01996511b2a2967f054811ae177f690fef1fab813edf68e77c9db021b8c2f5cdccb0dc4a31574fbdcb1f08744368559feabe6774918858e0598b6da68103b4a323547d639952cdf31c13c5ca47eb1fd9589bd04a4121b2dea6bb29f4e5fd3265ea64d2655a9b9db50302953891d1ce90b546976408d2f1df0e61286a6f599c0f1f79f203af5e545c3df29a0ad80e6b362e5726bfd65867a665ea98c593272a097a8fc6c9b710b264f418d301bf89259c2a998f96c3be487a8ef2109ac23982bcab5195a46032f3ee3e8ace9020374c1ec5af57af1bd8d4ff0fbd3b2a6fed3a17635d96d06d836e00a7358a7c283da7a1beff2200572afc157d2ce920781af26c27dc5846bf22965a8ca80e6699cc2401aaff0fca4af8245ad2f5a594ac724b373e3db0da562f83b64a6a410a2fb3ec0bc0182c06278abcf0fae611eed98a37146e25ce91a221efd4c3bff14f2b61ed777e56cfb05360d401e3c31dec51e83d469cab60c2a7c6e08e3a30d2b2fd787774d5c471324212d3c301577e6752da982249800d5eb61a7fe356354693e380da7bb2a5a6bf02616cabdd238e91aca7573defc80e59e6a33787216bf9f007083319414e5b279562e8e2cb164ebcbcfbb7017ed1b143f46dc7c3c11e7a65366cfd1973e660cfd58e77db3ee17fa08f6617f45f32d8bf6d838bb282dfc5066bf3b3682e51f315ff53b25b63004c3edf79a2c9dcfc51f333e8dd85e7d713d79fb704bfaca38b62ad9d9dd2d83c34026f2d52266050fd905ff5d577c48e7a7863dacc64e02ecf1607db15bfe32456e7b3a14132e216917b83752da493c69efba88317f9719399cc94fb25066121b48768419eef6303dc976ddba332d585ec6dacbfccee5ee13f902205d37d659a6f746801aaeedc0753352da23e8423160c466d13c8197cceada4d1be0a2822f7c0461b8759d90adb4411ef7c7abe45d5a15aab3feb6f9a8d3bf0e8256b6dc622e673f1186c907ee651a9900fb33fb91bda01629a38a0c65be8256963eccf3944895fe395a4b50609182d0b3cb8c2dbd369593c000d3f2dc2ad75f15593aa987981e4abf6ec2e98a8257d81833dc2fdfe1f94b4136565e9b3a21a6332bfa0aac2a73574958490d0371235d7d1026943e746ba1b306b74f6bc11f8ef824d583d2364f4965e01916163883329a748ca6f59c3521c28c3b1ce4027c0d7c8468566f4565711e8479e4463912b98db37561a0b9edf83b9ac35982d293758ae576530746189d460688eac238d06b77b6eb1cf5cc796cea165f09c9ff04f4e6a92fe63f7b258528a056d3a63f888e96830e1b1240d5f8be6395dd16643815e00db6c9c7cf5d0cef86182fb9bb4c240e914dd304203840deaa573e67b020ce0af5987b6503b8fa31bea633b7957cfba0f395023dbb74ed58def38b6656a012f8e2396095f5b63d0acb256f3457369f5bcdba6e921a665a2230767528eb9ca5b0cf2fa7d718ef1db5f3be31e0dac48bfa44a9221daa93069e3b783a66a22808baed38bf81a7568c257624c8c8c5fe7ae45df8866b1dbca1a5f65d65307bdab09ae0e82209fcce41fd6c08c4166bcbacc5cbe541c61753e7c7986e93ba096c6ac0d5ffc76bc667adb25b56d1bb6830efc0ae42f32ed62325bae311dd718f67a6f3462fe17b7e4e969326e8a58835bf2cb6ac0afbcb955bf80c63a2e292f96bdfbda7cbfce2a5ee071a2e62bcc4f2bba676e66529682d9fa03f991d1f8369f556dab5726d19dbf9bed4d16cd138e9dc92db9951ab552d6d776d2b99ecaf995e06b16649819f4f921a1ef379929b037664aa431b44c78cede182baec8988fb6ea85bafff1855b92809dadaf262c16653489a1f556097fb5b5a5b190cbef566088eca48897c7990f562699a2dc8abf3f117f0c30a0caed2235b026c64a3e767ff7608a7be82b8151e1e77dac0754f8ccd77a66186171a3bbc020e44ea1cd4057368f573461503f72, 0x7cf85ce7587a7008d0f959fbad94dc53e4da525fb5cf900f788de58df69544231375c5e1c69a160d09a7bde3df4e6d3df17e608c72bea91af5000a5cc1a55880b7d7ca4645c45ffdda556126b7241a17d39d112d25ba4f0a382c6a9839b70069d33f9641395a378ff4b6b0330e6f8d95f3cf3a84594c34e4d3d838e2ab27e330db3bbef0b55fa40c2a18214d982ec06a9fe6a1b7fd18ef1135d7de1e5b1e116a43ba4cc3f1ef2a2ed6f55f908096ef4b99bc2a45bdfb350f1f63faa1a50705463bd8160154624907d94284735e2014de356f35fa2d47e61239b09558802e67a39330690f1ac5d7d83500b13ca7a4e16d35f12cb6e62b2f2bfa85ee74b70179f456712db01f18e99f2e3c56c5a52de36ec76a566bd732f65dd7cd97ba6b2d8cbf27f53460bcc8cebd127304ec2260d91e4fae8e32183d54e213fb33e10c3917e1945a56aa06e7f80dcc4f4ac8fc359ee4abeffa5fd8eec92c8239fd5e441b8b511049ac656159ba66f9dfc87956231e49453b5c89dd930029f38c4fe08fb92ce4126c0d53e3ee17cf65d11165ccf5db3a368fc9cd592422ddb4af99c94ed1e1cd449eae7e1fa7fd5c5c1af3a483fd7262969a66d4a4720f9c63544f460984ef26e2d4207e4ec3a553dfe15ec076e40d3eb6b1503233110f0a7b814a2af81a9c8b8289b8a0a0ce99658848602f3e0a45581e52eb3e9f4dfe5640a8137aa60465821d3d98adf06b1095ad33af0635dbb12ffff9936898b3eb6661573ec92c76f961b4d542d3482f0a32589118eb8dc6dea6bc492f1d7a7076336d162be99035a160ebc579f6c806898e8872e0d044583386d4df257a89e285afc0333f60c51302981e7e93e5096a53edb08b33ce348fecc6999a414d982194f243c151320fb3934e5deccbe9557c7c39e889011f3762bb40f0bdc0087f5292a1406f0ffcbdf42181883823256b696b86d4d5ae93db03c70a308ee50f1cf27e6605136a9e75dd7849a8f15c8715307cc691a03d9f44b94319a1b5a2477c10ab64c9f805e76a551201d152a706f4f23d321d9964e8ec810262c5abfe9e1cbfb707e53f154cbeac1a749023f6498c360317ff7c236feb3c3d5bca67488010b44259adea76d7e14edb4bbb50c506cfb46bfbe511a24cfb12406a8fdf927affa4eb3da3523a440c2f570fa0b1a5ff98ec7c9bf84c2d80e927b2d9757f884331e6f772e6f89490fb5d27ee955cb0f76c1aeac031b82ba2481e677efe2eaf2a7917583317daeb4c701a0ff47d20b4fbe4d48b7805dc597fca23df5035fec36d114148d7ac73129716a680afccae603208284264346e9e9bf54c411c7f83045d4cdcfa20d161b1947f82b6242d2dee643b7d1ba309c8b421c17e22b7602556859f4177609dd89623badb4bacf2ddf473adf48acb200c7002229f2201269dba775e33e7eb6dd2c8496c1cbb19154bc75be250750176c486be27f622ccfa8eac57029754b54c0770e117e0c1e7251199ff59b9abc338776b97ff96e9cf32943b257e02261f2b109a32d7fc297569ad145e3692b66043df1bdbe9efe56767145bca02783bb6569f75b7a09bea32608dd70ab867dc6583fdc5e7b47b0db3f04c07d1eba15546729d180d002d2718d94434890fdeda309ab84ab9d96f9441332136fc189a6e0bc627590362f2fa05263eba0ccdf2e1657f041e240a30e769bb9f1a9d87dd6487ae7f352640c4db8c31f1e9fb64e1b9aa64c215c0e241dab16977d62e08fdd4c015634d9b05e529b0927283046eb010a761de83a51bbab47b02a7b76f41c4dc453098f87da5c5476b0698f3a2515334e263ebad6c7f497b94ca3dc29b24dc9e6f71b81ad23b2706e917baf70e8f124bd7c6b41d117d2edebb6bd62882f8617e21d247508364df1ab0431901068444031eb7ff733ceb25c63cc8fd8c66995d2e66919d0606cfa1e4e7f4f22f8df34168125593260878ede85030fb0f4c5bca4f1bd1e590069a186c83dec9c4fdfac79ccfd77fb672d18b09df7c41063f3b8e33bd2873a22daba2da9761960d1884136f1cdeeeaa219c6f72322e1487690f609efbeeef092f1, 0x5824a4b5fd315134402a111a57ed89ef5d91932a1eccd81b66e8c1bd8006365dabef0b14a525bf6d2c40b9cc4e9250c9e9ebac1f6cebe1b67ec64184a8edb30e924747a6eae4714c1e434f86953ecf4118115d27de6e2ad0afc32349987b9ea7916144ed7906e] [R_0] = true := by decide +kernel

private theorem hT_ok : ∀ i j : Fin 12, i < j →
    (i.val, j.val) ∉ ([(0, 1), (0, 2), (0, 4), (1, 2), (1, 3), (1, 5), (1, 6), (2, 3), (2, 4), (2, 7), (3, 4), (3, 11), (4, 5), (4, 6), (6, 7), (6, 8), (6, 10), (8, 9)] : List (ℕ × ℕ)) →
    T_st.testBit (23 * i + j) = true := by decide +kernel

private theorem hN_ok : ∀ i j : Fin 10, i < j → N_st.testBit (23 * i + j) = true := by decide +kernel

private theorem hP_ok : ∀ i : Fin 34,
    ((keyFn i).1 ≤ 4 ∧ (keyFn i).2.1 ≤ 4 ∧ (keyFn i).1 ≤ (keyFn i).2.1 ∧ (keyFn i).2.2 ≤ (keyFn i).1 ∧ (keyFn i).2.2 ≤ (keyFn i).2.1) ∧
    (PFn i).testBit (2 * 529 + 23 * 0 + i) = true ∧
    (∀ a b : Fin 11, a < b →
      ¬ ((b.val = 9 ∧ a.val < (keyFn i).1) ∨ (b.val = 10 ∧ (a.val < (keyFn i).2.2 ∨
        ((keyFn i).1 ≤ a.val ∧ a.val < (keyFn i).1 + (keyFn i).2.1 - (keyFn i).2.2)))) →
      (PFn i).testBit (23 * a + b) = true) ∧
    (∀ (u : Fin 2) (v : Fin 9), (PFn i).testBit (529 + (23 * v.val + (11 + u.val))) = true) := by decide +kernel

private theorem hKst_ok : ∀ (a : Fin 3) (b : Fin 9),
    K_st.testBit (529 + (23 * (vcEmb b).val + (ucEmb a).val)) = true := by decide +kernel

private theorem hgrp_ok : ∀ p q c : Fin 5, (1 ≤ p.val ∧ p.val ≤ q.val ∧ c.val ≤ p.val ∧ 2 + c.val ≤ p.val + q.val) ∧
    (fun k => 8001 ≤ k ∧ k < 8002) (1000 * ((p.val) + (q.val)) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max (p.val) (q.val) * (max (p.val) (q.val) + 1)) / 2 + min (p.val) (q.val)) * 5 + (c.val)) 0) → (p.val, q.val, c.val) ∈ grp := by decide +kernel

private theorem hR0_ok : ∀ kt ∈ grp, RFn kt < 2 ^ 1122 ∧ ∀ i : Fin 64,
    (RFn kt).testBit (2 * 529 + 23 * 0 + i) = true →
    1000 * (((keyFn i).1) + ((keyFn i).2.1)) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max ((keyFn i).1) ((keyFn i).2.1) * (max ((keyFn i).1) ((keyFn i).2.1) + 1)) / 2 + min ((keyFn i).1) ((keyFn i).2.1)) * 5 + ((keyFn i).2.2)) 0 <
    1000 * ((kt.1) + (kt.2.1)) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max (kt.1) (kt.2.1) * (max (kt.1) (kt.2.1) + 1)) / 2 + min (kt.1) (kt.2.1)) * 5 + (kt.2.2)) 0 := by decide +kernel

private theorem hR1_ok : ∀ kt ∈ grp, ∀ a b : Fin 23, (RFn kt).testBit (23 * a + b) = true →
    a ≠ b ∧ max a.val b.val < 13 ∧
    ¬ ((max a.val b.val = 9 ∧ min a.val b.val < kt.1) ∨
      (max a.val b.val = 10 ∧ (min a.val b.val < kt.2.2 ∨ (kt.1 ≤ min a.val b.val ∧ min a.val b.val < kt.1 + kt.2.1 - kt.2.2))) ∨
      (11 ≤ max a.val b.val ∧ min a.val b.val < 9)) := by decide +kernel

private theorem hR2_ok : ∀ kt ∈ grp, ∀ a b : Fin 23, (RFn kt).testBit (529 + (23 * a + b)) = true →
    a ≠ b ∧ max a.val b.val < 13 ∧
    ((max a.val b.val = 9 ∧ min a.val b.val < kt.1) ∨
      (max a.val b.val = 10 ∧ (min a.val b.val < kt.2.2 ∨ (kt.1 ≤ min a.val b.val ∧ min a.val b.val < kt.1 + kt.2.1 - kt.2.2))) ∨
      (11 ≤ max a.val b.val ∧ min a.val b.val < 9)) := by decide +kernel

private theorem hrun_ok : ∀ (C : SimpleGraph (Fin 23)) (F : ℕ → Prop), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ J ∈ S, M3A9Dag.Imp C F J) → ∀ kt ∈ grp, M3A9Dag.Imp C F (RFn kt) := by
  intro C F hC hM hS
  exact List.forall_mem_cons.mpr ⟨M3A9Dag.check_sound hC hM hS chk_0 _ (List.mem_singleton.mpr rfl), List.forall_mem_nil _⟩

end LeafData

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro C hC hM hmax hno
  dsimp only
  intro I U x y hIc hIi hUc hUI ox oy oxy nxy hle h4 hmin hlo hhi
  exact M3A9Size.solve_t (t := 2) (by norm_num) (rng := (fun k => 8001 ≤ k ∧ k < 8002)) (n := 34)
    (T := T_st) (N := N_st) (Kst := K_st) (P := PFn) (R := RFn) (key := keyFn) (grp := grp)
    (Imp := M3A9Dag.Imp) (fun _ _ _ => Iff.rfl)
    hT_ok hN_ok (fun i hi => hP_ok ⟨i, hi⟩) ucEmb vcEmb hKst_ok hgrp_ok hR0_ok hR1_ok hR2_ok
    hrun_ok
    C hC hM hmax hno I U x y hIc hIi hUc hUI ox oy oxy nxy hle h4 hmin ⟨hlo, hhi⟩
