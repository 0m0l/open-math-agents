/-
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0 (SPDX-License-Identifier: Apache-2.0).
Adapted from merged upstream proofs in the open-math-agents repository
(https://github.com/lefttosolve/open-math-agents).
-/
import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H3_R1_H4_R1
import Mathlib

/-!
Let `v` be a vertex of minimum degree and suppose that the template does not occur. The graph on the
non-neighbours of `v` has no independent set of 7 vertices and no copy of the template without vertex 10. It lies
in a maximal triangle-free graph with the same properties. `L1`, `L2`, ... list these graphs on 1, 2, ... vertices:
each arises from a smaller one by adding a vertex of minimum degree (`cov_step`). A search through the possible
neighbourhoods of the neighbours of `v` excludes each listed graph (`segR_sound`).

A graph on `m` vertices is stored as a number whose bit `m * i + j` tells whether `i` and `j` are adjacent. The
other large numbers are certificates: copies of the template (or 8 pairwise non-adjacent vertices) that rule out
choices in the search, and isomorphisms to listed graphs. They are checked by the kernel.
-/

open SimpleGraph
open scoped Classical

namespace OpenTarget

noncomputable def tb (m n : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight m n) 1) 1

noncomputable def force {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  Nat.rec (f 0) (fun m _ => f (Nat.succ m)) n

noncomputable def nth (l : List ℕ) : ℕ → ℕ :=
  List.rec (fun _ => 0) (fun x _ ih i => Nat.rec x (fun j _ => ih j) i) l

def E64 : ℕ := 18446744073709551616

noncomputable def nfN {α : Type} (l : List ℕ) : (List ℕ → α) → α :=
  List.rec (fun k => k []) (fun x _ ih k => force x fun y => ih fun t => k (y :: t)) l

noncomputable def allN (l : List ℕ) (p : ℕ → Bool) : Bool :=
  List.rec true (fun x _ ih => Bool.rec false ih (p x)) l

noncomputable def allB (p : ℕ → Bool) (n : ℕ) : Bool :=
  Nat.rec true (fun i ih => Bool.rec false ih (p i)) n

noncomputable def cnt (p : ℕ → Bool) (n : ℕ) : ℕ :=
  Nat.rec 0 (fun i ih => Bool.rec ih (Nat.succ ih) (p i)) n

noncomputable def prod (t k y m : ℕ) : ℕ :=
  force (Nat.mod t E64) fun t =>
  Nat.rec (Nat.lor E64 t) (fun i ih => force ih fun P => Bool.rec
    (Nat.lor P (Nat.shiftLeft (Nat.xor P t) (Nat.pow 2 i)))
    (Bool.rec P (Nat.lor (Nat.shiftLeft (Nat.xor P t) (Nat.pow 2 i)) t) (tb y i)) (tb k i)) m

noncomputable def digits (B r : ℕ) : ℕ → List ℕ :=
  Nat.rec (fun _ => []) (fun _ ih e => Nat.mod e B :: force (Nat.div e B) ih) r

noncomputable def patOf (R i n : ℕ) : ℕ :=
  Nat.rec 0 (fun j ih => Bool.rec (Bool.rec (Nat.lor ih (Nat.pow 2 (Nat.mul 20 j))) ih (Nat.beq j i)) ih
    (tb R j)) n

noncomputable def pats (R : List ℕ) (n : ℕ) : List ℕ :=
  List.rec (fun _ => []) (fun r _ ih i => patOf r i n :: ih (Nat.succ i)) R 0

noncomputable def spread (P : List ℕ) : List ℕ → ℕ :=
  List.rec (fun _ => 0) (fun x _ ih ps => List.rec 0 (fun p ps' _ =>
    Nat.lor (Nat.shiftLeft x p) (ih ps')) ps) P

noncomputable def blk (A j : ℕ) : ℕ := Nat.land (Nat.shiftRight A (Nat.mul 20 j)) 1048575

noncomputable def distinct (l : List ℕ) : ℕ → Bool :=
  List.rec (fun _ => true) (fun p _ ih u =>
    Bool.rec (force (Nat.lor u (Nat.pow 2 p)) ih) false (tb u p)) l

noncomputable def lg (j : ℕ) (x : ℕ) : ℕ → ℕ :=
  Nat.rec (fun a => a) (fun j ih a => force (Nat.add a (Nat.pow 2 j)) fun p =>
    Bool.rec (ih a) (ih p) (Nat.ble (Nat.pow 2 p) x)) j

noncomputable def pairs (p : ℕ) (fuel : ℕ) : ℕ → List ℕ :=
  Nat.rec (fun _ => [1048575]) (fun _ ih W => Bool.rec
    (force (lg 5 W 0) fun b => Nat.lor (Nat.pow 2 p) (Nat.pow 2 b) :: ih (Nat.xor W (Nat.pow 2 b)))
    [] (Nat.beq W 0)) fuel

noncomputable def viol (g : List ℕ) (m A : ℕ) (ps : List ℕ) : ℕ → List ℕ :=
  List.rec (fun _ => []) (fun p _ ih j => Bool.rec (force (Nat.succ j) ih)
    (pairs p 20 (Nat.land (Nat.land (blk A j) (nth g p)) (Nat.sub (Nat.pow 2 p) 1)) ++
      force (Nat.succ j) ih) (Nat.ble (Nat.succ p) m)) ps

noncomputable def ysum (B s : ℕ) (vs : List ℕ) : ℕ → ℕ :=
  List.rec (fun _ => 0) (fun w _ ih a => force (Nat.div a B) fun a' =>
    Bool.rec (ih a') (Nat.lor w (ih a')) (Nat.beq (Nat.mod a B) s)) vs

noncomputable def dgOK (q : ℕ) (vs : List ℕ) : ℕ → Bool :=
  List.rec (fun _ => true) (fun _ _ ih a =>
    Bool.rec false (force (Nat.div a q) ih) (Nat.ble (Nat.succ (Nat.mod a q)) q)) vs

noncomputable def xs (A p : ℕ) (ps : List ℕ) : ℕ → ℕ :=
  List.rec (fun _ => 0) (fun x _ ih j => Bool.rec (force (Nat.succ j) ih) (blk A j) (Nat.beq x p)) ps

abbrev Slot := ℕ × ℕ × ℕ

noncomputable def slots {α : Type} (b m A a : ℕ) (ps vs : List ℕ) (bad : α) (q : ℕ) :
    List Slot → (List Slot → α) → α :=
  Nat.rec (fun acc K => K acc) (fun s ih acc K =>
    force (xs A (Nat.add (Nat.succ m) s) ps 0) fun Q =>
    force (Nat.land Q (Nat.sub (Nat.pow 2 m) 1)) fun X =>
    force (ysum b s vs a) fun Y =>
    Bool.rec (Bool.rec bad
      (force (Nat.lor X Y) fun k => force (prod (Nat.add k (Nat.mul 1048576 Y)) k Y m) fun B => ih ((k, Y, B) :: acc) K)
      (Nat.beq (Nat.land X Y) 0)) bad (tb Q m)) q

noncomputable def entry {α : Type} (P : List ℕ) (r : ℕ) (vf : Bool) (g : List ℕ) (m q e : ℕ)
    (bad : α) (K : List Slot → α) : α :=
  Bool.rec bad (nfN (digits (Nat.add (Nat.succ m) q) r e) fun ps =>
  Bool.rec bad (Bool.rec bad (force (spread P ps) fun A =>
    nfN (viol g m A ps 0) fun vs => force (Nat.div e (Nat.pow (Nat.add (Nat.succ m) q) r)) fun a =>
    Bool.rec bad (slots q m A a ps vs bad q [] K) (dgOK q vs a))
    (distinct ps 0))
    (allN ps fun p => Bool.rec false (Bool.rec vf true (Bool.rec true false (Nat.beq p m)))
      (Nat.ble (Nat.succ p) (Nat.add (Nat.succ m) q)))) (Nat.ble (Nat.add (Nat.succ m) q) 20)

abbrev EN := ℕ × ℕ

noncomputable def facts {α : Type} (P : List ℕ) (r : ℕ) (vf : Bool) (g : List ℕ) (m : ℕ) (es : List EN) :
    ℕ → List (List Slot) → (ℕ → List (List Slot) → α) → α :=
  List.rec (fun k ts K => K k ts) (fun x _ ih k ts K =>
    entry P r vf g m x.1 x.2 (ih k ts K) fun t => List.rec (ih k ts K) (fun s t' _ =>
      List.rec (force (Nat.xor (Nat.lor k s.2.2) (Nat.mod x.2 E64)) fun k' => ih k' ts K)
        (fun _ _ _ => ih k (t :: ts) K) t') t) es

abbrev Tw := ℕ × ℕ × ℕ × ℕ × ℕ

noncomputable def twOf {α : Type} (g : List ℕ) (m b : ℕ) (a : ℕ) : List Tw → (List Tw → α) → α :=
  Nat.rec (fun acc K => K acc) (fun a ih acc K => Bool.rec (ih acc K)
    (force (Nat.lor (Nat.pow 2 a) (Nat.pow 2 b)) fun ab =>
     force (prod 0 ab (Nat.pow 2 a) m) fun P => force (prod 0 ab (Nat.pow 2 b) m) fun Q =>
     force (Nat.sub (Nat.pow 2 b) (Nat.pow 2 a)) fun d => force a fun a' => force b fun b' =>
      ih ((a', b', P, Q, d) :: acc) K)
    (Nat.beq (nth g a) (nth g b))) a

noncomputable def twins {α : Type} (g : List ℕ) (m n : ℕ) : List Tw → (List Tw → α) → α :=
  Nat.rec (fun acc K => K acc) (fun b ih acc K => twOf g m b b acc fun acc' => ih acc' K) n

noncomputable def swp (t : Tw) (K : ℕ) : ℕ :=
  Nat.lor K (Nat.lor (Nat.shiftLeft (Nat.land K t.2.2.1) t.2.2.2.2)
    (Nat.shiftRight (Nat.land K t.2.2.2.1) t.2.2.2.2))

noncomputable def clos (tw : List Tw) : ℕ → ℕ :=
  List.rec (fun K => K) (fun t _ ih K => force (swp t K) ih) tw

noncomputable def twF {α : Type} (S : ℕ) (tw : List Tw) : List Tw → (List Tw → α) → α :=
  List.rec (fun acc K => K acc) (fun t _ ih acc K => Bool.rec (ih acc K) (ih (t :: acc) K)
    (Nat.beq (Nat.land (Nat.shiftRight S t.1) 1) (Nat.land (Nat.shiftRight S t.2.1) 1))) tw

noncomputable def minus (c K : ℕ) : ℕ := Nat.xor c (Nat.land c K)

abbrev WS := ℕ × ℕ

def zof (S : ℕ) : ℕ := Nat.lor S (Nat.shiftLeft (Nat.xor S 1048575) 20)

noncomputable def toW {α : Type} (t : List Slot) : (List WS → α) → α :=
  List.rec (fun K => K []) (fun s _ ih K =>
    force (Nat.mod (Nat.lor (Nat.xor s.1 (Nat.land s.1 s.2.1)) (Nat.shiftLeft s.2.1 20))
      E64) fun w =>
    force s.2.2 fun B => ih fun l => K ((w, B) :: l)) t

noncomputable def toWs {α : Type} (ts : List (List Slot)) :
    List (List WS) → (List (List WS) → α) → α :=
  List.rec (fun acc K => K acc) (fun t _ ih acc K => toW t fun l => ih (l :: acc) K) ts

noncomputable def rapp {α : Type} (pre : List WS) : List WS → (List WS → α) → α :=
  List.rec (fun r K => K r) (fun s _ ih r K => ih (s :: r) K) pre

abbrev Stp (α : Type) := ℕ → List (List WS) → (ℕ → List (List WS) → α) → α

noncomputable def hitW {α : Type} (s : WS) (r : List WS) (ih : List WS → Stp α) (pre : List WS) : Stp α :=
  fun k acc K => rapp pre r fun l => List.rec (ih (s :: pre) k acc K) (fun x l' _ =>
    List.rec (force (Nat.xor (Nat.lor k x.2) x.1) fun k' => ih (s :: pre) k' acc K)
      (fun _ _ _ => ih (s :: pre) k (l :: acc) K) l') l

noncomputable def resW {α : Type} (Z : ℕ) (t : List WS) : List WS → Stp α :=
  List.rec (fun _ k acc K => K k acc) (fun s r ih =>
    Nat.rec (hitW s r ih) (fun _ _ pre => ih (s :: pre)) (Nat.land Z s.1)) t

noncomputable def stepW {α : Type} (Z : ℕ) (ts : List (List WS)) : Stp α :=
  List.rec (fun k acc K => K k acc) (fun t _ ih k acc K =>
    resW Z t [] k acc fun k acc => ih k acc K) ts

def ones8 : ℕ := 0x000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001

noncomputable def bundle {α : Type} (ts : List (List WS)) : ℕ → ℕ → List (List WS) →
    List (ℕ × List (List WS)) → (List (ℕ × List (List WS)) → α) → α :=
  List.rec (fun W _ cur acc K => K ((W, cur) :: acc)) (fun t _ ih W n cur acc K =>
    (List.rec (fun W' n' => Bool.rec (ih W' n' (t :: cur) acc K)
        ((List.rec (fun V v => ih V v [t] ((W, cur) :: acc) K) (fun s _ ih2 V v =>
          force (Nat.land (Nat.add (Nat.shiftLeft V 48) s.1) (Nat.sub (Nat.pow 2 384) 1)) fun V' =>
          force (Nat.succ v) (ih2 V')) t : ℕ → ℕ → α) (Nat.mul ones8 1048577) 0) (Nat.ble 9 n'))
      (fun s _ ih2 W' n' =>
        force (Nat.land (Nat.add (Nat.shiftLeft W' 48) s.1) (Nat.sub (Nat.pow 2 384) 1)) fun V' =>
        force (Nat.succ n') (ih2 V')) t : ℕ → ℕ → α) W n) ts

noncomputable def stepB' {α : Type} (Z Zr H : ℕ) (bs : List (ℕ × List (List WS))) : Stp α :=
  List.rec (fun k acc K => K k acc) (fun b _ ih =>
    Nat.rec ih (fun _ _ k acc K => stepW Z b.2 k acc fun k acc => ih k acc K)
      (Nat.land (Nat.sub H (Nat.land Zr b.1)) H)) bs

noncomputable def stepB {α : Type} (Z : ℕ) (bs : List (ℕ × List (List WS))) : Stp α :=
  force (Nat.mul Z ones8) fun Zr => force (Nat.shiftLeft ones8 47) fun H => stepB' Z Zr H bs

inductive Memo where
  | nil : Memo
  | leaf (a b k : ℕ) (r : List (List WS)) : Memo
  | node (l r : Memo) : Memo

noncomputable def look {α : Type} (a b : ℕ) (T : Memo) : ℕ → (ℕ → List (List WS) → α) → α → α :=
  Memo.rec (fun _ _ no => no) (fun a' b' k r _ K no => Bool.rec no (Bool.rec no (K k r) (Nat.beq b' b))
      (Nat.beq a' a))
    (fun _ _ ihl ihr x K no => force (Nat.div x 2) fun x' =>
      Bool.rec (ihl x' K no) (ihr x' K no) (tb x 0)) T

noncomputable def ins {α : Type} (a b k : ℕ) (r : List (List WS)) (d : ℕ) : ℕ → Memo → (Memo → α) → α :=
  Nat.rec (fun _ _ K => K (.leaf a b k r)) (fun _ ih x T K => force (Nat.div x 2) fun x' =>
    Memo.rec (Bool.rec (ih x' .nil fun a => K (.node a .nil)) (ih x' .nil fun a => K (.node .nil a)) (tb x 0))
      (fun _ _ _ _ => K T)
      (fun l r _ _ => Bool.rec (ih x' l fun a => K (.node a r)) (ih x' r fun a => K (.node l a)) (tb x 0)) T) d

noncomputable def fetch {α : Type} (n a b x : ℕ) (st : Stp α) (T : Memo)
    (K : ℕ → List (List WS) → Memo → α) : α :=
  look a b T x (fun k r => K k r T) (st 0 [] fun k r => ins a b k r n x T fun T' => K k r T')

noncomputable def sub {α : Type} (L : List ℕ) : List (List WS) → ℕ → (ℕ → α) → α :=
  List.rec (fun _ k K => K k) (fun o _ ih r k K => List.rec (K k) (fun _ _ _ =>
    ih r k fun k => force (zof o) fun Z => stepW Z r k [] fun k' r' => ih r' k' K) r) L

noncomputable def olds {α : Type} (S : ℕ) (r : List (List WS)) (C : List ℕ) :
    ℕ → Memo → (ℕ → Memo → α) → α :=
  List.rec (fun k T K => K k T) (fun o L ih k T K => force (zof o) fun Z =>
    fetch 28 o S (Nat.add S (Nat.mul 16384 o)) (stepW Z r) T fun k2 r2 T' =>
      force (Nat.xor (Nat.lor k k2) (Nat.mod (Nat.add S (Nat.mul 16384 o)) E64)) fun k' => sub L r2 k' fun k'' => ih k'' T' K) C

noncomputable def around {α : Type} (x : ℕ) (C : List ℕ) : ℕ → ℕ → (ℕ → ℕ → α) → α :=
  List.rec (fun a b K => K a b) (fun S _ ih a b K => Bool.rec (ih a b K)
    (force (Nat.lor a S) fun a' => force (Nat.succ b) fun b' => ih a' b' K) (tb S x)) C

noncomputable def aU (x : ℕ) (C : List ℕ) : ℕ → ℕ :=
  List.rec (fun a => a) (fun S _ ih a => Bool.rec (ih a) (ih (Nat.lor a S)) (tb S x)) C

noncomputable def cP (x : ℕ) (C : List ℕ) : ℕ :=
  List.rec 0 (fun S _ n => Bool.rec n (Nat.succ n) (tb S x)) C

noncomputable def dB (g : List ℕ) (m x : ℕ) (C : List ℕ) : ℕ :=
  Nat.add (cnt (tb (minus (nth g x) (aU x C 0))) m) (cP x C)

noncomputable def degB {α : Type} (g : List ℕ) (m x : ℕ) (C : List ℕ) (K : ℕ → α) : α :=
  around x C 0 0 fun a b => force (minus (nth g x) a) fun r => force (Nat.add (cnt (tb r) m) b) K

abbrev Cont := ℕ → Memo → Memo → Bool

noncomputable def orb (tw : List Tw) (S : ℕ) : ℕ :=
  clos tw (Nat.lor (Nat.pow 2 (Nat.add S 64)) (Nat.mod S E64))

noncomputable def top (td : ℕ) : ℕ := Nat.sub (lg 18 td 0) 64

noncomputable def loop (tw : List Tw) (rc : ℕ → ℕ → ℕ → Memo → Memo → Cont → Bool) (K : Cont)
    (fuel : ℕ) : ℕ → ℕ → ℕ → Memo → Memo → Bool :=
  Nat.rec (fun _ _ _ _ _ => false) (fun _ ih td c D T T2 => Bool.rec
    (force (top td) fun S => rc S c D T T2 fun D' T' T2' =>
      Bool.rec false (force (orb tw S) fun O => force (minus td O) fun td' =>
        force (minus c O) fun c' => ih td' c' D' T' T2') (Nat.beq (clos tw c) c))
    (K D T T2) (Nat.ble td 18446744073709551615)) fuel

noncomputable def skip {α : Type} (tw : List Tw) (l : List ℕ) : ℕ → ℕ → (ℕ → ℕ → α) → α :=
  List.rec (fun td c K => K td c) (fun S _ ih td c K => force (orb tw S) fun O =>
    force (minus td O) fun td' => force (minus c O) fun c' => ih td' c' K) l

noncomputable def pick (tw : List Tw) (rc : ℕ → ℕ → ℕ → Memo → Memo → Cont → Bool) (l : List ℕ)
    (K : ℕ → ℕ → Cont) : ℕ → ℕ → Cont :=
  List.rec K (fun S _ ih td c D T T2 => rc S c D T T2 fun D' T' T2' => force (orb tw S) fun O =>
    force (minus td O) fun td' => force (minus c O) fun c' => ih td' c' D' T' T2') l

abbrev Nd := List ℕ → List Tw → ℕ → ℕ → ℕ → Memo → Memo → Cont → Bool

noncomputable def child (m : ℕ) (fs : List (ℕ × List (List WS))) (nd : Nd) (C : List ℕ) (tw : List Tw) :
    ℕ → ℕ → ℕ → Memo → Memo → Cont → Bool :=
  fun S c D T T2 K => force (zof S) fun Z => fetch m S 0 S (stepB Z fs) T fun k0 r T' =>
    olds S r C k0 T2 fun kl' T2' => twF S tw [] fun tw' => nd (S :: C) tw' kl' c D T' T2' K

noncomputable def node (g : List ℕ) (m d : ℕ) (vs : List ℕ) (fs : List (ℕ × List (List WS))) (k : ℕ) : Nd :=
  Nat.rec (fun _ _ _ _ _ _ _ _ => false) (fun k ih C tw kl c D T T2 K =>
    Bool.rec (force (Nat.mod D (Nat.succ m)) fun x => force (Nat.div D (Nat.succ m)) fun D' =>
    degB g m x C fun b =>
    Bool.rec (K D' T T2)
      (Bool.rec false
        (force (clos tw kl) fun kl' => force (Nat.xor (minus c kl') (Nat.mod D' E64)) fun c' =>
         force (Bool.rec c' (Nat.land c' (nth vs x)) (Nat.ble (Nat.succ x) m)) fun td =>
          loop tw (child m fs ih C tw) K 5000 td c' D' T T2)
        (Bool.rec true (Nat.ble (Nat.succ b) d) (Nat.ble (Nat.succ x) m)))
      (Bool.rec true (Nat.ble d (Nat.add b (Nat.succ k))) (Nat.ble (Nat.succ x) m)))
      false (Nat.beq D 1)) k

noncomputable def sizes (i : ℕ) : List ℕ :=
  Nat.rec [1, 0, 0, 0, 0, 0, 0, 0] (fun i ih => force (Nat.pow 2 i) fun p =>
    nfN (List.rec (fun _ => []) (fun x _ ih prev => Nat.lor x (Nat.shiftLeft prev p) :: ih x) ih 0)
      fun l => l) i

noncomputable def closed (g : List ℕ) (m : ℕ) (y : ℕ) : ℕ → ℕ :=
  Nat.rec (fun c => c) (fun y ih c =>
    force (minus c (prod (Nat.pow 7 y) (Nat.lor (nth g y) (Nat.pow 2 y)) 0 m)) ih) y

noncomputable def rowsOf (G m : ℕ) : List ℕ :=
  Nat.rec (fun _ => []) (fun _ ih G =>
    Nat.land G (Nat.sub (Nat.pow 2 m) 1) :: force (Nat.shiftRight G m) ih) m G

def TR : List ℕ := [22, 141, 107, 278, 105, 20, 148, 66, 8, 0, 0]

noncomputable def szUnion (sz : List ℕ) (lo hi : ℕ) : ℕ :=
  Nat.rec 0 (fun i ih => Bool.rec ih (Nat.lor ih (sz.getD i 0)) (Nat.ble lo i)) hi

noncomputable def symB (g : List ℕ) (m : ℕ) : Bool :=
  allB (fun i => force (nth g i) fun r => allB (fun j => Bool.rec (Bool.rec true false (tb r j)) (tb r j)
    (tb (nth g j) i)) i) m

noncomputable def vsets (m : ℕ) : List ℕ :=
  (Nat.rec (fun acc => acc) (fun x ih acc =>
    ih (prod 18446744073709551615 (Nat.pow 2 x) (Nat.pow 2 x) m :: acc)) m : List ℕ → List ℕ) []

abbrev Fs := List (ℕ × List (List WS))

def R8 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0]

abbrev GS := List EN × List EN

noncomputable def root {α : Type} (m d G : ℕ) (gs : GS) (x : ℕ) (bad : α)
    (K : List ℕ → List ℕ → List Tw → Fs → ℕ → ℕ → α) : α :=
  nfN (pats TR 11) fun P => nfN (vsets m) fun vs => nfN (sizes m) fun sz =>
  force (Nat.lor 18446744073709551615 (Nat.shiftLeft (szUnion sz (d - 1) 7) 64)) fun sz =>
  nfN (rowsOf G m) fun g => Bool.rec bad (Bool.rec bad (twins g m m [] fun tw =>
    facts P 11 true g m gs.1 0 [] fun kl ts =>
    nfN (pats R8 8) fun P8 => facts P8 8 true g m gs.2 kl ts fun kl ts => toWs ts [] fun ws =>
    bundle ws (Nat.mul ones8 1048577) 0 [] [] fun fs =>
    force (closed g m m sz) fun c => force (clos tw kl) fun kl' => force (minus c kl') fun c' =>
    force (Bool.rec c' (Nat.land c' (nth vs x)) (Nat.ble (Nat.succ x) m)) fun td => K g vs tw fs td c')
    (Bool.rec true (Nat.ble (Nat.succ (dB g m x [])) d) (Nat.ble (Nat.succ x) m))) (symB g m)

noncomputable def seg (m d G : ℕ) (gs : GS) (x : ℕ) (ex ks : List ℕ) (z : Bool)
    (D : ℕ) : Bool :=
  root m d G gs x false fun g vs tw fs td c => skip tw ex td c fun td c =>
    pick tw (child m fs (node g m d vs fs (d - 1)) [] tw) ks (fun td c D T T2 =>
      Bool.rec (loop tw (child m fs (node g m d vs fs (d - 1)) [] tw) (fun _ _ _ => true) 5000 td c D T T2)
        true z) td c D .nil .nil

noncomputable def cut {α : Type} (t k : ℕ) (K : ℕ → ℕ → α) : α :=
  force (Nat.mod t k) fun a => force (Nat.div t k) fun b => K a b

noncomputable def pop (x : ℕ) : ℕ :=
  Nat.mod (Nat.land (Nat.mul x 0x10000200004000080001) 0x42108421084210842108421) 31

noncomputable def pickB (c d : ℕ) : ℕ :=
  force (Nat.rec c (fun _ y => force y fun x => Nat.land x (Nat.sub x 1)) d) fun x =>
    Nat.xor x (Nat.land x (Nat.sub x 1))

noncomputable def posB (b : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight 0x129a0054b8003314078000044e468160002030000200400 (Nat.mul 5 (Nat.mod b 37))) 31

abbrev Tab := ℕ × ℕ × ℕ × ℕ × ℕ

noncomputable def cand (A u mk r full : ℕ) : ℕ :=
  Bool.rec (minus (Nat.xor full u) (Nat.shiftRight A (Nat.mul 20 r)))
    (Nat.land (Nat.xor full u) (Nat.shiftRight A (Nat.mul 20 r))) (tb mk r)

noncomputable def addR (G m full p A : ℕ) (P : List ℕ) (r : ℕ) : ℕ :=
  Nat.lor A (Nat.mul (Nat.land (Nat.shiftRight G (Nat.mul m p)) full) (nth P r))

noncomputable def roles {α : Type} (G m B full mk sk : ℕ) (P : List ℕ) (K : ℕ → ℕ → α) :
    ℕ → ℕ → ℕ → ℕ → ℕ → α :=
  Nat.rec (fun _ _ _ e t => K e t) (fun _ ih O A u e t => cut O 16 fun r O => Bool.rec
    (force (cand A u mk r full) fun c => cut t (pop c) fun d t => force (pickB c d) fun b => force (posB b) fun p =>
      force (addR G m full p A P r) fun A => force (Nat.lor u b) fun u =>
      force (Nat.add e (Nat.mul p (Nat.pow B r))) fun e => ih O A u e t)
    (ih O A u e t) (tb sk r)) 11

noncomputable def fixd {α : Type} (B n : ℕ) (K : ℕ → ℕ → α) : ℕ → ℕ → ℕ → ℕ → α :=
  Nat.rec (fun _ _ sk e => K sk e) (fun _ ih T p sk e => cut T 16 fun r T => force (Nat.succ p) fun p' =>
    Bool.rec (force (Nat.lor sk (Nat.pow 2 r)) fun sk => force (Nat.add e (Nat.mul p (Nat.pow B r))) fun e =>
      ih T p' sk e) (ih T p' sk e) (Nat.beq r 15)) n

noncomputable def readE {α : Type} (Tb : Tab) (P P' : List ℕ) (G m full ty mk dg t : ℕ)
    (K : ℕ → EN → ℕ → α) : α :=
  force (Nat.land (Nat.shiftRight Tb.2.1 (Nat.mul 36 ty)) 68719476735) fun T => cut T 16 fun kd T =>
  cut T 16 fun row T => cut T 16 fun q T => force (Nat.add (Nat.succ m) q) fun B =>
  fixd B (Nat.succ q) (fun sk e => roles G m B full mk sk (Bool.rec P P' (tb kd 0)) (fun e t =>
      force (Nat.add e (Nat.mul dg (Nat.pow B (Nat.land (Nat.shiftRight 0x7a8b (Nat.mul 4 kd)) 15)))) fun e =>
      K kd (q, e) t) (Nat.shiftRight Tb.1 (Nat.mul 44 row)) 0 0 e t)
    T m (Nat.land (Nat.shiftRight 0x780400700000 (Nat.mul 12 kd)) 4095) 0

noncomputable def readZ {α : Type} (k : ℕ) (K : ℕ → ℕ → α) : ℕ → ℕ → α :=
  Nat.rec K (fun _ ih z N => cut N k fun d N => force (Nat.add z d) fun z =>
    Bool.rec (K z N) (ih z N) (Nat.beq (Nat.succ d) k)) 500

noncomputable def readS {α : Type} (Tb : Tab) (raw : Bool) (z N : ℕ) (K : ℕ → ℕ → ℕ → ℕ → α) : α :=
  Bool.rec
    (cut (Nat.land (Nat.shiftRight Tb.2.2.2.2 (Nat.mul 24 z)) 16777215) 512 fun ty x => cut x 512 fun i dg =>
      force (Nat.land (Nat.shiftRight Tb.2.2.1 (Nat.mul 12 i)) 4095) fun mk => K ty mk dg N)
    (cut z Tb.2.2.2.1 fun i ty => force (Nat.land (Nat.shiftRight Tb.2.2.1 (Nat.mul 12 i)) 4095) fun mk =>
      force (Nat.land (Nat.shiftRight Tb.2.1 (Nat.add (Nat.mul 36 ty) 8)) 15) fun q =>
      Bool.rec (force (Nat.pow q (pop mk)) fun Q => cut N (Nat.succ Q) fun d N =>
        Bool.rec (K ty mk d N) (cut N 8192 fun d N => K ty mk d N) (Nat.beq d Q)) (K ty mk 0 N) (Nat.ble q 1)) raw

noncomputable def readL {α : Type} (Tb : Tab) (P P' : List ℕ) (G m full : ℕ) (raw : Bool) (k n : ℕ)
    (K : ℕ → List EN → List EN → α) : ℕ → ℕ → List EN → List EN → α :=
  Nat.rec (fun _ N a b => K N a b) (fun _ ih z N a b => readZ k (fun z N => readS Tb raw z N fun ty mk dg N =>
    readE Tb P P' G m full ty mk dg N fun kd x N =>
    Bool.rec (ih z N (x :: a) b) (ih z N a (x :: b)) (tb kd 0)) z N) n

noncomputable def readG (Tb : Tab) (G m N : ℕ) : GS × ℕ :=
  nfN (pats TR 11) fun P => nfN (pats R8 8) fun P' => force (Nat.sub (Nat.pow 2 m) 1) fun full =>
  cut N 32 fun k N => cut N 2048 fun n N => readL Tb P P' G m full false (Nat.pow 2 k) n
    (fun N a b => cut N 32 fun k N => cut N 2048 fun n N => readL Tb P P' G m full true (Nat.pow 2 k) n
      (fun N a b => ((a, b), N)) 0 N a b) 0 N [] []

noncomputable def iso (X P : List ℕ) (n D : ℕ) : ℕ × ℕ :=
  force (Nat.sub (Nat.pow 2 n) 1) fun full => force (Nat.div (Nat.sub (Nat.pow 2 (Nat.mul 20 n)) 1) 1048575) fun I =>
  (List.rec (fun _ _ _ e _ t => (e, t)) (fun p _ ih j A u e w t =>
    force (minus (Nat.xor full u) (Nat.shiftRight A j)) fun c => force (pop c) fun k => cut t k fun d t =>
    force (pickB c d) fun b => force (posB b) fun y => force (nth X y) fun r =>
    force (Nat.lor A (Nat.lor (Nat.mul r p) (Nat.mul (Nat.xor full r) (Nat.xor I p)))) fun A =>
    force (Nat.add j 20) fun j => force (Nat.lor u b) fun u => force (Nat.add e (Nat.mul y w)) fun e =>
    force (Nat.mul w n) fun w => ih j A u e w t) P :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ) 0 0 0 0 1 D

lemma tb_eq (m n : ℕ) : tb m n = m.testBit n := by
  have h : Nat.land (Nat.shiftRight m n) 1 = m / 2 ^ n % 2 := by
    rw [show Nat.land (Nat.shiftRight m n) 1 = (m >>> n) &&& 1 from rfl, Nat.and_one_is_mod,
      Nat.shiftRight_eq_div_pow]
  rw [Nat.testBit_eq_decide_div_mod_eq, tb, h, Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_iff]

@[simp] lemma force_eq {α : Type} (n : ℕ) (f : ℕ → α) : force n f = f n := by
  cases n <;> rfl

@[simp] lemma nfN_eq {α : Type} (l : List ℕ) (k : List ℕ → α) : nfN l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x r ih =>
    change force x (fun y => nfN r fun t => k (y :: t)) = _
    rw [force_eq, ih]

lemma brec_true {a b : Bool} : (Bool.rec false a b : Bool) = true ↔ b = true ∧ a = true := by
  cases b <;> simp

lemma brec_eq {α : Type} {x y : α} {b : Bool} : (Bool.rec x y b : α) = if b = true then y else x := by
  cases b <;> rfl

lemma nth_eq (l : List ℕ) (i : ℕ) : nth l i = l.getD i 0 := by
  induction l generalizing i with
  | nil => rfl
  | cons x r ih => cases i with
    | zero => rfl
    | succ i => exact (ih i).trans (by simp)

lemma allN_iff {l : List ℕ} {p : ℕ → Bool} : allN l p = true ↔ ∀ x ∈ l, p x = true := by
  induction l with
  | nil => simp [allN]
  | cons x r ih =>
    rw [show allN (x :: r) p = Bool.rec false (allN r p) (p x) from rfl, brec_true, ih]; simp

lemma testBit_land (a b i : ℕ) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) :=
  Nat.testBit_and a b i

lemma testBit_lor (a b i : ℕ) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) :=
  Nat.testBit_or a b i

lemma testBit_xor' (a b i : ℕ) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) :=
  Nat.testBit_xor a b i

lemma testBit_shl (a b i : ℕ) : (Nat.shiftLeft a b).testBit i = (decide (b ≤ i) && a.testBit (i - b)) :=
  Nat.testBit_shiftLeft a

lemma testBit_shr (a b i : ℕ) : (Nat.shiftRight a b).testBit i = a.testBit (b + i) :=
  Nat.testBit_shiftRight a

lemma testBit_pow2 (a i : ℕ) : (Nat.pow 2 a).testBit i = decide (a = i) :=
  Nat.testBit_two_pow

lemma testBit_minus (c K i : ℕ) : (minus c K).testBit i = (c.testBit i && !K.testBit i) := by
  rw [minus, testBit_xor', testBit_land]
  cases c.testBit i <;> cases K.testBit i <;> rfl

def Bad (m k y S : ℕ) : Prop := ∀ i < m, k.testBit i = true → S.testBit i = y.testBit i

noncomputable def prd (k y m : ℕ) : ℕ :=
  Nat.rec 1 (fun i P => if k.testBit i = true then
    (if y.testBit i = true then Nat.shiftLeft P (Nat.pow 2 i) else P)
    else Nat.lor P (Nat.shiftLeft P (Nat.pow 2 i))) m

lemma testBit_prd (k y m : ℕ) : ∀ S, (prd k y m).testBit S = true ↔ S < 2 ^ m ∧ Bad m k y S := by
  induction m with
  | zero =>
    intro S
    rw [show prd k y 0 = 2 ^ 0 from rfl, Nat.testBit_two_pow]
    simp only [pow_zero, Nat.lt_one_iff, decide_eq_true_eq]
    exact ⟨fun h => ⟨h.symm, fun i hi => absurd hi (by omega)⟩, fun h => h.1.symm⟩
  | succ i ih =>
    intro S
    have e : prd k y (i + 1) = if k.testBit i = true then
        (if y.testBit i = true then Nat.shiftLeft (prd k y i) (Nat.pow 2 i) else prd k y i)
        else Nat.lor (prd k y i) (Nat.shiftLeft (prd k y i) (Nat.pow 2 i)) := rfl
    have hs : ∀ S, (Nat.shiftLeft (prd k y i) (Nat.pow 2 i)).testBit S = true ↔
        2 ^ i ≤ S ∧ S < 2 ^ (i + 1) ∧ Bad i k y S := by
      intro S
      rw [testBit_shl, Bool.and_eq_true, decide_eq_true_eq, ih]
      change 2 ^ i ≤ S ∧ (S - 2 ^ i < 2 ^ i ∧ _) ↔ _
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, by rw [pow_succ]; omega, fun j hj hk => ?_⟩
        rw [← h3 j hj hk]
        obtain ⟨T, rfl⟩ := Nat.exists_eq_add_of_le h1
        rw [Nat.testBit_two_pow_add_gt hj, show 2 ^ i + T - Nat.pow 2 i = T by change 2 ^ i + T - 2 ^ i = T; omega]
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, by rw [pow_succ] at h2; omega, fun j hj hk => ?_⟩
        rw [← h3 j hj hk]
        obtain ⟨T, rfl⟩ := Nat.exists_eq_add_of_le h1
        rw [Nat.testBit_two_pow_add_gt hj, show 2 ^ i + T - Nat.pow 2 i = T by change 2 ^ i + T - 2 ^ i = T; omega]
    have hbig : ∀ S, 2 ^ i ≤ S → S < 2 ^ (i + 1) → S.testBit i = true := by
      intro S h1 h2
      obtain ⟨T, rfl⟩ := Nat.exists_eq_add_of_le h1
      rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (by rw [pow_succ] at h2; omega)]; rfl
    have hsm : ∀ S, S < 2 ^ i → S.testBit i = false := fun S h => Nat.testBit_lt_two_pow h
    have hB : Bad (i + 1) k y S ↔ Bad i k y S ∧ (k.testBit i = true → S.testBit i = y.testBit i) := by
      constructor
      · exact fun h => ⟨fun j hj => h j (by omega), h i (by omega)⟩
      · rintro ⟨h1, h2⟩ j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
        exacts [h1 j h, h2]
    have hlt : S < 2 ^ i → S < 2 ^ (i + 1) := fun h => h.trans (Nat.pow_lt_pow_right (by norm_num) (by omega))
    rw [e, hB]
    split_ifs with h1 h2
    · rw [hs]
      constructor
      · rintro ⟨a, b, c⟩; exact ⟨b, c, fun _ => by rw [hbig S a b, h2]⟩
      · rintro ⟨a, b, c⟩
        refine ⟨?_, a, b⟩
        by_contra hc
        have := c h1
        rw [hsm S (by omega), h2] at this
        exact absurd this (by simp)
    · rw [ih]
      constructor
      · rintro ⟨a, b⟩; exact ⟨hlt a, b, fun _ => by rw [hsm S a]; simpa using h2⟩
      · rintro ⟨a, b, c⟩
        refine ⟨?_, b⟩
        by_contra hc
        have := c h1
        rw [hbig S (by omega) a] at this
        exact h2 this.symm
    · rw [testBit_lor, Bool.or_eq_true, ih, hs]
      constructor
      · rintro (⟨a, b⟩ | ⟨a, b, c⟩)
        exacts [⟨hlt a, b, fun h => absurd h h1⟩, ⟨b, c, fun h => absurd h h1⟩]
      · rintro ⟨a, b, -⟩
        by_cases hc : S < 2 ^ i
        exacts [Or.inl ⟨hc, b⟩, Or.inr ⟨by omega, a, b⟩]

lemma testBit_low (t i : ℕ) : (Nat.mod t E64).testBit (i + 64) = false := by
  rw [show Nat.mod t E64 = t % 2 ^ 64 from rfl, Nat.testBit_mod_two_pow]
  simp

lemma prod_eq (t k y m : ℕ) : prod t k y m = Nat.lor (Nat.shiftLeft (prd k y m) 64) (Nat.mod t E64) := by
  rw [prod, force_eq]
  have ht : ∀ i, 64 ≤ i → (Nat.mod t E64).testBit i = false := fun i hi => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
    exact testBit_low t j
  generalize Nat.mod t E64 = T at ht
  induction m with
  | zero =>
    change Nat.lor E64 T = Nat.lor (Nat.shiftLeft 1 64) T
    rw [show Nat.shiftLeft 1 64 = E64 by decide]
  | succ i ih =>
    change force (Nat.rec (Nat.lor E64 T) (fun i ih => force ih fun P => Bool.rec
      (Nat.lor P (Nat.shiftLeft (Nat.xor P T) (Nat.pow 2 i)))
      (Bool.rec P (Nat.lor (Nat.shiftLeft (Nat.xor P T) (Nat.pow 2 i)) T) (tb y i)) (tb k i)) i : ℕ) _ = _
    rw [force_eq, ih, show prd k y (i + 1) = if k.testBit i = true then
      (if y.testBit i = true then Nat.shiftLeft (prd k y i) (Nat.pow 2 i) else prd k y i)
      else Nat.lor (prd k y i) (Nat.shiftLeft (prd k y i) (Nat.pow 2 i)) from rfl, brec_eq, brec_eq,
      tb_eq, tb_eq]
    generalize prd k y i = a
    generalize Nat.pow 2 i = p
    have hx : Nat.xor (Nat.lor (Nat.shiftLeft a 64) T) T = Nat.shiftLeft a 64 := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [testBit_xor', testBit_lor, testBit_shl]
      by_cases hj : 64 ≤ j
      · rw [ht j hj]; simp
      · simp [hj]
    have hs : Nat.shiftLeft (Nat.shiftLeft a 64) p = Nat.shiftLeft (Nat.shiftLeft a p) 64 := by
      change (a <<< 64) <<< p = (a <<< p) <<< 64
      rw [← Nat.shiftLeft_add, ← Nat.shiftLeft_add, add_comm]
    have hl : ∀ u w, Nat.shiftLeft (Nat.lor u w) 64 = Nat.lor (Nat.shiftLeft u 64) (Nat.shiftLeft w 64) := by
      intro u w
      apply Nat.eq_of_testBit_eq
      intro j
      rw [testBit_lor, testBit_shl, testBit_shl, testBit_shl, testBit_lor]
      cases decide (64 ≤ j) <;> simp
    rw [hx, hs]
    split_ifs
    · rfl
    · rfl
    · rw [hl]
      apply Nat.eq_of_testBit_eq
      intro j
      simp only [testBit_lor]
      cases (Nat.shiftLeft a 64).testBit j <;> cases T.testBit j <;> simp

lemma testBit_prod (t k y m S : ℕ) :
    (prod t k y m).testBit (S + 64) = true ↔ S < 2 ^ m ∧ Bad m k y S := by
  rw [prod_eq, testBit_lor, testBit_low, Bool.or_false, testBit_shl, Nat.add_sub_cancel, ← testBit_prd]
  simp

lemma testBit_tag (A t S : ℕ) : (Nat.xor A (Nat.mod t E64)).testBit (S + 64) = A.testBit (S + 64) := by
  rw [testBit_xor', testBit_low, Bool.xor_false]

def NA (R : List ℕ) (n i j : ℕ) : Prop := i < n ∧ j < n ∧ i ≠ j ∧ (R.getD i 0).testBit j = false

lemma testBit_patOf (R i : ℕ) (n : ℕ) : ∀ j < n, j ≠ i → R.testBit j = false →
    (patOf R i n).testBit (20 * j) = true := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    intro j hj hji hR
    rw [show patOf R i (n + 1) = Bool.rec (Bool.rec (Nat.lor (patOf R i n) (Nat.pow 2 (Nat.mul 20 n)))
      (patOf R i n) (Nat.beq n i)) (patOf R i n) (tb R n) from rfl, brec_eq, brec_eq, tb_eq]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
    · have := ih j h hji hR
      split_ifs
      exacts [this, this, by rw [testBit_lor, this, Bool.true_or]]
    · rw [if_neg (by simp [hR]), if_neg (by simpa using hji), testBit_lor, testBit_pow2]
      simp

lemma pats_getD (R : List ℕ) (n : ℕ) : (pats R n).length = R.length ∧
    ∀ i < R.length, (pats R n).getD i 0 = patOf (R.getD i 0) i n := by
  have key : ∀ (R : List ℕ) (a : ℕ),
      ((List.rec (fun _ => []) (fun r _ ih i => patOf r i n :: ih (Nat.succ i)) R : ℕ → List ℕ) a).length
        = R.length ∧ ∀ i < R.length,
      ((List.rec (fun _ => []) (fun r _ ih i => patOf r i n :: ih (Nat.succ i)) R : ℕ → List ℕ) a).getD i 0
        = patOf (R.getD i 0) (a + i) n := by
    intro R
    induction R with
    | nil => exact fun a => ⟨rfl, fun i hi => by simp at hi⟩
    | cons r R ih =>
      intro a
      obtain ⟨h1, h2⟩ := ih (a + 1)
      refine ⟨by simpa using h1, fun i hi => ?_⟩
      cases i with
      | zero => rfl
      | succ i =>
        have := h2 i (by simpa using hi)
        rw [show a + (i + 1) = a + 1 + i by ring]
        simpa using this
  obtain ⟨h1, h2⟩ := key R 0
  exact ⟨h1, fun i hi => (h2 i hi).trans (by rw [Nat.zero_add])⟩

lemma testBit_spread (P : List ℕ) : ∀ (ps : List ℕ) (i s : ℕ), i < P.length → i < ps.length →
    (P.getD i 0).testBit s = true → (spread P ps).testBit (s + ps.getD i 0) = true := by
  induction P with
  | nil => intro ps i s h; simp at h
  | cons x P ih =>
    intro ps i s h1 h2 h3
    cases ps with
    | nil => simp at h2
    | cons p ps =>
      rw [show spread (x :: P) (p :: ps) = Nat.lor (Nat.shiftLeft x p) (spread P ps) from rfl, testBit_lor,
        testBit_shl]
      cases i with
      | zero =>
        have : x.testBit s = true := by simpa using h3
        simp [this]
      | succ i =>
        have := ih ps i s (by simpa using h1) (by simpa using h2) (by simpa using h3)
        simp only [List.getD_cons_succ]
        rw [this, Bool.or_true]

lemma testBit_blk (A j b : ℕ) (hb : b < 20) : (blk A j).testBit b = A.testBit (20 * j + b) := by
  rw [blk, testBit_land, testBit_shr, show (1048575 : ℕ) = 2 ^ 20 - 1 by norm_num,
    Nat.testBit_two_pow_sub_one]
  simp [hb]

lemma distinct_spec (l : List ℕ) : ∀ u, distinct l u = true → l.Nodup ∧ ∀ p ∈ l, u.testBit p = false := by
  induction l with
  | nil => simp
  | cons p l ih =>
    intro u h
    rw [show distinct (p :: l) u = Bool.rec (force (Nat.lor u (Nat.pow 2 p)) (distinct l)) false (tb u p)
      from rfl, brec_eq, tb_eq, force_eq] at h
    split_ifs at h with h1
    obtain ⟨h2, h3⟩ := ih _ h
    have h4 : ∀ q ∈ l, u.testBit q = false ∧ p ≠ q := by
      intro q hq
      have := h3 q hq
      rw [testBit_lor, testBit_pow2] at this
      simpa using this
    refine ⟨List.nodup_cons.mpr ⟨fun h => (h4 p h).2 rfl, h2⟩, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    exacts [by simpa using h1, (h4 q hq).1]

lemma pairs_spec (p : ℕ) (hp : p < 20) (n : ℕ) : ∀ W b, b < 20 → W.testBit b = true →
    ∃ w ∈ pairs p n W, w.testBit p = true ∧ w.testBit b = true := by
  induction n with
  | zero =>
    intro W b hb _
    refine ⟨1048575, by simp [pairs], ?_⟩
    rw [show (1048575 : ℕ) = 2 ^ 20 - 1 by norm_num, Nat.testBit_two_pow_sub_one,
      Nat.testBit_two_pow_sub_one]
    simp [hb, hp]
  | succ n ih =>
    intro W b hb hW
    have h0 : Nat.beq W 0 = false := by
      by_contra h
      have : W = 0 := Nat.eq_of_beq_eq_true (by simpa using h)
      subst this; simp at hW
    rw [show pairs p (n + 1) W = Bool.rec (force (lg 5 W 0) fun b =>
      Nat.lor (Nat.pow 2 p) (Nat.pow 2 b) :: pairs p n (Nat.xor W (Nat.pow 2 b))) [] (Nat.beq W 0) from rfl,
      h0]
    simp only [force_eq]
    generalize lg 5 W 0 = c
    by_cases hc : c = b
    · subst hc
      exact ⟨_, List.mem_cons_self, by rw [testBit_lor, testBit_pow2]; simp, by rw [testBit_lor, testBit_pow2, testBit_pow2]; simp⟩
    · obtain ⟨w, h1, h2⟩ := ih (Nat.xor W (Nat.pow 2 c)) b hb (by
        rw [testBit_xor', testBit_pow2, hW]; simp [hc])
      exact ⟨w, List.mem_cons_of_mem _ h1, h2⟩

lemma viol_spec (g : List ℕ) (m A : ℕ) (hm : m ≤ 20) (ps : List ℕ) : ∀ (a t b : ℕ), t < ps.length →
    ps.getD t 0 < m → b < ps.getD t 0 → (blk A (a + t)).testBit b = true →
    (nth g (ps.getD t 0)).testBit b = true →
    ∃ w ∈ viol g m A ps a, w.testBit (ps.getD t 0) = true ∧ w.testBit b = true := by
  induction ps with
  | nil => intro a t b h; simp at h
  | cons p ps ih =>
    intro a t b h1 h2 h3 h4 h5
    have e : viol g m A (p :: ps) a = Bool.rec (force (Nat.succ a) (viol g m A ps))
      (pairs p 20 (Nat.land (Nat.land (blk A a) (nth g p)) (Nat.sub (Nat.pow 2 p) 1)) ++
        force (Nat.succ a) (viol g m A ps)) (Nat.ble (Nat.succ p) m) := rfl
    rw [e, brec_eq, force_eq]
    cases t with
    | zero =>
      simp only [List.getD_cons_zero] at h2 h3 h5 ⊢
      rw [if_pos (Nat.ble_eq.mpr h2)]
      obtain ⟨w, h6, h7⟩ := pairs_spec p (by omega) 20
        (Nat.land (Nat.land (blk A a) (nth g p)) (Nat.sub (Nat.pow 2 p) 1)) b (by omega) (by
          rw [testBit_land, testBit_land, show Nat.sub (Nat.pow 2 p) 1 = 2 ^ p - 1 from rfl,
            Nat.testBit_two_pow_sub_one, h5]
          simpa [h3] using h4)
      exact ⟨w, List.mem_append_left _ h6, h7⟩
    | succ t =>
      simp only [List.getD_cons_succ] at h2 h3 h5 ⊢
      obtain ⟨w, h6, h7⟩ := ih (a + 1) t b (by simpa using h1) h2 h3
        (by rw [show a + 1 + t = a + (t + 1) by ring]; exact h4) h5
      split_ifs
      exacts [⟨w, List.mem_append_right _ h6, h7⟩, ⟨w, h6, h7⟩]

lemma ysum_spec (q : ℕ) (vs : List ℕ) : ∀ a, dgOK q vs a = true → ∀ w ∈ vs, ∃ s < q,
    ∀ i, w.testBit i = true → (ysum q s vs a).testBit i = true := by
  induction vs with
  | nil => simp
  | cons x vs ih =>
    intro a h w hw
    rw [show dgOK q (x :: vs) a = Bool.rec false (force (Nat.div a q) (dgOK q vs))
      (Nat.ble (Nat.succ (Nat.mod a q)) q) from rfl, brec_true, force_eq, Nat.ble_eq] at h
    have e : ∀ s, ysum q s (x :: vs) a = if Nat.beq (Nat.mod a q) s = true then
        Nat.lor x (ysum q s vs (Nat.div a q)) else ysum q s vs (Nat.div a q) := by
      intro s
      rw [show ysum q s (x :: vs) a = force (Nat.div a q) fun a' =>
        Bool.rec (ysum q s vs a') (Nat.lor x (ysum q s vs a')) (Nat.beq (Nat.mod a q) s) from rfl, force_eq,
        brec_eq]
    rcases List.mem_cons.mp hw with rfl | hw
    · refine ⟨_, h.1, fun i hi => ?_⟩
      rw [e, if_pos (Nat.beq_refl _), testBit_lor, hi, Bool.true_or]
    · obtain ⟨s, h1, h2⟩ := ih _ h.2 w hw
      refine ⟨s, h1, fun i hi => ?_⟩
      rw [e]
      split_ifs
      exacts [by rw [testBit_lor, h2 i hi, Bool.or_true], h2 i hi]

lemma xs_spec (A p : ℕ) (ps : List ℕ) : ∀ (a t : ℕ), ps.Nodup → t < ps.length → ps.getD t 0 = p →
    xs A p ps a = blk A (a + t) := by
  induction ps with
  | nil => intro a t _ h; simp at h
  | cons x ps ih =>
    intro a t hn h1 h2
    rw [show xs A p (x :: ps) a = Bool.rec (force (Nat.succ a) (xs A p ps)) (blk A a) (Nat.beq x p) from rfl,
      brec_eq, force_eq]
    cases t with
    | zero => rw [if_pos (by simpa using h2)]; rfl
    | succ t =>
      have h3 : t < ps.length := by simpa using h1
      have h4 : ps.getD t 0 = p := by simpa using h2
      have h5 : x ≠ p := by
        rintro rfl
        refine (List.nodup_cons.mp hn).1 ?_
        rw [← h4, List.getD_eq_getElem _ _ h3]
        exact List.getElem_mem h3
      rw [if_neg (by simpa using h5), ih (a + 1) t (List.nodup_cons.mp hn).2 h3 h4]
      congr 1; ring

structure SOK (b m A : ℕ) (ps vs : List ℕ) (a s : ℕ) (x : Slot) : Prop where
  v : (xs A (m + 1 + s) ps 0).testBit m = false
  x1 : ∀ i < m, (xs A (m + 1 + s) ps 0).testBit i = true → x.1.testBit i = true ∧ x.2.1.testBit i = false
  y1 : ∀ i, (ysum b s vs a).testBit i = true → x.1.testBit i = true ∧ x.2.1.testBit i = true
  wf : ∃ t, x.2.2 = prod t x.1 x.2.1 m

lemma slots_spec {b m A a : ℕ} {ps vs : List ℕ} {bad : Bool} {K : List Slot → Bool} (q : ℕ) :
    ∀ acc, slots b m A a ps vs bad q acc K = true → bad = true ∨
      ∃ t, t.length = q ∧ K (t ++ acc) = true ∧ ∀ s < q, SOK b m A ps vs a s (t.getD s (0, 0, 0)) := by
  induction q with
  | zero => exact fun acc h => Or.inr ⟨[], rfl, h, fun s hs => by omega⟩
  | succ q ih =>
    intro acc h
    have e : slots b m A a ps vs bad (q + 1) acc K = force (xs A (Nat.add (Nat.succ m) q) ps 0) fun Q =>
      force (Nat.land Q (Nat.sub (Nat.pow 2 m) 1)) fun X => force (ysum b q vs a) fun Y =>
      Bool.rec (Bool.rec bad (force (Nat.lor X Y) fun k => force (prod (Nat.add k (Nat.mul 1048576 Y)) k Y m) fun B =>
        slots b m A a ps vs bad q ((k, Y, B) :: acc) K) (Nat.beq (Nat.land X Y) 0)) bad (tb Q m) := rfl
    rw [e] at h
    simp only [force_eq, brec_eq, tb_eq] at h
    split_ifs at h with h1 h2
    · exact Or.inl h
    · rcases ih _ h with h3 | ⟨t, h3, h4, h5⟩
      · exact Or.inl h3
      · refine Or.inr ⟨t ++ [_], by simp [h3], by simpa using h4, fun s hs => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs' | rfl
        · rw [List.getD_append _ _ _ _ (by omega)]
          exact h5 s hs'
        · rw [List.getD_append_right _ _ _ _ (by omega), h3, Nat.sub_self]
          simp only [List.getD_cons_zero]
          have h6 := Nat.eq_of_beq_eq_true h2
          have h7 : ∀ i, i < m → (xs A (Nat.add (Nat.succ m) s) ps 0).testBit i = true →
              (ysum b s vs a).testBit i = false := by
            intro i hi hx
            have := congrArg (fun z => Nat.testBit z i) h6
            simp only [testBit_land] at this
            rw [show Nat.sub (Nat.pow 2 m) 1 = 2 ^ m - 1 from rfl, Nat.testBit_two_pow_sub_one, hx] at this
            simpa [hi] using this
          refine ⟨by simpa using h1, fun i hi hx => ⟨?_, h7 i hi hx⟩, fun i hy => ⟨?_, hy⟩, ⟨_, rfl⟩⟩
          · change (_ % 2 ^ m ||| ysum b s vs a).testBit i = true
            rw [Nat.testBit_or, Nat.testBit_mod_two_pow]
            simp only [hi, decide_true, Bool.true_and, Bool.or_eq_true]
            exact Or.inl hx
          · change (_ % 2 ^ m ||| ysum b s vs a).testBit i = true
            rw [Nat.testBit_or, hy, Bool.or_true]
    · exact Or.inl h

lemma digits_length (B r : ℕ) : ∀ e, (digits B r e).length = r := by
  induction r with
  | zero => exact fun _ => rfl
  | succ r ih =>
    intro e
    rw [show digits B (r + 1) e = Nat.mod e B :: force (Nat.div e B) (digits B r) from rfl, force_eq,
      List.length_cons, ih]

structure EOK (R : List ℕ) (n : ℕ) (vf : Bool) (g : List ℕ) (m q : ℕ) (ps : List ℕ) (t : List Slot) :
    Prop where
  len : ps.length = n
  nodup : ps.Nodup
  bound : ∀ p ∈ ps, p < m + 1 + q
  vuse : m ∈ ps → vf = true
  tlen : t.length = q
  hh : ∀ i j, NA R n i j → ps.getD j 0 < m → ps.getD i 0 < ps.getD j 0 →
    (nth g (ps.getD j 0)).testBit (ps.getD i 0) = true →
    ∃ s < q, ∀ p, p = ps.getD i 0 ∨ p = ps.getD j 0 →
      (t.getD s (0, 0, 0)).1.testBit p = true ∧ (t.getD s (0, 0, 0)).2.1.testBit p = true
  hs : ∀ i j s, NA R n i j → ps.getD i 0 < m → s < q → ps.getD j 0 = m + 1 + s →
    (t.getD s (0, 0, 0)).1.testBit (ps.getD i 0) = true ∧
      (t.getD s (0, 0, 0)).2.1.testBit (ps.getD i 0) = false
  hv : ∀ i j s, NA R n i j → ps.getD i 0 = m → s < q → ps.getD j 0 ≠ m + 1 + s
  wf : ∀ x ∈ t, ∃ s, x.2.2 = prod s x.1 x.2.1 m

lemma entry_spec {R : List ℕ} {n : ℕ} (hR : R.length = n) {vf : Bool} {g : List ℕ} {m q e : ℕ}
    (hm : m < 20) {bad : Bool} {K : List Slot → Bool}
    (h : entry (pats R n) n vf g m q e bad K = true) :
    bad = true ∨ ∃ ps t, EOK R n vf g m q ps t ∧ K t = true := by
  rw [entry] at h
  simp only [nfN_eq, force_eq, brec_eq] at h
  split_ifs at h with h0 h1 h2 h3
  rotate_left
  all_goals try exact Or.inl h
  rcases slots_spec q [] h with h4 | ⟨t, h4, h5, h6⟩
  · exact Or.inl h4
  right
  generalize hps : digits (Nat.add (Nat.succ m) q) n e = ps at *
  have hlen : ps.length = n := by rw [← hps, digits_length]
  obtain ⟨hnd, -⟩ := distinct_spec ps 0 h2
  rw [allN_iff] at h1
  have hbd : ∀ p ∈ ps, p < m + 1 + q ∧ (p = m → vf = true) := by
    intro p hp
    have := h1 p hp
    by_cases a : Nat.ble (Nat.succ p) (Nat.add (Nat.succ m) q) = true
    · have a' : p + 1 ≤ m + 1 + q := Nat.ble_eq.mp a
      refine ⟨by omega, fun hpm => ?_⟩
      rw [if_pos a, if_neg (by simp [hpm])] at this
      exact this
    · rw [if_neg a] at this
      exact absurd this (by simp)
  have hmem : ∀ i < n, ps.getD i 0 ∈ ps := fun i hi => by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  have h20 : ∀ p ∈ ps, p < 20 := fun p hp => by
    have := (hbd p hp).1
    have h0' : m + 1 + q ≤ 20 := Nat.ble_eq.mp h0
    omega
  have hblk : ∀ i j, NA R n i j → (blk (spread (pats R n) ps) j).testBit (ps.getD i 0) = true := by
    rintro i j ⟨hi, hj, hij, hb⟩
    obtain ⟨p1, p2⟩ := pats_getD R n
    rw [testBit_blk _ _ _ (h20 _ (hmem i hi))]
    exact testBit_spread _ ps i (20 * j) (by omega) (by omega)
      (by rw [p2 i (by omega)]; exact testBit_patOf _ i n j hj hij.symm hb)
  refine ⟨ps, t, ⟨hlen, hnd, fun p hp => (hbd p hp).1, fun hp => (hbd m hp).2 rfl, h4, ?_, ?_, ?_, ?_⟩,
    by simpa using h5⟩
  · intro i j hij hj hlt hg
    obtain ⟨w, w1, w2, w3⟩ := viol_spec g m (spread (pats R n) ps) (by omega) ps 0 j (ps.getD i 0)
      (by have := hij.2.1; omega) hj hlt (by rw [Nat.zero_add]; exact hblk i j hij) hg
    obtain ⟨s, s1, s2⟩ := ysum_spec q _ _ h3 w w1
    refine ⟨s, s1, ?_⟩
    rintro p (rfl | rfl)
    exacts [(h6 s s1).y1 _ (s2 _ w3), (h6 s s1).y1 _ (s2 _ w2)]
  · intro i j s hij hi hs hj
    refine (h6 s hs).x1 _ hi ?_
    rw [xs_spec _ _ ps 0 j hnd (by have := hij.2.1; omega) hj, Nat.zero_add]
    exact hblk i j hij
  · intro i j s hij hi hs hj
    have := (h6 s hs).v
    rw [xs_spec _ _ ps 0 j hnd (by have := hij.2.1; omega) hj, Nat.zero_add, ← hi, hblk i j hij] at this
    exact absurd this (by simp)
  · intro x hx
    obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hx
    have := (h6 s (by omega)).wf
    rwa [List.getD_eq_getElem _ _ hs] at this

noncomputable def mk (p : ℕ → Prop) (n : ℕ) : ℕ :=
  Nat.rec 0 (fun i ih => if p i then ih ||| 2 ^ i else ih) n

lemma testBit_mk (p : ℕ → Prop) (n i : ℕ) : (mk p n).testBit i = true ↔ i < n ∧ p i := by
  induction n with
  | zero => simp [mk]
  | succ n ih =>
    rw [show mk p (n + 1) = if p n then mk p n ||| 2 ^ n else mk p n from rfl]
    split_ifs with h
    · rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq]
      constructor
      · rintro (⟨a, b⟩ | rfl)
        exacts [⟨by omega, b⟩, ⟨by omega, h⟩]
      · rintro ⟨a, b⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp a with h | rfl
        exacts [Or.inl ⟨h, b⟩, Or.inr rfl]
    · rw [ih]
      constructor
      · rintro ⟨a, b⟩; exact ⟨by omega, b⟩
      · rintro ⟨a, b⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp a with h' | rfl
        exacts [⟨h', b⟩, absurd b h]

noncomputable def cone (G : SimpleGraph (Fin 21)) (m : ℕ) (f : ℕ → Fin 21) (u : Fin 21) : ℕ :=
  mk (fun i => G.Adj u (f i)) m

lemma testBit_cone {G : SimpleGraph (Fin 21)} {m : ℕ} {f : ℕ → Fin 21} {u : Fin 21} {i : ℕ} :
    (cone G m f u).testBit i = true ↔ i < m ∧ G.Adj u (f i) := testBit_mk _ _ _

lemma cone_lt (G : SimpleGraph (Fin 21)) (m : ℕ) (f : ℕ → Fin 21) (u : Fin 21) :
    cone G m f u < 2 ^ m := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [← Bool.not_eq_true, testBit_cone]
  omega

structure Base (G : SimpleGraph (Fin 21)) (m : ℕ) (g : List ℕ) (f : ℕ → Fin 21) : Prop where
  inj : ∀ i < m, ∀ j < m, f i = f j → i = j
  nadj : ∀ i < m, ∀ j < m, i ≠ j → (nth g i).testBit j = false → ¬ G.Adj (f i) (f j)

def Tri (G : SimpleGraph (Fin 21)) : Prop := ∀ x y z, G.Adj x y → G.Adj x z → ¬ G.Adj y z

lemma place {G : SimpleGraph (Fin 21)} (tri : Tri G) {R : List ℕ} {n : ℕ} {vf : Bool} {g : List ℕ}
    {m q : ℕ} {ps : List ℕ} {t : List Slot} (hsym : ∀ i j, NA R n i j → NA R n j i)
    (E : EOK R n vf g m q ps t) {f : ℕ → Fin 21} (hf : Base G m g f) {v : Fin 21}
    (us : List (Fin 21)) (hl : us.length = q) (hnd : us.Nodup)
    (hv : vf = true → (∀ i < m, f i ≠ v ∧ ¬ G.Adj v (f i)) ∧ ∀ u ∈ us, u ≠ v)
    (huf : ∀ u ∈ us, ∀ i < m, u ≠ f i) (hind : ∀ u ∈ us, ∀ w ∈ us, ¬ G.Adj u w)
    (hb : ∀ s < q, Bad m (t.getD s (0, 0, 0)).1 (t.getD s (0, 0, 0)).2.1 (cone G m f (us.getD s v))) :
    ∃ h : ℕ → Fin 21, (∀ i < n, ∀ j < n, h i = h j → i = j) ∧ (∀ i j, NA R n i j → ¬ G.Adj (h i) (h j)) ∧
      ∀ i < n, (∃ p < m, h i = f p) ∨ h i ∈ us ∨ vf = true := by
  let pos : ℕ → Fin 21 := fun p => if p < m then f p else if p = m then v else us.getD (p - m - 1) v
  have p1 : ∀ p < m, pos p = f p := fun p hp => by simp [pos, hp]
  have p2 : pos m = v := by simp [pos]
  have p3 : ∀ s, pos (m + 1 + s) = us.getD s v := fun s => by
    have h1 : ¬ m + 1 + s < m := by omega
    have h2 : m + 1 + s ≠ m := by omega
    have h3 : m + 1 + s - m - 1 = s := by omega
    simp only [pos, h1, h2, h3, if_false]
  have hus : ∀ s < q, us.getD s v ∈ us := fun s hs => by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  have hmem : ∀ i < n, ps.getD i 0 ∈ ps := fun i hi => by
    rw [List.getD_eq_getElem _ _ (by have := E.len; omega)]; exact List.getElem_mem _
  have hne : ∀ i < n, ∀ j < n, i ≠ j → ps.getD i 0 ≠ ps.getD j 0 := by
    intro i hi j hj hij h
    have hlen := E.len
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at h
    exact hij ((List.Nodup.getElem_inj_iff E.nodup).mp h)
  have kind : ∀ p ∈ ps, p < m ∨ (p = m ∧ vf = true) ∨ ∃ s < q, p = m + 1 + s := by
    intro p hp
    have := E.bound p hp
    rcases lt_trichotomy p m with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h, E.vuse (h ▸ hp)⟩)
    · exact Or.inr (Or.inr ⟨p - (m + 1), by omega, by omega⟩)
  have inj' : ∀ p ∈ ps, ∀ p' ∈ ps, p < p' → pos p ≠ pos p' := by
    intro p hp p' hp' hlt
    rcases kind p' hp' with h' | ⟨rfl, hvf⟩ | ⟨s', hs', rfl⟩
    · rw [p1 p (by omega), p1 p' h']
      exact fun h => hlt.ne (hf.inj p (by omega) p' h' h)
    · rw [p1 p hlt, p2]
      exact ((hv hvf).1 p hlt).1
    · rcases kind p hp with h | ⟨rfl, hvf⟩ | ⟨s, hs, rfl⟩
      · rw [p1 p h, p3]
        exact (huf _ (hus s' hs') p h).symm
      · rw [p2, p3]
        exact ((hv hvf).2 _ (hus s' hs')).symm
      · rw [p3, p3, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
        exact fun h => by have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
  have adj' : ∀ i j, NA R n i j → ps.getD i 0 < ps.getD j 0 →
      ¬ G.Adj (pos (ps.getD i 0)) (pos (ps.getD j 0)) := by
    intro i j hij hlt
    have hi := hmem i hij.1
    have hj := hmem j hij.2.1
    rcases kind _ hj with h' | ⟨h', hvf⟩ | ⟨s', hs', h'⟩
    · rw [p1 _ (hlt.trans h'), p1 _ h']
      cases hg : (nth g (ps.getD j 0)).testBit (ps.getD i 0)
      · exact fun h => hf.nadj _ h' _ (hlt.trans h') hlt.ne' hg h.symm
      · obtain ⟨s, hs, h1⟩ := E.hh i j hij h' hlt hg
        have c : ∀ p, p = ps.getD i 0 ∨ p = ps.getD j 0 → p < m → G.Adj (us.getD s v) (f p) := by
          intro p hp hpm
          obtain ⟨h2, h3⟩ := h1 p hp
          have := hb s hs p hpm h2
          rw [h3, testBit_cone] at this
          exact this.2
        exact tri _ _ _ (c _ (Or.inl rfl) (hlt.trans h')) (c _ (Or.inr rfl) h')
    · rw [p1 _ (by omega), h', p2]
      exact fun h => ((hv hvf).1 _ (by omega)).2 h.symm
    · rw [h', p3]
      rcases kind _ hi with h | ⟨h, hvf⟩ | ⟨s, hs, h⟩
      · rw [p1 _ h]
        obtain ⟨h2, h3⟩ := E.hs i j s' hij h hs' h'
        have := hb s' hs' _ h h2
        rw [h3] at this
        exact fun ha => by
          rw [← Bool.not_eq_true, testBit_cone] at this
          exact this ⟨h, ha.symm⟩
      · exact absurd h' (E.hv i j s' hij h hs')
      · rw [h, p3]
        exact hind _ (hus s hs) _ (hus s' hs')
  refine ⟨fun i => pos (ps.getD i 0), fun i hi j hj h => ?_, fun i j hij => ?_, fun i hi => ?_⟩
  · by_contra hij
    rcases lt_or_gt_of_ne (hne i hi j hj hij) with h1 | h1
    exacts [inj' _ (hmem i hi) _ (hmem j hj) h1 h, inj' _ (hmem j hj) _ (hmem i hi) h1 h.symm]
  · rcases lt_or_gt_of_ne (hne i hij.1 j hij.2.1 hij.2.2.1) with h1 | h1
    exacts [adj' i j hij h1, fun h => adj' j i (hsym i j hij) h1 h.symm]
  · rcases kind _ (hmem i hi) with h | ⟨-, h⟩ | ⟨s, hs, h⟩
    · exact Or.inl ⟨_, h, p1 _ h⟩
    · exact Or.inr (Or.inr h)
    · refine Or.inr (Or.inl ?_)
      change pos (ps.getD i 0) ∈ us
      rw [h, p3]; exact hus s hs

def Fact (m : ℕ) (κ : Fin 21 → ℕ) : Finset (Fin 21) → List Slot → Prop
  | _, [] => False
  | R, s :: r => ∀ u ∈ R, Bad m s.1 s.2.1 (κ u) → Fact m κ (R.erase u) r

lemma Fact.perm {m : ℕ} {κ : Fin 21 → ℕ} {t t' : List Slot} (p : t.Perm t') :
    ∀ {R : Finset (Fin 21)}, Fact m κ R t → Fact m κ R t' := by
  induction p with
  | nil => exact fun h => h
  | cons s _ ih => exact fun h u hu hb => ih (h u hu hb)
  | swap a b l =>
    intro R h u hu hb w hw hb'
    have := h w (Finset.mem_of_mem_erase hw) hb' u
      (Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hw).symm, hu⟩) hb
    rwa [Finset.erase_right_comm]
  | trans _ _ ih1 ih2 => exact fun h => ih2 (ih1 h)

lemma fact_of {m : ℕ} {κ : Fin 21 → ℕ} (t : List Slot) : ∀ (R : Finset (Fin 21)),
    (∀ us : List (Fin 21), us.Nodup → (∀ u ∈ us, u ∈ R) →
      List.Forall₂ (fun u s => Bad m s.1 s.2.1 (κ u)) us t → False) → Fact m κ R t := by
  induction t with
  | nil => exact fun R h => h [] (by simp) (by simp) List.Forall₂.nil
  | cons s r ih =>
    intro R h u hu hb
    refine ih _ fun us h1 h2 h3 => h (u :: us)
      (List.nodup_cons.mpr ⟨fun hc => by simpa using h2 u hc, h1⟩) ?_ (List.Forall₂.cons hb h3)
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    exacts [hu, Finset.mem_of_mem_erase (h2 w hw)]

lemma forall₂_getD {m : ℕ} {κ : Fin 21 → ℕ} {v : Fin 21} {us : List (Fin 21)} {t : List Slot}
    (h : List.Forall₂ (fun u s => Bad m s.1 s.2.1 (κ u)) us t) :
    ∀ s < t.length, Bad m (t.getD s (0, 0, 0)).1 (t.getD s (0, 0, 0)).2.1 (κ (us.getD s v)) := by
  induction h with
  | nil => intro s hs; simp at hs
  | cons h1 _ ih =>
    intro s hs
    cases s with
    | zero => simpa using h1
    | succ s => simpa using ih s (by simpa using hs)

def SwR (a b S S' : ℕ) : Prop := ∀ i, S'.testBit i = S.testBit (Equiv.swap a b i)

lemma SwR.symm {a b S S' : ℕ} (h : SwR a b S S') : SwR a b S' S := fun i => by
  rw [h, Equiv.swap_apply_self]

lemma testBit_add_pow {x a : ℕ} (h : x.testBit a = false) (j : ℕ) :
    (x + 2 ^ a).testBit j = (x.testBit j || decide (a = j)) := by
  have hr : x % 2 ^ (a + 1) < 2 ^ a := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    rw [Nat.testBit_mod_two_pow]
    rcases Nat.lt_or_ge i (a + 1) with h1 | h1
    · have : i = a := by omega
      subst this; simp [h]
    · simp [Nat.not_lt.mpr h1]
  have hx := (Nat.div_add_mod x (2 ^ (a + 1))).symm
  generalize x % 2 ^ (a + 1) = r at hr hx
  generalize x / 2 ^ (a + 1) = q at hx
  subst hx
  have hr' : r < 2 ^ (a + 1) := hr.trans (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have hr2 : r + 2 ^ a < 2 ^ (a + 1) := by rw [pow_succ]; omega
  rw [add_assoc, Nat.testBit_two_pow_mul_add _ hr2, Nat.testBit_two_pow_mul_add _ hr',
    ← Nat.or_two_pow_eq_add_of_lt hr, Nat.testBit_or, Nat.testBit_two_pow]
  split_ifs with h1
  · rfl
  · have : a ≠ j := by omega
    simp [this]

lemma swR_add {a b S : ℕ} (hab : a < b) (ha : S.testBit a = true) (hb : S.testBit b = false) :
    SwR a b S (S + (2 ^ b - 2 ^ a)) := by
  have hp : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by norm_num) hab
  have hS : 2 ^ a ≤ S := Nat.ge_two_pow_of_testBit ha
  obtain ⟨R, rfl⟩ : ∃ R, S = R + 2 ^ a := ⟨S - 2 ^ a, by omega⟩
  have hRa : R.testBit a = false := by
    have := Nat.testBit_two_pow_add_eq R a
    rw [add_comm, ha] at this
    simpa using this.symm
  have hbits := testBit_add_pow hRa
  have hRb : R.testBit b = false := by
    have := hbits b
    rw [hb] at this
    simpa using (Bool.or_eq_false_iff.mp this.symm).1
  intro i
  rw [show R + 2 ^ a + (2 ^ b - 2 ^ a) = R + 2 ^ b by omega, testBit_add_pow hRb, hbits]
  by_cases h1 : i = a
  · subst h1; rw [Equiv.swap_apply_left, hRa, hRb]; simp [hab.ne, hab.ne']
  · by_cases h2 : i = b
    · subst h2; rw [Equiv.swap_apply_right, hRa, hRb]; simp
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; simp [Ne.symm h1, Ne.symm h2]

structure TwW (g : List ℕ) (m : ℕ) (t : Tw) : Prop where
  ab : t.1 < t.2.1
  bm : t.2.1 < m
  row : nth g t.1 = nth g t.2.1
  P : t.2.2.1 = prod 0 (Nat.lor (Nat.pow 2 t.1) (Nat.pow 2 t.2.1)) (Nat.pow 2 t.1) m
  Q : t.2.2.2.1 = prod 0 (Nat.lor (Nat.pow 2 t.1) (Nat.pow 2 t.2.1)) (Nat.pow 2 t.2.1) m
  d : t.2.2.2.2 = 2 ^ t.2.1 - 2 ^ t.1

lemma testBit_P {a b m S : ℕ} (hab : a < b) (hb : b < m) :
    ((prod 0 (Nat.lor (Nat.pow 2 a) (Nat.pow 2 b)) (Nat.pow 2 a) m).testBit (S + 64) = true ↔
      S < 2 ^ m ∧ S.testBit a = true ∧ S.testBit b = false) ∧
    ((prod 0 (Nat.lor (Nat.pow 2 a) (Nat.pow 2 b)) (Nat.pow 2 b) m).testBit (S + 64) = true ↔
      S < 2 ^ m ∧ S.testBit a = false ∧ S.testBit b = true) := by
  have key : ∀ y, Bad m (Nat.lor (Nat.pow 2 a) (Nat.pow 2 b)) y S ↔
      S.testBit a = y.testBit a ∧ S.testBit b = y.testBit b := by
    intro y
    constructor
    · intro h
      exact ⟨h a (hab.trans hb) (by rw [testBit_lor, testBit_pow2]; simp),
        h b hb (by rw [testBit_lor, testBit_pow2, testBit_pow2]; simp)⟩
    · rintro ⟨h1, h2⟩ i _ hi
      rw [testBit_lor, testBit_pow2, testBit_pow2] at hi
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hi
      rcases hi with rfl | rfl
      exacts [h1, h2]
  constructor
  · rw [testBit_prod, key, testBit_pow2, testBit_pow2]; simp [hab.ne]
  · rw [testBit_prod, key, testBit_pow2, testBit_pow2]; simp [hab.ne']

lemma prod_low {k y m i : ℕ} (hi : i < 64) : (prod 0 k y m).testBit i = false := by
  rw [prod_eq, testBit_lor, testBit_shl, show Nat.mod 0 E64 = 0 from rfl]
  simp [Nat.not_le.mpr hi]

lemma swp_iff {g : List ℕ} {m : ℕ} {t : Tw} (h : TwW g m t) {K S' : ℕ} (hS' : S' < 2 ^ m) :
    ((swp t K).testBit (S' + 64) = true → K.testBit (S' + 64) = true ∨
      ∃ S < 2 ^ m, SwR t.1 t.2.1 S S' ∧ K.testBit (S + 64) = true) ∧
    (∀ S < 2 ^ m, SwR t.1 t.2.1 S S' → K.testBit (S + 64) = true →
      (swp t K).testBit (S' + 64) = true) := by
  obtain ⟨a, b, P, Q, d⟩ := t
  obtain ⟨hab, hbm, -, eP, eQ, eD⟩ := h
  dsimp only at hab hbm eP eQ eD ⊢
  have hp : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by norm_num) hab
  have hPl : ∀ i < 64, P.testBit i = false := fun i hi => by rw [eP]; exact prod_low hi
  have hP : ∀ S, P.testBit (S + 64) = true ↔ S < 2 ^ m ∧ S.testBit a = true ∧ S.testBit b = false :=
    fun S => by rw [eP]; exact (testBit_P hab hbm).1
  have hQ : ∀ S, Q.testBit (S + 64) = true ↔ S < 2 ^ m ∧ S.testBit a = false ∧ S.testBit b = true :=
    fun S => by rw [eQ]; exact (testBit_P hab hbm).2
  have e : (swp (a, b, P, Q, d) K).testBit (S' + 64) = true ↔
      K.testBit (S' + 64) = true ∨ (2 ^ b - 2 ^ a ≤ S' ∧ K.testBit (S' - (2 ^ b - 2 ^ a) + 64) = true ∧
        (S' - (2 ^ b - 2 ^ a)).testBit a = true ∧ (S' - (2 ^ b - 2 ^ a)).testBit b = false) ∨
      (K.testBit (2 ^ b - 2 ^ a + S' + 64) = true ∧ 2 ^ b - 2 ^ a + S' < 2 ^ m ∧
        (2 ^ b - 2 ^ a + S').testBit a = false ∧ (2 ^ b - 2 ^ a + S').testBit b = true) := by
    simp only [swp]
    rw [testBit_lor, testBit_lor, testBit_shl, testBit_shr, testBit_land, testBit_land, Bool.or_eq_true,
      Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, eD,
      ← add_assoc, hQ]
    by_cases hd : 2 ^ b - 2 ^ a ≤ S'
    · rw [show S' + 64 - (2 ^ b - 2 ^ a) = S' - (2 ^ b - 2 ^ a) + 64 by omega, hP]
      have h4 : S' - (2 ^ b - 2 ^ a) < 2 ^ m := by omega
      have h5 : 2 ^ b - 2 ^ a ≤ S' + 64 := by omega
      tauto
    · have h6 : ¬ (2 ^ b - 2 ^ a ≤ S' + 64 ∧ K.testBit (S' + 64 - (2 ^ b - 2 ^ a)) = true ∧
          P.testBit (S' + 64 - (2 ^ b - 2 ^ a)) = true) := by
        rintro ⟨h7, -, h8⟩
        rw [hPl _ (by omega)] at h8
        exact absurd h8 (by simp)
      tauto
  constructor
  · intro h
    rcases e.mp h with h | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · exact Or.inl h
    · refine Or.inr ⟨S' - (2 ^ b - 2 ^ a), by omega, ?_, h2⟩
      have := swR_add hab h3 h4
      rwa [Nat.sub_add_cancel h1] at this
    · refine Or.inr ⟨2 ^ b - 2 ^ a + S', h2, ?_, h1⟩
      have hge : 2 ^ b ≤ 2 ^ b - 2 ^ a + S' := Nat.ge_two_pow_of_testBit h4
      have hSa : S'.testBit a = true ∧ S'.testBit b = false := by
        obtain ⟨R, hR⟩ : ∃ R, 2 ^ b - 2 ^ a + S' = R + 2 ^ b := ⟨2 ^ b - 2 ^ a + S' - 2 ^ b, by omega⟩
        have hRb : R.testBit b = false := by
          have := Nat.testBit_two_pow_add_eq R b
          rw [add_comm, ← hR, h4] at this
          simpa using this.symm
        have hbits := testBit_add_pow hRb
        rw [← hR] at hbits
        have hRa : R.testBit a = false := by
          have := hbits a
          rw [h3] at this
          simpa using (Bool.or_eq_false_iff.mp this.symm).1
        have hS : S' = R + 2 ^ a := by omega
        rw [hS, testBit_add_pow hRa, testBit_add_pow hRa, hRa, hRb]
        simp [hab.ne]
      have := (swR_add hab hSa.1 hSa.2).symm
      rwa [add_comm S'] at this
  · intro S hS hsw hK
    rw [e]
    have hSa : S'.testBit a = S.testBit b := by rw [hsw, Equiv.swap_apply_left]
    have hSb : S'.testBit b = S.testBit a := by rw [hsw, Equiv.swap_apply_right]
    have uniq : ∀ T, SwR a b S T → T = S' := fun T hT => Nat.eq_of_testBit_eq fun i => by rw [hT, hsw]
    cases h1 : S.testBit a <;> cases h2 : S.testBit b
    · left
      have : S = S' := Nat.eq_of_testBit_eq fun i => by
        rw [hsw]
        by_cases h3 : i = a
        · subst h3; rw [Equiv.swap_apply_left, h1, h2]
        · by_cases h4 : i = b
          · subst h4; rw [Equiv.swap_apply_right, h1, h2]
          · rw [Equiv.swap_apply_of_ne_of_ne h3 h4]
      rwa [← this]
    · right; right
      have h3 : S = S' + (2 ^ b - 2 ^ a) :=
        Nat.eq_of_testBit_eq fun i => by
          rw [swR_add hab (hSa.trans h2) (hSb.trans h1), hsw, Equiv.swap_apply_self]
      rw [show 2 ^ b - 2 ^ a + S' = S by omega]
      exact ⟨hK, hS, h1, h2⟩
    · right; left
      have h3 := uniq _ (swR_add hab h1 h2)
      have h4 : S' - (2 ^ b - 2 ^ a) = S := by omega
      rw [h4]
      exact ⟨by omega, hK, h1, h2⟩
    · left
      have : S = S' := Nat.eq_of_testBit_eq fun i => by
        rw [hsw]
        by_cases h3 : i = a
        · subst h3; rw [Equiv.swap_apply_left, h1, h2]
        · by_cases h4 : i = b
          · subst h4; rw [Equiv.swap_apply_right, h1, h2]
          · rw [Equiv.swap_apply_of_ne_of_ne h3 h4]
      rwa [← this]

lemma clos_cons (t : Tw) (tw : List Tw) (K : ℕ) : clos (t :: tw) K = clos tw (swp t K) := by
  rw [show clos (t :: tw) K = force (swp t K) (clos tw) from rfl, force_eq]

lemma clos_sound {g : List ℕ} {m : ℕ} {B : ℕ → Prop} (tw : List Tw) (hW : ∀ t ∈ tw, TwW g m t)
    (hB : ∀ t ∈ tw, ∀ S S', S < 2 ^ m → S' < 2 ^ m → SwR t.1 t.2.1 S S' → B S → B S') :
    ∀ K, (∀ S < 2 ^ m, K.testBit (S + 64) = true → B S) →
      ∀ S < 2 ^ m, (clos tw K).testBit (S + 64) = true → B S := by
  induction tw with
  | nil => exact fun K h => h
  | cons t tw ih =>
    intro K h S hS hc
    rw [clos_cons] at hc
    refine ih (fun t ht => hW t (List.mem_cons_of_mem _ ht)) (fun t ht => hB t (List.mem_cons_of_mem _ ht))
      _ (fun T hT hK => ?_) S hS hc
    rcases (swp_iff (hW t List.mem_cons_self) hT).1 hK with h1 | ⟨U, hU, h1, h2⟩
    exacts [h T hT h1, hB t List.mem_cons_self U T hU hT h1 (h U hU h2)]

lemma clos_mono {tw : List Tw} : ∀ {K S : ℕ}, K.testBit S = true → (clos tw K).testBit S = true := by
  induction tw with
  | nil => exact fun h => h
  | cons t tw ih =>
    intro K S h
    rw [clos_cons]
    exact ih (by rw [swp, testBit_lor, h, Bool.true_or])

lemma clos_complete {g : List ℕ} {m : ℕ} (tw : List Tw) (hW : ∀ t ∈ tw, TwW g m t) : ∀ (K S S' : ℕ),
    S < 2 ^ m → S' < 2 ^ m → (∃ t ∈ tw, SwR t.1 t.2.1 S S') → K.testBit (S + 64) = true →
    (clos tw K).testBit (S' + 64) = true := by
  induction tw with
  | nil => rintro K S S' _ _ ⟨t, h, -⟩; simp at h
  | cons t tw ih =>
    rintro K S S' hS hS' ⟨t', ht', hs⟩ hK
    rw [clos_cons]
    rcases List.mem_cons.mp ht' with rfl | ht'
    · exact clos_mono ((swp_iff (hW _ List.mem_cons_self) hS').2 S hS hs hK)
    · exact ih (fun t ht => hW t (List.mem_cons_of_mem _ ht)) _ S S' hS hS' ⟨t', ht', hs⟩
        (by rw [swp, testBit_lor, hK, Bool.true_or])

lemma twins_sound {g : List ℕ} {m : ℕ} {K : List Tw → Bool} (n : ℕ) (hn : n ≤ m) : ∀ acc,
    (∀ t ∈ acc, TwW g m t) → twins g m n acc K = true → ∃ tw, K tw = true ∧ ∀ t ∈ tw, TwW g m t := by
  have key : ∀ (b : ℕ), b < m → ∀ (a : ℕ), a ≤ b → ∀ (acc : List Tw) (K : List Tw → Bool),
      (∀ t ∈ acc, TwW g m t) → twOf g m b a acc K = true → ∃ tw, K tw = true ∧ ∀ t ∈ tw, TwW g m t := by
    intro b hb a
    induction a with
    | zero => exact fun _ acc K h h1 => ⟨acc, h1, h⟩
    | succ a ih =>
      intro ha acc K h h1
      have e : twOf g m b (a + 1) acc K = Bool.rec (twOf g m b a acc K)
        (force (Nat.lor (Nat.pow 2 a) (Nat.pow 2 b)) fun ab =>
         force (prod 0 ab (Nat.pow 2 a) m) fun P => force (prod 0 ab (Nat.pow 2 b) m) fun Q =>
         force (Nat.sub (Nat.pow 2 b) (Nat.pow 2 a)) fun d => force a fun a' => force b fun b' =>
          twOf g m b a ((a', b', P, Q, d) :: acc) K)
        (Nat.beq (nth g a) (nth g b)) := rfl
      rw [e, brec_eq] at h1
      simp only [force_eq] at h1
      split_ifs at h1 with h2
      · refine ih (by omega) _ K (fun t ht => ?_) h1
        rcases List.mem_cons.mp ht with rfl | ht
        exacts [⟨by show a < b; omega, hb, Nat.eq_of_beq_eq_true h2, rfl, rfl, rfl⟩, h t ht]
      · exact ih (by omega) _ K h h1
  induction n generalizing K with
  | zero => exact fun acc h h1 => ⟨acc, h1, h⟩
  | succ n ih =>
    intro acc h h1
    obtain ⟨tw, h2, h3⟩ := key n (by omega) n le_rfl acc (fun acc' => twins g m n acc' K) h h1
    exact ih (by omega) tw h3 h2

def Mem (B S : ℕ) : Prop := B.testBit (S + 64) = true

def FactW (κ : Fin 21 → ℕ) : Finset (Fin 21) → List WS → Prop
  | _, [] => False
  | R, s :: r => ∀ u ∈ R, Mem s.2 (κ u) → FactW κ (R.erase u) r

lemma FactW.perm {κ : Fin 21 → ℕ} {t t' : List WS} (p : t.Perm t') :
    ∀ {R : Finset (Fin 21)}, FactW κ R t → FactW κ R t' := by
  induction p with
  | nil => exact fun h => h
  | cons s _ ih => exact fun h u hu hb => ih (h u hu hb)
  | swap a b l =>
    intro R h u hu hb w hw hb'
    have := h w (Finset.mem_of_mem_erase hw) hb' u
      (Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hw).symm, hu⟩) hb
    rwa [Finset.erase_right_comm]
  | trans _ _ ih1 ih2 => exact fun h => ih2 (ih1 h)

def WF (m : ℕ) (t : List WS) : Prop :=
  ∀ s ∈ t, (∀ S < 2 ^ m, Nat.land (zof S) s.1 = 0 → Mem s.2 S) ∧ ∀ i, s.1.testBit (i + 64) = false

noncomputable def cv (s : Slot) : WS :=
  (Nat.mod (Nat.lor (Nat.xor s.1 (Nat.land s.1 s.2.1)) (Nat.shiftLeft s.2.1 20)) E64, s.2.2)

lemma toW_eq {α : Type} (t : List Slot) : ∀ K : List WS → α, toW t K = K (t.map cv) := by
  induction t with
  | nil => exact fun K => rfl
  | cons s t ih =>
    intro K
    change force _ (fun w => force s.2.2 fun B => toW t fun l => K ((w, B) :: l)) = _
    rw [force_eq, force_eq, ih]; rfl

lemma toWs_eq {α : Type} (ts : List (List Slot)) : ∀ acc (K : List (List WS) → α),
    toWs ts acc K = K ((ts.map fun t => t.map cv).reverse ++ acc) := by
  induction ts with
  | nil => exact fun acc K => rfl
  | cons t ts ih =>
    intro acc K
    change toW t (fun l => toWs ts (l :: acc) K) = _
    rw [toW_eq, ih]; simp

lemma cv_fact {m : ℕ} {κ : Fin 21 → ℕ} {t : List Slot} : ∀ {R : Finset (Fin 21)},
    (∀ x ∈ t, ∃ s, x.2.2 = prod s x.1 x.2.1 m) → Fact m κ R t → FactW κ R (t.map cv) := by
  induction t with
  | nil => exact fun _ h => h
  | cons s r ih =>
    intro R hw h u hu hb
    refine ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)) (h u hu ?_)
    obtain ⟨tg, e⟩ := hw s List.mem_cons_self
    change s.2.2.testBit (κ u + 64) = true at hb
    rw [e, testBit_prod] at hb
    exact hb.2

lemma testBit_zof (S i : ℕ) (hi : i < 20) :
    (zof S).testBit i = S.testBit i ∧ ((zof S).testBit (20 + i) = false → S.testBit i = true) := by
  rw [zof, testBit_lor, testBit_lor, testBit_shl, testBit_shl, testBit_xor', testBit_xor',
    show (1048575 : ℕ) = 2 ^ 20 - 1 by norm_num, Nat.testBit_two_pow_sub_one,
    Nat.testBit_two_pow_sub_one]
  have h1 : ¬ 20 ≤ i := by omega
  have h2 : 20 + i - 20 = i := by omega
  simp only [h1, h2, hi, decide_false, Bool.false_and, Bool.or_false, true_and, decide_true]
  cases S.testBit i <;> simp

lemma cv_wf {m : ℕ} (hm : m ≤ 20) {t : List Slot} (hw : ∀ x ∈ t, ∃ s, x.2.2 = prod s x.1 x.2.1 m) :
    WF m (t.map cv) := by
  intro x hx
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
  obtain ⟨tg, e⟩ := hw s hs
  refine ⟨fun S hS h => ?_, fun i => testBit_low _ _⟩
  change s.2.2.testBit (S + 64) = true
  rw [e, testBit_prod]
  refine ⟨hS, fun i hi hk => ?_⟩
  have hw : ∀ j < 64, (cv s).1.testBit j = (Nat.lor (Nat.xor s.1 (Nat.land s.1 s.2.1))
      (Nat.shiftLeft s.2.1 20)).testBit j := by
    intro j hj
    rw [cv, show ∀ a, Nat.mod a E64 = a % 2 ^ 64 from fun _ => rfl, Nat.testBit_mod_two_pow]
    simp [hj]
  have hz : ∀ j, (zof S).testBit j = true → (cv s).1.testBit j = true → False := by
    intro j h1 h2
    have h3 : (Nat.land (zof S) (cv s).1).testBit j = true := by rw [testBit_land, h1, h2]; rfl
    rw [h, Nat.zero_testBit] at h3
    exact absurd h3 (by simp)
  obtain ⟨z1, z2⟩ := testBit_zof S i (by omega)
  cases hy : s.2.1.testBit i
  · by_contra hc
    refine hz i (by rw [z1]; simpa using hc) ?_
    rw [hw i (by omega), testBit_lor, testBit_xor', testBit_land, hk, hy]; rfl
  · refine z2 ?_
    by_contra hc
    refine hz (20 + i) (by simpa using hc) ?_
    rw [hw _ (by omega), testBit_lor, testBit_shl, show 20 + i - 20 = i by omega, hy]
    simp

structure Ctx (G : SimpleGraph (Fin 21)) (v : Fin 21) (d : ℕ) : Prop where
  tri : Tri G
  mtf : ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z
  max : ∀ x, G.degree x ≤ 7
  min : ∀ x, d ≤ G.degree x
  noemb : ¬ ∃ h : ℕ → Fin 21, (∀ i < 11, ∀ j < 11, h i = h j → i = j) ∧
    ∀ i j, NA TR 11 i j → ¬ G.Adj (h i) (h j)
  noind : ¬ ∃ h : ℕ → Fin 21, (∀ i < 8, ∀ j < 8, h i = h j → i = j) ∧
    ∀ i j, NA R8 8 i j → ¬ G.Adj (h i) (h j)

structure Cfg (G : SimpleGraph (Fin 21)) (v : Fin 21) (m : ℕ) (g : List ℕ) (f : ℕ → Fin 21) : Prop
    extends Base G m g f where
  ne : ∀ i < m, f i ≠ v
  nv : ∀ i < m, ¬ G.Adj v (f i)
  surj : ∀ x, x ≠ v → ¬ G.Adj v x → ∃ i < m, f i = x

structure Sel (G : SimpleGraph (Fin 21)) (v : Fin 21) (m : ℕ) (g : List ℕ) (f : ℕ → Fin 21)
    (us : List (Fin 21)) (C : List ℕ) : Prop where
  cfg : Cfg G v m g f
  nodup : us.Nodup
  adj : ∀ u ∈ us, G.Adj v u
  cones : us.map (cone G m f) = C

section
variable {G : SimpleGraph (Fin 21)} {v : Fin 21} {m : ℕ} {g : List ℕ}

noncomputable def rest (G : SimpleGraph (Fin 21)) (v : Fin 21) (us : List (Fin 21)) : Finset (Fin 21) :=
  G.neighborFinset v \ us.toFinset

lemma mem_rest {us : List (Fin 21)} {u : Fin 21} : u ∈ rest G v us ↔ G.Adj v u ∧ u ∉ us := by
  simp [rest]

lemma rest_cons {us : List (Fin 21)} {u : Fin 21} : rest G v (u :: us) = (rest G v us).erase u := by
  ext w; simp only [mem_rest, Finset.mem_erase, List.mem_cons]; tauto

variable (G v m g) in
def VT (C : List ℕ) (t : List WS) : Prop :=
  ∀ f us, Sel G v m g f us C → FactW (cone G m f) (rest G v us) t

variable (G v m g) in
def KO (C : List ℕ) (K : ℕ) : Prop :=
  ∀ f us, Sel G v m g f us C → ∀ u ∈ rest G v us, ¬ Mem K (cone G m f u)

variable (G v m g) in
def FO (C : List ℕ) (ts : List (List WS)) : Prop := ∀ t ∈ ts, VT G v m g C t ∧ WF m t

lemma mem_lor {A B S : ℕ} : Mem (Nat.lor A B) S ↔ Mem A S ∨ Mem B S := by
  rw [Mem, testBit_lor, Bool.or_eq_true]; rfl

lemma mem_minus {A B S : ℕ} : Mem (minus A B) S ↔ Mem A S ∧ ¬ Mem B S := by
  rw [Mem, testBit_minus, Bool.and_eq_true, Mem, Mem]; simp

lemma mem_land {A B S : ℕ} : Mem (Nat.land A B) S ↔ Mem A S ∧ Mem B S := by
  rw [Mem, testBit_land, Bool.and_eq_true]; rfl

lemma mem_tag {A t S : ℕ} : Mem (Nat.xor A (Nat.mod t E64)) S ↔ Mem A S := by
  rw [Mem, testBit_tag]; rfl

lemma KO.lor {C : List ℕ} {K K' : ℕ} (h : KO G v m g C K) (h' : KO G v m g C K') :
    KO G v m g C (Nat.lor K K') := fun f us hs u hu hm =>
  (mem_lor.mp hm).elim (h f us hs u hu) (h' f us hs u hu)

def Below (G : SimpleGraph (Fin 21)) (v : Fin 21) (m : ℕ) (g : List ℕ) (U C : List ℕ) : Prop :=
  ∀ f us, Sel G v m g f us C → ∃ us', Sel G v m g f us' U ∧ rest G v us ⊆ rest G v us'

lemma KO.below {U C : List ℕ} {K : ℕ} (h : KO G v m g U K) (hb : Below G v m g U C) : KO G v m g C K := by
  intro f us hs u hu
  obtain ⟨us', h1, h2⟩ := hb f us hs
  exact h f us' h1 u (h2 hu)

lemma sel_perm {f : ℕ → Fin 21} {us : List (Fin 21)} {C C' : List ℕ} (h : Sel G v m g f us C)
    (p : C.Perm C') : ∃ us', Sel G v m g f us' C' ∧ rest G v us' = rest G v us := by
  have key : ∀ {C C' : List ℕ}, C.Perm C' → ∀ us : List (Fin 21), us.map (cone G m f) = C →
      ∃ us' : List (Fin 21), us'.Perm us ∧ us'.map (cone G m f) = C' := by
    intro C C' p
    induction p with
    | nil => exact fun us h => ⟨us, List.Perm.refl _, h⟩
    | cons S _ ih =>
      intro us h
      cases us with
      | nil => simp at h
      | cons u us =>
        simp only [List.map_cons, List.cons.injEq] at h
        obtain ⟨us', h1, h2⟩ := ih us h.2
        exact ⟨u :: us', h1.cons u, by rw [List.map_cons, h.1, h2]⟩
    | swap a b l =>
      intro us h
      match us, h with
      | u :: w :: us, h =>
        simp only [List.map_cons, List.cons.injEq] at h
        exact ⟨w :: u :: us, List.Perm.swap _ _ _, by simp [h.1, h.2.1, h.2.2]⟩
    | trans _ _ ih1 ih2 =>
      intro us h
      obtain ⟨us1, h1, h2⟩ := ih1 us h
      obtain ⟨us2, h3, h4⟩ := ih2 us1 h2
      exact ⟨us2, h3.trans h1, h4⟩
  obtain ⟨us', h1, h2⟩ := key p us h.cones
  refine ⟨us', ⟨h.cfg, h1.nodup_iff.mpr h.nodup, fun u hu => h.adj u (h1.mem_iff.mp hu), h2⟩, ?_⟩
  ext w; simp only [mem_rest, h1.mem_iff]

lemma below_of_subperm {U C : List ℕ} (h : U.Subperm C) : Below G v m g U C := by
  have hV : C.Perm (C.diff U ++ U) :=
    ((List.subperm_append_diff_self_of_count_le fun x _ => h.count_le x).symm).trans List.perm_append_comm
  generalize C.diff U = V at hV
  intro f us hs
  obtain ⟨ws, h1, h2⟩ := sel_perm hs hV
  rw [← h2]
  clear hs h2 hV h
  induction V generalizing ws with
  | nil => exact ⟨ws, h1, subset_rfl⟩
  | cons S V ih =>
    obtain ⟨a, b, c, e⟩ := h1
    cases ws with
    | nil => simp at e
    | cons u ws =>
      simp only [List.cons_append, List.map_cons, List.cons.injEq] at e
      obtain ⟨us', h3, h4⟩ := ih ws ⟨a, (List.nodup_cons.mp b).2, fun w hw => c w (List.mem_cons_of_mem _ hw), e.2⟩
      refine ⟨us', h3, fun w hw => h4 ?_⟩
      rw [rest_cons] at hw
      exact Finset.mem_of_mem_erase hw

lemma sel_cons {C : List ℕ} {S : ℕ} {f : ℕ → Fin 21} {us : List (Fin 21)}
    (h : Sel G v m g f us (S :: C)) : ∃ us' u, Sel G v m g f us' C ∧ u ∈ rest G v us' ∧
      cone G m f u = S ∧ rest G v us = (rest G v us').erase u := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases us with
  | nil => simp at h4
  | cons u us =>
    simp only [List.map_cons, List.cons.injEq] at h4
    rw [List.nodup_cons] at h2
    exact ⟨us, u, ⟨h1, h2.2, fun w hw => h3 w (List.mem_cons_of_mem _ hw), h4.2⟩,
      mem_rest.mpr ⟨h3 u List.mem_cons_self, h2.1⟩, h4.1, rest_cons⟩

lemma VT.res {C : List ℕ} {S : ℕ} {s : WS} {pre r : List WS} (h : VT G v m g C (pre ++ s :: r))
    (hw : WF m (pre ++ s :: r)) (hS : Nat.land (zof S) s.1 = 0) : VT G v m g (S :: C) (pre ++ r) := by
  intro f us hs
  obtain ⟨us', u, h1, h2, h3, h4⟩ := sel_cons hs
  rw [h4]
  refine (h f us' h1).perm List.perm_middle u h2 ?_
  exact (hw s (by simp)).1 _ (cone_lt G m f u) (by rw [h3]; exact hS)

lemma rapp_eq {α : Type} (pre : List WS) : ∀ r (K : List WS → α), rapp pre r K = K (pre.reverse ++ r) := by
  induction pre with
  | nil => exact fun r K => rfl
  | cons s pre ih =>
    intro r K
    change rapp pre (s :: r) K = _
    rw [ih]; simp

def StepOK (G : SimpleGraph (Fin 21)) (v : Fin 21) (m : ℕ) (g : List ℕ) (C : List ℕ) (F : Stp Bool) : Prop :=
  ∀ k acc K, F k acc K = true → ∃ k' acc', K k' acc' = true ∧
    (∀ Ct, Below G v m g C Ct → KO G v m g Ct k → KO G v m g Ct k') ∧ (FO G v m g C acc → FO G v m g C acc')

lemma resW_ok {C : List ℕ} {S : ℕ} (t : List WS) : ∀ pre, VT G v m g C (pre.reverse ++ t) →
    WF m (pre.reverse ++ t) → StepOK G v m g (S :: C) (resW (zof S) t pre) := by
  induction t with
  | nil => exact fun pre _ _ k acc K h => ⟨k, acc, h, fun _ _ h => h, id⟩
  | cons s r ih =>
    intro pre hv hw k acc K h
    have e : pre.reverse ++ s :: r = (s :: pre).reverse ++ r := by simp
    have ih := ih (s :: pre) (e ▸ hv) (e ▸ hw)
    rw [show resW (zof S) (s :: r) pre k acc K = (Nat.rec (hitW s r (resW (zof S) r))
      (fun _ _ pre => resW (zof S) r (s :: pre)) (Nat.land (zof S) s.1) : List WS → Stp Bool) pre k acc K
      from rfl] at h
    cases hz : Nat.land (zof S) s.1 with
    | succ n => rw [hz] at h; exact ih k acc K h
    | zero =>
      rw [hz] at h
      change hitW s r (resW (zof S) r) pre k acc K = true at h
      rw [hitW, rapp_eq] at h
      have hv' := hv.res hw hz
      have hw' : WF m (pre.reverse ++ r) := fun x hx => hw x (by
        simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto)
      generalize pre.reverse ++ r = l at hv' hw' h
      match l, hv', hw', h with
      | [], _, _, h => exact ih k acc K h
      | [x], hv', hw', h =>
        change force _ (fun k' => resW (zof S) r (s :: pre) k' acc K) = true at h
        rw [force_eq] at h
        obtain ⟨k', acc', h1, h2, h3⟩ := ih _ acc K h
        refine ⟨k', acc', h1, fun Ct hb hk => h2 Ct hb fun f us hs u hu hm => ?_, h3⟩
        have hx : Mem (Nat.lor k x.2) (cone G m f u) := by
          rw [Mem, testBit_xor', (hw' x (by simp)).2, Bool.xor_false] at hm
          exact hm
        have hv'' : KO G v m g (S :: C) x.2 := fun f us hs u hu => hv' f us hs u hu
        exact (mem_lor.mp hx).elim (hk f us hs u hu) (hv''.below hb f us hs u hu)
      | x :: y :: l, hv', hw', h =>
        obtain ⟨k', acc', h1, h2, h3⟩ := ih k ((x :: y :: l) :: acc) K h
        refine ⟨k', acc', h1, h2, fun ha => h3 fun t ht => ?_⟩
        rcases List.mem_cons.mp ht with rfl | ht
        exacts [⟨hv', hw'⟩, ha t ht]

lemma stepW_ok {C : List ℕ} {S : ℕ} (ts : List (List WS)) (h : FO G v m g C ts) :
    StepOK G v m g (S :: C) (stepW (zof S) ts) := by
  induction ts with
  | nil => exact fun k acc K h => ⟨k, acc, h, fun _ _ h => h, id⟩
  | cons t ts ih =>
    intro k acc K hK
    obtain ⟨h1, h2⟩ := h t List.mem_cons_self
    obtain ⟨k1, a1, h3, h4, h5⟩ := resW_ok (S := S) t [] h1 h2 k acc _ hK
    obtain ⟨k2, a2, h6, h7, h8⟩ := ih (fun t ht => h t (List.mem_cons_of_mem _ ht)) k1 a1 K h3
    exact ⟨k2, a2, h6, fun Ct hb h => h7 Ct hb (h4 Ct hb h), h8 ∘ h5⟩

lemma stepB'_cons {α : Type} (Z Zr H : ℕ) (b : ℕ × List (List WS)) (bs : Fs) :
    (stepB' Z Zr H (b :: bs) : Stp α) = Nat.rec (stepB' Z Zr H bs)
      (fun _ _ k acc K => stepW Z b.2 k acc fun k acc => stepB' Z Zr H bs k acc K)
      (Nat.land (Nat.sub H (Nat.land Zr b.1)) H) := rfl

lemma stepB'_ok {C : List ℕ} {S : ℕ} (Zr H : ℕ) (bs : Fs) (h : ∀ b ∈ bs, FO G v m g C b.2) :
    StepOK G v m g (S :: C) (stepB' (zof S) Zr H bs) := by
  induction bs with
  | nil => exact fun k acc K h => ⟨k, acc, h, fun _ _ h => h, id⟩
  | cons b bs ih =>
    intro k acc K hK
    have ih := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    rw [stepB'_cons] at hK
    generalize Nat.land (Nat.sub H (Nat.land Zr b.1)) H = M at hK
    cases M with
    | zero => exact ih k acc K hK
    | succ n =>
      obtain ⟨k1, a1, h3, h4, h5⟩ := stepW_ok (S := S) b.2 (h b List.mem_cons_self) k acc _ hK
      obtain ⟨k2, a2, h6, h7, h8⟩ := ih k1 a1 K h3
      exact ⟨k2, a2, h6, fun Ct hb h => h7 Ct hb (h4 Ct hb h), h8 ∘ h5⟩

lemma stepB_ok {C : List ℕ} {S : ℕ} (bs : Fs) (h : ∀ b ∈ bs, FO G v m g C b.2) :
    StepOK G v m g (S :: C) (stepB (zof S) bs) := by
  have e : ∀ (A B : ℕ), (force A fun Zr => force B fun H => stepB' (zof S) Zr H bs : Stp Bool) =
      stepB' (zof S) A B bs := fun A B => by rw [force_eq, force_eq]
  unfold stepB
  rw [e]
  exact stepB'_ok _ _ bs h

lemma bundle_ok {C : List ℕ} {K : Fs → Bool} (ts : List (List WS)) (h : FO G v m g C ts) :
    ∀ W n cur acc, FO G v m g C cur → (∀ b ∈ acc, FO G v m g C b.2) → bundle ts W n cur acc K = true →
      ∃ bs, K bs = true ∧ ∀ b ∈ bs, FO G v m g C b.2 := by
  induction ts with
  | nil =>
    intro W n cur acc hc ha hK
    refine ⟨(W, cur) :: acc, hK, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    exacts [hc, ha b hb]
  | cons t ts ih =>
    have ih := ih fun t ht => h t (List.mem_cons_of_mem _ ht)
    have ht : FO G v m g C [t] := fun x hx => by
      rw [List.mem_singleton] at hx; subst hx; exact h _ List.mem_cons_self
    intro W n cur acc hc ha hK
    have fold : ∀ (F : ℕ → ℕ → Bool) (l : List WS) (V n : ℕ),
        (List.rec F (fun s _ ih2 V v =>
          force (Nat.land (Nat.add (Nat.shiftLeft V 48) s.1) (Nat.sub (Nat.pow 2 384) 1)) fun V' =>
          force (Nat.succ v) (ih2 V')) l : ℕ → ℕ → Bool) V n = true → ∃ V' n', F V' n' = true := by
      intro F l
      induction l with
      | nil => exact fun V n h => ⟨V, n, h⟩
      | cons s l ihl =>
        intro V n h
        change force _ (fun V' => force _ _) = true at h
        rw [force_eq, force_eq] at h
        exact ihl _ _ h
    obtain ⟨V, n', h1⟩ := fold _ t W n hK
    rw [brec_eq] at h1
    split_ifs at h1
    · obtain ⟨V', n'', h2⟩ := fold _ t _ _ h1
      refine ih V' n'' [t] ((W, cur) :: acc) ht (fun b hb => ?_) h2
      rcases List.mem_cons.mp hb with rfl | hb
      exacts [hc, ha b hb]
    · refine ih V n' (t :: cur) acc (fun x hx => ?_) ha h1
      rcases List.mem_cons.mp hx with rfl | hx
      exacts [h _ List.mem_cons_self, hc x hx]

variable (G v m g) in
def MOK (U : ℕ → ℕ → List ℕ) : Memo → Prop
  | .nil => True
  | .leaf a b k r => KO G v m g (U a b) k ∧ FO G v m g (U a b) r
  | .node l r => MOK U l ∧ MOK U r

lemma look_sound {U : ℕ → ℕ → List ℕ} {a b : ℕ} {K : ℕ → List (List WS) → Bool} {no : Bool} (T : Memo) :
    ∀ x, MOK G v m g U T → look a b T x K no = true →
      no = true ∨ ∃ k r, (KO G v m g (U a b) k ∧ FO G v m g (U a b) r) ∧ K k r = true := by
  induction T with
  | nil => exact fun _ _ h => Or.inl h
  | leaf a' b' k r =>
    intro x hT h
    rw [show look a b (.leaf a' b' k r) x K no = Bool.rec no (Bool.rec no (K k r) (Nat.beq b' b))
      (Nat.beq a' a) from rfl, brec_eq, brec_eq] at h
    split_ifs at h with h1 h2
    · obtain rfl := Nat.eq_of_beq_eq_true h1
      obtain rfl := Nat.eq_of_beq_eq_true h2
      exact Or.inr ⟨k, r, hT, h⟩
    all_goals exact Or.inl h
  | node l r ihl ihr =>
    intro x hT h
    rw [show look a b (.node l r) x K no = force (Nat.div x 2) fun x' =>
      Bool.rec (look a b l x' K no) (look a b r x' K no) (tb x 0) from rfl, force_eq, brec_eq] at h
    split_ifs at h
    exacts [ihr _ hT.2 h, ihl _ hT.1 h]

lemma ins_sound {U : ℕ → ℕ → List ℕ} {a b k : ℕ} {r : List (List WS)}
    (hL : KO G v m g (U a b) k ∧ FO G v m g (U a b) r) (d : ℕ) : ∀ x T (K : Memo → Bool),
    MOK G v m g U T → ins a b k r d x T K = true → ∃ T', MOK G v m g U T' ∧ K T' = true := by
  induction d with
  | zero => exact fun x T K _ h => ⟨.leaf a b k r, hL, h⟩
  | succ d ih =>
    intro x T K hT h
    have e : ins a b k r (d + 1) x T K = force (Nat.div x 2) fun x' => Memo.rec
      (Bool.rec (ins a b k r d x' .nil fun a => K (.node a .nil))
        (ins a b k r d x' .nil fun a => K (.node .nil a)) (tb x 0))
      (fun _ _ _ _ => K T)
      (fun l q _ _ => Bool.rec (ins a b k r d x' l fun a => K (.node a q))
        (ins a b k r d x' q fun a => K (.node l a)) (tb x 0)) T := rfl
    rw [e, force_eq] at h
    cases T with
    | nil =>
      simp only [brec_eq] at h
      split_ifs at h
      · obtain ⟨a, h1, h2⟩ := ih _ .nil _ trivial h
        refine ⟨.node .nil a, ?_, h2⟩
        exact ⟨trivial, h1⟩
      · obtain ⟨a, h1, h2⟩ := ih _ .nil _ trivial h
        refine ⟨.node a .nil, ?_, h2⟩
        exact ⟨h1, trivial⟩
    | leaf a' b' k' r' => exact ⟨.leaf a' b' k' r', hT, h⟩
    | node l q =>
      simp only [brec_eq] at h
      split_ifs at h
      · obtain ⟨a, h1, h2⟩ := ih _ q _ hT.2 h
        refine ⟨.node l a, ?_, h2⟩
        exact ⟨hT.1, h1⟩
      · obtain ⟨a, h1, h2⟩ := ih _ l _ hT.1 h
        refine ⟨.node a q, ?_, h2⟩
        exact ⟨h1, hT.2⟩

lemma KO.zero {C : List ℕ} : KO G v m g C 0 := fun f us _ u _ h => by simp [Mem] at h

lemma fetch_sound {U : ℕ → ℕ → List ℕ} {n a b x : ℕ} {st : Stp Bool} (hs : StepOK G v m g (U a b) st)
    {T : Memo} (hT : MOK G v m g U T) {K : ℕ → List (List WS) → Memo → Bool}
    (h : fetch n a b x st T K = true) : ∃ k r T', (KO G v m g (U a b) k ∧ FO G v m g (U a b) r) ∧
      MOK G v m g U T' ∧ K k r T' = true := by
  rcases look_sound T x hT h with h | ⟨k, r, h1, h2⟩
  · obtain ⟨k, r, h1, h2, h3⟩ := hs 0 [] _ h
    have hL := And.intro (h2 _ (fun f us hs => ⟨us, hs, subset_rfl⟩) KO.zero) (h3 (by intro t ht; simp at ht))
    obtain ⟨T', h4, h5⟩ := ins_sound hL n x T _ hT h1
    exact ⟨k, r, T', hL, h4, h5⟩
  · exact ⟨k, r, T, h1, hT, h2⟩

lemma sub_sound {Ct : List ℕ} (L : List ℕ) : ∀ (U : List ℕ) r k (K : ℕ → Bool), FO G v m g U r →
    (L ++ U).Subperm Ct → KO G v m g Ct k → sub L r k K = true →
      ∃ k', K k' = true ∧ KO G v m g Ct k' := by
  induction L with
  | nil => exact fun U r k K _ _ hk h => ⟨k, h, hk⟩
  | cons o L ih =>
    intro U r k K hr hU hk h
    cases r with
    | nil => exact ⟨k, h, hk⟩
    | cons t ts =>
      have hU' : (L ++ o :: U).Subperm Ct := List.perm_middle.subperm.trans hU
      have hoU : (o :: U).Subperm Ct := ((List.sublist_append_right L (o :: U)).subperm).trans hU'
      obtain ⟨k1, h1, h2⟩ := ih U (t :: ts) k
        (fun k => force (zof o) fun Z => stepW Z (t :: ts) k [] fun k' r' => sub L r' k' K) hr
        (((List.sublist_cons_self o (L ++ U)).subperm).trans hU) hk h
      rw [force_eq] at h1
      obtain ⟨k2, r2, h3, h4, h5⟩ := stepW_ok (S := o) (t :: ts) hr k1 [] _ h1
      exact ih (o :: U) r2 k2 K (h5 (by intro t ht; simp at ht)) hU' (h4 Ct (below_of_subperm hoU) h2) h3

def two (a b : ℕ) : List ℕ := [a, b]

lemma olds_sound {S : ℕ} {r : List (List WS)} (hr : FO G v m g [S] r) {Ct : List ℕ} (C : List ℕ) :
    ∀ k T (K : ℕ → Memo → Bool), (C ++ [S]).Subperm Ct → KO G v m g Ct k → MOK G v m g two T →
      olds S r C k T K = true → ∃ k' T', K k' T' = true ∧ KO G v m g Ct k' ∧ MOK G v m g two T' := by
  induction C with
  | nil => exact fun k T K _ hk hT h => ⟨k, T, h, hk, hT⟩
  | cons o L ih =>
    intro k T K hC hk hT h
    rw [show olds S r (o :: L) k T K = force (zof o) fun Z =>
      fetch 28 o S (Nat.add S (Nat.mul 16384 o)) (stepW Z r) T fun k2 r2 T' =>
        force (Nat.xor (Nat.lor k k2) (Nat.mod (Nat.add S (Nat.mul 16384 o)) E64)) fun k' =>
          sub L r2 k' fun k'' => olds S r L k'' T' K from rfl, force_eq] at h
    obtain ⟨k2, r2, T', ⟨h1, h2⟩, h3, h4⟩ := fetch_sound (U := two) (a := o) (b := S) (stepW_ok r hr) hT h
    rw [force_eq] at h4
    have hC' : (L ++ [o, S]).Subperm Ct := List.perm_middle.subperm.trans hC
    have hoS : [o, S].Subperm Ct := ((List.sublist_append_right L [o, S]).subperm).trans hC'
    obtain ⟨k3, h5, h6⟩ := sub_sound L [o, S] r2 _ _ h2 hC' (fun f us hs u hu hm =>
      (hk.lor (h1.below (below_of_subperm hoS))) f us hs u hu (mem_tag.mp hm)) h4
    exact ih k3 T' K (((List.sublist_cons_self o (L ++ [S])).subperm).trans hC) h6 h3 h5

variable (g m) in
def TWC (C : List ℕ) (tw : List Tw) : Prop :=
  ∀ t ∈ tw, TwW g m t ∧ ∀ S ∈ C, S.testBit t.1 = S.testBit t.2.1

lemma land_shr_one (S a : ℕ) : Nat.land (Nat.shiftRight S a) 1 = (S.testBit a).toNat := by
  rw [show Nat.land (Nat.shiftRight S a) 1 = (S >>> a) &&& 1 from rfl, Nat.and_one_is_mod,
    Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (S / 2 ^ a) with h | h <;> simp [h]

lemma twF_sound {S : ℕ} {C : List ℕ} {K : List Tw → Bool} (tw : List Tw) (h : TWC m g C tw) :
    ∀ acc, TWC m g (S :: C) acc → twF S tw acc K = true → ∃ tw', K tw' = true ∧ TWC m g (S :: C) tw' := by
  induction tw with
  | nil => exact fun acc ha hK => ⟨acc, hK, ha⟩
  | cons t tw ih =>
    intro acc ha hK
    have ih := ih fun t ht => h t (List.mem_cons_of_mem _ ht)
    rw [show twF S (t :: tw) acc K = Bool.rec (twF S tw acc K) (twF S tw (t :: acc) K)
      (Nat.beq (Nat.land (Nat.shiftRight S t.1) 1) (Nat.land (Nat.shiftRight S t.2.1) 1)) from rfl,
      brec_eq] at hK
    split_ifs at hK with hb
    · refine ih _ (fun t' ht' => ?_) hK
      rcases List.mem_cons.mp ht' with rfl | ht'
      · refine ⟨(h _ List.mem_cons_self).1, fun S' hS' => ?_⟩
        rcases List.mem_cons.mp hS' with rfl | hS'
        · have := Nat.eq_of_beq_eq_true hb
          rw [land_shr_one, land_shr_one] at this
          revert this
          cases S'.testBit t'.1 <;> cases S'.testBit t'.2.1 <;> simp
        · exact (h _ List.mem_cons_self).2 S' hS'
      · exact ha t' ht'
    · exact ih _ ha hK

lemma Sel.swap {f : ℕ → Fin 21} {us : List (Fin 21)} {C : List ℕ} (hs : Sel G v m g f us C)
    (hsym : ∀ i < m, ∀ j < m, (nth g i).testBit j = (nth g j).testBit i) {a b : ℕ} (hab : a < b) (hb : b < m)
    (hr : nth g a = nth g b) (hC : ∀ S ∈ C, S.testBit a = S.testBit b) :
    Sel G v m g (f ∘ Equiv.swap a b) us C ∧
      ∀ u, SwR a b (cone G m f u) (cone G m (f ∘ Equiv.swap a b) u) := by
  have hm : ∀ i < m, Equiv.swap a b i < m := by
    intro i hi
    by_cases h1 : i = a
    · subst h1; rw [Equiv.swap_apply_left]; exact hb
    · by_cases h2 : i = b
      · subst h2; rw [Equiv.swap_apply_right]; omega
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hi
  have hsw : ∀ u, SwR a b (cone G m f u) (cone G m (f ∘ Equiv.swap a b) u) := by
    intro u i
    rw [Bool.eq_iff_iff, testBit_cone, testBit_cone]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨hm i h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by have := hm _ h1; rwa [Equiv.swap_apply_self] at this, h2⟩
  have hrow : ∀ i < m, nth g (Equiv.swap a b i) = nth g i := by
    intro i _
    by_cases h1 : i = a
    · subst h1; rw [Equiv.swap_apply_left, hr]
    · by_cases h2 : i = b
      · subst h2; rw [Equiv.swap_apply_right, hr]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩, hs.nodup, hs.adj, ?_⟩, hsw⟩
  · intro i hi j hj h
    exact (Equiv.swap a b).injective (hs.cfg.inj _ (hm i hi) _ (hm j hj) h)
  · intro i hi j hj hij h
    refine hs.cfg.nadj _ (hm i hi) _ (hm j hj) (fun h => hij ((Equiv.swap a b).injective h)) ?_
    rw [hrow i hi, hsym _ hi _ (hm j hj), hrow j hj, hsym _ hj _ hi]
    exact h
  · exact fun i hi => hs.cfg.ne _ (hm i hi)
  · exact fun i hi => hs.cfg.nv _ (hm i hi)
  · intro x h1 h2
    obtain ⟨i, hi, rfl⟩ := hs.cfg.surj x h1 h2
    exact ⟨Equiv.swap a b i, hm i hi, by simp⟩
  · rw [← hs.cones]
    refine List.map_congr_left fun u hu => Nat.eq_of_testBit_eq fun i => ?_
    rw [hsw u i]
    have hu' : cone G m f u ∈ C := by rw [← hs.cones]; exact List.mem_map_of_mem hu
    by_cases h1 : i = a
    · subst h1; rw [Equiv.swap_apply_left, hC _ hu']
    · by_cases h2 : i = b
      · subst h2; rw [Equiv.swap_apply_right, hC _ hu']
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

def Sym (m : ℕ) (g : List ℕ) : Prop := ∀ i < m, ∀ j < m, (nth g i).testBit j = (nth g j).testBit i

lemma KO.clos (hsym : Sym m g) {C : List ℕ} {tw : List Tw} (ht : TWC m g C tw) {K : ℕ}
    (h : KO G v m g C K) : KO G v m g C (clos tw K) := by
  intro f us hs u hu hc
  refine clos_sound (B := fun S => ∀ f us, Sel G v m g f us C → ∀ u ∈ rest G v us, cone G m f u ≠ S)
    tw (fun t h => (ht t h).1) ?_ K ?_ _ (cone_lt G m f u) hc f us hs u hu rfl
  · intro t h1 S S' _ _ hsw hB f us hs u hu he
    obtain ⟨h2, h3⟩ := hs.swap hsym (ht t h1).1.ab (ht t h1).1.bm (ht t h1).1.row (ht t h1).2
    refine hB _ us h2 u hu (Nat.eq_of_testBit_eq fun i => ?_)
    rw [h3 u i, he, hsw, Equiv.swap_apply_self]
  · exact fun S _ hS f us hs u hu he => h f us hs u hu (he ▸ hS)

lemma mem_orb {tw : List Tw} {C : List ℕ} (ht : TWC m g C tw) {S : ℕ} {B : ℕ → Prop}
    (hB : ∀ t ∈ tw, ∀ S S', S < 2 ^ m → S' < 2 ^ m → SwR t.1 t.2.1 S S' → B S → B S') (h : B S) :
    ∀ S' < 2 ^ m, Mem (orb tw S) S' → B S' := by
  refine clos_sound tw (fun t h => (ht t h).1) hB _ fun S' _ hS' => ?_
  rw [testBit_lor, testBit_low, Bool.or_false, testBit_pow2, decide_eq_true_eq] at hS'
  obtain rfl : S = S' := by have : S + 64 = S' + 64 := hS'; omega
  exact h

lemma testBit_aU (x : ℕ) (C : List ℕ) : ∀ a i, (aU x C a).testBit i = true →
    a.testBit i = true ∨ ∃ S ∈ C, S.testBit x = true ∧ S.testBit i = true := by
  induction C with
  | nil => exact fun a i h => Or.inl h
  | cons S C ih =>
    intro a i h
    rw [show aU x (S :: C) a = Bool.rec (aU x C a) (aU x C (Nat.lor a S)) (tb S x) from rfl, brec_eq,
      tb_eq] at h
    split_ifs at h with h1
    · rcases ih _ i h with h2 | ⟨T, h2, h3⟩
      · rw [testBit_lor, Bool.or_eq_true] at h2
        rcases h2 with h2 | h2
        exacts [Or.inl h2, Or.inr ⟨S, List.mem_cons_self, h1, h2⟩]
      · exact Or.inr ⟨T, List.mem_cons_of_mem _ h2, h3⟩
    · rcases ih _ i h with h2 | ⟨T, h2, h3⟩
      exacts [Or.inl h2, Or.inr ⟨T, List.mem_cons_of_mem _ h2, h3⟩]

lemma cnt_eq (p : ℕ → Bool) (n : ℕ) : cnt p n = ((Finset.range n).filter fun i => p i = true).card := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show cnt p (n + 1) = Bool.rec (cnt p n) (Nat.succ (cnt p n)) (p n) from rfl, brec_eq,
      Finset.range_add_one, Finset.filter_insert]
    split_ifs <;> simp [ih]

lemma cP_cons (x S : ℕ) (C : List ℕ) :
    cP x (S :: C) = Bool.rec (cP x C) (Nat.succ (cP x C)) (tb S x) := rfl

lemma degB_eq {α : Type} (x : ℕ) (C : List ℕ) (K : ℕ → α) : degB g m x C K = K (dB g m x C) := by
  have key : ∀ (C : List ℕ) a b (K : ℕ → ℕ → α), around x C a b K = K (aU x C a) (b + cP x C) := by
    intro C
    induction C with
    | nil => exact fun a b K => rfl
    | cons S C ih =>
      intro a b K
      rw [show around x (S :: C) a b K = Bool.rec (around x C a b K) (force (Nat.lor a S) fun a' =>
        force (Nat.succ b) fun b' => around x C a' b' K) (tb S x) from rfl,
        show aU x (S :: C) a = Bool.rec (aU x C a) (aU x C (Nat.lor a S)) (tb S x) from rfl, cP_cons,
        force_eq, force_eq, ih, ih]
      cases tb S x
      · rfl
      · change K _ (Nat.succ b + cP x C) = K _ (b + Nat.succ (cP x C))
        rw [Nat.succ_add_eq_add_succ]
  rw [degB, key, force_eq, force_eq, Nat.zero_add]; rfl

lemma dB_eq (x : ℕ) (C : List ℕ) : dB g m x C =
    cnt (tb (minus (nth g x) (aU x C 0))) m + C.countP fun S => S.testBit x := by
  have : ∀ C : List ℕ, cP x C = C.countP fun S => S.testBit x := by
    intro C
    induction C with
    | nil => rfl
    | cons S C ih =>
      rw [List.countP_cons, ← ih, ← tb_eq, cP_cons]
      cases tb S x <;> rfl
  rw [← this]; rfl

lemma deg_le (tri : Tri G) {f : ℕ → Fin 21} {us : List (Fin 21)} {C : List ℕ} (hs : Sel G v m g f us C)
    {x : ℕ} (hx : x < m) : G.degree (f x) ≤
      dB g m x C + ((rest G v us).filter fun u => (cone G m f u).testBit x = true).card := by
  let A : Finset (Fin 21) := ((Finset.range m).filter fun i =>
    tb (minus (nth g x) (aU x C 0)) i = true).image f
  let B : Finset (Fin 21) := us.toFinset.filter fun u => (cone G m f u).testBit x = true
  let D : Finset (Fin 21) := (rest G v us).filter fun u => (cone G m f u).testBit x = true
  have hsub : G.neighborFinset (f x) ⊆ A ∪ B ∪ D := by
    intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    by_cases hv : G.Adj v y
    · have hc : (cone G m f y).testBit x = true := testBit_cone.mpr ⟨hx, hy.symm⟩
      by_cases hu : y ∈ us
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [B, hu, hc]))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem_rest.mpr ⟨hv, hu⟩, hc⟩)
    · have hne : y ≠ v := by rintro rfl; exact hs.cfg.nv x hx hy.symm
      obtain ⟨j, hj, rfl⟩ := hs.cfg.surj y hne hv
      refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, ?_, rfl⟩))
      rw [Finset.mem_filter, Finset.mem_range, tb_eq, testBit_minus]
      have hxj : x ≠ j := by rintro rfl; exact G.irrefl hy
      refine ⟨hj, ?_⟩
      have h1 : (nth g x).testBit j = true := by
        by_contra h
        exact hs.cfg.nadj x hx j hj hxj (by simpa using h) hy
      have h2 : (aU x C 0).testBit j = false := by
        by_contra h
        rcases testBit_aU x C 0 j (by simpa using h) with h | ⟨S, h3, h4, h5⟩
        · simp at h
        · rw [← hs.cones, List.mem_map] at h3
          obtain ⟨u, -, rfl⟩ := h3
          exact tri u _ _ (testBit_cone.mp h4).2 (testBit_cone.mp h5).2 hy
      rw [h1, h2]; rfl
  have h1 : A.card ≤ cnt (tb (minus (nth g x) (aU x C 0))) m := by
    rw [cnt_eq]; exact Finset.card_image_le
  have h2 : B.card = C.countP fun S => S.testBit x := by
    rw [← hs.cones, List.countP_map, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup (hs.nodup.filter _), List.toFinset_filter]
    rfl
  have h3 := Finset.card_le_card hsub
  have h4 := Finset.card_union_le (A ∪ B) D
  have h5 := Finset.card_union_le A B
  rw [SimpleGraph.card_neighborFinset_eq_degree] at h3
  rw [dB_eq]
  change _ ≤ _ + D.card
  omega

variable (G v m g) in
def Cl (k : ℕ) (C : List ℕ) (c : ℕ) : Prop := ∀ f us, Sel G v m g f us C → (rest G v us).card = k →
  (∀ u ∈ rest G v us, Mem c (cone G m f u)) → False

def one (a _ : ℕ) : List ℕ := [a]

variable (G v m g) in
def Nice (T T2 : Memo) : Prop := MOK G v m g one T ∧ MOK G v m g two T2

variable (G v m g) in
def NdOK (k : ℕ) (nd : Nd) : Prop := ∀ C tw kl c D T T2 (K : Cont), nd C tw kl c D T T2 K = true →
  TWC m g C tw → KO G v m g C kl → Nice G v m g T T2 →
  Cl G v m g k C c ∧ ∃ D' T' T2', Nice G v m g T' T2' ∧ K D' T' T2' = true

variable (G v m g) in
def ChOK (k : ℕ) (C : List ℕ) (rc : ℕ → ℕ → ℕ → Memo → Memo → Cont → Bool) : Prop :=
  ∀ S c D T T2 (K : Cont), Nice G v m g T T2 → rc S c D T T2 K = true →
    Cl G v m g k (S :: C) c ∧ ∃ D' T' T2', Nice G v m g T' T2' ∧ K D' T' T2' = true

lemma child_sound {k : ℕ} {nd : Nd} (hnd : NdOK G v m g k nd) {fs : Fs} (hf : ∀ b ∈ fs, FO G v m g [] b.2)
    {C : List ℕ} {tw : List Tw} (htw : TWC m g C tw) : ChOK G v m g k C (child m fs nd C tw) := by
  intro S c D T T2 K hT h
  rw [child, force_eq] at h
  obtain ⟨k0, r, T', ⟨h1, h2⟩, h3, h4⟩ := fetch_sound (U := one) (a := S) (b := 0) (stepB_ok fs hf) hT.1 h
  have hp : (C ++ [S]).Subperm (S :: C) := (List.perm_append_comm (l₁ := C) (l₂ := [S])).subperm
  have hS : [S].Subperm (S :: C) := ((List.sublist_append_right C [S]).subperm).trans hp
  obtain ⟨kl', T2', h5, h6, h7⟩ := olds_sound (S := S) h2 C k0 T2 _ hp
    (h1.below (below_of_subperm hS)) hT.2 h4
  obtain ⟨tw', h8, h9⟩ := twF_sound tw htw [] (by intro t ht; simp at ht) h5
  exact hnd _ _ _ _ _ _ _ _ h8 h9 h6 ⟨h3, h7⟩

lemma Cl.imp {k : ℕ} {C : List ℕ} {S c : ℕ} (h : Cl G v m g k (S :: C) c) {f : ℕ → Fin 21}
    {us : List (Fin 21)} (hs : Sel G v m g f us C) (hc : (rest G v us).card = k + 1)
    (hcc : ∀ u ∈ rest G v us, Mem c (cone G m f u)) : ∀ u ∈ rest G v us, cone G m f u ≠ S := by
  intro u hu he
  refine h f (u :: us) ⟨hs.cfg, List.nodup_cons.mpr ⟨(mem_rest.mp hu).2, hs.nodup⟩, ?_, ?_⟩ ?_ ?_
  · intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    exacts [(mem_rest.mp hu).1, hs.adj w hw]
  · rw [List.map_cons, hs.cones, he]
  · rw [rest_cons, Finset.card_erase_of_mem hu, hc]; rfl
  · intro w hw
    rw [rest_cons] at hw
    exact hcc w (Finset.mem_of_mem_erase hw)

lemma empty_td {td S : ℕ} (h : Nat.ble td 18446744073709551615 = true) : ¬ Mem td S := by
  intro hm
  have h1 : 2 ^ (S + 64) ≤ td := Nat.ge_two_pow_of_testBit hm
  have h2 : 2 ^ 64 ≤ 2 ^ (S + 64) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : td ≤ 18446744073709551615 := Nat.ble_eq.mp h
  norm_num at h2
  omega

lemma loop_sound (hsym : Sym m g) {k : ℕ} {C : List ℕ} {tw : List Tw} (ht : TWC m g C tw)
    {rc : ℕ → ℕ → ℕ → Memo → Memo → Cont → Bool} {K : Cont} (hrc : ChOK G v m g k C rc) (n : ℕ) :
    ∀ td c D T T2, Nice G v m g T T2 → loop tw rc K n td c D T T2 = true →
      (∀ f us, Sel G v m g f us C → (rest G v us).card = k + 1 →
        (∀ u ∈ rest G v us, Mem c (cone G m f u)) → ∀ u ∈ rest G v us, ¬ Mem td (cone G m f u)) ∧
      ∃ D' T' T2', Nice G v m g T' T2' ∧ K D' T' T2' = true := by
  induction n with
  | zero => intro td c D T T2 _ h; exact absurd h Bool.false_ne_true
  | succ n ih =>
    intro td c D T T2 hT h
    rw [show loop tw rc K (n + 1) td c D T T2 = Bool.rec
      (force (top td) fun S => rc S c D T T2 fun D' T' T2' =>
        Bool.rec false (force (orb tw S) fun O => force (minus td O) fun td' =>
          force (minus c O) fun c' => loop tw rc K n td' c' D' T' T2') (Nat.beq (clos tw c) c))
      (K D T T2) (Nat.ble td 18446744073709551615) from rfl, brec_eq] at h
    split_ifs at h with h0
    · exact ⟨fun _ _ _ _ _ _ _ => empty_td h0, D, T, T2, hT, h⟩
    rw [force_eq] at h
    generalize top td = S at h
    obtain ⟨h1, D1, T1, T21, hT1, h2⟩ := hrc S c D T T2 _ hT h
    rw [brec_true] at h2
    simp only [force_eq] at h2
    obtain ⟨hinv, h2⟩ := h2
    have hinv := Nat.eq_of_beq_eq_true hinv
    obtain ⟨h3, h4⟩ := ih _ _ _ _ _ hT1 h2
    refine ⟨?_, h4⟩
    have hO : ∀ f us, Sel G v m g f us C → (rest G v us).card = k + 1 →
        (∀ u ∈ rest G v us, Mem c (cone G m f u)) →
        ∀ u ∈ rest G v us, ¬ Mem (orb tw S) (cone G m f u) := by
      intro f us hs hc hcc u hu hO
      refine mem_orb (B := fun S => ∀ f us, Sel G v m g f us C → (rest G v us).card = k + 1 →
        (∀ u ∈ rest G v us, Mem c (cone G m f u)) → ∀ u ∈ rest G v us, cone G m f u ≠ S)
        ht ?_ (fun f us hs hc hcc => h1.imp hs hc hcc) _ (cone_lt G m f u) hO f us hs hc hcc u hu rfl
      intro t h1 S S' _ _ hsw hB f us hs hc hcc u hu he
      obtain ⟨h2, h3⟩ := hs.swap hsym (ht t h1).1.ab (ht t h1).1.bm (ht t h1).1.row (ht t h1).2
      refine hB _ us h2 hc (fun w hw => ?_) u hu (Nat.eq_of_testBit_eq fun i => ?_)
      · rw [← hinv]
        exact clos_complete tw (fun t h => (ht t h).1) c _ _ (cone_lt G m f w) (cone_lt _ _ _ _)
          ⟨t, h1, h3 w⟩ (hcc w hw)
      · rw [h3 u i, he, hsw, Equiv.swap_apply_self]
    intro f us hs hc hcc u hu hm
    exact h3 f us hs hc (fun w hw => mem_minus.mpr ⟨hcc w hw, hO f us hs hc hcc w hw⟩) u hu
      (mem_minus.mpr ⟨hm, hO f us hs hc hcc u hu⟩)

lemma node_sound (tri : Tri G) (hsym : Sym m g) {d : ℕ} (hd : ∀ x, d ≤ G.degree x) {vs : List ℕ}
    (hvs : ∀ x < m, ∀ S < 2 ^ m, S.testBit x = true → Mem (nth vs x) S) {fs : Fs}
    (hf : ∀ b ∈ fs, FO G v m g [] b.2) (k : ℕ) : NdOK G v m g k (node g m d vs fs k) := by
  induction k with
  | zero => intro C tw kl c D T T2 K h; exact absurd h Bool.false_ne_true
  | succ k ih =>
    intro C tw kl c D T T2 K h htw hkl hT
    rw [show node g m d vs fs (k + 1) C tw kl c D T T2 K =
      Bool.rec (force (Nat.mod D (Nat.succ m)) fun x => force (Nat.div D (Nat.succ m)) fun D' =>
      degB g m x C fun b =>
      Bool.rec (K D' T T2)
        (Bool.rec false
          (force (clos tw kl) fun kl' => force (Nat.xor (minus c kl') (Nat.mod D' E64)) fun c' =>
           force (Bool.rec c' (Nat.land c' (nth vs x)) (Nat.ble (Nat.succ x) m)) fun td =>
            loop tw (child m fs (node g m d vs fs k) C tw) K 5000 td c' D' T T2)
          (Bool.rec true (Nat.ble (Nat.succ b) d) (Nat.ble (Nat.succ x) m)))
        (Bool.rec true (Nat.ble d (Nat.add b (Nat.succ k))) (Nat.ble (Nat.succ x) m)))
        false (Nat.beq D 1) from rfl, brec_eq] at h
    split_ifs at h
    rw [force_eq, force_eq, degB_eq] at h
    generalize Nat.mod D (Nat.succ m) = x at h
    generalize Nat.div D (Nat.succ m) = D' at h
    simp only [brec_eq, force_eq] at h
    have hloop := fun td h => loop_sound (G := G) (v := v) (K := K) hsym htw (child_sound ih hf htw) 5000 td
      (Nat.xor (minus c (clos tw kl)) (Nat.mod D' E64)) D' T T2 hT h
    have hcc' : ∀ f us, Sel G v m g f us C → (∀ u ∈ rest G v us, Mem c (cone G m f u)) →
        ∀ w ∈ rest G v us, Mem (Nat.xor (minus c (clos tw kl)) (Nat.mod D' E64)) (cone G m f w) :=
      fun f us hs hcc w hw => mem_tag.mpr (mem_minus.mpr ⟨hcc w hw, (hkl.clos hsym htw) f us hs w hw⟩)
    by_cases hxb : Nat.ble (Nat.succ x) m = true
    swap
    · simp only [if_neg hxb, if_true] at h
      obtain ⟨h4, h5⟩ := hloop _ h
      refine ⟨fun f us hs hc hcc => ?_, h5⟩
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < (rest G v us).card by omega)
      exact h4 f us hs hc (hcc' f us hs hcc) u hu (hcc' f us hs hcc u hu)
    simp only [if_pos hxb] at h
    have hx : x < m := Nat.ble_eq.mp hxb
    by_cases h2 : Nat.ble d (Nat.add (dB g m x C) (Nat.succ k)) = true
    swap
    · -- the degree of vertex `x` is too small
      rw [if_neg h2] at h
      refine ⟨fun f us hs hc _ => ?_, D', T, T2, hT, h⟩
      have h4 := (hd (f x)).trans (deg_le tri hs hx)
      have h5 := Finset.card_filter_le (rest G v us) fun u => (cone G m f u).testBit x = true
      have h6 : ¬ d ≤ dB g m x C + (k + 1) := fun h => h2 (Nat.ble_eq.mpr h)
      omega
    rw [if_pos h2] at h
    by_cases h3 : Nat.ble (Nat.succ (dB g m x C)) d = true
    swap
    · rw [if_neg h3] at h
      exact absurd h Bool.false_ne_true
    rw [if_pos h3] at h
    obtain ⟨h4, h5⟩ := hloop _ h
    refine ⟨fun f us hs hc hcc => ?_, h5⟩
    have hlt : dB g m x C + 1 ≤ d := Nat.ble_eq.mp h3
    have h6 := (hd (f x)).trans (deg_le tri hs hx)
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < ((rest G v us).filter fun u =>
      (cone G m f u).testBit x = true).card by omega)
    rw [Finset.mem_filter] at hu
    exact h4 f us hs hc (hcc' f us hs hcc) u hu.1
      (mem_land.mpr ⟨hcc' f us hs hcc u hu.1, hvs x hx _ (cone_lt G m f u) hu.2⟩)

end

lemma allB_iff {p : ℕ → Bool} {n : ℕ} : allB p n = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [allB]
  | succ n ih =>
    rw [show allB p (n + 1) = Bool.rec false (allB p n) (p n) from rfl, brec_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      exacts [h2 i h, h1]
    · exact fun h => ⟨h n (by omega), fun i hi => h i (by omega)⟩

lemma symB_sound {g : List ℕ} {m : ℕ} (h : symB g m = true) : Sym m g := by
  have key : ∀ i < m, ∀ j < i, (nth g i).testBit j = (nth g j).testBit i := by
    intro i hi j hj
    have h1 := allB_iff.mp h i hi
    rw [force_eq] at h1
    have h2 := allB_iff.mp h1 j hj
    rw [tb_eq, tb_eq] at h2
    revert h2
    cases (nth g i).testBit j <;> cases (nth g j).testBit i <;> simp
  intro i hi j hj
  rcases lt_trichotomy i j with h1 | rfl | h1
  exacts [(key j hj i h1).symm, rfl, key i hi j h1]

lemma nth_rows (m : ℕ) (n : ℕ) : ∀ (G i : ℕ), i < n →
    nth ((Nat.rec (fun _ => []) (fun _ ih G =>
      Nat.land G (Nat.sub (Nat.pow 2 m) 1) :: force (Nat.shiftRight G m) ih) n : ℕ → List ℕ) G) i =
    Nat.land (Nat.shiftRight G (m * i)) (Nat.sub (Nat.pow 2 m) 1) := by
  induction n with
  | zero => intro G i hi; omega
  | succ n ih =>
    intro G i hi
    have e : ∀ F : ℕ → List ℕ, (Nat.land G (Nat.sub (Nat.pow 2 m) 1) :: force (Nat.shiftRight G m) F) =
        Nat.land G (Nat.sub (Nat.pow 2 m) 1) :: F (Nat.shiftRight G m) := fun F => by rw [force_eq]
    refine (congrArg (fun l => nth l i) (e _)).trans ?_
    cases i with
    | zero => rfl
    | succ i =>
      refine (ih (Nat.shiftRight G m) i (by omega)).trans ?_
      congr 1
      change (G >>> m) >>> (m * i) = G >>> (m * (i + 1))
      rw [← Nat.shiftRight_add]
      congr 1; ring

lemma testBit_rows {G m i j : ℕ} (hi : i < m) (hj : j < m) :
    (nth (rowsOf G m) i).testBit j = G.testBit (m * i + j) := by
  rw [rowsOf, nth_rows m m G i hi, testBit_land, testBit_shr,
    show Nat.sub (Nat.pow 2 m) 1 = 2 ^ m - 1 from rfl, Nat.testBit_two_pow_sub_one]
  simp [hj]

lemma na_symm : ∀ i j, NA TR 11 i j → NA TR 11 j i := by
  have key : ∀ i < 11, ∀ j < 11, (TR.getD i 0).testBit j = (TR.getD j 0).testBit i := by decide
  rintro i j ⟨h1, h2, h3, h4⟩
  exact ⟨h2, h1, h3.symm, by rw [← key i h1 j h2]; exact h4⟩

lemma na8 : ∀ i j, NA R8 8 i j → NA R8 8 j i := by
  have key : ∀ i < 8, R8.getD i 0 = 0 := by decide
  rintro i j ⟨h1, h2, h3, h4⟩
  exact ⟨h2, h1, h3.symm, by rw [key j h2, Nat.zero_testBit]⟩

section
variable {G : SimpleGraph (Fin 21)} {v : Fin 21} {m : ℕ} {g : List ℕ} {d : ℕ}

def No (G : SimpleGraph (Fin 21)) (R : List ℕ) (r : ℕ) : Prop := R.length = r ∧
  (∀ i j, NA R r i j → NA R r j i) ∧ ¬ ∃ h : ℕ → Fin 21, (∀ i < r, ∀ j < r, h i = h j → i = j) ∧
    ∀ i j, NA R r i j → ¬ G.Adj (h i) (h j)

lemma eok_fact (hG : Ctx G v d) {R : List ℕ} {r : ℕ} (hR : No G R r) {q : ℕ} {ps : List ℕ} {t : List Slot} (E : EOK R r true g m q ps t) :
    VT G v m g [] (t.map cv) := by
  intro f us hs
  refine cv_fact E.wf (fact_of t _ fun ws h1 h2 h3 => hR.2.2 ?_)
  have hadj : ∀ w ∈ ws, G.Adj v w := fun w hw => (mem_rest.mp (h2 w hw)).1
  obtain ⟨h, p1, p2, -⟩ := place hG.tri hR.2.1 E hs.cfg.toBase (v := v) ws (h3.length_eq.trans E.tlen) h1
    (fun _ => ⟨fun i hi => ⟨hs.cfg.ne i hi, hs.cfg.nv i hi⟩, fun u hu h => G.irrefl (h ▸ hadj u hu)⟩)
    (fun u hu i hi h => hs.cfg.nv i hi (h ▸ hadj u hu))
    (fun u hu w hw => hG.tri v u w (hadj u hu) (hadj w hw)) (fun s hs => forall₂_getD h3 s (by rw [E.tlen]; exact hs))
  exact ⟨h, p1, p2⟩

variable (G v m g) in
def Inv (k : ℕ) (ts : List (List Slot)) : Prop := KO G v m g [] k ∧ FO G v m g [] (ts.map fun t => t.map cv)

lemma facts_sound (hG : Ctx G v d) {R : List ℕ} {r : ℕ} (hR : No G R r) (hm : m < 20) (es : List EN) :
    ∀ k ts (K : ℕ → List (List Slot) → Bool), Inv G v m g k ts →
      facts (pats R r) r true g m es k ts K = true → ∃ k' ts', K k' ts' = true ∧ Inv G v m g k' ts' := by
  induction es with
  | nil => exact fun k ts K h h1 => ⟨k, ts, h1, h⟩
  | cons x es ih =>
    intro k ts K hI h
    rcases entry_spec (R := R) (n := r) hR.1 hm h with h | ⟨ps, t, E, h⟩
    · exact ih _ _ _ hI h
    have hF := eok_fact hG hR E
    have hw : WF m (t.map cv) := cv_wf hm.le E.wf
    match t, hF, hw, h with
    | [], _, _, h => exact ih _ _ _ hI h
    | [s], hF, hw, h =>
      change force _ (fun k' => facts (pats R r) r true g m es k' ts K) = true at h
      rw [force_eq] at h
      refine ih _ _ _ ⟨fun f us hs u hu hx => ?_, hI.2⟩ h
      exact (mem_lor.mp (mem_tag.mp hx)).elim (hI.1 f us hs u hu) (hF f us hs u hu)
    | s :: s' :: r', hF, hw, h =>
      refine ih _ _ _ ⟨hI.1, fun t ht => ?_⟩ h
      rw [List.map_cons] at ht
      rcases List.mem_cons.mp ht with rfl | ht
      exacts [⟨hF, hw⟩, hI.2 t ht]

lemma sizes_spec (i : ℕ) : (sizes i).length = 8 ∧ ∀ j < 8, ∀ S < 2 ^ i, cnt (tb S) i = j →
    (nth (sizes i) j).testBit S = true := by
  have aux : ∀ (p : ℕ) (l : List ℕ) (prev : ℕ),
      ((List.rec (fun _ => []) (fun x _ ih prev => Nat.lor x (Nat.shiftLeft prev p) :: ih x) l :
        ℕ → List ℕ) prev).length = l.length ∧ ∀ j < l.length,
      nth ((List.rec (fun _ => []) (fun x _ ih prev => Nat.lor x (Nat.shiftLeft prev p) :: ih x) l :
        ℕ → List ℕ) prev) j = Nat.lor (nth l j) (Nat.shiftLeft (nth (prev :: l) j) p) := by
    intro p l
    induction l with
    | nil => exact fun prev => ⟨rfl, fun j hj => by simp at hj⟩
    | cons x l ih =>
      intro prev
      obtain ⟨h1, h2⟩ := ih x
      refine ⟨by simpa using h1, fun j hj => ?_⟩
      cases j with
      | zero => rfl
      | succ j => exact h2 j (by simpa using hj)
  induction i with
  | zero =>
    refine ⟨rfl, fun j hj S hS h => ?_⟩
    obtain rfl : S = 0 := by simpa using hS
    obtain rfl : 0 = j := h
    rfl
  | succ i ih =>
    have e : sizes (i + 1) = (List.rec (fun _ => []) (fun x _ ih prev =>
        Nat.lor x (Nat.shiftLeft prev (Nat.pow 2 i)) :: ih x) (sizes i) : ℕ → List ℕ) 0 := by
      rw [show sizes (i + 1) = force (Nat.pow 2 i) fun p =>
        nfN ((List.rec (fun _ => []) (fun x _ ih prev => Nat.lor x (Nat.shiftLeft prev p) :: ih x)
          (sizes i) : ℕ → List ℕ) 0) fun l => l from rfl, force_eq, nfN_eq]
    obtain ⟨h1, h2⟩ := aux (Nat.pow 2 i) (sizes i) 0
    rw [e]
    refine ⟨h1.trans ih.1, fun j hj S hS h => ?_⟩
    rw [h2 j (by rw [ih.1]; exact hj), testBit_lor, testBit_shl, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq]
    rw [show cnt (tb S) (i + 1) = Bool.rec (cnt (tb S) i) (Nat.succ (cnt (tb S) i)) (tb S i) from rfl,
      brec_eq, tb_eq] at h
    by_cases hlt : S < 2 ^ i
    · rw [if_neg (by rw [Nat.testBit_lt_two_pow hlt]; simp)] at h
      exact Or.inl (ih.2 j hj S hlt h)
    · obtain ⟨T, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp hlt)
      have hT : T < 2 ^ i := by rw [pow_succ] at hS; omega
      rw [if_pos (by rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hT]; rfl)] at h
      have hc : cnt (tb (2 ^ i + T)) i = cnt (tb T) i := by
        rw [cnt_eq, cnt_eq]
        congr 1
        refine Finset.filter_congr fun x hx => ?_
        rw [tb_eq, tb_eq, Nat.testBit_two_pow_add_gt (Finset.mem_range.mp hx)]
      rw [hc] at h
      obtain rfl : cnt (tb T) i + 1 = j := h
      refine Or.inr ⟨Nat.le_add_right _ _, ?_⟩
      rw [show 2 ^ i + T - Nat.pow 2 i = T by change 2 ^ i + T - 2 ^ i = T; omega]
      exact ih.2 _ (by omega) T hT rfl

lemma szUnion_spec (sz : List ℕ) (lo : ℕ) (hi : ℕ) : ∀ j, lo ≤ j → j < hi → ∀ S,
    (nth sz j).testBit S = true → (szUnion sz lo hi).testBit S = true := by
  induction hi with
  | zero => intro j _ hj; omega
  | succ hi ih =>
    intro j h1 h2 S h
    rw [show szUnion sz lo (hi + 1) = Bool.rec (szUnion sz lo hi) (Nat.lor (szUnion sz lo hi) (sz.getD hi 0))
      (Nat.ble lo hi) from rfl, brec_eq]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h3 | rfl
    · have := ih j h1 h3 S h
      split_ifs
      exacts [by rw [testBit_lor, this, Bool.true_or], this]
    · rw [if_pos (Nat.ble_eq.mpr h1), testBit_lor, ← nth_eq, h, Bool.or_true]

lemma closed_spec {S : ℕ} (n : ℕ) : ∀ c, Mem c S →
    (∀ y < n, ¬ Bad m (Nat.lor (nth g y) (Nat.pow 2 y)) 0 S) → Mem (closed g m n c) S := by
  induction n with
  | zero => exact fun c h _ => h
  | succ n ih =>
    intro c h h1
    rw [show closed g m (n + 1) c = force (minus c (prod (Nat.pow 7 n) (Nat.lor (nth g n) (Nat.pow 2 n)) 0 m))
      (closed g m n) from rfl, force_eq]
    refine ih _ ?_ fun y hy => h1 y (by omega)
    refine mem_minus.mpr ⟨h, fun hc => h1 n (by omega) ?_⟩
    rw [Mem, testBit_prod] at hc
    exact hc.2

lemma cone_card (hG : Ctx G v d) {f : ℕ → Fin 21} (hf : Cfg G v m g f) {u : Fin 21} (hu : G.Adj v u) :
    cnt (tb (cone G m f u)) m + 1 = G.degree u := by
  have e : G.neighborFinset u = insert v (((Finset.range m).filter fun i =>
      tb (cone G m f u) i = true).image f) := by
    ext w
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_image]
    constructor
    · intro hw
      by_cases hv : w = v
      · exact Or.inl hv
      · obtain ⟨i, hi, rfl⟩ := hf.surj w hv (hG.tri u w v hw hu.symm |> fun h h' => h h'.symm)
        refine Or.inr ⟨i, ?_, rfl⟩
        rw [Finset.mem_filter, Finset.mem_range, tb_eq, testBit_cone]
        exact ⟨hi, hi, hw⟩
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact hu.symm
      · rw [Finset.mem_filter, tb_eq, testBit_cone] at hi
        exact hi.2.2
  rw [← SimpleGraph.card_neighborFinset_eq_degree, e, Finset.card_insert_of_notMem, cnt_eq,
    Finset.card_image_of_injOn]
  · intro i hi j hj h
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi hj
    exact hf.inj i hi.1 j hj.1 h
  · intro h
    obtain ⟨i, hi, h⟩ := Finset.mem_image.mp h
    exact hf.ne i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1) h

lemma cone_start (hG : Ctx G v d) {f : ℕ → Fin 21} (hf : Cfg G v m g f) {u : Fin 21} (hu : G.Adj v u) :
    Mem (closed g m m (Nat.lor 18446744073709551615 (Nat.shiftLeft (szUnion (sizes m) (d - 1) 7) 64)))
      (cone G m f u) := by
  have hc := cone_card hG hf hu
  have h1 := hG.max u
  have h2 := hG.min u
  have h0 := szUnion_spec (sizes m) (d - 1) 7 (cnt (tb (cone G m f u)) m) (by omega) (by omega) _
    ((sizes_spec m).2 (cnt (tb (cone G m f u)) m) (by omega) _ (cone_lt _ _ _ _) rfl)
  refine closed_spec m _ (mem_lor.mpr (Or.inr ?_)) fun y hy hb => ?_
  · rw [Mem, testBit_shl, Nat.add_sub_cancel, h0]; simp
  have h3 : ¬ G.Adj u (f y) := by
    intro h
    have := hb y hy (by rw [testBit_lor, testBit_pow2]; simp)
    rw [testBit_cone.mpr ⟨hy, h⟩, Nat.zero_testBit] at this
    exact absurd this (by simp)
  obtain ⟨z, h4, h5⟩ := hG.mtf u (f y) (fun h => hf.nv y hy (h ▸ hu)) h3
  obtain ⟨k, hk, rfl⟩ := hf.surj z (fun h => hf.nv y hy (h ▸ h5.symm)) (fun h => hG.tri v u z hu h h4)
  have h6 : (nth g y).testBit k = true := by
    by_contra h
    exact hf.nadj y hy k hk (fun h' => G.irrefl (h' ▸ h5)) (by simpa using h) h5
  have := hb k hk (by rw [testBit_lor, h6, Bool.true_or])
  rw [testBit_cone.mpr ⟨hk, h4⟩, Nat.zero_testBit] at this
  exact absurd this (by simp)

lemma vs_spec (m : ℕ) (n : ℕ) : ∀ acc : List ℕ, ∀ x,
    nth ((Nat.rec (fun acc => acc) (fun x ih acc =>
      ih (prod 18446744073709551615 (Nat.pow 2 x) (Nat.pow 2 x) m :: acc)) n : List ℕ → List ℕ) acc) x =
      if x < n then prod 18446744073709551615 (Nat.pow 2 x) (Nat.pow 2 x) m else nth acc (x - n) := by
  induction n with
  | zero => intro acc x; rfl
  | succ n ih =>
    intro acc x
    refine (ih _ x).trans ?_
    rcases lt_trichotomy x n with h | rfl | h
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg (by omega), if_pos (by omega), Nat.sub_self]; rfl
    · rw [if_neg (by omega), if_neg (by omega), show x - n = (x - (n + 1)) + 1 by omega]; rfl

lemma vsets_spec {x S : ℕ} (hx : x < m) (hS : S < 2 ^ m) (h : S.testBit x = true) :
    Mem (nth (vsets m) x) S := by
  rw [vsets, vs_spec, if_pos hx, Mem, testBit_prod]
  refine ⟨hS, fun i _ hi => ?_⟩
  rw [hi]
  rw [testBit_pow2, decide_eq_true_eq] at hi
  exact hi ▸ h

lemma root_sound (hG : Ctx G v d) (hdeg : G.degree v = d) (hd : 0 < d) (hm : m < 20) {G0 x : ℕ}
    {gs : GS} {K : List ℕ → List ℕ → List Tw → Fs → ℕ → ℕ → Bool}
    (h : root m d G0 gs x false K = true) : ∃ vs tw fs td c, K (rowsOf G0 m) vs tw fs td c = true ∧
      Sym m (rowsOf G0 m) ∧ TWC m (rowsOf G0 m) [] tw ∧ (∀ b ∈ fs, FO G v m (rowsOf G0 m) [] b.2) ∧
      (∀ x < m, ∀ S < 2 ^ m, S.testBit x = true → Mem (nth vs x) S) ∧
      ∀ f, Cfg G v m (rowsOf G0 m) f → (∀ u, G.Adj v u → Mem c (cone G m f u)) ∧
        ∃ u, G.Adj v u ∧ Mem td (cone G m f u) := by
  rw [root, nfN_eq, nfN_eq, nfN_eq, force_eq, nfN_eq, brec_true, brec_true] at h
  obtain ⟨hsym, hx, h⟩ := h
  obtain ⟨tw, h1, h2⟩ := twins_sound m le_rfl [] (by simp) h
  obtain ⟨kl0, ts0, h3, h4⟩ := facts_sound hG ⟨rfl, na_symm, hG.noemb⟩ hm gs.1 0 [] _
    (⟨KO.zero, by intro t ht; simp at ht⟩ : Inv G v m (rowsOf G0 m) 0 []) h1
  rw [nfN_eq] at h3
  obtain ⟨kl, ts, h3, h4, h5⟩ := facts_sound hG ⟨rfl, na8, hG.noind⟩ hm gs.2 kl0 ts0 _ h4 h3
  rw [toWs_eq] at h3
  obtain ⟨fs, h6, h7⟩ := bundle_ok (G := G) (v := v) (g := rowsOf G0 m) (C := [])
    ((ts.map fun t => t.map cv).reverse ++ []) (fun t ht => h5 t (by simpa using ht)) _ _ [] []
    (by intro t ht; simp at ht) (by simp) h3
  simp only [force_eq] at h6
  have htw : TWC m (rowsOf G0 m) [] tw := fun t ht => ⟨h2 t ht, by simp⟩
  refine ⟨_, tw, fs, _, _, h6, symB_sound hsym, htw, h7, fun x hx S hS h => vsets_spec hx hS h, ?_⟩
  intro f hf
  have hs : Sel G v m (rowsOf G0 m) f [] [] := ⟨hf, by simp, by simp, rfl⟩
  have hc : ∀ u, G.Adj v u → Mem (minus (closed (rowsOf G0 m) m m (Nat.lor 18446744073709551615
      (Nat.shiftLeft (szUnion (sizes m) (d - 1) 7) 64))) (clos tw kl)) (cone G m f u) := fun u hu =>
    mem_minus.mpr ⟨cone_start hG hf hu,
      h4.clos (symB_sound hsym) htw f [] hs u (mem_rest.mpr ⟨hu, by simp⟩)⟩
  refine ⟨hc, ?_⟩
  rw [brec_eq] at hx ⊢
  by_cases hxb : Nat.ble (Nat.succ x) m = true
  · rw [if_pos hxb] at hx ⊢
    have hxm : x < m := Nat.ble_eq.mp hxb
    have hxd : dB (rowsOf G0 m) m x [] + 1 ≤ d := Nat.ble_eq.mp hx
    have h6 := (hG.min (f x)).trans (deg_le hG.tri hs hxm)
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < ((rest G v []).filter fun u =>
      (cone G m f u).testBit x = true).card by omega)
    rw [Finset.mem_filter] at hu
    have hu1 := (mem_rest.mp hu.1).1
    exact ⟨u, hu1, mem_land.mpr ⟨hc u hu1, vsets_spec hxm (cone_lt G m f u) hu.2⟩⟩
  · rw [if_neg hxb]
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < (G.neighborFinset v).card by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg]; exact hd)
    have hu1 := (SimpleGraph.mem_neighborFinset _ _ _).mp hu
    exact ⟨u, hu1, hc u hu1⟩

def Ex (g : List ℕ) (m S S' : ℕ) : Prop :=
  ∃ a b, a < b ∧ b < m ∧ nth g a = nth g b ∧ SwR a b S S'

variable (G v m g) in
def Av (f : ℕ → Fin 21) (l : List ℕ) : Prop :=
  ∀ u, G.Adj v u → ∀ S ∈ l, ¬ Relation.ReflTransGen (Ex g m) S (cone G m f u)

lemma orb_ex {tw : List Tw} (ht : TWC m g [] tw) {S S' : ℕ} (hS' : S' < 2 ^ m) (h : Mem (orb tw S) S') :
    Relation.ReflTransGen (Ex g m) S S' :=
  mem_orb (B := fun S' => Relation.ReflTransGen (Ex g m) S S') ht
    (fun t h1 _ _ _ _ hsw hB => hB.tail ⟨t.1, t.2.1, (ht t h1).1.ab, (ht t h1).1.bm, (ht t h1).1.row, hsw⟩)
    Relation.ReflTransGen.refl S' hS' h

lemma skip_sound {tw : List Tw} (ht : TWC m g [] tw) {K : ℕ → ℕ → Bool} (l : List ℕ) : ∀ td c,
    skip tw l td c K = true → ∃ td' c', K td' c' = true ∧ ∀ f, Av G v m g f l → ∀ u, G.Adj v u →
      (Mem c (cone G m f u) → Mem c' (cone G m f u)) ∧ (Mem td (cone G m f u) → Mem td' (cone G m f u)) := by
  induction l with
  | nil => exact fun td c h => ⟨td, c, h, fun _ _ _ _ => ⟨id, id⟩⟩
  | cons S l ih =>
    intro td c h
    rw [show skip tw (S :: l) td c K = force (orb tw S) fun O => force (minus td O) fun td' =>
      force (minus c O) fun c' => skip tw l td' c' K from rfl, force_eq, force_eq, force_eq] at h
    obtain ⟨td', c', h1, h2⟩ := ih _ _ h
    refine ⟨td', c', h1, fun f hf u hu => ?_⟩
    obtain ⟨h3, h4⟩ := h2 f (fun u hu S hS => hf u hu S (List.mem_cons_of_mem _ hS)) u hu
    have h5 : ¬ Mem (orb tw S) (cone G m f u) := fun h =>
      hf u hu S List.mem_cons_self (orb_ex ht (cone_lt _ _ _ _) h)
    exact ⟨fun h => h3 (mem_minus.mpr ⟨h, h5⟩), fun h => h4 (mem_minus.mpr ⟨h, h5⟩)⟩

lemma avoid_orbit (hsym : Sym m g) {ex : List ℕ} {S : ℕ}
    (h : ∀ f, Cfg G v m g f → Av G v m g f ex → ∀ u, G.Adj v u → cone G m f u ≠ S) :
    ∀ f, Cfg G v m g f → Av G v m g f ex → ∀ u, G.Adj v u →
      ¬ Relation.ReflTransGen (Ex g m) S (cone G m f u) := by
  have key : ∀ S', Relation.ReflTransGen (Ex g m) S S' →
      ∀ f, Cfg G v m g f → Av G v m g f ex → ∀ u, G.Adj v u → cone G m f u ≠ S' := by
    intro S' hr
    induction hr with
    | refl => exact h
    | tail _ hstep ih =>
      intro f hf hav u hu he
      obtain ⟨a, b, hab, hb, hr, hsw⟩ := hstep
      obtain ⟨h2, h3⟩ := (⟨hf, by simp, by simp, rfl⟩ : Sel G v m g f [] []).swap hsym hab hb hr (by simp)
      refine ih _ h2.cfg (fun w hw T hT hc => hav w hw T hT (hc.tail ⟨a, b, hab, hb, hr, (h3 w).symm⟩)) u hu
        (Nat.eq_of_testBit_eq fun i => ?_)
      rw [h3 u i, he, hsw, Equiv.swap_apply_self]
  exact fun f hf hav u hu hc => key _ hc f hf hav u hu rfl

lemma pick_sound (hsym : Sym m g) {tw : List Tw} (ht : TWC m g [] tw) {k : ℕ} (hdeg : G.degree v = k + 1)
    {rc : ℕ → ℕ → ℕ → Memo → Memo → Cont → Bool} (hrc : ChOK G v m g k [] rc) {K : ℕ → ℕ → Cont}
    (l : List ℕ) : ∀ ex td c D T T2, Nice G v m g T T2 → pick tw rc l K td c D T T2 = true →
      (∀ f, Cfg G v m g f → Av G v m g f ex → (∀ u, G.Adj v u → Mem c (cone G m f u)) ∧
        ∃ u, G.Adj v u ∧ Mem td (cone G m f u)) →
      (∀ f, Cfg G v m g f → Av G v m g f ex → Av G v m g f l) ∧
      ∃ td' c' D' T' T2', K td' c' D' T' T2' = true ∧ Nice G v m g T' T2' ∧
        ∀ f, Cfg G v m g f → Av G v m g f ex → (∀ u, G.Adj v u → Mem c' (cone G m f u)) ∧
          ∃ u, G.Adj v u ∧ Mem td' (cone G m f u) := by
  induction l with
  | nil => exact fun ex td c D T T2 hT h h1 => ⟨fun _ _ _ _ _ _ hS => by simp at hS, td, c, D, T, T2, h, hT, h1⟩
  | cons S l ih =>
    intro ex td c D T T2 hT h h1
    obtain ⟨h2, D1, T1, T21, hT1, h3⟩ := hrc S c D T T2 _ hT h
    rw [force_eq, force_eq, force_eq] at h3
    have hS := avoid_orbit (G := G) (v := v) hsym (ex := ex) (S := S) fun f hf hav u hu => by
      have hs : Sel G v m g f [] [] := ⟨hf, by simp, by simp, rfl⟩
      refine h2.imp hs ?_ (fun u hu => (h1 f hf hav).1 u (mem_rest.mp hu).1) u (mem_rest.mpr ⟨hu, by simp⟩)
      rw [← hdeg, ← SimpleGraph.card_neighborFinset_eq_degree, rest]; simp
    have hext : ∀ f, Cfg G v m g f → Av G v m g f ex → ∀ u, G.Adj v u → ¬ Mem (orb tw S) (cone G m f u) :=
      fun f hf hav u hu h => hS f hf hav u hu (orb_ex ht (cone_lt _ _ _ _) h)
    obtain ⟨h4, td', c', D', T', T2', h5, h6, h7⟩ := ih ex _ _ _ _ _ hT1 h3 (fun f hf hav => by
      obtain ⟨h8, u, h9, h10⟩ := h1 f hf hav
      exact ⟨fun u hu => mem_minus.mpr ⟨h8 u hu, hext f hf hav u hu⟩, u, h9,
        mem_minus.mpr ⟨h10, hext f hf hav u h9⟩⟩)
    refine ⟨fun f hf hav u hu T hT => ?_, td', c', D', T', T2', h5, h6, h7⟩
    rcases List.mem_cons.mp hT with rfl | hT
    exacts [hS f hf hav u hu, h4 f hf hav u hu T hT]

end

theorem seg_sound {m d G0 x D : ℕ} {gs : GS} {ex ks : List ℕ} {z : Bool} (hm : m < 20)
    (hd : 0 < d) (h : seg m d G0 gs x ex ks z D = true) (G : SimpleGraph (Fin 21)) (v : Fin 21)
    (hG : Ctx G v d) (hdeg : G.degree v = d) (f : ℕ → Fin 21) (hf : Cfg G v m (rowsOf G0 m) f)
    (hex : Av G v m (rowsOf G0 m) f ex) : Av G v m (rowsOf G0 m) f ks ∧ z = true := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  obtain ⟨vs, tw, fs, td, c, h1, hsym, htw, hfs, hvs, h2⟩ := root_sound hG hdeg hd hm h
  obtain ⟨td1, c1, h3, h4⟩ := skip_sound (G := G) (v := v) htw ex td c h1
  have hch : ChOK G v m (rowsOf G0 m) k [] (child m fs (node (rowsOf G0 m) m (k + 1) vs fs (k + 1 - 1)) [] tw) :=
    child_sound (node_sound hG.tri hsym hG.min hvs hfs k) hfs htw
  obtain ⟨h5, td2, c2, D', T', T2', h6, h7, h8⟩ := pick_sound hsym htw hdeg hch ks ex td1 c1 D .nil .nil
    ⟨trivial, trivial⟩ h3 (fun f hf hav => by
      obtain ⟨h5, u, h6, h7⟩ := h2 f hf
      exact ⟨fun u hu => (h4 f hav u hu).1 (h5 u hu), u, h6, (h4 f hav u h6).2 h7⟩)
  refine ⟨h5 f hf hex, ?_⟩
  cases z with
  | true => rfl
  | false =>
    exfalso
    obtain ⟨h9, -⟩ := loop_sound hsym htw hch 5000 td2 c2 D' T' T2' h7 h6
    obtain ⟨h10, u, h11, h12⟩ := h8 f hf hex
    have hs : Sel G v m (rowsOf G0 m) f [] [] := ⟨hf, by simp, by simp, rfl⟩
    refine h9 f [] hs ?_ (fun u hu => h10 u (mem_rest.mp hu).1) u (mem_rest.mpr ⟨h11, by simp⟩) h12
    rw [← hdeg, ← SimpleGraph.card_neighborFinset_eq_degree, rest]; simp

theorem seg_done {m d G0 x D : ℕ} {gs : GS} (hm : m < 20) (hd : 0 < d)
    (h : seg m d G0 gs x [] [] false D = true) (G : SimpleGraph (Fin 21)) (v : Fin 21)
    (hG : Ctx G v d) (hdeg : G.degree v = d) (f : ℕ → Fin 21) : ¬ Cfg G v m (rowsOf G0 m) f := fun hf =>
  absurd (seg_sound hm hd h G v hG hdeg f hf (fun _ _ _ hS => by simp at hS)).2 (by simp)

noncomputable def exr (g : List ℕ) (n S i : ℕ) : ℕ :=
  Bool.rec (Bool.rec (nth g i) (Nat.lor (minus (nth g i) S) (Nat.pow 2 n)) (tb S i)) S (Nat.beq i n)

noncomputable def exl (g : List ℕ) (n S k : ℕ) : ℕ → List ℕ :=
  Nat.rec (fun _ => []) (fun _ ih i => exr g n S i :: ih (Nat.succ i)) k

noncomputable def nb2 (X : List ℕ) (r k : ℕ) : ℕ :=
  Nat.rec 0 (fun b ih => Bool.rec ih (Nat.lor ih (nth X b)) (tb r b)) k

noncomputable def okS (g : List ℕ) (n S : ℕ) : Bool :=
  force (Nat.sub (Nat.pow 2 n) 1) fun full => allB (fun a => Bool.rec true (force (nth g a) fun q => Bool.rec
    (force (minus q S) fun r => Bool.rec false (Nat.ble (cnt (tb S) n) (Nat.succ (cnt (tb r) n)))
      (Nat.beq (Nat.land (Nat.lor (nb2 g r n) (Nat.lor r S)) full) full))
    true (Nat.beq (Nat.land q S) 0)) (tb S a)) n

noncomputable def allI (f : ℕ → ℕ → Bool) (l : List ℕ) : ℕ → Bool :=
  List.rec (fun _ => true) (fun p _ ih j => Bool.rec false (force (Nat.succ j) ih) (f j p)) l

noncomputable def fits (g : List ℕ) (n S : ℕ) (X : List ℕ) (M D : ℕ) (K : ℕ → Bool) : Bool :=
  Bool.rec (nfN (rowsOf M (Nat.succ n)) fun R => nfN (pats R (Nat.succ n)) fun P => Prod.rec (fun e D' =>
    nfN (digits (Nat.succ n) (Nat.succ n) e) fun ps => Bool.rec false (Bool.rec false (Bool.rec false (K D')
      (force (spread P ps) fun A => allI (fun j p => Nat.beq (Nat.land (blk A j) (exr g n S p)) 0) ps 0))
      (distinct ps 0)) (allN ps fun p => Nat.ble p n)) (iso X P (Nat.succ n) D)) false (Nat.beq M 0)

noncomputable def tok (g : List ℕ) (n : ℕ) (L : List ℕ) (S D : ℕ) (K : ℕ → Bool) : Bool :=
  Bool.rec (K D) (nfN (exl g n S (Nat.succ n) 0) fun X =>
    cut D 400 fun i D => force (nth L i) fun M => fits g n S X M D K) (okS g n S)

noncomputable def loopE (g : List ℕ) (n : ℕ) (L : List ℕ) (tw : List Tw) (fuel : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ => false) (fun _ ih c D => Bool.rec
    (force (top c) fun S => tok g n L S D fun D' =>
      force (Nat.xor (minus c (orb tw S)) (Nat.mod (Nat.mul S 0x9e3779b97f4a7c15) E64)) fun c' => ih c' D')
    true (Nat.ble c 18446744073709551615)) fuel

noncomputable def degs (sz g : List ℕ) (n : ℕ) (k : ℕ) : ℕ → ℕ :=
  Nat.rec (fun c => c) (fun i ih c => force (cnt (tb (nth g i)) n) fun r =>
    force (Nat.shiftLeft (szUnion sz (Nat.succ r) 7) 64) fun G1 =>
    force (Nat.shiftLeft (szUnion sz (Nat.succ (Nat.succ r)) 7) 64) fun G2 =>
    force (minus c (Nat.land G1 (prod 0 (Nat.pow 2 i) 0 n))) fun c1 =>
    force (minus c1 (Nat.land G2 (prod 0 (Nat.pow 2 i) (Nat.pow 2 i) n))) ih) k

def R7 : List ℕ := [0, 0, 0, 0, 0, 0, 0]

noncomputable def ext (Tb : Tab) (n : ℕ) (L sz : List ℕ) (P10 P7 : List ℕ) (full M N : ℕ) : Bool :=
  Prod.rec (fun gs D => nfN (rowsOf M n) fun g => Bool.rec false (twins g n n [] fun tw =>
    facts P10 10 false g n gs.1 0 [] fun k1 _ => facts P7 7 false g n gs.2 k1 [] fun k2 _ =>
    force (degs sz g n n (closed g n n full)) fun c => force (minus c (clos tw k2)) fun c =>
    force D fun D => loopE g n L tw 5000 c D) (symB g n)) (readG Tb M n N)

noncomputable def run (p : ℕ → ℕ → Bool) (c : ℕ) : List ℕ → List ℕ → Bool :=
  Nat.rec (fun _ _ => true) (fun _ ih L D => List.rec false (fun G L' _ => List.rec false (fun N D' _ =>
    Bool.rec false (ih L' D') (force G fun G => p G N)) D) L) c

noncomputable def dropL (a : ℕ) (L : List ℕ) : List ℕ := Nat.rec L (fun _ l => List.rec [] (fun _ r _ => r) l) a

noncomputable def exts (Tb : Tab) (n : ℕ) (L L0 D : List ℕ) (a c : ℕ) : Bool :=
  nfN (sizes n) fun sz => nfN (pats (TR.take 10) 10) fun P10 => nfN (pats R7 7) fun P7 =>
  force (Nat.lor 18446744073709551615 (Nat.shiftLeft (szUnion sz 0 7) 64)) fun full => nfN L fun L =>
  run (ext Tb n L sz P10 P7 full) c (dropL a L0) (dropL a D)

noncomputable def ups (n r c : ℕ) (l : List ℕ) : ℕ → List ℕ :=
  Nat.rec (fun _ => []) (fun _ ih N => cut N r fun i N => cut N (Nat.pow 2 n) fun S N =>
    nfN (rowsOf (nth l i) n) (fun g => Nat.rec 0 (fun i ih =>
      Nat.lor ih (Nat.shiftLeft (exr g n S i) (Nat.mul i (Nat.succ n)))) (Nat.succ n)) :: ih N) c

section
variable {G : SimpleGraph (Fin 21)} {W : Finset (Fin 21)} {x : Fin 21} {n : ℕ} {g : List ℕ}

structure Env (G : SimpleGraph (Fin 21)) (W : Finset (Fin 21)) : Prop where
  tri : Tri G
  dom : ∀ a b, G.Adj a b → a ∈ W ∧ b ∈ W
  sat : ∀ a ∈ W, ∀ b ∈ W, a ≠ b → ¬ G.Adj a b → ∃ z, G.Adj a z ∧ G.Adj b z
  n10 : ¬ ∃ h : ℕ → Fin 21, (∀ i < 10, ∀ j < 10, h i = h j → i = j) ∧
    (∀ i j, NA TR 10 i j → ¬ G.Adj (h i) (h j)) ∧ ∀ i < 10, h i ∈ W
  n7 : ∀ J ⊆ W, (∀ a ∈ J, ∀ b ∈ J, ¬ G.Adj a b) → J.card ≤ 6

structure Pt (G : SimpleGraph (Fin 21)) (W : Finset (Fin 21)) (x : Fin 21) (n : ℕ) (g : List ℕ)
    (f : ℕ → Fin 21) : Prop extends Base G n g f where
  mem : ∀ i < n, f i ∈ W ∧ f i ≠ x
  xW : x ∈ W
  surj : ∀ y ∈ W, y ≠ x → ∃ i < n, f i = y
  min : ∀ y ∈ W, G.degree x ≤ G.degree y

def Goal (G : SimpleGraph (Fin 21)) (W : Finset (Fin 21)) (n : ℕ) (L : List ℕ) : Prop :=
  ∃ M ∈ L, ∃ h, Base G n (rowsOf M n) h ∧ ∀ i < n, h i ∈ W

def Bs (G : SimpleGraph (Fin 21)) (W : Finset (Fin 21)) (x : Fin 21) (n : ℕ) (g : List ℕ) (Z : Prop)
    (S : ℕ) : Prop := ∀ f, Pt G W x n g f → cone G n f x = S → Z

lemma Bs.swap {Z : Prop} (hsym : Sym n g) {t : Tw} (ht : TwW g n t) {S S' : ℕ} (hs : SwR t.1 t.2.1 S S')
    (h : Bs G W x n g Z S) : Bs G W x n g Z S' := by
  intro f hf he
  have hm : ∀ i < n, Equiv.swap t.1 t.2.1 i < n := by
    intro i hi
    have := ht.ab; have := ht.bm
    by_cases h1 : i = t.1
    · subst h1; rw [Equiv.swap_apply_left]; omega
    · by_cases h2 : i = t.2.1
      · subst h2; rw [Equiv.swap_apply_right]; omega
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hi
  have hrow : ∀ i, nth g (Equiv.swap t.1 t.2.1 i) = nth g i := by
    intro i
    by_cases h1 : i = t.1
    · subst h1; rw [Equiv.swap_apply_left, ht.row]
    · by_cases h2 : i = t.2.1
      · subst h2; rw [Equiv.swap_apply_right, ht.row]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  refine h (f ∘ Equiv.swap t.1 t.2.1) ⟨⟨?_, ?_⟩, fun i hi => hf.mem _ (hm i hi), hf.xW, ?_, hf.min⟩ ?_
  · exact fun i hi j hj h => (Equiv.swap _ _).injective (hf.inj _ (hm i hi) _ (hm j hj) h)
  · intro i hi j hj hij h
    refine hf.nadj _ (hm i hi) _ (hm j hj) (fun h => hij ((Equiv.swap _ _).injective h)) ?_
    rw [hrow i, hsym _ hi _ (hm j hj), hrow j, hsym _ hj _ hi]
    exact h
  · intro y h1 h2
    obtain ⟨i, hi, rfl⟩ := hf.surj y h1 h2
    exact ⟨Equiv.swap t.1 t.2.1 i, hm i hi, by simp⟩
  · refine Nat.eq_of_testBit_eq fun i => ?_
    have h1 : S.testBit i = S'.testBit (Equiv.swap t.1 t.2.1 i) := by rw [hs, Equiv.swap_apply_self]
    rw [h1, ← he, Bool.eq_iff_iff, testBit_cone, testBit_cone]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨hm i h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by have := hm _ h1; rwa [Equiv.swap_apply_self] at this, h2⟩

lemma clos_bs {Z : Prop} (hsym : Sym n g) {tw : List Tw} (ht : ∀ t ∈ tw, TwW g n t) {K : ℕ}
    (h : ∀ S < 2 ^ n, Mem K S → Bs G W x n g Z S) : ∀ S < 2 ^ n, Mem (clos tw K) S → Bs G W x n g Z S :=
  clos_sound tw ht (fun t h1 _ _ _ _ hs hB => hB.swap hsym (ht t h1) hs) K h

lemma facts1_sound (hE : Env G W) {Z : Prop} {R : List ℕ} {r : ℕ} (hR : R.length = r)
    (hs : ∀ i j, NA R r i j → NA R r j i)
    (hno : ¬ ∃ h : ℕ → Fin 21, (∀ i < r, ∀ j < r, h i = h j → i = j) ∧
      (∀ i j, NA R r i j → ¬ G.Adj (h i) (h j)) ∧ ∀ i < r, h i ∈ W)
    (hn : n < 20) (es : List EN) : ∀ k ts (K : ℕ → List (List Slot) → Bool),
      (∀ S < 2 ^ n, Mem k S → Bs G W x n g Z S) → facts (pats R r) r false g n es k ts K = true →
        ∃ k' ts', K k' ts' = true ∧ ∀ S < 2 ^ n, Mem k' S → Bs G W x n g Z S := by
  induction es with
  | nil => exact fun k ts K h h1 => ⟨k, ts, h1, h⟩
  | cons y es ih =>
    intro k ts K hI h
    rcases entry_spec (R := R) (n := r) hR hn h with h | ⟨ps, t, E, h⟩
    · exact ih _ _ _ hI h
    generalize y.1 = q at E
    match t, E, h with
    | [], _, h => exact ih _ _ _ hI h
    | [s], E, h =>
      change force _ (fun k' => facts (pats R r) r false g n es k' ts K) = true at h
      rw [force_eq] at h
      refine ih _ _ _ (fun S hS hm => ?_) h
      rcases mem_lor.mp (mem_tag.mp hm) with hm | hm
      · exact hI S hS hm
      intro f hf he
      obtain ⟨tg, e⟩ := E.wf s List.mem_cons_self
      rw [e, Mem, testBit_prod] at hm
      have hq : q = 1 := E.tlen.symm
      subst hq
      refine absurd ?_ hno
      obtain ⟨h, p1, p2, p3⟩ := place hE.tri hs E hf.toBase (v := x) [x] rfl (by simp) (by simp)
        (fun u hu i hi h => by
          rw [List.mem_singleton] at hu; subst hu; exact (hf.mem i hi).2 h.symm)
        (fun u hu w hw h => by
          rw [List.mem_singleton] at hu hw; subst hu hw; exact G.irrefl h)
        (fun s' hs' => by
          obtain rfl : s' = 0 := by omega
          simpa [he] using hm.2)
      refine ⟨h, p1, p2, fun i hi => ?_⟩
      rcases p3 i hi with ⟨p, hp, e⟩ | hm | hm
      · rw [e]; exact (hf.mem p hp).1
      · rw [List.mem_singleton] at hm; rw [hm]; exact hf.xW
      · simp at hm
    | s :: s' :: r', _, h => exact ih _ _ _ hI h

noncomputable def fx (f : ℕ → Fin 21) (x : Fin 21) (n i : ℕ) : Fin 21 := if i < n then f i else x

lemma exr_eq (g : List ℕ) (n S i : ℕ) : exr g n S i = if i = n then S else
    if S.testBit i = true then Nat.lor (minus (nth g i) S) (Nat.pow 2 n) else nth g i := by
  rw [exr, brec_eq, brec_eq, tb_eq]
  by_cases h : i = n
  · rw [if_pos h, if_pos (by rw [h]; exact Nat.beq_refl n)]
  · rw [if_neg h, if_neg (fun hc => h (Nat.eq_of_beq_eq_true hc))]

lemma Pt.adj (hE : Env G W) {f : ℕ → Fin 21} (hf : Pt G W x n g f) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n)
    (h : G.Adj (fx f x n i) (fx f x n j)) : (exr g n (cone G n f x) i).testBit j = true := by
  have hij : i ≠ j := by rintro rfl; exact G.irrefl h
  rw [exr_eq]
  rcases Nat.lt_or_eq_of_le hi with hi' | rfl
  · rw [if_neg hi'.ne]
    simp only [fx, if_pos hi'] at h
    rcases Nat.lt_or_eq_of_le hj with hj' | rfl
    · simp only [if_pos hj'] at h
      have hb : (nth g i).testBit j = true := by
        by_contra hb; exact hf.nadj i hi' j hj' hij (by simpa using hb) h
      split_ifs with hS
      · have : (cone G n f x).testBit j = false := by
          rw [← Bool.not_eq_true, testBit_cone]
          exact fun hc => hE.tri x _ _ (testBit_cone.mp hS).2 hc.2 h
        rw [testBit_lor, testBit_minus, hb, this]; rfl
      · exact hb
    · simp only [lt_irrefl, if_false] at h
      rw [if_pos (testBit_cone.mpr ⟨hi', h.symm⟩), testBit_lor, testBit_pow2]; simp
  · rw [if_pos rfl]
    have hj' : j < i := lt_of_le_of_ne hj hij.symm
    simp only [fx, lt_irrefl, if_false, if_pos hj'] at h
    exact testBit_cone.mpr ⟨hj', h⟩

lemma Pt.all {f : ℕ → Fin 21} (hf : Pt G W x n g f) {y : Fin 21} (hy : y ∈ W) :
    ∃ i ≤ n, fx f x n i = y := by
  by_cases h : y = x
  · exact ⟨n, le_rfl, by simp [fx, h]⟩
  · obtain ⟨i, hi, rfl⟩ := hf.surj y hy h
    exact ⟨i, hi.le, by simp [fx, hi]⟩

lemma Pt.fxW {f : ℕ → Fin 21} (hf : Pt G W x n g f) {i : ℕ} : fx f x n i ∈ W := by
  rw [fx]; split_ifs with h
  exacts [(hf.mem i h).1, hf.xW]

lemma Pt.fxi {f : ℕ → Fin 21} (hf : Pt G W x n g f) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n)
    (h : fx f x n i = fx f x n j) : i = j := by
  simp only [fx] at h
  split_ifs at h with h1 h2 h2
  exacts [hf.inj i h1 j h2 h, absurd h (hf.mem i h1).2, absurd h.symm (hf.mem j h2).2, by omega]

lemma Pt.deg (hE : Env G W) {f : ℕ → Fin 21} (hf : Pt G W x n g f) {i : ℕ} (hi : i ≤ n) :
    G.degree (fx f x n i) ≤ cnt (tb (exr g n (cone G n f x) i)) (n + 1) := by
  have h : G.neighborFinset (fx f x n i) ⊆ ((Finset.range (n + 1)).filter fun j =>
      tb (exr g n (cone G n f x) i) j = true).image (fx f x n) := by
    intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    obtain ⟨j, hj, rfl⟩ := hf.all (hE.dom _ _ hy).2
    refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, rfl⟩
    rw [tb_eq]; exact hf.adj hE hi hj hy
  rw [← SimpleGraph.card_neighborFinset_eq_degree, cnt_eq]
  exact (Finset.card_le_card h).trans Finset.card_image_le

lemma Pt.degx (hE : Env G W) {f : ℕ → Fin 21} (hf : Pt G W x n g f) :
    cnt (tb (cone G n f x)) n = G.degree x := by
  have h : G.neighborFinset x = ((Finset.range n).filter fun j =>
      tb (cone G n f x) j = true).image f := by
    ext y
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_image]
    constructor
    · intro hy
      obtain ⟨j, hj, rfl⟩ := hf.surj y (hE.dom _ _ hy).2 (fun h => G.irrefl (h ▸ hy))
      exact ⟨j, by rw [Finset.mem_filter, Finset.mem_range, tb_eq, testBit_cone]; exact ⟨hj, hj, hy⟩, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      rw [Finset.mem_filter, tb_eq, testBit_cone] at hj
      exact hj.2.2
  rw [← SimpleGraph.card_neighborFinset_eq_degree, h, cnt_eq, Finset.card_image_of_injOn]
  intro i hi j hj h
  simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi hj
  exact hf.inj i hi.1 j hj.1 h

lemma allI_iff (F : ℕ → ℕ → Bool) (l : List ℕ) : ∀ a, allI F l a = true →
    ∀ j < l.length, F (a + j) (l.getD j 0) = true := by
  induction l with
  | nil => intro a _ j hj; simp at hj
  | cons p l ih =>
    intro a h j hj
    rw [show allI F (p :: l) a = Bool.rec false (force (Nat.succ a) (allI F l)) (F a p) from rfl, brec_true,
      force_eq] at h
    cases j with
    | zero => exact h.1
    | succ j =>
      have := ih _ h.2 j (by simpa using hj)
      rw [show a + (j + 1) = Nat.succ a + j by omega]
      simpa using this

lemma rows_length (M n : ℕ) : (rowsOf M n).length = n := by
  have : ∀ k M, ((Nat.rec (fun _ => []) (fun _ ih G =>
      Nat.land G (Nat.sub (Nat.pow 2 n) 1) :: force (Nat.shiftRight G n) ih) k : ℕ → List ℕ) M).length = k := by
    intro k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro M
      change (_ :: force (Nat.shiftRight M n) _).length = _
      rw [force_eq, List.length_cons, ih]
  exact this n M

lemma testBit_nb2 (X : List ℕ) (r i : ℕ) (k : ℕ) : ∀ b < k, r.testBit b = true → (nth X b).testBit i = true →
    (nb2 X r k).testBit i = true := by
  induction k with
  | zero => intro b hb; omega
  | succ k ih =>
    intro b hb h1 h2
    rw [show nb2 X r (k + 1) = Bool.rec (nb2 X r k) (Nat.lor (nb2 X r k) (nth X k)) (tb r k) from rfl, brec_eq,
      tb_eq]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb with h | rfl
    · split_ifs
      · rw [testBit_lor, ih b h h1 h2]; rfl
      · exact ih b h h1 h2
    · rw [if_pos h1, testBit_lor, h2, Bool.or_true]

lemma okS_sound (hE : Env G W) {f : ℕ → Fin 21} (hf : Pt G W x n g f) : okS g n (cone G n f x) = true := by
  rw [okS, force_eq, allB_iff]
  intro a ha
  rw [brec_eq]
  split_ifs with haS
  swap; · rfl
  rw [force_eq, brec_eq]
  split_ifs
  · rfl
  rw [tb_eq] at haS
  have hex : exr g n (cone G n f x) a = Nat.lor (minus (nth g a) (cone G n f x)) (Nat.pow 2 n) := by
    rw [exr_eq, if_neg ha.ne, if_pos haS]
  have hr : ∀ k < n, (exr g n (cone G n f x) a).testBit k = true →
      (minus (nth g a) (cone G n f x)).testBit k = true := by
    intro k hk h
    rw [hex, testBit_lor, testBit_pow2, decide_eq_false hk.ne', Bool.or_false] at h
    exact h
  rw [force_eq, brec_true]
  refine ⟨(Nat.beq_eq).mpr (Nat.eq_of_testBit_eq fun b => ?_), Nat.ble_eq.mpr ?_⟩
  · rw [testBit_land, show Nat.sub (Nat.pow 2 n) 1 = 2 ^ n - 1 from rfl, Nat.testBit_two_pow_sub_one]
    by_cases hb : b < n
    · rw [decide_eq_true hb, Bool.and_true, testBit_lor, testBit_lor]
      by_cases hbS : (cone G n f x).testBit b = true
      · rw [hbS]; simp
      by_cases h : G.Adj (fx f x n a) (fx f x n b)
      · rw [hr b hb (hf.adj hE ha.le hb.le h)]; simp
      obtain ⟨z, h3, h4⟩ := hE.sat _ (hf.fxW (i := a)) _ (hf.fxW (i := b))
        (fun h => hbS (hf.fxi ha.le hb.le h ▸ haS)) h
      obtain ⟨k, hk, rfl⟩ := hf.all (hE.dom _ _ h3).2
      have h5 := hf.adj hE hb.le hk h4
      rw [exr_eq, if_neg hb.ne, if_neg hbS] at h5
      have h6 := hf.adj hE hk hb.le h4.symm
      rcases Nat.lt_or_eq_of_le hk with hk | rfl
      · have h7 := hr k hk (hf.adj hE ha.le hk.le h3)
        have h8 : ¬ (cone G n f x).testBit k = true := fun h => by simp [testBit_minus, h] at h7
        rw [exr_eq, if_neg hk.ne, if_neg h8] at h6
        rw [testBit_nb2 g _ b n k hk h7 h6]
        rfl
      · rw [exr_eq, if_pos rfl] at h6
        exact absurd h6 hbS
    · rw [decide_eq_false hb, Bool.and_false]
  · have h1 := (hf.min _ hf.fxW).trans (hf.deg hE ha.le)
    rw [← hf.degx hE] at h1
    refine h1.trans ?_
    rw [show cnt (tb (exr g n (cone G n f x) a)) (n + 1) = Bool.rec (cnt (tb (exr g n (cone G n f x) a)) n)
      (Nat.succ (cnt (tb (exr g n (cone G n f x) a)) n)) (tb (exr g n (cone G n f x) a) n) from rfl]
    have h2 : cnt (tb (exr g n (cone G n f x) a)) n ≤ cnt (tb (minus (nth g a) (cone G n f x))) n := by
      rw [cnt_eq, cnt_eq]
      refine Finset.card_le_card fun k hk => ?_
      rw [Finset.mem_filter, Finset.mem_range, tb_eq] at hk ⊢
      exact ⟨hk.1, hr k hk.1 hk.2⟩
    rw [brec_eq]
    split_ifs
    exacts [Nat.succ_le_succ h2, h2.trans (Nat.le_succ _)]

lemma fits_sound (hE : Env G W) {f : ℕ → Fin 21} (hf : Pt G W x n g f) {X : List ℕ} {M D : ℕ}
    {K : ℕ → Bool} {L : List ℕ} (hn : n < 19)
    (hM : M ≠ 0 → M ∈ L) (h : fits g n (cone G n f x) X M D K = true) : Goal G W (n + 1) L := by
  rw [fits, nfN_eq, nfN_eq, brec_eq] at h
  generalize iso X (pats (rowsOf M (Nat.succ n)) (Nat.succ n)) (Nat.succ n) D = z at h
  obtain ⟨e, D'⟩ := z
  split_ifs at h with h0
  have hM := hM fun h => h0 (by rw [h]; rfl)
  dsimp only at h
  rw [nfN_eq, brec_true, brec_true, brec_true, force_eq] at h
  obtain ⟨h1, h2, h3, -⟩ := h
  generalize hps : digits (Nat.succ n) (Nat.succ n) e = ps at h1 h2 h3
  have hlen : ps.length = n + 1 := by rw [← hps, digits_length]
  rw [allN_iff] at h1
  have hnd := (distinct_spec ps 0 h2).1
  have hmem : ∀ i < n + 1, ps.getD i 0 ∈ ps := fun i hi => by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  have hle : ∀ i < n + 1, ps.getD i 0 ≤ n := fun i hi => Nat.ble_eq.mp (h1 _ (hmem i hi))
  have h3 := allI_iff _ ps 0 h3
  refine ⟨M, hM, fun i => fx f x n (ps.getD i 0), ⟨?_, ?_⟩, fun i _ => hf.fxW⟩
  · intro i hi j hj h
    have := hf.fxi (hle i hi) (hle j hj) h
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at this
    exact (List.Nodup.getElem_inj_iff hnd).mp this
  · intro i hi j hj hij hb ha
    have h4 := hf.adj hE (hle j hj) (hle i hi) ha.symm
    have h5 := Nat.eq_of_beq_eq_true (h3 j (by omega))
    have hR := rows_length M (n + 1)
    obtain ⟨p1, p2⟩ := pats_getD (rowsOf M (n + 1)) (n + 1)
    have h6 : (blk (spread (pats (rowsOf M (n + 1)) (n + 1)) ps) (0 + j)).testBit (ps.getD i 0) = true := by
      rw [testBit_blk _ _ _ (by have := hle i hi; omega), Nat.zero_add]
      refine testBit_spread _ ps i (20 * j) (by omega) (by omega) ?_
      rw [p2 i (by omega)]
      exact testBit_patOf _ i (n + 1) j hj hij.symm (by rw [← nth_eq]; exact hb)
    have h7 := congrArg (fun z => Nat.testBit z (ps.getD i 0)) h5
    simp only [testBit_land] at h7
    rw [h6, h4] at h7
    simp at h7

lemma fits_next {g : List ℕ} {n S : ℕ} {X : List ℕ} {M D : ℕ} {K : ℕ → Bool} (h : fits g n S X M D K = true) :
    ∃ D', K D' = true := by
  rw [fits, nfN_eq, nfN_eq, brec_eq] at h
  generalize iso X (pats (rowsOf M (Nat.succ n)) (Nat.succ n)) (Nat.succ n) D = z at h
  obtain ⟨e, D'⟩ := z
  split_ifs at h
  dsimp only at h
  rw [nfN_eq, brec_true, brec_true, brec_true] at h
  exact ⟨D', h.2.2.2⟩

lemma tok_sound (hE : Env G W) {L : List ℕ} {S D : ℕ} {K : ℕ → Bool} (hn : n < 19)
    (h : tok g n L S D K = true) : Bs G W x n g (Goal G W (n + 1) L) S ∧ ∃ D', K D' = true := by
  rw [tok, brec_eq, nfN_eq] at h
  split_ifs at h with h0
  · rw [cut, force_eq, force_eq, force_eq] at h
    refine ⟨fun f hf he => ?_, fits_next h⟩
    subst he
    refine fits_sound hE hf hn (fun h0 => ?_) h
    rw [nth_eq] at h0 ⊢
    by_cases hl : Nat.mod D 400 < L.length
    · rw [List.getD_eq_getElem _ _ hl]; exact List.getElem_mem _
    · exact absurd (List.getD_eq_default _ _ (Nat.not_lt.mp hl)) h0
  · refine ⟨fun f hf he => absurd ?_ h0, D, h⟩
    subst he
    exact okS_sound hE hf

lemma loopE_sound (hE : Env G W) (hsym : Sym n g) {L : List ℕ} {tw : List Tw} (ht : ∀ t ∈ tw, TwW g n t)
    (hn : n < 19) (k : ℕ) : ∀ c D, loopE g n L tw k c D = true →
      ∀ S < 2 ^ n, Mem c S → Bs G W x n g (Goal G W (n + 1) L) S := by
  induction k with
  | zero => intro c D h; exact absurd h Bool.false_ne_true
  | succ k ih =>
    intro c D h S hS hm
    rw [show loopE g n L tw (k + 1) c D = Bool.rec
      (force (top c) fun S => tok g n L S D fun D' => force (Nat.xor (minus c (orb tw S))
        (Nat.mod (Nat.mul S 0x9e3779b97f4a7c15) E64)) fun c' => loopE g n L tw k c' D') true (Nat.ble c 18446744073709551615) from rfl, brec_eq] at h
    split_ifs at h with h0
    · exfalso
      have h1 : 2 ^ (S + 64) ≤ c := Nat.ge_two_pow_of_testBit hm
      have h2 : 2 ^ 64 ≤ 2 ^ (S + 64) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : c ≤ 18446744073709551615 := Nat.ble_eq.mp h0
      norm_num at h2
      omega
    rw [force_eq] at h
    generalize top c = S0 at h
    obtain ⟨h1, D', h2⟩ := tok_sound (x := x) hE hn h
    rw [force_eq] at h2
    by_cases ho : Mem (orb tw S0) S
    · refine clos_bs hsym ht (fun S' _ hS' => ?_) S hS ho
      rw [mem_lor, Mem, Mem, testBit_low, testBit_pow2, decide_eq_true_eq] at hS'
      rcases hS' with hS' | hS'
      · obtain rfl : S0 = S' := by have : S0 + 64 = S' + 64 := hS'; omega
        exact h1
      · simp at hS'
    · exact ih _ _ h2 S hS (mem_tag.mpr (mem_minus.mpr ⟨hm, ho⟩))

lemma sizes_conv (i : ℕ) : ∀ j S, (nth (sizes i) j).testBit S = true → S < 2 ^ i ∧ cnt (tb S) i = j := by
  have aux : ∀ (p : ℕ) (l : List ℕ) (prev : ℕ), ∀ j,
      nth ((List.rec (fun _ => []) (fun x _ ih prev => Nat.lor x (Nat.shiftLeft prev p) :: ih x) l :
        ℕ → List ℕ) prev) j = if j < l.length then Nat.lor (nth l j) (Nat.shiftLeft (nth (prev :: l) j) p)
          else 0 := by
    intro p l
    induction l with
    | nil => exact fun prev j => rfl
    | cons x l ih =>
      intro prev j
      cases j with
      | zero => rfl
      | succ j =>
        refine (ih x j).trans ?_
        simp only [List.length_cons, Nat.add_lt_add_iff_right]
        rfl
  induction i with
  | zero =>
    intro j S h
    match j, h with
    | 0, h =>
      rw [show nth (sizes 0) 0 = 2 ^ 0 from rfl, Nat.testBit_two_pow, decide_eq_true_eq] at h
      exact ⟨by rw [← h]; norm_num, rfl⟩
    | 1, h | 2, h | 3, h | 4, h | 5, h | 6, h | 7, h => exact absurd h (by rw [show nth (sizes 0) _ = 0 from rfl]; simp)
    | j + 8, h => exact absurd h (by rw [show nth (sizes 0) (j + 8) = 0 from rfl]; simp)
  | succ i ih =>
    intro j S h
    have e : sizes (i + 1) = (List.rec (fun _ => []) (fun x _ ih prev =>
        Nat.lor x (Nat.shiftLeft prev (Nat.pow 2 i)) :: ih x) (sizes i) : ℕ → List ℕ) 0 := by
      rw [show sizes (i + 1) = force (Nat.pow 2 i) fun p =>
        nfN ((List.rec (fun _ => []) (fun x _ ih prev => Nat.lor x (Nat.shiftLeft prev p) :: ih x)
          (sizes i) : ℕ → List ℕ) 0) fun l => l from rfl, force_eq, nfN_eq]
    rw [e, aux] at h
    split_ifs at h
    swap
    · simp at h
    rw [testBit_lor, testBit_shl, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [show cnt (tb S) (i + 1) = Bool.rec (cnt (tb S) i) (Nat.succ (cnt (tb S) i)) (tb S i) from rfl,
      brec_eq, tb_eq, pow_succ]
    rcases h with h | ⟨h1, h⟩
    · obtain ⟨h1, h2⟩ := ih j S h
      rw [if_neg (by rw [Nat.testBit_lt_two_pow h1]; simp)]
      exact ⟨by omega, h2⟩
    · cases j with
      | zero => exact absurd h (by simp [nth])
      | succ j =>
        obtain ⟨h2, h3⟩ := ih j _ h
        obtain ⟨T, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ^ i ≤ S from h1)
        rw [show 2 ^ i + T - Nat.pow 2 i = T by change 2 ^ i + T - 2 ^ i = T; omega] at h2 h3
        rw [if_pos (by rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow h2]; rfl)]
        have hc : cnt (tb (2 ^ i + T)) i = cnt (tb T) i := by
          rw [cnt_eq, cnt_eq]
          congr 1
          refine Finset.filter_congr fun x hx => ?_
          rw [tb_eq, tb_eq, Nat.testBit_two_pow_add_gt (Finset.mem_range.mp hx)]
        exact ⟨by omega, by rw [hc, h3]⟩

lemma szUnion_conv {i lo S : ℕ} (hi : ℕ) (h : (szUnion (sizes i) lo hi).testBit S = true) :
    lo ≤ cnt (tb S) i := by
  induction hi with
  | zero => exact absurd h (by simp [szUnion])
  | succ hi ih =>
    rw [show szUnion (sizes i) lo (hi + 1) = Bool.rec (szUnion (sizes i) lo hi)
      (Nat.lor (szUnion (sizes i) lo hi) ((sizes i).getD hi 0)) (Nat.ble lo hi) from rfl, brec_eq] at h
    split_ifs at h with hl
    · rw [testBit_lor, Bool.or_eq_true, ← nth_eq] at h
      rcases h with h | h
      · exact ih h
      · rw [(sizes_conv i hi S h).2]; exact Nat.ble_eq.mp hl
    · exact ih h

lemma mem_shl {A S : ℕ} : Mem (Nat.shiftLeft A 64) S ↔ A.testBit S = true := by
  rw [Mem, testBit_shl, Nat.add_sub_cancel]; simp

lemma Pt.start (hE : Env G W) {f : ℕ → Fin 21} (hf : Pt G W x n g f) :
    Mem (degs (sizes n) g n n (closed g n n
      (Nat.lor 18446744073709551615 (Nat.shiftLeft (szUnion (sizes n) 0 7) 64)))) (cone G n f x) := by
  have hc := hf.degx hE
  have h6 : G.degree x ≤ 6 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine hE.n7 _ (fun y hy => (hE.dom _ _ ((SimpleGraph.mem_neighborFinset _ _ _).mp hy)).2) ?_
    intro a ha b hb
    rw [SimpleGraph.mem_neighborFinset] at ha hb
    exact hE.tri x a b ha hb
  have h0 : Mem (closed g n n (Nat.lor 18446744073709551615 (Nat.shiftLeft (szUnion (sizes n) 0 7) 64)))
      (cone G n f x) := by
    refine closed_spec n _ (mem_lor.mpr (Or.inr (mem_shl.mpr ?_))) fun y hy hb => ?_
    · exact szUnion_spec (sizes n) 0 7 (cnt (tb (cone G n f x)) n) (by omega) (by omega) _
        ((sizes_spec n).2 (cnt (tb (cone G n f x)) n) (by omega) _ (cone_lt _ _ _ _) rfl)
    have h3 : ¬ G.Adj x (f y) := by
      intro h
      have := hb y hy (by rw [testBit_lor, testBit_pow2]; simp)
      rw [testBit_cone.mpr ⟨hy, h⟩, Nat.zero_testBit] at this
      exact absurd this (by simp)
    obtain ⟨z, h4, h5⟩ := hE.sat x hf.xW (f y) (hf.mem y hy).1 (hf.mem y hy).2.symm h3
    obtain ⟨k, hk, rfl⟩ := hf.surj z (hE.dom _ _ h4).2 (fun h => G.irrefl (h ▸ h4))
    have h6 : (nth g y).testBit k = true := by
      by_contra h
      exact hf.nadj y hy k hk (fun h' => G.irrefl (h' ▸ h5)) (by simpa using h) h5
    have := hb k hk (by rw [testBit_lor, h6, Bool.true_or])
    rw [testBit_cone.mpr ⟨hk, h4⟩, Nat.zero_testBit] at this
    exact absurd this (by simp)
  have key : ∀ k ≤ n, ∀ c, Mem c (cone G n f x) → Mem (degs (sizes n) g n k c) (cone G n f x) := by
    intro k
    induction k with
    | zero => exact fun _ c h => h
    | succ i ih =>
      intro hi c h
      have hin : i < n := by omega
      rw [show degs (sizes n) g n (i + 1) c = force (cnt (tb (nth g i)) n) fun r =>
        force (Nat.shiftLeft (szUnion (sizes n) (Nat.succ r) 7) 64) fun G1 =>
        force (Nat.shiftLeft (szUnion (sizes n) (Nat.succ (Nat.succ r)) 7) 64) fun G2 =>
        force (minus c (Nat.land G1 (prod 0 (Nat.pow 2 i) 0 n))) fun c1 =>
        force (minus c1 (Nat.land G2 (prod 0 (Nat.pow 2 i) (Nat.pow 2 i) n))) (degs (sizes n) g n i)
        from rfl]
      simp only [force_eq]
      have hd : G.degree x ≤ cnt (tb (nth g i)) n + if G.Adj x (f i) then 1 else 0 := by
        refine (hf.min _ (hf.mem i hin).1).trans ?_
        have hsub : G.neighborFinset (f i) ⊆ (((Finset.range n).filter fun j =>
            tb (nth g i) j = true).image f) ∪ (if G.Adj x (f i) then {x} else ∅) := by
          intro y hy
          rw [SimpleGraph.mem_neighborFinset] at hy
          by_cases hyx : y = x
          · subst hyx
            rw [if_pos hy.symm]; simp
          · obtain ⟨j, hj, rfl⟩ := hf.surj y (hE.dom _ _ hy).2 hyx
            refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, ?_, rfl⟩)
            rw [Finset.mem_filter, Finset.mem_range, tb_eq]
            refine ⟨hj, ?_⟩
            by_contra hb
            exact hf.nadj i hin j hj (by rintro rfl; exact G.irrefl hy) (by simpa using hb) hy
        rw [← SimpleGraph.card_neighborFinset_eq_degree, cnt_eq]
        refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
        refine Nat.add_le_add Finset.card_image_le ?_
        split_ifs <;> simp
      rw [← hc] at hd
      refine ih (by omega) _ (mem_minus.mpr ⟨mem_minus.mpr ⟨h, fun h1 => ?_⟩, fun h1 => ?_⟩)
      · obtain ⟨h2, h3⟩ := mem_land.mp h1
        have h4 := szUnion_conv 7 (mem_shl.mp h2)
        rw [Mem, testBit_prod] at h3
        have h5 := h3.2 i hin (by rw [testBit_pow2]; simp)
        rw [Nat.zero_testBit, ← Bool.not_eq_true, testBit_cone] at h5
        rw [if_neg (fun h => h5 ⟨hin, h⟩)] at hd
        have : cnt (tb (nth g i)) n + 1 ≤ cnt (tb (cone G n f x)) n := h4
        omega
      · obtain ⟨h2, h3⟩ := mem_land.mp h1
        have h4 : cnt (tb (nth g i)) n + 1 + 1 ≤ cnt (tb (cone G n f x)) n := szUnion_conv 7 (mem_shl.mp h2)
        split_ifs at hd <;> omega
  exact key n le_rfl _ h0

lemma na10 : ∀ i j, NA TR 10 i j → NA TR 10 j i := by
  have key : ∀ i < 10, ∀ j < 10, (TR.getD i 0).testBit j = (TR.getD j 0).testBit i := by decide
  rintro i j ⟨h1, h2, h3, h4⟩
  exact ⟨h2, h1, h3.symm, by rw [← key i h1 j h2]; exact h4⟩

lemma na7 (i j : ℕ) (hi : i < 7) (hj : j < 7) (hij : i ≠ j) : NA R7 7 i j := by
  refine ⟨hi, hj, hij, ?_⟩
  have : ∀ i < 7, R7.getD i 0 = 0 := by decide
  rw [this i hi, Nat.zero_testBit]

lemma Env.no7 (hE : Env G W) : ¬ ∃ h : ℕ → Fin 21, (∀ i < 7, ∀ j < 7, h i = h j → i = j) ∧
    (∀ i j, NA R7 7 i j → ¬ G.Adj (h i) (h j)) ∧ ∀ i < 7, h i ∈ W := by
  rintro ⟨h, h1, h2, h3⟩
  have := hE.n7 ((Finset.range 7).image h) (by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      exact h3 i (Finset.mem_range.mp hi)) (by
      intro a ha b hb
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
      by_cases hij : i = j
      · subst hij; exact G.irrefl
      · exact h2 i j (na7 i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij))
  rw [Finset.card_image_of_injOn] at this
  · simp at this
  · intro i hi j hj h
    exact h1 i (by simpa using hi) j (by simpa using hj) h

lemma ext_sound (hE : Env G W) (hn : n < 19) {L : List ℕ}
    {Tb : Tab} {M N : ℕ} (h : ext Tb n L (sizes n) (pats (TR.take 10) 10) (pats R7 7) (Nat.lor 18446744073709551615
      (Nat.shiftLeft (szUnion (sizes n) 0 7) 64)) M N = true) {f : ℕ → Fin 21}
    (hf : Pt G W x n (rowsOf M n) f) : Goal G W (n + 1) L := by
  rw [ext] at h
  generalize readG Tb M n N = z at h
  obtain ⟨gs, D⟩ := z
  dsimp only at h
  rw [nfN_eq, brec_true] at h
  obtain ⟨hsym, h⟩ := h
  have hsym := symB_sound hsym
  obtain ⟨tw, h1, h2⟩ := twins_sound n le_rfl [] (by simp) h
  have hE10 := hE.n10
  obtain ⟨k1, ts, h3, h4⟩ := facts1_sound (x := x) (g := rowsOf M n) (Z := Goal G W (n + 1) L) hE
    (R := TR.take 10) (r := 10) rfl (by
      intro i j h
      have ht : ∀ i < 10, (TR.take 10).getD i 0 = TR.getD i 0 := by decide
      have := na10 i j ⟨h.1, h.2.1, h.2.2.1, by rw [← ht i h.1]; exact h.2.2.2⟩
      exact ⟨this.1, this.2.1, this.2.2.1, by rw [ht j h.2.1]; exact this.2.2.2⟩) (by
      rintro ⟨h, p1, p2, p3⟩
      refine hE10 ⟨h, p1, fun i j hij => p2 i j ⟨hij.1, hij.2.1, hij.2.2.1, ?_⟩, p3⟩
      have : ∀ i < 10, (TR.take 10).getD i 0 = TR.getD i 0 := by decide
      rw [this i hij.1]; exact hij.2.2.2) (by omega) gs.1 0 [] _ (fun S _ h => by simp [Mem] at h) h1
  obtain ⟨k2, ts2, h5, h6⟩ := facts1_sound (x := x) (g := rowsOf M n) (Z := Goal G W (n + 1) L) hE
    (R := R7) (r := 7) rfl (fun i j h => na7 j i h.2.1 h.1 h.2.2.1.symm) hE.no7 (by omega) gs.2 k1 [] _ h4 h3
  rw [force_eq, force_eq, force_eq] at h5
  by_cases hk : Mem (clos tw k2) (cone G n f x)
  · exact clos_bs hsym h2 h6 _ (cone_lt _ _ _ _) hk f hf rfl
  · exact loopE_sound hE hsym h2 hn 5000 _ _ h5 _ (cone_lt _ _ _ _)
      (mem_minus.mpr ⟨hf.start hE, hk⟩) f hf rfl

end

lemma run_sound {p : ℕ → ℕ → Bool} (c : ℕ) : ∀ L D, run p c L D = true →
    ∀ j < c, ∃ N, p (L.getD j 0) N = true := by
  induction c with
  | zero => intro L D _ j hj; omega
  | succ c ih =>
    intro L D h j hj
    match L, D, h with
    | [], _, h => exact absurd h Bool.false_ne_true
    | _ :: _, [], h => exact absurd h Bool.false_ne_true
    | G :: L, N :: D, h =>
      have h2 := brec_true.mp (show (Bool.rec false (run p c L D) (force G fun G => p G N) : Bool) = true from h)
      cases j with
      | zero => exact ⟨N, by simpa using h2.1⟩
      | succ j => simpa using ih L D h2.2 j (by omega)

lemma dropL_getD (a : ℕ) (L : List ℕ) (j : ℕ) : (dropL a L).getD j 0 = L.getD (a + j) 0 := by
  have h : dropL a L = L.drop a := by
    induction a with
    | zero => rfl
    | succ a ih =>
      rw [show dropL (a + 1) L = List.rec [] (fun _ r _ => r) (dropL a L) from rfl, ih, ← List.tail_drop]
      cases L.drop a <;> rfl
  rw [h, List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]

def Rng (p : ℕ → Prop) (L : List ℕ) (a b : ℕ) : Prop := ∀ i, a ≤ i → i < b → p (L.getD i 0)

theorem Rng.trans {p : ℕ → Prop} {L : List ℕ} {a b c : ℕ} (h : Rng p L a b) (h' : Rng p L b c) : Rng p L a c :=
  fun i h1 h2 => by
  by_cases hb : i < b
  exacts [h i h1 hb, h' i (by omega) h2]

theorem Rng.mem {p : ℕ → Prop} {L : List ℕ} {c : ℕ} (h : Rng p L 0 c) (hl : L.length = c) : ∀ M ∈ L, p M := by
  intro M hM
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hM
  rw [← List.getD_eq_getElem _ 0 hi]
  exact h i (Nat.zero_le _) (hl ▸ hi)

lemma rng_run {p : ℕ → ℕ → Bool} {q : ℕ → Prop} (hq : ∀ M N, p M N = true → q M) {a c : ℕ} {L D : List ℕ}
    (h : run p c (dropL a L) (dropL a D) = true) : Rng q L a (a + c) := by
  intro i h1 h2
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨N, h3⟩ := run_sound c _ _ h j (by omega)
  rw [dropL_getD] at h3
  exact hq _ N h3

def Done (Tb : Tab) (n : ℕ) (L : List ℕ) (M : ℕ) : Prop := ∃ N, ext Tb n L (sizes n) (pats (TR.take 10) 10)
  (pats R7 7) (Nat.lor 18446744073709551615 (Nat.shiftLeft (szUnion (sizes n) 0 7) 64)) M N = true

theorem exts_done {Tb : Tab} {n a c : ℕ} {L L0 D : List ℕ} (h : exts Tb n L L0 D a c = true) :
    Rng (Done Tb n L) L0 a (a + c) := by
  rw [exts, nfN_eq, nfN_eq, nfN_eq, force_eq, nfN_eq] at h
  exact rng_run (fun M N h => ⟨N, h⟩) h

def Cov (n : ℕ) (L : List ℕ) : Prop := ∀ (G : SimpleGraph (Fin 21)) (W : Finset (Fin 21)), W.card = n → Tri G →
  (¬ ∃ h : ℕ → Fin 21, (∀ i < 10, ∀ j < 10, h i = h j → i = j) ∧
    (∀ i j, NA TR 10 i j → ¬ G.Adj (h i) (h j)) ∧ ∀ i < 10, h i ∈ W) →
  (∀ J ⊆ W, (∀ a ∈ J, ∀ b ∈ J, ¬ G.Adj a b) → J.card ≤ 6) → Goal G W n L

lemma cov_one : Cov 1 [0] := by
  intro G W hW _ _ _
  obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hW
  refine ⟨0, by simp, fun _ => y, ⟨fun i hi j hj _ => by omega, fun i hi j hj hij => absurd hij (by omega)⟩,
    fun i _ => by simp⟩

theorem cov_step {Tb : Tab} {n c : ℕ} {L0 L : List ℕ} (hn : n < 19) (hl : L0.length = c) (h : Rng (Done Tb n L) L0 0 c)
    (hc : Cov n L0) :
    Cov (n + 1) L := by
  intro G0 W hW htri h10 h7
  let P : SimpleGraph (Fin 21) → Prop := fun K => Tri K ∧ (∀ a b, K.Adj a b → a ∈ W ∧ b ∈ W) ∧
    ∀ a ∈ W, ∀ b ∈ W, G0.Adj a b → K.Adj a b
  let K0 : SimpleGraph (Fin 21) := SimpleGraph.mk (fun a b => G0.Adj a b ∧ a ∈ W ∧ b ∈ W)
    ⟨fun a b h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩ ⟨fun a h => G0.irrefl h.1⟩
  have hK0 : P K0 := ⟨fun x y z h1 h2 h3 => htri x y z h1.1 h2.1 h3.1, fun a b h => h.2,
    fun a ha b hb h => ⟨h, ha, hb⟩⟩
  obtain ⟨K, hK, hmax⟩ := Finite.exists_le_maximal (p := P) hK0
  obtain ⟨⟨k1, k2, k3⟩, hmax⟩ := hmax
  have hE : Env K W := by
    refine ⟨k1, k2, fun a ha b hb hab hn => ?_, ?_, ?_⟩
    · by_contra hno
      push Not at hno
      have hP : P (K ⊔ SimpleGraph.edge a b) := by
        refine ⟨?_, ?_, fun x hx y hy h => Or.inl (k3 x hx y hy h)⟩
        · intro x y z h1 h2 h3
          simp only [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at h1 h2 h3
          have hno' : ∀ z, K.Adj a z → K.Adj b z → False := hno
          have s := fun x y => K.adj_comm x y
          rcases h1 with h1 | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, h1'⟩ <;>
          rcases h2 with h2 | ⟨⟨h2a, h2b⟩ | ⟨h2a, h2b⟩, h2'⟩ <;>
          rcases h3 with h3 | ⟨⟨h3a, h3b⟩ | ⟨h3a, h3b⟩, h3'⟩ <;> subst_vars <;>
          first
            | exact k1 _ _ _ h1 h2 h3
            | exact (K.irrefl h1).elim
            | exact (K.irrefl h2).elim
            | exact (K.irrefl h3).elim
            | exact absurd rfl ‹_›
            | exact hno' _ (by assumption) (by assumption)
            | exact hno' _ ((s _ _).mp (by assumption)) (by assumption)
            | exact hno' _ (by assumption) ((s _ _).mp (by assumption))
            | exact hno' _ ((s _ _).mp (by assumption)) ((s _ _).mp (by assumption))
        · intro x y h
          simp only [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at h
          rcases h with h | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
          exacts [k2 x y h, ⟨ha, hb⟩, ⟨hb, ha⟩]
      have := hmax hP le_sup_left (show (K ⊔ SimpleGraph.edge a b).Adj a b by
        simp [SimpleGraph.sup_adj, SimpleGraph.edge_adj, hab])
      exact hn this
    · rintro ⟨h, p1, p2, p3⟩
      exact h10 ⟨h, p1, fun i j hij ha => p2 i j hij (k3 _ (p3 i hij.1) _ (p3 j hij.2.1) ha), p3⟩
    · exact fun J hJ hi => h7 J hJ fun a ha b hb h => hi a ha b hb (k3 a (hJ ha) b (hJ hb) h)
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image W (fun v => K.degree v)
    (Finset.card_pos.mp (by omega))
  obtain ⟨M, hM, f, hf, hfW⟩ := hc K (W.erase x) (by rw [Finset.card_erase_of_mem hx]; omega) k1
    (fun ⟨h, p1, p2, p3⟩ => hE.n10 ⟨h, p1, p2, fun i hi => Finset.mem_of_mem_erase (p3 i hi)⟩)
    (fun J hJ => hE.n7 J (hJ.trans (Finset.erase_subset _ _)))
  obtain ⟨N, hext⟩ := h.mem hl M hM
  have hPt : Pt K W x n (rowsOf M n) f := by
    refine ⟨hf, fun i hi => ⟨Finset.mem_of_mem_erase (hfW i hi), Finset.ne_of_mem_erase (hfW i hi)⟩, hx, ?_, hmin⟩
    intro z hz hzx
    have : (Finset.range n).image f = W.erase x := by
      refine Finset.eq_of_subset_of_card_le (fun w hw => ?_) ?_
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
        exact hfW i (Finset.mem_range.mp hi)
      · rw [Finset.card_image_of_injOn, Finset.card_range, Finset.card_erase_of_mem hx]
        · omega
        · intro i hi j hj h
          exact hf.inj i (by simpa using hi) j (by simpa using hj) h
    obtain ⟨i, hi, e⟩ := Finset.mem_image.mp (this ▸ Finset.mem_erase.mpr ⟨hzx, hz⟩ : z ∈ (Finset.range n).image f)
    exact ⟨i, Finset.mem_range.mp hi, e⟩
  obtain ⟨M', hM', h', hb, hw⟩ := ext_sound hE hn hext hPt
  exact ⟨M', hM', h', ⟨hb.inj, fun i hi j hj hij hbit ha =>
    hb.nadj i hi j hj hij hbit (k3 _ (hw i hi) _ (hw j hj) ha)⟩, hw⟩

noncomputable def segR (Tb : Tab) (m d : ℕ) (L D : List ℕ) (a c : ℕ) : Bool :=
  run (fun G N => Prod.rec (fun gs N => cut N (Nat.succ m) fun x D => seg m d G gs x [] [] false D) (readG Tb G m N)) c
    (dropL a L) (dropL a D)

def NoCfg (m d G0 : ℕ) : Prop := ∀ (G : SimpleGraph (Fin 21)) (v : Fin 21), Ctx G v d → G.degree v = d →
  ∀ f, ¬ Cfg G v m (rowsOf G0 m) f

theorem segR_sound {Tb : Tab} {m d a c : ℕ} {L D : List ℕ} (hm : m < 20) (hd : 0 < d)
    (h : segR Tb m d L D a c = true) : Rng (NoCfg m d) L a (a + c) := by
  refine rng_run (fun G N h => ?_) h
  generalize readG Tb G m N = z at h
  obtain ⟨gs, N⟩ := z
  dsimp only at h
  rw [cut, force_eq, force_eq] at h
  exact fun K v hK hdeg f => seg_done hm hd h K v hK hdeg f

theorem chain_step {m d G0 x D : ℕ} {gs : GS} {ex ks : List ℕ} (hm : m < 20) (hd : 0 < d)
    (h : seg m d G0 gs x ex ks true D = true)
    (hr : ∀ (G : SimpleGraph (Fin 21)) (v : Fin 21), Ctx G v d → G.degree v = d →
      ∀ f, Cfg G v m (rowsOf G0 m) f → ¬ Av G v m (rowsOf G0 m) f (ex ++ ks)) :
    ∀ (G : SimpleGraph (Fin 21)) (v : Fin 21), Ctx G v d → G.degree v = d →
      ∀ f, Cfg G v m (rowsOf G0 m) f → ¬ Av G v m (rowsOf G0 m) f ex := by
  intro G v hG hdeg f hf hex
  refine hr G v hG hdeg f hf fun u hu S hS => ?_
  rcases List.mem_append.mp hS with hS | hS
  exacts [hex u hu S hS, (seg_sound hm hd h G v hG hdeg f hf hex).1 u hu S hS]

theorem chain_last {m d G0 x D : ℕ} {gs : GS} {ex : List ℕ} (hm : m < 20) (hd : 0 < d)
    (h : seg m d G0 gs x ex [] false D = true) (G : SimpleGraph (Fin 21)) (v : Fin 21) (hG : Ctx G v d)
    (hdeg : G.degree v = d) (f : ℕ → Fin 21) (hf : Cfg G v m (rowsOf G0 m) f) :
    ¬ Av G v m (rowsOf G0 m) f ex := fun hex =>
  absurd (seg_sound hm hd h G v hG hdeg f hf hex).2 (by simp)

theorem chain_done {m d G0 : ℕ} (h : ∀ (G : SimpleGraph (Fin 21)) (v : Fin 21), Ctx G v d → G.degree v = d →
      ∀ f, Cfg G v m (rowsOf G0 m) f → ¬ Av G v m (rowsOf G0 m) f []) : NoCfg m d G0 :=
  fun G v hG hdeg f hf => h G v hG hdeg f hf fun _ _ _ hS => by simp at hS

theorem rng_one {p : ℕ → Prop} {a N : ℕ} {L : List ℕ} (hN : L.getD a 0 = N) (h : p N) : Rng p L a (a + 1) :=
  fun i h1 h2 => by rw [show i = a by omega, hN]; exact h

def tl : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 4), (1, 2), (1, 3), (1, 7), (2, 3), (2, 5), (2, 6), (3, 4), (3, 8), (4, 5), (4, 6), (6, 7)]

lemma tl_mem : ∀ i < 11, ∀ j < 11, i < j → (TR.getD i 0).testBit j = true → (i, j) ∈ tl := by
  have key : ∀ i < 11, ∀ j < 11, (!(Nat.blt i j) || !((TR.getD i 0).testBit j) ||
      tl.any fun p => Nat.beq p.1 i && Nat.beq p.2 j) = true := by decide
  intro i hi j hj h1 h2
  have h := key i hi j hj
  rw [h2, show Nat.blt i j = true from Nat.blt_eq.mpr h1] at h
  simp only [Bool.not_true, Bool.or_self, Bool.false_or, List.any_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨a, b⟩, h3, rfl, rfl⟩ := h
  exact h3

def Occ (C : SimpleGraph (Fin 21)) : Prop :=
  ∃ f : Fin 11 ↪ Fin 21, ∀ i j, i < j → C.Adj (f i) (f j) → (i.val, j.val) ∈ tl

lemma occ_of {C : SimpleGraph (Fin 21)} (h : ∃ h : ℕ → Fin 21, (∀ i < 11, ∀ j < 11, h i = h j → i = j) ∧
    ∀ i j, NA TR 11 i j → ¬ C.Adj (h i) (h j)) : Occ C := by
  obtain ⟨h, h1, h2⟩ := h
  refine ⟨⟨fun i => h i.val, fun i j hij => Fin.ext (h1 i i.isLt j j.isLt hij)⟩, fun i j hij ha => ?_⟩
  have hij' : i.val < j.val := hij
  by_contra hc
  refine h2 i j ⟨i.isLt, j.isLt, hij'.ne, ?_⟩ ha
  by_contra hb
  exact hc (tl_mem i i.isLt j j.isLt hij' (by simpa using hb))

lemma tri_of {C : SimpleGraph (Fin 21)} (hC : C.CliqueFree 3) : Tri C := fun x y z h1 h2 h3 =>
  hC {x, y, z} (is3Clique_triple_iff.mpr ⟨h1, h2, h3⟩)

lemma ctx_of {C : SimpleGraph (Fin 21)} (hC : C.CliqueFree 3)
    (hm : ∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) (h7 : ∀ v, C.degree v ≤ 7)
    (ha : ∀ J : Finset (Fin 21), C.IsIndepSet (J : Set (Fin 21)) → J.card ≤ 7)
    (ho : ¬ Occ C) {v : Fin 21} (hv : ∀ w, C.degree v ≤ C.degree w) : Ctx C v (C.degree v) := by
  refine ⟨tri_of hC, hm, h7, hv, fun h => ho (occ_of h), ?_⟩
  rintro ⟨h, h1, h2⟩
  have h3 := ha ((Finset.range 8).image h) (by
    intro a ha b hb hab
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at ha hb
    obtain ⟨i, hi, rfl⟩ := ha
    obtain ⟨j, hj, rfl⟩ := hb
    have key : ∀ i < 8, R8.getD i 0 = 0 := by decide
    exact h2 i j ⟨hi, hj, fun h => hab (by rw [h]), by rw [key i hi, Nat.zero_testBit]⟩)
  rw [Finset.card_image_of_injOn] at h3
  · simp at h3
  · intro i hi j hj h
    exact h1 i (by simpa using hi) j (by simpa using hj) h

def Fit (C : SimpleGraph (Fin 21)) (v : Fin 21) (m N : ℕ) (f : ℕ → Fin 21) : Prop :=
  (∀ i < m, ∀ j < m, f i = f j → i = j) ∧ (∀ x, (x ≠ v ∧ ¬ C.Adj v x) ↔ ∃ i < m, f i = x) ∧
    ∀ i < m, ∀ j < m, C.Adj (f i) (f j) → N.testBit (m * i + j) = true

lemma cfg_of {C : SimpleGraph (Fin 21)} {v : Fin 21} {m N : ℕ} {f : ℕ → Fin 21} (h : Fit C v m N f) :
    Cfg C v m (rowsOf N m) f := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨⟨h1, fun i hi j hj _ hb ha => ?_⟩, fun i hi => ((h2 _).mpr ⟨i, hi, rfl⟩).1,
    fun i hi => ((h2 _).mpr ⟨i, hi, rfl⟩).2, fun x hx hv => (h2 x).mp ⟨hx, hv⟩⟩
  rw [testBit_rows hi hj, h3 i hi j hj ha] at hb
  simp at hb

lemma occ_of_noCfg {C : SimpleGraph (Fin 21)} (hC : C.CliqueFree 3)
    (hm : ∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) (h7 : ∀ v, C.degree v ≤ 7)
    (ha : ∀ J : Finset (Fin 21), C.IsIndepSet (J : Set (Fin 21)) → J.card ≤ 7)
    {v : Fin 21} (hv : ∀ w, C.degree v ≤ C.degree w) {m d N : ℕ} (hd : C.degree v = d) (hN : NoCfg m d N)
    {f : ℕ → Fin 21} (hf : Fit C v m N f) : Occ C := by
  by_contra ho
  subst hd
  exact hN C v (ctx_of hC hm h7 ha ho hv) rfl f (cfg_of hf)

lemma parity {C : SimpleGraph (Fin 21)} (h7 : ∀ v, C.degree v ≤ 7) {v : Fin 21}
    (hv : ∀ w, C.degree v ≤ C.degree w) : C.degree v ≤ 6 := by
  by_contra hn
  have h1 := C.sum_degrees_eq_twice_card_edges
  rw [Finset.sum_congr rfl fun w _ => (show C.degree w = 7 by have := h7 w; have := hv w; omega)] at h1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
  omega

noncomputable def nonN (C : SimpleGraph (Fin 21)) (v : Fin 21) : Finset (Fin 21) :=
  Finset.univ.filter fun x => x ≠ v ∧ ¬ C.Adj v x

lemma nonN_card (C : SimpleGraph (Fin 21)) (v : Fin 21) : C.degree v + (nonN C v).card = 20 := by
  have h1 : (nonN C v) = (insert v (C.neighborFinset v))ᶜ := by
    ext x; simp [nonN]
  rw [h1, Finset.card_compl, Finset.card_insert_of_notMem (by simp), C.card_neighborFinset_eq_degree]
  have : C.degree v < 21 := by simpa using C.degree_lt_card_verts v
  simp only [Fintype.card_fin]
  omega

lemma goal_of {C : SimpleGraph (Fin 21)} (hC : C.CliqueFree 3)
    (ha : ∀ J : Finset (Fin 21), C.IsIndepSet (J : Set (Fin 21)) → J.card ≤ 7) (ho : ¬ Occ C) {v : Fin 21}
    {n : ℕ} {L : List ℕ} (hL : Cov n L) {W : Finset (Fin 21)} (hW : W ⊆ nonN C v) (hc : W.card = n) :
    Goal C W n L := by
  have hv : ∀ x ∈ W, x ≠ v ∧ ¬ C.Adj v x := fun x hx => (Finset.mem_filter.mp (hW hx)).2
  refine hL C W hc (tri_of hC) ?_ ?_
  · rintro ⟨h, h1, h2, h3⟩
    refine ho (occ_of ⟨fun i => if i < 10 then h i else v, ?_, ?_⟩)
    · intro i hi j hj hij
      dsimp only at hij
      split_ifs at hij with a b b
      exacts [h1 i a j b hij, absurd hij (hv _ (h3 i a)).1, absurd hij.symm (hv _ (h3 j b)).1, by omega]
    · rintro i j ⟨hi, hj, hij, hb⟩
      dsimp only
      split_ifs with a b b
      · exact h2 i j ⟨a, b, hij, hb⟩
      · exact fun h => (hv _ (h3 i a)).2 h.symm
      · exact (hv _ (h3 j b)).2
      · exact C.irrefl
  · intro J hJ hi
    have hvJ : v ∉ J := fun h => (hv v (hJ h)).1 rfl
    have := ha (insert v J) (by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact absurd rfl hxy
      · exact (hv y (hJ hy)).2
      · exact fun h => (hv x (hJ hx)).2 h.symm
      · exact hi x hx y hy)
    rw [Finset.card_insert_of_notMem hvJ] at this
    omega

lemma fit_of {C : SimpleGraph (Fin 21)} {v : Fin 21} {n : ℕ} {L : List ℕ} (hc : (nonN C v).card = n)
    (h : Goal C (nonN C v) n L) : ∃ M ∈ L, ∃ f, Fit C v n M f := by
  obtain ⟨M, hM, f, hf, hW⟩ := h
  have hi : (Finset.range n).image f = nonN C v := by
    refine Finset.eq_of_subset_of_card_le (fun w hw => ?_) ?_
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
      exact hW i (Finset.mem_range.mp hi)
    · rw [Finset.card_image_of_injOn, Finset.card_range, hc]
      intro i hi j hj h
      exact hf.inj i (by simpa using hi) j (by simpa using hj) h
  refine ⟨M, hM, f, hf.inj, fun x => ?_, fun i hi j hj ha => ?_⟩
  · have : x ∈ nonN C v ↔ x ∈ (Finset.range n).image f := by rw [hi]
    simpa [nonN] using this
  · by_contra hb
    refine hf.nadj i hi j hj (by rintro rfl; exact C.irrefl ha) ?_ ha
    rw [testBit_rows hi hj]; simpa using hb

/-! ### Chaining (`segN`) and Edge-Count Filtering (`segR_filt`) Helpers -/

noncomputable def segN (Tb : Tab) (m d G : ℕ) (ex ks : List ℕ) (z : Bool) (N : ℕ) : Bool :=
  Prod.rec (fun gs N => cut N (Nat.succ m) fun x D => seg m d G gs x ex ks z D) (readG Tb G m N)

theorem segN_step {Tb : Tab} {m d G0 N : ℕ} {ex ks : List ℕ} (hm : m < 20) (hd : 0 < d)
    (h : segN Tb m d G0 ex ks true N = true)
    (hr : ∀ (G : SimpleGraph (Fin 21)) (v : Fin 21), Ctx G v d → G.degree v = d →
      ∀ f, Cfg G v m (rowsOf G0 m) f → ¬ Av G v m (rowsOf G0 m) f (ex ++ ks)) :
    ∀ (G : SimpleGraph (Fin 21)) (v : Fin 21), Ctx G v d → G.degree v = d →
      ∀ f, Cfg G v m (rowsOf G0 m) f → ¬ Av G v m (rowsOf G0 m) f ex := by
  rw [segN] at h
  generalize readG Tb G0 m N = z at h
  obtain ⟨gs, N⟩ := z
  dsimp only at h
  rw [cut, force_eq, force_eq] at h
  exact chain_step hm hd h hr

theorem segN_last {Tb : Tab} {m d G0 N : ℕ} {ex : List ℕ} (hm : m < 20) (hd : 0 < d)
    (h : segN Tb m d G0 ex [] false N = true) :
    ∀ (G : SimpleGraph (Fin 21)) (v : Fin 21), Ctx G v d → G.degree v = d →
      ∀ f, Cfg G v m (rowsOf G0 m) f → ¬ Av G v m (rowsOf G0 m) f ex := by
  rw [segN] at h
  generalize readG Tb G0 m N = z at h
  obtain ⟨gs, N⟩ := z
  dsimp only at h
  rw [cut, force_eq, force_eq] at h
  exact chain_last hm hd h

noncomputable def rowDeg (m r : ℕ) : ℕ :=
  Nat.rec 0 (fun j ih => Bool.rec ih (Nat.succ ih) (tb r j)) m

noncomputable def edgeSum (m M : ℕ) : ℕ :=
  let g := rowsOf M m
  Nat.rec 0 (fun i ih => Nat.add ih (rowDeg m (nth g i))) m

noncomputable def isTF (m M : ℕ) : Bool :=
  let g := rowsOf M m
  allB (fun i => allB (fun j => !(tb (nth g i) j) || Nat.beq (Nat.land (nth g i) (nth g j)) 0) m) m

noncomputable def segR_filt (Tb : Tab) (m d lo hi : ℕ) (L D : List ℕ) (a c : ℕ) : Bool :=
  run (fun G N => Bool.rec true
    (Prod.rec (fun gs N => cut N (Nat.succ m) fun x D => seg m d G gs x [] [] false D) (readG Tb G m N))
    (and (Nat.ble lo (edgeSum m G)) (Nat.ble (edgeSum m G) hi))) c (dropL a L) (dropL a D)

theorem segR_filt_sound {Tb : Tab} {m d lo hi a c : ℕ} {L D : List ℕ} (hm : m < 20) (hd : 0 < d)
    (h : segR_filt Tb m d lo hi L D a c = true) :
    Rng (fun G => lo ≤ edgeSum m G → edgeSum m G ≤ hi → NoCfg m d G) L a (a + c) := by
  refine rng_run (fun G N h hlo hhi => ?_) h
  have hb : (and (Nat.ble lo (edgeSum m G)) (Nat.ble (edgeSum m G) hi)) = true := by
    simp [Nat.ble_eq, hlo, hhi]
  rw [hb] at h
  dsimp only at h
  generalize readG Tb G m N = z at h
  obtain ⟨gs, N⟩ := z
  dsimp only at h
  rw [cut, force_eq, force_eq] at h
  exact fun K v hK hdeg f => seg_done hm hd h K v hK hdeg f

lemma isTF_spec {m M : ℕ} (h : isTF m M = true) :
    ∀ i < m, ∀ j < m, ∀ k < m,
      M.testBit (m * i + j) = true → M.testBit (m * i + k) = true → M.testBit (m * j + k) = false := by
  intro i hi j hj k hk hij hik
  have h1 := allB_iff.mp h i hi
  have h2 := allB_iff.mp h1 j hj
  have hbi : (nth (rowsOf M m) i).testBit j = true := by
    rw [testBit_rows hi hj]; exact hij
  rw [tb_eq, hbi] at h2
  simp only [Bool.not_true, Bool.false_or, Nat.beq_eq] at h2
  have h3 := congrArg (fun z => z.testBit k) h2
  rw [testBit_land, testBit_rows hi hk, testBit_rows hj hk, hik] at h3
  simpa using h3

lemma rowDeg_eq (m r : ℕ) :
    rowDeg m r = ((Finset.range m).filter (fun j => r.testBit j = true)).card := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show rowDeg (m + 1) r = Bool.rec (rowDeg m r) (Nat.succ (rowDeg m r)) (tb r m) from rfl,
      brec_eq, tb_eq, Finset.range_add_one, Finset.filter_insert]
    by_cases hb : r.testBit m = true
    · rw [if_pos hb, if_pos hb, Finset.card_insert_of_notMem (by simp), ih]
    · rw [if_neg hb, if_neg hb, ih]

lemma edgeSum_eq (m M : ℕ) :
    edgeSum m M = ∑ i ∈ Finset.range m, ((Finset.range m).filter (fun j => M.testBit (m * i + j) = true)).card := by
  have aux : ∀ k ≤ m,
      (Nat.rec 0 (fun i ih => Nat.add ih (rowDeg m (nth (rowsOf M m) i))) k : ℕ) =
      ∑ i ∈ Finset.range k, ((Finset.range m).filter (fun j => M.testBit (m * i + j) = true)).card := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show (Nat.rec 0 (fun i ih => Nat.add ih (rowDeg m (nth (rowsOf M m) i))) (k + 1) : ℕ) =
          Nat.add (Nat.rec 0 (fun i ih => Nat.add ih (rowDeg m (nth (rowsOf M m) i))) k)
            (rowDeg m (nth (rowsOf M m) k)) from rfl,
        Finset.sum_range_succ, ← ih (by omega), rowDeg_eq]
      congr 1
      refine congrArg Finset.card (Finset.filter_congr fun j hj => ?_)
      rw [testBit_rows (by omega) (Finset.mem_range.mp hj)]
  exact aux m le_rfl

lemma maxTF_edgeSum {C D : SimpleGraph (Fin 21)} {v : Fin 21} {m M : ℕ} {f : ℕ → Fin 21}
    (hW : (nonN C v).card = m)
    (hMax : ∀ u ∈ nonN C v, ∀ w ∈ nonN C v, u ≠ w → ¬ D.Adj u w →
      ∃ z ∈ nonN C v, D.Adj u z ∧ D.Adj w z)
    (hBase : Base D m (rowsOf M m) f) (hMem : ∀ i < m, f i ∈ nonN C v)
    (hTF : isTF m M = true) :
    ((nonN C v ×ˢ nonN C v).filter (fun p => D.Adj p.1 p.2)).card = edgeSum m M := by
  have hImg : (Finset.range m).image f = nonN C v := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hMem i (Finset.mem_range.mp hi)
    · rw [Finset.card_image_of_injOn (fun i hi j hj h =>
        hBase.inj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) h),
        Finset.card_range, hW]
  have hAdj : ∀ i < m, ∀ j < m, D.Adj (f i) (f j) ↔ M.testBit (m * i + j) = true := by
    intro i hi j hj
    constructor
    · intro ha
      by_contra hnb
      have hb : M.testBit (m * i + j) = false := by cases h : M.testBit (m * i + j) <;> simp_all
      have hij : i ≠ j := fun h => by subst h; exact D.loopless.irrefl (f i) ha
      exact hBase.nadj i hi j hj hij (by rw [testBit_rows hi hj]; exact hb) ha
    · intro hb
      by_contra hna
      have hij : i ≠ j := by
        rintro rfl
        exact absurd (isTF_spec hTF i hi i hi i hi hb hb) (by simp [hb])
      obtain ⟨z, hz, huz, hwz⟩ := hMax (f i) (hMem i hi) (f j) (hMem j hj)
        (fun h => hij (hBase.inj i hi j hj h)) hna
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (hImg.symm ▸ hz)
      have hk' := Finset.mem_range.mp hk
      have hik : M.testBit (m * i + k) = true := by
        by_contra hnb
        have hb' : M.testBit (m * i + k) = false := by cases h : M.testBit (m * i + k) <;> simp_all
        have hik_ne : i ≠ k := fun h => by subst h; exact D.loopless.irrefl (f i) huz
        exact hBase.nadj i hi k hk' hik_ne (by rw [testBit_rows hi hk']; exact hb') huz
      have hjk : M.testBit (m * j + k) = true := by
        by_contra hnb
        have hb' : M.testBit (m * j + k) = false := by cases h : M.testBit (m * j + k) <;> simp_all
        have hjk_ne : j ≠ k := fun h => by subst h; exact D.loopless.irrefl (f j) hwz
        exact hBase.nadj j hj k hk' hjk_ne (by rw [testBit_rows hj hk']; exact hb') hwz
      exact absurd (isTF_spec hTF i hi j hj k hk' hb hik) (by simp [hjk])
  rw [edgeSum_eq]
  have hBij : ((nonN C v ×ˢ nonN C v).filter (fun p => D.Adj p.1 p.2)).card =
      ((Finset.range m ×ˢ Finset.range m).filter (fun p => M.testBit (m * p.1 + p.2) = true)).card := by
    symm
    refine Finset.card_bij (fun (p : ℕ × ℕ) _ => (f p.1, f p.2)) ?_ ?_ ?_
    · rintro ⟨i, j⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
      exact ⟨⟨hMem i hp.1.1, hMem j hp.1.2⟩, (hAdj i hp.1.1 j hp.1.2).mpr hp.2⟩
    · rintro ⟨i1, j1⟩ h1 ⟨i2, j2⟩ h2 heq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h1 h2
      simp only [Prod.mk.injEq] at heq ⊢
      exact ⟨hBase.inj i1 h1.1.1 i2 h2.1.1 heq.1, hBase.inj j1 h1.1.2 j2 h2.1.2 heq.2⟩
    · rintro ⟨x, y⟩ hxy
      simp only [Finset.mem_filter, Finset.mem_product] at hxy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hImg.symm ▸ hxy.1.1)
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (hImg.symm ▸ hxy.1.2)
      have hi' := Finset.mem_range.mp hi
      have hj' := Finset.mem_range.mp hj
      exact ⟨(i, j), by simp [hi', hj', (hAdj i hi' j hj').mp hxy.2], rfl⟩
  rw [hBij, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.card_filter]


def Tb : Tab := (
  0xa3024167589712436058a9a6032417589a1024367589654031278a9024316758a9542136078a9724316058a9a3241607589524136078a9a1243607589824163075a9a9876543210832416075a9a0243167589a2413607589,
  0xfff7262c0fffff4120fffff3150fffff11d0fffff2170fff4102b0fff426200ff765f3f0ff63023a0ffff311b0fffff1160fffff1120fffff31e0fffff3160fff6172b0ffff12100fffff2140fff3042a0fff3212b0fffff2120ffff21100fffff61b0ffff672d0ffff40180ffff20280ffff402d0ffff67220ffff01240ffff31200ffff201a0fffff1110fffff4180fffff6190fffa5f200fff721280fff634200fffff61f0fffff61d0ffff26160ff7426380fff617290fff410240fff4232c0fff4262a0fff426260fff420260fff617260ffff26200ff6502380ff42103b0fff4102d0fff4202a0ff871f300ff650f370ff5302380fff50f380ff631f3a0ffff10340ffff67380fffff7331fff426270fffff6240ff750f380ffa76f300fffff31d0fffff31a0ffff76240ff63043a0fff213210fff7462a0fff4232d0fff423260fff423280fff410200fff420200fff652260ffff012a0ffa91f300ff5304380fff426220ffff26280fff504280ffff762a0fff813220fffff3100fffff61c0ffa96f3f0fff420240ffff45190fff3012b0ffa98f350fffa9f340fffa9f350ff65023a0ff631f300ff6532350ff5304300ff530f380fff420380fffff7380fff726270ffff67200ffff67240ffff672b0ffff132a0ffff312a0fff423200fff304280ffff40280ffff40240ffff45290fffff6280fffff1200fffff02a0ffff23160ffff101b0ff6502370fff413200ffff67210fff731200ffff25260ffff76280ffff10240ffff31280ffff13280fffff6220fff746270ffff10280ffff172e0ffff102a0fffff5260fffff62a0fffff7280ffff131b0ffff76180ffff67180ff875f390ff7301380fffff6120ffff171e0fa970f410fa960f4b0fa920f480fa930f480fa872f400ffa90f3b0ff876f340ffa40f380fff731320ff8213320fff746350fff3123a0fff726360fff210360fff213310fff3213a0fff634380fff6123a0fff721360fff6023a0ffff763f0fff4103a0fff726380fff426380ffff26350ffff103a0ffff10300ffff26380fff425390fffff03a0fffff5360fffffa300fffff11a0fffff11b0fffff6170fffff6110fff3012a0ffa90f300fa930f400ffa90f310ff875f340ffa40f300ffa70f310ffa10f3c0ffa20f380fffa7f300ffa60f3d0fff7463e0ffa30f3f0fff2133a0fff746380fff213300fff213320ffff173e0ffff38320fff8132b0fff823220ffff262a0fffff8240fffa0f310ff5102340fff7263c0fff2103a0fff746280fff410280fffa9f200fffff3180ff5102360ff8413320fffa9f2f0fffa9f250fffffa200fff420280fffff3120fffff6150fffff61a0ffff20180fffff1100fffff6180fffff6140fffff1140fffff1180fffff6100fffff2180f7654f431ffa93f300fff617380fff4102a0ffff25160ffa97f390ffa50f370ff65043b0ffff101a0fffff7131ff7301300ff765f331fff76f231fff731280ffff672a0ffff672e0ffff67280fffff7231fffff6160fff425290ffff38220fffff5160fffff8140fffa0f210fff502280fff6172f0fff617200fff617280ffff38120fffffa100fffff01a0fffff7180ffff9f1b2ffff6f152ffff4f152ffff7f1f2ffff5f172ffff6f182ffff7f192ffff5f182ffff6f1f2ffff6f172ffffff102ffff4f102ffff9f172ffff7f172ffff6f102ffff5f152ffff0f112ffff5f1d2ffff9f102ffff8f102ffff7f102ffff8f142ffff5f102ffff1f152ffffff133ffff3f172ffff2f102ffff6f133,
  0x3405a06a09d03e48409205c0c000b5844a90b552012806e4095510514454850a440548848111601e08a1a10784525a449844044208c04a5944200e10c907c0e91150840190e20150560980940580dc09609509c00a00c01605201c01a1104011500c10e00911ca0ec0ba0e40b214500d04c02c0b003202a4891214081840a21140291514064160541610824210a908500304300507202b00e0a80454801600111045141a05065624294944905a01054a81200641944621424124220494104024a00680230a112218114008918016256104251252102659040041404640a0620281410700900500380301020611010214041000240220601120200411440060480140440a0088018081012080040001009008002010004000,
  187,
  0x8840040cf03c6e27004441002a1e003a1e00601c1866481066480044260d022a082c2a0064260006450000e8004a44002e450428270c2c270054420c0e270cb02708084804082d04082800043d00023d042028000e0308082a100e2a00fa320002030408cc01002600161c00121c00681d001ea400621d000615140a701cda70f4c67114fa4800321d002e1100121d00004c201854001a25040eb218288300621c00ee1e00142601022508089e3c362d0000b0080655040c9b001e11080897010291011c1d013c1e00089000001701101d2c1a7004a02700321c007a1c0cde2aa4f67b00881c008c1c5cf47658f476004032001f1100641d60888708282a002c1d002e1d004a1d00521d0018250408382ca870546e70002e1c0802540000c20406a20c0c270404270404a3011026011c251458480022030418480408ad00cc250408aa00b82508fc481818aa081648001826105e55001e260020250c109f0000dd0000cd0c10a0080648012e1d203684106e48003a1c00521c00008904224858787540787520f87c0086325c787508d84840f4761826480000bd08dc2a04a8480000c3043e2a0c584800083300184440f059000a44011c1e00282514e055002c1e001c1e0000670002f2006e25001891541a7000044d14587000021100441d04164854a87000083c00003b28664800281c2cd8700004a400203700040d000c040c362700201d00361e001e2904dc2a000a260c462a002c11002c1c000c2538f476000c44443475040848010432080697005e320c32a10018410820480008a858f67700090b146e4814b04800002e0cda48001e3f005c1c20147f004c1c004a1c000e1d00063704b0485cee74040648004a3208664801021d040c2b080c6200021f0004110000c400223200662500022500005300004f0026265c24765834750100250406270020260004261c362b00040b0c089b0000ba00303208462a08109f00001400101600203200381c00000f0000130000a4000023000204000825001c250818aa0016320c282b2cb0704cb070040e27000c96004c1d001a1d00021c0c1c270c2028005e1c000c2600003100010700001001041e00321e4c26702c58704c587020b48500b01c000e11081e48004a1e01021e00a01c01021c001c3201023200000c00000a000092007a1e00041d0014254c0a700032461c267000201c005e263cd87038f25904264840f2591426486478750cdc2a14a848643475000232001e1d00006b00008e0410270844271cd87000021d00061d0c142700008b082648004c1e0cb04818a048001e32185848001211004425000e2604062b04089b00060100543d542670001e3e01103e00261100089100004900062600ca1c00104108327c000a2564f2590006115870592014780006071cb0704cd87020f83958465a00006300aa325cf05900161e00141e04084718a84800000838f059181a48000012202c7a2076731c0a70000021545870080a48000e1c000a1c100a4800b01e54da7000010c08283900008f040a4800441e20368144f059040e8620b46000061c000844041a4800002f00102600009544465a000226000a0400281d0cd8480c6e48002e1e3c6e7000281e00041c2c0a70140a4800040200043200122500661e00463240705900008d004c2540465a0110250008320c1a48141a485cf25900201e5c705900423220367e002e2500080458f259000c1118da4838465a00101164f47600a81e00a81d003e32186e4800090600324014d848082879005e1e00101d202e6064f059180a4800d81e64465a00042500009400062520368000181d18d848387059206473000826000e25001e1c54d87008285101101e00003858f05900008c00081c00181e00041f005e25001a1e0c0a48647059000047000088006e1e00121e00101e00081d00000e00081100021e0000fe00283200261e000005001e25001025000e1e000033000c1c00000900008a00002000003000004e00061e00000700000600004300000d001e1e00003500041e002c3220365e00002800009020367d000a1e080c7300000b000066000000000065000037000c1e00005f000e32000061040c2700006400081e00003400000200000400001f000001000024)

def L1 : List ℕ := [0]
noncomputable def L2 : List ℕ := nfN L1 fun l => ups 1 1 1 l 0x1
noncomputable def L3 : List ℕ := nfN L2 fun l => ups 2 1 1 l 0x2
noncomputable def L4 : List ℕ := nfN L3 fun l => ups 3 1 2 l 0x2a
noncomputable def L5 : List ℕ := nfN L4 fun l => ups 4 2 3 l 0x5724
noncomputable def L6 : List ℕ := nfN L5 fun l => ups 5 3 4 l 0x3720de6
noncomputable def L7 : List ℕ := nfN L6 fun l => ups 6 4 6 l 0xabc32a293108
noncomputable def L8 : List ℕ := nfN L7 fun l => ups 7 6 9 l 0x33977d0326d1aace37b749
noncomputable def L9 : List ℕ := nfN L8 fun l => ups 8 9 14 l 0xde599cd44cdc7ddec3fa35f603b5b8ad7ce2a6c
noncomputable def L10 : List ℕ := nfN L9 fun l => ups 9 14 25 l 0xc23786253a3c599a12c6871e2c0814472356a1a4ac8c7a0fbd1c4fa754d7bbd06ea1efb66e4df2a3
noncomputable def L11 : List ℕ := nfN L10 fun l => ups 10 25 46 l 0x20be375913afca056377d616dfed5f521c9d2f1fb108cb7c6af9d60ec74fce544eb794c45adecf09162fbe6d63cdac65e2ccba56e7b2e4fa4d856b7fb67f77ae6d3d644666b496f5002535ce4c6a02a7ac1f35531
noncomputable def L12 : List ℕ := nfN L11 fun l => ups 11 46 106 l 0x7888ee63478cd555b334d83425d79baa58e6999ce1a1a20e66ad092a0093f17d1330bf6566b1987262ef737db8892df640a9af8b1c4f4370cba0562ec94320214bcec9af9b416527aa493fca73574eef35e17b84f4e31ad89efa2dcc36a91082cb4c324357b3353a2260d6554cb654ebe261d8731faa62b61fff502f7d46eddcd708e32e1aab31cfc116aa5670fdd809118e10ae515ff13a9e0c2722d4e347390fdb5f2e417a54585244236bee38cc4e62f6fc0191d21e47d0c0ae8b702031e2488c595c621e717abb8e5b26caf0ece44663facf057589331447e8
noncomputable def L13 : List ℕ := nfN L12 fun l => ups 12 106 221 l 0x6a105b72f84ede0bb54a8ecca0de7b98f902c7f9019fb5c2b99cd22dc5fbc3657598ae9e670790e9bf60b2e58391e47f6f292c5907439a9a93df1f884b6ec71c59f2d19cd7f25a94c5f873e304031c1616d6e54f8be30ff3f8227e87d7f6a90e1b7a4e3f902a7304146950b268731f3552db90c833be307b1af495572f2c6847fc58a8d37d871c0f07e0b6bb999f988c9a85228a275767b8593c3fcbc4ace933777baa2b583624f16e76a7998ebd53b9ff383b9f6e10b99d22e57f62230d8d04d59c9b5566a3753cc1e81f6b43ef0f0fe6bf6eebf6c7f152fd8d104b0dc4484ca96dce220108376d43f7b119f7c857b0ba11deffe3a1c9667a06cc51c1bbdb02a212180f094356d53eec63d99370f88093137da13b16f368d97c593ba2d374bfe8f1c835900ae3071e14144b9b69d209cf34b2f7cdeb89bed4e0990caf1581f02d7319f93e24123f7f3bd57d20bdbcfb439bc467c6b9f0ec9781f44461b43b31ec413f00437d192e3fc656632fc485c5f1101307d92f2acf9759e222ba89fb71ad5edf5afff84c128ace2f8613a59760fa2b2de12d0d8d78ccf9868e0e4bd69c6b93048aa5ca633b2199e15e9dfb0eb0c5d2135c5174065889945653382b7b28903382e91e17f52f9429725ec120fe8a00029f32c4b525f767be9f8edb59d711aec138bb7f320c9162179aea8fcc2baa0395b3c6da5cb27d68e3ced262728adf4f426e208be
noncomputable def L14 : List ℕ := nfN L13 fun l => ups 13 221 370 l 0x40021a965f1b6a879e87cd5ba750ba013a605304f7a4e41ebc1d73ddc3bbedbe938c961500d8fa1fa00e8453d111c42fe018ae1cab5ff216381e793c9406d5904d506b9dd51a1f0c9974d30a23cd37f2601d634663e40aaf5963a4fcfa30fbe5d590d80164abb91573e2c92385b8ca6ce4945ef9dbc39b1fe3198b5a90b343cc0420503e13ffa7a0cf4b261f6271528ffa54081519d5ae663ba5d6b7ee02c3c0fa23b7c307498b97c5a5a60cca10640ed4faf478a0c11dd24b8b5305be6beb8a7c0339dc905b5495e0e3789471b7e5b0d6b4c6da0f8c5f5a5310837cd7d59258ee69118fe9894abfab6afb38f9d0b2c0a5a6e5a19e26cc54d8e158962a88903c818d9d5bbb9ea36c489b87e21731e2a19622aca4cb3e9574787dac4daa6f40449b63a3da08017bdc7182c50131dedb328722acccaf7486f8a555d42486e54e46297f0ae1b44bd2b59a27a7521f006d57684115f40f0f8b63ea7dd8e579f939931b1b6e2081f04996777d385cd152a904eb7d6d0e3eed156305ab62bb47bd661e1863eb82cd56f48eae4cdbf757dfe4a93b1fc673d67817076ede53ac1acaee1f5cf87c22d24d159e0b96533bc61ec0d9c4efcdda8ab2068bc088c4de9380a84b90a3b562dda9672e0b0147e8755c02eb148018cf99bffe0825047245fae359f08923c21b05cc1dc9478fdf871c6518a57abea7caa0e3e34c1098ec0501b90eba773cd7fed5469d39e99384e7125ebdbef8a411019b4ccf0b389198a569afc7720bc72683969132c893ab62cf0dc7aa61e2bdc1f5b2ecaa138a92e4fb78ae95ae737c09857c522e5e4083ad377f3e03ac76f67ceaba23013535050c5dd551c1978be9a6b685210b7dfa8d93d46402af55e42e9b9503bfa62def154758ddf58e249e1859547ade2a72057d79452bbca1262724ee9a62debce29f4a08c424fbfd0430a4cdbfef3ff4eddbf7a8383f2d675567f1233afc07534157fc01bfa51fe1fa010c8368e0ce9d9aab171f8aa074c7f3a8b4a7a6f9c626ac836009214f6227be71eccf3cc56f4612e106ca114aaec91156302698dd6e0224715c4e525d1c0d1b2caa13acbcce49e90aa65b239ce69f671fe0802a644bb1be4a6b8953d8b6050855c93a021924d3d1a66353da636e10546e3d7098d8ac030138dd7e49baace113800756a37b3161e0ea8fd35314f39c5b3824f267a8a6c645cade9c6b0ea86f62dc45497145bea498e9cd1fc85ba4b2d5a77362159f391de42393927fd13bbce5ac2b18e7c9a297923be92f988993954afeb1e2fc767cb2fe7676cb0544e2607033b40fb7d676989f65f392b979c4bb81822744ee3fa6fc761ea873c7908b3be0162
noncomputable def L15 : List ℕ := nfN L14 fun l => ups 14 370 208 l 0xca96b810c67b48987fa605e943486e2fc61a98f491751b9fb2eb4948a8fa890e1dccdcadb14b9410cf3544cc3ade5e1a7d70afcc785871df029d953844b087c34987f10f60e875451d90f65d0c1f8bc90ad5aeb6b99cefb972383b7b35233c4ef62c3293486c56880bd4657a7c643b43f9fc8578fdf5141c8b3b8904a9a72148e1470589d0de5e9d7ee15db92c5c4e43b3e93c1e9e59744790aee35441ebbc35946cffb680e38e0dd10c9140199a82d76b984f787f1f3dba8484e5bee929611e319f02ffc7362cbd190175d9bb7b69fbdde0fc352cdc106cbb55112658db46def64dac8c84d739938060c8d65ea19cb0c5aecb05c580700cab38e11bf23c2fbcaea9bdba4fd3e090a08d8496ddb627e99e8d2cca040e37803cc4963c9da2efc03745d09df0ac644dabdf78577041e35c79703b6428e7da6353b197e2c413394c42c0177ea84e64735566174b3f7009602f9b3ef942a250b6a594d8c1b80940e2e55f49c099d1e49e790815d4e8b16589b3883f551cca91ae0939354f9ca8e6fb490241afaa5e8df1417dbb8d3b1dd7819697c0a094cdaed310f7969a965d1be76a7aa8e0dd2099dc1b84483b5337793a4c37b2b2df78ac47c9f010610e357eccd33271e88ad84422d2f38a0758f03a85c62f6240acc158fc84fe25610c6ab02e761021a2abe4d4069268ee54d0150190c6b72744e21ae9ae9ddde7fea085747d89f1f05a24ac873cb306fabdf97beecfb8c14f5f4164c301c7e5130eb4c33c57aa132d19798022208cdd2dde0e5eaca1808af60841a2e4a38624214af3c1e1baa522adc0be5370bebcb
noncomputable def L16 : List ℕ := nfN L15 fun l => ups 15 208 13 l 0x50bebb08cc8a3ac44f5b45da1288f1a26f3540f63bc80a7c296ebac163f53b6bbacd38a87
noncomputable def L17 : List ℕ := nfN L16 fun l => ups 16 13 1 l 0x85674
noncomputable def L18 : List ℕ := nfN L17 fun l => ups 17 1 0 l 0x0

def c1 : List ℕ := [0x10001]

def c2 : List ℕ := [0x7530000010001]

def c3 : List ℕ := [0x100010001]

def c4 : List ℕ := [0x10001, 0x2fec12f4100010001]

def c5 : List ℕ := [0x10001, 0x1a87db38dc57896e100010001, 0x20f6002100010001]

def c6 : List ℕ := [0x10001, 0x46720fc68100010001, 0x19c8100010001, 0x13f5ee4004400010001]

def c7 : List ℕ := [0x690f0025, 0x44d6122580000010001, 0x7542c0100010001, 0x4c5e000010001, 0x2b80b158f770400010001, 0x9814e5982a8c0500010001]

def c8 : List ℕ := [0x6ce6aa872f0000010001, 0xa8c0100010001, 0xbb80000780f0025, 0x300010001, 0x2755dcf17347dd5e6ae26115b325e56dc63ade906e6f8c6ef1c4d8a09ff500010001, 0x64669dee317b6c70defc8c71a4a0600010001, 0x2a1056628400010001, 0x138da9cb8f700010001, 0x62b07a6c4addf27875fc0c00010001]

def c9 : List ℕ := [0x674e812f0045, 0xa32f0025, 0xa32f0025, 0x10001, 0x96788b679a6cecaeb32ed381ea7661cc63e62f67941690400010001, 0x6c40e32ac14c553dda2fb90f8c563368726dc227a362abdd9430b7a400010001, 0x4107a70e864bc07542ab66d868300010001, 0x2c228a3a80f2ae368f821ea500010001, 0xc00010001, 0x4e8fa346ba100010001, 0x144d94e5600870f0025, 0x41eb1000010001, 0x1bae112aeb488cf378b5200010001, 0x53c49ba8127b6ffa185701500010001]

def c10 : List ℕ := [0xe88f0025, 0x181dc520fd9794b628debf4679425716b2c2922275bf0906893300010001, 0xa5ff2fc905c237f13cea3f615836105158696d34800010001, 0x5020e3a73ce3e1e4337a398e3404e7695ab4b00010001, 0x79a531583cb308d9ba7ad336e9caefb800010001, 0xc10af907d821817d60b19987bb118d20f90f38300010001, 0x4ebc793e7eba1364333fe277970d5bdb1a740800010001, 0x3282cf06e6437dc9a6a2fe9f8466fdc13ed24b010700010001, 0x100e6fc5958c8ab9a910a00010001, 0xf267f1edabec4c43bd0c11106609753374cea87de7335a75727d9877350cf484780b82ed4c1000010001, 0x20486a0e1b086df5607400e10f0025, 0x9882738e909bb600e10f0025, 0x1518f0025, 0x2580f0025, 0x4d3f640128a18000f0045, 0x1300010001, 0x10380f35078d7db663b3e7474888682b2b21400010001, 0x243f9a75ff8d760f117b80dac4200010001, 0x7636cfe7309c6221b6f88d130c51b5e91e1b0cad5e79c91c00010001, 0xd8de6c50b0845c238e53361e8de1b186e1c73782b00010001, 0x244141f00010001, 0x552db117f3b89e3eb064230f6fa952d44200010001, 0x14cbd96a5323a1d41194c8100010001, 0x35dcc8137564feae83d1800960f0025, 0x222f603d1db88ab25d20fe987d8fbd02500010001]

def c11 : List ℕ := [0x41c32b40c50a9311a86e519e3bcd7da7f0063, 0x2319bb6127d5bef5a626f3d5e04a2412a6f0025, 0x358d3d161df4309e02c038532de7d3c77300fd20600010001, 0x242095a1bf6f8531007b6fa3dd824343b00700010001, 0x234e14a9b1008515f6130e466281af0045, 0xa3602a541b214a940b95daa6412a6f0025, 0x163f667c806f1412a6f0025, 0x91e1896906039e8e6b64618e1eaeb8c00010001, 0xab164c62ff9951e4954f80300010001, 0x452d829f5069c12a6f0025, 0xdf1e36ff18d318d025f3275ab9ce00010001, 0x1a12aaa6d8d7866f4201a5f3a4600010001, 0x2cd5a074d8de31e9c6ae800010001, 0xbdd1e9e34d53f214e81d412a6f0025, 0x2c9c55403c201642f0025, 0x6035798c49481642f0025, 0x4de913dc66baae91000010001, 0xf8774faaf7dfe25dbd07680e7613f4fde4abaa96d20e754c5145a2fbd7bc1200010001, 0x15dda2e84f24a8d2898904f96bbb0273195de10cdcbe5cf1c553faea7c9e28436c38d7224064388fecb8cb944399104d48461697b48d00010001, 0x1734f0025, 0x1fb9e8b58a1c627f57d62b4f04fd325b0b82700010001, 0x103cc0f7ccd40788136b1100010001, 0x2d75160fb21ad43d5f2a0d7bda1b0129b07e5cbd00010001, 0x525678ab76b62401734f0025, 0x4591d60dca57a40f7ba0a60ca44702a00010001, 0x9071deaaa59c987ea3a7ef24d156f300010001, 0x9ae1e81397cb4594200bb7679063900010001, 0x31d3ac81d5697ab4a2cde6a765d00010001, 0x3a2b0d2a73d312a5616eb3cc6ac8db713f2131470907344694ecbcc09c7ba66d5f86f67ba07a4fd3cccf11cb8960e1612af2fd5f2ced6a95e44ac17501ae723e8a9a5d778509bdeb09ff7027580992d439307a6663c95a30827dd779d2b6d00010001, 0x275ce2a090f588926f2e1f281b700010001, 0x2940f0025, 0xc2b0764892502e105b49ed00ef0f4031f42b7a03b00010001, 0x188b7552f67a69ff839ad9f100010001, 0x118b9b384f2f87f20607821407c1be1a2ba4eceee11e803e00010001, 0x1969b324e47df0872205ced4a4e039fefd733c9c3b4aec519f100010001, 0x3c348c4e7435a1ecd050216541d48a2bd2f6d2cf0ab2d00010001, 0x21bf2b98e4d2765a0f8298e122328cd67c1c77b5aef535a248c014a0f0025, 0x12caee4896af22083b2317807fd3d5c2f333cde703585e0da98e921c05100010001, 0x8ba405d2c9409e345b33f0180b02940f0025, 0xd833646fa88fd92d642366e889c00787315eac5d60ccc8600010001, 0x1507205cd0f0025, 0x1cd69a2b44a0a6d1977874ad67501ef0f0025, 0x67cabaf5b66b4e4ffa6ec6000f0045, 0x2650985e00010001, 0x663b73c9c1b4f3a58b8f401060d7b2e54d06300010001, 0x4e71545476edc4e85a9806305bd05005c07400a50f0025]

def c12 : List ℕ := [0x5e9fc35d90041, 0x1847583790041, 0x20b4d0c0f0045, 0x2c14367590041, 0x223ff62cf0041, 0x184862acf0041, 0x1655b4f16c040049, 0xdc273e790041, 0x162790021, 0x3d25f45a90042, 0x32291351670041, 0xc1b40023, 0x1740f0025, 0x40b0f0025, 0x143ac0023, 0x1742f0025, 0x808b066f0615000dc7ab0026, 0x10a4bcd39016fd012b21100010001, 0x68e2f0df4ae263bc300010001, 0x21d6b5664b01cf43ac50a7edb4633abd14cf698186f4821c8b3e3dd44a8f0045, 0x81d89677d177f16a9967fe33dc76cf9bb04329448b00010001, 0x3f554d350e2d8eb8fcd15f545640e0642d2a138218dc736c3329a2439430856c00e4d21202f175e1fa02eaf8aa5801848f0025, 0x241146eb395c4736f000010001, 0x324d740082cfcaf44a8856794a4ed312b0aa73f3a57aaef33945622a38d84397b356451968a0408da3e090872ad9bbbfb0a2aa8a8f7d5ce564e929c4df787b68ec0d00010001, 0x1a48c48e53ca99e891887b4bed2a40c7959facb4426b76e53a1060b3a01848f0025, 0xf118d106bbd12c6eb2e833c1500786d69337f9f5d00010001, 0x158da6425a92a0f0da9540908d558bb79731fe8730011ffe0025, 0x24eda984b9fa38fe6fd0323d833cac5bb04a20dfba185642ba4d985726a1ad3b2e783bc9d43452a15b6f2213e88f77c4c95f3abbd67201848f0025, 0x8ea33922100b17acf0bcef8c54cd521860fdd93c116abb482291234e3ee968a3365e26269cbd6d6d88283e00010001, 0x5718dd151d50d54ea59557e1f781a7a9ba055339f3065784277d19dea81140ad2a1d6a61b1b4ee51b11571b4d8bbb6c32dca16b73825652feed4230d2252be823649eba10a67c460d237a48826b028e00010001, 0xa83f4a6744f0413a07de334035bb60493e2a56683b21ddb71940b5c1d26b49ca01588577b5f98e016cdf43aab8e81253b6e1dd81100fe6b03ed4483918fc862951f809932bec1efc7eea73f2970d1969577425fb71ae7c48219ac6cf11f4ed27c56a6220e829898861bba04ad4d85adcb02e00010001, 0x3ed71d80114de2f84f0dfeadccd324c06662a7af9eec61ddf936f7370aee8406c8a83f6758da1f3e51553ba4ce20c1da3358a5127e152d36ce1a4470051ca1629d7d4efa07c00010001, 0x1ffb4bc161b6bedca7ea0319bda4b2a40c86f31035edeb762bf71516b7af406e1d4c3c2cef4fd1dccab9bb091cefe92edf44a5b176eb4feb0765707a8fdec84fde8a6829519d5eda75e955657d7efe00010001, 0xbe1e99cc3cd3b8d9019499b66acf2b59e6a575e0d7d0f25b4bdd1fbab53f461496f2eee24d86b304694e2ded66e243453326b6283515c92a5c9d7000010001, 0xc4798d78e0a4503445f9dd8e45ed851100010001, 0xf1669084ba2ab82648e4bf3d02c1a598cb9178accea90ef8216cfbc35b23d8fdf46121a3fedb393eb22ceea9b7e67b79448a1eeadced301c3100010001, 0x2986e900492af5a41d644fab1b105dcffcf323cce39d81b5f108d4250ddb373547f97cc1b4101267d4da98d1f2ffc572634c69f567a4b046e37b43841001848f0025, 0x82fc6fca81f0047, 0x22b1861a9f64d380f0048, 0x329f68e6157fe559754815c49bcda9ce805f3be2432c4340ee54043cd7be6c19f9f9020600010001, 0x9506af0fc014a6097de50046, 0x41d480c65302040045, 0x5896be1c0fdf51781e040048, 0xd9a9453d10045, 0x250a44ff4eb95160430686a710045, 0x26b828a030f0a0ba91b5f546c8c69a3ed01c1d9aedb80f4cc7bd6c3a77c9b044acf6e2920c13235a6cb7d43b3944a92fb1643c1574851072607155188774ac416889b29eb5fabe5cf401576b7a9758ec104df79e2510ffa5856089be74bcd51841a9cf6e7ded8f90790d74abd7d85fe2e02731c204a029000010001, 0x2d1f29b02eeb76b206b00010001, 0x57c7ca6992251660e2ca483d8808f15345e07b0ddb4f6b542eacad4467958fa6fc8f448f6b72cfcffe562eadeda6dc1f7ae3c6b41ba91acf409bcfd334825be93ef70aa76ce0d1b6adbef5fd23338533abe338a2498f19bd73ffd6487f7b3e6e817083ba81b21121220ac18f24a37a89602aa0bf76392eb68a6b4b704ce841db293a0dd9dc4879964aa4f58c8b9870df43feb770a3a2f71df776e681200010001, 0x47956e4470041, 0x1cfb0bf910041, 0x46e70e4791f0046, 0x1516210440044, 0x12b4003944e90028, 0x1efb8d070041, 0x51ae66cb0a136e00f0068, 0x529a5601cf9c8f0081, 0x6535e9a710045, 0xe8db3abe38bfd911a3f5d1d4123c3298a7aacd9c85aaa7c92ee0374d920313746b2c26872aa88ebc18acdcedc130d5b6b6db5451c2c584c95dd4e2e42ec9c3e1a0c8c28f5cc07cc5f3db4086267b00010001, 0x1a4d6dca40d43169a61a676284934be1b92ecceb2472fcad860906b8d06c6d4cb00010001, 0x488354fce2be4ab728deb148f651ed804ec0f0025, 0x31b9bdb3fd9195f9b7300034ae50026, 0xfe2bda8bbf7aadd8473fa0f0045, 0x2008b28c9017e6474d33ccc332e99046c94892900010001, 0xdbd730352d6ee400f0048, 0x2df771563f1219fc9540f0046, 0x143be4b8f95e049e96180228df9f112b0048, 0x17e318d270041, 0x5e0940765b9153920103ec377e0045, 0x1efeed270041, 0x15835eda07a5befb8a5db9bb0001ca650026, 0x654dd80c2968dfc58e540f0066, 0x928495e90575c2532f1f0047, 0x19e8bdb6dc74b52620131b90f5e0045, 0x10e067ac2e86bda3004398f0025, 0x1e7321ad6edd218d3b51efbfba966aa804f6ace257127d5c8beb359ff1b8000fee50026, 0x1a2e7d5017e31c046f51f5e0045, 0x2314c3e4d3f714c1276800010001, 0x566e5c485a2e8bc4f6fad1940f800010001, 0xd7eaf68c86474dc183ffb620543111602ae6c5267167baaed7a7f17591fbe602760f0025, 0x9374117dae1f76b0cb517c527ab9688cf73871c246000f0045, 0xdda9ef59322c8b7bbafd4f2e24368a14afea02dbb637179801f80f0025, 0x35cf59f80456e9e119065259724762fe6fda0a04c8546d609069bfef3a9786b89eb8966fbd0ddfc04c2f2d789000010001, 0x1527758a17e5e005099e417cd875e9dc1bf3cd5aa5e6dbeeded0d666bfdcd265009c425ffc2874a3a9708b34cda21ebe7e0d026ee37ab212b9b956e8b7ccc8e65689800010001, 0x2633427b1cc07c03fdfb61877355bc959af0606277d00dc89de37d7fd000010001, 0x334f15f77de74e1b15372319b5fc1f7681fc0dc58a4000010001, 0x62bf5544b36d558ea89d80f0088, 0x3ef6669fe362bbbc6aa2fff00c3, 0x6d62b6473a9dbd038826a94145d762cec0f0045, 0x6dcf463a9b61720007620f0025, 0x23bf4846180611f482b304b40c34bd64a64c80007f0063, 0x2823e6bc7a3f49ea34c77be388e5aa628fed279cfb2e547d000f0045, 0x36a29fe9ec280511a8efa9a2b6e264d0db5ba8258a203b10f0025, 0x78d91d06ea1c40f0426b2eb20003ff0082, 0x2d00f0025, 0x16ef67f2bfbb002ee611295ea3db0010cb2dedbbdcd0b200010001, 0x89474fe3615d6150e1cfe802d00f0025, 0x274d40f461df03326ba38c7531cdd7583aef08604f0162ba00010001, 0x1c6c54974710392e116fdc2b40e31a7f5a8c7f0d2b9fc095a31ebe8b600010001, 0x147d678c8a3207c9f6c2cc5ecde3f8e905993bb162410000010001, 0x38b710b60401c3cb8e26443aa02d82ffc05db249058079c6bf1feebdf4b7607e8fbf0661dedf173a14c5600a9ee1c0ba3ae6e09097224dfd5405f59258bd241564b6cb5fba00017d60a19c800010001, 0xb0fa60090f922d86bec3233224450bffc345cd53caac4a45ac08e30aac0c41a8021c0f0025, 0x35ca006540f0025, 0x27f8b506e79a4bf3e71230e2228c2e3cd100010001, 0x362732ef454b94e3f78e2429513f005ab260000f0045, 0x25cfaa1f601d7356c21732204d31249d7019e3e0b4fa143d2fec71aa2c58d98653b61100010001, 0x1603ff898402a48f792e6f1a86be7c8f5ffa6e45307ea6800f0045]

def c13 : List ℕ := [0x3205c0023, 0x4d3a6f94f0041, 0x1d023991bfde466310cda7ff30119635dff0084, 0x16c01f6540023, 0x1fb336a70041, 0xbe864d5e90041, 0xc8a3673e90041, 0x930538acba4d5a51a6fe0dddf49cfe013e912b7a74e932700a2, 0x6f0d3f8e90041, 0x2bddc070162817b070081, 0x5bd0f0025, 0x87e2a2c8470a1b1e20781526734e7df1f8de6af8c112e1e854e1ba607522f2e8637b3a6bb7776c5a6c199c795821243971303f76021100e7, 0x700ee519e760bfcd067d9b6b676f9c6ef0ca92bc53f284049c9ba63201fcf819b0dcba659e9b57c1440105, 0x268a0748c1c137258d0394fb7f1528eb6cb5541ff616c1f9b6be2c8497afe397db8fbaeaadcf8a9040105, 0x4c392561f02ebaba2d801d6f0c1eb39dd042f7a5812b01608e19433eab0046, 0xdc3b2f76a3e08393469a955528a7bd8f407f04a3a3774401fe18e0400a4, 0xdcc4530684f3610f405bd0f0025, 0x5d42606d043a715b2faedd0f67872390766e12c323a01ee5e3e9f89057e890f00a8, 0x18e8eef09c47290061, 0x1a43a8dae25c700010068, 0xa501750bf7b10062, 0x3078e1526c2e31ae20f63603f77a073c3fc400e6, 0x18517e02b9eb4fdf10081, 0x2386851290041, 0x278168cf4879ee1821c10086, 0x21eb247a90041, 0x58970cf092621f802e24a3ed181653d2b566a626e4a5a92747031ea5351ce4400a5, 0x5fe45e4290041, 0x3e34fe6bf07a90061, 0x5a3378d9e8e1b9efcf891151bcd352e2f38300e3, 0x4afac8d3e02f7ca5e3ba5071ccb1879160970081, 0xb5f5b7a7f2b7b138492a7e10bdfc2fc91e9e1cd3a24f00e6, 0x6714c92e081c8a90042, 0x90243f00f0045, 0x1e9bfd81fc1ccdffbca9c5e479c97d624f0041, 0xf9ef3ccf013172b5d840044, 0x8e0ee9ffc9300b5be5f654eac8219e3995dfc1fab5a73aee3dfb6bd8006697de1b9100e7, 0x310ae7940b5fb36444e96af51808f90041, 0x24f35a6c0eed91f9d97db733312dfd9f465e24a3869b9e1a889735fbab7c8c54dda09dbf9efea0adc67c30aa1c33761885706aec95788292dddc2626261282963d9569cc7a9c491841f1f43e6116c93c10402b0088, 0x3a80f97452b96c4056398d7faaa8900b327eecf5eb60f42c2981f5cb10fb85130c40103, 0x6f96a7917c99679d1066b6b324f8ad79865abe8ad50ebc0f6b49f33401b5cd67cc0c5b3178eb7db30418c4cad4ff0143, 0xbf0dabe3e0281c840046, 0xcc8aef010042, 0x5fe45e4290041, 0x140540023, 0x8fd6311a54e801cc115d6f12c17ac25786ddbd1518f08f540063, 0x117c1f430dd85b9cf0364393e70a482eb0776049605d445a8f3f6381fd7c39f9db825c70f5400e3, 0x158840023, 0x4756eb020a5356eeb377718d0a452ed6562afeeb5981ea8dd63f358d4b1a6c544d70080668453faabdbd2e6baf1013a827d32891e0b7a1b7fb00f5fe45aca5b05a90dff7d5ee289c9e01c6, 0x9d772e628897a8e850a005a34b4f297d56f4871d6542d4797294a0a22a4c5ee57060040088, 0x3de832362bb017a174e226f1f1db2db71636e0b1ace743209e388100e7, 0xf7c444c6db136ff73010084, 0x63bfe295ceca10061, 0xf01ea756eb513e6c842d19326a290081, 0x1edd85610b459b9ba14eeca3e98841f185723d4628b9c70b9c3183f752fac8ef7076ee3120329d0be99f337969cc572eb52a2518bf70a725f61bdec7e06ee49b87937acffed40f0127, 0x112ff407e0a019111a72688908eb853c34908052780c491f190cf94b45e2b5873f5bf8de3a81733b48595c30163, 0x72d6959fe70e24078ee900a1, 0xd00f1d336477756823ba1d3feb3219e8beff058f3ea79f422308450ddd84ac7c75ead0a72ac9464d656fe1f8400a4, 0x339892ff048659e678684114f3dac37725ec9973fba588b3d4292e301d43b897f2faa37817b78f02021d66f4e7d0c643402b00c8, 0x87278b97b80ae3598d90e1044d16c09528f903f0100a5, 0x51db740f0041, 0x159f24d194ca56383a4ebd03a310045, 0x154e3cf3b7cf7b88eec316400bc489424785dc332d913d20c38c7b60a0860bf990f118d06f51eb5b55eb8dfe5cb8a3516a6b3c5c6f66288b85bba329c1100e6, 0x12ad3698d41c832cc8a233d0639d92a166354f5a7bc7e412b2d9b1c30d2483a7b65f107faf444de32c064ec6ef9de1f6e568e82b848ec16528c62262f034917fff00e3, 0x1198acc3f84bb6fba0b325b3a173d569fc4b09f85ba1503b7eb3bc89e87d9ea324427c1d41375884f40f00e7, 0x68ffd678cac90a747086b72b5ca2113e59996e048d09b069f891b79936d720f70ec9e141ef4c3b2d71d08fa4153787a525a68ff2685c2c34d2a268abf12c99b9040146, 0xa721aec97f539032bb2398e565703e6ee98071b03938c55e914d25179483206361f791608bcde0b24cd2c526b259d34439606ee51b88a86c5df31ffff0241, 0x9dc256082248e5c95cefac64625abcc2bc0e770dcfa417d966e6d040f3af4051916d93e7771225fdf4821b9fe4c28d86a0aff8e4b5a5ebc3e75711eba5bd3fb2701a2, 0x16b299fe343525b4e12fc7df32a7555466fa8eb8dc0e49d49e16e50f19bddbf375b557368a072a7de81dd220d1c85d55f4afbd5b1196f3a582880b57c44abd84460fba02968526d7712f287c0cdde02cfa3c4f1c9d76897017abcd6a5408d7827a5772dcbd9357f2c3a6402a9b003650046, 0x2952e527cfa2223d26dd440045, 0x5f33bd4b26f52005def7ba7ea4c4f66c7f42aea433025c79cebb31278cba68421a730e1c377a5a6651ffff0101, 0x6282dea7df847af7ebd89d892f7473de34f2fad7b5ae4984d21abe0b4b93c1d18fe4a095154448484078075044392149f89732a5400a3, 0x123cbd5179c7327739fbfade708d8faad03193e7e344f434763000abd238b292c06cf64448dc07570d6ae5dbc401e10f0025, 0xff6301ba5d303e7807eb23e4d47f891f7ef68872700e1, 0x2a9921f37bc2d42ad639eaef93ef4100a5, 0x3ed3f652c435a8b20100a1, 0x1a3184676c079f358406ce171c4aecf4dabb15e2818c9d182420100c8, 0x11e5ebc314681713721246f147a72b7025960a0a624e8bde67e46b09640100c9, 0xdad4ef6dacc75740893561fed22d3452d70da75401916070264ba69de92cc7de1352f355b57bb243ac6285265667b4ef630acfbc0f685c1b3d0f8f4cddb55c26e8d32ad0e5b088c260ecf3093a4fa9593112a96504f250167, 0x116cca3217d3e14cb314667710061, 0x43af78d0db4349d7810d7b22688867b918b4fa48c367a14c35eb8450dae2dccae48260534273a5fdd97561ee9b24e14110dac43e46c34fba34795b5b2902f85ff5bec4d034aa1abba494a5b0720d0ed7a840146, 0x30995cbd06c168752b0f3ffbdf10041, 0x136564f8f005491ee06877c88c5367c08d64d92198fc6b10102, 0x1e282c4cd4239668304ec8e3dab6b7b5c0b9fc870a53941918700c1, 0x3cf37089814b5d891341e72da35d7fe11e417e5568543a14320b0e04a84ef7ecaea35f04895519dd7ae5b12ba54a5b8d8059510f01e5, 0x1d2eb006e286712aa9fd0061, 0xd1174f4b46dc8cd53295eb8794183de2eb7d8524c9384be77df8c9ac8c72b55c90fe6b2505a1ad01006f5608ef7d4cbeff0103, 0x8d4804794be14e2913896cb91dd1aa00e2c61f84383407a3a3b666679de002073696a00010001, 0x602e65d992ead8046eca4b215310045, 0xa23337d97292733f5cc6daf84843d4dc50335f8d5393e63e141cb795b63505ec1d9c2190c09262623aff347f9f3a0e081a0f63ebef62532d981ff63a750d1f9ef0226ea0f4db42ff462f9e97f3e2fa68af96a43889cde7ed44c6c2fff00c3, 0x3eae170caff51248afc967bf86dedb97eb3ac8d167cd0905f0a496edda3ed95e30084, 0x9cb1c525f2c507ed3de003a6de90028, 0xf9be073046cd28ace3fe4d4e7d41e596a4ccf1c6a7b00400a9, 0x3aa82848d2527b38040338d24a72f390041, 0x1d67ceb22bc7bd4ba77801fbdb032f379396876cca753cd6206b3f61c231db02dfb647d6b1e388f9d59a488eed52a42e675b9cc0a3bbb20cf1e00a8, 0x13eaf53975e70061, 0x120409ea03e847ae63c0be300a2, 0x3117e76c44d0fa888e7e5401bfec0023, 0x38a6b7c866194fa6d89964de0126a3cc0df32259945a2f787fc3f64087fe2f210bb3c1e1b096ae63deb4a2d09d3093a541c00a7, 0x2b8e33a4882cc508b91c8429558fe69570d98865cc06c4aa31eff2c83540fa9f0087, 0x5bd0f0025, 0x10be81872804510f0025, 0x4f59693a29432e7d18610061, 0x4882355955036146ddb5a2d3fc87c6ebd91d5e3c5979edf4b6805e650c801e10f0025, 0x6655c23b67efcd2c0d5211894635b0f00c5, 0x25f5a08004842a20028, 0x145040023, 0xa849af7d0041, 0x5cd68c93d0b56d90ee40e350061, 0x6585e98591ded26ddb331d1147867ea73a7e0582b27e7bdeb8c9e8a4f1ac0fa5088f5d3e8768d5dbf68b13db3587a4216bcb7d7dbbc29fae99c8eabd13648d3541130c3d7fb69506634a17e9a3a301405b7e03346b5f6a3b9b63edd0d81264851897fff0143, 0x1c0cc91e020f16e83cd263d800d45cc1565729eefa8398762f5f770290710025, 0x37813f02b1f497444dd0764e2cb849adb314f55cd25540300c2, 0xba8e573310c7c4d10045, 0xc475612256aef7821bc160be634412a9ee3b41b8de9483ca110025, 0x19f740023, 0x315fcd7a78eb5827fb49a10d836678a86b3377ad7e6441d4bf3d72a50d645ba904c6b053ad7ed426dcd495dd56a23129c073c52ee33891707a8d66ffbfe1ec224ff62ac4ed3e5fffffffff0341, 0x149040023, 0x9c9b393e10042, 0x16be9bfe3b0040049, 0xdcf326b210041, 0xc396cb090041, 0x3f0d7bb610042, 0x1f24e69585f50061, 0x629d0021, 0x4cf3b0023, 0x11ac40023, 0x4679bb7840044, 0x19c3c0023, 0x1e19c0c10041, 0x3e7310025, 0x819ec92b8312ff5e30045, 0xb57d0021, 0x18b40e7c2efa8bc9f61659b8de2f5630c6d080f00a7, 0x218c5c6e10041, 0x393622c56fb070061, 0x1bb6710e9f34eb50076de639d549a324a226b3b9e81f0068, 0x5bca682e469a534847da0886d4e4be2b0063, 0x11097ac29cdb7804d259c530c0683c849a4dfb8c8d68b630abf672e653dd8b2e131330581ec4f537f4618597b24117dc12081d9ed7bccd820d0eed65e7e80e4e0fe67b7ac250a5509502aa8f0025, 0x9fb7529290042, 0x30c2e507570041, 0x3ff81a8e10041, 0xfd706b0e90042, 0x8e3ba10f0041, 0xfe3fb7b2a43054040084, 0x2033d8e2998c4be93929000010001, 0x25803c16fcab05d9779cd010629b0417e38289f97c129c538f3972baa9716d16b466b3aace4324afa10d220f00a7, 0x7cb4d5a7ec568ff584df6a9aee0cfc68289400010001, 0x1cbda1dc13e8ab1fccde00d3fbe5791c5f3c62118d8da1c6339824b2a266ae6f45ba3ed9717ed3b06ab7dbff2e875a11cf9f01cac18bfa7351d24a7d2d80f0089, 0x111915fc573084f8ec460de97357db2c853dd11990f21e00010001, 0x8d33181928c36ade6b156f7789376b4898417046fc1b6be547fa8551fcfc5a9c2af373e3158bf76aa2f32135482e1043f7e0cbf027da7a80eb3da6f53e4c5f382e280e42b70702832fba8ee293e69f1bee048f65dda964b62a3473df27e0200010001, 0x561c10db3073219cf0c6e13c9cb278b00103b1be0025, 0xc28ace236e412bd8f12d186af175d5cb85550f0025, 0x676fb191b055b7d7713b9b0b0d753053cef825765d96a7f3853d0dbc5e92045956a7f8b8bb0369458b586d4c600fbc692f6c0b12e31829d56cce6ea6297e82c52d883b85dcfffff0142, 0x19860133710ad5d756e72ad88bbf3f458be3d7c8cc0a5879b151e5d95f718e204e59d17fbe6b210a596bac035df173badd139932f557fabe786273e5bd70e8ad86a9d2668350e11fd0b4d0a07d0875a30243c14cd358a3f1e77fae408a2e8de85b44d1649f00e7, 0x9dd4539cfd73b1fe2e5a70041, 0x248decae66cec44f6f07b603a8c79b0be26d869f2dd5bcf2ba1c656ebd8100f8f2d2fff00c3, 0x2179c52a4ca19b228e4faa187a2e2480c5d3b943334bc5c7a2c3eeeadbba05c26361ad5f5c050afb39123e13f72b97883afe31fffffffff01e1, 0x10a63ba5c2107560acf395cd112660c890c4462e12337098a56799ffbe5459ded13ba88a3a7b51b5c08946c4ceacaa9ecb343c9f532dd4e0c2a2efbd3e304b599b0f0066, 0x602bc487a5c74dcf2777a8f17d0d3a221eeb488cfe1a8838f3b41ff97e00a5, 0x1092b4fd4eae00e8f0067, 0x39a0b560157140023, 0x82245d43dd58e4030894f0041, 0x2b4a9b464e2a8289bad553428440065, 0x4b730ce4eeeff0486cf0045, 0x1d8ddcc3676541d7a816c837869906e4aa66e69c71b0e5fa19a05ea040068, 0x126bb469335b558c70041, 0x566de7ba10041, 0x36e8478410041, 0xe7b79d9d70041, 0x1f6a71c2010041, 0x5439c475e10041, 0x554ab93810041, 0x1b7ba58610041, 0xe560b4f58b5d0061, 0x548d383aa945d70061, 0x3d68f6000f0045, 0xcba991f01eb50061, 0x5ab18d15010041, 0xe4c08d17d7c3987947eafd143809321f32c0d4f0045, 0x1c80756c7c46d37fa92269018f0045, 0x25e446e3a6195652c41e90abe4ed4e412b02cd00010001, 0x14e97209d70041, 0x6200c17f6bd97b5206cb3ce6a8f4adb05297a1b25125e48f7870f07a2f2eb65badbf86e7347a5b684ede05759ec009f3d22af5bb1459d1222285f4a069440f0049, 0x237fc49d70041, 0x1a78d383d54846083543e0045, 0x1d319a7170041, 0x9474e0c2a168949218ef711d354d8e0e1ef6fd6a301192e099579475b4f94a411958a022eb59daf27f029dd5c4002ff74a1d2dd11aa7970bf7567709bb19537d03c4a943cfd58a35e77f502d64ddd17a0c2fe1a870a6eb694073be24a22a5357c8e579da9bb99415cf2df42102d591eca80934869311c1d3dd6f96b90ecec1a3e3bc6a82e9c2feb130049, 0x63d7db9ebaeb9fdfdc1f0048, 0x3f1e0a1e91e043f3ac38220f0046, 0xae39e39b34b80493cf0025, 0x3bdc03d90dfe2ab9fb2bc502c7e0f05800bb9ad0d58853776356c633fe0045, 0x261ec28245b4f670041, 0x646f17581dba268439f5b4de2e39b851d5ef7358640619eb6d6b8224d7fc8d6f216ef63cdb6554239cf08672a4fb68dc0c831f2a874152ea32a7f5871b20ebe537e4b24652e4148a2d624fad5417da032a15e74dff1d98358c618809972e5f7106374195ddd751f5a0f8cca613a8dbab349e0085, 0x2e08eb170041, 0x12f55277469ec8e0184049e0065, 0xd5f51827ffd40f727b2d9a2b95c7873232dd2fd75978ce2daf2d5cf3c31536018b7ca5381367b6159edcbd97907ace28dd8b675acf729f0067, 0x2042ca61a3ef401bc522c587575afc1b23c77f01e1e27be0065, 0x139b191bcba7079170eb916354e9ef274c707c2cd65e39c74ec33fa028fa21268f1bb2e816e60eb1b98a93dc9647180eded7557c78c32185e85019be8034a75bb28a911556310aa28087f6a20048, 0x6e47ce4417b19239d6c39f1f1eb08babdaad55057a37b4c102fd1f2f474bd6f4e7949bbe9cec8ca6a0f86bbe3d4a84089c7400f0045, 0x60a14e7f34c2f286028afc86cc90bfa6b33001450346bda2c0ae458bf45662760e46f06f6f2266ac7e1a6d536370b7042560dce7f246a8b695b730e0da4012842dad5202ccbad75fef6ca4da06410bbc3ffcf0025, 0x43231a769c3966277ada8bc9c7357fe5883a54fa2916859f7f9151bd563c909b16678a6b4d4ad071a05ccdb2a66336943fc9517f9a9462d488e991c80000f0088, 0x2a8f0fadbeefa9a9146cfe4bc23443f2f928b0fd89b1803db3e3c4f0045, 0x700485ae1889419e70041, 0x656b39905bae7b597b69754a84f7ba213b27b35d416ec000f00a8, 0xd2c1bfa45d63596f078a4038efadaccc77d50f0045, 0x46f99ffe1968907f9e07ff8f0025, 0xf481e008643eb092dc94c42f237a197b4ab0550f0045, 0xe4e8af7501caf6b254dea574816237b82b47103650a0699e1b6d0d98cf0025, 0xdaa6958a9e9a7dafe25a201e2f2a05a983db7c1c5caf00010001, 0x8f12d647f48e08e79029895dbc369ff17e521a336ac1742c9eab15a82bc1423fda38f298365e573e5e009d88b2a43a6dd6985cdbfa42808f5b08c1eefb9fbd662c257e5385f99d00f0045, 0x6957d7ca59a818846850a15c2f3af123d15063b992a0718c00fe159c51371e630b1c764749c2dc2428402b664ac54934a896cd263a1c8da1c2f861655affd4c9839e223785c711d85ded7f41c6e2b3a200f3100010001, 0x68bfac5803088878cc065e882f4e99c003cf6d30b0af61304cc77d50f0045, 0x17b89f9c04f364174da0ef44f2d80092003ff0082, 0x5ed3775a0db99531c1779383507fc7b0d535241076ee568bff4f0025, 0x37756934ae9c55423f5cbd52a6eaf9df3b20c786498b5b73ac5bbbef64879a95f8293b8c63f743223030c2f0025, 0x6fd114af6b07010642cd1b3d9b48ab306180e3285da036ae33166b900010001, 0x7a21ed22da26fa4e0d56b859844ea4dfc696d10434791afc6c3c4c295302124c17d36abb1c5f4e6c21e3c6b7e31e4f17cb2582af3e37371f0ae1618184ca8318e627f2444c6ecadd00010001, 0x64d5206db0f0025, 0xee832cad8ac6d16e84e78740a562ff9a06db0f0025, 0x1e17667c5292cb4a52f4f7fbd89bce65e36bb5da345cc29604867f667d0c6e96f8201fdaae3be73caadea3db3fe0af391a200f0045, 0x8459d04d1699322d9e121a205eb621a8ff14c26ef84d399b2c3c95528b33ae884c1b54e6000f0045]

def c14 : List ℕ := [0x4b94e2f4f0041, 0x1c9c6082cf0041, 0x70958d9458649e7d3d480bca30757c400c4, 0x137f4e2bfe4f534445e13e400a4, 0x14561985f4044d249b0961b8dd1e4e8a48544cb9e9e0282d74f0101, 0xa0b7281f7ffc724348e860b2700c2, 0x12906b353e5f003f2f9c3812a5385d16643ef309fb8f8275e6840127, 0x11e7608fa54ef3d7d22da6234afd73e8891d0400e7, 0x7c92bf312a8eb46bd549fc6189076100c5, 0x1a5481b9b92b51a5bb0c866e5400c3, 0x25455397f108328950e6bd7fbe30d3d0970d07170ca574d2bcf0141, 0x12fb688ae8721d15e4ade638141230eab68c00e3, 0x3c26e687ba7be5110081, 0xe416265d2804dc03ff0082, 0xa48503944fd63c10081, 0x1b8025cf26ab352cfd20353d788ecd3191a09e847400e4, 0x7fbfe9d2062972f647bc5e5fdabdce08e970300c3, 0x1c7a2a43e7adf8c9f596d2a913236291816a8400e7, 0x896249e5e679d3152b61b99400a3, 0xe7d59055e62a05dbe74f3313100c3, 0x100db0e883b564e9f0972833d1edcf54c12b5270142, 0xa2744149db0840d4d1226df3100c3, 0xa4dd69fbe0a7b9ff7e92181100c1, 0x21e3b3e4d1be62e35cd842b1c400a6, 0x3622a0b94828a4332bec031dc9190ee07640123, 0xdd9434e09f613da740063, 0x11d717849372506440066, 0xe1cb5ba5cb40301c282a8ecd40064, 0x56f5205ff16138c274d900a1, 0xfe2d78f20796f5cf0081, 0x1ee6a5033b8f48f256c30c2400a4, 0x21ffcbb9e3c4f5c2716cd85244d72f240084, 0x17fd6ddd98f635e61ada0ef93fe01b0300a5, 0x45035b9a9e0658cb44b14b6ed225e400a5, 0x374916609b0eb19ee8f190081, 0x4948e57f9921cf0061, 0x224ad35b1dd6497ba1a4ff4a935dd278400c6, 0x2dbcb2de9e93817da9a5b7cfc100c3, 0x87ff434612d38e4f40cb7e7d8cc40100c5, 0x1d27811c495b7932b50f73f4abda29f95070400a6, 0x18d481e7111febd323a22e2fc18a435c400c5, 0x13438ca22bda424b4e175231dea312c6f38400c6, 0x159fcff099efe803c10084, 0x6da8ad7a1cf5bfcc3263c100a4, 0x133040023, 0xdab4b51da611d052e9ffbc4591c3b5938129e586620c6efdd35d33e61dba70504987c7c7040147, 0xd980b669eef637a3e45b51e2cb645ac13ba4a20ad4c0357d5b210142, 0x6678c44557b13e0753a1a26a2de918f2fac93b8c81a20cde9cf6dcf0141, 0x644527cd0d20593ddaa7c1303b1338020225c327040067, 0x18d9324838cf5b7656abc4f4db7d8f0100c6, 0x3c2674fcc3997be8d2589614fe5a20344bc3916f3e4d780d2dfab8d08d8a96f9aa7fd740123, 0x638a354fb2ff645434dc8128a67554e7040087, 0x2f35eeff9e01e4d22f95233f25ec78dc8bc86470142, 0x2937221f1529617996970724d15b4032ddf100c1, 0x2b5040023, 0x685059dde4da0f77c100a1, 0x258f85054d6904313a5fb100a3, 0x515cff647f537949c36f5ed11b9e76cc98e7789d201ffff0181, 0x237ea6cbf362160bde3d53acc34bf8b2b74bd00e2, 0xba8c4084bc0d4cd1a7900a1, 0x146d2014ce7b08e5733555c0ab1ced277d1516b34d85b0210b55d902eefde40184, 0x1e436dfec9e59061f12c0dff2d34e8913094d54495f6e4e361c0103, 0x133dc696d415835380d6df043cf27fa7ec0100c9, 0x8e2678dce11d3fc7d8c623d5e5c892896b4c107bb9c9952c7f117411a13bfd08267a68504d3f888e5a2c9d6910147, 0x31c36ee0d46a5f4d8301cd9ddcf10de9c66876f58dd6dddd60abf030107, 0x1490164fa298273e90081, 0x57a243890ab519e005886afff8a5900c1, 0xf4bce3531cf4706860f975fd08f86404e326c100c5, 0x16fe72227eb14e7aa811f84e300a3, 0x295a254f914e443a58563e203cb79785bcc81d80400c6, 0x2be025838787f8c04366d8529ad6be6b7802ffbe908c0e8cfc40105, 0x1cb8de9cb82190061, 0xba63a260e8a1da5961100a1, 0x718407cc706ba2ef793b54c1839cf7f63236e4400a3, 0x17c8539c4f5c62b984d95a815eec16dc400a5, 0x2a86321c4b1c0890211e829897aa072acdc0a50100e7, 0x4044deeb52830bf726a87f14e02df3ee669052a0400e7, 0xaaf40740501d5db93f10d8811176cacfa3f6f42b68eb70054123eef00e1, 0x3a214ae3b4ca081a9248541d0cca23c5249bc8db479b7d9a8d0122, 0x3dd7e9dd11f40bc52a8e27f0a96de21e4f049b30aa3aa2a55e3a9a66fb422e5d9945767f1d77f62110168, 0x1ac1fd68f9ea0f4fa8eea359cc7d6f1600100c9, 0x87239ff3dfdf57de48027ea74794cf9fb207260100a9, 0x616e775817676f50fa68569323a92100c5, 0x4693cf2f482a34e3ff0082, 0x159bdd378f627282b05489f98b7e081900c3, 0x8516fa41d7821d8190082, 0xdfa53900b5d87a4a0813806dd7f34610a20f0900e2, 0x6068b97e17a997c17285b4b65967dd799fdcd610105, 0x9280eb7ee36b467486cb36079b5286898695cd4a58c73e5d9bda30124, 0x2df4c1cb88bbb96076f53e22830086, 0x1cad1aa1c469c3445ddada7eb92ece93479351986644dbff0142, 0xe1fb17546a3e803ff0082, 0xa8456d8606bc6cb03a7405f5b5a400e3, 0xe4d30937600cf268c895344c233ebe1b0fe1fe5dc5e3383a14d1d3ce1cfeb4ab3c9664537dffff01e1, 0x75617567266a97cb5bfc7100a4, 0x20776ad7e86ad7150bfc2bafa5f7cb31f0994bd71ecc0103, 0x14c1bedd45b04ce5a19db939a8300a7, 0x19147cda1a97d6e4832d89d50061, 0x2179bbe9b2e65a6fa379c56bb82900e2, 0xfaaf1dafbe7496c69ce697a882597f0fcc5433c57e01dbf1370d6d33739dd52ebff0162, 0x2f306e4199f79190081, 0x34905453151a955c257e17a35c6900e53241458425e40125, 0x76510021, 0x7221ba10041, 0x9dea3d5d5905b4552ee14133f6ce2363ba1b10100e7, 0x35734f20fff37a78836cc8276b6bcd52afecdee4304f67dafedd0c13d6bf68d95830184, 0x11a0ec757220623c97221cfd1300c3, 0x36cb079290976b2641d7d056650fbb0ab4f525fe10103, 0xeffc277a727f2516d74f76292f91d58420300c6, 0x158f40023, 0x69c600e6b8fa8424d27c11a45f9100c4, 0xedc557c5f6921b64867465d233822c905a8400c6, 0x2b9397467bff6f578d26d8ae08d55a86e655b3f733b2b5d03809d70142, 0x2647f6a40ea70824205a3791415cf05c71d136199a28810127, 0x2396d0f77b0350b98d5543755b9954d66fcb70f3e59adc8ae010107, 0x26cdebdeb470c6bcaa8c531f1483b2cde981ae9be33ef6f5c2958400e7, 0x624bb465dbb67f27841618ed70081, 0x5efb8ab790f43ce48e25a7e88755db41172aee400a406da1c40105, 0x137178770e9df5556d9b30084, 0x1cf2ff88fc2f3784910084, 0x8eac8459858f88d0a0477b8a20824c907b2a6511ef00c5, 0x7c1897641c0d0061, 0xa7130023, 0x9bb90021, 0x3c74ba1f41f656763fa10bade179bfffdf4adaf0141, 0x139d41ce8edcb0b90e57f4bb791edbd4a9ae3c0ac4b9ffff0121, 0x2c0d40023, 0x9b0ac023440045, 0x3f44cdd6262e943010068, 0x5ead20eb638174a20a451f578a9cc0100a9, 0x1671fa907796631790081, 0x214f9218631790061, 0x6a45010410041, 0x2fee312f4237d590d128b511fafaa440466893b8e7800c8433170dc944854f988cb2476fefa3f3eec4e1c60c5a084a9c1bfafe1a9cac055180000f0126, 0x1358ebbc10042, 0x220a8d7343a85f1010081, 0x2d9b410449f3358c70081, 0xacba61e846ca41a0f806af242a9b101e6965cb19b23e3afc11defcd27d61e4d284e0e2002584aa2a6f5e74af4392c6700000f0167, 0x105125832800df2c068d243b89abc2a2c67c1f451ff0b85095ae25a230400a4, 0x9fa4420f093fd021a25087d4dc9c6dfb3d2b45e7f7b2c9db89f54455ffa47ff710102177aa8641791d19b947be8888d22d256c4ecb802dbd4bf768e99bcd2d520d43b24aa9fb2536c2b08000f0107, 0x8187ac271a74f3834ac3c83805e12718b00046, 0x38e653edad0239a61583cd92b84af07a6a43ab15caada657821cf19ceffc2bcb1e15d10ab7e1166b1c8a8591e53c40125, 0x457b3489f2e239c176631d9c2edd52c37a75c8f8035e37804263f6efb67c1e30b625eeeab56781576876c63ec8e9653aa68b63496e59fc03ce53700a6c1c0088, 0x161f8b35abd8fb942a36817e234b335feae48061eee3e2c040066, 0xe9b372444eda13ecc010042, 0x3f4ec2ae0f0045, 0x3890851410042, 0x2add677010041, 0x202e0b2375e810062, 0x6902f0025, 0x5066990e40044, 0x22bbfd1fcef0a77bfe707e5bf37077cccd092a3fe2a70100e7, 0x2add677010041, 0x10251a5953dd2d6b410081, 0xa34ad70fe35ca012147fbaba387c209323504c14f0b01b840123, 0x24e82030b0574b479c413721be4c2d70081, 0x7defaff3da986fbdd0eece25a15d1065647275f78c2fa064082aa38300c6, 0x2add677010041, 0x258e7494377010061, 0xeba93206ac664deba894fb8ff5c0f3b5e6eeeb7920dac4100c79d0527873fe794b9630ffa072490ef9a8ffe1d81bcb016a0434d49ecdc1ecbcdf177b63ae4af9c0aa8d27d825b5765bdbfd3fe02400f02c4, 0x497809ce3d6a417188f75c7f457fd2338a261400e4, 0x5ac7498e5a81b50010081, 0x21e840023, 0x208449070041, 0x1213a88b1d9c943010068, 0x2ef63e8ab7f9f1ea8309f11008d8b90061, 0x3278aa0c2156ff800d712faae100c4, 0x68809463faaa652c0e6af9195078040066, 0x5c1a197dd62d5904bd7d324dd99f29e2342a974efe9100c6, 0x6310f8f70b90061, 0x16665eedba956854f6e9a11222da99ee9e1e2d1cbe157010127, 0x54bdc62a8a08ba6b6039db53cc9fa86ec85fd8fbfd40084, 0x90137c2b7cd05059827993d09048fdf53ca26bef0ff2c146072aec2fb5787c13ff0fdbf42072316eaf3813a8847597f7d2442cdfefd8deb736c5f404070ac72c2515a8182ffccda40245, 0x3f6863bbdff3103a9dfd04b1b22e26465e4c594c2ab1449d3daa860fbe932cb78c92d96a11d8d0ef40e1e162290383ac3e5e401e4, 0x1eedc319acd6c1b52e014b1a73ef5b6925945a4386d1a700a1, 0xe8b55b9c5473aac10aa9097ef202503f4af594191286dc995c34b1f235b605a11e04b5d8ab639c5b9e2a1f4f3a6c2afd7f13c713451029b0fc9a8d6a94d5796ac601f910126, 0x2a192f6f98f5924b552ffcf2951c4af7233c12d279960f644389521877196e5e400a4, 0xb5d8454202f4aed13900a1, 0x6e99322917c208f377943900c1, 0x8f4a17bdd4a589afd638b2005b1dded6e43e8f47507010107, 0x4801496a35e491ad30084, 0x56504684395a313080192ccfa4e839fd78c2ab7e05e075eb9c107cdc3710a5f285f9132a28543d4040186, 0x79d6103d7428398c47b58dfd82a00100c8, 0x2a93af0e39761c40aa2203be0100a8, 0x22768f2826b90061, 0x63a77abbb190061, 0x2f4c919083fb139dd60cf40460100a8, 0x19b9b94f95cb9736f9b58b36e64216233900c1, 0x1d3a762a33646d3afee081eba26b46c7550caee9bab38aebe0d30164, 0x2fb90934b451bd6a7cf6b31d782ef9e5f0c82db0100c8, 0x3fee66fdb84ea32ee7380905bbc26018d153b2c7c348b81d34208a09639f7a3a5e6eeb9ed6a70ecb2084420ef28429d87a4424ed55f0d4f88bd89c70931c9052c2d4b4ec21e4401daa5f2a9446e4ffc49f9e21cb6275ade612d173df4584f9708337f3f106c6d36ca07fffffff0541, 0xb6244045ab29dbfcf8bcd76c5de0551a99fc0100e5, 0x7c4ede42146d35c21e6296e6c0811570300c6, 0x11cf808a9e85a10081, 0xaefc99b623190061, 0x1551e18ccec499823dd5f7849aa15fce97053098b9cf0101, 0x79033ebe16e0689d5e3c08307a60d7498e6ec704300c6, 0x1e1741bce3ac10061, 0xd61119ce96010061, 0x1170fc9112e1d43b2ffb791900c1, 0x1c6c40023, 0x1c6c40023, 0x192a90fcd0b1d488077eb6ba716ca4c0f00c5, 0x1003fc9ac10041, 0x11b8a55490041, 0x351607e3fe5eaa053e7fc7de47c984dc0e700e1, 0xf8f2db56c790061, 0x6a310021, 0x21f88a07dc2050befb20f1754fb09b8986b6f6df45e7b64ae86ec7b0a7915b215c2abe212cdc80070081, 0x1b09b46010041, 0x8626a39171fa01174b80b39070a21269800c9edf3e00f00e5, 0x64950a9a1e3d28f60010069, 0xaead9497e33c309b58a810e562c27adc7fc400e5, 0x1b09b46010041, 0x9f0d37df82bd0061, 0x4065da69bff63f85ac312e52ec9c7d770700a1, 0x6b38c46ae59111ac2816959eaf100c4, 0xdf050015478b9887f99db7e300a5, 0x52fc0877b4ac10061, 0xea96e2684f8d77c842f1e0cb855c100c5, 0xcd827acf80c91bf4c25ef526970eed683341248c85901c4300c6, 0x25f184a6a9660ba1d54076f31c6585b06ece55c0100e6, 0x2bc9b2c233a9861ddf3c60447a1cbd9f16f75e1200e010107, 0x7b025080ccc0e3bb2c370010087, 0x2e747203a2910b19955d220d7f1dfe3657854e0100c8, 0xc1dd5c7ac1b288070f4bf749bb71b571570100e7, 0x8b3972f5878e3b90081, 0x34e72a59000b28eb7fe561fba8a48e96cd9e10104, 0x1020acebb06ebcf5a53572283a56989db100e1, 0x11ff1d20e24e1a65a90061, 0x3c4b0a8aba000e70a2815515703360eab4bb66fa27858c5ef21aa00b111cc968db561155b5a2ad792890d9c0165, 0x4f059c20efeacf50081, 0x1c405aeed3c5191fe82ca3dcefbb0bdd3386222f7cc8cf3c29bd93fa840830143, 0x20d5407b64ee872f800e010088, 0xf6918f103ce49e28eb9ca04b7141f475a1ca1c03e4cc73c300c6, 0x26f5cf5ded01b52d5d6010088, 0x785b034a8c70dc4c82f5a188ad67ab769e5bb0dd0142, 0x28161568b70370b9b4c92958f906c0cd874cd6a62fe0be2769492cbf0d295ea018b09e12cd67430106, 0x2f12787f5f82a054942ea81f900e1, 0x2866493bdf49979266f51764f619fff38100c5, 0x24bda1e515934ffe45ad0350c31fdef62300c3, 0x17369c3218ff56cf29b2500b09d215bfb5f801a5c0100a9, 0xec749ea50edae5c62fed640838ee476c2dfd36844bc300e6, 0x7b249c7490a2a688f3b900a1, 0x8230753d9d29e9fd8ea312a6360d96e6dabd7d542c879be157010107, 0x7412a1eae3a129d64fd441905f8616ab3599cc71bbb20d811a56a0b4a7bcace7edf4e0e6e929c9eca8dbd940bc5fe8c9d7d02a0040207, 0x484e212b524926081bd740c4fa4b363b32a24efc1fbd9beb1f88963010166, 0xa21575c2a2c75a0c2d1900c1, 0x14803f7c0bc10061, 0x7165c23b0bc565c75f4db1a32bda72de87e2a5083a700e1, 0x2dfc93610b6bbde43209ada509b2a24737f6f3c730d89032bfe8b0f06dac0df11a563c40a6176ac8ad3e4fb1d26b3c67987fc3670bf11aae7959ed81657f02dd39b1f0186, 0x68d69965ebb194e0f6c28322f659f12322eee3b074856523e2c1b76ee8027921f00e7, 0xc62867e1ebd0061, 0x1b9a59e92a33bc8875083940737aa02ec456e6f810e2300e5, 0x3531de9ba3e1b19e90081, 0x6113d33a85cea9406dc1b56707bd7a83cc92fb11ebfbc40125, 0x306986e7112b3e01b8c50fb77931c6df56a06f720110106, 0xc91500d14a2ac6a6eea1013f46c1e10f2c636447a1b0385681f7d581253439994ce1720f0221, 0xc3360d340da90e651d40400a4, 0x70ce3eafeeaf88867b429a3a840140b98ba9412441aafe79f801fac2ddf4e27d630125, 0x1a6b8f8e891266f8376bd2a2eeea31fd016506e80338ff8a31c48020e5fa9a31620400a5, 0x8fc3006810041, 0xe31b93a010041, 0x2b763ca39e39a117b3699625434d4c700a1, 0x8fc2ffa410041, 0x1803f67810042, 0x57a39f261c86ff65407094d95e2b936df25c700c1, 0xb19d272010041, 0x218a366b42a6010061, 0x1fde913ba36889825ed17279dfb544d9322dd3e84b424e8400e040084, 0x5df902dc10041, 0x6b05eeb810041, 0x40656fbe446bcf4f6f75d2297e8030087, 0xb9b578d58b810061, 0x38bcc81dd23dea6b10081, 0x1b09afc810041, 0x45e71d5810041, 0x5c435961dfc810061, 0x36a3357eaa9810061, 0x1160d3635de0ecfbd5f31070100a5, 0x23da5fedf6f4308ec6f14a7adcbea607e8266d3ba17d99681419631a80300e7, 0x48fc6dc0f5710061, 0x9fd15aaa7a4fd2e6598dedd9d24053efee70fd70a896230598e8919c300c5, 0x1d6738c4b0000f9664f6f39b100c1, 0x6199921c10041, 0x4a6c99d310041, 0x1462931fe4946211d410081, 0x8cdde7c8f61c10061, 0x1bf9b0a6c8d310061, 0x7703397410042, 0xec4a6da10ced740063, 0x28ea0b8290041, 0x643ccddc10041, 0x74712ff10041, 0x756bb438b16119259d701c300a2, 0x3efc30f1f70041, 0x4566574f10041, 0x61ae8b4b410041, 0x62eb1b5010041, 0x27f029e688b7a1cf10081, 0x153fd07810041, 0x517d830a8aa90061, 0x43ac326be70041, 0x6c5ac2e275571f4a63b260380040872c49331dab4a5db4fa69e010107, 0x71ef52fd20d982783a92900a1, 0x169347f5c280303b376b25f50c7d778f13184e1410102, 0xa560f0025, 0x661303f10042, 0x126ee18a4f660e5735a7c00e300a3, 0x20752906acc8f10061, 0x5c4358b90dc810061, 0x395f7fb010041, 0x1e08e337ce1c69913f907e4179924bf1b900c1, 0x28fdf70b498e2e15c250ff683bec88ae5390dcc98415b71e16d31611480100e7, 0x16c3010629a73f341b205e8ac60edc00100a9, 0x11e7cbf03a9290061, 0x3bfc41f2e07c10061, 0xd18765d081968b44f4c8175d9b9a92016c6738f87bc52f30c74630c49331dab4a5db4fa69e010127, 0xe10996348e5b882b16ce2b28d700100a8, 0x5cd54525241db2d48fe6fd6410a051b02c67d6ef12c62f010107, 0xa24ac8c6f1790061, 0x677dad3cd9ec482bda97d6dccc495708a899907a2a8d2e1e47f1469e5dab6cd0b35777919d10105, 0x8311391edc8b90061, 0x79e2259ff15cb505e3c7c74248fc689d342f2d8e88bcb011706e3bbaf03eab34d17cbd6d13a5b80a98469563b5cf7851e436040145, 0x189521bb55ebb71139cd77e893c6e782f1748d2cae0100a8, 0x5239d000a00010061, 0x17fdd9a641699d8a8999bde1b110c04f0e46b48cd302c16c757e4107504b5613d05cf212841a660b3630105, 0xd1f85ff15a68d28903bccde62ebe2631bca4ee97664599bc522f3b22b87cc90eef2af7d2890d75811564799cd5ff8115a012b940846fd0efdd41413426ca5147b706ac9102a6, 0x4d99e9f2b85466da59d32cd9b78f0783759285b9e88d277d37d3e84ad73b596be89cae236cbf8d9d64687c08419e44f9e69d7f34f0166, 0x14978b2a6bc07ab512e649204f7051869135d66c300c6, 0x643cdae010041, 0xcaaed1710041, 0x92f98c7256d7810061, 0xfa5c10021, 0x6b2959a2010041, 0x30ccc72410041, 0x404c1171410042, 0xe234d93e70041, 0xb93b924f10042, 0xbcee84bfaff10bb8483100a1, 0x26e8755010041, 0x4774a65f622070061, 0xd6a56b80f8df3224fd013ded6dea7fc63444e7162010bc0300a9, 0x9ed90c08fbf85876030069, 0x6788fe51d2fb383d054d321858760300a9, 0x1a9e22a2e8b8d06273199e6d4bb4d88002f69226e5873aeea9bdd0dacf87542937eececbea8821f5e1cf08369151e5e6dd8b45d29c016c4016b9884cef97e119faffea7bda13b9b5bbe3260c88f9bd2faf0045, 0x39cb5f3a70041, 0x119628dec30045, 0x1aea4f79ab9f160ad2810061, 0x15c6e21723030048, 0xe30f55323b58be2225cfec287d4436853300c4, 0x39e3d2936680ec4533cbb94a4955b1d4c561b10c8b3e1a40564de00c6, 0x10ce1fb07d52d5b6630cbe9999e6eaec3e6d803c90eaf78d15b17acbbb22a5b8b1370cd56e5a32efc7e0225, 0xe14326ea01e1f1a2888dc37162edaf7f03ff0082, 0xb0dd96398010944db51f9dd2bfdc48da5703ff0082, 0xa94044254936579b22625e05076e644eb0c0ee3d0af2aa3fab28483e07f0063, 0x99a5d8d50849d6454a82833cf4a83e07f0063, 0x15310d91571e68aba76a972521a1ebc7b3241152237995022b43e357c3e2f29840725243419226b4408d2756db5c6f2e494e983b85d547a8438b97de1d4ae91ac5c11ffa6e8f0045, 0x55b7c02407ceb5e62e8d72591d7e2d8336b5b2a92e563f30ce66bc7eb6d7f60ff846768fa7c900febf945c02ee2c020018f5ebd63de7a8d96f61a7726ff3248f57dce6da50e55aa49a6e2f04f107b37ac8200000f0088, 0x15ac88b8218fd47755de3dbcb617c26421ac30f54a803015dc99e5485d20936c01567d715c6c6d91294da2b335a8b57868389eb4a80b6e312b1dad76409f0f0045, 0x21be99a824696b6b23cf2a75e4781e9d5fefdefd22021357a04452b2a8873550b6048b3f4c3fcb5212882bc212f04958d2d1b5e6699c332df0535f069cefd5601e433f8805fd3f391e04f5a074bf1c8200000f0088, 0x15c908b215fe70061, 0x1675592a0a15c749094bfe6ee5f101e170b9ffaa2ebc0f0088, 0x3f8980ac3c34c5cfc640e205c34978e53b42a000757382966b38b7c5682f0e3fd8db25d0baecdbd0420a162d80476e2801ca2af6b82f2b5f52e1f54e0ca8e2dbe286eca2ed6463bbe808090df1dd21a1708fcb3ecb977d6d9400f0086, 0x11c9a8d23fac0339e5d4661f1f9e1bf2937b9143c518f274b8102da37c510ff030087, 0x1d32e8f08b19d5f23d950220c5c17475e0f2cdad84933d1ff16b646fcb39ab03dfcdfeaef64cc0d5e2fcc31ba8694237fb3c387b553000f00c6, 0x25bc5fae98ed346b084eb1613c70b119180eb80be3fdad11b594eaf0045, 0xe9925edbfeffed85a575760c4a44a0fc1fb738565ebbe7e35f4b1239e7c04ae52910600ee3d93e6b54a2a7eb44cc09d6a482c2093d0eeae3139904376d9a08eb101a654aa9959f31e19e68137d556dcd95e3a03ff0082, 0xafa042fc7aa0813142648841c994b7aaf3fef2d780d08003ff0082, 0x17ae1d93b54972ff824c160c57e717d5c2acc0b14529ca5f9a61f3f6f310773c357c7e380ca1812503052b8286f66195e00765e781df38491936ca8b9876368ce8820000f00c6]

def c15 : List ℕ := [0x649aeca86f7788f732ca7700a2, 0xcd9bc603e24d1957f21d00a2, 0x8e77febb63bd66f0233dac339d0f5e3008140103, 0x257b882780ad70061, 0xa26be130a738cf0061, 0x5c8a1106fd85db10081, 0x1854dd5114d9142589e5d2f0041, 0x457c649ecc161dded6d7853113ee29c2324fb23b74f6320e4bcfa4c2f299f26cb240144, 0x51501514579ee4166cbfef5278840067, 0x969cc6dd95d0061, 0x253c8afef47dead0081, 0x103071d708a68ad50081, 0x47a98ac0f3e1c440fa876fcb0100a7, 0x45a70ee633e73ad0081, 0xec29ace27ecd910081, 0x56d4f9287141a626ae2d3ed9e0eff654400a6, 0x313a253487663c2b958fe5e836608f82a6da1715400c4, 0x73cbeec75e693050081, 0x282774eee91e6701a3100a1, 0x180f4bc3946b62e90081, 0x14bf10e59966e31a8840067, 0x964f668c3155cb95f8e6100a3, 0x5ca278fb1f770061, 0x1fa8d2f26d68310081, 0x362a6618f56e91e40063, 0x50ea9426e43953afd0cd8830087, 0x99864a170315bb759e3010087, 0x2b148443e7602e050081, 0x1d915a859b6fc3af50c87724a200e83dffff0101, 0x3135399c50041, 0x33a733dab64250062, 0x4649291a50042, 0x9d58f84b1f52c80e8386fdfdbfc5154ca06c4a72cd8772dadf7b6661833fe77d40144, 0x7ce541e21e979e3151f9675de3f69300a4, 0x12c2c277303a19ca4dda600cccbe223c68efee5429de6e4c183817274ade68c13f22e316deb38de77c2022569800f01e5, 0x60db1886401dbd976a5baa604f3fe65ceacc708db040105, 0xbf66f48eb9ec0be29b2b2b20ec14a366aae39c4ffab30122, 0x3ad6d6bb0e7934fb2038c9a3e836c300c5, 0x1f54177cfc1919fb34776d2181cfc45ecd7a44eb2196e75d10125, 0x3ee10ba7657c50061, 0x8332e10fdbc2732b8663c8700a2, 0x17e333a9e3c10061, 0x7d505153e7fce7d6c10082, 0x2302a90db0b0fa4ec770610db7292ef700e1, 0x21e0bd2a17a450062, 0x82543f83ca7aa7290081, 0x934964dada7aa1d6e12056d3a39105b0100c8, 0x8a51edf499bf03e2aa919ea0bcc100c4, 0x6c433a20028, 0x2f32c0023, 0x4811328314e93ed4f724314b52df59d7a3d11c87f640125, 0x144b9eb63ad4bf3a66d5f7b3729088f064f5f846de74df6adcee915d040126, 0x2ca1c0d0dcae94e867f6bcfc5845cdb5927ca400a4, 0x1a040c8bcd5979359396c8d31f40f489034740ccca6240123, 0x82f9a9b2c6bf4eda84e2e7a85349e5ec631e022ec14b00f0300e6, 0x903cccfc88792cffd8d4c04cb58af226f17dec59188a5de040108, 0xfb97d9ea6eb4b3e2a900a1, 0xbb087f9c9b5a018aad33640013613a11c10715d89d87d36200f20400c9, 0x63439a540107a1716fff7e8030088, 0xc5fc913edf4f04c010069, 0x107763c55f0482233895dad84384c2cd00400c9, 0xb60be49e8ed0061, 0xe16bddd4438a865bdd2e010088, 0x196526032ca657fa2b90e40084, 0x100efc38e65d3d6b8ec562bdf2b3e0400a9, 0x843f383a9d33048b87af70300a5, 0x382c8d2600432617085728873129536c561fb0103, 0x27ecfee1f932098f982a69860f1533312300e5, 0xfe17fb08071687a57160bd29fde741590101, 0x1c3e521e58ee64b6be92b87b565ddfcf196a330687614afda10125, 0x9b71af6f5ab21090081, 0x10b4483e7cc3c67fcd35f44208b6900c3, 0x1c6b6787da59504192be5a24400a5, 0x1f9b662dce710d8490cd2f67dd7085ddf2c479f02c40123, 0x1e698e2a02790061, 0xa012d73e7840e3b8885588b63f70b8d823c96ab09d1b0ae80fa68ea400e4, 0x137af380f4e996f0081, 0x2956aa1120113e84c3f7e9939a69d32205e6b19e300e5, 0x3729ac2158b7acf55dd69677eb300c3, 0x4b62da1bc653704662d8e97c5639ff3c9c00400a8, 0x2b6a925862cdc5bd5d87aff84d23766de403d6e7e3ec8801cda422a64f28ffcc3ce36ac41a0f0145, 0x6b1481e2a0ee3a0c435e29ae8612ac3d1fd38bfaf639c53dee76b7887400e4, 0x2f6d9735e3052dd50081, 0x7dfc340f0c864279695e1f619c61f2f0400c6, 0x643beca25327200c53dc30d26eaf09e6201a90141, 0x3f24ffc996c3d97a28224d48bc100a5, 0x17f40dbb74f8dae449a4ca9b356819be10dd80e1556ba0a370100e6, 0x12eae99b3f8ded0081, 0xb2fdbe30ae1d81150d4129ae0100a8, 0xd9f66b090e6c54d92b9a10bd924407cd814d1330103, 0x950a9dbea75dd3245bef64644a4f10e110f70100a8, 0xd453e2199f410061, 0x12976f054d210061, 0x39a0d2ec7c4b9f5d07b433c0d5916faefad83633ae3830106, 0x45ac0371a36ba1464bd00a1, 0x147c71731e4461a10c539e15f8fc9b76ca9545c6bcc4ee21c30126, 0x48da3f04430ea1b64fc728a5077cdb97dd5474465a5e7f0eaa0410106, 0x267cf6bff9f89a6de59810086, 0x4211df58a05d9550081, 0x141b71f22f31d0061, 0x11fb9482120614bf10081, 0x20bf8e5f13276f0061, 0xfa7fe6dfb2737177e41f500c1, 0xdd0ff697555966528b49fc50061, 0x1de8d413484859a52dcd6e1459d9e300c4, 0x1631a876e911e60a272d7810087, 0x370ae7fef504ad51b0656e500c1, 0x792ffb3193444291d7e9e84532a58954800100c9, 0xbd193ab583c6420222d4f3e42f44966da0100c9, 0x1a57d5b44a5cd9488e500a1, 0x7bc3dc78205f1d234e1b42ee40100a8, 0x213e5117b6eeb000d1ca1900a1, 0x2057b4902ca5850061, 0x1167608f69b953b3e32100a1, 0x12558e1f444db5b210081, 0x69e215a38858dbcc445f6c9900a3, 0x265841e350bfecbd9dbd00a1, 0x5f37ba1034a38c9e9d0d2c7490100a8, 0x131c4945253b074c23d2f4d074c28c0f3e0100c9, 0x5e28d1dab88c50061, 0x8077e5f467da20bd9bd00a1, 0xa3620019f27dc0b90081, 0x1d9429f7dc484b9e50081, 0x595471c250041, 0x1635880e10042, 0x9e77ee200a7b72496a71700a1, 0x1635880e10042, 0x28ddb6ac7e27202c8a3e6695316573648300e3, 0x3a06a17b1a3e37b2b8438f250061, 0xcbe5549050041, 0x5dec4d78bbd54637b15c500a1, 0x433cafbc95c9050061, 0x395fadf3271def690b5d3d534e14174228d24400c6, 0x30a2f4390041, 0x73118b2c10041, 0x1cb4309556fa14bd0081, 0x875086390041, 0x2f2ea2f3c10042, 0x33984b3986f848df90081, 0xdc686b7eea20587d0081, 0x12eed44cb0f52e72449d387c010089, 0x10c3e10021, 0x5a85b0023, 0x95b49683862bd0061, 0x1749ab5b141b050061, 0x24cd7f33b3f210061, 0x15a4f705b7f46f2ed110081, 0x854ab238c85488190081, 0x2010d6ae516a7119b90081, 0xd11ca4217bdb90061, 0x1c75adec15f2e2d874f4e7af100c1, 0x2399ac9b9ee2554643be118e1e3e0100a9, 0x13ed431d505507e24239d00a1, 0x3cf661026c0aa48b678f900a1, 0xf7835b97d62810061, 0x6a3105e1e6f010061, 0x39a3e921cc1e10061, 0x99a0aa4e455a10061, 0x313158190041, 0x1e9e691430a5b115c7d54010086, 0x75cf28390041, 0x309206661beaf7dd095cf900a1, 0x338b9a29335e6ad7f0771500a1, 0x88df9c5f9b4390061, 0xa508549410041, 0x528427d410041, 0x30929c0db2880b3380b4a224f1e700c1, 0xcbe4b71010041, 0x502a653f8364810061, 0x5407d6863f71010061, 0x7ce8edac50041, 0x115942b886025c46d90081, 0x2fcd061390041, 0x2560d3f4c50041, 0x7098290eb316201de37a00b4010089, 0xa68beb1e10041, 0x34a1810bdc59234b90081, 0x26b5a365907390061, 0x1114b8542f4dd0590314ad00a1, 0x2252cfe22b7e335d90081, 0xe08eef067848bcab90081, 0x1ce9fc24143e2e6a6ffd900a1, 0xe245515bf9450061, 0x2a4509e46cf14223d0081, 0xa3e3618ca156b42e051c41a133fda641226b7a41d52810107, 0x93bd6910bb0afb589fc6b38ae29ac100e2, 0x68f3fe477f7b54be18d09e62979e201e1e0100c9, 0x977308bcfabd0061, 0x19e7b273427195bd0081, 0x6f36eaa1f316442ff3d5d2e03d0081, 0x1dd46541f8c8d63465737809900c1, 0x22f8413ca4caa8ecb4bd00a1, 0x1659cdab90041, 0x49cfaeefc10042, 0x73118b2c10041, 0x48ae3f0e64d17b6b90081, 0x3805318210041, 0x32d43f6d4d0042, 0xa1a6e9dcae2553fd90081, 0x1b8c7a180538bf7210081, 0x210934ef88335c9cbf2e112100c1, 0xf2460c55e579817ebec700c900c1, 0x6f35dea8a77e3b3d90081, 0xf6931a22d0041, 0xba550021, 0xd1cd197d0acf728d0081, 0x22bb4a857304f90061, 0xc3dfb2bd902fb42c790081]

def c16 : List ℕ := [0xd2c59f9d61f8a4cb3e165d9543f9683f162e7c6476b6d5d1e790d40103, 0x508142655bd0135b2593b81d30eb48e8f00e1, 0xb6d45f95928afe14faf78e7b6f9f7fbce9491ecbfa7473a15d63c64007b21c1bf48d3daf077273bc29adf06ce5e5a065b88c2fa419eb185f1c8d34afbb68ea28c19418058843ac466b034fefd7c3c8aee8d9780e2542b337145fe3409937af416939dcb89c0d6e76ac51c86f7e1f495cfce021104e5, 0x1ec232deb6a420a20b55105f8fe9c26e68a477fc92eae9040088, 0xe9efefb4570b6ec0241b9fbb8832464ed9351a8706a8a06122268dc640164, 0xe7ac48d01008ae2380e2a89d1c205b343ebc9d80af28f30eb1d430126, 0x3a52ea74df46dfb0a137eb0d46d1d673a8ce4a75ea0400e9, 0x53bd0331429754abbc9b2414b33bfda5db5dc01210400e8, 0x6d71c0af1979a63818aa27be3ca6700e1, 0x1b4aae6dad76a22245e3088145e8c00c3, 0x7af0ecd534a8731fce7035e910835ec87026abecc2f4300f881c8d49f2b4000f0185, 0x7d4fe82d2534f2cbbd12b75acbc33c5aec38c832fa99040124, 0x3d3102b20c579716af2275fc03a84400a6]

def c17 : List ℕ := [0x1a9c7f4c260c8444df6b8a3146fe1676304b8f81430633e1bca788965440145]

def g15 : List ℕ := [0xa8c5f433a4781224cadb5c355e8cfd84fde6bb8d98803a56c8f59dc77fe517e5e690e58c3e113ec5450ffdded84b0f63ce032744f9fef5cfa25590c64a23e812bd58fef9dadac6f39f0733054bc5c074572457b021357f0566800ecea74e1a88f6c0242963832568655ab4ba4792aaf18f1042cdd76da27849668c248dcd5923b883880defffbbd21ae983d21a04e7b0e25e825ad88f730cf2a019e525a662eb9dc8c72007a3, 0x42edab01512ffd0f0a278a8b9d4a706fcc40ca0902cff6967ef070ee2b5bb1fc29397043f9f8f2b40618e427d21e00c78a74c114c57144295835e88bb9a9d09889f216b32a845205537fdfd09e1837b0c8be637b2f8bf08e14ee6cf029dd60e615282cc704dd5b50a6606e7b595b3a59ffe74a5fbc5e95dd9fe8d480c00585, 0x2008fe230584913081d22dfffc1767ef04ac2afbeee83486f099ee0a2dd88bbcbe7d3f994595a394c48bf493e3c396f97bbf540a1bdfc0744a5ac583f7328b3c481c37a5fdfdf3199b44c13ded2d2940ce14325d4ae9f228c8937a5d983d7832564f1ce82277225f33604a2c7975b8bb8a6e12f6b52b694cedc5e912aa7d90c67c0fc534b44aff7f3c0968f4204e5, 0x79845bc28c5de730679553356a2e06ee8764263cc56bbbc43f6f99d6d5bdb7c00e2439e3499e6edc60122075c67184e2f685f252c01b110ae8b60fbaef7d2c202e4, 0x5877cda64b158e811c450b340e5db32835233c857f646cac6333b32ed1f208141743a8b73f17a3a5b221da12bf51493bb00716f30fac15bf154ea663d8d3dcf8fc20265, 0x3fe912b74ce7f2e78ce78a3a81e01d437df01dfa5e692944775ae54f411f2148b1238097006d5b4d1b44eb16c862534314751f1aa4231781a3872b8975d66cbf48f0077109f965662e77c02aea4f6e729d49730093ba658ac845f614a8678f4d21bbd0aaeb559ed17d9f361e851babbe3742660928eff96e2539bc52625d901b4b72057a0622, 0x4455da7989eefba179b57a79ad5828f0cb9878a6a74ec34bf649b6d6c74fbcf9d27098446ad3599e331c9f93c2a05c8438b6a7fe9be3b22e20225, 0xad25518d931483b221e044a2188b813c1105393f387ccdd7fc1db473e1fb2ecda6641dec92b8e5804389876d684569e92ef1b57db259c8ddfec7bd84e1db8fdb046aaf3b641b0076ee453f702a7fc4bc8e66bbbf066ff2d9bb6b811185a98b10e49a164203e5, 0xb96db29bab2d1c85ec7219cb8004ac43f26df660977c3828047873d651dae4c469083760f8024b4866196dcf99b7f20491394d136ad78c8fe90e8fe680cd5b8b2d74e1964ccdd4a49fcb8b433420345, 0x60efb96f40e555c6b6eb2f74810aa9b6cca4e03975bd5dcce3876c56fcb003f1120d015086742de47198b947e8f8f093f4386705898a02d7e878b1d62a9663cba27915eab7bf629a80dd55a0be8fe8ed779bd17a99268bc67bae6c662c77852f57acc2742b1ebc2ce7302f163bd3ad4cf930a5d4a9fd5405b897b3c78d664ceeede175bd65d8d22148a61bb371ead694c30a132fda5a00a85c9efb7d9935c20525, 0x108bd1426eedcdf97c52ad3cb0a6a21613f87c9894f399f25e655ed9cb8146a21c827bac0ae2073faa985cc4d1e2d54b10c01c41bbec71ca328750adbf352ccaca6afbe2993f065daa42a6af6618f181413ada85ed911722d9d503569c672ba77a5f49dd7a68eeda24565743909d387a2f32649f28033692548757e6f66950c4d9937b00f3a6b0208c6d3d764e357200f6b79388d322cecd656d9200a432bfa20465, 0x1365e596dfdf97905e5e90ccbd6f0fd6a9fe79cfec201aa7706bcc7999282da820eef3d7576f5fbf06478a6f907c24de767dc6a11b03b988a30718f25648cf9608967f52511f628d1b2a520f6c8982740f5f042595404ae8274775ee02203a5, 0x2cd5d44b2cd4339ae60104268f9bfb53fea473f6f5ad4867f1a47d68b316f5bc8e633c75818e0de7f75ed337d55a4ec98b5b31275dbed4d5dfae4a67d1fc790e83a0ddfd38ffaac16ed7af09c92ddec5ab03dbf42fed7c9ed5d068e51e29f06d4779efc4e69491b1ef499e1a25da9b32ab6ce270a61f8809e47a685dc30c6780eef0b3d77004750cb5ff2be5db531e393417b3bed7bf947637ad8ca36ebb3dc033427de16b25f2f2404386eea4c97ce059610119b30e8f75d4f3aa2994b57db56e81161630de0bcee06d2f7c8ba4313234ccf2b851134205a5, 0xb93126dddb2eec6d8fb7a437c14171ca70d0dc6023afdb5159621b163e905edcbe1b3b8864f8992b674a74a603c731c3fc023421926ba406aa3416376ea850db9a7dd220c84a439af87e7282bcfca838ab87fae72dc18350bef5d35b582eb5846faaef67bdaf491eb75129bae81ad47ec60f63e53319e8de2f850cb08a46c535f6c26b20624, 0xea1e989c223f425aafd3e640652e641607a52634fd1d62305048c8493e5c9e0c8048ae6d56de677ac5d7b65b498bcd15fb9f1585dcfa462813cc4fc64f98aefecd0e6b0fc3b30c1f7a4b2b889d75c5a6ef2c639a9059efbe9cfe4636445eb6a4ae1249a3f8e4195509841f3b2baf8bd40371c0dc3b240c4b422057cdcaa3873528ffded45e0ac5dc8162077d320708a7701fe200802c8fb90e9e27279d6808e77a01153484db57e4b3cd5e25689c65b0653cf6b2c9f4ae514fa4d4faeebc688468d8afe7ea8b3eedebcbf703e5661da66e5fdfbd957b37ff70ae007e4, 0x2d877037f59be6f3fac4f07809993fc92b38f195beac14b7e9bf120d23d5b7645dc0876cb6ff831cbdb9c106cea5e2186e995470b27532bef1153bc07ec34da6c98202a5, 0x2438c3ec78e0ef96f3ff40258c1772973cec30bba6339a05d52f4e3c72fda0848420cd4c84b0d6285a7edbdb39210767e4db62a7a2e99747c80dc72189197399fe665c98127d80117073b74f44d257a9d53111ee20345, 0x69e2317a474710dc4a523c93c0519fccaf105359e84ecf5abc225a38d7cd99daf39357f66e078b14ae312dee7ea2b00ef6dafc8965af4e0f51213948f770a2cebaf319c5b6af7f79d1e0f29e40e71079adab1a0aef41a35e3c16db0a322084762a5d58b2acab709c01cd8853281865db4a93b6dfef3bd4792f7c1a7d88d8298438a8f41718edb9c2829c9e3a096103e9b1cc7eada47ca45ca06a2333f3139c5762a0404809406e6bcdea1d1e5b4527f47232dd49d7fab0eda335bff3fe3bbf0c115398bd155caeb8f3a1420784, 0xc1f79fe652e1e81aa433cd187fbbf169dbffec2e13305230a04eff756279e5c4283358de513d011be613f05cf1dda9690dc477396c23e0863b48d463ff8e48b9390b04ff351536e567dc784f136f2284c20386, 0x3f18d80fa7c6f3545a3177c1dec6adc6048da1bc54ebfbfbccda3db6b289cd2b9b520b9888e0285e379a4b27360f66bcaceaa6a5ba3e0e18450bef9b02fea69011f7dc555f572aaaae1fab774df9bbfb522da55afb181f8cd41d718d32f20b1241373e92dc69f9b249b6c21d6bd444a75237f6a560b851ae376818da5afae03cc38fc8b8d101ff3ebf67c2a6d9b8aee4bf4481568ad43ee4ccfca152f7f7f400c105cb96bd7186ec674ee87d7bf1ef9ce76dd3b1d3fc7e9d0d6f421d6cb113017e88396d9ec9b784f22b0dd608c7c9ac554df706746c1ed46f0f568a790dbd680575dc44561bbc9a9e5368012cfa2a2ae05b18b083e1c150a3bcd523a6e17c3827f996898c8fbd25b1940341940b9d2f4bed328b14ef31970dfa9cf483a583ff522911fd2e32f20ae00ba3, 0x2f5c3046f92cf2bd6efb2e602f8d57f590dcbd797d9d26b38cf5794f1ddb70c85cbaecfbcaced14ee14efaaf2249f83161e37791930700dd591ff95e127020286, 0x603bbe41accd781e90ec6bcf7a13e1bc91047cc18771939a3f090af45195d87408cb6efcfc55f58e34b5d5faf08a4137ef797eed29747c9eb4a6132393c42b774c210c09c956f26c958185804e343ca153301b57fa28f7475be778ce7a89adf009513bbfbe50d98b78eec728a10fd526bd66269a1b2bf7d938e4ff1ba13a0c9dfc8c401af2a2cff8d06294bb7dfb507d504178e6d4288befe57a47b9809b170a00d90cd4b537c6a3ac191be34420f20db3a272ab8140262d21943c232c6a05dbff26d4c559e0e8e6f3e8c097d73ce141dd6d0226b2cebb550302d68d76da247c9fb682e4fa769f8b6db00c8a700b6ce1f0fd261cb685543673a3de1749b1f3768b46e8d5397a204bc125a93a7e0630fc4c2e74a7758332f639658c0ecae5204dd02e36b314ee7423790654d355fa9d1e3aa2abd27b8ec2142c62862c73def13970e4bb8c5d15707b6b5e13cd26ad007c4b606fdf6a9d3c311d83d850a8313c2c8dd1f2b8b72797b414d3968b79e1c13edb7ea33c33bd41307970d8fd623d2b2d2243239ec6fcad0beafb859e5d84b6cb29c9cabce8de64a0ce0aed0dafbab43f989d50537ae703ce3a94f84f5b696e7b7e39d70d1a12059340b8486bec8ac3c556a7e4205c96f8c338eae7e81c690696345105e65a7305d42306b4e771abe9ec566f2dd59fa6d855e793cd18c5b9dc757580703e9c2d023dad40dd8a217c581988c0b4c0c2c737b4b6f6a279b7a52238b11ccf5386d9824c964b4e4e0fe6c46d227fa2d7c1519c71bbefe106172b83f1cee431ebf93aa1ff1152763abaf8670147a0570a819430d537853a39c42abda67cae5657db5dff758555d9958b24c0a7a8f9629d7a29d39e55c8e178f587d3c88cf8a19531278980bb6345dab272a52c9d42c891674fc6b457e6e88f7b48d96ee317b70f83327ae9b04f18bac65c1419c04d422a5b4d886604c2984d234be9183e499b6c5c0fc5332f954a3b4d99f79cb91bfbacce279cd2b8907ac5e612cab73a84501801af77a4d175407d821404a0c73a608b45100df6c67e081d524781622, 0x4848c4c1b492ec0b6a1c4a41bd22e53ca6763d30d910ef32ec5ba072fb07bcf9e9923bb493bc0a431864ab7df788537d779e2b120b44faa291a7f124b9b86374fc06f2308162061ee20afddfbd9dd49bfa7fc9a78e6e6e1d63b57e2c4398203a4, 0xd96634acefa381e6d0f335e2ab74aabbab063ff2ddeafc7d93235e54100bc6ea0f64cba13f08624c65296b871440b8ac3e3eea4f0e927b3bff5ec4f2518f65f48a9cd43f80b40efd08efb5e39f425cd7236a56e7cbec2253265a1a8c9d1324d83df50836b31cd455679fb48a386f114cad740d4bd478ffb30f192206142a7a05e3, 0xb15da2ccc68dd1289f4d0a16ba0d62b7e1e0856b2a9baf6ece5895646048d027da2fe14dfcfdbd7b500432d9d7ec6f411ea81eaacc96e46b65a5820266, 0x4b478e7e763b98051e6d6af474b92eed00095ca02467be255208a28029f919fd3d67d6aabe53bff8a67726398f2b96e4d35680ac3e8f5be4d37e8012eb64f13c202c5, 0x548e717dcb61d79b339542baa960f68bcdf982170aa49a5a130b00a680db8d99384eea9933b883b87641241e299dbe3ecbed60acc486fe24d8be86cdafdbf91e82fcf4c8241faf979e6e6ef249d232782510aa70328ad08acc0f4c2ed31516355a4425cd4f3c8eadbcd4f621b866fc917b4a7a545c4bcfa063a9150d617971d77b4dce6b9b11ba0b651cd69d839473af310fbf9c46342c63127e718c3696fec40ed0512297fd428399c371b983dea46345f181d7d685e99ed793cbc2398ae27111607252f59e0f43afbb4f4205e4, 0x4c9ba6917013888c5a516faf5bcadd49150b47d368a90cfcb46717f4975e963d81ae2c79ab05bd7f3508ec9f25572727f45068763f5ccfb6ca2245f4c9c484cdffb67655680d5863e72019b4870df8afcfb0535f95861e943d5582271067481bb51788021f7c5a046eac27c8e4b2b156820326, 0x0, 0x24c3b85c18b325d8372e30840c719f7b7e87036db4576d5682e0ed1a11f1b51e416276f878b52a95e0258b5606f66607c6f8aed9cdbf8cdeff7a45624601c6, 0x12c27765717a589046fcd212198d67a906a09bc8471ef599cfc1a8c937e6ed60b0e740e6c992fd3da47f21244382ca508ed9819d6877b82fa4ba990352462460206, 0xcd3573a571043fb37f1a3b287e847ee77f051b31b4a209bd61ff9246a1bda677d0780f95e7cc9f45962d02dc335b53366f83c20206, 0x7f8dd9f5f4caea036af14024049bd79d309aa807ee49534d5b983a4abe2e7e5a1e47fdbd082ab3e477341df7854c13c66960f5747bde8fd6bf4074fc75b441d6ebdeaf7307def20bdb46e18b7e0202e5, 0x4b2b77fdc3ea128864af713234e9aa99fcf9b7d8a92a48c31291d4df3738d38768711a8440ad367e44fda41eb986c48a914bba4dddf3228f3bba4011f053311e051b78c205a193a5202e839caf1f1b01e0316d364943cc571ab06a673b90921275d4e9373564b447da50f72227641c5b2cd30d60baccbcb7f3abd399305615f04075fe77b47ca9657b4ab5bdc12dd24a9fd9ca94b2c0359ef268ff26c69833badd0cbe6f17bf2bfc7831e9d6496e54a5cdc86fa22e3539804916c771361567e7ff80ae58f08febc0c99533525de4435eb71f2dd2568fa3032410666290fcd714b788f190b55e3695a8bc9dc8851ef96f8f5881db6594d2925b13598f43e6e548dd70e284b7f26d32a565550c268da458092521de96042d8a6cd59174a7fcf7afcf4f22754e24fbe5b351655592d2c913f85f5efa0691b7fdd3c42a3e8ef79999548e0a08a4, 0x3b36f2eab4da5958998618ba64346fe72fddfeaeb3c4f730637caee6ce633d1a71518fbc6471e08961a2248d0e82f21ae205a032f82f820d400ec4a77fd53536bed66d000511e727327ce6b36d3c38791781a3c6d9270c177f0251fc89b7fcedba0b09a7778858b97976a9ae11bff7731eebf0af3de444087e4d356de9163df3809bbbc34ef5eb8b16953250bb632fd765aa125e2d10f257c1c4c2d1ce8ccbebfb5d933a1d13ef08525ea06930031deb7847ad0fca3f82ff9c6374ba2dcffec77f9dca8413618ae0c761102a73c904df2d21bd0b94835fa75422c20aab2645883b14318c569de79d93d8c127af06fe130e9f110a11903292dc483ac74ee215274cad2176c0f7fb46e3ab25169cef1ec808dbb214bc86fe751efb0cba0b12e67799e1eaa9aee611f2d1c800d309ce005418434c56547a875fc63a2b693a819658a80714980139e725b35f48d885efd49619e9f9d91463fb0fdb2ce3bf97726817bc2a4dd4350ddc06eb6f404cd49d8e8416daa3f7190ba56a4b41207e14f466e08618d318b05021f2bf492caea836b9dd26b5895b43b374e3f6ab65946e9a7a12d9f584daaa0abacf3e5fadab69bc3bbb35daffc1c38d300d4b812588e333e269aef917e0aeeca8d58e4cef40874178b3a6a95861d968183432a91013ca97fc7375f06087f1c59869765609ec2beecf9846185b7f28a6936d787dcc6d9408f23b63e0eecc115df0dca5118ce126e85890915a9e4aeee381ae84139c5497fb7c0a3d13e29541c54acb2e40a355b3bb6ccff1330bdbeb51874e3ba1d11c58cc64700a0516777a8a731075b2e668c741f9c45e600bb6b86de08b8d2e45adeddab12cb9eb5a78a970fc6aca67a3edb0f78dfee4c7e7affae2dff96d388d2bcd67a44025043f717742887734c93bfe42f73b4ae9424ddd890861c524ea346d1e907c7c15ea9d8a973ce243111e6c440fa25a27b26f5eafaaf491e44ac27055e076b6b8b336dd8c142f4fb799022ce79639974ecf6df32c5c4205a0f40713732d2fba3777c41a7e0fe24970d436acf9705bdd4af3f8f14426e72c98b1d8ea2a4d9c6e86e78f38377daee1f1425c2bf8c14aceb1f82d4b14dc756fe54ac40d7218ecc75c044718cac0491b8ca49207f12a2, 0x9d6b0839426a78fb0ded2282d0022202852bf2a9d11931fc61f77aa0c259de42c2cacb4a109e604f2567a1fb75d8371e1fe49ddd97741c8f4641084d16e1c1810ed26947589918f97d20fb54113f1bfdfe48e3937d65038020325, 0x4594deb14ef9e364c135bd2399475cb8dc7a2578135d279a109577e05e6a0d1043c0b34c95ccb3f84679529c5e3c93b707ab78c08b163a59afd890adb955583c78211e7b674015d556e82b8b29067d809b23ca815c3b9d7571d892003dcf257877060406, 0x6c8b9c4b4c1057f84b8a4ce5650a2a97f3cc1232c7efd19d51d2929e53a12d8af796075ad9b5db7b7a679657e602fec32d02ded1cfd13ca6581b8b393fd929d6abc35c58b23bb2f9c85db66522058372548556db1d0e2c3de9095b0b4e4ff28fccde895ade712d718dc09aedf1dfc3c4369e7b73924596618256920e0e53fd95a7eae006a6b600c8cbbea5d3a5f6a22cdc7a2514198dbd1d71576130d1583c0e3a8d6fe3e819cdb205a2fd0c204caae1cd64edcf43f853415510ca4ec7b8893a8e4c9978927d639e2d9422be42f9ea7ca5f3834a7c32e205076c7b2762bf36a0f9234948a7b7a606454aec411abd1d69b350ac56b1bb7cdfb58f870e860d7402f7f849388f8dd233d76fa6e7bd97547b034aa1bc59281090b20fd392435c480b67210db791650f9a3e81969d48138df3afdd8052fff37db99b92b9f05bd4b74f9992869690453919accff1f4f84b82fb0ba857a1232518ba08d0fea9dfeecf5709f44db04fea74697678b8d5871e77482c73f2bbc50883d56dcd8c5746fe35d11cb92ebc2309e84f708a918d69a58b65782c2aeed7332cb940e56a1dce5083633dff48c96f9155ba907d64d02abc33e2d9801ae02a4166ef2ec505f02bf1aee3f04606b4b8835c5dbb32c79ec62364cd883ff56c83640ce71ca2e304c0292d1efe3515d138dec5c1ac8d4089e2e5fa328765916bfb1d5fb92b5841417c6569f6541a07f03a033f2123df7925b7e1d4bacd0ed120c7582483c0aa11691029006e081fe3e15e67d06c0e399e445fed887947d7c2da993f85da206ebf32036307dcadc8b1a117b7fb9e21e827293e53884454a217d6515c094998a8b4a1ad38cb6cf16806beee82815fa991afc58e974478005be408aeccde1fc13f55ca899a01031ddaaa887c120353b275705c8efc86838ae03d4f2675749a69899d3d3bf989a7adf160c5937ef7672544a6c95e499bfc8568c021d8aa6cb7a3ae0f7a2ce73d52385ac9c0c0821ba62a9b6184f10515888cc13d541805deb607bd1c6958a8d4ea00d8e3b0907e3728b4a8d936e0790abfee24c27e51a9b38a662e4e529fb6c34b2cc4037c4dfa68989fcc9bdc9bc1ba8ec89e791770f824907ee133d4c5c0a05829efee30ee7ab5046f0daad839af855f5a78e30f4a1061be603b1b0dad48c74c6f5eafa90d16ee68bbd6fa7c788df7f147a173472238817a1f7398d4b95451d2070b5229dea8e63cfd33d04207747ad1f3ca8f40bbaf1f406ad92c218b5f672c7a21622, 0x124c3331b8790e31102b80b8496b224f4065ad38a3771cfddd1247ab7652df49da9b03720b406d35c9907597540d7282659276286dc5a11763427ad459048cb64151a00b4ed9bf63c9add8ad52811443299e7fb8e5782409162962ae90294bf2161c7638371f9d685639bc044dac86a558d5f9a295c3ca9f99a0072ff6b766e2b2841a3ee737aeea3988f7cd0c97f06308c4cd302edc47dad1d4edaa0dd0de40885aae1c2dbb1929388d543b0064bbbf3b4daecbe83de5cbbd56526a88f1fe0a01544b59bcb6fe163554f67cf434a7717a4fb763ff8cdecd82e40f90ce6e5ac1a30e67c99b43953f7ebd3017bb42bc07782478ae1d3129290124bef887673b05b610496708c752be3c2a9d812ef73846931a0fa0b007bef07a85cdb1cde8b00a15e5a7c6c0bc3304cb484f8762f5e86c2e3d1b40eaf59c8937767e551f43e01fc7f3eed0f91be662167538687cab66cbdb556e5ed06337fa639cfa8b220698ffb2981ac461ab249e1a6264660194b518a912cfca58edae4c93ccf97bf868ca2c962ddeab1274b0b6903019503e209301a1e441e870064b7072497aae3cc9c34d89085149bc05dcc9c621eb57d631ea3f04b3a0fd3faaaa9d4833c593a4e4d6c79045d820521a3b138714fb1050bb8d6a64af7b247d57f70942b275ca5a3bc0cdc333e06e12f5120e5a8ea4a91441866033ec579955e2655ca69199374b8173eb9d73ca6d90c8f1b4bce6ea6b6070ca9affb8535261fd1e9d56227c71a532c960136473f6522897b984d51d54178545cc73088f0d0b1f595f203e325f008cbfe0d9999ec746004506e2de49783f68ca244cd5df4ae4061e38e35c1defb3aa221e0e4ea4284981b06cb727745e2b0a21b78a3747621a7633244b412213d3fb51ca2a092b33dd3070b3b17c4294db9b9b293d870805bf3eebf94e977f1d19530092ebdc98772f8803ccde01642469c42aa8a5e00cdb6646e7ab4584eefa978066a84744e0e5b17df21da654e3681521e04e4a74faa161bebc7361d2768abad98d74a11f990a257bde07379527ec2e522f3779bfb0316749b72656274d5e71d3a311629fb1ea280964a91585226bbf12e464f68af046f7c439171d84fe05cccebf5aa68b8ae2f668975575467e65b06dbd1a39da4845b0c4095944479522c447621f2e7aaaaa5463447754dc02afc1db12a7ae89d280d66b4274ef2fa82f5db592bea4b7ec969474f09fcb1f4b1bfa3de691d0d3ff37ce2d293dfbbb2bb3ddb126096b325fa6f0deb0a0ef3fb037b4f2760f24f0cc3, 0x4a71f2717f415c350ae2bf99e613becb2a314bae0e1f12aff460010783148d2acf483912a6c8129fa0a990615f3239964e768787c54caa2e7522edbb9c7eb6fefd2c0c202c5, 0x455c8b2faeca7c2def4fc0f23996f67ff1cd96afe3e3c7fea954928eaa9a5de07ae7fc2bc0f58cc25efb0b9f92b6e95b244494321aeba5077a89b8f62facc5081d7358e2fe4ed0bd77e978e6c0e6e89b03293357720324, 0xebb7d825d212d11e213dcd4af56e7695d7bbae393d02d04fc2396babeae5e5982e265d289f645e6ca4b874bf96455adabbec23c57b83b3fa86e41f3eef70ae6ab8b5166bd4db2fddd02957b9c60255559ac826f2fa8f42e3b928b7c42c65c3c9cc83912328c049d245613ae83d88554c1e20445, 0xf80581cd4689e0e060f3d475f3680c27ed8d659c22b8ea7807a2967b923f98097e2a9f1f1bfd676f1342e356a78db66abb800cf13d11238c465480a6b8308eb9ebd8d980a66d8080d0c3a8ffc96976984d11ec8aa736ae40b347fb7afb941a89deb28dd3e2cb2a7d4e22691bb3b5bc9cdae4d020425, 0xbddda1aaa8770ce9ab7d4cc294568faa5f751363600667026c62a7226b4ae467ae6ba2ec4cf313e616cbb50bcf33bfac8a66da31fb99fd513ffd1595ccc0d11c4d990f1959c3350a49302444d8e2a19bb4cae4d2dc73311a37d5a348d060347, 0x52d7feff1caaf8e22627afd3fd4a239d7828febd932dfc0e19cbca53645e987cdf6ac4827d844bc9d04196678c5d45b5dd0466e50ba14475bc87c28dae6f6384448250452a0245, 0x1efe52e6b097e7cd6732934fc40465cacc3203fc1fc10644572f3807e2575683f27bc9860e9a08517355e9a388956178db5a905b6d7a25a8416e78b5e11342e6d1190b43b79c8b01ca0d61d5a31ffb5dcb605a788dcee06b35caf0f40a90aa7c1f13ffc04cb420465, 0x6a37e926b69f95dec407d956184e09af4dd9f161e38b281cbcc803738f017b2843e2f74d2a01919263a876abefc7c2d8b9ad69936d8400ce936a5992e77d10141ed01c49a349d2e4b2c0316b64dc73ad45b02ff28f4821d77e8fb9f7a915e60493f6cc29ffd8564ccb56f25e74f56140c7f43ddd894650eb884b142c3ec5b10ce072eb7cb0eb9dc5ed79bbd381ad2b446ec6204e5, 0xb0bcb9d7b3f0a97a598ace57ae0c76ae63a7aaad02b28d774ea814a0021eec5ce2aaa2a8decef6663eb4e97dce9100edc8dd5adaf7719b09dad7086857d899ad8000dea48e565b3716ce7abf5c3b53d87729606985fc96789338ce4fa23f9e146d9f6cfff52eb3fba89988764591e95167968a3eb1ca78ad580b657211e8efd9e7e448c5beece434f66564bada0343cd242ae3d942e6c866bb9cdff44cd2f606a4, 0x988c343c4139ae17f1885b37e9425552fa7bc43f2a54bccca7c7590ab274fea5e9865397247bbc7fa3541038af53a946edd1da7b1ca20224, 0x659e017c37a6ed62c99423afa0b0de1c8930a7ce60e14feffbf92455278b2949777913996f2b55a737e4dc02c1c2f928d9046beda08cf237bfe82cfc3221cc86ad6a23dc20305, 0x87099a48737c7826db6a89ec55127ecd8551bed759c5b1252786620cc2f73227280af08ade1741bfa27f213d3ea3e9122832ff34da0e008049564b05020a538b3ccd81e37c368568a7d57240ebc9fd50b3b240261c92ce3a7e5755c97ed9091707333417991120ad9d2ad71030aeed34aeb27aac1ec49393ac22f57d514531b75be9ccd456db60a45579f190eacce7e35e0bd8e5a5a1708ac198f155be6993645c1c8af026f6e48456c9c6ba7953a3d7f0ca244c54dafde3218eea8b9e1708584a8207e4, 0x8ee4b15c4f55b16a6b858b637bfae47a8366c26838a3900f958f24f3297e7b689bb3e756e2d57620b8ad1f33992afb41dcb63afb732afaf7e7a997ec7bbc7eee8c95ae8b9be9f33b8d3202a4, 0x1822ed44f906da9ba8df5ff21bb44ce312dce8a5c98aa248d4f51c6e1a826ff8fc4936fbd69db8300ce643f57f64605c5eb4ba37c3c73fd64f5f96dffe5d321b9ccc95f2c8c27945f76f4a237a05a78e79e79f2fece782ffc6ddbb564204c15c0f9492d8b92c6cb94203c5, 0x867e59a9fdddf1c5ecc374c3070e15656102234ff5c4513e74321ad22b29fd7d1325d346fd82184c0cae220ff9c32c77694b9b72f26afdd400202a3, 0x44b7d25396dec743d6d5c4b9002ecf05c94711cc93234a5ae621c3c38badceb393271232065dcf264266f0a97f15a9055609ce8074c0a5cedba116769378e347685b112e2a12a2cdb251f6608382db62d3f37bab7406ba916f77a8f791e86018ec6800385, 0x50af05e7e472beb9dac905f5f447969cbdb9d77e1ce4dff5d2c6d44bc72f467098fbb4e2bac79b33e0832d2d89d2409b3544c7cfaffe6c097e91163d798bd5864c0fbf2caec43c220325, 0xbbd7d5cf313a8aaa0d1ed8ee25d6f957d6ec2a7363522a6fe0224e6db6849099526183153274d3399e10292cfb9589b028a519b0c52fbea0537ed8420282ae2abaf0dc18a501e6a4fee8ae01e03bd29586da3fdb01014424e1791b123d063e87b1061ffc58068a2c2c43b5d8a9a5c522f5379a79b8cb09331cac9cb7ac8f18acceffd1019d788073308b0ef61e910dc092c56b55c27629de203c5, 0x21ae5d77af950a98b7b8d5c9760aad60b1f2a1b21ee433a3673633e8ebab26e27ac5a10d43d2ec186edce41c151fb5f7fcb23e6bd4b164c28ef0332b5b082a5ff993520a0b4dd684d992f81c93a5afa45ef2c94900daa16b235c14d28792b04c13f18988320942358fbe5db4dbbe649b64a5f31afd0969c8d89563962c5d9782c0979c7eca61f0bcd2a9e4b06ce2679a3421e220445, 0x211d2c0d548653a007a898edde6f7bd6b9fa27767fc1257316c406433e1fd24d445594fb9bea0298d38452dc69266aded854cdd199d5b143d797c87ef78e88d6a041226204595902a58512b312a5affb4f2351290281e7f30c4a5f160feca5a91d06a8fd971e40e0443904a40ed6a021c203e5, 0x91dc6e2a2c648792564def7603cbc8244a6aa163c1f07f6f679ae524adef0066eac7ede1668a03fefe542f12ebf76774f20b41f5830fe9361c8f1b52b0cdd577925479afebeea341a89d89716cabca2bbce94cdc590721a38602a540585d02b7b91930938e406edc41b118c020446, 0x4de9b55b0183694ad517ff9f096dbefe8d833c2fa30be364fdf55070486e305aa16987af0c5dcd842ec004cdc720be254e956da818dfa0b79bb9536eb13c365838d48c60ae35c007479e9ad05bccf20d20e3020344, 0xa8fb354b7077bc10cbadc2578434d295483c909800d34df6da75083c63cd44ced7115771d63509556b3c83b2ae9bb356350d36f95b348a070959703b4847d25658346c2bee11aed820326, 0x2bafffe16a983dbba919b32be29d5c2f157935a7e61cd449a70e94d993e42583eac5403e81988535eca517dfc9859d25bbab409e8b46d573c638f9e293e93873c9988d5346a437fcd122b8b7a3671bb6008eadb25ec925640625b44bd921e40e31dbc4c9a573531641145b9575749ce03a52c2cdd28c2da6862efd7db845cc9e52a81d3705843f8a147fc3df6d4923a2c04e5, 0x13bd83d414715be6afd8265a695c76b023cd9f14248e1c009af5c2a823b846eb9755606ce514c4f5ff7d81b4dc6ee0a0c4dced2e364752324d1869654636827b52f55c7cb7934706960126156ecf025763ef45bbacd36220385, 0x244674dafaa9dbc8012785a25c0d108146c73d28f303e2a9ffa5ac6402f875acff7761a0e24268e181d1156b05d28c38cba6b8c16c58bfa3a299f202a4, 0x7db36ccdf9ca24c86cd0ec64d8d6736e5801bf0b2b704504b55fdb0cc7d43d83ebff9bfa919a57eac1c3747980891952390db3f414d4a271aafc421508f4b0fbebe53863c7665afda47cd65256820266, 0x776b430a3fefda5bd86ab8f8fb8e644810fd4820a6bca87ff3c45cac14261973ed2851b633e15994000c1843381ca2a879f7e3743fe941a4cee6a43aff14c48e7a1d92c00631851be0a29a2753e36a85ddff18f0ca4b1701e1ef629fa524d6038241d20ea57cb958f6c73691bd32c2711d3b7b10c89bc18f8c772926c1b0eb1c7429cef3d3c8587481d9a3c423451baafb4a737dc572688356cab8878d043e6f466ec9d7e468dc4204c5, 0x1be38f1a5e2d1178a3314f070da1657a74cdf13df422aba5a5df75255092bda3b9aa604a6788abecee0530fb6d69d7c0f264a878a95c91610da2bb2c53bcb51804ef220cddfbe52512e523814456262285239be41832f835292fbe31272b305a5024cce7c958bfe1dde5e11f6d4ac54e8894876361f29f90ca53dbb02f968045a9a2c05b17d401873bb4c80990fc6c7de755be16a6653d0e2b55b8c758651306a8c356b36ab7051d7c6d1a8d40961dd3ab20c0722d94adbf3adeb05731c44b747d8e89c704d7424448ee40cea92dd553569e58828497a305688add85304ed387039dc4e818ace7b0898ee56badd123dd7152a3a0813dd9b7c5ed9b789358270e66ce6918512b2d6b644c8fe685b8f7c4eda61f33383c8e7a0bb20a3e4ab4237d02e5d47c6f066b1f7923067dd5f25af79b4b5073d7a0cb080b055c549606c6fd0793c1b937ae278f5d749ad56df330d906eb672c9218059eafa0a41e68a4da190a75bb384462402f3c345570dccc03125b5239ed5daa032d91126027f5a1f4c842ccf5d55725210ffd7dde2be8c61969c125de33df05c331816601af99a80f9364fe2d196db70ab0eca2c1a677b191b218216764c75b8261269fe1a31ddb651c8bd604fc9eee9bb8ba973f4135a52200a41ffea29271a1b9ef4191f0b7db45e5a2170e8e05ffe5726fd5e6aa2f86beefa8db55a59a066cd6ead323ef1e76d90c0c63c558fa3fd71b882e7f938c4a605a7541bf3d2ede694997c3f7f0cc1124ba3757f6437551173e25234044b9a775962be5616ddb135bec9a1c9407e4c901a88089a3595d011f340a93b50db3f77eb73c36300a4a3a13cbe9188c6b5f5b9caa0236589fde4f9c7fbcf5d2b70cf2674dd8ff0469e229f94baaceaeee700559eb63503e6ede60eecfe1f1c105564944c06f1a8222193d46d6f2757017558d842aaa4bd689a0f63, 0x2728af0ca41991eb2ce101e09e18011ff304c78c53efb4fb420d3a01f5872ed845532916da990760352c83418211a692748d1c2d268faa5fc3b1e3b0195d76a5a8c6842f9fe47c7c4f54406e3581d740ee9704dd2dd1fea2d56f778fb86e407a87129423c83098de320ce2ac1253bc8a985ca42dce6409106dbea5262851069b7430e226d5f3aa2bf66023532069099b18de6ab05230e5121bafd0acf8106387aa21ea831deb7c85f0112f1508ac7fc9e0a014d10980463859a49111653e85510b7ae76ab32b1a294942e2ae81aa36a62fb0c6b96aa7589779b2044d8b893bba526dab9e612d0b180aa662889447b0027f09a3901eddf37e6c3eec58f9bbc29c82afa47f924b40d6ef46009f54a1ecab3e25fe52d5ad65d418978b3cc4210bcedf7ae773b1fbcb14c375cb726e46219ea0972cd79bceb8978f8a78389c856f7f5403402ea1603b358a35ce9b2980a4907641740e076f985e6bba79a797277225eb112e4d3c6198e65dcbde01da7df5cc0a41128fa12f27f93c620aa3, 0xbd027b61d2518ba899506fcec14be7e1a20f589389908542b3fa7327483ce4c56ad9b075df5be66329707f0ee5738e9390f69e329e1dabd83e06c198db49ecc5bba0a8e5dfda8c65ed7e457a33e6447c0775041f5d3a7a0f2278ca2c56483afe6b65044278ac848ff053d650987d13955339b23cab8fbeafb79b67e9576c2562aa46297f02e2502e8a6f2943a5fa0191dcbbc0de72c11c3ef36c1d34d13f980db61a0745844dc1b521aa03e83f03a29976494a0cf1fdb602d8f4d0a1d4febf1769f2d650aaa58f274b4871c2a47212e4b5978c4ff3a2594ffdc6833fb505f1526c89646095970916da17dc15809b297f74c2110d061df298c90d3230982119f0755ec482f0393c13e5272ea0d83ef73edbef2a43ba2dc70ecc6db52530beae7175aec69a8a5f924ddebec7dfc8c7c868e400365849d54fb2cf3dbf066317e7a69a823f30bfc652ea46568e6dd1c94b7f3aa8452ca451f93f2ad7c54207dbda4aaa4fa95e8c4023604be7c5bd31dba9e923e5026edfca002a939afb9daa209961936b7857fef872e39a0bc3, 0x4a865308ae94336bdd451da56e7d2c38b3e2a47c9cc88d6606662f4769eb8c872cefda9a5e880812090679a9c7627e19d2df8911f7da7c7d5931cdae68a697b5e3cf18a171439e6dc4d1c45a5e6e05ea20385, 0x35e52553671c33a77f312a4ed023b40fad1de92035906b9b07704176b904c4796637d50e86dddbfb59906e7e01f8f9a7843d73205964dc7f408491a03d78ea6d441818ce4759cefca6ba9edc313d97df22113986c7b2d3596b9ff2d76c46dbb1b3d646c038d2ec204a5, 0x121df42b30233d3d7da69a781089d4044015e525ea3814865a1155a998ea73d193fe9900de92c29442a89b1f0a20ee73c9dc62fcd727d3eb4fa9d0a44db0a821b701624b0c2c53b10e5370facd1a740d4562ddb39c93ceb7e1abd2c692e1c1b4f3fe07b5408d9d2b4ed1584e114a24203c5, 0x2af05c393b588619c3f9f16e43c301766581ec133bcacc7fbff6573a2cdceed118ae7d5af6f607d073feb8fab7cf302c07e9db93956acd41b0ae1c324c72e0e92ad42f44a840f571496f50f6fa35f05abf831d46836405daadcf2e778538ec55123a70505049a2cea529b4a6a57f14d7da99cbea32222877ae45ec54ee835642e420405, 0x13ec6819ac5ecaa926533c7ca5b2f3f0d2f210cdbbb2d364a4ad08039b2005b219475b894a3b1e69266ce2b75dacf32d3b657f8889144b58be7480386fda2ceb28e4ce2e80f5bc9717b8bdb8e31077ea2e731ea8979772d8f0a2bcf7d900d760997501899d4c8203fa3d0391a58d82e129b893199af0983da7731512f72185866148a48b01a6e497c28705ca98c5cf5dd5599bb2b21985fb31af94b63b385d38e16014ccc73d43617346e3d9293b19e86b2e79b6bc9d13120a10efce9701c5b04094a5ef888415b2de4d07d8a102326fa64dc7d63a3c004735b6550f9380b8540e5b761a5666129de8beee41bd2231ba8e1d04a89fa106353323c771de98b7746b6f0e909092c8e52253c8ea34f579af24876b19cf45c33a6792fdbb881c0d54630ec624f7e33d5565b979bcb42af08dcc9a55b45d57605fbe98bb53fc77af1528630ac08232fdc9ffad229a9971b4ec5e169ee390aa5840d69841b234207c4, 0x2c33e97bf5f3e8f7de857b405a0c6e619d1c2ab9683125418a75e1b3a9ea0c5824d5c97131974603111208a89d8c0435a513dc71f1f0ee9ace8d66e17430a52c037f99da0dbb2ad2dd37d4c93814c2db36e0cf89eb0fd7432eec58348d18ef737b9b0204953e48563ca44472b28f823aa6f5a3003e4, 0x2e9e97e0e614729d94c52fb0895d904f7913b495aed99d10ecf98485282bed075e8627a4da748c704b255370c593ae86209e5438364398a3b54d97229b93f18e8ed995c9638647121f291ae336a0de7f8220bacedf6e2a8f4b0efd9f7dea9cf9beefbccdd1e78959890e5e0463f7aa9fbcf2104c6f2bc0243d8cf1c2e51034f2ee4fae368dd269094c8df9a3e0510d6a2b6456e8fdcef5802634ea00f08a80388f79f5b256f3420485, 0xca9c3cba88dbed0ae3e8f1b068c6f087d1acc77b1af89d61b222246c43183a90a613eeeb5ada0f05bbdcea1e0a16c62d5990f2275e0cc75afff49c46578dd145d29029aa88ea98cd2902248df0021a7c5781c49465003e4, 0x78a2bb11970f622b8f67aed7e6d9e556e61a558baaf948ec56d5d7e3e066a84607dc4712e409bf3b1f423cbb59102254d20bd31d6818702aa95ec3837f2275b1526b39462baec801f9d75cfcd99f89b61378c1d9ff1c027a19c1b60083888f627ed0985e9e201258c95d90427ef7928855f220425, 0x563e8ddeebce2580f86d9634f42061995f1a6c31d7594bad59b92a13033ba1c5850b2c73546fe65a0d052adbe77c1b3e6c2adee071a98e726f58553a48e19250846358fbee99748466926e88ff67c8d4dde7ada3f1e2722ba1f5ab64589f52fda4790df604c402a0203c5, 0x87fa1844bd5832f61374365d2ef8035d6d1d57ef438840bfbc1bf88a948ed128c81570e05d2073f7dd1c224eebd0e3a4273030654c80f8a9e311b4541d9c2c83145bd29da4082e155fea1db6c19593b73cbba1406ed928f1d3d566430f3e7090e95a5f574cd635279871831bc4c4bd8b4ee007d47507b2f172db06068c1c7c3fb4e3f98ca77be699a3ddca9adccf3bfe1cba170b072af3d3df303290a20d0485001c79f403c63e6b9318c82d4bf04cce8c5811799a7fe52679a7e2cf05727954071f28f1c0afafa97bfeec85febd2616d37f5397fe0f358e9c557ba8a551cc0e9afb2de44851f2579b5346834cebcb1cba57b4d76327c929ecfec368666678d9278a8cfd5190718d86750ad98cf4768171363b1fe342609124541f1d231af2e3a5441f26dfef56f8c633175cf9fdae079ca80be7bd17e9a34f6b5039771b9d3538c2e1bf5315c2edb5e83692b11eefdcc941b70439b1b6c3ab293b4c0cbae9a54f7eb08d8cb4a6f976c81eb8402f4bf8a2d4ade1482df12b862ea382ecd3458090fdc50e8d0e6aee67b19b141706f7286dbbb43e7c53565496010f382a5c5f8c1c6e0c2ae0f0dbb86c7172aa3f6068ea84b486f7cf45428e2b8d4c361f98bb48da3387ce0e0633686aa0416cd6b3a4c66cb72a4ed7b794c1bdc1021f9c89ec5c992c3b74d139f40c406974c4e4444bcd6490190043de68217975421a234ddc90194c636847a465864e20dc9abe1c89fbe96b52bd80e0c5dc0493e7af9ea155feeacb3e32015f082fa31de8e1b7064d40b2f8e98b539ab226994712fe0641bcd9d8d1d82dc926e0e35e0fa595ded2204a57c967d722057e44fc67792d917d8d2d95157e7845132b406924d58ebea8f9828aad8caa2fa65b05c03f49f751642ac6e619f0884, 0x618a3cb80bdff6e7b14424148e81007aeadf7ca4e21ce26c1d5ed58e14a260e9f7dbe83d692e3869a18f9f9916008acb2d43104ed2358d2d3e7d605e44f204e164422a8617c2b6be013509343d739f55e049c35c3cee1a2603864bdba4de6a31e10e57a221f7039f004cb1d43abd9a997813fbe127191ce2c5a51c2cfa5103aac9a6448b6fa4143c92a2749ae60dba7ab6eda3f914e9707e9020505, 0x304470b5dee9e887b997bbe946e4d6388b465cd12c6064be4c11971016d4c7007047e3d7e228a7767ce32a3e8c361dc3fe1f41faec11ad590c426d1ca7b43db0e2e8d3da808663d3bf29dd94f374b2810c178dc9f75e3b1506c8894d970122191a59108e5dbec20444, 0xd2789bc9e380ca7e0454b57fd68b0c15bb0f037f58c2523ad554c414acc3d9dd90313b2b6c48326b12b4831c91b32461b3efbea5506ba719657bfdc5e4b920303, 0x170e23d729c46a26839555aee5c77740b9c1a6a7ba045dbad35566c563d1153ebf3a032ed905dedaf8d878ec7b5b498c19969b77cc1d7a7f56d18535494408108f39687b7fecde669e53ba0d1442560e7e73d0405cfde6b1645a3b997124f4ed6718a460b10734f757ee795e92a10abe08dcc1854b3869aa7bff19f0e412123b79c603b44aa8630011265772fc6dc25760b531855044f9f03f3d6fbf9a7caf49d954ce6c81432531a8f3e467b483d3734f8c57b5c4f285d88176c3e64f9fa39247c838fc324cacc8c2b919a44be5c94b93ebc5c3022c049bee0d85f142071377d476ae7ca95d992b7b34246414cd5640a7360373b15ea629e13f0a07903f3119dddb21987cbe31f70543fb202812d071bc986f7b9d6d0587441455a4bd975eb609784fab11487de9d5deebccbe72416fc850827ae4abd6f403322840bceb7af7418269fc4696b331c9ec32700b973f08e98c9011d434a3cfe943a2b496f851392682d0d0d83805d33271d0edf7a04a6c1440a09fce4c3a2bc40d97f7510c568cdc455628a1381240bde5d74ee20b64, 0x62ce4390952dcfd331798ebc71eb78b16066545b2f8079c52c64725a07e4989e7d2c81879336d5fd27e6559baf36b8f2d484c660fe8f5426ecf0bc1066f8122e2c891b9ba4bf051460325, 0x541d8d38e1635d1c1de0077915ee5bd5d0208ca23b59ce37ab41537b00c92214c055f659856eb5f4ab9044af88ce47a4a47a250a2025183c26c969d58d6a19f9b8942d14607130809974e5c3a97de48ecca27955b5cc5882b7d1685c00ebe0725e00c3d62599bdf7d5bd694053b481e715adaa8f24184859e0ce0af7e7f25a968204a4, 0x2c18d3f1eee1dee78e028b6e0988a8a68249136921d49f9f4259fc2d0fd90af8d3dc44a016e80c4f72ebe3e3da72b910610ebc1241561dd0f40decbc7738d166e9ee4062b9fbe19b665bdb2ac16ec6e2b2c140e7302ef90f0a54e256ed87c4d2776de0b1e3a4e1ade7328d1a538bd82dd783fffff0601, 0x2200283237dcf8d2af15eba33b075c5bd6b2dba4eea736e8c327111f6a188a1e119f99073581a5bf0ea923522c5166d93905c3100646b11b334079d478cb6d4d5ee77d8c037b37443ff0964ec0b43f791cba0472685b91ae95f7ccfc20615132789ae5f0eedb38e427de79599b459054c941c9cd7965afd38fdc9c30c8ce57e351a58a43f3edf2a38ed37845b36ee0d7f5fcd6cfddb06ead8f5b07c1, 0xa4b1b29826e5179426d80762a4f1b5ca811fcbeb2aacdefebfe1df397215df28759ee86ed7294b507bfb6aa3d4ef8847e8bd1e85bfdd551869c0f879cbe9c2e06f0a2c16a1e5294c10107e25afb6b766318a607caa57f1fae8709951b88b146233e686d91e699fbb1e59cd6b099bd73d90b7bba8c3670b9be1af399aba57143c2f286210867dfaca39806e4041b321f896d7684aa0bc9b1e12a937ad9d057ed7525c1c4c2cbcbc8d342005aca0dc2d8600ca70b866d240f62a59ae33cf9fbeacc3ce94255039a8e1b16d3435e023b6f44fd7835a13f3cdee141930fcc787b1dfec981ca7f4a735c18e52b83e04e4cec22414416f5c42a9b15eb525327e39a404ef29a48b7f8d4c8ea8c9b09fa3cd65bd05581a6f6bb539a49b18e5c81872166928b684495f98dc054208a16a1ad94419ba145048ef25ec2984a8ed5f71726f2e25f84392bc3fb9b67f8f4d088673e5b0b733157b760964, 0x745d2db6b5139714d90a6dace1ae1a548b58a2a811255e7c5091a4b9663caf0c923b8aee2398c8ef3953104a47ec3bd01ead9632b1306ed8fba7f404d92c57333567db27269a5964c4d646bbb2fea0e5ce2ea751ed25b3e7193d1a54bab41c271c612d4f67f9e547330304ca140cf4bcd1ee35e2ef0eefa2ae1b259d2d5c9ebc8f502d2204a4, 0xcde4ca8c0b7d21bc800b63641241af77e187cea45ca89c0452b6a3ecb7746757f424c1645b65e835ec1f11d112a7cbabfa6746f5fafbd8f54fbcbbf0131dfda666e8fa8dcf43b092418c740d0f278e3c693ed871d391157e0d0cd7161f3901f6c695c186f6f127b9d24d2b7d603f52fb9f6bb3a9f8163f0187edc2d88d5ed0665333f295359954c798a2b43160dbc86a6340c2f7a5a6198ca16b85f5af660605, 0xaf2ce157d30c761fe696a24a9a433bf95a3030f30f28bd573fce776b4b442b0930f2255efcd710c0e19274e97904512c02fb8883beb648d1ed05725f331eaba52249fdecdb5f4870ff741b778160a69c8c4469b9663274c8fa8aaf2dc484fe87fdadff9ab47ee32c6fc06a92b0ddfe3ceb68fe7ea59d819eea5a1de20425, 0x6f255bdeafe2008a098c20fc1e71fbbc984de122c48d03c0de3b584876e184fb5e073865d8d262c78322ab0f6a6386cccddec5e92bc595217d55229b552b2e6306aec2f8f84ccba8faef87bce3ed52c5474d27f01bcdb19226cad0b46e8f06b7312c9f56fc4731dd4aa82ad642c5c85d36853ca039a0f36d11bf4210a989146b50e6fa8b5056ca6b8f8e9e6db8222909a6522df711fe1dd04e3d2fdf365975d5172e9489acae42569e6da8b1290d016f8d4237b143e948b89d267b28feb7f86b0fa256b5b8fa26d09d91ffffd4cb54f0a3b8aefb298a3c31f164cb4451ae9f6d6aa8e3e07c389581254fea82d38fdad766c70b4ee3faca108805bb4a9147b1a7a3312ec59048d42dd42d94a2aa5cbe8e8616661b989bf80089fc624d3d8867aed0bc8c4ad6dd75eaf46fa8f89fdc051533fa418af5cf5217c3509f1c34d03bf56a342b54b9e80ae1985477aac838d9d991183329ec4b309000a6340be960b1987365319aad0e36c23b36e70148a13b7262d402cae87e2b86608937b914b213b259713f57caecf1b109941fb0f755ea4d5d17d00fa43091b5ab1df497f012d7e67f9ccf2f8c20c83, 0x25a920ddb412118c2e50a9f75f90be0a3785871766134863c9ec89aa05df8b3efe9c6de6e775f234df4f683aef2a51554bef7c6758956c6adf984d2925d4224fa17a5169e6b2e4fe6134d430e79ea3915d53f10a2c3e9e4b6c3097391dd423c90747491f6d9cc748c80987ed302364fdce44ec9e804160dfed2582f14c65dd500318933b2940c8c20a71b5f098b8e638e766f411364e8260525, 0x102c963ad54839979baa3744052d1705f5cc013701ca956052c402764c6abe646e804594131cb5445730ea7188c491168b80bc1f0c69c15c8981d3f470c36f3a576489ede8567bbae453e4d41b591050ed6efd77117115f5320d748b62dfad1418b1b727f0601cd29d354914bb025a5ea7550df672036ca4cd03d15db73016c393f2583a3b4d1fc5b819b72e9bd7a105b17405659a5314bd5199698d8adeff08e38c8e7730a689f7b5d26ebada0c07800d8a31d2139e64cff8f0d98602d2294f64569dc5d6cc764aba10a0731351673f8f4a044ef3cfccdd30e91f6c23e9c194e5e7f1b8a42002b660e1313d1bfedbb6070cb4f9e69f1a2895231169a77ca3907e0c139863667f8d8b9c3a124a579be5fd3266475a2352ec6b9e5b38c4fc12598522e9d991da7c7d65bbdada5b56f29bb7190150ba3ae27e8be0b95f7b257ebd83301889fcb6a2911eb0adb84db1ea60d18402d29cc7389dfa38602d1b120a8347e545e9eb1d2755c12678268fed407d287a976fd1b6fbb6ab81cfe40f14a7de41f78174e0f1c721f6f7cce96fe281b1121632609969924b98df116bfa54d87d7c903485d86e02c3794c2c1591089db25b48ee71c0d2cb182a6ffecfdfa116023550ccf31625d69af59c0a635e6af4d0f86d30658a3dca46a8da72fe6d0456ed32068e7bc7f4b5527542eb80ad7778b45049570f1643ec7dde029cfc431c46ee2755922bfa35071124174128fcca036b422dd652a496f6c9a8f250acb667ec57e7aa8927e465dc7dda5399f2801a5ae75584b2013ed37c7b470e97b8bbc60b9cedbbc9e3bdbf69a1d39790998ed24f0e47a6741684d38e9efc374608b88c675a3667ab1ccad9d43a6996aab0223e007d95966ff9e6b483ffba9cbba4741bde17774c8913803850b6493761ee941b80258a9785fe0b5f94ac75b3f6c8662100a52fd6643954a0e32b4c1ddc45900f9db659e23959f11dadb24dc7ecf75b57cc5e0eb5466e06a994fea2bd67ab133d3f2495c82c583537bee3735387137336f2ec974e834041a275d41f6bf86a34b5310d0ed706a0801286047d0879110f248227db53058621f2abed8e043538cb3e54737a8254868a8c92cdace2fef155e9d5a5c33bf9703f7520ee44977bde07dcc4d8c9cad11fabab077521c248e20ed9f99e14f90a75dceea71a644e48114a616b9726b4453c767b331ea36d5cf797d789cbefc16b0e2b1075f1b15e4bb12175a990f30a8230a101b27e7a32a78a8e443a129504582d766b267bbff0312dc4e97e0a300b9257576629301229a7800b6bd96008f7f102966595d5812c02d61d911a637f1f32fc2670e134fa74ab68fa2071431d81, 0x52e3863cc8cafd22c1fe65fbaf7e1adc77aea2a23f763b88966e63ea67d07336a4b11c2d20b7f62e31b0e1442d82ba7cd0fb01f6c9e3874972a956d56552795b6978c02e91e86b837cc94589973d2e715a32ea9f8ea61acd927d6dd3e213b0c9e1c92472120cac4784d56f7604fe7561211eefd812951b4e031726d482cfc603b57fd1c5740cab5042f07c4ce25b9fc52795099ee1e6f805d77ba444f9cc9386a693c053a866cd7e53d13d84d601df7d0c43e221e4eb50c75ad7527ed1bb0684383b1f708ee3d2b7ee0ef2e2895b3c028488dfa3b22ad16ab8a5ad1626f72757c6e31558068ca06eeb2431c6db6a8720844, 0x565eab26471ed8f82d969d457393303ddca3798ff65b853bea5deb43691e066e638b2597a9062f35a149969a091c105fddb580a11860141fef00ee4c1f9a29bea311319a2dcf07067aa6ab6adcbac303939ae37283e61254b4325a5ea0954603e5, 0x474915ac69cf24207832ff09d5a527b527821fd787d44e51bd5892aaaf9bf1082ca727dbbb43d98cd17668fa204ca698aea86503533cfb5902a45f77678def4e311b23e9a4b46d7b57eba5bfaac50f76cc051f74bfa6c221a3e47569020464, 0x133c9038e6a1e590411a2665a0709d31e1cd4463952f549885ca7689fee2aa0ad9ec104480375df57018470c1f13836d24490ec1b43a15b130082e2a200278710e6c6abb7b969862ae13879d842680f626462dc967b467c8f9e860306, 0x59571903e2a2efad5a013bf731ba1c3af3e9079b80981f0663b29764925b69211b999d89b9d2eecfa955b3be1e9aa74c2f463a21fb6ceea915205baadc6f2975f60985847089d53b5a3a20325, 0x11b5a93502bf7802616f3b4fc5d9d5935166f488b122a4282b321f2b6f8d5ee54d11b4f53723d8ec8001ba8e9083238993cce05d7770644ab19e391924664c489c25fe831c9f173428908904361bc40deed0804e7927f20fe315b81b3c8db8abe33febc854e9d01dc5a6020365, 0x88906395ada355038fa84ca230f57c628e59de7280cdf30d5873d273711620aeddb52b442125c548f4245d26fd6dcdb9a7d5e39f61b9f90c2568c6a8a40998db6c60ce39094755ae589a19a20305, 0x4d8c08058d872a79000b2c2eaf14bc1d15f6aa788808734f8973ef31809977fe1cc109b1f7e7e419276ecd298ec940d6226f909d82a3bff78e1c636734b1e0686b20459e8202e4, 0x93a76e40cc54d085c4b1957dc7e4887b6509adbb4f6ce425f52bca9b39e77c69b73c1ad11986a2a469404c0d0cf7ca61e43b62a1cc4b71acdb9d6248538a93fbe72239bf843571fb39e52c79774198b3ce0103938a420ab14607c810519293e0111a243205968c2b64b574063ee30fe86802b13d341a0f508ae33a9158a5d6434ef4110c0bbe1b7344b32fd323e70d5e97a28145d98c4a5a8a53ef0cef46a8d34effd48f498a07aba20a652a783d3d7f49e3b411a7cfe0ba9db57d00a942554c8b23fb96e951007906355984f3952c3c41f7f35507d60c4b76ff6fbcff691c7bbcadfce71ddf31269170b6c78b996920737e8dc02471916a1fa7ef447f45cb1165dcca286dc82f10b60944, 0x1075ec31f538fd7e897ce17780cb05409b76cb8f3c049ed552481303d3eb6c6c004dee6f592923ae295b506585f6d0dc75e54f310157a9843e4e5b23eaeae63d173f5bc87e37a781096779f8efb9281fe6be5d6c44f5a5cbcd5cbcceeee1b8abd8373d287abbc368e020306, 0x26d345e163a73a9f2f8ddd5dd6fca86240a6ce3fcedb106c40af57283ee1ce9d552bbbf892b5c1a9812956f9d8aa4bf1e88244624c1cc080d133ee6509855c192cf7b798a7bc79f4fa53766598c84be46a733b873881370f67b7b700879e89c6238e8279ff9a6442c8e0e460ddf6b39b61d965b76eeb9e9f9ad3f16df40cb69bbd395068af1d1d2fbcb637521dc42476c77aa3fa5a68718f0ccd063ad470fd0eb56179e5064d09346ecfc7b58ae0e2cb1a52d3ed51b76b9da3d8fda649ca4c17931a4abe882d4c78c2a620724, 0x8ac5daaecb0f7730f2c9e75c0040f8c9f66197f22ce621553176a633a641e817586a71a613314e597bfc476a360e260dd267c5941a6fe890436c898bcde0f240899cb7558d814bc02396cd6267cb18c130cdd45d79a1511560831cb9342d13e08f2aab5ad2df0b88502fdd73af6bbebd65362def2ddc0ef85b0f9a939fdfee541c54fe7bdaa4830e7b2a58225be420445, 0x460b05b101226a974ea666b6d6660ed25a660d4d06296d8a9281758e63f1febb83c24925978661f013e71112a4e31181aa907fe5b6d6f160b7ed3c7c02b69310eada5350ec85c6d16471e8d777f54e23cca72573f478d8436bf1cdd8f870ffc9fcd73e04b9757e133511cf4559ac814d499321bdba807e3caa8c4bc04468dbb20424, 0xce3258a185b862bb6f337465b8a84afebc36e2893d073b9e45bbcdc2dc4f3d4f3c0f8d62921b7b5cc75fb4067a604bb16f45b13e043be7db8b1cd19d52c64fbfe1c89237c08e458bf4123d8e82ae0895212648b8d4491950e7591abe67d2a28e94f79e8ed0bb7ab0f97c3f315385144748c93d205a3, 0x35936b235f5cbfe55d97fea879af4ed492c94aee4d9a4cee0ce48644c43a9f729fab5abf487c2081a99ea26b99a372cb813a028000e95235aef7948d1383da5aa9a78b6cdd3448cf0b29d57f69f9d91ad79471771bc61e4f8ae03e98b24a8209c369c15fff18fc4332164d9cd27d2e65c0d11d916d13f53d73a8d73847d309ab1c20604, 0x1aa59514fc77b20a92a50c37193672270b7f7b2ce45f2778af953a516e94b1e83bfac7722569574b03dfd5e9306f71c2f135e5e481d2d553e3d33ed690179e244ae375c9cbf0148af559fa6007f0cf07244730dedfd5beb05100e53c498ef47617f7b4cb0c4bb8bdc750b17849ccc15274203e5, 0x23d9c25c8b9aa2e6781f3240af5abda4d89437f5d0bb7bdbe5345e6259da818bb65cd1170ac849f7611863009fff9302490d0658ef637cd4b620264, 0xc5fddff4d665ad9120d762957063cd5ab1deee1b0fbfe998293c32e34203571907e81bb7548552fe8df1d8f642c377aa00b750c28c14ec5f4260bde863bc1ec48349bd539f5f8f6df208675abb9dd970b325050ab46bdb68737afcdd5c40b9275119ca421995927069c717d1692204a5, 0x2b085561460434cc624c06c7e1e8f01891ae4279020ee7a24bd28205eeafc1ea9cf239c65a7d57ac12029dfd04a45d9b042fe0094818fdf921279757186d409151596751c42716041952b2a3a8395504a062ffbb05d584cf3ea42fb25f18539d8202300899221f72a73b6694f414604c5, 0x621453b1ac7a7c9562eb88c784138b06b9854b25b99d851b0db5ca9ef9346a450dd35f43158fa49469da8c5bb17752194093bf0cab8471076d56741a2b7599093c300ff63079c18e4b17410644185e43e70a857511c54459f7283865ebcb1b86915e780caa5b61af3b196d7eaaf4592e08e7abc66584fabf9d8ad5045c3820446, 0x6b24f3af6486ec203161d3641b3d1617bf0e0ed41669710351b74f13c607ee92df9a211bc8bc87dd5579460ff43f980259e01d6a57626e142771977a8466f838f8f2ef1558426b37f8ca3ed4a30c49328d0e289e6278b4cbc07775640e9f4744d0528e7e6cecde71671c6cbe6caeef57e81aa1d814b9405b2fdf2b3a1f1d37da27ea5cd229577568c30db9a91a02e82a80a98dc60049412f495e9cacc004ba13f6c0203d5280505d2b1a747872bc1c529f43b14bbe5ae24851db0c963b392059293619661220565, 0x765231a7ee4dfc60e5fbec46497fd4ff211b51c6e18b6f98642e463e52ae5c28144c6a0471e45e7c361f691d370de595f7690fbdbb92bd19b0e32faef384e9d9d3c0c7b91cc89655dc73c988dea87a4ffcc13505c21315a740e4df7069d3308aea17a9c4cf7d34c81fdbaf9a84a9fd633abc55427fa5763244bfaed20584, 0x81d56a15683a703017c133b03ca96272581994f2d7f6afdba0c2a0ab66a3b28880ede723b4f0ae7e782bf62c61d028fcbc014a9c45db525763d4521b17f960a92bf2c1fc127c4610d31eadb3e430e72eb688b3a3a3915713f14c3a9e768db366541aec80e7b077f930196c00096e3eedd852515808966066223584091b60564, 0xa46eeb98fd9051209a9c0a5b1cf10b1bd562aa268f69e5f860e798fc85ba3766c4298e5819fb02aeddd0c7c361da707f5878d434e4020d315cc9084fa777308ed3c7e2023633c26295c57a60202a5, 0x294f9dcebc380daac21c93dbc5cf89686415290080151469c3dd400bd196785a58d9a866d8b44b90e8ea136e1554fe1ae770d5421d7a9a7803804d75af49c4b9e7946dc6fc451818f08eb7d4c05fff3ff256654f5521b2fbe4e8e2b1c8045636ad9a9ff0ec56b225f902c3ac50f846e156b653fe16260aa17ade863f3dc2975131a7d3d4aa213a60564, 0x36afaad5996487d76de476615077bf36d7ce399deb16bc53df2aa0d6b8e2f870d730c328496ddf988eb35d1c7c8ac0b090db77f6f0a84a705bee20a6fbc1eb02bbe02e3, 0xc1271431f0c2359f5044b3fdbb9d512882219d00386e3f78044d770f29bd74463dd297a710f73bca567c3a4c1585d3e10a8f7b1119cef3ba41ba720a68dc0e3aca64c7b0c2431ec94268ac71c54bb2f8fe511e8602a6, 0x14e8de99277fb5b7e876affee94c36554705e0eebb7ba786a1913a5ec2f0f583da03a0800a0127, 0x1fd73dde7111aba14b5f6652972cf6d583cf7db91f9e00f5752b5d398af67e56d0c08384a2afbbdad8cf59be2147a34bc50fe76c4dc96861e8451736bf37f56665b30460bce5b5f72e230f39e2e3f6e102e3a3e13c7c3849ba6b8a03c3, 0x2bfd139f9b720b65575a921b9427c7a0efdd77657b4f7803468b781663c992327c320c84e58f579f05b0239771eb98b46bb3e5608ee62f0490a1f31c67c5d2358d41c2e0ae775c9bcf7c80908238b66ce43c3cfab4435bd2a7a25227b18d411735311c53cda76b78927aa97b59dd12b776ec67b52a61d8e23b4603e4, 0xc16cd7f3150074941e9e34e51ef8144b89ce252d109ba0343f93b2c88f1dd451dcf1b63d3feaf1213295449c13d4223145d96ed9d795d68ebacf144658540775cd96519d9409095b19ff4ac39fce6e86b20384, 0xfc1eab3975d5e635079a530ef7d74a09626190eda62ccb3eaa96272b100595a939f038d6a400de60ce766889dccab9f9718fc95170c332e5274c7a9dc772fd3215da38074d20556b103fb43f56c5ad0bc5616b11f7b942157bda44294d4d33bbc1d49ddb29dbff8bc460bd2ee74669ece42f7ffd882f630ca194432c5e6c39f3ab71c682460333cb52602f76e0a1967acdeb0f1962a52bcdb36c2f8b6f6df5aa02da7823785cfe8a1d6d5ff60b297cee0df3a9c16e77265d7a32028f97d5a0578497d0c05f04bb1842d1d9ea21eeb6da819a349917d555bf257030ef5e7d2cfd4ed920048c3c278257f005c4995fb918fc8825e6d60bce042d9a2c98f21dde570650b1e9c20777bac47d5688e7715a549dbeefe26de855d60559c9ba74e520d44ffd57cb04a6b3f30415380fe5bfcb0c576974af8ac7de4b57ef699f1ef16fb4aa67d167c7fc66f825c1da6eff3ba88ef3ec4952052941631155e877ee89c98b01ea826a4af2225783f1ca8b0fe58031e46b2a429834884318c1a0e2b8aa273a7586bc67787e882b432ccb2b7a73c56d70e05085705a54be7614fa0ef4b68f30c140990db9a09b6a9200f9cef2eb99be45a000a7e186f35ce086e63090621b28ea71faf670917f8eb32975ddf6adef3236187ca45549c3fb7c0ec0498a67ca9f8461df3d2544f4f4cc3f3405bd7ad88e67ef3a93462ba134609c4, 0x1915535a5b56f9c24a2feb9d87b265a3cdd31939adb327070e1f386a41a287ab0c8bd04852cb0f371110f8c201a6, 0x2862d3b8481aa445f97759a22b67b9c276f42c16ab8e7d70d68ed5ac47c346d40e833864a25c7523ac0d8685f40ea29f8c90bf12860f812e27183b836220712ce21fc95621498d6784f49358d0db64d9dd8c90ab8c574aede18b75eb978e861f0db01533afd25c94fec7c91d4e26f91bde1b30203c5, 0x60b08fae86e667ed95fb8d6a49888290142cab3520e9192d7629b8b8113b59da4de0aca13831cce8b43f419846e99b0a9e31cde434cd2436c32f30e84c17b1696a99e101b981140a99e38710eac5d3bb81f39ec76a60e7636764d1418daddcb4df69bdb7facbbc8704050f4084183ca62c862af6ea50f3eaa99e2d141d2ea4e6dd260b3d07911487d9ee0d598d008d83d5e3ac958c3c9af7e320484, 0x10d6cf90b171fd9fbe249ad0bb0ebfa693bba748beb26a60c26be7b9b925aed15029fe042d3cab97fe480b188bd8d819156ab5b3ca270873fd17c21b57a3bfb3a602a5, 0x3240655021798b1feb9d9a2ddc5cec3f58398df4f25bab23096a209c1ad070fd3c77341f5e88ac27a13f1297a8f15e77cdaf351ca372072a64cc438b345918977504998b3336e741b14b6cc7489f3122b129915fb84ccf16c2d538aa669a0fdd04f73fea1b11876c1be695d137b3a98b0185eb96abafc14639430671d209d520fda6a3070456c184232f41c703309ab98e567ede91810e0a404dbd0affde15279c9d672f3095b2e784265bd6754fbd5b1522ad66a8a2a2d9b1d123d718cf5cfdfd4a11b836b46b02d2206c5, 0x855fa58c046a56bd88bb23fa68c971553922f32218942b642bdf6d45b4ad8bf9c4316a8b541b5ad5f4ea22e8f4d8048125c9c200a0225, 0x20d0c9912b19af7cd9ef716a26d79aec243db205adbbf14bdc1261f7d528120a0145, 0x1d716db7fa149cf25a4a9c65f014413a383142fd542e622a03bf26cd7d50a233b5d53f69a356d59a96989462c252f0b8dfbe151614c46b269898778f07ae5664ae9a86bbd04c3bd933ff401f02a3, 0x10ef60ed19d3b1ab5209c7149392fa404cd114a5af7038978226d483fe230aca6547efd2400c76481cd585c1c00a9ecfa11b23092f04ee0161a27c678ff19001796fb42fe1a8fdc1dcfbed765485451f640463270fc21bf52a1fa18ecba6a2289e5b8beec7c2d060346, 0x1218795778e02382f08850ee8c846591cfb15e3dfc8a636588fe891ef9de555394c15a9a20c3bd9abb6104cbc3bd176e3bef824c8ad1ef4e812450426ec2c79f9f4402976eeaeae9340237e1b0097bdd86ced0b706d9e713b4b9cc869b44202a6, 0x426a281164d085f491db581d9b8d4407eda7b585bdc91e3bf2728178b56c68ab32a0babd02dd9002df6c6888005fc9e29e4bc05b0568aedb4a2e766e77004e6fd86987a48ccc4235264d6e48cb1350c016ca7add2e78e1ec42e0efcb01560fc2170a53bae362094d06cb8b13d7c8cacd472e4e73e77cd90897a083ba24df03861e2203c5, 0x20d94e4f795ab843c44f247404bec39bdc1d55beb2e28e8e40a40efeb9ddde8e059f9f6b089f46348f094d1355ac5162792f96757e1c2eb8a807fa0d1c046246f55273bbdab3b01de5c10fc925cf0291c3e3fd2908eb5b9422bddf413d8e0af5e325e3adb00557a6db70791b1b8bc14136e49e75c5f3b89df387985ce2176a5887c0b7dde5538b79c11e2a91da9e5375ef261e6aed56614a5feddde9e5831a56201eff338905cf14eb917d1d8cf9d0ae60fc0422ddddd2b606c4, 0x10cd9ef87c76d4f7d3bea0280daab82d48df517ace20daa4605b5ee4d24b3e0cce7c0ca9a5f69ce79d27e8d07de2f9ea0a0f5210df5ea9956841e80973a007660e0e6f9dab20183a9d67ae2db8c91c6b175c9c0cfd36f9ffcb9833a6f3a1dc2eeb0c838a1286436f67c771c8a4265212f08a333634c603e4, 0x28f57cf111f68ae529a3723cfaa5216a2730f5101a8d939cf0fa4cc7cc3d7d4c19177977e22286fa662c41259589f1f119e3bf19e697d78e784a74c33e0698976e0847a47cad3c6838dd920244, 0x17d3d5de34641924f5346a664958fae8f6e10e116f98f95114f81cfab7ec78b7af8a495ac2028a2f478380b8744503346add2fc0be4d160ce34bad02533c900a01c4, 0x66db4881ca61b7adb061e0d76793f6dcae1fcc54c30ce439beda9bbac2abade330612b914af0ca8235fad58a75d9ce172d2d4fb10467972cf800b6d325d0a750badd7a602a5, 0x3677e513f074566a2bbacb0dfa81faeb564d167e6b656f57a236967246801032712599f3fdd957aed36ac039d93a721499b7331d245a8db15c2dd4274120b8437c49172f182f07c862e5721810c55477303030800120344, 0x6a57b27f6cc8b1412bc3ed25d8da3a181305bb9e29ffd9502fcdeaa5db604d83efbb62489b11e4a44b5dde65a911897e61f53142305c20beafb989a6da6516755934c3f0eeaba0f30f7a5d8b035ba4b75220345, 0x3c1142d4d74bf739a5b4034271c6d1d368ad68fb4d064dcf39a02942339ec7d00c7651fb7b7266fc6403858d4a9511ede9bb0a42d1c817f97e50f8a372f0370f95fa0c106487259e2202e5, 0x3554501742e6660d5aca3e8dfe6f65f96bcf5ae85c17bc95771dfb2946aa1ca360f6c7bdb08179282b1657b1c857856abc439cb131ba7243ac601b87b4be4997243c6860c6b6b99191deb975578131c3bc19eef325868603b9bd0adec7cdac0904eed2c38383b368417cf763bfec0a9002204c5, 0x7409f92f11fc409bbf6ad1158113e7068e852a410c4e7170dabbba0e63205950582c780fb2ee05c919e35b465074e7c00f188f2f6510071a0a5ef5ee89a1bfe3dd49f120ef5b5e2132cffb9488fed195dcc0f9fb19ae297b43051e2eb8a144b6926be82f0630441e36220445, 0x13efeaa01f69fcfbf6b98ccb9b9546e9a99cd88d220f7abf0f41f4982419c282de4596c45fd1bacfcb064d441dd92c2fa0d4d142f5950ae88963c9e534145c807dd2bfb9733d6e075422c33b1a0c99a121a75afbfb7aebdfb6a27ec4edf744845568ad6507420445, 0x48a4afc8d9dd488c3f60ffdf4f642fe228c1ce2fb9d33fc4b1209fe4bfca0d900fc833e709eda53577774265840bf92c7ab3e9a2ad49a174313b5e6b1b445dbc9e04f583cac0444178ca78eda8f0d0f992d2da3cc4eb689039cec6fd2fdc215c859de250b83fd3513abac3b8906edd35610f8d90434135dcdc2cd25a68293f3784b8140557b697572f1399524ea270dc4a99860b797550d69aa97a8e39b5f063b39f66031815c82f1d489794cd260b26cf3833ba0eac4c96caefcb2d2ffcd72a4b11e255b5e7fdbc5af87737540e4cecd440d58978ba14ef60178a0863, 0x308cf34569367445e70b73ef7ada66c3cc0490548c1cfda4503193ed1631784be8c48eb0f8ecfddc5ce07f3f1c995be29c33e8b6cb1e289384812e3ef38e6fa5c044699e741943976c99dbfbfc502fc374001d46af3b571442745c51296faa7b5231b8be2da2ffb92ecdc5080a8c93a98493a268c0b83b5d76d3079685e9ef704a77eab74cf2ffaaa171212c3b827cf58754e1cad107f09c1799062672933b66b57bb6e020584, 0x4c94654a7d66abcc0521f6b606484ae8f4daace24e5ac6b37995b4b3160faca3c077d1e3b5551f595da317e79e217c1d01e33a2ea5808395f935b660ba7354ef022b41be22fbe9aaa06f3853a2b23175a101f67eee09e1e1d367a28cc216448738fc79a6890014a78d5b7960984072f367fe91544e9055e44fb170b2aac56297a5c622e2d1ff709b898176e7b0a26e4b164ff035ee73589631c85aa1b58859157c256b2ace5bcf86588104818cb58f5f8f18ff4495dd206a3, 0x5af94366882dccbb1ccfeef5e57cdaf2481204ada4ba31b78ecd2ce1afcd8cad3b826658183270ea67cc02a6874a7aed00a35a2b08fe695629869f542068827f638363234338c155c37f823a1d3afd305679e8be8ade6773af7ac5deb110966d626425414611cb38ce9dafe0efedb5f2191f4447e53648b9d2b155840222ad5da715785ea26ff3d72f6d930a1c829b26a59eeaa9a85be971e66f833cb2f30480a939513d3abfd86a2d6fcc0920420624, 0x270bf9225d7829a131c85f604a459be4f161b2f95697dd47b3c3da10855922ec5b8166a307500a0166, 0x1b3bd8bb6e34c8902cc986e9af4680d129df431e7ea304d40b4f62d04e81ab7f46978820147, 0x196dc60331365a7327f9f3ac7f3bb2a77b9a8cdf26a76b7e7b9551048a16d27047d92506d0e4005e3ca387480a01a6, 0xcfc53a181e5e608ea8dbabd7f097d225c2bbc782bb2b174aa91ce043c04028eaed537cd6c5c9f58dc1888c05b82160fc56e8ba9b3f51971057c274f2f00ec3d4ca128d33d2d74794bcb32f50e7416b8227a33b01eb3c447c474517999d90b4d007892aa2516a432d01755999fe5cadc4498f0a01ad1c39aedc675c2e62503fba486add2ba0a6439be6606911c7fec844020446, 0x467f736366904507b95c5f904c1d241d84f4705248a13f7b44b880999fe87429ef880d47d70e223c3ebfe0b4ddf3e597518b9413719926031cdc48f5b18fc4d415164f8af5d39d19303c781ceec8645c5c561ba1ee3b5c5bba184433373dcaa5a6e930c684be29485fc168fae2e516647c5ad4a6a58a886bf76be85a442332b76cc65060406, 0x104882abcfaa5e4399a130383cdf21cd3616aee4bb9c21bef8cf0351c2e2c1d84766ca97bfedf0e171973c6ce0a65146fabd36c65c54b8ff5a3ff14a7d89afa72cc5b0958f053a566cbe43d22f087acd04fba13a39ba707c0778b2c061e5887782222d3dabb7406cdbddb0756c8188aafbe169c4821cfc0b4037e36f8b71c502203a5, 0x12037e17f309c1c537a99b24ecc8025b000a32bb79364e510dd84a9af17c89502b4593c4dde8c87a633466a0d6a36d5c6c078ad2e3f393de5b2b1b94d8d377f88aa6b01fa4a26007e0cb99d38e52b1ec306bd8f254db857c496a9003f6203c5, 0x1f6c83950b4001e5aade5d2ed06d34363608286671d2b4955c5fc393f38544311c0682d691b2e06ade5e1da9c2dc07eac5e60f0ec5d0a5bf4f2ac889c95364da07eb4884ab9347aa16143157f6df9f4177ef293c152df189393bafcd33e2080b56cb079ee7ba17d1d0c0d9620425, 0x5c976d40f49789eb008123f59efabd5b9c46fde8dec4ade7e971fcc5e59b8433ffbf786254cd9abf38e07804f71ab6922c300ddf1f67e8ee83a5b567604db02577e829170436206a8c8ca60323, 0x13c7b80bbc3690ef470759bb39f036dfbd17eea76717c11f4346dfdf054b645574b4eacce560d8d7f1c1ac6b83f5409b6db21a427262aa21f8238770a8e511f40d19c909891053a037cc2bf707101c9c3f620345, 0x43338f45729d8b7b6f6b793773cd64456fb0db3e86c1d00e5, 0x3841ae47e78708825f6923af6c9869322aabbfffffffea234501bd97427b1f9b43a7ec135ce8720383e0c3f41d53f1a70309f601a0144, 0x11124ceeedc3486459779cdf08792db37e76022edae6307bc3853b6b1fc316c19229701608226359c3e7e1d57b5a4703e7a7f1e8cf4bf3b43e5d4fa63ca23e9014274d6d9386e2a8d3000e64dc338a17bae06b1fb793aa0d6d888632354c5edadb9a4d4389317fb39d3f1a4f0d67b53de69332562b47db8995daf0dfbfb923a45ee331cb7462152827ea1751c62f63d4eca9c42b65d365aae3ea15525c7f8b11c6c342a2f82cefddbb7afec36b8eab1b5963804389277124161c24d45c28b6177cf568d1a859831882eacebc44f5b7e877006d9db52ffebafcf515a58d6be79449f9fb3a60565, 0xb84eafb3b02dff3f041550e4e13a129ea35f0ddbe5e1fb767f07903b067d0341f883b6f597e33a24a165832a47471cdb43f61fe8a4b7224a4f1614827c77a468b69ea76128d8646d5a0b42db648cad4226c388fe08cd11dc2d6db51f73d8cf7b34acda643860325, 0xb1ad9a38ecfba45751b53f3c7e74f340e02ce0e74a65fa147d4dc946c50edf680efd9fe75542bcd843c37c4508aeef22893a4fbf9b9e50e66d3a43e77e0662280d7008d13588b90d6289b1fcb4e8412218b9f162b48da455a6bad326473308111b3594f0d8dd51667221a14dfa141a7f7a9c30b2618b1b5ec2203a5, 0x158f9464b3fbc29904fc957d83d090f41df839a62235f32c54c8f321cdaa42b31a5d62189c8681b5b6d7e54f5a44a04b02ff886cac379420245, 0x559046b2a8aaa0ad5215b25622c7467c7df132cf13f7dca64d95f4fbe7102a0145, 0x31191db00a95ea418db268603cd84286d799f05bb2891c61c304c7b8f903a496409f6f8de9799f971bd5f44ce07401c487e39a5f49ae81e142725627df1f44055417b84b82acd9dcb42d6389c4830a5d0d04b5dd53a6099899b0c03ff0381, 0x10561d8d9722e7a5aa2fe5c24999ed3b61199deeb76df107502655e67334d5b575ded7fa90a24da8689cd499fded9a5587522f5cb1dcb89431bf9f9c420266, 0x157bd81990b29cacb486676da6011fc75b38e9df92ee5272c82332a349a82c59c1bbf07eadc5b574d284cd07d9a5ededb5bc6ccf120244, 0x417120eceaba76aa452eed65871d49a9906e9361fd6b6728096977b1219504427cdd87e0c2abed2ef5e8e8cb2636fadcf252e705b1ddd904f420eaa2517f41e0bce7ed21b77255b36f4a0343, 0xdaa973ead28a133d2f51984d1562ca72be444f46261763baf8f4775fd195b8db1dfd8a3cda887314420186, 0x695d36f00226a8156fab49ce3fce37d4405dd96b48b12256050803b12bf273fbaef4653a20063fea5918adb503005c6d395ebc338b3b3a52f111ca4a5d1a7791411af0f41074ca58ae0fa2476b9099b8584390b3094114c0401069e95633690d49d2b5079f0a93ea7c971deae94ede15d8223d3d35aac60544, 0xdec4623819a2de1c5e848878421b0c1e7f04b4b988bba40d2180e2420de0f3bee11e081dffe12ece2fd88c1d40aed6e13b14946f9c40b962d57dcdd45eda98378f945bbe3021dbd584c74d7eb141ad4203ca8c5f6db3cdf761e359060366, 0x9617ba803699c25d31a0d969943cf37a20cd15d4517523e54fdd70df3c5bda678dfebd184b9986853d633aa5211998815bc668ccbde07cea7f91f872c59b193fadac531088d9dc8151fc72536f8cbc6cb94c45f360d423396b235956eb99755e8490bcbd666530edf3cf37eb1d1022fd3bf91b8a1bbd312b8cd2b012f3251916e2c8e81010b25c65f7c105c9a25ca635436150a892e1918170ecc7e28861c2220565, 0x8063faacc1fe4fb22d7008918f12fb28a2965fba77c75019801d8cd8a2ab46c6e99582a52f47df3c769bdcc09a02906b05f770056382acd3d3cc8110b74c33e58f2a8187ffb5f56e922794466282ee4c2a2023851a935444999154bed07dfc3c22d8b568d2c4dab92c53a1b215fd0a6dcd9bb6ef9ec620f141300ed98b2dbe987b47ce187d2a5776aa8d6460444, 0xf3d966d25be5fa3479f2123efe42b0798b8ba1f650d55c1ea954b1d7cf21828968d0ad4e09c18ac69739a9431f40fef724d2d6254fe4d83b143618de1ccada23427cf0e8855e86d837efb71891cd09a1f1d0a31509466334b2bd152a13e220385, 0x27e5ca78044cbb956bacc1660a9077a137773ca84692f3a7ff87a7476ec5c892215b1c0084abcf1fdebfe7d305f04fbd49b1a75f00105f3dd83872474895de9eb5ea2d642b2cddae7cc7bf048d7b3025220345, 0x8bc67234d1d97e1568c41539917b458cc7eaf73152b02bae7706c7418131ad45e69cb2584a3bb0b0b9ccca753f6410cb475db9629a2f1e442a02c0c513fbf3705e5404874244cf86bddde27173337221c24db3108a0447859d04dbce2dfd666b1d6c63eceb68368abc32f28df89e78d5d5fa572f4825b69b63fe816e5952aa71204a4, 0x10b917e8c88f5900036b064249d1aa84975ee634b12d07985e9bbc896880d3692b64a500e6724d1b45e0b6f0e74df0287bfc698c601943d3e911f049f600c346436183c45b6ccadc2ca843e76e7a1ea71797b55ef202a8ffc207a2fcc396a7e44d2983c2e245795ac62ff09c728a0403, 0x4211d46ce91d76a5736497f8f2e9bf2f270b1b94f65d58f980c704edabd1a828c3883b14b4b147ad10aa2de90defbb09342315307309afd7ff037cb0a4006dd26994b8fdd3cd1171fc03ad2d32d912ec30fa859e1e323b703b534175e7f36d1f3aac846cf3c6de277518997ea85dc4c845f19674bf5f65eb85f81070b0019c761db0de1fe4306d130a78319b1c13f9710fad30390f8a63b2af2c1f5c810e417130499e20f31ab160e7c9f1ff35d31650af3bbbdacfc42c192361139661d946929555989e48dd22348a563ad511247cb675c2286d72a10657ef45109d9e598bfd3f4acd21488d8b21b051638ad685cc2017653c72b39c81ae7ca1635c61f6e6c536cff383b7d126ce725a3e717cffae4f56f010629e8c782fd9312dbc435cc2b2d04f6f4fb427b5bd2044932ff164a755febe2a3eeb6d8260cf0c51de78b4dce7835f27aadc68ac3735b7c64291168b936fb3624137a31a8f5d1aa608e30eaed4466c4106b7de6555512f087a195268fbd824c93461db6ca0c63, 0x9b21d454b34fb687296d31c4b9b6b798312238a7ec87231532f5ebadd539e6a6cb568cde338d532e60ea199e9da376267bc792855885b039db4a7421d7c93355979de425c69e72bef9f3066ede685ef3832d49644e1b89ba19b70125073c9b51ca6f0116147e16ece89078c3dcd2f2bb583afad1ab7bc917f197432017924817ca3466c5e7ee1038a98da2790ee211d915fe4c65490bb0dee0045c15c5f6118a97251fe9072c40e84e7f1a9d8206c4, 0x3f1e8eb8337a738de1c1eb69a90fd65681c7ec590decee2e67fe0f2a5f92d21f6884857fe1fa87516d1047278c9c4f8947c78dd8bdeca98b15f8d1a8ddecdf3424937865935ca0747aedb3a2a915452794274baefeb83431cb29c52e2ba13c6e7a06a55fd8d3f7e009e444cef0485fd85450036b8d4ccde580f2c20cd2607e5af95bdbd8f9a3f831f7338fff046e6614af6867d306940e7bb57dd2cfb55b99684550a5c2fd25769bc18cc032411224a97e85495e4253f21abbb9a318104f0a99d9b99d80ed51d1e969579e3ac7067b2f545dc2ab2b63ba3714b3222180ddba271050d5c6e6be0a3d7da20cfb1d1be90ed49c94c2181c220a1d5c9f04656339dee9f07ef4189082684bb467aee44f542aab6c10f8dc9557085f220a16cbf52d86686d1820fe5308a2e260b63, 0x5a268c1cec3c03c7bec2675c60b87fe731763432325725cf74ae42146961ccd51f5069a222f09e5e9f1fa867a919000f20811d61b58f9a391b2879c79b01a71a27134e2d60bc03892cdf485fe1558819d83b3003021cba53ab8ee0c8b49ae31799cb2d5b289b6790239765b4ffdc514526427ab8f1425e1525c545a59ba97fcb3bce01c3ea089dcba318588da5957b460465, 0x49a2b21701487401d183bf7fa551ab2e6a97dbff4ece7d4a1ea60c18e3beaf79c329a31d71a09a42a7f47a02574df821ad34115eb9cccb2b382552cecfb5ac42c50ba8d4375659f281c2477a4fb75180c164eaf09933c48b2831af4ff2333f774703a50eb6e9fc204e8329a62a162d4a7944afbb248e87d6681ef8e80881ae0625913dc0aedae77c35fad2e438bf3190498f1cc9c5c6eb301d386f73616e3f0d8e6ffd92309eb6e0943910e4f35a996f85c843589beac84f74969fca038fd14043e4e0a38df5adba269523aeafcc51e946c187605ffbfc4f00207e4, 0x717c024d7e153eade3f2a2f1006b9ca40a01428fd82915daded70e4874f3758c8231b5562d2c78611356bb6fe018d3e3e1fb1a235bcf0b95aef3b6dfc151812ed6efd5220305, 0x2cabb925bf9c864b3584512fac6a99c7b639ad649c083d5a31c38938407a2eb0d4339708617ff66bc1d3144f0d357d3676c5297703e028f0c352f693ccc8db9f9158850db613b8918a0931bacec83aad9cd0ee3c1e600c40746b6eafa3ec2dcb26de7a657564b9f3f2eafe1c8c2ed7043d991e13c7bbbbe8453471e17e480d89bddd81238af845dafcfee7b5004e3e800de8597e4f81ae3791cbf71e9917f51bad90aeb7ebc4e380b3dafb5ec88cbd10a46f14d2e3505762827c3b24757e484bca1f00ac85e169c6e1c6525768dae7feac8da79cc8ce4500adf28e2b803818a9e6544406e01c6a9dffb59eb7ad988a9a991629284a5d6f366c6f0206c4, 0x8b9489ec658dc6910cf5f3f545fccbe31664edecf8eb3fea465a1584818f7ebd72c2573d838006c385a7dc70a2f245a2eb6c709799c40c2671d728d577a0c63a2a96a99f1dba9ebae4e1de837f08189d6f278da4698e0e4c2c6ad3e79875fc13747d10538c5168f265b8db5db0858c61b2be56762301366e5be1f62bcb56b89de5c65542a2b9f4a2a8a10d73d33f967604c594b2a6c678b117dbfc9b0ec76a34c4412c5e6936064bd03355bdb4be4f9f4f67e331f95dbce6587956071092c9ed33fdd801c58ed60cb9793e75157dd49830748b628af6b9cabdfa82206c5, 0x5109a27f1605296fa6f605361e91b4fbdf70cdebb30d2b43eb00ca8285257697e3d6d5829e74cee49d0711bc52f929ec84cff65d45e5e16cfee21cfb7cd1015c252d39f40f99df3707f4871e62f53d0183586eaa519b5b2b54208bfe271dfd855c220325, 0x86065d15de2a5390a22c70093bda775c5f094b8353640867282eb14a33fe84e26d975bbdb0e1c9a08a31f3e6f64271a74ad7f6200a0245, 0x139ecafd03bffb264609ba872d5ea568e9b0629504a2bb22690e5cf02c5621c444a0146, 0x2c2cc0fc5f73cfd292d2f72d77aa728cb730176ca9f5e5a828c10240c5b61850960868a08537c78bb37bf2ede0facc28293ca8c77f6ee6b8e277429c8e4442bbf5512cfdf057c8fd7e1eb772119fadd9f790e8eb5b33fd6be9286454ee7d06bb7780ed07d8c86ff2ec6ec43667bc4bd61489b33bfc4a589b0187a920464, 0x791ca75a46f1b51e772d5e70787873859d43a5b1af90382a451225c640d5a60b7b71b47da243469087ef97b96e36e4408dab69a0dcf0399812084e83cc5977c46c710b0ffc7a3bb0cce517023f2bab7f5b055a555530729264416a14690ea954983f46b16e6a0a2dead9c46672400d6f353dabcf947c028620203e6, 0x467af7c2d6ada336fd33172e9fa8d791aaae2b2318a8cd27489aaf21a31d74395389f719aee5c7eb843f82f1d0ecac39eec96c16222a0225, 0xa31c6936ae4735cefa70f4bb64f27d1e1bc6618e004b46b8c39db962ab71d042706c5f2736ba42feb40a49ce2d8d5cf0f2c954a8ba96a9c65440626372fff23942a85bde716a2185c049d8a0363, 0x50f36718d89131be964cd8deb8e21825ace0a453219ad4a8c6d5e418d4e4e51097f7d04f4a38be1de68136e00860cd3f6b79640bbc4bf0a146910741e9b4cd1722ca52449383e8d8365fcf4ffbb6854591580b95207c2022b60517887bff1929430fc05e196af9a437c196457925a793bcc68738db9d8aa79848547c09d59405b4b795e1561248743b6502740abc7f74ed76663d23acc20563, 0x992f149e9fcab28d9d06a1912ccd1c451013cf62dae87c58dc1b2e03825cbb5c148d25173ab0a8b5b1d732695b4001c9ad462d48e2b8f9fb64216628f437271e81379d0a09a2e3183a64d0b168d152de9c61b846a22a5531c4f419ac1e98c398ca62b50089a1685311185b479c7c915d04c9cdc2740aeb51c842e512d3d8619f019407a76828f6d23db856b332fef9016af3f2b3890b4093d71eacf2cb601ea566a2bd16153eff54a9c7774041ceb6fcf4dbade6e69d20f673dc9bc8150866c03e356f24155b6b65967649f9ae86b6534dc8ab36d9222208040ca9382872e0066de9bb8872cf78463208a4, 0xb576f74ed0f035d86df80e6bd04f639ebd3ee622db9db2eca7b82d1aee1fee6b695a34e0af40e5e0a81f81e77fc94ca0be2f4d570b7a9c79a633cc0ff8bb12156bef28e1a0c1a6e7cfe3e2314f0e548f80f1aa839bc6eaea5c4d8593ea8d6fd14b8415404eb01f7e0a16200424bd9918eceeb205bfae159180b6017ada1c44ae2bd92e6e5bbbf5735b877f66ac2be50cd2b68ffdb2d6d8337bc99b4c6bb9d4a431c461290a5b4c35a2c47265008d364a01fe6c6508ecae2968951b16126b0536fb4a7775f1b2ce5a8eb8a2532e445106a7f5818f94a1261bd3fdbc70af06bd677920904, 0xc050cecb776f67443c06cfb357dba8f2ea14c7fc7ac89f6db0655d298c2828bfd65498ac5a3cd38a46316b0ab11fb61bdf8600268380b178ece32fe291970fde0745c080b6323a16cbc1260343, 0x2ca5438171211c7230662f54e066ba3a3c69d7359f853e52ba46b5f0aecb681bdfb084f9f907ca1ead73e9354e85c4cfde2f27a7004fff2a5b8e3f99723114d960e48bd82bb100a2f3f2120244, 0x1e64b2e5713c32994a729089f1a2a5fcdf17618aa10327790c7f414011c000d9369eb898511965c9775d067324357b991b99220225, 0x111b7afabc488deb7eaace0d1edc856c8abb11746efd330d04da477aa060af12243aa3e7fd242e98be4034cf54915f89f2a776200a0225, 0x1b107aaf5bd6330f7597da1c9907af7ccefd1782f8861baccaadf6a888996d72acbb4e25b7232b1f54c5c74ea5961aa4874f9252a9fb100a0244, 0x1b10798eabdec743501db60f2341811c666517cc8b080ea173ada226b622f32623ec3f23b3596079262cab2734c44a4c349be252a9fb100a0244]

def g16 : List ℕ := [0x704233fe9f6ea654d03fb1b94933c3dbbbc936d08442fe39d19e9f597f0d2a9a3208bef580e4bbc647b4e59377a2938330820a1eed13b24d252cbd8aa1f00e7009a590ba8202c5, 0xb550754be9ac0fff94e6a0cc6bc1164f2a67997394957c331b1218e6533e97e8adbb2a6c92b4827b7fc16e8901ef17b657bc59fde84687da6e13ade84ebc6abebcf5cb6c1e1207d46706b9fcb95526982be8203a5, 0x0, 0x8c073d810736a12dd500909efdcebb8ab20206c47b2a02c83d6d5e15ef1eaa98498d463683cf1322ff79ca2377f3a11097d268dfc272a13a542594ca04f9220285, 0x3bf3487235caa5c7f6850af6360d756c15a3782eb1fc0a07b1662bbfc2998907a90085e547b81001570ab4abce739dc5a10f54c001d10db420741234630082a403d465507d0ebf32b4a809ae718ae39f899d94920384, 0x212ed1c81f82b5d05ee5a621a522418cd5c3a3d09ff33e20d4f1f7d2e2cedd3eeaf27ddbabb85185600120d38c0afcd18f1f2066cb82f6fa5d736dad51f5c9fd705bdd9f7c697071ee463682929f4761dcdd28469f0a6a9c8b0aee53eb811b23fbdc4877c0b1f96d02a0425, 0x9047a379671edc1cce82e066be3f768f96c7255ed653321d92ba1dfd3646c2e5f807a1b3beca638dba90a08e44f044f187c0333bb481191d8a00755c818530b9cba8d943c6133f6db033d0abfecc9a17c3a29ea4203a6, 0x165bdf5087d45ba879ad9324b9d7fbbabc5c3191b06795f6c7a1454f682bc82c5021f7c0e6d19bb71700f5733898ba8bc06c5d54aea8a3b932c2591882ebce6a0724aab229f994158663fd683a093b7f1e80288420246, 0x16de90d72603f076b131d65c875a63c9d39e7b2fb3b1654ccb75dd6b90739f6c43e8a5d8d8207757a9ebf599bb0a0764b3a8437617172c874f2ba91dd2ea0598fa4617852a9ffff20eea0ea997e9c85f2dd4d352003a5, 0x10c1f3ced9fd0fa3969495f125e4dd6cf32e619c90a711fe140dd54b1dd219e190f72cc5f572256e32f724e74434b5d80e2e4f397b3f00cea127f1420e6b051b23fb84479a1f51f147edfc258e93d85a45a8291eb06e829a7c707b43272304d14334a6861a5e2f3ee17019174794482eb7f58820385, 0x9c30acc368d2c16a0278b1231ed2dab7e6f7530f28611fa9319bc1036e03e88112324685c373a5f27b327c9b2709aac032fc1efb5f03849886fd050493891f8943bde267109d48df638822be8f523bdb4284b39183e529b2bf3ff21dbacc2cd104c23fe4c2594bfc6fd60c67dd9da5f539abbff8edf7b28f101ff8677935d230c0dde4f9967507cdb228d1ad128921e9f8a49e10f69e6e8d8f79d2fc749ac9f9b32e7c8eafe0fc289e880a004b62c4578d8369ec133770475fc6d8a09b817065b666720a82deb7cf548d09b99bbc83dcf23ad56cd8e2b852bb3ae588585eb99e2b6b239182a3e72b2b93941888bbbd80737b7be256fdb008de42cbc359fba04af9c24258bf9bff098b192096b595cd54d1a93c53f50990730ea3115cb587eab9f6a2da45bee8faa9e247a5a651aa50a862204f2d93d3c58bd548efd9b898b1701412edb475ad6ad0176460535f93bc18dd173ab035e957cd427a7c5bdc377928c91acee8cdd7d3b6ed1ecafc59011fececc931ee9caad9004ff0724, 0x874e27e8a518d35f2828b31d365760603c055ddb2a33ce636e257f9421d111085c84f096bfbc61b23c43f43ac7f46dd95d8ba07bc25f384fbb6e7a61b26d8e5fe281dddd9e30b01e6706a180becc97be19eea41917503bde4a3097d12ab66426094ab0df420464, 0x1ec6109fb4c6d09e3f434077856f6721ec0eac42e341aecf5e5007d40ed8efaa6768998d4c2ab3295d0313601f3db70a12fe036220225]

def g17 : List ℕ := [0xcd330d115ac12fa50977657980e8d6d51ce5cf5e393378ca06ae9661a616976906cea8fdd41fc7f22842ff22886139cd02e63c80d2d74bbd512308478f33dea2f8e34082cee1057b7cf33270a9b20324]

def ch_15_28 : List (List ℕ × ℕ) := [([1109, 1361, 341, 8277, 8469, 1301, 9541, 9301, 9297, 9493, 9477, 8517, 8533, 9553], 0x193c5f41f24e4659617480f4d0fdf3844f1a56acb41b8342af2d10437d04bc527f3f30682b3f19cd1c6db1df4ab166dcb7f06056887402add23e59ff84de942fc3daa9e0cc4d483eabbca31fb953838c6e6926af4a46236857c0c7e263cb297a8a5e607744218c0cab83495e37c4d1a9d7cb0bc684b2ffb1807e49971b03380e04602628a5fdf22d6f77604ceab0817a6e278c390c88af4695270dffb93ab4c755c6165ede940e1bd593970fd8a2081a91ba36b872c0acc495b20cf54ea129609bb3610f8aa43d2c7202649612c9aec8d390757a81da4571b908ab274f1011fe0f4f670125fff2bbb151c030ae875992b73ec3e161716e532d51300dfe559b4ff15eb9ee277c8382002be88510915d305fb1da7fc87248200c0ab48293a4f6085aa76ddc26093020a8a075f04f6242108110884cc097d421a385fe8a5332d9e504ef477abad12e437a563219443a96b79c3241a628a9950207d4e1e16a03b0428fd0d1c6b54d498bae6f0a1aeccca443a94500db13e850492f7ae2eb020f3f83fa41c1cf0331ee7e894d1192dd878615582f5ec9d13fdc176ec5f58f01d87c463ac12f1b42eaeb55958220a0c3e3b85ae6d1ecc55f4f5ed5177862ba0dacf45d3f198681b9db154b80c1333819e292425b22e9fa00e1f651cdead232a7a058a00c783d5a6dc1a641f889cc55b3becc0adc342f53b79d4188950abbb7f9ee2949234c2fe0f4e362463dc3584e6bdda27b92c2c36954a9e8a4432ac681c3ef5fd2832ddb9cb7c951633584313bf7d91eea7a8cd3fa2fd2a8c7b73df6237617dc2f14aca7930b08ee05d7608fe994b139d41f350a30e4fa92f61a17be5bac3895864cc6fcd26cff399333886763279769364e43c8a17d4270b501e4db85a94ffc3f18cedceb9dcea7bfde890d102ff1537498374e438768afd328527d34dde4597ab1f71b09d5594920e3b49204b04b6217feb557d17a3aa220eed01522331a47b4a654264547c5f407e6c7fc24209900bf0521cee01e40263bddd8fbce1cb75333b88045a056b8cfabac462272c887c34d1d8fe648acad3d3ab0a096ea1cc5320fee5cc46981c5f73d22cabe762d87bf7c1a1e4ae6d3c6d937f23ac66fc60a791fd01197b99c52ce8fb24c1fc122aa10ba2fdbce82191060534a9d417828861037d4c743e2ed3a74751ba096ed0102638bcc071d184df82c933cdd42bd77ce4aa0dac9ec89b5652037bb94b7a6ae04db2d67ae314d777ec58718c9c4dead92ae87ba532a325ae117162a7832c388f573047bfbd8773b756428c7ba5a9ec5103fdde3092df610f5501587ec77ada556fb8117efe3a790981afe7a0d4deb8f2d0009c069517cc6f39d8d3b520b7315f32a0a1727ec7eb37e3845e96671b5467a0023fca4236ac094f2fcbf4368dcd47f32ea8e95aa290a18fb7fc6ba1ed3da763df44ffa481730d59823dbd9a1bdc7368aaf7278abcdfd1d3836ddbfff8fd91ad068667a3c24e742b79c878d343e9502cb184329c983a81ba6d75036f8dbe71891c7bc51904eb6f6d9c3217b7b6a9963fb5ac9688cf3ee40a90b0cad3a01556d49f28593e0d296c787441b34eb307210d42f7fab1c766550d23f16cd213d104190853c3fdf1ec2eb8c27b03bb68c4feb1c9b6d2c3c6de206ebb02fcc9606bce819f182ee18482f75da46564efb854db6f08ddf644b65023986b0e3a013e6227f31d33e50970f95ff72e645aa25b0d93423b29a0531958fcb512e91470c92c3d9bf32645852c3fa9158bcff232f8742e785c2881e127f856b8b71ca20a5d4365b243dc22453a399ee83c0a86cf3fa5fd87e7fdbec6ad802f3f7f1e51f8dcb7bdb414276ab4647f9cde426779d2509228e27957c265cfdc8d26878793a38c41fafb6356e11fba25c73aa93cfe97851b73786184d6d9e3f4b161bed834d419a728dfd79fc43785b22e2b28eeca0df2cf21afc6aae431b7d54828fb1750a8da9676a0e110d74c78a5d940f5409f5f05771fc153e8f7a1b6f6b7e59dcb62a8ccd3cf9853e845f013aa85b7ed895f7bdf7fe004858aca7ec3ca1686f864163232514994ead1af1ee16ecef8abd5a17fecc128da476b2726495c93a40ca0d55a25ac4ba73b53be66e8c84c9bf376328027d0b29ddc4ddb5128ea6a07aeda1d6a6eccf8c73ad9bc6601efe26cf1bab1a7ead6d85748bbbbf89c1f6113f80adb20905eb5ba67e701095da9300a54d9f816daecb5179e5aa416ce26cd6f49800f0a70facd2732fad67c16b0b19ec0ccd039dd57e8e76efa2e14b91ec3f016b807cac6ccfb1849eda5d10f3338bd3fd5c0cd79f8d286b3ab1d5a6c16a5b47aca36be22bf76f3cc79b1a6ba64ab8a45591500f84342ad9fcdc1c2d6e77fcc4a7efbb755be2387e287ba5653acc4e5ebf4706a7a402cc8357b4ea5fd9761932fdce8620107335bbfbae7e6284569a3f3cacd5aedd82db1833ff92da0937b67436fa38998e5c7e04404be8e0b6fb3dea7ea1bd17b26f4a470f89922a09b5ea1b9151f2e533f42f284ded7b16f99cfcb2f541f4326ac50bf41060f8f14cd95881ae6d4d3ce7cfbc5c931c464947032f072b15771418188823fbcf3d249240ccc2f0bf9ce6d72f7329ff88392eece125ca173b6a00376584c9937a4d30ffb963b31d3c8b35f5598a95be687a7151380f297f19d5cd8814414e956068cebd63a96f1771f95a81935cfd5b4fcd52d0dce261e3a57f2c89b5e57e67a62e33f306a3891da7eb0de8d5cc0e9585b08e6bcf1217ddc5c1d13a7ea204e5bfa28248a8e9a35ed80ebcde3e53872f6cbe819b0a96df1a2a1bcd05deb3be37e2ec21a2d1c2c83f80f349d211744c53455b9ccf530ca380d60f571f6560c02adff8bfc7b752fa9feaa3321ac31b86a392a7677303c56adbd1c626486738525516b76926f47b3bf9fd02480f819708c6bff82a913c602f9a87a03a71a957ba3534234c776b1a0296081e77c730fd6c38dbb75afea5cfb0c15df01e91f842e144fa620d43b504d3cf7d4523345e44475d53c7835a0110d6952bf25b8bb3007968540a680a2a76e3a42d9bc9d7f4da606b6959900319f2f621da84a2df8a8f9cac199d15c69b75e0048ed18e648e4b343b9cbeded4d7b61f0c2776167013852ab3c6d9cfd3568cb8fbb2ef7fef415abc7176a8c198ba455a268c66dc2ff4007f1277ca802d2ffaa6731775aff36a4268ef83fc652276130290b141d3e3dfa3739f429f16781f32a82c472a0e47428a72536324aadfdc872b886fa4f01edc2675227d5ec7d6475e9c1320be6c7b5d58677b86756457e2793b4922785452166d9a30737c4786e0f761161587f769d9053f453f916e2c7236424d5c4562efb6dc62a73a6bbae3d573d9c6361b47f3a6e95e757d663547544e9c549e4eb105531853289607b506ed9cd9d29a5be32e9a8602dccf244646f1a32d787f1c3f78241a346a96bf92568459024b88fd9ca27cebd563ab855914aab08c53151c20c3bbe9354556d35e6e3095ac6184775880deed0f1c1d304cb96243738bd6a6a885c2068589b1959c25d4321aef82e7ebc2353c421909c01717913f6670e779d544cfe339af63a99ab2ea82bb245e4e0c8592de27f6b5e6e10bfd936cccc9764b1ae7d2eed98a868f4c6da4a493f8d75c32cb47361a781cca2076853c43bcfcd7774d0144480f1efd82828d12d33e80d0ef5fd42c1ec6bea49f7b12c21af71a2e104fecc04b4c4708e7c09f68edde36c9cb481de7516be6a7499e78fa9efad103e1c6ccef8d352883a2d895f06ea10c7af41ed0c3163556fcfe92483a841fbef8246db8b26eddd56631be31f7ae3696a86219e67ddf2895b8ee2cb53a843311ad689c2568e1bded1f18ac6f6f362b2decec1e3a3a5079ece8427ec732a1c11ae550e0598cc6136650e82b56a83c9b3231e8caaeb675aa9eb63a441fa7fa2320846e5c6b6d85987ab2a32c8c52a3193d984ae73d1f8010b74d5461ce509c246f8179b69bf57c8734d9d592b672dab016cdd6d89079a92509bca26fa8b540983ffe9bff5ce6bfc11d637627e0cfd9e2541186ddba11737e69ca666f0b970f87bdbeea3fa73daf0a1859c3f4f02984e518c63a967b9cc944f1acb5f6c513012f504c7951f76698561c2753540969970ea6f1e5184006fb3a8de7e9a738e504439d3cba270cf28b168a2858972757433b905281010cf2f242ffb2bc85ed5d8418405871a13bc812a4b79d9c171fa5938943d6edc644b30f2e49fb8fd96310aace6fbd2b48d7942a11c4f38dc1f63301a3b6cc64245dc54d44ba23d32eaa17305a19dd7a1a1bb7ca5a433c698090d069395059ceb8f5a1e596082461aa12b9e7e9ec64ecbe10ae1a99c7f7bfbc283f2f0cdf77374705a28967656153b7e2f8d1d6f02e34b3f903d9f19b86b933f11f9df48196ac25d22a463878c4891090ca234880ef006e3f0a93b5b55b7a6a03f827d90572dbb4b925f0ebfd5f418feeaafcfd10f99dc498f5940162b738262f83e8bbc46eda4ca9de5c0b7902ba5289a427dcd65f5245284d23f60e85f3d125df8feccf90abd50599682ad8c5e36ae3083e4a5fd138018a8051094e971dac6ce548c7666ce038c32b257a6a202ba042ce2b68831b9020dde61e3fcf66f1c710f2128a1f0a745893d132f3b34b302556f0e22e000ae37b2408d650ac40bc184c4e84192d50d8dfdadbec580185b716ab375f67411dbc3fb7230f2552e0b5a575b386a025ac14c44bc6a40185867b2f74cfcc3b40b4c730e1d8feb5b340c4db55802fe0aa1520243ec2a30dcc92ce13ccbefd824395b920c5c5657c50d133f1eb30d21221abbb9bf974b5a0a2b072eee23c9935cc8eca4436ff3dec80cfe59a62492e715c4925a27d0d8d7d3ac87156a1902e085e9b91aa4474dfcc7b4a72fdef0cc12895adc8912117c181310567a746e93e2fbbefd8980f52c99d7ee7e7a97793dcb4c4eaa79f77cad16b6cfe93545f1911ee21e8aafae894ab19e03f314b9bd344c16af90175e3c175c3a84d42321f2206c3868d562bf180c5d359a6657676e5c9004aedf14fde4cbfa7d6e0893886edd3c551357c0bd4f3a87c07b50db01046d4a5427b32768c8e5c6fdecb79e26731c87a787d4c4eb592d4d0f1ad93908d91cdd7c33b02ffb9d378311438aadf70f8584f245772683e7548eb1ccc7e44df5210be3327c6c9a10b79c64293e3082b673276a6d38f37653ebb4fc8b031d34f00d087aba71b9821fa2edb46a427b4226b42c7e70683bcef3b2ed0cba28f69c8b6cc67450f55b4880354bd8b77f671e0f585583db7d29180203ccc2ac9fb8e8e33c8e63f8b80e63a9f18b3c1), ([9489, 9537, 9285, 9281, 8453, 4355, 1297], 0x2677e4aa7ca45fa5e2eb0c84e6f86061e91b64d51312e731e0183b8939f4bb46df744355f65e301f33153bd0fe50d842c1f5c3b4af22264402c20122eda6272b2911261971dcf543401218f6168b5aabd5cce068c3a5b2eef52f7b3d25935e881de39fe4eea5375d93c3ab4c62d6a3b058bd64cf71160a5d3f2ffcbcaeca799af966f65a853947f340a84309f73617210335256d61526cbd60b484795d3a82a02f6b44f0734666ac4c283b6fb2549cf386cd4e6105165959b139701abdb94f05911eb7dff9ab8f73fee2c85bae92e80587e8bbbb06d297ab403be011d27914a71dbdab7a042c54433d746d64f40988d8eeaae3dcdc0c60f1dfce5c647e03e6dbbedc1f66edac031a2e07d3e99c15e17e7d12c1fc95ce8a6d4a0bce39f82b710779ec7f7a02f308c2e38a7f69150ea1474e83ebd05bb8e904488b6a48679a5c22c9fdbfc77ee9ce01dae97792220de6665d80c3ba1b9617a4d09cafbeec6c89c2dffb8f2571f8eced4982365058fe626782f4b076c6751e66fca6ddce933bf813e93cf37229eef61e276a714e4b642e5cb7caffd739bcc66157b011a4de89219ebcfff5f085615d7800e69bd1978a497eff27af8b29b75cb8e26875e58dbf0b6efdca35466bf9c3d29ca1a6b4331da86480db63228a5487170ef0ee39ad11b29caa1ee06142b4ca9d4e369df0ac6e53f95fdf1fb90117ae299db98f2d8df076d408ea119a956f4fbb3450e634097a3b7433750a2abc30ad4c7e75cfc8b06e06b51b251796ccbcc715ae7173db35ee8d3421597f7e58feab0f63efe01483843d7ec5ba732e11df469bd8c270ea95f3fd8c81952e9ef83b7b7432c17a15597db9898c443bf7d1c02140945f34612ed524ba87822ca57f63a0735a8632f3df06164841a50c6b4b7cddadbefeccd0cb66724aacca10fb1610ecc4a6a2fd1f760128f5a8b402e567b6c95e15cfd8c6cfd09c5e06f455c3951d82a00c42170ae95bc4790982e97976642d0e2a64e24f367ee64e044689725eb5567656babeb87ab352a182d2dc7ddaeaf07943ce23a1e105b694b7aeca3a47d9b5d961d34e691e66a75701e4b66ea15894906f23e3cf19bd10f36c32ccd503e13d40d0babe43448e79020818fe2a58f4bd738ed6e75dab8c6bec41a3dec71be407cef58b5efb13172659e2a84964bd0ecd84f9b4be8332e6be4282ed2bf5751a26ecb2021c43a297e1512ff442b1f171722f937b4a5f78cb8fd14f7050237e0b7ff2a5f71e2413449ce7e9c3027bdd73454a9113d6302491d74059bfe6d4f0728a161e2a81100ca002009141ec7903675ea3d6cba3aab18eb12225783f14476973cc3d2de36a7e9d536eff4fb76e5e4ffed831ba6538c2c81511c50a7a269a666a2f227744351ca87d2ad4b2ba8a6254b4f67ad623e2786ae01a49a8af0b4654a792965e2441586e260c512727369d58b4ee00c5644936cd7f8b9081bd0a90ef46b28283827a61329bb39fa46df0f7ba1a444098d336723ed1942a568b11d25e3824fe00983c2837b1c75c4fafdfb8620093836eb78095c747e9b4f4513faa8db2d887dd48bb1470c50f75c58ca753ae85bcf707499a39ba4cbb3194f785353f65db2ada7f887932bd243459f8549be948b0a34b33722733a82f5b29cafa5d8a40dccfb94c0116042a2f56663d4b74a92db73103870f2db347f938b523c79e1b18eeff46b5a686b8dda4a3824924c612f5b2262c05029efd9da483567839ee61d1f7dc1bdf238015fb90b1936b205d6215b8f6a3293b0b539bc0d8276b7ea531afa9b1792caf64022a7efc3ea367dde96724dedb9894e41afc866b6aa919b8fb1ae95f8e5c1ba860c8cf12f481d5c1d32384f62368cfaea0aa48d5037f1c4b3ce29cf9ba3244ff93ae7e1faf11439d7d43cdf5dc2441cb1f103d803271efdf043de50fef36d12c79336144d25821e97676dc095fe4aff09849a980a356e1050657e13e6e56f2842297cc8fd400906f8a2ccf1dab94f11098a933948da92803c5c60da9f2b8052c31ff9e0852d6edea633002c5f26f4bcd149509308121dbe7abf61d4ff7820fb4ebb64e0021ff381933e83add224564250f02eed57df877feb5f999db2a6c76970f646352535f8e89b52b4db09b2b040e84bce8f7d6ef06e142b41f5ec91b3f01c3b0c27301eedb4faffa99329f8e857cab3e01f98caeada77add7f2cccd89560b26b1bdd57e1526a78490b35cf30f18fb9777224b4dd98464d965718b045813a2be1bae9ae0ea486bacd2c21398fc46becf6a3eed8a57adda694b7f760a161f3cc89fc276f11b67b47c0728899c9c424ce653ee1c22a3957c4cdec0f0053bdbd650b8c37812eb5fe4b3c2eca9088ced6eedd31a96f62bd560980ac781a52bd605725f6fc61da41baf9b3ce80f0760c78404961a7a041fe0bb7dee5d023b5ec9cf6386deb4b81d9f20f54788e3b5d584ebba703bf952780c4aa9e7aef008036e801f6d1c242dcc8f0dbbf7f723d8ebef9b15280cb11732646e4f46a82d2b7dad21dacb5f66e4c87cd85d2c5a257f0356aa86bd2879ab032ad522e7358d8bb1dcd8cf383c49faf922ba06085f6aaa5b374b48c98a40b6bd9a634653aebd8bc667aaecc3a655ec6b99aeb1d149ba72db8e902d9bd0ec7bbd07e691f665e64d8bf5c4200b58ba48340cdaf32eb1cb087dba8811b94bec52dc104bac5eae5304266e679076f87146df755f0fde9a7234f67970255d92850d74aab64c57333169b20383f9806372f7337c71c3ab4024eed0b7235726816fc3f80c02be953930a1620d0e982f778eddffaee937730c36c3173def5d39a50dd54d0cfddeac9da892da32ccc70be75fb782fb12942007373d4e7cc5efd8f2e983eadf1109da3c4c89234793de1bcb32c82e5b7a12745d715a60ab9993ab58e30588b6a7665dc5cf8b500025367ac966856a0a17f07832bb742d416e995554bf95dba356a0a64f7dd9aa4a1e09dd652f267e772c30e6df2ba793da0f5460d811ac228cd5498ea4f31efdcded34c45ebf97447a7aa9b3fdaf07c400349fcdb56180ff651c14e3fe43b77bd68abef0a0a4bd410b0a3324a90ad6d093db26d15ed13d61eb83f77f2440a6223810c97fc5c17a656508d45bb5c54a1d528c00c529a5af1126c545b3d557d64f32bc334bda833ec17850099baaef8a694ee01de2a7707a30a5d2b502a1350f075686b663a4390fa7f96552aea23f49a6756b0f0ca983aff1f432cd68604bfbc98c82b3e50f9010a2a1ea1cb3cb296c6ab97dbf7df90f0c20914d88e6dd13973d41d0722697204f5c5961ef16e9e897efa4013496462bb0d4ec4dfd556114a8b5fc515cfd9e956aa839f629d06c5ee4dca5d94fe3a6d5e6e2061800ffefe05772d44fe66b5161a176c0b87f41632733b46e033877f415c627caa3fb143e19a31779cc3f59a057ced197fbf713f2af09be4caf44e5039260368f47d4301940ef8e0b28f7d9c57a8dc202259c52c780f1761f19a0ae69ca3cb2f24c3e9b39ba8ebd25b5c2dd343c2c2db3ea829c2ae84bb4dbe081ebca9051383fa287efc51b90abc878529197320a7cd2a17cc503c18186e55d8b72c21384daa4dffcc504d5c8c503b452cdee22e5265a2a1f4ef1b075ac74c2f8c3ae9de5258d58ef26f8647387dbcafc0b2abfd201f9082d3aa015118ca5cfa1f47678e4d167aaed10228f47303cd5e7bab5a4c307d0c206738dbd66aa29e01a6db1e9e5eae555531c6d7741d84524c6c894cb0612dfbacdebd15abdabaec3c9ea277a61be1115c6ed50e43306bbd1ebc43e0af95ff599d9a3d97ac2e89f6b343a67a0c4ece9afc4d1019e3eeeb4a05f0d1dd70a0e3840b02afb1e1edceb193af1c398030475228de562dcf3564066f434dd100311833214ff22e6fcbcdf95b0e81dac05e9176bce7af7eb2326cefc7ce063a0c95cb1f072b86d8b40b544aa3f71df09342699a57b95620333d7d5ee79392d4435c59d143422248b04c3042168ba14e9b3fa0a01e591a38de38b019d86c3e1c42c3fccc84726411fce3d5509c9501e622c5102c286fa4646403ddf11af8dd399fd9f239ca816be3b542dd41f3811c996a9cf116712c993cd723461ad82f4256d98323e25d535131e4f6f8cf20358182c7cd7e8a684ea170df243920fd5edc053511f25859b4a904c9d8a1f064aead9f4e34747cc2ff264458b4408f7cd43b4f7d1a9381bc387912021f996ff1bc089818da1c6025b8d92ae2cab264b8bfb947cd4aada059a22499f0945c8740a9305fb83c59bfea82c411428e8ec3dca3141ed86f533e30d476b1ece453422bc10424aa456d6b3d9dda35d21bd5d87e1302db3c56b4f1829203605204d2309fbdc4eb4a85497db28bc400cde887c19e04fb6a3f47d66092bc0cc2372a23bca9bb998b53bb5b4de1d41e4649f1d811936eee1b78f9fd7b67dd3f51019fd47a93466affcd58ec1bcf82bce68918392d69c95afcde3c302c014db97956d8df23cd48b70d27cd4fd2914ca0daff645d41265af35d7933f19fe509c8c52f98b4bbfe8a9a85facfe0173179453059648401f636332f7d843a068d197ee8dc2a76e9cb7155e2c980e95cfcd43a79dbcef3b2ed0cba28f69c8b6cc67450f55b4880354bd8b77f671e0f585583db7d29180203ccc2ac9fb8e8e33c8e63f8b80e63a9f18af21), ([1365, 4613, 85, 8707, 16961], 0x5f6b730f62f33c810a5834d5b241d984608cf86293ca2cd9ab7710763b70adfe5a4cd467c0090e16af38d1d62d47d5e7212e79125c30f24fc82ff08bc412f6fef2e38c4b97bbe967a79fb3f696c8ad038ac9ce7e34853b4ed2faad24b3d2cf64933813cb2f43f06c990f392ef988e02d25e84857d25b890840772ca28718ec42602e4e361b453dd5134be9177ff3a663492fbe8c12e4ffe38d58cde104c4184b92a1abc8c18d1bb709de4fd340cb726044e4ce6677ea0b9349393b2f0e54bc3b86af7d03feb2a78fa09f4e637f5ecab5759df2eec88f1662c7fdffa93417ada786887edad7ceb3508f5171a4973dd0822c65530b7e0863f4f7cf0d552364c12faef2a8bafb7c786985bd0b5db155fc89b3bc977af30e2177353088b12b71ddb1a7a79b5a22928f0da468ed8b9d6d24c0b70baac2553f09c560668d20b1cca3b0cc8d7cde0be6f3a487209e04c61fd80f07fb8524b67f51790c376678e274420baff264b888300d202df3f372451e6d9255a717609f35a7e463f00def9f60c83c6a6543d91a3158575c8e70fd537a693c42dc80168f105dabbec36e945fa78171aed869927ebfda4f7175cccf042f073b1e58ca282f7aa14019ea5308ff128f935f1b4dfc79140dec469565e4dab2463023b6567c8f1ede91ac376ff0079cd0da7fc05ab2518c4c5376994f34afc050a308d9913185b880a7f8dff72b88b7920be3978c9d7e4e99e23a9fd39383b9e909106358d8813191753e285e13c531d9e5324a93b9acb8e74b4bd3e365e019ce37a4068faa2ac710d091341319113606868fd319947cfea044c06cfc22491b21ab4bd80400bf5c66f068221881d94423a4b99c539b61a3cdd848d1ee72d578d6aedd0a002181b4dab09f4a5192b5bde9864c5ebdab0ca0f7b8402b12f31d904fdfeb9745823b3cb1e3d89bf3d5335d0c27e790848e85688cd1ab3344505e193f5d8796414ee7e85e32c71a42c9d45bf637f1b63c7da25795203e28febb4005c79d09ea33a4f747c24f7559af496ce042683d930768c6d47138987115477966d940914b629c251ef740f63ff52f8343a3579664bd384dbbe3ba0bb29dba67541314aca86513fb148a8bf225106d932f9b7bb9237c1afbef3a326c3a3824420dca02e9d5e052d4f10986be0ef6588c02d3bf3e3c6264152b5a523de8d77a36f99be7178b7eb819ec460b9b777b2dcc8e646c663be5cffddc61bb55bf2b7d13222831ea53f1b88c639e39c389ea2b3c1c1d8abf901e8a4dea775f85a56f0cdfc3fde8ee7a70c57f309e41f324154b92dd3e890ac39621f4677b5f71c08c4c8207566516ab0d0d6047df5478294c83c2c75540a558f1a012894b559291db7e8f6365c9f1ebd7ba78fc52144f43c6acb39c24a2cd21a8d31b1f96df64541491da9e62d44112dda60ddc27b3e57238efdbea7d8de6e64ea1fbffe16eb163da0e428fefea305f947340bd89c547fa1f3c4866a65ed46ffae85279df875327884206f66807579aa76869b20d3e9a84bb40ee3bad50a9c5948b2f12cd9af8b53d52b7c0f430fa5d7cc5d2b7dfe1fa372d1053f2bce579bf1020e3eafd947afc539bb00da59ec60866106ab0a022705e847eff62f121083dd2b5cc2bab13cee60fedcce78fe9a5983e35e69e70e69454e96dde6342c470f30dfa068907d25dc7ebe93f6606f74ae17a5a210ed28d57f69fae798c8c2c2dc9d035353faf61ca20ab43e986f04d41486f2021c47e3e6e0cd645d63ca0a27b477ca9126083fcffcd66166a598b1e46a63a7034f89a578797a51e282b786a49863ac4b1811a42e647ab5337673f5e08490d24168aeb36db901fdb3fb8e886a1c5087dbee9e5f57d298268035fc8c7e2f90c72e947cbda8f022d9f8f16cb76b52d3ebac1df0ae55d7518d7d360c43cac7e9200205ef5bcf309bc33e869217043e6f7457eb8796702089ee46a5c4511f7cd69cdd692d2ccbb3cca51a525f3e75ed5e6463a0c3b2ead332c7ba21b079ed6e9116d582cd7b8a4e0254b1392fa1d2d2386b18dccbd88ac0a4454bdc3e2c8b4368e35ee5bdd42654f4b4ac47f3f9536b78e43edf40ca25627e4a26671d6bc66461bf6055ad8207dfaae3243381f1bf51f6a73645c7d932fb071da70c279b8c636ebf89c84eae6c68ca91eec866ff30d3ae1612b219035c9f4ca179d0ad8ba5308e5c051a027f20636ffbfc857684300d2089d1e7f472311365e0014abcb68d53bc35f4b8dc45002f53b4a7b4ec01d27e3f90681873eebe8bd60a786252b4a40227db4a74799160fc48c4d06a90fa27df5efcf098b2ed3c82c24a859dcaf89cdd2fdabb2d13ecdcfc1b6c3bd6302c196ddf31b07664f05ec895a6fba7c312cfcd8a3517e7ff4e7f0da82882e9e29014e5fd3203e4c6ba1c18b892722c0833802189c3f954b7e59b7b8d411f3473c67c6ce5a285b6264df6c12f5618ea072c12ca79026b01a1ba53b83fafe6fb1b27b0337302630ae382ef631001d2e65ab88b99a3c0fb41895e5b5ee59eebb5c1cf3f18f4e6a85906fcdbb8c3ab3999571b0a778d8395db44f15bdaa89568bab8fc24677c539d0141963bee53705253fcb198f849180686c1efff713b7b33553a752779777f2e44f0fb0700e096294d11d6302978fa38f8f621da41c8a832dbb4688cb36d471079ac2d30064cc1e9dc50488d25e4e409599f27e853a2dcf308ec09b4b91c5b1c587343db3fee010b2af2087a2628d4238be9143fc58737b509afc34a7834d36dbdab9547dc2e9ab7e65f26ed455ffbb1135b4975b715ab203797db4b5555ed3acf1cafcd658baf087d46420858c37a73751d3a6227eb7bb388ee9df2849fb0d4ed1cd01f96cdfdc1553360bcac6bf1d62e4b455490b7b68212b4587fcd82d168053e914e394a47ee0a6cd28eef36da1c6fbb9ddc89969c18a82811f1d5a5aee94dbd8cb1f21f94d48c3ec74a327b4b178b6ba754ffba442539b52fde43b5495f8c8ffc1c3ac8e3dbe175c6a09a42160b3ef9f81d266805171ee53c3c635c29a24162d851115872d6b86efb37be2aff0fcf35e963695b4c80a6cb805631ae37ead5a1da7bd4a8ab5e19da7c72771f0d57820f5e66325529e23127d6a513a63140d2df8b30e8daf4f65a23239b101ff81757d164d5f2681f3ef249cac07329caf8da75eeff026e71eddbdd6f252e0b8ac139c6eedcd13b6adf419be2bb4d560e37b2c2e3b7a6291ed238a3dcae2fed9c61c2c8d33471266582a8f85e18334f2afe6658980631e7e5c7c3ae245b1cc68249093b7d6ca56c16c3349f6c53fa533861f720530518406b948cd64c48a14f6dfb634e9e081a3df4b045cb09c3f64252ff8b2eec94f776b5ef71e8bf07788c57fbc7d1aa7827b9abf2af5c270ca72b7edec3e184f316d228dd55ba103ae3ab87f62964a97c8ab7bf7121aeff0ac39362c0119e1e3797721aa2d47557338f8761e938b2d62d0bfa7d410e95f5cfd8ac475636041b7857b3eac2c95b9dc42dafb1a93ce345ea20fb041dc561f61f69cc6b93bc69b4e2214248212b854f15905cc65af170bad23d37d4de37a410ca756a38b3a2c4f2b46bd3c0aee10cd24e2718ed6e6ff3b6ad8b2317834cc8c54abec15758acf19cc8d30ce27ac7bfc8386d61815ef1515e3930e695c8e010a9ff42469029b59882eabe50986da52f8f32fef15a55fd35d05600a01753a5f251f2c3d148b8434218ad1a457c3eb31b8df3b7a3ccb3ffe8ea4e0e1ca381a2db4471d23081912868dd5de4b4bfbba2b01628629a2cd522594a96688880b16289b659e65caa55d771d989bc40d7325d5c6ad1cff452bab87100e50ee5b4b7a65ec17162269f6a4c965dd03480877761e35db474b22d5fd1ac62f0aaf50c63ad50927efc45e627b99280e488d8f4ef10e68c9b6a04dfd199538453fdfbbf62c04f160fccd3816d08fe7bcaa7a0cc63bc4565687b96e649963b4eec2069f5f0625f8e0142965b6b3f9021bbe682f9e28d42103f987a19806986e5a5ead5a7e07329bec06fb5fd0d6cfa6f0780b15e1d80d187d5cde0191493431f0252b97a73854b1323d2409e1b5d8a7db8e3aa1deaac5a35274bda1711df8167989a38c300433861c820fc05342f488a2d5e3e07ea1998689b0b5023084d3bbcdcf820fa096bc19e0af395f2d765c1a93c59c236e3e8ed115c422747f9d3aa73d6882fa56b83ccc2ac9fb8e8e33c8e63f8b80e63a9f18a8c1), ([17411, 4373, 20497], 0x7d999124116c669e7e959a456f1ebb1346f05208e58015b31a5ee24e16298d1a4ef08e4c3870ab65261862f3af846e14ab275baf0e53d6635cebfa0573a91a6510b774e2c3858d8f989db6dcead85fecfd710e09f1f2458a767d1cbf6bef2535a47e5c3fc6baee4208ee1739973a917fbb35663e4d8d1c8c8179908a640782e45e463dadd158b7a56db23f013d5a453495d48f37e3be98a93a4c782bb94ef1970fb47954630c166ec7d516a19b300e7387e38554fe9d3c021d40b10fa547dc6e0962bd8707a1e7c7fcfda760bb644dd01d7ae4379b06a5a7b072f3036a68afc31133ea58ad27ab44069741aeaedc7a8e20eaffc673034da051017325563fb4473abc8ec5874eefc5ac468b8a9038e633bebbc83d2d55b8097b73aee2b5713b17ee5f4af14ebcfc02ad01ce13c38ad7a62bfef9bc6db45195c800eae2f97cc3d7c011e4d31bc0abfa7144c8ef6a65ffcab3267bb4ab3c0d5f42784f3a1715b7dda2e5ec0cbc28f621278dd5ad7e304d40bf0cc454eb5885231191c01caf373afb3e18aab6f92a4128489cd9ac0918183910f879304fbc3537314d688fbb0d6f9e90ad05aeab602942a6c68db3ac6b74b376e258df7f35e95d56a9ab06496e0ba6bf6d0aaae0ca29f21563a4c46fa11eedf68590524cd4f8bc30a8ff14e0b40d795784702dcd5043302e6e757e22d89acd6c7cf0554fa2cfba693831ce0f79031aaca98050a6b4f25bc5f7fee761a81fae00a769fc33dba6d1ef313e50f8346a658ff98fcda3a750b0119f7d1208d2d8cbf4a688e1d05e0cf1fe1d8898fabbc0dc4cfd7581ce9523099884043e7a5513d243c49c1172f7ac8b1b5f3fb1f9ac6dcdfa875127ba26c369c779f768decb6be84fb129163c81d8e3b3a63c1dd14d4e85af68241f318eaf0407b3598152efcd6d94a5a9fd206e7d39db3598f3f41a18a4f79ea7dab3117ab5eea232849120d9501d0d9e775f79b30327113038095f48bd3d9f24aa2d23fd6b253e62f34e2080719624d524e486c5cec0aa7528496173b8d5370219ccdf146caab65b93ce04294b69b83ed6ae9657efb9ba63123fcc4c503e8badfafc3250825ef84467a0d09605f0462f4684179cf4c704ef69af90806e39451cfdcdbd4fef8d008a634fb80024002d2abc2fdeb8a8be05ee2b016335cbd321b4eb5b265746eade6477a732ba23c692f0ba0f00e533f890574d6ea0e58bdfdeeaa2f8f9259e79ee7fe0f8225645a93e71e3eceddf11e850c50e0f14255a1032a9a38cf0c1a9efdfa93e06bf63c151da78aa70ab94d155c1dfda56c48144ffbb8caa205782d472e54186a0bc3870964d697ecf4ca0ff0e77514ec4b1b8159200dc8efba490e5cad4635ad94862ddb3ef771566aa1d71c50f56182e8735b7b643b2267ddcbb8bff9fc027a351451568896e8671005a403d6663698eb36df92de0932a253821339f07ff94ad68954b4e9be32b4244ca33f09ce356af335d85bed10cde12ec1338fa40283385ef939d94c9bf1d19c447da669668674aea9e8c93b51ce242562541b1aaf2d237706c82c3ea143bf6a5937315da5c0e94852c761260b62b09d7c886c1325015922a327f73019f2cbd65788c94c60cb4319d7697f9f32eed348fa8dcf331a32966a04214a27924d71ed52148e90ee4a083e6ad79644f23d71192ee71971f96fe87368299c524a32c9adc4604062d2477abccefd63423d078d0cfe1bb0809555229cfbc9589e812be6c3e1c76586322d6267f7ffcbf515001ced665571c7ae0290084bf5bfd6d725277a0af7ac7d829a31057af977c17385b99133745ddb01b68abdbd6536a72e6281f338bdf130ad07c9ca9f4db8da7d386b2900ccd1bd46a53b8dab7ea1c1525410a1670764921f087c30802cf898151cbefaa5d3318f2d8fdf2956c0284c63a0a22146e93ae7b5645e695223ad21b4121d716d4a79d124d8080736dfb073c6f00573260e3a81546fcee1ca45afea5501ad619f75de96e146f49619684b6c785d353f97a62091a9317f0c2dcd781501630b8858fefb0c47ded667f965714bddc736c1e7a6330c6646beb0f3b719ab1ad3c0b6161ecbd9e2eb7777b165a776c736ec31982d613451bba2f427d9f075935ff4063831f4d2539aa15f0ebf454baa79002d0f9e752b528ef399fc12ccb3168061a69c4c539021931766e69471682c0641ff9586faa1f33d08962f946a2c4e42fa8cd251d96ba59e8f215b9ee12106b080a00776f967b4763c88c37e00d5d87402166d20f94fb41bc4b4e800384346467f98136cd8772d87e60bb443df9481cd873946441710bbfb6d0d4798d0e9dc38647f831a4c0db26d9665c265f32d68f5a40d81d7609fa1a8d93955f5b6e4b0a8695d8ff6f21b46f19d63ba55fcd996c270962e3628dd203eebc8e8cb004c5e6afe153784a3297f4b559a83a47afb42ae8d47f795e280367da45d34b8940b07d612d9d2e1caede939cef90d1129a9ffac8c68bb4562c9fff385ec7d80a9f9df931a8ec02f32227dde53fae2f5e9b1a96e0ef82bfe538f0d3b85a8273582130c694520a19ab84a5c69bdf00ea28a4bef10841b0ed9ca79528ec1d41ae43996eec24fdb928f05118aa838241a6b5b4c523571b6131eb36963752d80ae2ffeb63372169440fb8abd0027f42e4d221057377d3761ae768b1e7a3e8ecd05becdff243ae656d45d89bfe071bdd3732c2430aa4bdef91b9fa140161f7c48832a372eeb5aea49b3c28152c54ca42789db63d2cc7e8c15be9285def097696402d845465d354130795927e77c9c63b504990552186ac3ab6bebe756b4fbe4a1d0f3aecf1f89c31638dd904a45e1d53dd3520abc7c49fb10cb206c3745eb8a44bd2fce19dbc8792df3925a23dedf5fccd1392714992b492277f30cabb77ac6e9fddaeae0c1510ae226f9e60c39fd2c3faff796877af05253cf75f498d35f03ea3fd152e83fbba65707cfca08f19e66842ed02b5d999793b3bc0ee5284677f72d675ff78f11888cee832a4175eabfacb140f20baab5a54877ce7339e1d96b9ab14ccd630a8cba96abe6dd0a9b1c1ea3ca2de96bef5a02d84322eb1afbd2e5defceec3c5c61b9da8ce460a8be749fa8597cd68faf7e465873fc5fd3787a9540b96cba4dec794acb1561fe3eed7d5c963083d1c9eaa911d1ea33bb7125633d508bc8565538128ba6ed9f932344f0c59a7e6f0dcd6818f6e1b10c356e495df720850ff103ed5a9578d6c24bb1de915759c8f0508c8a313227230c707ce40bfc8de13d6d5d22eb86a3cbb54e18f89f20cc624d998ca57811841633c40a108f553cb312c94fd15840a3e579344537fbc41f94b68ad42dc3fa8e42d14a44bf3cbb6c62e22f0805209a755a01da28c71b7e507696e61f7a3140548c966715f841aaf5a6e37635889ce7e8c4dd1f1df936dbdbe4497bb778faa3740668b51733fa17c8b7d2e252364921e5b01a55c593b57171d3f01c025c0faf5e2e1682e4b2cad07f0c17a53fefd3f07bf889adc683274b38815a2072e1e229a0cdde4adc0ec87befaa15533751ce876691fc948975024f5ab123e4a27c961d4237e3262278a49e83bbdf59aac019c4880802de223f8b80e63a9f189501), ([9475, 8773], 0x39381ec7bd7ffc25ad48c5dccefc06a00b8ec36f78a541ef83936a35b15bc025fd4e806a7d777afa518769f5647daa02899f9ca5321a8d4cc4e137392b5ed438bdf373f0faeb87586d2b31f3ba87eedebd51b50276decd74f163a3b341a922c7bd2fa5c40593f95f4627c46325fc832a9feca432a48ff42deda70ef3faed6408d350f36452b1b7a37e879b72092d1d12b2d4e0847ba879643d1f5e338d4732591ea6a2a702cb82cd9d1d6ea725949b168c163d922d02104804ae78859b6d733030b37d3d80c9e5fe4ea5999df3f080079960b7c08e68d3af444e9cd7e01672ac526256bc98c7ddb0b70ca0782b7997b2e0bceced6663af4f28c4d424be089f4c494ef7f5e2f1b89dc7480f1b0391427756358a3144794f05991667d7c87e4bdaaaf6e9536f8bd9c0c60ede9fd25951568f2ab4e15eb19d71e8b34986a1e303aee6065cdc4cccf7f311a15a6a42bc8e00a089bc8c5d7dcd0d7dabb70a050701b9c3129255a74b54aeb865064d11d8af300f00f071427ec559e87d7fd76419e18609b8048e2464a82c7363761a8642ce26fc85ea400b05542ab843a4bd1a9e5ddcc502897969ff1ae1eb039c3d2e7473121e51cf95c28896f214522ef433dc05c89e62823e44086bfa9f90c3d66aa8a845bdbfd3eaaaea32d94b828ea89c01aaa4cc224b2bff683f3a62cb0a16264f3fc15a7f521131c99b11fbcf4be997d8a12f736f9577172c3b3cacd985b37b1a134e85c9c7b86d0fbe7326a2d3bb27708268ef01ac795e5de8ad853933cb48e2f9f805847818b00c9897c6adc2093d127f0cf9dc3a9de7fe9df21111bee542af78a3ef12dfce0bbebe4096a9c166629421189dd9fae3973a186718bff775cd2a84be680bc6076f2cc16e55217dbd3c04fcc90b1a100c67bcaa971059bad5e3b0fb96cb6cbbd353016443ebe2ab4ce7431d816fc235d9a4eecf2387710b7a0b2a573cdbafb6dbf44ce82bc5c93c4b75426d1cfe12e6da725390b06f894a9a5b920ce7f15ba6a4261bed275550e1296cd0c27193dac2cc692e1ad76652f3448e9ea2fa211533f51e90ce75a6bb25d6b42dbdc9973059aeb3ba7d26d4f652bf45b88c1ec5eed96771fccf7f2b58c40efbab78286fcde556da383304bbc32b5a876928dca67bfa1cd4b101c4c0f092b0537b9c72fc3383e8f8820a0e1b48421f2f80b7b31253afa66970f03d7c4e8f530418be8c990b477a7e2caeca724c62ec79b72cb2c1e19d20a9838f101159fb0c1c612e06b39323e2abb788a134cd2cd5b1c2608c74982feada4062aec8d99b30414fc14a129a559a9b1de065039b8f3008bc16607919622c48be81081ce4092c285a33d3914258b01a47f1b4fff5017ae008b2904d352025dc1856e5b79803aa73ccd0873741e24f1ed7c16712f7ca91ff5020eb4405814b0cad7d52e8a3f9b6ad1e7df7b2c1cf37846b5dd08790211f8178b3f3a2bfaa7501d0fd95e3cac7d91d118bd868bd96efc8e1a88c264902a7763e841d509ad73460e040be91369002faed2a17c842d6ee3c47e0bf33cf6ee306a570fb534838ea615958eff40eca20706b3c0f06dfac0878f3ef52d77321c2a946ba7cb1cfe3ebf1f4f437eba1ea2bda919afc2422d0a808eeb05bec282771636bfa7bf958245fb5a9752a10cc62c8ad0c7992e7b68b3bd6644499d0fe31e2ecdcf5fd16794188c1e41d81a81074d10819f34a6f543e30b005a48d4f947ac0eafe1ba9caac154fa677a55ba286dc8f004f39aa59dd76488ab6a6b4d4c78c2ddbd82f4fa6ded6559788e6406137748df4dd06981abf469463fefe1b498de53322151747b0e495d3d43143330efe1d9bbc8b7840643e7594f1df013ada6fedf4e4dfbdccd9a01641bd022783b690e68123e4dd5c4c36436717b516d33792d28f3264f6900479d1ebbcb54be4b86e70a7b7b706ad7f9c5883f601d21a2bb1f974ad017413e86fb70b57ef3dce621e3f61c8a43c3d74da4afb6242e7dde461f748c771f6b171b93601dbaca3b9934738d01005e826aa23f477ec66f8cbc7791e19f0be7f4f5c440d346abd1d5b60e5088d80e4c019b5534fa4172199efee199013471f6a9c6f38c5e0d6a75a609f4a3da45349bf2ea02843c8dad34b77435247be8ed56a4a30ec6568d0e32936efadbb4f4f8e573b9d0f5c0fc1ee180cee422fd951e68b85823e660ee0e86c8bf9753a475cda97de117c75d78b15b137a2cb9bb17bf2c1540befb73daf6c9b7f5537501be031b3c2aa606c8bd54bd3bbed7cec9f51cc04916f12e29896000b101577eb4196dfe052398307548fbb411d2944a6e1fd7fa7d230fdebf12f0b802ff0021fd886d408fa7a436964d89e8ec2291138addba7557763179a2564f45c57e589d503b49360730b8506f2b7e1569419159d5939a8837202c3adc28acaf5e04146c21f5dcefdfa325847156fba1d528696b8e0b5909486bc3a6a9b252f668dbed04fb2441c483e82a236776a848da692475506d784de9c3060c40929bd165644d64d8d8b6236ffa80a72e9c7569891da353144902d0c8b8259e148bab155112d6c880a654d3402a367e1bd8901baf9cae910a49ec51c81d4646aabfe3da3518b5fe76c2cde0d44a94cd69204ca0c654a2d5717a8b40a6826421c809d06af2597918bdbb4184a7701a8bb3ca9f1110dd3a901ee5893fb40bc58366f7ab4d95d8c84b32d19446398d2eae2f65cbad6b62e721a90f4cba0ede570dd875b7ee4b5f415ffd2cc2a69a11dfcee0c1efd21e9c1b8ad8ab87445f39018a584f51ba961f2e26edbbd5fe5dc592ae1eb76b19294be40973bee6c40b6d61c033be00b907f84634ca88a27ea99c1c7fd645559e504856a6a9a4031a2654a298fe3227ce245012aecfdcff0441b71d378fc84c1521236b6149f8a3b03de2f65b5340135a343f26e66c2729031007f9f506447011683e7a9738131087518e0c425c24a7f07316ade9bac9e3e7017f8ee848118e4c60bd77370b3c92b460eed8299bdae2910b2ac897a0c04ad58019ceb7c217f069d13844eb7679c9147858ab9673690ef9fbc7f2a5c65db739a49c5e92d0cd3721671fd20fe15caab615356015482554af53af269a438ecd887738aec2c409a5452f5a78a9c68838412458c30098d40d4cd751501301757939598e8f7e8994084d7d3b5f010c08840aaab48d0acc1c6f521f7a196f38322c17eab06e1c6fff364ae6ff3a581d17ae13a62daef76cfbaa18a015148ae6d19adc59f51f9eebe71bfa10b92d798d9609c246be4987caabab94fc150751189bc75c5a0d4898dd24330e397106ab83165a7e8bf090a7c9937ddb5c6e89c1ba5ae9c31b2e24aa75c30acac5561ccfb5fdbe189446a34d5f7574c7477e12cc38882ec787a145a9f258c5c08e545f817e6dfdb0bc29915954356ca8f97d63e24b1089be98e177fb576d259e4d10da3d519a4b6c7c09f016e29875b48ddff77d6da74235cd201ba7809ea8396c865dc3a320d54f32a6da1083b8bf5c73ae02aaea3e1a6c737e3201a8327df6b298cec1e1a7546c4619292168c428547f6766aebbd4d4dd6cd99530174d641e843f8d048ba64482c9476e13e15028dbb638d40e63a9f188f41), ([17489], 0x2a176e6f6d3a8dff28a3c9f44d8bfb994990b587ec900f36b07f414205864660ee2b1a57da61df270c2a9840dd2fd8cd21d88e395f194b604d02783fb9f14a5da5a07a20d456070435ef9f877bcc2b024cdfa08f9aa0bced1706855c240ba1a68ffea56f15ed36c8315d1d26ce299987f94e0b15096d71ebd6b1ab0938c629af00962d74d35922ee0ec14be24f5d5c49642caf6ccb5b34f4eb77700680c73ec93dfad58256484f8cb70c58d923fec6782588e1ab4744aaf172c17348e099fb421a976958c019e4d09cacde944e606bda7709cd0428dc0da9106d4017af08bd46778c20be1f22fbf6e3d14852f7db52500e028555593395afc47b76b17ddec4bc414e62b91921731266ec8484edd22b5d5f8d26c3f1c812390479866c3a4cbbdf9eee7d8b9981f638404f43244a49dcdd58d199aa3ae1f8785f722bf1fd86598759f875d71cb9ff63e78405b3ab2a203ccf9add89507560d5a5b12634311e4403224597ad77f35a937a2108cecf23fb3f3ec8654e02cef300cd5e0b1247eb1b309ab92ae5870c1ee8834dec5f871bf95bb49a29016ed4728d841b4ffde403b6a344781284d54bc06097be2926f0d63d439fdad75b7c4a4ea77aa39f52a71e8c987803c7d8813b3b56dade6fbba8a1f1e460388701258814cbec5ecc77143110fd20bef9ad68d2432e195bc8c8e61d96a1eef6133f916da8ae2366b06a801457b66131e527857c2af9545574926b1cfef04a6bdba4a214d6a5c32717e6faf5448adf8c3dcfcfe82703436d895520ba1a4592206ac5c43386c6483467579ace6e391ca8e3ab4ade5f47019af952f21c9576cd7f9e1d2b15d7edbe84e5370c4616872ccb06dbc6d7edeeece4825b01e57a3dce3672026ddae504241e5abfd4ad29b89f5eaad010225cee1b6afedb920757c41491721688298d221cdaa50c00128d73f6cbb534e33ba5301cd207af5db6e97ade50408131ce8b27ad2ac83eb6eb3f390b67784715ddbc06bb1e411150002a105e30352ff9258ced3ff5480da8895791ccc1a7563b17819c63ed8fb324db2019b4053a517c267cc33296fa5a2ab403eb400ac8fe24e9ed99a5583e1721d1f509eb97fa940417db04d3b9d9349acb29b9ec591bd86faf8d8a4ca9281ac0a7068acafa2f045fe165d728ca180e078c6e3c321a2163f4bbce911a852f60bbc904aa719df8c9257e8bf377b15ec68b30b81880c0876c41f0d33dd1545cd3f7ab5addda94a87a801288b3b42902d23273c34b452b77cce0b0689cb995bb4f46b0bea050d373cd561a64db183e4311f9ba9cbdf45e040c65bb72acc0cbcd62c8ae4d33b385f34337a86cea3d131f1d21cf8401d12d405988fa3a8452e45d4591a84e73b1aa843355214aef43467ee7037c9665ea6798c9eb6aa484913da4849741173c0aba391acfece8668ea548d437fa596e80f0c84371ee62cd7b39fe1a996588452a9b46d3e70180d3e30cb34911de27c6b8f4388b1adbb1e487094e0c2deab630450929de9a8331644817f639e654e3a5e41e62cb41b943cf7da23b7945a52f769665d8ea9712ef081d4617107cc39d62e57b52dcf3fbd02bf75a6796f07031aba676dfb62f3acae17d831e26481abbc34e158b11fb0c847dd4bc7fde1b7e0cc60519dd9356b83020052da181790df72f06d92d899b1298be111d5877f41ab1a2050d2d24af6ea22e9740021e2df9ace34ce3220934be3627b7c3f7ac516bbd62b8fa3b82c0ef75428a77f6c4b804a1bcbffd08869b489603e646190a32c6bb685279df804becc58496d5e5b2f34dba5dc2ef02e244f866c5722cd214274de690b4d2797564ae4ce821bcc9522f772522a4dd017e66d8b1b08f77ca59e9b593d0285c33d27e1f852cf30eeb4b42eb05bee573619c2c076741d0a71f8dce0e33c31b8482cd7658272274a7ca24229106d5b9cc801dc9e6ecd9faab0ecb24b2f6e837211dd532fe9b5cc87011eb0dcbaa1c1cba2312cc853de80ae7fe62d20aca173714d5a857d40d3e68d501cf3174d854a56acf7de1c8f57a897281a9f30d1fa1d6a6cb4973f520dcaccca0693a98592cbcee6015faa257e80398303fac754e93b911a1e1bd070815dc6508a38589cd6b0c3f409513c30d7fbee2718f7b3124c40dad7fa1da33a40fce02d5eb58f867a951bdeb15041270c89d76ec2aa12eaeef7dae6db7502261c1087a8aede3efeeb8c95cc3a73190ba9a7229978ab12497cbd2c4deb036dfeb7af290720cd7880be127d81c74a2fe5f7810c34d013c98616a357c48bb50298512eea6221fba5277faf50bf07a5571c407a572df282e20b6b65a84badc8348d07ed55cb7f40d3481ada2d877468d76a4ba9686bf7b7e2614ff54f3da03a7585b9530dbd1e1763319e8c6e946592c31445d4b96eb9dc095af6d1aa2afd2542b4d738c851c9f95360be47678f67f1c9841ec2abf0a0668ba772c9d536b030d673666f6b85e07f8b524a3a75ed83d11b61af952a2bfc1dbb4d60a5c6faa48ed34a738a0b9731b0a00ffab869b0c8f399669dca698aedc54a8afbfa33dfa3263cbfb49a880edd3c85fd4695de84a566800e1aa03a6ce82c64d3cb4ab25e3747d2d705ba301dc31c91714ea273a61895f41c5909d528a644c61a586d21), ([], 0x4edbd95c9c1a657259deaa1bb055a13e97d3080f8fd95e4ca1f275cff97794a34aeb863b66e373a110a6a93dde95df26e5a0cac5477a37861a796a53881508c30844727322433777fde49ab4367e45b14358cfaf5d970351f362b0a4470b224c6602e0f40c4a1dd8aa8a9c36faf7699f7db6440ea7cb75d42b2a3553158fe8d7cafde0e8d976364840c650101d5fee74e3c2abafc4dfc019decb747b4700f7aee60955b07f375cf41f9a0055b221d5666c679c606ebe7081bd86750de841e0d1ac185baac710d52cee8ce437c0321c38217e59c6e0260e8018c05e0848417d121c71dd6aa3f639d6bf0339225509485535f749fe4fff2f9dd4fba0324bce0ec1859b6586211751bd2aece4569d95b766a10f8190bf35daffafae00c5eb53014466172e23033a0b418cb0c8f3e491e041cc50018c3bd6218f54ea42b180933b14620d1412c46ad7e46c037f3402b50e76ea9161f84d509dd0733ed7d5735c2e991bc2bbe9f2804d0b90bde7a8cd04a0d7476f43ce71a55a4f68e2ec8fac9943a2423d0bcae7db60c626258d99b8a51c12d2d6b1bfe8ae5d152a77263f25e2856b17baa05a3cc2785681ed2f95d43b431a86d2be52bf9de1350080df63468f1602c691252f9ae10ebcae88d7edd8efc44c6ad74c249b289a34b7c720fb69c0ea26f784ddc2a8d7e57202d7058eb2b9d4c353e49bfbc5927bfae0535cc04a38e1716ab3f153f66c3675956f37b833539f8032d493e1188935bafb3807a5f0504ebed121093c703c4ab3b23419885ce032d2a2391f89240604834d47a902cca1febd7aa9488c682d0ee6b1d55a34b88b7dc13720493cd7e83d7ae1fd64522a6df3c07dd3ae44d1613a7a1d756f9b757678441a372883d3e05d9ddf5ab52f908118c5231a6c083af0199f30341288d594fdf87ede6952d1bfe62bda9ea1c4c3021d399d6f3b722c5cd8f40dc10c9b146f9c287318c7b14d4ecb44234ef8bc034d3a78d32eb74a483ba6892ddd7884bb62f0b03c568d8569df0fa98bbe3c3cf02d50dbe439a7e53333d8ea35f5423a305d4861a06b20dd054dda7f969ce00c6133f68eedc95608640061af9728038eb3ec8661c4acd18b5ca8c3bc861bbbd9dc754525d906e191906e1b613ff338959bd6816b09214104361f031c30cb6570f9fcbae44abfaa115228158d9ab7d53cabb007c6d32fe431431b014945fce9d8fb0aad53b3b733c412e2c563cb42d4818e8629a99cf8e304f7dc123b61d274e400cce863e199be8931421276425491845e41f632c71e1afba803fb8a5dfd9c2508a1635e540477da4dcfdd059c8901760aff094c6f9279b79a1e810992f67d865d0ad37f66a4594c7a1794fbc10ba5bad0b639effc1c9d3918492e3961eabb366dbb4ef3ff2f3b074e34c85c096ec01704cb5dd5cba951f9b9e03b67e0c7f6d103a11115c832484ccdf0abc3dc2abe8f93a6a20277f40f6828722fe228f426ee45915264220e0c4bcb63b509db4a19bee0c737257d8b44424bfdc7d411f3cd8dab970a3aa14dacb75058706b77a65119d26539dbb9d39e897be502262c03b1aafc81f36eb2eec28efbac7a48f27b298e97aae8ade88942a9bbca05c884d76124ecd411c71e1fbca1c445b86ac787319c90c1cecc3eceec8b9c0b27f5902485e03523a956ba42b527e234cb04e6da1a866f096dc19f4a0a0e8e24d1e19c8e80c47efca551458da5ecebca9c0f4e6c2361c11be828dc8d51385fdceec6e22210de6c8d7d998ef7a630f2dd6669b559cb2b7f266e04dacf75955a4480a49720705bd9194c7e49c9d84c3e7ab56a4d1227d0ef33c5dd1f676d5cf2248b8ce60fb0332f49fd9de7ecb940c4cfd735445bb356c0e3dd698530368044c622ca21b902267ed502bd6eea56699d22fa3a4851b218fbd8f110065fb4c4c6476f896db3f0ba5412d8bfeed09a266f741651effb753ee729b1ff3600f2843e3ae447f0407de3744be47df0fa33bb500d914b76bd7e91e5431b7418461d353786b44b05f492c06f696f0f36ac53bd11b68d6fad099e9bec737caf3ef763ea4c30955eeb1cb4130230659eb2f2875eef1e3eae710ccd9ee9cca4d11218c51417fb4800b029a785e37244bb27a94270ab81b19a700014a53da6725ec7ba3c1751554e2783e40d5b6070e9338c0d41d994cbb63841eae689fb7f925f7c965dd47c1f0b2abe17c05b5ee881fbb3f9c3600aa0cd1da4bda93635d52e2f940fc1713e08445f1125daa088856973a8138d40d2432e0a8076cf3dd18763a81408a1e8c70a6fd885bf0b604d64c49c0a73df49f1a4ab6a0d3ed59634d89e8f2a035222bfd427b4bff572e94010b221e3bd2dccc8cbd97f22ccd6b37599b05936c46ddf047eca436c1f798b08340b0e678b9625a600e7ad5fcb37ad3153657f99af8254eb32ea0b44f7e458e336581696a5ba6eb40f72bfa2d605fd0546bdb45d5277aef228117a0e971c490a5c15482a8357b04af2eb11615da09ac73840c3b6b23247930744551fbfbab56ce13a315ca838cf93d53c4ae2d9c08f318e3ab800065a07907cace5742a7c478a5734c268936de8f36d95dcc9c925a2cef6d2b5d03fd6e5446c3cb61a834fd3f0ebccc448b79cdfb4ddd7b211d1fbd39b83ef7a5a332e199e03ffbd61327518a5e86f6a4216a033711b340b12f5c4424a694f0c461b3e8aafeca135a8aba735db05f842b9037477e9ddeb8d133244f2b12e652236e14c12406aa9ba337a5773a3ff0ff5eaea7f9344fdd79dc4cb1b5833a95ac3f87b55aadba9765799f5b6c1b9c497ef4b06ad1ec01b0f2efc43b772f183a831911ea3f6798e000e05a00b266fc6fcd80e4763268d9f2dbec945abb57f8a60a81724a530b611a825f08ba1d25d12038f2f5abd18fefc0446509847fa4fbff95a35159cadab88d597f3db8199b74aa9e7e6ecc8c361f286185fd675858958bb6dbf768b39c742dc94ffa435260c85ca1eedf05cf8c5a8fed998bf7851660e343146e3a254c6a53d34d9dbd52346eb5b49e73473e8a9150a0e71f2a5cd3a5b78c6da8fac17e9e6d3b99508ff8eed180b2953e5418039544a78b57667b5f8393fd18f6ecc17022d0f6bf0ee04886d6f36a6b22edbec728862b41d78b9e3e81dc19aebdd6cff28936ba221ca2073074d98a78a080a8316540d5b4b86606dcf3089a0c491c243f99c23d9b8ef79aaee3f82ac208fa304ebdf147dedd5201de9ccd65cfca81a9aae4d5c2d6bda6adda759d2f61fad5caf42b2d3888a2f2cd4b659604b7bd4ae91860cd839e3d31764a9d530311ecda3ebf759757ab4be4ce2f8e70f120c00456eb3ca9091f46dbc168dd91b72964b1545c4424f059ac2165e603fe8b42ddecdfebb1337883c1c6f495a71dfb96f6aea596a76fd418ca41fb316d652bdf9f58234129ffb7cd3ec18d9abbdb959650ea0ef3be54f49fef276443eeb78d5be75e5d4ed78d23d79db93dd97ba6ea63a84cde512a5dd5cefc37e02abfa36c0774c43bc21a3e90b2eb86a0fea2a843e3806a7b07f7b161b28df1e490b027072db4849e7cf565222ff1102cdb4fd7006cbd204e8d573223257283883637d1b2715e07038f88d89906de41e9335900f08fa2fa3a40abc88e2b05af48a428f8c823675ae2a718945941dc9a10db319f0821623f14b1a4162cda9d2a14ba95050e3bc56877805c4478084de1ed78817d10289c5a2886ef484f343b8dc795fc95a065a3c5b0cd16485e11fd928eb1da392b6e6da8c8fd06aad8d105e71a127107d1690eebf47e8d63891a851302ddd35f3b088ff386e7970befebb5c88ce08d4e545913d679d6a175483980229bc244f409ce2e3ce6331fc123f5a4141075ac2dd903e528a42f1eb97fbb69f9c6f275d14f36c95ae87b07162b46c2d2cc4a23549bc5751c90c4b8a80f0d9c624079cfb0b8d1f88f6b5cd3779e2577441068443344bf0b2a31ce52e42ee8a55af6acb7cb6a181f5fc44fba60a42bb3d3858a69fb6330a11db79f728fb8ec5ea6aec2ce450d5db7aa4b6023a2ffcd40f123a8ce9a3e915a804c568347ba660a2797622e5a705b5d7bdc1e62859e446c3bac1f6f8668cf43ca6ce2ab6c6e2f7872e3e9310f3faaf32ed30c6acac0ff91e1071f33ec5e89de618c9cb6124f9742468e0839a91e0767b0270e68f6ffed9d5eb163c2443495d2ed687575f1baa6faaf92bcc724bd0d70542aea8a9f13295b7714d14b9371be46ade3b1c9f46a4734df723bf6920bd64c2172c12c2fb13c698183b6eee1d4d3bd34c8ec8e51f86c25d0b1754c1293710f999f31405c6d84b66f282b9b63f264b45890a0f83c23812b6b5b09eb95c41aae3d6603255f2c0ccf61edeb536e2663b96ae5005d445ea5a589ad6c01e99cc5570cc503c40702ee03a819dca667decfbce89b12cfbf7208c0064acaa17b0fd5eeb37943c7f837be38baa4f60e6eb7070abf068b91bbfc1df7b5f5bf22c624bfa1d679a3e9996a8112a2b7bbcfce4ed3411319ebf9b317d50a8480c808be803bba0c03712fb1deeb7e6400a72d63cba2d140cebb9978995d033b6212099ed67fe8144d7a92ead359f4fdc89111c089709280e0ac7fbe5b67b894e4472014e1f15d692ae35c6459d1432ebfa12f07f7d64e38b6d420a8fcd74acda7540b6c39b93910f88a88320c6c6b29988f7af979acb9b414c1edd8bb0d7a2099124bd42c43fbba1519edf96c5113eafa6753eaed5ad46b65ddaa064b61d9eb52863262dd6eeb935477ebf9015bff46e6a13afb1139c99b87721e374c5f5ae9fa624bff4dee8428e9eecde2e3656bc84e78b9f4da9b8fa4a248cbf4fb7adad112158cbc0f4c3088dff1615e97fdcde6de678ba287b10f0ac2e99ea03230e3e432250ad0bed40b6735e7b76912997c7b08d1ba46a1206996273c30829b3df63b05810f7b6324073ba41059ebc9fc38e2461e7f6bbaa8f60609f8b8a903fc698fe679a6fe1824aa1ed0ac20e63a9f189841)]

def ch_16_2 : List (List ℕ × ℕ) := [([85, 170, 1297, 1314, 20995, 4364, 4618, 6184, 6164, 4613, 4394, 4400, 4373, 4355, 2696, 6668, 2628, 8453, 8458, 8716, 8773, 9475, 8842, 8707, 16961, 17026, 20497, 22576, 17411, 23040, 17489, 17570, 19136, 20514, 9281, 41228, 34096, 34984, 9346, 34900, 8896, 18592, 42176, 18512, 17600, 34864], 0x1c6f33a848a8b12d78df82406e3af664842bf760d71430e35a9b7547ff52d3f4fcedd160b754f17248d56c0593be49147899ae844f0a28417c2f2fca6790bcbdba6fb0a66e5ac88fa68902a45c8f6aae3b2b3052cd0c93838209d6b2ae16cf896e5bf039f6450f783214885d07e8ab096feb094e451095012634de21de90314960a1dd96619566bf606d268708fc008556f43fc456a8177fa6c3b4dc340cfe33ae3a766dff589eb1ae3587d1aa05bb1595054193df6e8af1f719f6410ea3c99ce00886c9c94ebe04433e3218c005b313863f9b57823a0683063d9f181743e7d1a58a5d939bbdb2cac65866b40225fd8babf4b53e3047c414576641d738e4c284a19701eed5171fbeda87d6262c31b57f1868a345f4e0c7b318e79a7e7d31039f630611b35286c99208cca3ff2307675cf2032af1ea0916a4993e8cb1dbaa997b070a1024f7f3d24e739fd00537a21e061bc7a37ba9dbd0a3e77eebf92e0294828fa11f5ab826ed12d647fee2244edf0668fa485567824708af3c4685f2a985f44e40cec05f9e04bda98b9394eb3fd187aee7061e4bce9aadeb33f0163ee3e15bf366521c96ad8f013c260d25e426f0a3c82aee2f05855f32e2940cdfb729d8ee5dc196ab512c949b09601fde2dcda52ee119eda8b7fdb0c5e5278356a973e07cdc733382779c1ae372485b981a6bcd8d867fa1b118cb79364c3887a5444c3d492b7e36dafa3039742714b99b1cd90f8230c09bc5f93346cf1aebdbeaf38a51b522a1b921a08cb9f5a30b774d5b47d61b70a83e901e8257a32b1cab00f5b1c96a6bd37c81a31ae517d7d01b08bb569edec3f78b2327397e1997a8d44c059409185d63baf017ae3b3daf884ef9e2dc8e1d3069e498499c65b4daf4f05d5e59e61fdafcd1becaa1435e33d5886d20387194620bb39b238aac6cd2ed22e5ea047815c0f6ffa99959f72de13a05afd6646bd9c8b03465235e1c7de2339b6b1949642ba7d2c248346aa1252946c214abfd2c74ba395af2a40747a6e11482adb653a8b4a46eaa672fbebb97d6417ad93a4759a2de4a27ae7617b7a2e34dbe64903acb2fb2cf7b195c791045308146dd5d371ec61a7da3df22c56eec80cb15ce48dd4bf986da478e21fddd287b378cb1ac676a86de7e5292bf14ee09fb416fd753dfc0d607dfb15f8814f7eed2a76aee80116b303cccd552b4fcac92d374512c40349e718c35c8669d54daa6fb1a3b41b83e7ad98dbeec58f044df4420b08d225a1), ([], 0xc967942bde6e2ef55f1284c2d3ec8c4dd42936f6f87f82e753e1931d2c1141d6009e28c9988c6cc1903050af30fc9b1fbe2c0f4ac5af510094002ba95e4d7d5b9825fabbaf7d816db8b2c3d7545ba378bf650f7fc781cdc8c13fe073e7c72a88e539225b93e43f855d5702ef7fb65a8b58efe1222a8c37978255354a34204e62ac8f848c88ff4420b08d20881)]

theorem s1 (a c : ℕ) (h : exts Tb 1 L2 L1 c1 a c = true) : Rng (Done Tb 1 L2) L1 a (a + c) := exts_done h

theorem s2 (a c : ℕ) (h : exts Tb 2 L3 L2 c2 a c = true) : Rng (Done Tb 2 L3) L2 a (a + c) := exts_done h

theorem s3 (a c : ℕ) (h : exts Tb 3 L4 L3 c3 a c = true) : Rng (Done Tb 3 L4) L3 a (a + c) := exts_done h

theorem s4 (a c : ℕ) (h : exts Tb 4 L5 L4 c4 a c = true) : Rng (Done Tb 4 L5) L4 a (a + c) := exts_done h

theorem s5 (a c : ℕ) (h : exts Tb 5 L6 L5 c5 a c = true) : Rng (Done Tb 5 L6) L5 a (a + c) := exts_done h

theorem s6 (a c : ℕ) (h : exts Tb 6 L7 L6 c6 a c = true) : Rng (Done Tb 6 L7) L6 a (a + c) := exts_done h

theorem s7 (a c : ℕ) (h : exts Tb 7 L8 L7 c7 a c = true) : Rng (Done Tb 7 L8) L7 a (a + c) := exts_done h

theorem s8 (a c : ℕ) (h : exts Tb 8 L9 L8 c8 a c = true) : Rng (Done Tb 8 L9) L8 a (a + c) := exts_done h

theorem s9 (a c : ℕ) (h : exts Tb 9 L10 L9 c9 a c = true) : Rng (Done Tb 9 L10) L9 a (a + c) := exts_done h

theorem s10 (a c : ℕ) (h : exts Tb 10 L11 L10 c10 a c = true) : Rng (Done Tb 10 L11) L10 a (a + c) := exts_done h

theorem s11 (a c : ℕ) (h : exts Tb 11 L12 L11 c11 a c = true) : Rng (Done Tb 11 L12) L11 a (a + c) := exts_done h

theorem s12 (a c : ℕ) (h : exts Tb 12 L13 L12 c12 a c = true) : Rng (Done Tb 12 L13) L12 a (a + c) := exts_done h

theorem s13 (a c : ℕ) (h : exts Tb 13 L14 L13 c13 a c = true) : Rng (Done Tb 13 L14) L13 a (a + c) := exts_done h

theorem s14 (a c : ℕ) (h : exts Tb 14 L15 L14 c14 a c = true) : Rng (Done Tb 14 L15) L14 a (a + c) := exts_done h

theorem s15 (a c : ℕ) (h : exts Tb 15 L16 L15 c15 a c = true) : Rng (Done Tb 15 L16) L15 a (a + c) := exts_done h

theorem s16 (a c : ℕ) (h : exts Tb 16 L17 L16 c16 a c = true) : Rng (Done Tb 16 L17) L16 a (a + c) := exts_done h

theorem s17 (a c : ℕ) (h : exts Tb 17 L18 L17 c17 a c = true) : Rng (Done Tb 17 L18) L17 a (a + c) := exts_done h

theorem t15 (a c : ℕ) (h : segR Tb 15 5 L15 g15 a c = true) : Rng (NoCfg 15 5) L15 a (a + c) := segR_sound (by norm_num) (by norm_num) h

theorem t16 (a c : ℕ) (h : segR Tb 16 4 L16 g16 a c = true) : Rng (NoCfg 16 4) L16 a (a + c) := segR_sound (by norm_num) (by norm_num) h

theorem t17 (a c : ℕ) (h : segR Tb 17 3 L17 g17 a c = true) : Rng (NoCfg 17 3) L17 a (a + c) := segR_sound (by norm_num) (by norm_num) h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chain_15_28 : Rng (NoCfg 15 5) L15 28 29 :=
  rng_one rfl (chain_done (segN_step (Tb := Tb) (m := 15) (d := 5) (G0 := L15.getD 28 0) (N := 0x193c5f41f24e4659617480f4d0fdf3844f1a56acb41b8342af2d10437d04bc527f3f30682b3f19cd1c6db1df4ab166dcb7f06056887402add23e59ff84de942fc3daa9e0cc4d483eabbca31fb953838c6e6926af4a46236857c0c7e263cb297a8a5e607744218c0cab83495e37c4d1a9d7cb0bc684b2ffb1807e49971b03380e04602628a5fdf22d6f77604ceab0817a6e278c390c88af4695270dffb93ab4c755c6165ede940e1bd593970fd8a2081a91ba36b872c0acc495b20cf54ea129609bb3610f8aa43d2c7202649612c9aec8d390757a81da4571b908ab274f1011fe0f4f670125fff2bbb151c030ae875992b73ec3e161716e532d51300dfe559b4ff15eb9ee277c8382002be88510915d305fb1da7fc87248200c0ab48293a4f6085aa76ddc26093020a8a075f04f6242108110884cc097d421a385fe8a5332d9e504ef477abad12e437a563219443a96b79c3241a628a9950207d4e1e16a03b0428fd0d1c6b54d498bae6f0a1aeccca443a94500db13e850492f7ae2eb020f3f83fa41c1cf0331ee7e894d1192dd878615582f5ec9d13fdc176ec5f58f01d87c463ac12f1b42eaeb55958220a0c3e3b85ae6d1ecc55f4f5ed5177862ba0dacf45d3f198681b9db154b80c1333819e292425b22e9fa00e1f651cdead232a7a058a00c783d5a6dc1a641f889cc55b3becc0adc342f53b79d4188950abbb7f9ee2949234c2fe0f4e362463dc3584e6bdda27b92c2c36954a9e8a4432ac681c3ef5fd2832ddb9cb7c951633584313bf7d91eea7a8cd3fa2fd2a8c7b73df6237617dc2f14aca7930b08ee05d7608fe994b139d41f350a30e4fa92f61a17be5bac3895864cc6fcd26cff399333886763279769364e43c8a17d4270b501e4db85a94ffc3f18cedceb9dcea7bfde890d102ff1537498374e438768afd328527d34dde4597ab1f71b09d5594920e3b49204b04b6217feb557d17a3aa220eed01522331a47b4a654264547c5f407e6c7fc24209900bf0521cee01e40263bddd8fbce1cb75333b88045a056b8cfabac462272c887c34d1d8fe648acad3d3ab0a096ea1cc5320fee5cc46981c5f73d22cabe762d87bf7c1a1e4ae6d3c6d937f23ac66fc60a791fd01197b99c52ce8fb24c1fc122aa10ba2fdbce82191060534a9d417828861037d4c743e2ed3a74751ba096ed0102638bcc071d184df82c933cdd42bd77ce4aa0dac9ec89b5652037bb94b7a6ae04db2d67ae314d777ec58718c9c4dead92ae87ba532a325ae117162a7832c388f573047bfbd8773b756428c7ba5a9ec5103fdde3092df610f5501587ec77ada556fb8117efe3a790981afe7a0d4deb8f2d0009c069517cc6f39d8d3b520b7315f32a0a1727ec7eb37e3845e96671b5467a0023fca4236ac094f2fcbf4368dcd47f32ea8e95aa290a18fb7fc6ba1ed3da763df44ffa481730d59823dbd9a1bdc7368aaf7278abcdfd1d3836ddbfff8fd91ad068667a3c24e742b79c878d343e9502cb184329c983a81ba6d75036f8dbe71891c7bc51904eb6f6d9c3217b7b6a9963fb5ac9688cf3ee40a90b0cad3a01556d49f28593e0d296c787441b34eb307210d42f7fab1c766550d23f16cd213d104190853c3fdf1ec2eb8c27b03bb68c4feb1c9b6d2c3c6de206ebb02fcc9606bce819f182ee18482f75da46564efb854db6f08ddf644b65023986b0e3a013e6227f31d33e50970f95ff72e645aa25b0d93423b29a0531958fcb512e91470c92c3d9bf32645852c3fa9158bcff232f8742e785c2881e127f856b8b71ca20a5d4365b243dc22453a399ee83c0a86cf3fa5fd87e7fdbec6ad802f3f7f1e51f8dcb7bdb414276ab4647f9cde426779d2509228e27957c265cfdc8d26878793a38c41fafb6356e11fba25c73aa93cfe97851b73786184d6d9e3f4b161bed834d419a728dfd79fc43785b22e2b28eeca0df2cf21afc6aae431b7d54828fb1750a8da9676a0e110d74c78a5d940f5409f5f05771fc153e8f7a1b6f6b7e59dcb62a8ccd3cf9853e845f013aa85b7ed895f7bdf7fe004858aca7ec3ca1686f864163232514994ead1af1ee16ecef8abd5a17fecc128da476b2726495c93a40ca0d55a25ac4ba73b53be66e8c84c9bf376328027d0b29ddc4ddb5128ea6a07aeda1d6a6eccf8c73ad9bc6601efe26cf1bab1a7ead6d85748bbbbf89c1f6113f80adb20905eb5ba67e701095da9300a54d9f816daecb5179e5aa416ce26cd6f49800f0a70facd2732fad67c16b0b19ec0ccd039dd57e8e76efa2e14b91ec3f016b807cac6ccfb1849eda5d10f3338bd3fd5c0cd79f8d286b3ab1d5a6c16a5b47aca36be22bf76f3cc79b1a6ba64ab8a45591500f84342ad9fcdc1c2d6e77fcc4a7efbb755be2387e287ba5653acc4e5ebf4706a7a402cc8357b4ea5fd9761932fdce8620107335bbfbae7e6284569a3f3cacd5aedd82db1833ff92da0937b67436fa38998e5c7e04404be8e0b6fb3dea7ea1bd17b26f4a470f89922a09b5ea1b9151f2e533f42f284ded7b16f99cfcb2f541f4326ac50bf41060f8f14cd95881ae6d4d3ce7cfbc5c931c464947032f072b15771418188823fbcf3d249240ccc2f0bf9ce6d72f7329ff88392eece125ca173b6a00376584c9937a4d30ffb963b31d3c8b35f5598a95be687a7151380f297f19d5cd8814414e956068cebd63a96f1771f95a81935cfd5b4fcd52d0dce261e3a57f2c89b5e57e67a62e33f306a3891da7eb0de8d5cc0e9585b08e6bcf1217ddc5c1d13a7ea204e5bfa28248a8e9a35ed80ebcde3e53872f6cbe819b0a96df1a2a1bcd05deb3be37e2ec21a2d1c2c83f80f349d211744c53455b9ccf530ca380d60f571f6560c02adff8bfc7b752fa9feaa3321ac31b86a392a7677303c56adbd1c626486738525516b76926f47b3bf9fd02480f819708c6bff82a913c602f9a87a03a71a957ba3534234c776b1a0296081e77c730fd6c38dbb75afea5cfb0c15df01e91f842e144fa620d43b504d3cf7d4523345e44475d53c7835a0110d6952bf25b8bb3007968540a680a2a76e3a42d9bc9d7f4da606b6959900319f2f621da84a2df8a8f9cac199d15c69b75e0048ed18e648e4b343b9cbeded4d7b61f0c2776167013852ab3c6d9cfd3568cb8fbb2ef7fef415abc7176a8c198ba455a268c66dc2ff4007f1277ca802d2ffaa6731775aff36a4268ef83fc652276130290b141d3e3dfa3739f429f16781f32a82c472a0e47428a72536324aadfdc872b886fa4f01edc2675227d5ec7d6475e9c1320be6c7b5d58677b86756457e2793b4922785452166d9a30737c4786e0f761161587f769d9053f453f916e2c7236424d5c4562efb6dc62a73a6bbae3d573d9c6361b47f3a6e95e757d663547544e9c549e4eb105531853289607b506ed9cd9d29a5be32e9a8602dccf244646f1a32d787f1c3f78241a346a96bf92568459024b88fd9ca27cebd563ab855914aab08c53151c20c3bbe9354556d35e6e3095ac6184775880deed0f1c1d304cb96243738bd6a6a885c2068589b1959c25d4321aef82e7ebc2353c421909c01717913f6670e779d544cfe339af63a99ab2ea82bb245e4e0c8592de27f6b5e6e10bfd936cccc9764b1ae7d2eed98a868f4c6da4a493f8d75c32cb47361a781cca2076853c43bcfcd7774d0144480f1efd82828d12d33e80d0ef5fd42c1ec6bea49f7b12c21af71a2e104fecc04b4c4708e7c09f68edde36c9cb481de7516be6a7499e78fa9efad103e1c6ccef8d352883a2d895f06ea10c7af41ed0c3163556fcfe92483a841fbef8246db8b26eddd56631be31f7ae3696a86219e67ddf2895b8ee2cb53a843311ad689c2568e1bded1f18ac6f6f362b2decec1e3a3a5079ece8427ec732a1c11ae550e0598cc6136650e82b56a83c9b3231e8caaeb675aa9eb63a441fa7fa2320846e5c6b6d85987ab2a32c8c52a3193d984ae73d1f8010b74d5461ce509c246f8179b69bf57c8734d9d592b672dab016cdd6d89079a92509bca26fa8b540983ffe9bff5ce6bfc11d637627e0cfd9e2541186ddba11737e69ca666f0b970f87bdbeea3fa73daf0a1859c3f4f02984e518c63a967b9cc944f1acb5f6c513012f504c7951f76698561c2753540969970ea6f1e5184006fb3a8de7e9a738e504439d3cba270cf28b168a2858972757433b905281010cf2f242ffb2bc85ed5d8418405871a13bc812a4b79d9c171fa5938943d6edc644b30f2e49fb8fd96310aace6fbd2b48d7942a11c4f38dc1f63301a3b6cc64245dc54d44ba23d32eaa17305a19dd7a1a1bb7ca5a433c698090d069395059ceb8f5a1e596082461aa12b9e7e9ec64ecbe10ae1a99c7f7bfbc283f2f0cdf77374705a28967656153b7e2f8d1d6f02e34b3f903d9f19b86b933f11f9df48196ac25d22a463878c4891090ca234880ef006e3f0a93b5b55b7a6a03f827d90572dbb4b925f0ebfd5f418feeaafcfd10f99dc498f5940162b738262f83e8bbc46eda4ca9de5c0b7902ba5289a427dcd65f5245284d23f60e85f3d125df8feccf90abd50599682ad8c5e36ae3083e4a5fd138018a8051094e971dac6ce548c7666ce038c32b257a6a202ba042ce2b68831b9020dde61e3fcf66f1c710f2128a1f0a745893d132f3b34b302556f0e22e000ae37b2408d650ac40bc184c4e84192d50d8dfdadbec580185b716ab375f67411dbc3fb7230f2552e0b5a575b386a025ac14c44bc6a40185867b2f74cfcc3b40b4c730e1d8feb5b340c4db55802fe0aa1520243ec2a30dcc92ce13ccbefd824395b920c5c5657c50d133f1eb30d21221abbb9bf974b5a0a2b072eee23c9935cc8eca4436ff3dec80cfe59a62492e715c4925a27d0d8d7d3ac87156a1902e085e9b91aa4474dfcc7b4a72fdef0cc12895adc8912117c181310567a746e93e2fbbefd8980f52c99d7ee7e7a97793dcb4c4eaa79f77cad16b6cfe93545f1911ee21e8aafae894ab19e03f314b9bd344c16af90175e3c175c3a84d42321f2206c3868d562bf180c5d359a6657676e5c9004aedf14fde4cbfa7d6e0893886edd3c551357c0bd4f3a87c07b50db01046d4a5427b32768c8e5c6fdecb79e26731c87a787d4c4eb592d4d0f1ad93908d91cdd7c33b02ffb9d378311438aadf70f8584f245772683e7548eb1ccc7e44df5210be3327c6c9a10b79c64293e3082b673276a6d38f37653ebb4fc8b031d34f00d087aba71b9821fa2edb46a427b4226b42c7e70683bcef3b2ed0cba28f69c8b6cc67450f55b4880354bd8b77f671e0f585583db7d29180203ccc2ac9fb8e8e33c8e63f8b80e63a9f18b3c1) (ex := []) (ks := [1109, 1361, 341, 8277, 8469, 1301, 9541, 9301, 9297, 9493, 9477, 8517, 8533, 9553]) (by norm_num) (by norm_num) (by decide +kernel)
    (segN_step (Tb := Tb) (m := 15) (d := 5) (G0 := L15.getD 28 0) (N := 0x2677e4aa7ca45fa5e2eb0c84e6f86061e91b64d51312e731e0183b8939f4bb46df744355f65e301f33153bd0fe50d842c1f5c3b4af22264402c20122eda6272b2911261971dcf543401218f6168b5aabd5cce068c3a5b2eef52f7b3d25935e881de39fe4eea5375d93c3ab4c62d6a3b058bd64cf71160a5d3f2ffcbcaeca799af966f65a853947f340a84309f73617210335256d61526cbd60b484795d3a82a02f6b44f0734666ac4c283b6fb2549cf386cd4e6105165959b139701abdb94f05911eb7dff9ab8f73fee2c85bae92e80587e8bbbb06d297ab403be011d27914a71dbdab7a042c54433d746d64f40988d8eeaae3dcdc0c60f1dfce5c647e03e6dbbedc1f66edac031a2e07d3e99c15e17e7d12c1fc95ce8a6d4a0bce39f82b710779ec7f7a02f308c2e38a7f69150ea1474e83ebd05bb8e904488b6a48679a5c22c9fdbfc77ee9ce01dae97792220de6665d80c3ba1b9617a4d09cafbeec6c89c2dffb8f2571f8eced4982365058fe626782f4b076c6751e66fca6ddce933bf813e93cf37229eef61e276a714e4b642e5cb7caffd739bcc66157b011a4de89219ebcfff5f085615d7800e69bd1978a497eff27af8b29b75cb8e26875e58dbf0b6efdca35466bf9c3d29ca1a6b4331da86480db63228a5487170ef0ee39ad11b29caa1ee06142b4ca9d4e369df0ac6e53f95fdf1fb90117ae299db98f2d8df076d408ea119a956f4fbb3450e634097a3b7433750a2abc30ad4c7e75cfc8b06e06b51b251796ccbcc715ae7173db35ee8d3421597f7e58feab0f63efe01483843d7ec5ba732e11df469bd8c270ea95f3fd8c81952e9ef83b7b7432c17a15597db9898c443bf7d1c02140945f34612ed524ba87822ca57f63a0735a8632f3df06164841a50c6b4b7cddadbefeccd0cb66724aacca10fb1610ecc4a6a2fd1f760128f5a8b402e567b6c95e15cfd8c6cfd09c5e06f455c3951d82a00c42170ae95bc4790982e97976642d0e2a64e24f367ee64e044689725eb5567656babeb87ab352a182d2dc7ddaeaf07943ce23a1e105b694b7aeca3a47d9b5d961d34e691e66a75701e4b66ea15894906f23e3cf19bd10f36c32ccd503e13d40d0babe43448e79020818fe2a58f4bd738ed6e75dab8c6bec41a3dec71be407cef58b5efb13172659e2a84964bd0ecd84f9b4be8332e6be4282ed2bf5751a26ecb2021c43a297e1512ff442b1f171722f937b4a5f78cb8fd14f7050237e0b7ff2a5f71e2413449ce7e9c3027bdd73454a9113d6302491d74059bfe6d4f0728a161e2a81100ca002009141ec7903675ea3d6cba3aab18eb12225783f14476973cc3d2de36a7e9d536eff4fb76e5e4ffed831ba6538c2c81511c50a7a269a666a2f227744351ca87d2ad4b2ba8a6254b4f67ad623e2786ae01a49a8af0b4654a792965e2441586e260c512727369d58b4ee00c5644936cd7f8b9081bd0a90ef46b28283827a61329bb39fa46df0f7ba1a444098d336723ed1942a568b11d25e3824fe00983c2837b1c75c4fafdfb8620093836eb78095c747e9b4f4513faa8db2d887dd48bb1470c50f75c58ca753ae85bcf707499a39ba4cbb3194f785353f65db2ada7f887932bd243459f8549be948b0a34b33722733a82f5b29cafa5d8a40dccfb94c0116042a2f56663d4b74a92db73103870f2db347f938b523c79e1b18eeff46b5a686b8dda4a3824924c612f5b2262c05029efd9da483567839ee61d1f7dc1bdf238015fb90b1936b205d6215b8f6a3293b0b539bc0d8276b7ea531afa9b1792caf64022a7efc3ea367dde96724dedb9894e41afc866b6aa919b8fb1ae95f8e5c1ba860c8cf12f481d5c1d32384f62368cfaea0aa48d5037f1c4b3ce29cf9ba3244ff93ae7e1faf11439d7d43cdf5dc2441cb1f103d803271efdf043de50fef36d12c79336144d25821e97676dc095fe4aff09849a980a356e1050657e13e6e56f2842297cc8fd400906f8a2ccf1dab94f11098a933948da92803c5c60da9f2b8052c31ff9e0852d6edea633002c5f26f4bcd149509308121dbe7abf61d4ff7820fb4ebb64e0021ff381933e83add224564250f02eed57df877feb5f999db2a6c76970f646352535f8e89b52b4db09b2b040e84bce8f7d6ef06e142b41f5ec91b3f01c3b0c27301eedb4faffa99329f8e857cab3e01f98caeada77add7f2cccd89560b26b1bdd57e1526a78490b35cf30f18fb9777224b4dd98464d965718b045813a2be1bae9ae0ea486bacd2c21398fc46becf6a3eed8a57adda694b7f760a161f3cc89fc276f11b67b47c0728899c9c424ce653ee1c22a3957c4cdec0f0053bdbd650b8c37812eb5fe4b3c2eca9088ced6eedd31a96f62bd560980ac781a52bd605725f6fc61da41baf9b3ce80f0760c78404961a7a041fe0bb7dee5d023b5ec9cf6386deb4b81d9f20f54788e3b5d584ebba703bf952780c4aa9e7aef008036e801f6d1c242dcc8f0dbbf7f723d8ebef9b15280cb11732646e4f46a82d2b7dad21dacb5f66e4c87cd85d2c5a257f0356aa86bd2879ab032ad522e7358d8bb1dcd8cf383c49faf922ba06085f6aaa5b374b48c98a40b6bd9a634653aebd8bc667aaecc3a655ec6b99aeb1d149ba72db8e902d9bd0ec7bbd07e691f665e64d8bf5c4200b58ba48340cdaf32eb1cb087dba8811b94bec52dc104bac5eae5304266e679076f87146df755f0fde9a7234f67970255d92850d74aab64c57333169b20383f9806372f7337c71c3ab4024eed0b7235726816fc3f80c02be953930a1620d0e982f778eddffaee937730c36c3173def5d39a50dd54d0cfddeac9da892da32ccc70be75fb782fb12942007373d4e7cc5efd8f2e983eadf1109da3c4c89234793de1bcb32c82e5b7a12745d715a60ab9993ab58e30588b6a7665dc5cf8b500025367ac966856a0a17f07832bb742d416e995554bf95dba356a0a64f7dd9aa4a1e09dd652f267e772c30e6df2ba793da0f5460d811ac228cd5498ea4f31efdcded34c45ebf97447a7aa9b3fdaf07c400349fcdb56180ff651c14e3fe43b77bd68abef0a0a4bd410b0a3324a90ad6d093db26d15ed13d61eb83f77f2440a6223810c97fc5c17a656508d45bb5c54a1d528c00c529a5af1126c545b3d557d64f32bc334bda833ec17850099baaef8a694ee01de2a7707a30a5d2b502a1350f075686b663a4390fa7f96552aea23f49a6756b0f0ca983aff1f432cd68604bfbc98c82b3e50f9010a2a1ea1cb3cb296c6ab97dbf7df90f0c20914d88e6dd13973d41d0722697204f5c5961ef16e9e897efa4013496462bb0d4ec4dfd556114a8b5fc515cfd9e956aa839f629d06c5ee4dca5d94fe3a6d5e6e2061800ffefe05772d44fe66b5161a176c0b87f41632733b46e033877f415c627caa3fb143e19a31779cc3f59a057ced197fbf713f2af09be4caf44e5039260368f47d4301940ef8e0b28f7d9c57a8dc202259c52c780f1761f19a0ae69ca3cb2f24c3e9b39ba8ebd25b5c2dd343c2c2db3ea829c2ae84bb4dbe081ebca9051383fa287efc51b90abc878529197320a7cd2a17cc503c18186e55d8b72c21384daa4dffcc504d5c8c503b452cdee22e5265a2a1f4ef1b075ac74c2f8c3ae9de5258d58ef26f8647387dbcafc0b2abfd201f9082d3aa015118ca5cfa1f47678e4d167aaed10228f47303cd5e7bab5a4c307d0c206738dbd66aa29e01a6db1e9e5eae555531c6d7741d84524c6c894cb0612dfbacdebd15abdabaec3c9ea277a61be1115c6ed50e43306bbd1ebc43e0af95ff599d9a3d97ac2e89f6b343a67a0c4ece9afc4d1019e3eeeb4a05f0d1dd70a0e3840b02afb1e1edceb193af1c398030475228de562dcf3564066f434dd100311833214ff22e6fcbcdf95b0e81dac05e9176bce7af7eb2326cefc7ce063a0c95cb1f072b86d8b40b544aa3f71df09342699a57b95620333d7d5ee79392d4435c59d143422248b04c3042168ba14e9b3fa0a01e591a38de38b019d86c3e1c42c3fccc84726411fce3d5509c9501e622c5102c286fa4646403ddf11af8dd399fd9f239ca816be3b542dd41f3811c996a9cf116712c993cd723461ad82f4256d98323e25d535131e4f6f8cf20358182c7cd7e8a684ea170df243920fd5edc053511f25859b4a904c9d8a1f064aead9f4e34747cc2ff264458b4408f7cd43b4f7d1a9381bc387912021f996ff1bc089818da1c6025b8d92ae2cab264b8bfb947cd4aada059a22499f0945c8740a9305fb83c59bfea82c411428e8ec3dca3141ed86f533e30d476b1ece453422bc10424aa456d6b3d9dda35d21bd5d87e1302db3c56b4f1829203605204d2309fbdc4eb4a85497db28bc400cde887c19e04fb6a3f47d66092bc0cc2372a23bca9bb998b53bb5b4de1d41e4649f1d811936eee1b78f9fd7b67dd3f51019fd47a93466affcd58ec1bcf82bce68918392d69c95afcde3c302c014db97956d8df23cd48b70d27cd4fd2914ca0daff645d41265af35d7933f19fe509c8c52f98b4bbfe8a9a85facfe0173179453059648401f636332f7d843a068d197ee8dc2a76e9cb7155e2c980e95cfcd43a79dbcef3b2ed0cba28f69c8b6cc67450f55b4880354bd8b77f671e0f585583db7d29180203ccc2ac9fb8e8e33c8e63f8b80e63a9f18af21) (ex := [1109, 1361, 341, 8277, 8469, 1301, 9541, 9301, 9297, 9493, 9477, 8517, 8533, 9553]) (ks := [9489, 9537, 9285, 9281, 8453, 4355, 1297]) (by norm_num) (by norm_num) (by decide +kernel)
    (segN_step (Tb := Tb) (m := 15) (d := 5) (G0 := L15.getD 28 0) (N := 0x5f6b730f62f33c810a5834d5b241d984608cf86293ca2cd9ab7710763b70adfe5a4cd467c0090e16af38d1d62d47d5e7212e79125c30f24fc82ff08bc412f6fef2e38c4b97bbe967a79fb3f696c8ad038ac9ce7e34853b4ed2faad24b3d2cf64933813cb2f43f06c990f392ef988e02d25e84857d25b890840772ca28718ec42602e4e361b453dd5134be9177ff3a663492fbe8c12e4ffe38d58cde104c4184b92a1abc8c18d1bb709de4fd340cb726044e4ce6677ea0b9349393b2f0e54bc3b86af7d03feb2a78fa09f4e637f5ecab5759df2eec88f1662c7fdffa93417ada786887edad7ceb3508f5171a4973dd0822c65530b7e0863f4f7cf0d552364c12faef2a8bafb7c786985bd0b5db155fc89b3bc977af30e2177353088b12b71ddb1a7a79b5a22928f0da468ed8b9d6d24c0b70baac2553f09c560668d20b1cca3b0cc8d7cde0be6f3a487209e04c61fd80f07fb8524b67f51790c376678e274420baff264b888300d202df3f372451e6d9255a717609f35a7e463f00def9f60c83c6a6543d91a3158575c8e70fd537a693c42dc80168f105dabbec36e945fa78171aed869927ebfda4f7175cccf042f073b1e58ca282f7aa14019ea5308ff128f935f1b4dfc79140dec469565e4dab2463023b6567c8f1ede91ac376ff0079cd0da7fc05ab2518c4c5376994f34afc050a308d9913185b880a7f8dff72b88b7920be3978c9d7e4e99e23a9fd39383b9e909106358d8813191753e285e13c531d9e5324a93b9acb8e74b4bd3e365e019ce37a4068faa2ac710d091341319113606868fd319947cfea044c06cfc22491b21ab4bd80400bf5c66f068221881d94423a4b99c539b61a3cdd848d1ee72d578d6aedd0a002181b4dab09f4a5192b5bde9864c5ebdab0ca0f7b8402b12f31d904fdfeb9745823b3cb1e3d89bf3d5335d0c27e790848e85688cd1ab3344505e193f5d8796414ee7e85e32c71a42c9d45bf637f1b63c7da25795203e28febb4005c79d09ea33a4f747c24f7559af496ce042683d930768c6d47138987115477966d940914b629c251ef740f63ff52f8343a3579664bd384dbbe3ba0bb29dba67541314aca86513fb148a8bf225106d932f9b7bb9237c1afbef3a326c3a3824420dca02e9d5e052d4f10986be0ef6588c02d3bf3e3c6264152b5a523de8d77a36f99be7178b7eb819ec460b9b777b2dcc8e646c663be5cffddc61bb55bf2b7d13222831ea53f1b88c639e39c389ea2b3c1c1d8abf901e8a4dea775f85a56f0cdfc3fde8ee7a70c57f309e41f324154b92dd3e890ac39621f4677b5f71c08c4c8207566516ab0d0d6047df5478294c83c2c75540a558f1a012894b559291db7e8f6365c9f1ebd7ba78fc52144f43c6acb39c24a2cd21a8d31b1f96df64541491da9e62d44112dda60ddc27b3e57238efdbea7d8de6e64ea1fbffe16eb163da0e428fefea305f947340bd89c547fa1f3c4866a65ed46ffae85279df875327884206f66807579aa76869b20d3e9a84bb40ee3bad50a9c5948b2f12cd9af8b53d52b7c0f430fa5d7cc5d2b7dfe1fa372d1053f2bce579bf1020e3eafd947afc539bb00da59ec60866106ab0a022705e847eff62f121083dd2b5cc2bab13cee60fedcce78fe9a5983e35e69e70e69454e96dde6342c470f30dfa068907d25dc7ebe93f6606f74ae17a5a210ed28d57f69fae798c8c2c2dc9d035353faf61ca20ab43e986f04d41486f2021c47e3e6e0cd645d63ca0a27b477ca9126083fcffcd66166a598b1e46a63a7034f89a578797a51e282b786a49863ac4b1811a42e647ab5337673f5e08490d24168aeb36db901fdb3fb8e886a1c5087dbee9e5f57d298268035fc8c7e2f90c72e947cbda8f022d9f8f16cb76b52d3ebac1df0ae55d7518d7d360c43cac7e9200205ef5bcf309bc33e869217043e6f7457eb8796702089ee46a5c4511f7cd69cdd692d2ccbb3cca51a525f3e75ed5e6463a0c3b2ead332c7ba21b079ed6e9116d582cd7b8a4e0254b1392fa1d2d2386b18dccbd88ac0a4454bdc3e2c8b4368e35ee5bdd42654f4b4ac47f3f9536b78e43edf40ca25627e4a26671d6bc66461bf6055ad8207dfaae3243381f1bf51f6a73645c7d932fb071da70c279b8c636ebf89c84eae6c68ca91eec866ff30d3ae1612b219035c9f4ca179d0ad8ba5308e5c051a027f20636ffbfc857684300d2089d1e7f472311365e0014abcb68d53bc35f4b8dc45002f53b4a7b4ec01d27e3f90681873eebe8bd60a786252b4a40227db4a74799160fc48c4d06a90fa27df5efcf098b2ed3c82c24a859dcaf89cdd2fdabb2d13ecdcfc1b6c3bd6302c196ddf31b07664f05ec895a6fba7c312cfcd8a3517e7ff4e7f0da82882e9e29014e5fd3203e4c6ba1c18b892722c0833802189c3f954b7e59b7b8d411f3473c67c6ce5a285b6264df6c12f5618ea072c12ca79026b01a1ba53b83fafe6fb1b27b0337302630ae382ef631001d2e65ab88b99a3c0fb41895e5b5ee59eebb5c1cf3f18f4e6a85906fcdbb8c3ab3999571b0a778d8395db44f15bdaa89568bab8fc24677c539d0141963bee53705253fcb198f849180686c1efff713b7b33553a752779777f2e44f0fb0700e096294d11d6302978fa38f8f621da41c8a832dbb4688cb36d471079ac2d30064cc1e9dc50488d25e4e409599f27e853a2dcf308ec09b4b91c5b1c587343db3fee010b2af2087a2628d4238be9143fc58737b509afc34a7834d36dbdab9547dc2e9ab7e65f26ed455ffbb1135b4975b715ab203797db4b5555ed3acf1cafcd658baf087d46420858c37a73751d3a6227eb7bb388ee9df2849fb0d4ed1cd01f96cdfdc1553360bcac6bf1d62e4b455490b7b68212b4587fcd82d168053e914e394a47ee0a6cd28eef36da1c6fbb9ddc89969c18a82811f1d5a5aee94dbd8cb1f21f94d48c3ec74a327b4b178b6ba754ffba442539b52fde43b5495f8c8ffc1c3ac8e3dbe175c6a09a42160b3ef9f81d266805171ee53c3c635c29a24162d851115872d6b86efb37be2aff0fcf35e963695b4c80a6cb805631ae37ead5a1da7bd4a8ab5e19da7c72771f0d57820f5e66325529e23127d6a513a63140d2df8b30e8daf4f65a23239b101ff81757d164d5f2681f3ef249cac07329caf8da75eeff026e71eddbdd6f252e0b8ac139c6eedcd13b6adf419be2bb4d560e37b2c2e3b7a6291ed238a3dcae2fed9c61c2c8d33471266582a8f85e18334f2afe6658980631e7e5c7c3ae245b1cc68249093b7d6ca56c16c3349f6c53fa533861f720530518406b948cd64c48a14f6dfb634e9e081a3df4b045cb09c3f64252ff8b2eec94f776b5ef71e8bf07788c57fbc7d1aa7827b9abf2af5c270ca72b7edec3e184f316d228dd55ba103ae3ab87f62964a97c8ab7bf7121aeff0ac39362c0119e1e3797721aa2d47557338f8761e938b2d62d0bfa7d410e95f5cfd8ac475636041b7857b3eac2c95b9dc42dafb1a93ce345ea20fb041dc561f61f69cc6b93bc69b4e2214248212b854f15905cc65af170bad23d37d4de37a410ca756a38b3a2c4f2b46bd3c0aee10cd24e2718ed6e6ff3b6ad8b2317834cc8c54abec15758acf19cc8d30ce27ac7bfc8386d61815ef1515e3930e695c8e010a9ff42469029b59882eabe50986da52f8f32fef15a55fd35d05600a01753a5f251f2c3d148b8434218ad1a457c3eb31b8df3b7a3ccb3ffe8ea4e0e1ca381a2db4471d23081912868dd5de4b4bfbba2b01628629a2cd522594a96688880b16289b659e65caa55d771d989bc40d7325d5c6ad1cff452bab87100e50ee5b4b7a65ec17162269f6a4c965dd03480877761e35db474b22d5fd1ac62f0aaf50c63ad50927efc45e627b99280e488d8f4ef10e68c9b6a04dfd199538453fdfbbf62c04f160fccd3816d08fe7bcaa7a0cc63bc4565687b96e649963b4eec2069f5f0625f8e0142965b6b3f9021bbe682f9e28d42103f987a19806986e5a5ead5a7e07329bec06fb5fd0d6cfa6f0780b15e1d80d187d5cde0191493431f0252b97a73854b1323d2409e1b5d8a7db8e3aa1deaac5a35274bda1711df8167989a38c300433861c820fc05342f488a2d5e3e07ea1998689b0b5023084d3bbcdcf820fa096bc19e0af395f2d765c1a93c59c236e3e8ed115c422747f9d3aa73d6882fa56b83ccc2ac9fb8e8e33c8e63f8b80e63a9f18a8c1) (ex := [1109, 1361, 341, 8277, 8469, 1301, 9541, 9301, 9297, 9493, 9477, 8517, 8533, 9553, 9489, 9537, 9285, 9281, 8453, 4355, 1297]) (ks := [1365, 4613, 85, 8707, 16961]) (by norm_num) (by norm_num) (by decide +kernel)
    (segN_step (Tb := Tb) (m := 15) (d := 5) (G0 := L15.getD 28 0) (N := 0x7d999124116c669e7e959a456f1ebb1346f05208e58015b31a5ee24e16298d1a4ef08e4c3870ab65261862f3af846e14ab275baf0e53d6635cebfa0573a91a6510b774e2c3858d8f989db6dcead85fecfd710e09f1f2458a767d1cbf6bef2535a47e5c3fc6baee4208ee1739973a917fbb35663e4d8d1c8c8179908a640782e45e463dadd158b7a56db23f013d5a453495d48f37e3be98a93a4c782bb94ef1970fb47954630c166ec7d516a19b300e7387e38554fe9d3c021d40b10fa547dc6e0962bd8707a1e7c7fcfda760bb644dd01d7ae4379b06a5a7b072f3036a68afc31133ea58ad27ab44069741aeaedc7a8e20eaffc673034da051017325563fb4473abc8ec5874eefc5ac468b8a9038e633bebbc83d2d55b8097b73aee2b5713b17ee5f4af14ebcfc02ad01ce13c38ad7a62bfef9bc6db45195c800eae2f97cc3d7c011e4d31bc0abfa7144c8ef6a65ffcab3267bb4ab3c0d5f42784f3a1715b7dda2e5ec0cbc28f621278dd5ad7e304d40bf0cc454eb5885231191c01caf373afb3e18aab6f92a4128489cd9ac0918183910f879304fbc3537314d688fbb0d6f9e90ad05aeab602942a6c68db3ac6b74b376e258df7f35e95d56a9ab06496e0ba6bf6d0aaae0ca29f21563a4c46fa11eedf68590524cd4f8bc30a8ff14e0b40d795784702dcd5043302e6e757e22d89acd6c7cf0554fa2cfba693831ce0f79031aaca98050a6b4f25bc5f7fee761a81fae00a769fc33dba6d1ef313e50f8346a658ff98fcda3a750b0119f7d1208d2d8cbf4a688e1d05e0cf1fe1d8898fabbc0dc4cfd7581ce9523099884043e7a5513d243c49c1172f7ac8b1b5f3fb1f9ac6dcdfa875127ba26c369c779f768decb6be84fb129163c81d8e3b3a63c1dd14d4e85af68241f318eaf0407b3598152efcd6d94a5a9fd206e7d39db3598f3f41a18a4f79ea7dab3117ab5eea232849120d9501d0d9e775f79b30327113038095f48bd3d9f24aa2d23fd6b253e62f34e2080719624d524e486c5cec0aa7528496173b8d5370219ccdf146caab65b93ce04294b69b83ed6ae9657efb9ba63123fcc4c503e8badfafc3250825ef84467a0d09605f0462f4684179cf4c704ef69af90806e39451cfdcdbd4fef8d008a634fb80024002d2abc2fdeb8a8be05ee2b016335cbd321b4eb5b265746eade6477a732ba23c692f0ba0f00e533f890574d6ea0e58bdfdeeaa2f8f9259e79ee7fe0f8225645a93e71e3eceddf11e850c50e0f14255a1032a9a38cf0c1a9efdfa93e06bf63c151da78aa70ab94d155c1dfda56c48144ffbb8caa205782d472e54186a0bc3870964d697ecf4ca0ff0e77514ec4b1b8159200dc8efba490e5cad4635ad94862ddb3ef771566aa1d71c50f56182e8735b7b643b2267ddcbb8bff9fc027a351451568896e8671005a403d6663698eb36df92de0932a253821339f07ff94ad68954b4e9be32b4244ca33f09ce356af335d85bed10cde12ec1338fa40283385ef939d94c9bf1d19c447da669668674aea9e8c93b51ce242562541b1aaf2d237706c82c3ea143bf6a5937315da5c0e94852c761260b62b09d7c886c1325015922a327f73019f2cbd65788c94c60cb4319d7697f9f32eed348fa8dcf331a32966a04214a27924d71ed52148e90ee4a083e6ad79644f23d71192ee71971f96fe87368299c524a32c9adc4604062d2477abccefd63423d078d0cfe1bb0809555229cfbc9589e812be6c3e1c76586322d6267f7ffcbf515001ced665571c7ae0290084bf5bfd6d725277a0af7ac7d829a31057af977c17385b99133745ddb01b68abdbd6536a72e6281f338bdf130ad07c9ca9f4db8da7d386b2900ccd1bd46a53b8dab7ea1c1525410a1670764921f087c30802cf898151cbefaa5d3318f2d8fdf2956c0284c63a0a22146e93ae7b5645e695223ad21b4121d716d4a79d124d8080736dfb073c6f00573260e3a81546fcee1ca45afea5501ad619f75de96e146f49619684b6c785d353f97a62091a9317f0c2dcd781501630b8858fefb0c47ded667f965714bddc736c1e7a6330c6646beb0f3b719ab1ad3c0b6161ecbd9e2eb7777b165a776c736ec31982d613451bba2f427d9f075935ff4063831f4d2539aa15f0ebf454baa79002d0f9e752b528ef399fc12ccb3168061a69c4c539021931766e69471682c0641ff9586faa1f33d08962f946a2c4e42fa8cd251d96ba59e8f215b9ee12106b080a00776f967b4763c88c37e00d5d87402166d20f94fb41bc4b4e800384346467f98136cd8772d87e60bb443df9481cd873946441710bbfb6d0d4798d0e9dc38647f831a4c0db26d9665c265f32d68f5a40d81d7609fa1a8d93955f5b6e4b0a8695d8ff6f21b46f19d63ba55fcd996c270962e3628dd203eebc8e8cb004c5e6afe153784a3297f4b559a83a47afb42ae8d47f795e280367da45d34b8940b07d612d9d2e1caede939cef90d1129a9ffac8c68bb4562c9fff385ec7d80a9f9df931a8ec02f32227dde53fae2f5e9b1a96e0ef82bfe538f0d3b85a8273582130c694520a19ab84a5c69bdf00ea28a4bef10841b0ed9ca79528ec1d41ae43996eec24fdb928f05118aa838241a6b5b4c523571b6131eb36963752d80ae2ffeb63372169440fb8abd0027f42e4d221057377d3761ae768b1e7a3e8ecd05becdff243ae656d45d89bfe071bdd3732c2430aa4bdef91b9fa140161f7c48832a372eeb5aea49b3c28152c54ca42789db63d2cc7e8c15be9285def097696402d845465d354130795927e77c9c63b504990552186ac3ab6bebe756b4fbe4a1d0f3aecf1f89c31638dd904a45e1d53dd3520abc7c49fb10cb206c3745eb8a44bd2fce19dbc8792df3925a23dedf5fccd1392714992b492277f30cabb77ac6e9fddaeae0c1510ae226f9e60c39fd2c3faff796877af05253cf75f498d35f03ea3fd152e83fbba65707cfca08f19e66842ed02b5d999793b3bc0ee5284677f72d675ff78f11888cee832a4175eabfacb140f20baab5a54877ce7339e1d96b9ab14ccd630a8cba96abe6dd0a9b1c1ea3ca2de96bef5a02d84322eb1afbd2e5defceec3c5c61b9da8ce460a8be749fa8597cd68faf7e465873fc5fd3787a9540b96cba4dec794acb1561fe3eed7d5c963083d1c9eaa911d1ea33bb7125633d508bc8565538128ba6ed9f932344f0c59a7e6f0dcd6818f6e1b10c356e495df720850ff103ed5a9578d6c24bb1de915759c8f0508c8a313227230c707ce40bfc8de13d6d5d22eb86a3cbb54e18f89f20cc624d998ca57811841633c40a108f553cb312c94fd15840a3e579344537fbc41f94b68ad42dc3fa8e42d14a44bf3cbb6c62e22f0805209a755a01da28c71b7e507696e61f7a3140548c966715f841aaf5a6e37635889ce7e8c4dd1f1df936dbdbe4497bb778faa3740668b51733fa17c8b7d2e252364921e5b01a55c593b57171d3f01c025c0faf5e2e1682e4b2cad07f0c17a53fefd3f07bf889adc683274b38815a2072e1e229a0cdde4adc0ec87befaa15533751ce876691fc948975024f5ab123e4a27c961d4237e3262278a49e83bbdf59aac019c4880802de223f8b80e63a9f189501) (ex := [1109, 1361, 341, 8277, 8469, 1301, 9541, 9301, 9297, 9493, 9477, 8517, 8533, 9553, 9489, 9537, 9285, 9281, 8453, 4355, 1297, 1365, 4613, 85, 8707, 16961]) (ks := [17411, 4373, 20497]) (by norm_num) (by norm_num) (by decide +kernel)
    (segN_step (Tb := Tb) (m := 15) (d := 5) (G0 := L15.getD 28 0) (N := 0x39381ec7bd7ffc25ad48c5dccefc06a00b8ec36f78a541ef83936a35b15bc025fd4e806a7d777afa518769f5647daa02899f9ca5321a8d4cc4e137392b5ed438bdf373f0faeb87586d2b31f3ba87eedebd51b50276decd74f163a3b341a922c7bd2fa5c40593f95f4627c46325fc832a9feca432a48ff42deda70ef3faed6408d350f36452b1b7a37e879b72092d1d12b2d4e0847ba879643d1f5e338d4732591ea6a2a702cb82cd9d1d6ea725949b168c163d922d02104804ae78859b6d733030b37d3d80c9e5fe4ea5999df3f080079960b7c08e68d3af444e9cd7e01672ac526256bc98c7ddb0b70ca0782b7997b2e0bceced6663af4f28c4d424be089f4c494ef7f5e2f1b89dc7480f1b0391427756358a3144794f05991667d7c87e4bdaaaf6e9536f8bd9c0c60ede9fd25951568f2ab4e15eb19d71e8b34986a1e303aee6065cdc4cccf7f311a15a6a42bc8e00a089bc8c5d7dcd0d7dabb70a050701b9c3129255a74b54aeb865064d11d8af300f00f071427ec559e87d7fd76419e18609b8048e2464a82c7363761a8642ce26fc85ea400b05542ab843a4bd1a9e5ddcc502897969ff1ae1eb039c3d2e7473121e51cf95c28896f214522ef433dc05c89e62823e44086bfa9f90c3d66aa8a845bdbfd3eaaaea32d94b828ea89c01aaa4cc224b2bff683f3a62cb0a16264f3fc15a7f521131c99b11fbcf4be997d8a12f736f9577172c3b3cacd985b37b1a134e85c9c7b86d0fbe7326a2d3bb27708268ef01ac795e5de8ad853933cb48e2f9f805847818b00c9897c6adc2093d127f0cf9dc3a9de7fe9df21111bee542af78a3ef12dfce0bbebe4096a9c166629421189dd9fae3973a186718bff775cd2a84be680bc6076f2cc16e55217dbd3c04fcc90b1a100c67bcaa971059bad5e3b0fb96cb6cbbd353016443ebe2ab4ce7431d816fc235d9a4eecf2387710b7a0b2a573cdbafb6dbf44ce82bc5c93c4b75426d1cfe12e6da725390b06f894a9a5b920ce7f15ba6a4261bed275550e1296cd0c27193dac2cc692e1ad76652f3448e9ea2fa211533f51e90ce75a6bb25d6b42dbdc9973059aeb3ba7d26d4f652bf45b88c1ec5eed96771fccf7f2b58c40efbab78286fcde556da383304bbc32b5a876928dca67bfa1cd4b101c4c0f092b0537b9c72fc3383e8f8820a0e1b48421f2f80b7b31253afa66970f03d7c4e8f530418be8c990b477a7e2caeca724c62ec79b72cb2c1e19d20a9838f101159fb0c1c612e06b39323e2abb788a134cd2cd5b1c2608c74982feada4062aec8d99b30414fc14a129a559a9b1de065039b8f3008bc16607919622c48be81081ce4092c285a33d3914258b01a47f1b4fff5017ae008b2904d352025dc1856e5b79803aa73ccd0873741e24f1ed7c16712f7ca91ff5020eb4405814b0cad7d52e8a3f9b6ad1e7df7b2c1cf37846b5dd08790211f8178b3f3a2bfaa7501d0fd95e3cac7d91d118bd868bd96efc8e1a88c264902a7763e841d509ad73460e040be91369002faed2a17c842d6ee3c47e0bf33cf6ee306a570fb534838ea615958eff40eca20706b3c0f06dfac0878f3ef52d77321c2a946ba7cb1cfe3ebf1f4f437eba1ea2bda919afc2422d0a808eeb05bec282771636bfa7bf958245fb5a9752a10cc62c8ad0c7992e7b68b3bd6644499d0fe31e2ecdcf5fd16794188c1e41d81a81074d10819f34a6f543e30b005a48d4f947ac0eafe1ba9caac154fa677a55ba286dc8f004f39aa59dd76488ab6a6b4d4c78c2ddbd82f4fa6ded6559788e6406137748df4dd06981abf469463fefe1b498de53322151747b0e495d3d43143330efe1d9bbc8b7840643e7594f1df013ada6fedf4e4dfbdccd9a01641bd022783b690e68123e4dd5c4c36436717b516d33792d28f3264f6900479d1ebbcb54be4b86e70a7b7b706ad7f9c5883f601d21a2bb1f974ad017413e86fb70b57ef3dce621e3f61c8a43c3d74da4afb6242e7dde461f748c771f6b171b93601dbaca3b9934738d01005e826aa23f477ec66f8cbc7791e19f0be7f4f5c440d346abd1d5b60e5088d80e4c019b5534fa4172199efee199013471f6a9c6f38c5e0d6a75a609f4a3da45349bf2ea02843c8dad34b77435247be8ed56a4a30ec6568d0e32936efadbb4f4f8e573b9d0f5c0fc1ee180cee422fd951e68b85823e660ee0e86c8bf9753a475cda97de117c75d78b15b137a2cb9bb17bf2c1540befb73daf6c9b7f5537501be031b3c2aa606c8bd54bd3bbed7cec9f51cc04916f12e29896000b101577eb4196dfe052398307548fbb411d2944a6e1fd7fa7d230fdebf12f0b802ff0021fd886d408fa7a436964d89e8ec2291138addba7557763179a2564f45c57e589d503b49360730b8506f2b7e1569419159d5939a8837202c3adc28acaf5e04146c21f5dcefdfa325847156fba1d528696b8e0b5909486bc3a6a9b252f668dbed04fb2441c483e82a236776a848da692475506d784de9c3060c40929bd165644d64d8d8b6236ffa80a72e9c7569891da353144902d0c8b8259e148bab155112d6c880a654d3402a367e1bd8901baf9cae910a49ec51c81d4646aabfe3da3518b5fe76c2cde0d44a94cd69204ca0c654a2d5717a8b40a6826421c809d06af2597918bdbb4184a7701a8bb3ca9f1110dd3a901ee5893fb40bc58366f7ab4d95d8c84b32d19446398d2eae2f65cbad6b62e721a90f4cba0ede570dd875b7ee4b5f415ffd2cc2a69a11dfcee0c1efd21e9c1b8ad8ab87445f39018a584f51ba961f2e26edbbd5fe5dc592ae1eb76b19294be40973bee6c40b6d61c033be00b907f84634ca88a27ea99c1c7fd645559e504856a6a9a4031a2654a298fe3227ce245012aecfdcff0441b71d378fc84c1521236b6149f8a3b03de2f65b5340135a343f26e66c2729031007f9f506447011683e7a9738131087518e0c425c24a7f07316ade9bac9e3e7017f8ee848118e4c60bd77370b3c92b460eed8299bdae2910b2ac897a0c04ad58019ceb7c217f069d13844eb7679c9147858ab9673690ef9fbc7f2a5c65db739a49c5e92d0cd3721671fd20fe15caab615356015482554af53af269a438ecd887738aec2c409a5452f5a78a9c68838412458c30098d40d4cd751501301757939598e8f7e8994084d7d3b5f010c08840aaab48d0acc1c6f521f7a196f38322c17eab06e1c6fff364ae6ff3a581d17ae13a62daef76cfbaa18a015148ae6d19adc59f51f9eebe71bfa10b92d798d9609c246be4987caabab94fc150751189bc75c5a0d4898dd24330e397106ab83165a7e8bf090a7c9937ddb5c6e89c1ba5ae9c31b2e24aa75c30acac5561ccfb5fdbe189446a34d5f7574c7477e12cc38882ec787a145a9f258c5c08e545f817e6dfdb0bc29915954356ca8f97d63e24b1089be98e177fb576d259e4d10da3d519a4b6c7c09f016e29875b48ddff77d6da74235cd201ba7809ea8396c865dc3a320d54f32a6da1083b8bf5c73ae02aaea3e1a6c737e3201a8327df6b298cec1e1a7546c4619292168c428547f6766aebbd4d4dd6cd99530174d641e843f8d048ba64482c9476e13e15028dbb638d40e63a9f188f41) (ex := [1109, 1361, 341, 8277, 8469, 1301, 9541, 9301, 9297, 9493, 9477, 8517, 8533, 9553, 9489, 9537, 9285, 9281, 8453, 4355, 1297, 1365, 4613, 85, 8707, 16961, 17411, 4373, 20497]) (ks := [9475, 8773]) (by norm_num) (by norm_num) (by decide +kernel)
    (segN_step (Tb := Tb) (m := 15) (d := 5) (G0 := L15.getD 28 0) (N := 0x2a176e6f6d3a8dff28a3c9f44d8bfb994990b587ec900f36b07f414205864660ee2b1a57da61df270c2a9840dd2fd8cd21d88e395f194b604d02783fb9f14a5da5a07a20d456070435ef9f877bcc2b024cdfa08f9aa0bced1706855c240ba1a68ffea56f15ed36c8315d1d26ce299987f94e0b15096d71ebd6b1ab0938c629af00962d74d35922ee0ec14be24f5d5c49642caf6ccb5b34f4eb77700680c73ec93dfad58256484f8cb70c58d923fec6782588e1ab4744aaf172c17348e099fb421a976958c019e4d09cacde944e606bda7709cd0428dc0da9106d4017af08bd46778c20be1f22fbf6e3d14852f7db52500e028555593395afc47b76b17ddec4bc414e62b91921731266ec8484edd22b5d5f8d26c3f1c812390479866c3a4cbbdf9eee7d8b9981f638404f43244a49dcdd58d199aa3ae1f8785f722bf1fd86598759f875d71cb9ff63e78405b3ab2a203ccf9add89507560d5a5b12634311e4403224597ad77f35a937a2108cecf23fb3f3ec8654e02cef300cd5e0b1247eb1b309ab92ae5870c1ee8834dec5f871bf95bb49a29016ed4728d841b4ffde403b6a344781284d54bc06097be2926f0d63d439fdad75b7c4a4ea77aa39f52a71e8c987803c7d8813b3b56dade6fbba8a1f1e460388701258814cbec5ecc77143110fd20bef9ad68d2432e195bc8c8e61d96a1eef6133f916da8ae2366b06a801457b66131e527857c2af9545574926b1cfef04a6bdba4a214d6a5c32717e6faf5448adf8c3dcfcfe82703436d895520ba1a4592206ac5c43386c6483467579ace6e391ca8e3ab4ade5f47019af952f21c9576cd7f9e1d2b15d7edbe84e5370c4616872ccb06dbc6d7edeeece4825b01e57a3dce3672026ddae504241e5abfd4ad29b89f5eaad010225cee1b6afedb920757c41491721688298d221cdaa50c00128d73f6cbb534e33ba5301cd207af5db6e97ade50408131ce8b27ad2ac83eb6eb3f390b67784715ddbc06bb1e411150002a105e30352ff9258ced3ff5480da8895791ccc1a7563b17819c63ed8fb324db2019b4053a517c267cc33296fa5a2ab403eb400ac8fe24e9ed99a5583e1721d1f509eb97fa940417db04d3b9d9349acb29b9ec591bd86faf8d8a4ca9281ac0a7068acafa2f045fe165d728ca180e078c6e3c321a2163f4bbce911a852f60bbc904aa719df8c9257e8bf377b15ec68b30b81880c0876c41f0d33dd1545cd3f7ab5addda94a87a801288b3b42902d23273c34b452b77cce0b0689cb995bb4f46b0bea050d373cd561a64db183e4311f9ba9cbdf45e040c65bb72acc0cbcd62c8ae4d33b385f34337a86cea3d131f1d21cf8401d12d405988fa3a8452e45d4591a84e73b1aa843355214aef43467ee7037c9665ea6798c9eb6aa484913da4849741173c0aba391acfece8668ea548d437fa596e80f0c84371ee62cd7b39fe1a996588452a9b46d3e70180d3e30cb34911de27c6b8f4388b1adbb1e487094e0c2deab630450929de9a8331644817f639e654e3a5e41e62cb41b943cf7da23b7945a52f769665d8ea9712ef081d4617107cc39d62e57b52dcf3fbd02bf75a6796f07031aba676dfb62f3acae17d831e26481abbc34e158b11fb0c847dd4bc7fde1b7e0cc60519dd9356b83020052da181790df72f06d92d899b1298be111d5877f41ab1a2050d2d24af6ea22e9740021e2df9ace34ce3220934be3627b7c3f7ac516bbd62b8fa3b82c0ef75428a77f6c4b804a1bcbffd08869b489603e646190a32c6bb685279df804becc58496d5e5b2f34dba5dc2ef02e244f866c5722cd214274de690b4d2797564ae4ce821bcc9522f772522a4dd017e66d8b1b08f77ca59e9b593d0285c33d27e1f852cf30eeb4b42eb05bee573619c2c076741d0a71f8dce0e33c31b8482cd7658272274a7ca24229106d5b9cc801dc9e6ecd9faab0ecb24b2f6e837211dd532fe9b5cc87011eb0dcbaa1c1cba2312cc853de80ae7fe62d20aca173714d5a857d40d3e68d501cf3174d854a56acf7de1c8f57a897281a9f30d1fa1d6a6cb4973f520dcaccca0693a98592cbcee6015faa257e80398303fac754e93b911a1e1bd070815dc6508a38589cd6b0c3f409513c30d7fbee2718f7b3124c40dad7fa1da33a40fce02d5eb58f867a951bdeb15041270c89d76ec2aa12eaeef7dae6db7502261c1087a8aede3efeeb8c95cc3a73190ba9a7229978ab12497cbd2c4deb036dfeb7af290720cd7880be127d81c74a2fe5f7810c34d013c98616a357c48bb50298512eea6221fba5277faf50bf07a5571c407a572df282e20b6b65a84badc8348d07ed55cb7f40d3481ada2d877468d76a4ba9686bf7b7e2614ff54f3da03a7585b9530dbd1e1763319e8c6e946592c31445d4b96eb9dc095af6d1aa2afd2542b4d738c851c9f95360be47678f67f1c9841ec2abf0a0668ba772c9d536b030d673666f6b85e07f8b524a3a75ed83d11b61af952a2bfc1dbb4d60a5c6faa48ed34a738a0b9731b0a00ffab869b0c8f399669dca698aedc54a8afbfa33dfa3263cbfb49a880edd3c85fd4695de84a566800e1aa03a6ce82c64d3cb4ab25e3747d2d705ba301dc31c91714ea273a61895f41c5909d528a644c61a586d21) (ex := [1109, 1361, 341, 8277, 8469, 1301, 9541, 9301, 9297, 9493, 9477, 8517, 8533, 9553, 9489, 9537, 9285, 9281, 8453, 4355, 1297, 1365, 4613, 85, 8707, 16961, 17411, 4373, 20497, 9475, 8773]) (ks := [17489]) (by norm_num) (by norm_num) (by decide +kernel)
    (segN_last (Tb := Tb) (m := 15) (d := 5) (G0 := L15.getD 28 0) (N := 0x4edbd95c9c1a657259deaa1bb055a13e97d3080f8fd95e4ca1f275cff97794a34aeb863b66e373a110a6a93dde95df26e5a0cac5477a37861a796a53881508c30844727322433777fde49ab4367e45b14358cfaf5d970351f362b0a4470b224c6602e0f40c4a1dd8aa8a9c36faf7699f7db6440ea7cb75d42b2a3553158fe8d7cafde0e8d976364840c650101d5fee74e3c2abafc4dfc019decb747b4700f7aee60955b07f375cf41f9a0055b221d5666c679c606ebe7081bd86750de841e0d1ac185baac710d52cee8ce437c0321c38217e59c6e0260e8018c05e0848417d121c71dd6aa3f639d6bf0339225509485535f749fe4fff2f9dd4fba0324bce0ec1859b6586211751bd2aece4569d95b766a10f8190bf35daffafae00c5eb53014466172e23033a0b418cb0c8f3e491e041cc50018c3bd6218f54ea42b180933b14620d1412c46ad7e46c037f3402b50e76ea9161f84d509dd0733ed7d5735c2e991bc2bbe9f2804d0b90bde7a8cd04a0d7476f43ce71a55a4f68e2ec8fac9943a2423d0bcae7db60c626258d99b8a51c12d2d6b1bfe8ae5d152a77263f25e2856b17baa05a3cc2785681ed2f95d43b431a86d2be52bf9de1350080df63468f1602c691252f9ae10ebcae88d7edd8efc44c6ad74c249b289a34b7c720fb69c0ea26f784ddc2a8d7e57202d7058eb2b9d4c353e49bfbc5927bfae0535cc04a38e1716ab3f153f66c3675956f37b833539f8032d493e1188935bafb3807a5f0504ebed121093c703c4ab3b23419885ce032d2a2391f89240604834d47a902cca1febd7aa9488c682d0ee6b1d55a34b88b7dc13720493cd7e83d7ae1fd64522a6df3c07dd3ae44d1613a7a1d756f9b757678441a372883d3e05d9ddf5ab52f908118c5231a6c083af0199f30341288d594fdf87ede6952d1bfe62bda9ea1c4c3021d399d6f3b722c5cd8f40dc10c9b146f9c287318c7b14d4ecb44234ef8bc034d3a78d32eb74a483ba6892ddd7884bb62f0b03c568d8569df0fa98bbe3c3cf02d50dbe439a7e53333d8ea35f5423a305d4861a06b20dd054dda7f969ce00c6133f68eedc95608640061af9728038eb3ec8661c4acd18b5ca8c3bc861bbbd9dc754525d906e191906e1b613ff338959bd6816b09214104361f031c30cb6570f9fcbae44abfaa115228158d9ab7d53cabb007c6d32fe431431b014945fce9d8fb0aad53b3b733c412e2c563cb42d4818e8629a99cf8e304f7dc123b61d274e400cce863e199be8931421276425491845e41f632c71e1afba803fb8a5dfd9c2508a1635e540477da4dcfdd059c8901760aff094c6f9279b79a1e810992f67d865d0ad37f66a4594c7a1794fbc10ba5bad0b639effc1c9d3918492e3961eabb366dbb4ef3ff2f3b074e34c85c096ec01704cb5dd5cba951f9b9e03b67e0c7f6d103a11115c832484ccdf0abc3dc2abe8f93a6a20277f40f6828722fe228f426ee45915264220e0c4bcb63b509db4a19bee0c737257d8b44424bfdc7d411f3cd8dab970a3aa14dacb75058706b77a65119d26539dbb9d39e897be502262c03b1aafc81f36eb2eec28efbac7a48f27b298e97aae8ade88942a9bbca05c884d76124ecd411c71e1fbca1c445b86ac787319c90c1cecc3eceec8b9c0b27f5902485e03523a956ba42b527e234cb04e6da1a866f096dc19f4a0a0e8e24d1e19c8e80c47efca551458da5ecebca9c0f4e6c2361c11be828dc8d51385fdceec6e22210de6c8d7d998ef7a630f2dd6669b559cb2b7f266e04dacf75955a4480a49720705bd9194c7e49c9d84c3e7ab56a4d1227d0ef33c5dd1f676d5cf2248b8ce60fb0332f49fd9de7ecb940c4cfd735445bb356c0e3dd698530368044c622ca21b902267ed502bd6eea56699d22fa3a4851b218fbd8f110065fb4c4c6476f896db3f0ba5412d8bfeed09a266f741651effb753ee729b1ff3600f2843e3ae447f0407de3744be47df0fa33bb500d914b76bd7e91e5431b7418461d353786b44b05f492c06f696f0f36ac53bd11b68d6fad099e9bec737caf3ef763ea4c30955eeb1cb4130230659eb2f2875eef1e3eae710ccd9ee9cca4d11218c51417fb4800b029a785e37244bb27a94270ab81b19a700014a53da6725ec7ba3c1751554e2783e40d5b6070e9338c0d41d994cbb63841eae689fb7f925f7c965dd47c1f0b2abe17c05b5ee881fbb3f9c3600aa0cd1da4bda93635d52e2f940fc1713e08445f1125daa088856973a8138d40d2432e0a8076cf3dd18763a81408a1e8c70a6fd885bf0b604d64c49c0a73df49f1a4ab6a0d3ed59634d89e8f2a035222bfd427b4bff572e94010b221e3bd2dccc8cbd97f22ccd6b37599b05936c46ddf047eca436c1f798b08340b0e678b9625a600e7ad5fcb37ad3153657f99af8254eb32ea0b44f7e458e336581696a5ba6eb40f72bfa2d605fd0546bdb45d5277aef228117a0e971c490a5c15482a8357b04af2eb11615da09ac73840c3b6b23247930744551fbfbab56ce13a315ca838cf93d53c4ae2d9c08f318e3ab800065a07907cace5742a7c478a5734c268936de8f36d95dcc9c925a2cef6d2b5d03fd6e5446c3cb61a834fd3f0ebccc448b79cdfb4ddd7b211d1fbd39b83ef7a5a332e199e03ffbd61327518a5e86f6a4216a033711b340b12f5c4424a694f0c461b3e8aafeca135a8aba735db05f842b9037477e9ddeb8d133244f2b12e652236e14c12406aa9ba337a5773a3ff0ff5eaea7f9344fdd79dc4cb1b5833a95ac3f87b55aadba9765799f5b6c1b9c497ef4b06ad1ec01b0f2efc43b772f183a831911ea3f6798e000e05a00b266fc6fcd80e4763268d9f2dbec945abb57f8a60a81724a530b611a825f08ba1d25d12038f2f5abd18fefc0446509847fa4fbff95a35159cadab88d597f3db8199b74aa9e7e6ecc8c361f286185fd675858958bb6dbf768b39c742dc94ffa435260c85ca1eedf05cf8c5a8fed998bf7851660e343146e3a254c6a53d34d9dbd52346eb5b49e73473e8a9150a0e71f2a5cd3a5b78c6da8fac17e9e6d3b99508ff8eed180b2953e5418039544a78b57667b5f8393fd18f6ecc17022d0f6bf0ee04886d6f36a6b22edbec728862b41d78b9e3e81dc19aebdd6cff28936ba221ca2073074d98a78a080a8316540d5b4b86606dcf3089a0c491c243f99c23d9b8ef79aaee3f82ac208fa304ebdf147dedd5201de9ccd65cfca81a9aae4d5c2d6bda6adda759d2f61fad5caf42b2d3888a2f2cd4b659604b7bd4ae91860cd839e3d31764a9d530311ecda3ebf759757ab4be4ce2f8e70f120c00456eb3ca9091f46dbc168dd91b72964b1545c4424f059ac2165e603fe8b42ddecdfebb1337883c1c6f495a71dfb96f6aea596a76fd418ca41fb316d652bdf9f58234129ffb7cd3ec18d9abbdb959650ea0ef3be54f49fef276443eeb78d5be75e5d4ed78d23d79db93dd97ba6ea63a84cde512a5dd5cefc37e02abfa36c0774c43bc21a3e90b2eb86a0fea2a843e3806a7b07f7b161b28df1e490b027072db4849e7cf565222ff1102cdb4fd7006cbd204e8d573223257283883637d1b2715e07038f88d89906de41e9335900f08fa2fa3a40abc88e2b05af48a428f8c823675ae2a718945941dc9a10db319f0821623f14b1a4162cda9d2a14ba95050e3bc56877805c4478084de1ed78817d10289c5a2886ef484f343b8dc795fc95a065a3c5b0cd16485e11fd928eb1da392b6e6da8c8fd06aad8d105e71a127107d1690eebf47e8d63891a851302ddd35f3b088ff386e7970befebb5c88ce08d4e545913d679d6a175483980229bc244f409ce2e3ce6331fc123f5a4141075ac2dd903e528a42f1eb97fbb69f9c6f275d14f36c95ae87b07162b46c2d2cc4a23549bc5751c90c4b8a80f0d9c624079cfb0b8d1f88f6b5cd3779e2577441068443344bf0b2a31ce52e42ee8a55af6acb7cb6a181f5fc44fba60a42bb3d3858a69fb6330a11db79f728fb8ec5ea6aec2ce450d5db7aa4b6023a2ffcd40f123a8ce9a3e915a804c568347ba660a2797622e5a705b5d7bdc1e62859e446c3bac1f6f8668cf43ca6ce2ab6c6e2f7872e3e9310f3faaf32ed30c6acac0ff91e1071f33ec5e89de618c9cb6124f9742468e0839a91e0767b0270e68f6ffed9d5eb163c2443495d2ed687575f1baa6faaf92bcc724bd0d70542aea8a9f13295b7714d14b9371be46ade3b1c9f46a4734df723bf6920bd64c2172c12c2fb13c698183b6eee1d4d3bd34c8ec8e51f86c25d0b1754c1293710f999f31405c6d84b66f282b9b63f264b45890a0f83c23812b6b5b09eb95c41aae3d6603255f2c0ccf61edeb536e2663b96ae5005d445ea5a589ad6c01e99cc5570cc503c40702ee03a819dca667decfbce89b12cfbf7208c0064acaa17b0fd5eeb37943c7f837be38baa4f60e6eb7070abf068b91bbfc1df7b5f5bf22c624bfa1d679a3e9996a8112a2b7bbcfce4ed3411319ebf9b317d50a8480c808be803bba0c03712fb1deeb7e6400a72d63cba2d140cebb9978995d033b6212099ed67fe8144d7a92ead359f4fdc89111c089709280e0ac7fbe5b67b894e4472014e1f15d692ae35c6459d1432ebfa12f07f7d64e38b6d420a8fcd74acda7540b6c39b93910f88a88320c6c6b29988f7af979acb9b414c1edd8bb0d7a2099124bd42c43fbba1519edf96c5113eafa6753eaed5ad46b65ddaa064b61d9eb52863262dd6eeb935477ebf9015bff46e6a13afb1139c99b87721e374c5f5ae9fa624bff4dee8428e9eecde2e3656bc84e78b9f4da9b8fa4a248cbf4fb7adad112158cbc0f4c3088dff1615e97fdcde6de678ba287b10f0ac2e99ea03230e3e432250ad0bed40b6735e7b76912997c7b08d1ba46a1206996273c30829b3df63b05810f7b6324073ba41059ebc9fc38e2461e7f6bbaa8f60609f8b8a903fc698fe679a6fe1824aa1ed0ac20e63a9f189841) (ex := [1109, 1361, 341, 8277, 8469, 1301, 9541, 9301, 9297, 9493, 9477, 8517, 8533, 9553, 9489, 9537, 9285, 9281, 8453, 4355, 1297, 1365, 4613, 85, 8707, 16961, 17411, 4373, 20497, 9475, 8773, 17489]) (by norm_num) (by norm_num) (by decide +kernel)))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chain_16_2 : Rng (NoCfg 16 4) L16 2 3 :=
  rng_one rfl (chain_done (segN_step (Tb := Tb) (m := 16) (d := 4) (G0 := L16.getD 2 0) (N := 0x1c6f33a848a8b12d78df82406e3af664842bf760d71430e35a9b7547ff52d3f4fcedd160b754f17248d56c0593be49147899ae844f0a28417c2f2fca6790bcbdba6fb0a66e5ac88fa68902a45c8f6aae3b2b3052cd0c93838209d6b2ae16cf896e5bf039f6450f783214885d07e8ab096feb094e451095012634de21de90314960a1dd96619566bf606d268708fc008556f43fc456a8177fa6c3b4dc340cfe33ae3a766dff589eb1ae3587d1aa05bb1595054193df6e8af1f719f6410ea3c99ce00886c9c94ebe04433e3218c005b313863f9b57823a0683063d9f181743e7d1a58a5d939bbdb2cac65866b40225fd8babf4b53e3047c414576641d738e4c284a19701eed5171fbeda87d6262c31b57f1868a345f4e0c7b318e79a7e7d31039f630611b35286c99208cca3ff2307675cf2032af1ea0916a4993e8cb1dbaa997b070a1024f7f3d24e739fd00537a21e061bc7a37ba9dbd0a3e77eebf92e0294828fa11f5ab826ed12d647fee2244edf0668fa485567824708af3c4685f2a985f44e40cec05f9e04bda98b9394eb3fd187aee7061e4bce9aadeb33f0163ee3e15bf366521c96ad8f013c260d25e426f0a3c82aee2f05855f32e2940cdfb729d8ee5dc196ab512c949b09601fde2dcda52ee119eda8b7fdb0c5e5278356a973e07cdc733382779c1ae372485b981a6bcd8d867fa1b118cb79364c3887a5444c3d492b7e36dafa3039742714b99b1cd90f8230c09bc5f93346cf1aebdbeaf38a51b522a1b921a08cb9f5a30b774d5b47d61b70a83e901e8257a32b1cab00f5b1c96a6bd37c81a31ae517d7d01b08bb569edec3f78b2327397e1997a8d44c059409185d63baf017ae3b3daf884ef9e2dc8e1d3069e498499c65b4daf4f05d5e59e61fdafcd1becaa1435e33d5886d20387194620bb39b238aac6cd2ed22e5ea047815c0f6ffa99959f72de13a05afd6646bd9c8b03465235e1c7de2339b6b1949642ba7d2c248346aa1252946c214abfd2c74ba395af2a40747a6e11482adb653a8b4a46eaa672fbebb97d6417ad93a4759a2de4a27ae7617b7a2e34dbe64903acb2fb2cf7b195c791045308146dd5d371ec61a7da3df22c56eec80cb15ce48dd4bf986da478e21fddd287b378cb1ac676a86de7e5292bf14ee09fb416fd753dfc0d607dfb15f8814f7eed2a76aee80116b303cccd552b4fcac92d374512c40349e718c35c8669d54daa6fb1a3b41b83e7ad98dbeec58f044df4420b08d225a1) (ex := []) (ks := [85, 170, 1297, 1314, 20995, 4364, 4618, 6184, 6164, 4613, 4394, 4400, 4373, 4355, 2696, 6668, 2628, 8453, 8458, 8716, 8773, 9475, 8842, 8707, 16961, 17026, 20497, 22576, 17411, 23040, 17489, 17570, 19136, 20514, 9281, 41228, 34096, 34984, 9346, 34900, 8896, 18592, 42176, 18512, 17600, 34864]) (by norm_num) (by norm_num) (by decide +kernel)
    (segN_last (Tb := Tb) (m := 16) (d := 4) (G0 := L16.getD 2 0) (N := 0xc967942bde6e2ef55f1284c2d3ec8c4dd42936f6f87f82e753e1931d2c1141d6009e28c9988c6cc1903050af30fc9b1fbe2c0f4ac5af510094002ba95e4d7d5b9825fabbaf7d816db8b2c3d7545ba378bf650f7fc781cdc8c13fe073e7c72a88e539225b93e43f855d5702ef7fb65a8b58efe1222a8c37978255354a34204e62ac8f848c88ff4420b08d20881) (ex := [85, 170, 1297, 1314, 20995, 4364, 4618, 6184, 6164, 4613, 4394, 4400, 4373, 4355, 2696, 6668, 2628, 8453, 8458, 8716, 8773, 9475, 8842, 8707, 16961, 17026, 20497, 22576, 17411, 23040, 17489, 17570, 19136, 20514, 9281, 41228, 34096, 34984, 9346, 34900, 8896, 18592, 42176, 18512, 17600, 34864]) (by norm_num) (by norm_num) (by decide +kernel))))


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem all_checked : Cov 15 L15 ∧
    (Cov 15 L15 → Cov 16 L16) ∧
    (Cov 16 L16 → Cov 17 L17) ∧
    (Cov 17 L17 → Cov 18 L18) ∧
    (∀ M ∈ L15, NoCfg 15 5 M) ∧
    (∀ M ∈ L16, NoCfg 16 4 M) ∧
    (∀ M ∈ L17, NoCfg 17 3 M) :=
  ⟨(cov_step (by norm_num) (by decide +kernel : L14.length = 370) ((s14 0 45 (by decide +kernel)).trans
    ((s14 45 45 (by decide +kernel)).trans
    ((s14 90 45 (by decide +kernel)).trans
    ((s14 135 45 (by decide +kernel)).trans
    ((s14 180 45 (by decide +kernel)).trans
    ((s14 225 45 (by decide +kernel)).trans
    ((s14 270 45 (by decide +kernel)).trans
    ((s14 315 45 (by decide +kernel)).trans
    (s14 360 10 (by decide +kernel))))))))))
    (cov_step (by norm_num) (by decide +kernel : L13.length = 221) ((s13 0 30 (by decide +kernel)).trans
    ((s13 30 30 (by decide +kernel)).trans
    ((s13 60 30 (by decide +kernel)).trans
    ((s13 90 30 (by decide +kernel)).trans
    ((s13 120 30 (by decide +kernel)).trans
    ((s13 150 30 (by decide +kernel)).trans
    ((s13 180 30 (by decide +kernel)).trans
    (s13 210 11 (by decide +kernel)))))))))
    (cov_step (by norm_num) (by decide +kernel : L12.length = 106) ((s12 0 35 (by decide +kernel)).trans
    ((s12 35 35 (by decide +kernel)).trans
    ((s12 70 35 (by decide +kernel)).trans
    (s12 105 1 (by decide +kernel)))))
    (cov_step (by norm_num) (by decide +kernel : L11.length = 46) (s11 0 46 (by decide +kernel))
    (cov_step (by norm_num) (by decide +kernel : L10.length = 25) (s10 0 25 (by decide +kernel))
    (cov_step (by norm_num) (by decide +kernel : L9.length = 14) (s9 0 14 (by decide +kernel))
    (cov_step (by norm_num) (by decide +kernel : L8.length = 9) (s8 0 9 (by decide +kernel))
    (cov_step (by norm_num) (by decide +kernel : L7.length = 6) (s7 0 6 (by decide +kernel))
    (cov_step (by norm_num) (by decide +kernel : L6.length = 4) (s6 0 4 (by decide +kernel))
    (cov_step (by norm_num) (by decide +kernel : L5.length = 3) (s5 0 3 (by decide +kernel))
    (cov_step (by norm_num) (by decide +kernel : L4.length = 2) (s4 0 2 (by decide +kernel))
    (cov_step (by norm_num) (by decide +kernel : L3.length = 1) (s3 0 1 (by decide +kernel))
    (cov_step (by norm_num) (by decide +kernel : L2.length = 1) (s2 0 1 (by decide +kernel))
    (cov_step (by norm_num) (by decide +kernel : L1.length = 1) (s1 0 1 (by decide +kernel))
    (cov_one))))))))))))))),
  fun h => cov_step (by norm_num) (by decide +kernel : L15.length = 208) ((s15 0 50 (by decide +kernel)).trans
    ((s15 50 50 (by decide +kernel)).trans
    ((s15 100 50 (by decide +kernel)).trans
    ((s15 150 50 (by decide +kernel)).trans
    (s15 200 8 (by decide +kernel)))))) h,
  fun h => cov_step (by norm_num) (by decide +kernel : L16.length = 13) (s16 0 13 (by decide +kernel)) h,
  fun h => cov_step (by norm_num) (by decide +kernel : L17.length = 1) (s17 0 1 (by decide +kernel)) h,
  Rng.mem ((t15 0 10 (by decide +kernel)).trans
    ((t15 10 10 (by decide +kernel)).trans
    ((t15 20 1 (by decide +kernel)).trans
    ((t15 21 1 (by decide +kernel)).trans
    ((t15 22 6 (by decide +kernel)).trans
    (chain_15_28.trans
    ((t15 29 9 (by decide +kernel)).trans
    ((t15 38 10 (by decide +kernel)).trans
    ((t15 48 10 (by decide +kernel)).trans
    ((t15 58 10 (by decide +kernel)).trans
    ((t15 68 10 (by decide +kernel)).trans
    ((t15 78 2 (by decide +kernel)).trans
    ((t15 80 1 (by decide +kernel)).trans
    ((t15 81 10 (by decide +kernel)).trans
    ((t15 91 4 (by decide +kernel)).trans
    ((t15 95 9 (by decide +kernel)).trans
    ((t15 104 10 (by decide +kernel)).trans
    ((t15 114 10 (by decide +kernel)).trans
    ((t15 124 10 (by decide +kernel)).trans
    ((t15 134 10 (by decide +kernel)).trans
    ((t15 144 10 (by decide +kernel)).trans
    ((t15 154 10 (by decide +kernel)).trans
    ((t15 164 10 (by decide +kernel)).trans
    ((t15 174 10 (by decide +kernel)).trans
    ((t15 184 10 (by decide +kernel)).trans
    ((t15 194 10 (by decide +kernel)).trans
    (t15 204 4 (by decide +kernel)))))))))))))))))))))))))))) (by decide +kernel),
  Rng.mem ((t16 0 2 (by decide +kernel)).trans
    (chain_16_2.trans
    ((t16 3 5 (by decide +kernel)).trans
    (t16 8 5 (by decide +kernel))))) (by decide +kernel),
  Rng.mem (t17 0 1 (by decide +kernel)) (by decide +kernel)⟩

end OpenTarget

open OpenTarget in
theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H3_R1_H4_R1.H2 := by
  intro C hC hm h7 ha v0 hv0
  by_contra ho
  obtain ⟨c15, c16, c17, c18, g15, g16, g17⟩ := all_checked
  replace c16 := c16 c15
  replace c17 := c17 c16
  replace c18 := c18 c17
  obtain ⟨v, -, hv⟩ := Finset.exists_min_image Finset.univ (fun v => C.degree v) ⟨v0, Finset.mem_univ _⟩
  replace hv : ∀ w, C.degree v ≤ C.degree w := fun w => hv w (Finset.mem_univ _)
  have hc := nonN_card C v
  have h5 := (hv v0).trans hv0
  by_cases hd : C.degree v ≤ 2
  · obtain ⟨W, hW, hWc⟩ := Finset.exists_subset_card_eq (show 18 ≤ (nonN C v).card by omega)
    obtain ⟨M, hM, -⟩ := goal_of hC ha ho c18 hW hWc
    rw [List.eq_nil_of_length_eq_zero (show L18.length = 0 by rw [L18, nfN_eq]; rfl)] at hM
    simp at hM
  obtain h | h | h : C.degree v = 5 ∨ C.degree v = 4 ∨ C.degree v = 3 := by omega
  · obtain ⟨M, hM, f, hf⟩ := fit_of (show (nonN C v).card = 15 by omega) (goal_of hC ha ho c15 subset_rfl (by omega))
    exact ho (occ_of_noCfg hC hm h7 ha hv h (g15 M hM) hf)
  · obtain ⟨M, hM, f, hf⟩ := fit_of (show (nonN C v).card = 16 by omega) (goal_of hC ha ho c16 subset_rfl (by omega))
    exact ho (occ_of_noCfg hC hm h7 ha hv h (g16 M hM) hf)
  · obtain ⟨M, hM, f, hf⟩ := fit_of (show (nonN C v).card = 17 by omega) (goal_of hC ha ho c17 subset_rfl (by omega))
    exact ho (occ_of_noCfg hC hm h7 ha hv h (g17 M hM) hf)
