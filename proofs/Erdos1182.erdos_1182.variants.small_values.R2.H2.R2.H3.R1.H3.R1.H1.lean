import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H3_R1_H3_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H4.R1.H2.R2.H1.R1.H1.lean (via LTS Wiki)
-- This step has word for word the same statement as step Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H4.R1.H2.R2.H1.R1.H1,
-- which is already proved on main. The proof below is that proof, with only the target name changed.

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

def TR : List ℕ := [10, 149, 10, 149, 42, 336, 160, 330, 672, 256, 0]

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

def tl : List (ℕ × ℕ) := [(0, 1), (0, 3), (1, 2), (1, 4), (1, 7), (2, 3), (3, 4), (3, 7), (4, 5), (5, 6),
  (5, 8), (6, 7), (7, 8), (8, 9)]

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

def Tb : Tab := (0x1753904a6821753904a6821753904a68271530a9648271530a964821537904a682715904a6382157049a36821735096a428157094a36821753904a68275390461a821753904a6821753904a68217539064a8257391064a82, 0xf974f4b00f920f4b009610f4b0a9631f5b00ff75848096510f5b000a61f3b095431f5b00ff80f4b0a8510f5b009840f4b000a90f3b00a941f4b0a8541f5b00f964f4b00a810f4b00ff10f4d1a9531f5b00a651f4b000a41f3b0fff756560fa860f5b0f9860f5b006410f4b0a7510f5b098610f5b00f631747000a10f3b009740f4b00fff854500a860f4b0a9651f5b098751f5b0a9751f5b008650f4b00f540f4b009850f4b009640f4b009650f4b000ff6737000fa6f3b000f81f3b096431f5b095210f5b098651f5b000920f3b000fa0f3b000631f3b000a31f3b009865f4b009620f4b0a8620f5b0a9520f5b0a8520f5b000f64f3b00ff95848000097f2b0000f8727000074f2b000064f2b000020f2b000060f2b000070f2b000941f3b008531f4b00fff0f4d1a8631f5b00fff7646000f75f3b00ff6454500ff845450000ff727000a40f3b009810f4b086210f5b0ffff7656008640f4b006420f4b00a950f4b00a531f4b00fff8949000841f3b00ff40141000008717000f90f3b00ffff54500a874f4b006531f4b00fff144400f975f4b00ff75f4b086431f5b00a984f4b00a961f4b00a851f4b000960f3b000a80f3b000f31737097510f5b00f72014100a640f4b000760f3b006520f4b009860f4b0a8640f5b0a8650f5b0f742015100a820f4b0a8751f5b000540f3b000090f2b000860f3b000094f2b0a9540f5b00fff454500ff514440000f0f2d100641f3b000006717000651f3b000a75f3b009531f4b00ffff84800a970f4b000fff434005420f4b0a9640f5b00fff7848087420f5b000610f3b00a650f4b00fa60f4b000001717000851f3b086520f5b0000f1727000971f3b00a740f4b000861f3b000940f3b0000f67270000a9f2b000a97f3b009651f4b000931f3b086420f5b000520f3b000961f3b00fa94f4b00f210f4d100a65f3b00ff74141097420f5b000620f3b00003172700a964f4b00ff3104000ff7564600ffff646008420f4b043210f5d100640f3b00ffff04d1a9820f5b0a9510f5b008520f4b000974f3b000f80f3b000a70f3b00a831f4b000750f3b008641f4b000820f3b096420f5b00a960f4b00a940f4b000831f3b0f3210f5d100f86737095420f5b000009818000fff131000510f3b00fff104000f420141000a96f3b000a94f3b00f74014100f831747000a74f3b009520f4b000006515009420f4b008651f4b000fff53500a865f4b000ff5838000fff838000086727008631f4b0000f982800063173700f86174700ffff9490000ff42400f975848000ff0f3d10f864545000061727000f61737000ff0131003210f4d10000f414000ff543400f531444000f31434000f8173700ffffa4a000f20131000ff9838000420131000ff41310000ff828000fff636000ff6535000ff143400072013100742014100000f818000000111000ff8535000005818000ff7131000fff03000000ff1f300ff563600000f515000004111000f7013100003142400008172700000ff1c200fff03d100f40131000861737000f10f3d100008515000006f1c200210f3d1000014140000ff5250000ff1210008317370000f5828000007f1c20000f111008631747000005414000001f1c200f74131000010f2d100009f1c2000071110000f5424000f51434000ff7838000005616000004f1c2000401210000f6525000f64535000f95838000000f1c200f865350000f1424000004515000005f1c2000201210000f0121000f97838000740131000064525000070121000086525000f84535000008f1c200f75838000ff45350000f41210000f8525000007818000fff939000ff7636000ff1030000864535000000f1f300f310300000758280005314340000f5626000074121000f756360000958280000514240000978280000ff62600008452500097583800000f6160000f7121000ff89390000f78280000076160000ff020000fffa3a0000f45250000ff02d10007562600003102000000f01000000f01d1000010100000089190000f76260000f10200000ff92900000f9190000f89290000ffa2a00000fa1a0,
  0x4a80982b20b308927345a03f0e85525324d203318a31917341b3534632d13914132e24612037082290694e11393282592334c35235f04b27c05626826384597e023b6516c03724aa4834ca0ab21b51a1aa6902f178035836a2ab4c246a19b58850b1f255925a7583837600133717d059837364264954947103b4a351913b6da3e25294525c16537135334e206b5c83f017b2230b86816604324b142b0192c105940956007831854a3685486704f80da52227a2723624c00d21836116627221a34d00493324f03b26282714293981e11881c83b074170a5514313525d05b023a1b13313235121c02923511a236109a2090ba25261a35a5e02491d023830931b63022b3431a832171071126a17826113a44358120b5136b04685a131275005b1f10713e12430292e007a62a53015a2316011585a033007225342351806347044b6e07011c16803d012b48a05a1616d04736482322621e030a1524603903480041826104110530fa0f11724583330a34920097004514911490d152817116316a7022682e10c861214b2a33494623701324411383425420310e12881915c03c112970343004b0c12815903800ca5213a02116503224811681530582a831334b3084887400f01a12516206080b164028a02b2703e01330f230b2b14034502aa38103a40b0d01283c01b034a0731191183025096221621300382c03201f02910680525026a036012340150304321a41a2d04a23036002a10702f024b44a2a213154152060a50a0235803501485500b21214121704b028241814312a42119021831022108111a21224a18106a0610114a100b42a4280911a024803230011b48220114a5102300924484901121090030510623110c00e04400880a801a08a3013410ea5405081802b01514101500181601082500aa24211303051126012244210b24160214250004834022a0b02900e20602281035011100410120014804a040804a0500c210a2400211414200a14221201401112221020a22080422102802a010040a40209040002804020210108220a02a2200102000080220200a008000200a000, 511, 0xa100ca030406102c18250cd80408242108082904b61008d00104221410380404d804042a181c1e281c6a141078141c48127c3c06113e040c54281838011c022a08ba013c4a4210cc14207a1c080a781c3c011ca637004a031974013c4406089e1e10de010c4042152005082c5b04f8010446011c64051d180d0d020100a4003e680e1c66421c402a3c18253818250c980400f000382a060d4c0100f00306040118a6060c360614500f0dc2182022461822461cbc13141a2a0412330424420414103c3e1e082a046830383c6a14390e2a383a6908242d080e3a0810411cd001380c0108041c080e461c0a13012a75041c18183005080e78095204102e100ce2011c3e1e1c224630380424ac01007a0320042d1d2c012c0c010a2a780d3c180c62420464040c8c0414cc1414282a04e2010498042040410138000122151c1e2a0522040880013c040e3c020f3822141c3e3c142e0168023b144404f80821580813012615182a0420225b1c46021c84023c2812001280140a131026054006131028040df80400008c04240620042b08aa0d00009c18060258061300008b140412082c4658044058a20f98a20f08b0011d080f3c2a12300c013c18280000932c38013c180130380d1c281e1806053038013c1812085e1c1c860100e4030c4805143a2a04bc013836143402060cda0164041c38082458020f0c7e18147e1800065804064f044c01041e180c36420cf004002009040a3700a6150c5805096001040a29000e0a0c4e0504c418042c1404041800b803005400000411080e14087204080e2d0c481204204c003e15080e6f0494011c760100f600019e0a08c6011c9c050586040c281200e00a0d1601080404000096181e011c4a0e1c38041c5c130832013816010824381c1c2a0cbe0114520d08062820622d1c26261c4404088e011c220168022d14021c0c06420808210c9e0504481030740104101201500a1c1a7b0c9e1e0d0e010c14330c360504c00104bc043c3c06180a290412281c180e382a1c1898041c560108243b086c013c9201006c033c2a25045a040cc0013c2e0104a410041a0208123804b001086e0d3c54051872011cae011cac010d4e0110480401be0004ba040c6c020d00010500010c3401054a040806231c183c200e381844041d0a01386a29380c130cd80200185d000c8f04e6041c34130c920100009504fe01051404046401046204005e1508e001143c011c08130ca8040cf6011c3633085c0500321508ae0104ba010c98010d540108420119020618020610ac0124740100a00310be01185a02141a631408011c7204140813184804fd26061c02630c16041c0a143c5a0514080458041c04221d192037144a0104e2040c70010442103806051ca201306e0d580a240c0e7a380440386e571c48047408053c8402141a02200a3200e803185601041a4f080204081a0d000090080e1c68041c38aa0d380a240c1a0200564b00025804364e10361420303b040a143c0a7f04021814061308fe010c8c010010150562010c10060822290c14120044151058141c3605080a10048c180c0401081a0104bc020c641e00c4030c08100508010c067a04d6013c300e005a0a1c5c0e0c06370858143d6e01008a03005c030c220600c41500e0001c14050c140500ee0320bc540cce0d1072040c72041ca606141a0d08ac01040c1804f60118d00104ac012030381436141414010c42010c90010c20730426053c7005147401183c011c021c04340408040600ee001c2e050900010c42040c2e100c12050c06331c1401080a711c0413082441002a0a047c041c0a5605281800fc03041201145c130c043c01a00008241c3cac01342a0620043b04600d08361420063b0416060406420410371c221414160f3c26056c08052c160f3826040cf401086a010446040c620e0c6a010cb0013808051c021e14221420aa0d3caa0d0020350c621200540a00d20a002815003e030c402900200a0462010420290c1c370d46010c9a01006a00043a04056c0110ea06047a040802121c4c120c643c20063808ce0d000a150804010c7a06084a01040e371d1e01085a040c6c0518082904180620542b1c54020c0a2908063b14402a30cc141cfc020c340e104604047401004c151c1a2a0480010c2a060c581e0846040c26051c0c060c2c7314020604960104b60500c80000008a04720408380108103b0808020c1e0e08e2010c100e1050012012320c80010848040460040c8e0104840400124d20623a1872040c3601082206302a06006e09340805140c011c0c133c0228046e0d0000892c08050c044c080e7120041c201c410c301e048c04084c0404201d0c840400043e00ae0000400a0478140c1c421c0801042c3c04043c582a1c1c2e010c3a0e04123c0420282c08020c040c04b2011c5c021c5405082e100856013c4a0e1c1e0e0c222900c200011c0018ca05580a130c4c0200500000360a080a32042405046c04042c4204a4040c880108242b14820100008020581c04064c0c60040c40370d14043c14013c0c120c6e0d00008800008658160f186e0d1cc2023c0c06140406100c011cda013c1601047a1000120b1c020f1c023c0000820810380c127c00120a1c1c0e042037041c04003c15042a040074000402120c0c06107401083e01044204001a031c52571c78140c2804082605081c0104960618080400fe00040e330c5601009c0a083a01080e381c0c011c26050806050c64061c040e1c6e0d1c160f0c0412082c722008211c0e330c221418041220641c0c3206044004041a04001259082021007e65188201005435000a3e0004650c60010058030c12120c0c12002c0a04041e0c9606080e5b00045d0cd001005603043010089001040e1e0828040804320062033c2e05011a0a04c80120022d3c8a1e0cd4011448043c3005013003182229000c090060090000831c66370c0e66206421081a021c0804082a180158000c281e0406040cc601040204040637080a010c0404005403042c37040e1208260204121e1c2205042a060c22050c74011c3614084404006c0004020d0cc8011014010476013c02063016013c1e061404130c2402040c0d001a003c7e06106e0d1006052002380830050436060c10051c06021c3402140605049a011092010412040c12060c3e012008540472013c8a063c7401005815005e03004203001c0300ce09048e0104300508102b1c223308203a20543a04c4040c021208880120022b0c6c011c12121c1e1e081221181601082201080a56009c000c1a0104241e080a04000e03082e011018011cbe01009c030c1c06001c1508420404200e0c2e010c9e020c063c102e010c1e1e0cfa01042e011cd20520021c1c82010c32011c8e01082c21088601083606010603040a10040412180e14080a460004580002150c3a010c2604042602181401042e10083c010c1c0e00a80a103c010c781d009000006a0a087201040a33044c040488010c1202085e2b10380100940a0c4a01040e1404380d1c28130810210466181804060806210000430c54050062000404280060000cb80208680108520d00320a00140a0094000c062810160120023b20062d1c0e050410330006530c300e04061e0c0e1400024b000647004c00009600002003041042046a0114261300121b14a606080c0408243200d6000422060002090cb201046c01080e2b1ca805002a150c4c040c0a01040a3100c600000c150c64051c26131c4c02008a150850010876010820410c86010c022000ec031c2229040e161c04123c02120c022804a401200a21001235000c3e0c0a060c380404100e08062d1c5001043801043e010c5a04044a0100007900061f08102d08063a042c1e00065a180c010c380d0c04280c1a0d1c3801045806000650002c0304240e1018060cae01080e413c2a06047c010456010078430c48020c4005007a0a08080500364a045c04000415082c3b0406280820321c020e0076003c46020c7c01040e061c1601000076082c1c0c44040c480400260b1c0201140e141c060500044b0c0a12085c020c30051c660608380d0c34021c2a060c0e2f0430010440010012621802011c180108202d0c7a050858060070000046000c2602081601042604081e0110080104dc011c0e1400004b082604001208040a06044e0100220a006400003809000219082c4108202b1c0a05080654048c011c02280000620c5806142a06042c0e000a5c0c0a041c300e0c0c040c38011c1e0600025d040a040404040428040c2201041212008800004e0a08043b0c0e1d0408101008040408050420121c0406001058000e4a00020308042d045c02049801040a1204062e00005c0012200410061c02060c041e00006d0404060444040020003c020e00006600400304063c0c400e0034030818011402010022000c1e0604520d3c08050412060c8201001e150c020e0448041002013c44020468010490010814010c7601002e0a043c0100060a0436010c0e330406170c500108121c0486010c060e0066150000670c5402080801100e14080a21182a0600300a00005a00100a08020608101c04040d0c520d00a00000700a040e2000061a042005040c04003400045e0214160100123f04060e000a1d007c000c1e01000059081232080e3108122b0002270000501002060c08050c08040c3c010c0e0508123a0c620200005304340d00840300045f0024030042000c04060000640806020460010c0206042c05007e150408021c0a02000e270048031c280200062c0c0801002608080638043201042c060c6801003600080804043401041a01040a3d0080000000550c0a05002603000e190c060500520900002f1c080504500100003d102a0600004d005a03002a030000520c18010000510034093c08020c040e004c03004000040e1d000e43080c010c140104120500003f04040e04060504220100004704180100003e004403005600002c00003c0000120c040804003a000408010402060c0602080201041c01040e2f00080a003000000049041001040e05000048000027041005040a01000045000044040401000a0a041401043a010c28020416011c0c02000031000011004e0000001d000e000c0c02001203044201001200000035041e011c0802004a000c16010006000046030006030c04020c02010c020c0c0c0100002c002803040e0c0000390c0a02001e00000e11041a0d00002e003e000000360412020000340c0802000020042002000030040a05003200002e00000211001a09000608000403000607000023000c03000a03040c01040402040a0200002200001900001f04240200060b00001a00160000180004060200001b00000c000017000409000016001c0004020100000b001400000800000803000008000c00000a00000007001000000400000200)

def L1 : List ℕ := [0]

noncomputable def L2 : List ℕ := nfN L1 fun l => ups 1 1 1 l 0x1

noncomputable def L3 : List ℕ := nfN L2 fun l => ups 2 1 1 l 0x1

noncomputable def L4 : List ℕ := nfN L3 fun l => ups 3 1 2 l 0xe

noncomputable def L5 : List ℕ := nfN L4 fun l => ups 4 2 3 l 0x33c6

noncomputable def L6 : List ℕ := nfN L5 fun l => ups 5 3 4 l 0x11b606d

noncomputable def L7 : List ℕ := nfN L6 fun l => ups 6 4 6 l 0xe71b2fff0f0c

def L8 : List ℕ := [0x58a44a86a151310e, 0x3c3cc2c2c1c1310e, 0x1e1e1ee1e1e1e11e, 0x1e1e1de0e0e0c122, 0x3e3dc0c0c0c08142, 0x1f3c43c0c0c0a0a0, 0x330f8c8c7070c0c0, 0x3f3fc0c0c0c0c0c0, 0x1f1f1fe0e0e0e0e0]

noncomputable def L9 : List ℕ := nfN L8 fun l => ups 8 9 14 l 0x2998591333afdb7ea0723a8a3d56a3c7898051d

noncomputable def L10 : List ℕ := nfN L9 fun l => ups 9 14 25 l 0x11127518f9db5e1c44fde8274b830f78a5c23b14a8e529218ccc628fc2dcabd60cf414ebb064e3852

noncomputable def L11 : List ℕ := nfN L10 fun l => ups 10 25 46 l 0x1a144e6181d9b4859e5cfceba4ba759a50d18609545c335e30ceaf4cec3db00a159d6e226b1ad99531639df7d70b3ad72df15bfefb75aabef4cf9885dfc50b7b2bd965e012c73efb90de95735c6263fd4fd180f3f

noncomputable def L12 : List ℕ := nfN L11 fun l => ups 11 46 106 l 0x8c8f47db37360f3d5dd37a8ca47e16ec652d59ae8b44a75b6352e2770b0545af7e0218d72e4e3294dbca68fc5f615a9c96b0a3b3318ababe60d25df06cc89a12056fc82e58f011d3397bca8a943f02cf6f52f658760a1d205b228f4f938227ef561459042a43d1cadfb829111bc03ce24e111cfd70c4220c31d73668b02418a70485465a8d86ae4f9ab91aa31c2ea084384259a7b3df54c51a34881b0b98f7febed73bf37b70d3c8785086a22da2a0c8f174e81539a6d1b888d475ed4ef94fdf1d77b01dcdc61453a6c1b84fb3d8f51d1e339bc2773ede54bd3dc

noncomputable def L13 : List ℕ := nfN L12 fun l => ups 12 106 224 l 0x337691bb54bc40d8cd1b105ea7191ce1f1f449b70b68de9315ba560dd2b9cebfe95ceb9ead2fec6119e1f3470030ebdf58952e18e0fd274569335a9e964e7316c68323ac5d6db93dfa01bf0089c7da31a60a86c1b7f927a5a33dd3a0d0e867d6944a9865288eb320a82409db464dfbda3ec60d04eeaa10d07b3e3e2be390bf3f139761c0e9c64a1618388bc1561c12a6c9dfa3f237c1aacac5cdf1add6a22c40f797667c75b95f8f5fee79e50fcc3f2a61ddaaf70525acb2eeef7ad4bbd00e9cfc1d7afe151309070a5c68b72f9b0c0afe5afc485bfdce5c8e5ca3a28a6d97e5fb7280c7db84058547096ac405577ee72e90194f20fe6e7286789451945e6045eafd33bf0e80669d7dab1db68fb0a995b4ede02e7cd2e8f9c328441ec131ee0da7cd8403b34d9d3012f5e6e574f57264afa72c64b5cd3a6f1aba0d3cfef22c7937513808c414f5f7e7fdd60bf0653e896177e058fa0b95ade5279b9766f1057b502bb5719afb1ce18e8637c27d336e698187aba0dad9ac9613514ee965239b88b1dd80b62419d63b445e78ecd759d3052698e88788e894c346a4c2e4cff5e47a5563221d61bce86973b88b9e5553cc1b834b9ec6c1d274f3967506769dfa8c5461a6cd657caa250a59ad0451b5b26a16572d0cbb553443102cf2ab5feb61d9710f1766481d6021a1da9b76ff95fdd8b62e2262602995199553f86e39bb0a26be32dab4ab8aa29ff499906dbd

noncomputable def L14 : List ℕ := nfN L13 fun l => ups 13 224 371 l 0x5125c27dbd1381054132304964174b14613503c3dbaa9ac575fdfdafea84cbf828c77340b9a5ba3bff81522b4e78a381b54344b1158143a446558664fe80f34ad3330d896a48966dc95da84a5affe5200252ac62842ae978f2097fedb4a026cd1e28627550fd27b67e50c9d44af939c91e0bff80cc38e92f475ce8064d7ddb0c581619ee7b96531486578271b9d41adb3d13409f65148c696f8d8c414311b87c7679417f74362c411ea95d8cfae6a38986691e78dec537374ac2fb468be08ff005a81a2a6565bf9454ae2c77c151c190c87d2b45d555d630257d6f924b364ef4e14f5377df968b5e5761b13209635634b70e54c76d0f612eca48c1e3db0a99735c6e0e9ad58dd3ca7527b4fb56d294d439a18b0d311c99b38f4ad371408cb9313df424ce759f2d795cdab76944d0d7597eac81a6c2825e4be1251f0152d3e01af0c7c0c17823b568393e43fa717c5f293551f72cb3f9affd42900b1a813eebb35b7931a33374eec5240bb83a430b7d07a27fed7a894099d2ae2f8b8aef541dda5bddf12cd9951b14aa6d238cd6da36add5111401edbfd483b7a6176b923797257fff7222db908294e76301fd0b28b134b296b5d8f60e607a59781e4c64abde4f6e5d118500185f868bdb519ef968486920badc95b22b44046f7b3678facfe5af702fc4ce66efb9271b241ac34d3b529798baa523e85c707d9366e3538e8555da2309d9e3a0eebf29724c1d86876f28d1a6348297ccbe7227ac2bcf58fbde8c61679db64d253531d1a59ba9f6bc71bab3b8545d3b2b29ca31b03ed5701d02e2586620fd3d6b0b25caacdddae4674c2f0688dca63ab4f25ec30bb55f3d7438d0d62c6d97cd80350b212caaf0c7a5009d788dbcbe17866e0ac13c2852133d3e53d34991b0f827ede8758aabe9cc36d3784cee0eeaf9cf0d0bac166ed1d234d2cfceb0618419b886fe848d53ef24b96ad70ef63ab46b387cadc1c146ec79ebb91fcad71448971e64de4f8b8ea5f4af83bd5281d17fedcc10419f22c1583b25995b89e6aab43cbde93bfd19738ede54f9bd7c43b8ff253c3a551024036750cb913c2b4fc463e33579bf13a25a268f986b6ea94287cdb14a9bb93b4feddfd3d63027edd49db73a050e11028ba13cf7af41379e4bb9c7fbd23fdf749d44de0c94f23d01b1c05b282af1b7586a193c344e28f28015d676b8914f14817a54b026af74da7ef5e7afc93c22924ed5d90c5c0d3f8fbda39924aeb436be83eafa9bab9ce5e28c9a562a2a458a96b732309bcd2fccf9f3877b5685566bd6f44dba293be24e524d8b5a87a10705ce27bfe8b7adfa479ad72a792288966d413471a3318b143f0203cc1cc124e1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c1 : List ℕ := [0x0]

theorem s1 (a c : ℕ) (h : exts Tb 1 L2 L1 c1 a c = true) : Rng (Done Tb 1 L2) L1 a (a + c) := exts_done h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c2 : List ℕ := [0x19000000000]

theorem s2 (a c : ℕ) (h : exts Tb 2 L3 L2 c2 a c = true) : Rng (Done Tb 2 L3) L2 a (a + c) := exts_done h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c3 : List ℕ := [0xc8000000000]

theorem s3 (a c : ℕ) (h : exts Tb 3 L4 L3 c3 a c = true) : Rng (Done Tb 3 L4) L3 a (a + c) := exts_done h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c4 : List ℕ := [0x3e9194000000000, 0x19100000000]

theorem s4 (a c : ℕ) (h : exts Tb 4 L5 L4 c4 a c = true) : Rng (Done Tb 4 L5) L4 a (a + c) := exts_done h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c5 : List ℕ := [0x1ddf8eb593a208da100000000, 0x200000000, 0x5106a08000000000]

theorem s5 (a c : ℕ) (h : exts Tb 5 L6 L5 c5 a c = true) : Rng (Done Tb 5 L6) L5 a (a + c) := exts_done h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c6 : List ℕ := [0x13f5ee41c6000000000, 0x1a59f2e978300000000, 0x200000000, 0x42cc100000000]

theorem s6 (a c : ℕ) (h : exts Tb 6 L7 L6 c6 a c = true) : Rng (Done Tb 6 L7) L6 a (a + c) := exts_done h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c7 : List ℕ := [0x17e5e252c3ac878000000000, 0x22dfd3fd2408500000000, 0x1a0025, 0x9285e34500000000, 0x107de400000000, 0x134fe40954e66100000000]

theorem s7 (a c : ℕ) (h : exts Tb 7 L8 L7 c7 a c = true) : Rng (Done Tb 7 L8) L7 a (a + c) := exts_done h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c8 : List ℕ := [0x19749e06d5e593d6b600f39c8713ad556c5a7be8ee2fb91ab3936fcc7578c200000000, 0x2bc9e6c9707bb40fdb64a2108500000000, 0xc72da45c6fe6c407259d00000000, 0xcbc6488d0dd500000000, 0x15bb18dd9182160700000000, 0x435b220daa00000000, 0x1518b00000000, 0xa444800001a0025, 0x4405c18da210c00000000]

theorem s8 (a c : ℕ) (h : exts Tb 8 L9 L8 c8 a c = true) : Rng (Done Tb 8 L9) L8 a (a + c) := exts_done h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9 : List ℕ := [0x9bbfd06100000000, 0x23d7a3ce8152167059052500000000, 0x5c3d5618758bf5751ae1318300ba42dac267c3e202b449c3a34b9efb30c00000000, 0x6d5667eacd882b00000000, 0x17b8328fd3930f9c2b06d69663bf72cd2bc27c3113b7700900000000, 0x7b55fd0f17f75f75c98dc336b1700000000, 0x16a46124a61f5c7519e0ea7c864900000000, 0x14401a0045, 0x9d3b400000000, 0x1a0025, 0x49a0025, 0xa411500000000, 0x9133ba7c6d00001a0025, 0x16c5819fe7bb17f02f281800000000]

theorem s9 (a c : ℕ) (h : exts Tb 9 L10 L9 c9 a c = true) : Rng (Done Tb 9 L10) L9 a (a + c) := exts_done h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c10 : List ℕ := [0x2dc890f2b1d8dd4a3aa7d426aa4036b832f5400000000, 0x5a0fac95c750c748228d22cab0f82ca3adbd300000000, 0x49a93f97c8f5e0f93ce8bfdb31274e1688600000000, 0x1361978cc65493d39832b9ebf0884fdd71dc1e0f49dc5635109a00000000, 0x2f398c9773a121dac56610e1fabc5efaf51f748b5e4ee8aac9703473718e7e4ebdd023a00000000, 0x227fc5e4ad85439740c2d0fa3253da28e4161be47877fd00000000, 0x11748e6cd132f2704876a7e0e7d6302d00000000, 0x28a35bddc00000000, 0x28fa59b0047b801a0045, 0x6f26271f5133d2a28ee3b0f112a05a1f8bb243300000000, 0x1f55a9213c756fc30a3bab4cd6571908e0916f7193815091556800000000, 0x3215bc085cc10a7d5e98c00015a0025, 0xf3a46330d6218e256248c02db0f49d51b2f87f87e3f00000000, 0x11aef830f72f9ab4c949e7d4900000000, 0x7526a293e8c7564019edf59a00000000, 0x29451510abe28bf471c7eee20ec980b0350dcc22e6800000000, 0x25064905f69b5b26d9b18118633a5a3763c8d400000000, 0x51a0025, 0x2ac655c6e652b3a3bb7cdb962106a3536da4f7300000000, 0x3392700000000, 0xba0025, 0x9a0025, 0x180d01bd64a1861f0a6f0a4aad402c00000000, 0xd56f968c85d8c00029a0025, 0x27e31dae5ad0e7f4ddc2da00001a0025]

theorem s10 (a c : ℕ) (h : exts Tb 10 L11 L10 c10 a c = true) : Rng (Done Tb 10 L11) L10 a (a + c) := exts_done h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c11 : List ℕ := [0xa422c384000000000, 0x19a7d2cb9df465402fca00000000, 0x494554b878c513f417e2ff249f0d76bb9900d00000000, 0x17504888f45aca0284197b67c2261f5c5bcbf8eb240800000000, 0x34a83e9f5608ba450e523edc9f7a9ca0456e0e7d89f95303a06a780286b00000000, 0xc14ad1a2a1f1f66861fc8957348575aa217fdea8df57e488f7fee4c4fe75563cec48e2eb27e8c19cfe976b231be83284947526d19fd8d5ef5bc7a81ddbf93c7b75b6e40399d490417bd3b3cba83d8bf7b2b850dea1b3995bb6644877a3e70b2032f758944700000000, 0x1d0abfcce3d639ff6241753701541a9f71ab157824c17c9640002da0025, 0x183830d7703b15a7d72f984d3400000000, 0x65539b53fb8108d1f3f9a9fe6d042e00000000, 0x2f6b0058b70ec9f1cc46c6867201fa8496d44c3b716461700000000, 0x411f7f6a99cd346fd5829ee90eb2f65269bf1e671a4ca8853312915223458b5bb7893a47810002f2388da29016f10e8aed9cb2ea5f15600000000, 0x462e2e00071a0025, 0x85982581c35afc07b8d1f53eb41c06add231e00000000, 0x1067ff5d0ac1351e75ca5743aaa4c00017a0025, 0x1652d4d68b115082b8274544f5393aa2b164a3864a1251645b00000000, 0xfe73fbe1b0007d6adf77d236696fbd61000000000, 0x27712f1b2aa256f43798646b0500000000, 0xf7e9c2ccfb054ef260727c0d800000000, 0xff52561147992446e09f02e76d1db4162ddff3da2ffff0ca06c85d00000000, 0xe19e6e47542340273aceb08c89a95001a0065, 0xf21f8d112c99796167c1f7d597f967400000000, 0x2d09c7b9ddba26fd2472667c6dda0005fa0025, 0x3d708655dddee9d4a51e57124ceb362df9ce04923f00000000, 0x7001279323a9acda0a923cab9b380011a0068, 0xd5f685a2fe40d7abe67752f5c5d295a07cabc00000000, 0x9f4add0fae061e3a8989885f2d72f3ea1fe6ca45d3b3e3f6ad2fe5598e9db900000000, 0x3c891d8d96500059a0025, 0x70a8089f918a82861eec510a91a52f8fc99cf200000000, 0x6ce60ba86c89787800001a0025, 0x1875b0404f3db60d53bae36888645044700000000, 0x3cf520771f46f4c09920c27e08f4200000000, 0x1b79cab9b59aa0d57905185c054d201a0045, 0x442f13a8217fe7ac7f6031073b95c2e3300000000, 0x365d0fe5c734f2acd7a2b0931e4e00000000, 0x5a0025, 0x417839873f35999fec6c71f543a800000000, 0x71d9690914f51af2c51b9c00000000, 0x13eedfbf9d609d30d8ed2f00001a0025, 0x130cf838896678a1cc00001a0025, 0xba0025, 0x14c210a144af65274d2357b762b6edbba3fd9afb400000000, 0xf1f9f83667d6b65f614054400005a0025, 0x4c5a2f9726be2f99276f00001a0025, 0xdf6a96bb2100059a0025, 0x2ac0fd8e82eb5f7200005a0025, 0xc4ea8ec182d6e42064345ad16809c19cd00001a0025]

theorem s11 (a c : ℕ) (h : exts Tb 11 L12 L11 c11 a c = true) : Rng (Done Tb 11 L12) L11 a (a + c) := exts_done h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c12 : List ℕ := [0x35ea474def9f7eab14ae70eb6ac134987951f7b694de400000000, 0x55407d0da8e1605c82ddc038e93bb9d00000000, 0x169320d027c79f4e300f9ea0c336df219acb5132534b00000000, 0xa14dbe2e46c2d7b1f52cd6cd76985a41a00445bf1fd73a28b7064380d5c107c3fa9f9702112493632c2171da1b8384a00000000, 0x826be9aea8f6aea45ba354552b76e46fd210ffbc8959d96db507bb74b00000000, 0xde2dd12077b22b640692e9db3ed959538f3f4fca5d427e00000000, 0x515dca4a63c74f1e79133957213caffd4b5dc6dc63e7835df61b033455b3b0a6f8ad00000000, 0x3caa85dadd484292bb247ddec3ec933c42f6590fd5f6ee2789da0112cee7f04b9d517e32955de5fc2ed1a8bc9d3db86a8baafa88d41f37c51a7f6d6283d3d7dff6071ba2900a298fe752bdbe54ac1b97a1efe618445d00000000, 0x18b6e2d584027aa187def9452137db768ea9f8a1ae48733f4345c365b36b0c07504b027e9558f532cecf9315f08bf5940f83d6862a149e345a8dbfc53432af91fc65c72752132e79e52b2760a031cdf3c0c410e9f93791d60e7fe7a1119d3e6c4a4546fdc62ac29ab49f21a5d0db6f2e274880a3d642c750a60f263ba01915e2b58e1ab6ab0ea0920eabd787ae38645b5648f6a80387fd62235c99bc61e9722cdf4e49271702aedc5339300000000, 0x4650e7f3cf980c8dd55f5f9c281bc81887db6512ffdc4c152e69760825577f004e828805a0025, 0x74bdbabe21c432bd01f5aa00000000, 0x8b657a4b2cf75d634652805b0d21594cd360ffcb475400000000, 0x2442ac485199a9aed84a632a6d47913b43bb1afa1df86803beb726b45a718234c7db7b8f758145ef4f1861cdc866468364a657e6fb51061890ad0e7c99af71efefaf00000000, 0x1180690dd9ce4ae788ef41513e6b099cbf725db3c27a8ed36af3701f7ea104b4afd83a813dd97cb1e894b360d3a21c447101da0582bdaf2870f5bf65272ab76a27ecab7c5a74dfcb827d3e6997e7800000000, 0x29c80c2806c5623009b98482b2f17324acae009d6de73936028292724810bbce79cd8f8b139270a1bc9945051500000000, 0x1ce2911678db8758d86306cb221b72841f8cf481bacc7b5a55490e8da841a6e1fb1cff063e1e372bcc502fbd32e39a38095e7026f402473fc0a98d760881b03a1f6883389da52c17e1a3061abb708ce42162efc6451bbd4600000000, 0x1816537c45b77e1d478e00000000, 0x32d69bc0f4943234139505dcd2fd789840c41cd9dd455214b5d7a8258f9d673cc4a91d91482a0c6abddc665178ab2361e91a133773108887c8426a714596ef34b91301fcb09490f037f4100000000, 0x1a31190dfbbb256fc49498bae770196e70f63154533110d4f46281129ab7c75aff2b09b5d22aecb1dab5176bb103aeadc7dfdf0dce5d2e369db66f5cf46ed880004ba0025, 0x16b9ce0c032062e0ea367d5e92992862d4581b9800070801a0045, 0x86a7680007ba0025, 0x739474b5249b27fcd9b44b253c7a356d85ae49df5bbdec2ae8b4766d14ac00000000, 0x13fe7247124828a56fc0da581097cfe4a9fbe81151853c24487de9d362207c3e5ef368cbbf80bec21e8415ff3b7f7e34e11711a512c63360a11f326800cdd60027, 0xfd8a581c3c3ef015cea0b5271ee00000000, 0x2dd69b7a30ca3280df1b7b05800346d60027, 0x95bd265c7c6d1be23016673854b41b0abae45d82879fc238286c89507c5f01bf9cb7ade5196cad264e4b1c59972531d70475e4c0f9323c4d959d98f540d7385572a047ed7f2ec8de88f0f1a74920833831f4fbe92c3455d2ea60a53a7ebcd57fa464c81fe0ef97cc871df8355572b70308c84dc3bf582ff7de44a4ce172dd3ebe195fbbe800000000, 0x7a22efbb88747e0207c565bc0abccf499ad736540bab0c39750563422edb70759cf634dc0a924c9ea6f8ae19001284e1ea591417542ecec00000000, 0x1ac363f36dd5a51b3442d3a84c8b693f1040d476c3a890d5000000000, 0x1c4d07a6450047, 0x18dc8be50b2dc404b6f2b21e0009d8c7a0045, 0x42209e19318624acef87664d1a5b7a873b77300000000, 0x10ba475898c8ebf14ee643aa68707200000000, 0x166b24f3aa2e565ae6a54a3f476bd35043016fc6e4f780004ba0025, 0x5e2a346026200ef8650b530300aabc497921dbb005a0065, 0x2019606b2a401398026478dff8295989f568d463300bda990613b57fdda1710efe3e38bb755f30630c81a8a69f2da4f430070b8e40559b000049a0025, 0x7f5327b90046, 0xa00188eee8c9bc69800841810028, 0xa6d5dcc5fa1a86ac0e552fd13a428c0c66c472540677144bdcf17055e93dae93d49d7345fdf32aeecf288659f72c0ba9697e95855c053e0e38f46293660cb676d66384e18525def121bb20d6914e632fbf1db4a145bfd48545f7577785b3887547423f1a49fca14b50c9baa6be25dddcc70892936be3acc6b865300000000, 0x950732bcdbba34945aecc78deb36702bb93938d4063e37f01c9427c7c2194643d34c2652688fe9e43179ab6c00001a0025, 0x22fce3f01a0047, 0x5417da426eb383fb1bf95b8dde2110d60203602bc0011a0068, 0x24a19296b90047, 0x1ee37ea6e899c0e0a800061a0025, 0x1844c992b71198b2b1b4fb228c1ba50a7b4c3a75d8a726cb20d528c2f59c000007a0025, 0x52f205ee8107b36a991ae46fe184ca98c900000000, 0x20a552d2f643c7e8a679742c3df10361c10ab66c0ce00000000, 0x8afcd0c76a399c2349ee7309b6bf77261a8347b268188cb129db761081a0068, 0x6f64a85e55d6d27cc27c24fac495aa97aad28aef64dc0ef162da8dc2fd303f3da209a6b00000000, 0x36a95d750b35a86e1456267d737de389df52766e2e4f937fea037800049a0025, 0xed484e01251945d450047, 0x2d199a0045, 0x73ab6a1390046, 0x780810028, 0x55683f16100f179b1ec8d00000000, 0x43800c1a0045, 0x8152bee64282462dac3dad204bf0084, 0x13176c8963a2f4ecaf55400000000, 0x1bd0e601a0045, 0x41d26bb60b939ed687aaeda74344f364de0e7ef444b129db761081a0068, 0x3f794bb960ea77b91c541900264560027, 0x4c77035a0045, 0x320895c60fc346e4db452fdc30d4f0e78cee700000000, 0x1c56077519e7dca8852a3b73991d58a0bcccfcb64bc8bef15f00627019a0045, 0x85d13a65c6caee2936d2cdccb7100000000, 0x1c47626f5daaa78570a1fc71c9dd2f0315dc451970203dc13059f22a644dc39488172274b48c20659c4f4f05f3bb1833b051874b628e59e58c1b0b21ffb634121ecefb7d07c8985a2a2602f8dd06d6500000000, 0x22a1660c01a0048, 0xe183318b028b5be4968a65f34ddf856019accc46b0b36c4cf3a07a9e745b2d1769b6628afa343ff67a520d96d1c671994ec9e6dd7aff9e0abe073eaa0ae0600000000, 0x48120c1a0045, 0x277806b8432ee3bcca760086, 0x2bcfd2802db60066, 0xe5cbd1bb7089a0066, 0xfe185b5450047, 0x3b640679a0045, 0x5413aec2f45691a74809a0045, 0x1572079a0045, 0x761aec19bf758b8a0de4f51587fd0d21ccfac0377a6ee0866ba593e6570d5c3afd66310a776947cb00000000, 0xc1d1c9fe20e013951b78b3890547255aec946fcc000a9b60026, 0x7d31cb58f20d002d34520360046, 0x8d9c129360046, 0x7bd94e7106b4da0066, 0x259a0025, 0x139a0025, 0x901a0025, 0x37812d707344af14f187021a3607e25585783032d4a0e35df54437298f7dbd1f55ba0100000000, 0x141f77a000001a0025, 0x5115b295c008fb93800091a0025, 0x8cb99f9f85df1cc8000099a0025, 0x70cf5ae1a0047, 0xf5394480ac614684cf00000000, 0xf0e4d231a0046, 0xc301d89170409105f5fd2398d921a0047, 0x63a4fc8b9052dcaa91a0046, 0x1b1a0025, 0x290b86284b50696aee64dda2c6a1a0046, 0x332054cb90047, 0x181a0025, 0xba0025, 0xa588f3b251aedad5cde00000000, 0x17d3ec1488564207b6c7e800005a0025, 0x8cd14dc0cd8f894c57c55800000000, 0x13b910aa0a08d5939a0047, 0x1b806cff3e37d01a0069, 0x208fb1c3c50047, 0x2fba4f740880000ba0025, 0x1647f5ed8b4a356c0f8ed00333001a0045, 0x2657d67b3f523096eee944ccaad9729353339967c53f361197b2e400065a0025]

theorem s12 (a c : ℕ) (h : exts Tb 12 L13 L12 c12 a c = true) : Rng (Done Tb 12 L13) L12 a (a + c) := exts_done h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c13 : List ℕ := [0x9d1ac000085a0025, 0x1b93a24598a9de65ba82f350d6436f0f4106048a1a0048, 0x1ad28a0fd2bed615dec75450067, 0x1973364c9450047, 0x1f2a3ba22657b9931ef269bdcac8c70d0d1f560047, 0xe0dab38713f590df8001fbee0027, 0x446100b36f7fc094bc001bba0025, 0x29e2a1aeead0f445d33a368d0dbf64ada8fce10ab5cad2c6cf919b238af145250c1a00ea, 0x265368f06615a151851b051fd937e2c67b82e08a2004a56fc6cdf1605db8458aeb7c013120061a0068, 0x92052a2745b6deacfc1eaadec39d6a577992ed2e2656cef9240a715e015eabdb864e95d8b91f6fec1fc4ce3563a592eecc10db932426f0efe5beed90db2e6a5ab0d36f63990f7791ec59da43230e161fda356dd5a9ed5de560087, 0x365e234fb56dac1904e84fbdf6e698bcb2e7bfcbae25878508f69a275b9b407405b309dde4607ea03b1961ee6e20dbe41b6f805a0045, 0x3a6fd632458010de98c28560452e38226d771aaf026e79cadd3cf41a1336e0107, 0x211f6203c1cc3d9bfd1908d55fd394b4eeebdbf612f20abd276b1cfeea55e30487d9526eb9e69757734cc0359c52a9cf8e57911b42f5e758aed60869b5965e7af7ac36f8b9a2b5a83099591d06535fbe37f09d214a8ad74e48b9706e5a3bfffff01a3, 0xd62870e94208e80ff7616308655f2143617befcbcb4fb4dae0ed493f5600a8, 0x9ab7f8d7bf1720d6a48fd4ddd6dfdbea9e5e653c5ffb8b42545be7b543f5aa3ad1bf4e35c80bf057a2f6df3d3a9c867eced9333e261e13251265625eee0107, 0x2b6f57aeb90046, 0xd1b5f7a0c971e199051fee53cf8c508c86ea93b00000000, 0xf21bb902cb522be3e1293875c0e14fee1bc933cd4c18bad98de5c7ec3e9d61d2be72362c1d58e698d0538a1c1dd6f0783360168, 0x800310346d41e0eb24bed450047, 0x1ae219497da4b7d1f7f1a9d8e36d1e37e48f4636aa206c8b90046, 0xd0440732c72fe937a6ccf77db6af3c9703611e82b822e896900000000, 0x4f4f3e4418a9f79c65aae42a17a1f3db90066, 0xf110cfbafc8a6676fad34ff3b4f8aa38daacbdcbc2e94c67a32efe758de0a338105c24ef9106a721c358f0e9df2dae3c9eacc0fc71ff3808618484bb15fc44b759e41e84484709bbb3b108932b53b0002a, 0x2c5036cd72095bf9216a383e473bffca8589c790c764e02d3765bf1dd2981c247abb537f18791f80381a008a, 0x1aef1634e3ccabf35643695eac8d71c17e5ab037c610db6cfa639002f00000000, 0x1bdd05031a83db1f0b9f68c8c32eeb228a808b3a1695f5af9d395ab265f442f4493787230b947aff7101752126c858be5d259511a9fadcfe577c566f906951a7d00abb9207cd7a0b60c8ed401a0049, 0x4824e3c99b9cc1117b90047, 0x181c96ec1edd459f5b5fab90047, 0x1b1dd19b61364c6d56c2b485a339207f7dc606316bde2d6ea1493aab9233c44ff04147589116a34030a3d90b5ed77116ac2eb7e5b5a11e01a08dac114bd0c350fd9a5211a9a040ce092bb4f572982db1b41eb881008a, 0x2ff3e12efc0484fd970f558c6c7e18527d6213c7735bf216fa7edfdf473919210f15e4ee043ebef262eb728272da3bc4d93e63ccdb9e4f3a18c56868aa5fd3cea0b600000000, 0x2cb0e77cf6b1e3e4971fef09917f88d77efa7d877df4f6e38979fe4716b7fb8de898bbaed4d4c9b09a41fe0908f59bb819e6d4b404c1c04bc4503f306b4632319e8a83b560108, 0x700a1aed702577a38c08a46b751bbdbeb89a94c4098fdd11078e64d600b66119a1607425905a8b26b192e5431ad993e495f8e13ad45c8a98644bdc66d8dfd2c279c0d2c05933a1ba03e56b7600c6, 0x407ec53657a0625c47279fd47b09bc90477bc0ddabfa9bcf3246dc53c8040e71784902ae93a7d3601a9bf43b28b09b89b46f161bc0faf90e2a19ad054b7f508f97f7584cbf602f6de3f8d147b7c3bc38158241e55621a0048, 0x23464bb4b47a1bfaae0aa368f7612f1bb0db7d32a8790046, 0x2fb9be15ca56c2029d62cf9f90066, 0x217884c9a9058f1dbee0047, 0x2012cacd63419bb1d43ae3f421665f8335f5f01a862e375679a8c706db285fe0e11ea80465db383bedc2840be6b7781d6cc4eacfda2253db34c542f224cb3e762b57c795902716700000000, 0x121754cdbf6ce0d1075a0454e110a8ce6fcc9d025319878f6c876712088bcf21a26174c32f185f1090c2bee512574d260506e4808fe159fef6036907baa9a63a3d5de14d2a1a0068, 0x18cef9d59fbf0d8d8b28082cc299a79eff91b0e667665149797a51aa9583ff1414e6fa53bb7ddaeabb643b98042aebef81cd8b431a4bafca07bce836551b39e72a7af5e9cbf2ce05d124a9cdbfb47bb61aad7d8c3505b63ba7cfa0560047, 0x4ccb980686dcc3024c92c792cb3c5d13ef3ab8c5fef3f92b5b4ff98dd3f206ef2a187667fceebe91a5075625c8fa86ac8f667134225c0c0f673fb715deafb55012cbdcd597321eb1aedf39dfa0052ac0790dedbc25d403efbda67fcde5f138e5dcab29bd2c5b44eb5b9997f0fc1ccba8507b76b1a8e93803febca14d0afb195d6fea992a5d338b28dbf9207dc10f0940cdb42c8af30598ce1e2b8209ac9c0188, 0x1f90fcdac3552b75eb06b45efa93f97de62ae31b22b33460ab0737e6da2b1603720b7551b4e08ad835e615e880d23eb1cda5b3452047f0c8469c695e5c89bf5ceca53288c5bf5ff4ce0f29e071a0107, 0x180d5fd3be2b5eaff8ba381a008a, 0xa027e9abcf5a90e146b4ca73bbf759bca420ee3938995637a543892ab6513565fded88635d3d826e92061a17240bf59d7ff7cce9852a23d27d96275c399cd06343d6ce906e043f48c002f5e1cc00c2e31c2e4387b60147, 0xb5c2c7c8756eb62dce39fcb7424512e950692b07f5d41d1d2c44574d301218e2b6db0840fcfa935590848957b9a00e7, 0xcf87cb930716b4b5f07d3a7d268d91c55de3bc794510f661027a556b976fe217f0d2a194ddbccedb76233dc9a141435d705296d000de4783f98d74b77de188ceb9e1de2ffd2907f6ff12b9475017a67fabe67a0a4a1938700e09976028e3600c9, 0x2f05f155c18b6b0e282d7e56533894300bc2ab5b810215025810bd75b5b539ad7d6e4cc8b55781200000000, 0xdfecb2980f22ecaadb9eb710cec450089, 0x3296abf190a20d63e28f979c1c50067, 0xe9e695638d7043eca86c8eb76565e10e82dfb900a7, 0x8533f288cd39f7bcad091472b90067, 0xca157b2f3c1532abc44bf5896a3269716d14d2ce83541eccfa00c5, 0x5dba3f8390046, 0x7047831e565c4564a6eab732fb00000000, 0x11d6c5335d3613c00b02c33707e6c95fcbd04d14818649286f08973ec4c0c003a6a06e2c9cb10f9e26f9a11985e06f3806127991c0539a0186, 0x4be2da91ddb905a3502be1e6c78e399135c24ce7c2b0b1abd0cff7af05e7b83b9726e9226e7350567c92f029be78aaf83c6b6f2339cf2825b5d4d8d9d1c1e1b4dadc0df528af0d53168f2390107, 0x34ae64f584ea7a639946596ecf94b29f83a0045, 0x11a711319cc73ead2efbe1e1a00a6, 0xa45d30dc8f99f18e564400c44389ea1182826c500a7, 0xc2093dd2113e4901bf6655a233f352ee4ef900a6, 0xa0bd4cfa736e5b30569c8c2853e0ff68d753e949f48ff34a67b100b4b0071a0068, 0x13a8566df6d7c1dd9405cbebcf4cd48f6664005a0045, 0x10e026a0d892b511f86fb43cad57057eb3e9c8657f23e2f45c17774769b40b742d142e4a02ac06fbe1bb3171a9113ff3335a19a1018781d2f60086, 0x501b386987c65533972b0863a2ee3b2df0f5762ff2b7e44b33aea53e921d5b3045aa3cbf390128, 0x5e5d25f32d3414a0e5bdda83ef8e47d2cde46a9726ef57691faa5e33b092228f42481ad9bb977c4a7881c5621d2fb9400381a00ea, 0x9c65e9adcf41c1b70fdfa017fda22e526f5a897223be875597916547c295f14e7abc696817313ffd89b5793c869f57f11c7d3418e62c5b5e24b0b6f2785f6c796d942865f86f799fff0104, 0x51568773bc42fe42937fe440519cbe4509d5c08a17c72197e4f2d3e03ab35fbea0fa2a2808a0b72add8438115207bc9d2f73a553ed58a7f2ab0e372b8fe1d1fd404825bb60066, 0x10d82d7cba450278e6fac16bd9f9f340d86594a9ca03a7f46d5dac2e51eb0ad2113b479c85d439351a5521ca604a5ccae33044448a7cdeeb0d47071a0128, 0x30ca3da20f030d34eab50201927d4fc635660cbafba9a30e23d9b704c61741bc4569e277419a0127, 0x1ce29ad2e22f983dc04de52f582bb591fbd8c7947ee786073c36e3e6f1596cca022909a745390c6869c78a9f7e60963621b32130d5725128cbfd5e66832e9891a39eced368cf79550e0eb3913e3de537a969280e9b789b94ef76abb9324fa00e5, 0xf7bad8dbb5b37257e5fadbf81a5225d1469dc32fdde301f4cfa57bc258532615f8a7e5b95ceee9f5bdd5a68f264feb82e87ff0a672eaa3dc763672cc9d54685a91b59855205f70d1c69194e18df5e1b2693bedf1835e41c62916cbfffff0143, 0x1d99eeab1ee5479010bb9343d024f6aad63b9f0e633d3afba7cd29a057481ede6b6adcab4dd48e6fb4e45e559a1368b603c0e449fb32ee9ffcb35b1760537523a5b8311adea23f37e0fa43fff00c6, 0x18bd06dc4eb2c98c2abc636c8e1d9b6c404f155a6599464188c4ec3f902360e832143646d5ac7b290cba166ddfd66f7dda97e73ca79c034b13d300af1a05530ea788cccdfe0f62faf3fc0b9c70e5599fff00e4, 0x3773eb18e4450048, 0x37ea07706557ef078ab4ec4b54a36e9036900f8feb44df40c81903765b0ba07da2cc81f647d44e098f4b41accfe3a89faa8e2b2e62212e75c984e79f60146, 0x1179a882cbb195a406242a0e2b88c77b2a043e277dbf280c7e6e4030275867bb5f686e978a71ab21791671460d45d3eeee9a2e4015dad44695d30fa641513575a27fe33f5cbf3ab1c6fac309eb27a00a5, 0x23e46045be48cc10f87bb435e32390088, 0x11ea904c3b445e4f91880cb8022fb60026, 0x78c091fc4334f15db0600087a0025, 0x1c0ee1edf5546e06e43036ee8b0ac7d456850f5463392d334ece40b2f80de46375637b14f5fa07ee46c23b87a0145, 0x1ae79a4d62385b6af247a0feab8e5a28829b4f2d9f9d28196f16e1975ef03d892a3bf63abbdb201a00e5, 0x1a630920f54ad942084eb1b80538718d25a037e1f5ed1ed2f374c025db4efbb948c5fd503915c35aa62be0fa0025, 0x1f09c3b9b82a30f9d69933fd81a1166cf4422c8f4e0c11d5402b0bdee923072d891d7548b73b813765d06ad88cec6466269016043ba6e22c836cae25781af46ff2c11b3d7eb383e51126b5d2425a61d9d757c16eda6c13b7dd5d8dc365b81649070c8699743432f698eb42720e568adac637974c8b18f799fff0104, 0x608e7e6f4c04ec0546de7438e8b773524a7f5dd5a2c982d7998a3bdf1a5f1681a0048, 0x5c7cda21054b6390066, 0xa5d0bb69420c299df4c03e2acddda0086, 0x91fa4c862c7b7bb217ba4af9b837f1274b969a00a6, 0x3f1f4ba58ea669ee9af1005aba87dc55a00e6, 0x9e53c0816952ab21e61e87512fd5d39b31689db0502b66703e1a5f1681a0048, 0x9b0407f1a2e9139cc6c1a0088, 0x1d5c0df1b1a906b27f368e50dc360066, 0x248f9bdc9a0046, 0x12ec82892fa61526d23507fea36341d62c734753d52673d61d1c2cf80952c1b187ed65f16aec734c23cec22e5aaceddbe4fdd73ba8cdebb205225a59a5af152f0a5df144245491544be860424513771560128, 0x18ea34ef740af90066, 0x1ac2ea07810048, 0xbfc6556f54bdb479599b99bc6aceba6f51712b1a977fc69af14d9aac5c09d425d2ce906ea3af5b30bdabe9f9e4f178dd2f074e29025b41fff76febe5b05d24827adbe833d2cfe9cccaa8e7712983a0a4da75a3e0e35a6b5a4dd68e0682cc5e72b00fb261f74b90107, 0x1710e15eacf7d37502ec3fab45db3d648f01c010843580104c831c4fd4c2e21696ff0125, 0x9f8706adff254f24ac4be4b3c26fccf1bbeadfde0e00fafdb5ba9afe2091eac149a3a98120a73d797f9801a2ce4318d2b3cd401000d1a0228, 0x482c405a0045, 0x5084e3203313b7cc1a0086, 0x16022d072a83dde5ed8bc820ba5b38d553a602adae9848e2a69f423cfc0748605540f9b983b72531080dd41e558396a6e6138b1ab03c6b179b93a9219d9cc310354b381170307771d48e1413afba77c85c7fbb4b2d49ad68b723be0e939a58f9dd3d99031af9e7f99fff0144, 0x86b574a80c1c8af8212d6e44222d6422909b1e84599918e21a7bfc92704c96b8a4aec4189ec9a52496bed74fe18b34ef81dcc1ee798a3e3e49679fec39b604dbe6a1d7602ed72660ed9a33f0aa41c4a7b614796c609a7a424991aa6571c364a9548d1fe2491823bdb79a6d601c7, 0x2183ff03b1802bc93d086db037d87c7ade184f29b34e72c5ebf03859ead91746db6bcc79689001a0108, 0x70bf79ab0915ac0455fe06ea6cdb1ab0d52b494b1da9172ce6ccf3337c31b8fb6a24e049e00b01db2872ed0fd49a90bbb47bc68b17d173a7d017fb60107, 0x1c8e93546e5fe7dea0787ed0b47a2fdadbba4096e7fe04956aa5a36f050ae13982390107, 0xcd589813b810ae40b390c845b0331b6362ac6bef2feffbd609ab5191c7288e4dcbd0c5dde99581e926b9b66da7b47166d41a24d7d3977affb633a0f913c54980b5549a01c6, 0xda0025, 0xee78c5434961435e259e39d2e8270d43868116bc79e189ea7968888467a99269db81a00e6, 0x614d5f62361eec2bcaccf5b701f4263c933dc8a128bc9d9708e3b313520db85b07bbd617bb5b163a487fa92ab70895d69e4d04538cf51eeea7f569a15a0186, 0x3cd1c15b5795a9c58ac613d7b7994dd71fbe617bd470f3000596db4d55f97f4829a0107, 0xbbc6fc8951388f6e7ec38c81cccf6bd92c22c2ff23a392df027dc855c08dd2b8c67f47e2c8360147, 0x1cadde7b60046, 0x2453ccc5fd80471f5dac465be0552d4e90bc09b6276a469b36101fa4023500ae1541d9340ea3b7cd160c6f487985b809b743a871df37ba7b769536383d730e27061cd63f2f163692aec71a965993ed2e62924cedaf0553404f5b84d0088dc5368cbd29b1be3cfb2581bba0daca112ebfffff0244, 0x882d87b8ac2c41eb6d79a4ccb4f7c06e0c92735907e6134342122fd9863fa32324d374392ff00e5, 0x921ee90d91f1a0066, 0x349a0025, 0x2f59c0c9b90046, 0x707dbb504fde8d0c04d862e11af3ff46d852b90086, 0x12ef5c22e9f8867ed2eb57eaa434d69f04500a7, 0x17ffdb4bbb769723e5ba76c1ff90086, 0xdc336571f64c12c9c5823154fbaf90086, 0x4ac31f62026a1d59ec9d1bc2c548bd845e690af884072dd54ea37a7203900aa, 0x8e5f6fed25848b42bc275924b6a19549e2bf0084, 0xe09c53d065fb789bd895d9417b742f1ae2569f14bd9f145d440f690185720ad76868c51ab617fabf83a0b52804cd41c7c304ef78bf4c9a816de9e638f900021a00a8, 0x5c535db61390047, 0x659e42d0ee0047, 0x69948f2ce4f09833c571fb47d5b30ae410ed6609ae50b13dca7a21ec0d43bbfc1ea55af6d96001979826c21ca0b4e3f8cb46c01a1a0069, 0x27fa0025, 0x3669aee822a0151a1ec1bd0390097ffdffd32733a4d6c3a7d2d99f9ee6e72e1a0147, 0x8da8195afe092f6472e9c11976ee7e267592e2a82df5cf3ced01a00aa, 0x7d92ecc0cdaf1efc40390086, 0x21e004a46593dba028fb771a5eb614500c8, 0x4e398945b8d6e88ad93637a4703444f35fb788f42f6b900c6, 0x5a59fe3bce490c911e509810e7d6c4b9650ced2329413079d92580541e76d93b60066, 0x38c54ea1ba75481ed644cbca3918df65557735f600c6, 0x1f288749a0046, 0x1f73dd54fab90435c2e555a0066, 0x5768660e0347f50b70954085ae2c3b831237ca23ccbc7674be0400f1a0127, 0x1a70664a80c71c401d2c58bd0091e37da0086, 0x2d979ab556af5501f64537094e358a189f75103c35fa0612a8a8041a0068, 0x1d82217062b424a8e7a0fa7ae0189ba35bcd3c659ccabce938fa8dde2415b8ea1fb39bd4cc02af9431e0af9a8aa3a62311dccbb1ec2f745092625e3596f26e4de225bb684df9251d9dd58ed3c892c07fccd3595a438dec0d6f254ac0d40491af373a0fc6b5afdb8e17a0a49cdfd12587c58efda7237a74e34eafa7a9383696b3b89ffe280427bae0029, 0x3545cdb110448ea63223ba2420a41a5ea4e05c58611063e1fe0206d16aa48d2a0180a28f90086, 0x3c71f31b8c50047, 0x2c70f53f3e3759a0066, 0x1a74d0f03b4458c61d8de46e5a1a0b2ba83b37bf1d873407ee0f2a21304406e7f8213a7b4872cd39a21f3330f971e1a0108, 0x2e4d59211d04790066, 0x26dee965ff00f90066, 0x8ee49749a0046, 0x2e78617d39f712c263c450087, 0x4be61ff27cac059282c8d182917e573733b58208432c49f5353b5170ec4add5493b14c10406ce3baf19fefeec86a8b9821b9e93a05ab1d3e3f8f7fab240271a0228, 0x1699323354cda621153155b5415285993a6468d9cf2c2ed76f76ed38723ad2be320bb44a3847119d4ddeb8019d8917339a0127, 0x8f2a28bab663f33d5f68465ebdd1cc5d00e093df7ba0e9a00e7, 0x4c1cdcdb53179158fb2f5758da44657389a79cd9b321b012be3f497fe30c31a28ac72454275f58047a80431a0128, 0x15ee525df450048, 0x59a8f644e5ad77b60067, 0xa8a1347c8b761739faa263c723900a8, 0x7834ca88a845360066, 0x6aba983db16461314f5ade71a0068, 0x165befbf05cdf30b1eeee1faa9fa96e0cc17e74544245a1024f2fbcd1d48836925dbbecc75e698b765fcc221b817af47d30779aadea35edc86b281df744fcbd5cc4de6a0f96311dcca1a0068, 0x1168a4e3b2d310049, 0xa2165c93a6b9d3e4da7158499219c50067, 0x324f925560a619691c31c6ac39b5a0c8b2406a7e3a42bcb0989da026291e2a9442dc69f0f84de13de5573b958e62fd755eb27bb3f2f3601a8, 0x303594b9dc52a839b27828a41587a1db6e0087, 0xd6395dc33b0ff570f45ab132b11ce60461700088, 0x2a7c4c349a0047, 0x10d5e600864bbd55b691853362ea698ac6bc4b90046, 0x98fc8727de29d1390cfc87ef5e93360068, 0x539cf5837dcc1da45853e5b7b10d618134d4b47946b421c19a0107, 0x36a7f45f4c962602beef55c363a8ce97026862ab6ef59ca35739f3b500ec2b7a00a5, 0x1fbe04db600f2f1215a0046, 0x354d2adea2438d2277e61d70371b7b187d30454cb52d56998a5061c40069a0087, 0x31ac758f90046, 0x29af22106d49c43689450047, 0x26814c7dcab73e450067, 0x356ade093ff10b7651edcd453c098d46eaf81d03b83d92bcb23e5d085f7a1f3f814b053acdcea4aeaff384c283929c7ebadf56c42576e00e7, 0x33ff64c7cc93fa800c7c50087, 0x1c9c0ac07b57449dde7e7b0cbc35450a0fdf5a00c6, 0xab6b90026, 0x366169289a0047, 0x222ccb43b450048, 0x45093c93d3de7a412052681ac512d20d3bfd9329d2ae87e93909731b0aa88fae344ef5059fff009b262d475d308bb1f3f033432adbbd5659c2be44d8a99797f857931b6829566a7201a0207, 0x1911c82fb2a1aeec82520d67ab19b2c8a8fdf11fbfb9c8516289a93f71600a6b9fa37c3141ba9d11bd9522a314d4ac940b7dc514a206825677a1cd789db5af01f6387c156264c381006a260a2889d5932d6802c5f81213363888824ef067bbb8fca8beed840521a7cb74109a351390248, 0x12cf82af257a068465fbaafd1b1a2b419032dc38ccb6e03d08b42f60046, 0x2d9d8384139cb8bdb1d4247816f8881a00c8, 0x2cb9d0f04390047, 0x9ea00215a0046, 0x1005ee0027, 0xe38c5a97372eb2f7fb84b90066, 0x35fbb2088d2d3840a9b57e6465a4226b233f5f00a5, 0x1697f25a9cc99a0066, 0x2eb3e4b30cbc6e68b90046, 0x285f9a59390046, 0x8060e7da0046, 0x96535bc50047, 0xb15c6555bf5c9f146decb6f128a390088, 0x3660e0c0e7af9d0c11390088, 0x22dbcb0177daab9a0067, 0x3dda0025, 0xc7886d8d04aef210af00047, 0xa672fe90312f90066, 0x178ec8da51c760066, 0xba59cf42ff3422037783c17ec06f7d9960c4ef4cd9e40ef371a521224aed4ce5e4f615e06ff18032f1d978324ffe6031408390e608023909c0be1d6832f95be734c4021c19a0267, 0x8289c2877e4f1130b5c530d7f6440b4f831c0db150873900c8, 0x87a0025, 0x6fca4433fb1dc065a3f722c014a090bf1a0088, 0x14095dd19a0046, 0x2c0f00027, 0x324b90026, 0x27ba0025, 0x39d60027, 0x103323610091acb690b42640c59947e1b553bf14a8d855f8dc92f35569cd504a44171befa6357f39ede521c4c5ff5be4494a834c3d81a00ea, 0x63322c7a0ac0036a5246e004a, 0x142881202a31a6a0b0b5e3dac2be619a0047, 0x1d14ab4e8700048, 0x163f17a1b237da0066, 0x21296e0027, 0xcecc50027, 0x11a0025, 0x38cedd9db8ae6e6617cf7fa1807ed1b05b01c068cb6ed5fecc5ee92647f36031069950919b287af476af080dfb69adaac36015c5717627f69edc1a0108, 0x9da0025, 0xc9b64fc1fb8046c7be52b385b27ba46e3ede9b733678517100000000, 0x3a5f60026, 0x5d594d27c50047, 0x99791e1ae8390049, 0x2acd8a876b3fbc5b7d987922b18f7871d454302792f12b0754bca05ee266e5c59aff733cc05c9098d64794fd73a0283438f00d81a010a]

theorem s13 (a c : ℕ) (h : exts Tb 13 L14 L13 c13 a c = true) : Rng (Done Tb 13 L14) L13 a (a + c) := exts_done h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def g14 : List ℕ := [0xed7578e51ba38a81599895a67e287d5955001bad496b47f2faf1404a0760012589066c647362ab3e28c0d526a23a6cad9328566a33c80a68311228b0f458ebffd5ebc15287d0dee4cca331787312e1c6138330792dac82902ec6fa5bb4c03fdf9624312c5a547ba106f10fb9f8acb5110e184bf5ec44a0f5ff33070139c87182ecbab2b401d0c0ba288887be9df95d804935646f3cd68731bce39cdf9518133283b1b14a9004a173236af692ce12e5011151f3e0ba5c14eee5c625a4456087e5fc6bb765fdeb6e785e66615711a9b6e6369f049849c323051c90e2226b66acddd48c122f152b7c7efcaba2d1be64100f7b3ba10c0bab47f2b087441d728639e174cba0298533c01a3db3496696cf8ed556ad80e68c8488194221013592adc72bf55a051dadfa2e9c2c3ca2f35e342da1e9a20e0f6e182126257d9b7ac65c036c8730191b3ed195ddc952fe730709f0f6bf46568de21f8e05aacf5f80c9c9858e60b385f94c250b2cb103daf71476306ed1c2c29eb6f1fb5ee60df0e6adad68ac009b44c1e700da38377cd55e0e915a8b4d68135abe843a1f4e30115c926fc1685f1ec199a9d82c637b05239047aba21fc008109beb65388a1360f1a5bedebeebd54b4b60ac26fa2c67d0ef3cf09adec6a9c0dc7f208bd9554f60069318e22d3bdaba4874f787ec97f7cc4c4a434129047b70e69384ec7f35934a15947e5499a25dc9fda4d1e83e9f9cc7b9074490d4510363ce5bacdd1dbe5ac2f76f0a710693c5a82b8ec9b23f4bff2a1c4dc6267800b8361c13227b23b11f1389cc0c3c3d521ad9dfdba9e9a20da04875c23701027138ade6609b46ae482a9d6e482170438b08cdb38bcf85de42ae2a81b20653b6485cf58a969dcfd8e0c3d4e9aae4e2f34ba3d888eccd000e31677d1c39a6da52c236bb49b46b1e67284c57c51c548fd9f3f4c8b18fec15a95d75153c0c9946ee3d56ccd61c3b9b3f4855c08fd4359d803beba720481534062dc584b1e26b46d2410aa6c364fb334fcd6a1a22432d2ec2c8b587ac045f0e1115cc4146904b6f51c75a5fdcd7c23ce35bd8067d9b706d028a97799f18ac356b3273090be79b8553557f0c8cedab20786dc9339721af4e00bd52e8499dda40ce4797aee71b32d1e2456f14f2ac04b9ce59fc1ba2ffcec7360d41c67fb784d8df168592cbc28c651987f339dd85097fd8eb5625f5e0fd41507392a2656f24af36d133a5d5487dcc0c7284fb3dbe88ca62713d1cbeef47ab316b1cd6c28e9d11b34bcb7050ef90250c9d02dea1ea17430391b41e6267c4d47ea8d47ffcf62ae49754352649865446f1094206f27aba3e0b12eb60d1af26d82c1af29659e259b0945237213f74f941ebc78d09ae1a126bccf26ed6c9a9bc78411a59889cc7af2f4f85e5e9ebeee27e4d234cd58d32de75a53cea563916dda9f0f5d4f16195bc2547a5a0876190cb8a9820b8d48414b2ba6d6249840bfee1516d0fb0bbf4352ccce886ce575386bcfda6ed2d93c6380cda88573a1a3528238932ecdb50dd31d2e1f319d23efa7da9cf0144791c4de46c8e26928bc998518016eb5f6db9338a093f31f2f9bae596edc7ed41ba83f786eae9554a7fe4d7d1abef6df75bca693c8d6e8b26129b122e4a0cd57ab4b4aa785877ffb2811f90f359847e5923539a1e339fe9bc34bde5dcbdaf2d1039a061c2686670dd6a2711b463c9a01fe2083f3a1b59e44a644b4c6b58506378d15f9cde6c12543c6088806651c4aaddd392d1aa7840ec652add10e011ed00ef21e5e32711f6b6fdc55febe35356b5be16a3c71a0a415583802e95bd374e01424, 0x1bb52cf1d919e6c2a7552bf57640c514e8af2941b3ab4aff924f59d5a142c5a93be0e3b0a3432d9811a8da118f2f3321f60d11a91472259e76c1f11790125aa1ee4e1a1a17aa79bc57b1b50962267dcb80423de12b2cb5b66a12befe7d78d8330408ba280a303834aa81224a202f3760f214eeed298dffbfd0658b53aa2b0f146f30db92176a21b2e906d36b5007fd4eccb0674f62312a2d959c5a6237e1ffe19720981e7ef52fb681bdbbe00527f699cdeafdfc178958fc7218080e41c70ec7f1b51a8008609de923c1c64de5583684f3e7fc9415f9e8309caf86b659ab446b9f52866426200945, 0x3c1957fa4003d442743ae756fd671d8d975af922b7d37bbaa5f24bdd8c1dd7472a11b3ec73a441063d2fa342b135514a6b27bf0acbf5a2485cd02389a55e17f9ee635c3713d486ab7186849ae48887205f87535364a829fc925c47cb982caca38b25a356ee79da6b99b0e6778671269a263d6694d7ee609225dc8d507ee064af14c4f1e01ed2340305e6, 0x1359e571dddd064175b955fad5ec31d6465f5b443ba5cc4b9f310de9957a1a5f56fa27af82da494152213cf997a8acb82a7577b3401537dd91cc363a9d857893541f097f312bbf8fc3747297ebd4a21e7751aeccd492136e3b98bd574b2c03e9f209b0fe6c473d8777be3261af77dea802f8bc7e2d0cfd4ee01b8b40e3b2b487bdba96aea38d1785bda0a86d2fc87b552bb0a36c418010adfee9ecce9c3517fb03135d3112a89851c0173f2dbd9f5a98cef351a9c759fc3e0202f3686e11a1af7bdb31f40f2b18b118d2e660bfa20d897f910ff60717e9b9c696f3f769ff4983a6025ce2d7d81e97801ba150506166856400070dd93ae8fb6e50c5616b81f616231518fbbdd24e758ddbece97843fcf3c9b33c3daff6d7ca62326f778e4a6dad80abff6f58c1bd62dcb7c559a3edd18eefc53f1eec40cbee67336624b9635f2a7127859f3a7fbfe19091411cdb5d7affd3d49c0b6315a6354740cdde5e39de3dc74f2181f050d678e7e450a609039aee1f3f71bcaf987c122d95546958873782ae3816a7f141dfab2153b1a3c583ce47ce8675047fe3c525314163973d06011f7ec2e7baf2bac31210c76c87b7fe010dbce946e0f1ebdb82756a8895b21882054f70ad0d104cf1a95052def43c57e5ad90a4bad58df0d8a7af53f19c468ed58555aad833883efd98c9a2cd87063cf787eb3bde962222f4d4ff4deb50f5ebedf22e3ef43d31444, 0x2311ff581f991d133a4918f6fa03580c3c1a3c1788263bdce1687e815918946b1e860bc73dd71b04eb7e821f562a386df54332ef99f16bd295a914457a31390237294cacbc55518fa6d59666bbeb518a8ce3b129e666a2a88ad646adc2649bfcabe04853208f63b9009435d834c23465cae228e32119d1990f61fb7b924d513d3444f77e98d139531fb6d9557c54d3bb6e7cbb9556f61477753057c78b5165a3115991debaca6fbf3c9787062803a848a8e629214a8a2d67052727de93a2dccb894df522cb13bc5fc2c487b6d9b827ed6fc3281e510ca2168e32794e6f3426ab7292d61a3df9e73ba7e33701749409c51336d8291e5678398d03d10fd889b7fb03f72c7d73f6202a029653634d0d0002515886d45535922521a05b4f90b58b242c31a04cc57f2992d0819ba5cab5b2dbdf35e17a296ec5d806c0bcb84b347a0b75c8ab4c0c485b5cc72379b5684a52315163ffe8691f943e682f689cdd4b1979212280f1b44b56e70df1a638c255a7c747edc0b25c879a1c33d88cd3a87e1ea8842e8f74f9025a627fe43110d10b291aa89e2ab2f091909d157e834282e8dbcdb78a66a2a4cfb1c7df60c57e783cedf36dc789b337c0cede3a1b27cce39ee761e046424b4bc88366cca85a0fe3faca16e2e4e341262ed3bf9f9a9cdce31112e73fc0a741c4d966b13b079aff6b154e264d26e981e8a0d49038b030e5fcd69e8e2a875559cc462b4b43d1859d640a275672dc534b1707e4afcd35bc925165df142838a96152233d57eb4d5c2475092958d0fe3354bbed010e314ef9976ef2cdce8edd29a9ea1e19ed91b88810307f7e78855a5d71bed32065dcb519a469f4aed90a29d43ae7ca045f217e290b2a228c79adb7f5d4af06b0d0b98ddccb73d81aeac549e2817de09d905e7df4cb282d22ee1efda7d2b8f0f8cf9253308780fd013542f4c72f14326df7f12245c6e25d9d5f727f46786b11359d9236681568ae01e74d50f69246f8e2b2499cd3b5ca3d2f8c11d7856ddd4d571685c8294f5703eba0a54a2e655a54baa725e800c960afcacad1d32368a5b9601c8c6b9427b5157d7f742203311db91fa2120c12332f8983e3642ba852d52ceec04d65f3857062938a672257ad51fc5d459fa2b7bcf92d7870b38e9907a3411fffe01c73be2d12d1b841d24f50dff8dfa3969f01cb6defe94af064a553a16768b48c7f4f8acfea501e2e7aae3098b9f19667d21d22284548cc8750fa72535b4ae8d9866629ee14ffc9221a30966070ff090a997fa2ae8777be1303a542ce7e53d7f07437d106cc91d95fb0ff38f84e4f5d077d9154a0dda1a6f1fa528feb772875464f7e1064e9acdf8d96bba9cb5fc14950631b8e96e9896ad73cb7567842b948f33c81c3922c634b31827536c75fbd78421497beeb4112e93985bac90f4533a77e50b5b309fdeaafa1bf1c5984ece4f5cd53353bd80e26207fcc3c493ae78a197ae0492dd021d5adce8f51e540b1ce30f789366e9adea6b4fa39e730810bad273c7a206bde0845707baddb0f438183eb825b1a69840717874b979043f239dbb55c936ff15257e94e51664c4190495984de4267d4d22d260414113f0ebf6d91bdd1e2a50001795a8ebb6674b335ca56c542c5fa8bd8e870262122b34998c871548c6ac86b79746733df025bde29e09a7ad39819212cbf02099324729a9107bf171588a3739518a3c55fd6c0dc10a1a35955453fc70f503a62db88c2f6c9026a45c41476bbfdba58f0fb75ac2dfed958d4cab44fa84db24d78a50128f5a377a5cb6cf5dfff08e05e384315cc24712510e1854ad271199431f523b342b4bb410c2259c1a4de6ffda7478a4f11fa9a7c8c906f827c62cdd3ca6ddc670a93c17577ab58ff418bc193de99d00f2f4d7c930d24e9524ce6ddfb08344d3a47e2ae4d003a1591afc722d85838f46773811056001ce3, 0x2b05173562213fdf50b43b8f14950acd8ffd6cd5faf40d7e92e52000551a109f33caa13aa22db8055cea3c70243794f8665680aa024dd06dfa5020ef3327951a74faefadb6ba09c00346, 0x3468c5e4c8adeca2f9cf73d2abc004e84d6c21cfdfd6a9528992425f03e024d5d1a2ff749b11b792e633ffe3e60ce8f42804b0222c38a6d3feb37ceff26ea837b25ede455d492c8102e7, 0xb02f7224bd2a02e3361e5cc901852cdde74975b54de40a28d6784bba814e5393aa5328711f2c415707b4ef982bcb39b1a2b91aab9f87a3ab7b64d30ff60b21169b7a86ec6749988bbad6be603790cf64741525d24102c9488c27bd44417b4000111259a601a48a44b39baec2eb047cb949db70fa0e974ca799e67cdc8f8c6f165f871304e9295a568f8233ec267dd17cde82bfe3b47aca0e26bf023efccfeb093d691f3a27e8e8c8b77d5c304b3c44bc94e3e0d246420f0816418195dc039a2f4d809ded0a2828738baaae8c50a80cd73372b4032b2b709bf69ff1b76437f7480c043e966a2b203b3e2dee41807d6a1cb494caa44a754fb442adadd49ee7d09bfba14bc0e822dbebdf6e9a1de090660681e871e6e26af8cb99a045da9f8559a79d6309ee98de62de9d332abafe7fd89d137f453453640a52bd1f80ce005104b36281bfaf94236ed5c309d366c1e4bb7580a55384447f3a42d25d81ef265fa8594f1816cdc85e039cba474775d4b2e47b3027d2e73ff056b7e0dcb76720a7e1b6b814f844087ecfb7c5a39708ba7e7ccd650fd4ba7544bd7fbf855de95abe0532bf34c10c81ffc4361ffef017c7ed8c6f3978eaacb0775e2e21c273e8f6ec0590947c402471515444922efdebbfaf292b7a53561ac32292c131323e7239756de62e4355a9ae4615966e1f311bcd786390ffc63b369974b056304eaec12538d2a6e4184b564cf79dca18fd3e9ff93ff5c8abcd84300c02fc18173a37100b3db767c20b20e907efdc1a5929176a60aed6109ee8e20e5eab964e5d4744b82690f2512ea79a39428c9cbc5a79873cc883031376db8a996249de70d14218123818c7948c247850f68b0f85048213d347a028b41ed50afde3fcdf237ec469174b6132bf800311e9b2ba445469db24f073007304163417bc6b31935eea8d7982834e8575490b710921e2646b2de0ded98e9fe231ed18c884750bde10c461efa8970c55c06568d9401096c78e70063e653df1c37b17a5aca6bb533014616ee55115d15ad8fafdb4fed28c161973c640156a53d4341900ec8e7dfe71eb6230f4a998b48313cb3a00ceec3fa2a5e4090baf988ee016637a509c93e86be1264a14274faacc36d13f1b278973824f78f2f067b46c859e28c29b71789e2eff56b58331b49b68332321c422b64cf1bcc99099a2280871eed508faad2f9d657a23693076a0f5f85eb0a6c61c5c4185b81212f442ab460e4207d5c34d6bb39c4cd837f9257e91b30708a51e70088d06447867b0dd107c10b1d29213756a72f936b010bd592e4ec0c4ce7e73d5d5191981d301f6cce3dcd2fddfdcfddf2189918b5ed48f8efde3b08ff30d5c262f592161728711724f15f3fcc4038b35f83116a2e388840580a2e4f9737446d88a5f69cb771e275075f255206aa58305496aafedabae6539eef87cdcf3aa8bd4235f84e05f9f50c7c15059cdd7578175d7f4c577df566eb16186781b0d40aa76c5c8fa80470b4d18d7ffa65f03b8090f463b26c01c27f684e75c1cec050e96f728b908c8137c4301899263774a4d51427a899023c438d60d46157b7601f29e6950b526604c7c39ed92b846a9fa07cd1de269f067ac9c4caade3e3ff4c77423547244abc8e78718cb130cc884e641edb25789c46e0db9704aa23d2f80709466d1f33135412383b5064ce776b09c3f3a4f1aaca347d0b8f5fc00b4e6c03120d724f5c502d979d0b7d69ee71396fda5df622039afc4085df3eddd7f97a8a12c98af21b882b09535a9b842f329b6be40882563da1dddae181a4feeecc92d8bb8559e93b8294c4bdd984cd9be9c8a4d12525cf9918a527b8cdd82aafbfb17107c9c60fcb4f0b8b075a78d85897a4e75f31fe51ebc0ece31579def97a5075428a3045d7b214c77d11a983edeb212e18fe231d0a5267fe4e1a0a17d4a13af1ff0553ae48e552c548a989a9e3d28a88a3056331edf7d0f60853288d91e92f69611f755c7f10b760c61616eae99b624994d0c4fc23ec05a13f82c68cad168a00abf364954714edecfff2e27591bbad0d4ba1933af1905c08dfb896f8149a14b3beda1417ac68b5b8aca894e78056d85fab75db7177dfba535a21a8ddbad33b7e1169ba17e0ca90a5adfcc70b7f3d5c879bd0e7503271a3be273f6d2255fbded90458bfb67d49834e53859fbc704c5c0819ecbe36a098bd42b26540b1e35fdc0fda3fd69cd907d73bdfd4d4cf1949e31f30370ebf9fd0bcc693bc75eae5eb5d7744a1b8ed3dfee9a2092005ca57ba7a3235e070b4bfbc76340ae2cb142a103f9a17223f9041d03d325597c0ec29092a549d663e28f6f33859daadfec405847c34cc7ea851ea21283240bf1a1c1d2930b860bce2ade2d8e8992ac67d9226f516dbe1099c25a0f8a8defbb2825bd3fd679567e7f9edbc627b42da96480290be067674b030c7c418e6b70b09ddef0afe208a9c15f59a3f530ba306acb017c92ac2ed8aab81c83, 0xa13d91171889b8291688070063e8c9378548d34908e13c3c19d42a7c4cb2270b8bdb8da3f0369d12d18b95646bd8b737b1ba62be8f3c3d927fc0fdf792e1576114d25a5f68cf78506c22cee571dba2dc9b9f464acc8a0eb124cdafef79c11840195d8321696535126db648b04f58bf27ddb049ecc5855cd3ada4caee5fd55fab60ed520994db99d9d7d9b1bf773cc2c8f89941c5d37cd9106df39245cb505212be889bd0c4f24283b197d81cf416c8b32803194e0e9f228bec8c63ace48c37e2c7178acfa4212f4cd3f2d78fb8c4e2ec61c7e1d0afc277789ec934038d07a9b33143817b5f1c09c9a8e77f89c074c690887d218ee97dab1eb000a9f7bf85a3990e3dc9f39992d2e344287db86ecccb5af58862a4759acb75a157b78dda042922c08edadaf2efe838fd0b7e115f4b7018af3555b4eb1ce998fce300c36309109220a6ae82d0cd93106758eee81eea920813e2ba63a8b6816b94d9b6218a118c1cbf8d189f3b729ddca7fc6bf3557f3f081467c13b2bb84219b46a35d2b142bb8421186f2641757bd3753a6da2a2e388b92378c086642396633be6c12c9ee41b8326b967a84a0d0fe32c073824beaf18a55f180f715eb9b7e753e4056d3307e985df961ac86dbd5fc43aed56757bfd89ad57013881492dd3ce17e5201ddfadb8e1e37e24d75c30a09cd18b6c1f246b33288438c08dba33f456db853d5a627f5f98cf73ab7278bc08e6c95d1aac70e6a5ca4b60d92b9287300278b2fc996bb338ddd359b60062be9c59af99bbafb46d9284dcdd82e327293ccbb36b30da324aceda39543cc29c1b9a3eb69324dd74992b401784abbda6315208ee1c83ddcb27204a6c1fa0086f24035a848f7825082ff582fcc78ed2d3ba7d1c255464dee2c49fe61caa2a823cd709dc263b7b1ad2dc86aca8224a47291f6e0ba5a71f8801a15960f39c33fe19a8003f29d6d2f874ae70fb367cdad620d45857e259e1b429043807f3f9fa93f7029cff89d05b3badeab8199e766b27e95c12ce0af83c13ab9daaff7c848ab4d9b87d8ed323cba689c835dcfca46b57027548748a4a473d329fb361a81bff605a1ac806fbd3898bc43828158830e481c142aeb32e9b88dad7c1ebc6b6ddd76d04f36bb62275631599f9dad953b53291b14b8948112820b1a07c51e18226d655e6710a22c880f273f3bd6e071e37dcf8be85d9e2495de9738e27fe089c4ca1993d9d319788e69abdbf4529fb32cfe970cca7cfc0d0fd4d9d79e5b91a3eeff799c4166cd2456da7585884ee2a54cc5423074f121e7123b95df0a7a243a83f45fc460c0bd39fceb36f957cb671fcd66e9298d4760d6f601644, 0x4bc02dfcb5bde9bb650580283dea47956937500b9d7604252ff4c49052eb92c3627c94a9a44e2bd34a3e9b7c64de28b3db573568a990ae8642dfca702baa494109651dfedc514518c251e75fc880a3fd4143dc254e460d74cc3efbe2fa060b28c3eced10031e7ba3a86610b1e6606791cae3a60519d75ccb9f36f1376c4aa64cf019211250aaaab0eef55dd2637397045dd36dfd991b29e6e39f3d2def7355b70646978bee4d70f8357c3ace7f9ba9d2469d81016d6ad33398a26b8f97348cc00806, 0x1565079d74d7e4989e997dc6e9474c4fe238b6353efadb7d164486b1a0ade9a25e48ec3599a86c46e2cc9f351fc45293605c1d8cef8cae7f439e5e150a4c45399b27e4490d6a1361b3494ebd79f922ccd43c77302023e38c760e810af95ff3a4fd7d84572005847583ed46653db4514db7d68af4cdc3318e6e79976267efb014858208e2aa16678577e173dc09820587, 0x4fbf53db4efd54fd0ac9cac336fd05256c6a21b0eb940d127d99ace612a712a22824af0fb5340ba8f222c7ec16a18c3a8c4a0cd3812d1427a6d9718f659af1363cd9fe64fff000ccbbca712aa2a84e0cfcdc5ec39193b23c059aac99ffcd208846d05dc5a7d76f3606149db3e19779004bd205584abd6069546b506e14bfee433034996fa7007793c9e847f377ca3d84a247b1d73cbcf8dbc0a50a055771f2e96619cb701a8338062d02f6946d93a6f2b18d7d1c88edf04cd435f3fe758ab478452d03ac6e1ed63fea92752b8af270d70e59ff6af4b3fe109b4b9516353a33a0115a311bdee34dae360ef008aa893c63bac2c0c2ce8fdadfa15abba1e54fb7497801cf17de51d665ecdd89036f8d90e264aa258a468219925360ae5c4d477c30cb09e06b3e5769135a79aa6108539698fc2285432f487dc116822c1d6490c5f866e1e57698bd310893fc4e6b05c339d477bdfa8aeac465004c8fad1886fe9dcce91aba444f89d0da992a9f5e53a8eef918128b4d6eb111d238167016bf5e42bdf622bb61bd185421f10aa2eddc2706cade88640aef4e65f15d48390b1dafd177310a5bbc294127410eb18efdeb3013451934b8c2d16e42e681d40bd3eeda519e584cc0204a1ef65da6de1f16361f61d8d2f2fed32ab336c71c1f7f5f1fa135cc8bf3569b01a05e4eec99f1294ffb0770bdc96b26119b6799c36f79b17a86a19acf2839dc06fe8f009debba838c6326cbc4338dbfe637dc29a85f227b220c3c09175018811de3107608a093721444, 0x4ba8b83e7e30a7cd36e2953dd2d66787eae0e74f2d0cac7e672c7a6cc8bc361cbe9157209e0514169ffcbe9f4d06e238f45402e7d11f9d1027e5fb53e718cae1035101532d702267ad3c0cd19e42f6efd2a7b99fed50e07dca4a58bc3b3e1c331b42172ebfaaac6ad70013311e6c066ece9ddba769f960dfb9f72672ef294e650aa9fe27de729163743a7e8064b962f63c9d2ab6dfe20685, 0x1162d16ff34571f9cf8c296812007924943247cce9e8a61022dfbd5136ad15f34a76eb62811bc0ac50473b31fc6ee4743205f19cc1d037ba2d6a357bba3e4c46acf5ffd66692ac807d80446c77bdf034568d5681d6849ce10b20d51464999bdbe814f3501bb641294e06190eae01639523dacfed0bd796f736fb3e136bc4b3c8efc70bb7898af9271b1615ed6d5b354491127c6352df5773c7459c9ff0b4a0860e01dc040bceab0e81f8c32184d8c3b571356161e87e5d8eba5797a77110b44c0c1757ab3cb7e43bc5ee061de9877b74cf367cc36f5e299b092931e7cd55830af9b7f9a57b41e1a90d4a492a80d602c71c008e6, 0x14b1b7a0949a63f878e19afeb98e40cc00482025e417a85cfc6524dd3271b940771a9807299f70255bf0a0202af22cd19c075fc8b1f0e3df7c3ed1943be26db38378057b598a73314db15838b467617d6650263b328a990434003c5, 0x58f4fdcc39b7e9cec3aa56e6ce6b80d9e30962628fabb698dcd50410106, 0x23f8c19070a9d5634bc3768daea1ac1a28e758be7d8adae978ff4c12755a9adbc33dc5ac84906c08edd4dfd2a02009576691473bf49935dc462797bf732720a1d507e48aa7b3d7c103c1aa73b5109d022aa370651f1d93efca1e921e00b621f03194ca6c9bd19a46c80b004d6fd1ef82a44949bff8d26a00023723f0d760c06196d4636871b34a855bd865ae2d81742ef446b421360c27ec95a88c62d88ffd7e037af74da9ab7215796ad35aabf56408e265ff0b3292e87cd80812eef1eecec06887572fdafb36a057eed25d4e47616ddb1b7199f31eedfc1de2e80724dc879045153a3a6c93c193e5003bbb638accd4a01a79fb5b248d84ee45d7738091962965ec4987d5667f6aca8b7dc372c58102bf3f66cc706806910ce8c8e7b4a006211ae7e691a822fa922282c89919c113e0d7c5d6edc36ef2453e71a0e0f8981f8af87856d309361cb1ff2e90f54f6dc757dc8e40d4aa82bee67dc8f71784a7dc3275a0e63ef2ce5e99b01d66d573346c148b5c723d1f2daae69bdff14dcee397908f448571d37a1486a7fa74b1c12aec6926d6533b1bf60fa2481dff165415dcc3e683f464bf5276ca40ad6a1cc9cd076ba336915867c84cb1217d7fa43d342044129dede8df250d9d57cc107a5e52fade92a61aedfb0651ac3cba413f569f77ff9e7c8ff6a549f427d579f9f7482cd02924f32f3f46cc89c66668b298f962e6935dad1068eefd719094b2e202f27aa789429e5ff2b71ed33768daf81dc4f5fade6154854b51f67a2348cf89eb25ad3fecd9edac30e42ea4454e77b5074b14b8eb554fd92902d6d18477ab9d07e144ba82a2aef9ac1b16301b6157f29c09ef5ba9541bdce1cff6a68e8142856faf83bd8c2efbff2371f882f4ffef76de186923dcddd7bfcd2a318f9fee8112a4f418b908e8ff8fa5aae779e61cf2a5d3b991503129e169a2984f2865bb8a7c884778d46083ddd91e1131482a4beeb43cb47057ed3a82a4a1ef83f7e39fc376a372ff90402d158f225886f3fbfcb703541efa07021eadc0a181b760ae48c55ed44344db1734d5ed8073151f6c2c44e8d0e0636c728baa0b9ad5aba184ef3c12016baa2690f064947cfe813f5fa3687128df8de738e5e54434e04977119850851b40ea2a0afcae35fe91e3cfc5c3a75d50357c96ae89e41b9da73880ec9aa7f5413f22789b61bc910d42291c54a7ef1bd6b24da7c31d48011577c75fdb1d2ded00bd4e45187f25663336c15a03476bc67dcf5038a30b1996cfebd6b9b639ad5f7b3f61b35c226de3b7fd7bd9620c73d570ef21f8dfeb684517a417345c4c9ebe0343f52c24abad8288c4e8b01f1053dbbc12485eb74a4273fadd4142234f85e34a66a3944ac7ed31f1017d248107533002b0bd782a881353f3fd87f8e7361a38dee7ee1a545b75768a04e1180fb2f0761bcec02027f15d64058de3b4282489fadafb91b8a60086672d752200520e6470bdb0609189d657ed7d5c8dd2e65de96faae34a9df0f31f2d0f51c6be65c6f994ea13d13ddf09be10648d51fcfbc0bb7f3b262691110469826ec6384e54b081d8714f0957a2e18a3932ce89bce99a7324ea4ef9bdeb199427b747adde69a5d20b25720a74a968d1758f9a818860a83680f9879d5bcef741a6e29152d295bf35d919e9f73daaf5b66c628482a23c4395692b1d39b5f0e114601e23, 0x1ebd5b885cce2251b15cc5c11a7415b62ce6477545595995fdc20f859f84be13623f4d4b6d247bec0361116a687459daac501342e598feda468378b86d7c29c12b2baf9c55e2cfb3445c07baded438100725aba99438740fc13749e15a704246ee469aff54b73779c4b3504c7b832fa49005ddd0815565ed922de7787f469938aac8deaa58609e11cf85c644d2affaec39dfc7f306b4ce5a7000faa6e364247268c969ddc3b2ee0221c22148e10c486c2fab747234c3a07cc7ab87e727b2e2e7ef94c82b2e0ff2d94bbd52993e9eec97800a4633d03269c5c2995bbf8b1226d9810c9a99a7e1310952e84e58527607c9e2ed11ee9121452d9b393883fa4e414fbcee90c5df5254bf939c4587a14b532d34ada5fe2727dd9a14fc9b02985a11077e56ef896cd013f9eaa00960c33a8e36ab0f2e085bb08796942ab1c7c0bc646f87c682d7e59486f935d23a93446422c0ed51059c771a52ab432f979fbf5bbe2f46772320c29023245af34d255ea96dde2237f167c53621e5b29f19095a470f1e846ec11c1ca0e533c6a556089b1ff823ad414d6d700cbad812958b51c60b0ad33ea3bb0b2ba2a0b734eeb50c23c1fb0419dbb09dff5046e87fd8ad0237141260af0c23bc874951086644e32391be15c10fabcbaa2abcbf70c216e2cc1ea80629fd20d228252e4c5ed7d484dafaf815d4e651b9da732a3c7a681d0a984f662f5c6cb9e547dddda92089d5894383d0d87369bcdcce1b56c30ad2603a2bfd89c6326174a110b30f70c7b21330c358a74ad5d23c8a5908fb7c33f7ceb41063d2899358a3d3ffc96d4405fef03fd4f24c5756f19591f06f0460795e464dd6cd0724d4a6ffa999a1279e0350cb11abff7ef23f4f821caa0325628626767567216a861f446d95c36cfedcb5d45d9f391237e8ea178f3db8fc17a7dc085a082ff98027e1d8dadf8c1906f584f49136955c6fdb488853332858cca7984ab930fc4605c4e781d9550c83d5d4669483eabc125661fe6f770f9bb58b769d16c609f9cb4afcbadbde698f8179a379302233be48c14c4b733bd2caf3b8f5e903790f3549525134e0b5e86da31df3e7bb0d90889f2fcf7eed5fac52bbcbaf5bbb206eb78ed47f19c1054fffb44319df2e912916c4745206d507860de35884a4a2c29a3b61e477e801ec1505c460e29732d27ed272f5785efe754ba47c4e4c23bb6e5d04f708495fce8fa385ce41eee4f65dcf37430187a7698391f2f645889380c3c25a958fb30e628f5455b0976987c8435631f0c0a2b66575269d1ad15e728be6b33484d85602d3b1d7b8c9da010653f4f696bf19ef8e1c1c41c5e4bcec3c1f6f8090d84c7f3a8efea500fd8e350e25a2908dd013b61a498821c4c29b19156f3c3af0b138dae28d43dbea67a2f73f6867638a1e4b851aaeb2c157b54019435116d07be0ffcb581a3c4eba579621848d979af35ef6a16ec4067153dd34515f29bad9bb0e95a1ff2fc35b7e5c2d538d082540ae29725e2eb48cc0e538cf592599b6890f3ced244ed07e38502eba92a8690b72f0258452094f2bc1d54b1122cb43cc6951f871b4ec71de9fb5c60b53053a92ed95de7d57a529a2ea7ba4f8365b8fa64d5d2a939a6a45a682b97b20e60da4f274eab6f1817e294bc590b26516bf70b45dc96312c3c17ac61224727fc0dad32a49466433b511e7e076bc0591d9ae6a13f2baf329b6aabf8b4bda6090b0ad522504fb067156a1765610e92844f779695b951cd13fa90e0671de92a692c8c63e4430c34af66969c2fb322d8bcfe76d16126036d569e2a90c02054cc644137468b849bcf1c6f932e37a658ea090a57cf0f9d6fe4a029cfa50bfeeec2a2ce6f22c3f25a8dfa6307d4b5a5b59d4dd7473430c432fa738d49c23ea7adab50ff83cc5f526fab7313e755e7d624943559bc8265b856ef68ea49b49f96fdf2260a15e76b841c5297341909ab75e01787a90c5a5bbae17e257b30ba942c08b53e0ab54aa0185b0b20327a64db5b48d0985369ef1342f9c7c65c90abcf66c6253bc5aed099d64be1bf74e287628f2b2d73eaef9eaeb79b72b126ce1a06b99be81e9f6f1e32f51f530d90b45821e4e28c52613cbd2e784dc81f705ca188b57db44b6c524fc7973b136d979f42a6d61c924eb351d62e18754080d1d16da79b52d9f17428bf1d9dc3c37cd0cf230b9008406da7db0a991fcc23e11ca91976bbeb971a83f5df6da1afceef69e896cf0660df4bf5961fcca714ae198e8a4332efcf2527c427e1e9e9f50deef2c6bfce80dbecddc33ef91fc113d93db3b02c286be8bbc19a8c2a3d5208dad5a91696ca417ebec6bd159b66e96938d2be381edd1c204b49f4d1ab8676e6a64ef49966c8be2d567087511445f86e90d3ef6fa990d7623156dca1525e9b7ce28c041f733b0b34ac9f3a177e80e6b41e40149a582affed9957373ef6f6eae55e0ac3fdf6753f01dc6384c80d6dc446f41bacedb01cf65f3f97abcbaf9c17550c6f4674bf31cfba0f7ab012a512331ea3e72a757b567774f6ace6551702243, 0x398faf8dbe5e175c43eff5a1844c8230eb35650c229621a73a875d2c07d83e71f4dd857b26e4790b4267042b78f48513c473f1c98b7b551f52aa8c9ee38f83b324dd841f84ca0625332cdb70b811c67a08cf37bb904a627e58fa1d3ca3072c3b337b2d27d815b4ee1479dec87f9ee28bdae3cbc70c0f3ae61c7a70dd0c824e541b8aaf1e2853a0b2417b786bad47370777735124041fd0606663cf1b64ac02a8bd4a90b6593698a78640fc72a1263fb6edbd66355fbb809ae7c3db601bd64d340a8e9e2d33b3271bdd29cf25c04e62f07f2b92a3c43ff35ae01839eb05fe0b4a5ba08b8681fff4270d31c7675f14dea07433c176e8fd784b8d2e2139ee1e218fc581415dd2f744dadf00516e8573d542d155a33170876b01f23e990eb9f18b1842ab93ed9f4ab5204d63741d8f48a4015d29d8512197956e6e6b7dc8db7732953788618aaf1104ee1f4ce65b6c9a3364fe1df0ec01980ed5b44dfa8dc8e2b8b164cb825c2bcbe4d7dabb17595ba4b28c5cfb23c57770df5bc7f0e1cd0a40c97c4622a2c6136f5754d0e9f191c968f97c1bf0e3b72ccc7f048117bd4d55b3ca05689c0e0a03cc505b99ceb2694878d3457a7bb05e8ac7512e58cc72597977a61b5b9c74767d41019c62fecdef1cfd318539d1ac816eccf2088b355b9a806192f38cc807a01797480b6710b0d55ce83cf4b6c4d98452dda346937052641f0143d0eee71e33ac9f63a1c2905864b6b67698512062ebde2c3b64a55d48a4255e1b135e3686cd37ac624adb72c1e119202057cf29f40673bff6743d621722a5c3d367de30e7e448ebc1c664559c645151a95cc5620a7b7131b73b3d2f9779ba828a8fdc71e365181c5f12fdb43123a63cda24cb301f41ebc0297b11632c269852ac2ba7d201c1b5b3b0665593417fe83329af1c66add701c607fa656afcf873446a7bfee812a3a68f49a197a09222557209c75465fde94f38abbc97985dda923f43bd243d08ce8192d3a715ead29576bdae81d72d2dc7f795692c7272ca860654559a6b54eb4cf9d1c037de7ec73572891a780f6a2c78fa481a1de8a404b6688a6f3152d7ac6d10af17298dab831c15a39677212eb37deb28b14c454264198f45b0aa141054a0e359047524cc3b994cedaf021a6ce0fd43abcdd3365fc0928b6f66057280a0fb7d4964fc4727917dfaf303f87cc4bf8f180731351fa29a2de712b79a67e0a8313bdc1ddb12d7bae4c63800bc1cac39edb80ce37a8657f7d2e838154cde79e8dd69ab06b365b9913f171a1d0c35be23700f6217f6a5d427c1f81944b053fde5a171701fe81c37ed285f79ede20c1fa88d543f967661cda1af50b28c0737fc03338847defd5481f72f846662c356278f3886603c941bbd12001ed85493c64e29859af793cc94ee7250e38b890d3f578a0ab57f096321656ee2ff7307845c603cb785dc5f4683b5bdf8c15418384dd28656435a39408a14a273d459b6b075135a2928172e0d83693a2eab000ed3467fea1a961ed483d0f2d83fe6e8df1111fac31b293add0ce6ff2384da294fa4d732bb83782cf4b30de949d404268fca31cad25bca0680d9bd7529a8f4e4157276ef139ba584d6e1b2dcdabbc2e5c2c6bf99d22c42e0c8a3fa956514d064836b80a695281fb1032c2ced642a2551fe7e91fcd8044446b49bd95bbb1f7eeb0c79da89c7442b9729c7a2c5b4656aa41e14c07880781f2117ca3fa542f79611d250df70194880739c6456ff439d96531b6092d4949743307d1e404ee9d939b1145762233ee08085473784223808bdf9d061dc095a0e3d3bdd02880ce4f70064a6faf07f83167e50893f790b6f1cd498fa549835bbc9d3ab86e4c805a425d40894dda0bcede56014ddadeb054d45ea55d1c3b95263118eccf45b0ba480932edc27d693136c8a3ae86e5602abe9d52008cb2ccaa670947d1eace1754a670ecb2a461174f7c733c04bb916e1885f3a9d277ae14b4d2f32ecb1762a99a3ac75ce18807fac01dca1ea24df39ca5470e84ad12b525ece0ea98935e0994bc690d3d38c07ed5c610984d1f43de1892fbca719090c01b8ff5c6711ea18c4fb096a13b7ae52c187139cc7af2e16bdb7f95b9287f8fe480ead083fdda3391a8697e461ca374f99d96ea84b3163754c33aba41d4259baf5f3f7a608c742f8fe6d832e3a69f0ac68a71de6ce0c2026551c745f5e5b63ab8436c8c7463ce0e3f527c1799baee94ca8a02b863059a1a3b0a6708afc082c2f6cd92a70ed293e633a95673e840fe71aa86c3ac563d0e80509304bee71472f001b962663a64142f32be16ccbcc9675617b744da2c6635cc62548a5423396ceed8ba6a62189928abdf089d8e34c6a6886f56999ef8a892ead0c26a5f92fac018a41a16e47ec1b3f42a08473e6dfaa7c5a486eac5f280fdc7d1b71db64945d9221397de2f388129bfc94da2085d30851d175eae1b0a5b0a053e5a6b519e05785f2e1078826a0a5426da69985b35753e179e352afb4033131d5951df0e0a3a05f3cffcdc1c1fa3556d142995487284370bbbea73b82583, 0xdf56a7c5deaa3e50daf787971a65b33a6722a7a4b3b665e37375732739ca7e439dc0f4ca394aa29dbe0b31d084332a3300bdf2ddce7193e985b48f0f57deb545779ea95d1ecd13f36cbffe13632480a750908aadd733f5102045e284b94cdf61b34e230d3e590d40e0d0bdff3125c3fabfff310462af4c10c0f83c2826b31ac557644dd7b6f63a9400b94dcc50071658da9001f052cf1c96df162aac813e94b1433852d2c3a32ebd81a8459479f1b49840c7de32745fba2d09cab2f1ab9318727f12423353626ad6d09ee7618fce1a7f8a6b287c0d4a9944d65409203b82f1c6367174d2eb893411503e7b153947c2d0fa89347860a8ad2cc2a612ce604d9bdd73d0012389294116bb37e34fc365c23b725df66967c4571da2c638e5918a0a1eedff9583ff15b4d1e2c20d98216d4e547e39e2a8bee7ac05702045d4fb0703e20c46de30cde88a1b90203a4d7a9a1f1a8b46b8294494e2783b7f9eb08c5daaab66ae4dbe853cb10592622fa056ffed6c8aaffcd468992852ae20700fb91bd125ebd4ea86e6af39a8b29b6ac3bd7b4135f618cda3f2e98dbabcbfe9c8a8ffec17504ae4fa4c9d8ac180ced6b67e13130e5adc2fd50305745ad485e9557b21d4fbfc91593e139107ff1630c49d072158853df4ff32e5c555fc675301b4353f4a0463fa7308abca2e416ae438b5184adf6028e5cd207a857d3f405ca6c1936306112396053bc4fc579946186731519e85123659f738627298aa109e638248b0e0131bd5ab4a235c7282b61a366e699902ea6f0ed2a8dbfef6aec232e38905649d76e82ba35155f1c1a741e8ad70ba5374198067d5598105919b501363fcdf16d3dbfc0b945d5830ec34e3820bf4de307c4a6cbc673e2bcb1c8cc81009db535326ffc38b07e9ba001e2ad3348dd993771039125081db5354a1524077b6f9ec8e12eb6b59e334541272cc0a0bf16ac0ddb450c5726e4695fa852b57e79c25c72a79afc762eddd6d0559079d759f41da8f1aacc1751d7245a4983526cc505c354702e7d68ea04d16c3b014213acd477b42342bb2cab2d11f0342bede53d6dd4d36d2c5d74cea777b94e9136ae9cf308b1a7d02d89dfbbb745cee57a34837bd83a8828eeca2a12a6d9aa4b0e2f71ded328dfcfc7d1da6758c660034464c52514ed8eaea4be1e1d22b583b176a5611752e057153c80fbde6fdad17374b40b4eb6d9e99d344a051bbdcdf341f943e10a63124cfe8899817371c0264c29dab502072bf4428d7a07638069924b35e89ff4a9cd19e88b61490826aa1fbb5c9697a4e3660b14881e1d30b8dab90dbfb8409a1833d9ed74671b1f5c367899d78f285174421d606ba6cd4817f5c20b1563ee6fd117b8fd33f8ca36848ad86d41f67f0e4f993d527b72b748f2c77e230103380924deaf0da2edad19d10e362bcec292894487cbf34ab774dd0d34cc517199d4cb8ce3c87371dcc2e1e9fb74e0c9482b6a11c9f9095b33e587444c459893b9328dbcab1ef68a0e13b6f639ebfa97a842a8b17b36b9423bf9ee3775e5c483b7904ffb1152b47820ec24102b3a59313595f621a2841ab7eba37ad7eeee37b0cb6d612fd7ef4230015983fbc76f1a7e6b6a3f97b8759959f9abb6c0ecdae7a5c2eae1f8c2aaf8660e56606bccfd30f0f1e7a0bfe494e7dcbb797095b673c51456bed9bf6a634625f98bc5574576b922dbd0faa730a69840c38bcd6203fe1f3c571c1f9085756fd111423bdb6a820effb2bb91dd832e2, 0xaa66dfa9060f3e2ec53e3fca0671f05b14a88f2f2d482055287e5ce534255b9d61d514a3845712d44dc5c2c3096b157eff372fb8dc0dd60214f13af87fce2b2e2557981488735ade00c64a4ef3da550ba6c33612042ee9af124bfae80678ff74d9b22c064e8bdc1d51e941bec161cefb60aaec83bd38e32c20f02da367744b77e08c4d57fea97d2dde7d6e767cb3805f98bdd77e5edda2885259225ce0d64c1c018375be6cb75f00811ce9610efaa38be6a168fe0b8f856b0250396b35b9611dc9f760f6b79cad27e63b0b10b0345047dafbe1ecd518ee657a726c5562517957ba93ec7168c277a9d0463b1a74a4c5956a9cd58d60606f82054d4043a0c7e20b05, 0x5565bf4e425dbe8a8d648ed3d68917ace4750cbbd403ec34a9a7e4bfd9e442fa24c9380b0ef05d28d647678ddf97bead1d929a676f8db3ced51947ebfaf31805153422d6821e89c9c5967c66d0b37ad8758b1c1be6e5125006386b1bc2f2618d59dc4903825748b9d0cfa987bda58337a0ac652284535c19194a1fe0c3de88d586d5607ded8d18a20738ece9bf88286c396315cdfffbc26649571b72281b13879c683aa5357581e66369667afd160d524299a7eae5440da4ef0c90e0597ab63b5b7413868523046a7d30e67df23e61baef2fa033c6fe4104ea8f3b7a08a441dc4987b06231138dce2fdb401a4592e671a7d4417e3507d02862edc2cce7e41fac6874b5d5301b75fb8bad91ec4b3f7dab7f26ed1c2c8fd6e6c5a6ff8bbe8eb2b7f77a2ed3690c52abc487db6f83d9977e327f36e2663212f2ca383ef5a7b887c73fffdd24273cf21fec8031f8cdf30f6094783255a028f2132ba20a0bc5db30f925f1b6710105133506294708d1dae36d50dfc19ab5f5f819d9100ce3d9218ff323bcbe48dd93836dc20569b0685edbda0e02e55c14248db77775a35eab46d267754096916dab92c8ea2bcfadb12b5f3e4d706ac2d00b7c75e9efbb4229c950825e7fa5b4f6d61fae493259112b223a810a1b78ce484cbaf109fd8acab48e4b4638ea632f7b3dd67771c544201d742ee9022fdc98985277f2174bc198ed4187d9c5878e179d3dcd1d79093ddc4d001c312f0dec1ec08b8e8bee742ca0b3f1d5758e243f8f748e097d4aeb1bcc9e1300cf1ee10d97911da7a92663afe81027a8fcbf37487c52317babb58ac9581cef4849173f214ccb782325dbc28084e8e9a161c0d67c99557e44e7f604e6256d2a5275708f396e7c9b8be4783bb717b1f6839942ac27e0ff3b955b57babb5c16a5a834979231aec03c1d563afe640cd89fc5df3cc54b89fbcc7c91aa09fb5d6cea2d012f314498ab52683e0f9b26c54ad469c4ad25c80a6565241d6461e806d5aef32f8029bef10901d42e7e7ee8efb0c8d9c706969db8c768da8c12ca3724d5f9997e5e9af7553ed4292a87f8eedfe88326db6fc8c57f400f715f34ef7ef49fb51a90d4c0b5e23fe36afee25aca7df6904affc4c6e11819764540c71821dccb0d236199d6c7f66b90a5e07c97b124374106891644c3462fb1eb26c5e9892b5587daa560c174df4495ea466aa52815418d9f63d0d279aa74ab2c5d65c8435d544bd8a177aa68610a82a6ce6de7cc83230031caa1c80f4b6f39ca3111ea288d3d6f595ade8e69690588b5128f44468ee09fac0757764e120d05666082e004c28405307a9ca3f860af978fc39d2488319cde5e357b7e96ac12ff7c4a7fe62eeb97930decd976a2c76961c0d822dad35c757d84cd5aa8ffc7dbd90c8a38a8fa4266874c3a39f74ec99783033723d66cc8649a45ba208dfa613915bfd232567fdb4fb14fba347ab37dce5bd9a346995c67c7122a749cdf2eecc84eef9e5a2cbebc34014cf26406d8105e9885772737a4d6e99247239bedd9fb55dda8f021ce30b9a6be4da0dc8ee77411bdc7d830d58d93b9c35156b2198836b7840bd6bb72e6eea5f41a1b92dc473ad7316cd94cf3050287f7505053e887549c2260971f0a36b1e5b0fb40254766cef84466de6163d31dcdc9c6cde50ee4a345835b9a9c3855b7b11b5ae94f811484485988394aa3d38778d31ec1b5373277c8dab8789d90c62dfb49183124286625fe77ec7dbec55c79ea52a299fe8853ddf76b4ee78679c74832703e2d79260bdb2713e55e34c94c0714d3d344f5fab6a8ef91ed360b8bbba4cbf1824dfcd16d11c96726e46ffb66d798dd455744a7f5288d8f865e5de5d81c665afc2f8cf65b55cf8a8c3befec8dd97e808a05f46eb39102f8d6729a1899c7208a546a3dd30ded83128c5e40cc045254d593a29fe92404b677173b0db194e3610f255cea36845137676398a1f4a7bd53fd0bc07d8707f40e2e5347e59ec77b2499faa26da3c3aff2a2393f68e8ab7d60f18d4baa17cfa0d90d63867d2493d35f25bd503954b39899681681fbe8b02e8633f468911d94e8deb04be229e430d6da02247234c8c21d42db62276f0ea2f173368927cbda8c4558ed92371631480d71e4e2b3fbb6310b8c98a7dfb4db8404588ba1258b380f715722015ddebad16fc10b9889a15bec7cdd4b25b35c0d4bf7a6af0a129bb71f53a429e44be2dd709b91d681f04f10e6e1fc362177e8a4c1e990d4c95b792d885c93ae3ded56b01d1359ee54730b6bc0c2d4cc21506f0aca78c61472644c55b5916ea665dba87e4fd8f5eef1ed329db9ef4468e4b2cf6d0b5cbfa718210b515909183dc3fd00128a72ef8f6d0e5a0e0e824a3, 0x1a38f520ea5cb1ac09154c1a8bcbf6512d4f9be56924c9bb40175df4c82d99a9212badb4ca3cd1527693e087f802a74dfc08e166a396ec82382111d2f53b94c04f7194e54009b180eb7dc782375c00b945a007c8c18bde6430d0e58fceb90ae477258cd8a840e7b25cad90b0b951031de3ad462ee076c50df64f170288af20d1b197777080f4272d1a353835aabee663a9940cd3faf9601e89fefa2f6feba3286c126b1dc1577907251265a42e7f2c90c281689244e00805, 0xa7702eb008a777de91fddba9f99716f5617af50351b40d66883f96fdd4c311145a42476724bfcc6296a15ed18255e5b50ea005b31c068adae7af60d7bca09d3458dbf925981738d57e8b5eead8639f591d140340005e38b6cc2d97e1aca3ebc419fd81cd30b4ba4c0c9622b44f25dfdab245ec7f7f8976ae3a2c13b9257f2cbb1d2741b1706360a1033c5716f8b81c7227bf77a31d304988b97ee76126bc70980823919e750de115558649d25f4a5b8aa69b38c3be21b9cb4b86c8141d619a638b92476197afea9f87b2f33cee889e05ba52c34d175321c8012ee831ffae18d898b6287aca8e59dbd0f9e56f3376baf5faba080b7e50169abd385a76c7f2cc51f5ef9313b4cff1549d1e9c37bd3fc1dd35bde9fd1f462c8ed0b6ea607a4a8d0a6dc8328591996c0a5d61a75d764d5001073534556294cb86d4de0d44a18bc5e86119f7c9519d02b605436253e0daf9f1612329861b09326169504d4aa1ab5955cb37e433237c1ac5c1e8dbaadf41c5f96309dabbcd89237ff8376d4a01184, 0x6053d3afd51a9572ad982f0b12fc75b77b3925fc926bab9723777c8e6bdb08f2218cc53536a3667d3fe24f2250cef5f431376b41c3bd1030d7191b05fb325215b2ab200b233d898484eefdbac14b8971fb35e0587b76a9fbe1e0668b2386d31781d7b9f925a073567d1c9eb8652853d0f275443d6da4d997bf580845c5ad70cfcddf40a074a3fa097cc684d13b7592979cc21016c934669351e46dd9b00f0689a260823441a3e604fbaa5816ed8cc432d22988874d9d8d0905794080962c787692f06ec9e9bc0afa7a65024d6c6c99aaac906e21593b195e658c02400aa01dcdada687485b60ed28bca53b3506ca5ebbeca7f8c3a4c326ccb214e2b84929b6163bc050332efde54474c9c18b7d4032269177c8423ba50ed88256ea68596a0243781352c1b4b70315f8fddbac28eaea27cc45d0ee83ae2f329101f33b861591968289681173d9f0b819da59cbac4ecd8b6edb846403fcb0698cc37d8cc7036d70944417282aee2554ac54f2fba0c72de98cfe307254816d4a008c3f9c6ae9adc63d700894ad5ba53401184, 0x3460920afe4e250dc1f4a044d943ab21ea6beb0095e9b7e0d3f522c8b3019de95d9b74d55e360be741d1bd9ed1e1da15c38b4e6f805327aec4b641f7c2487db5b1391129f4b333595d5d1c9bfe37e2db4d2eca1e79dcac0cae0b5cbd6fc824b6f8b4e9b02be68041345f9dae9800487, 0x2235a05302984e5ab514009c39fcbff20b1777fb19911a917ef37719ee7743e991b042b9a8823b8f819282cc3929e19dacdf79def931f7aef76ff3cc54a6eed26b8b70bf0744601d086c6098b90da963bfcd66df502f2bc1630ef6d5905f2bdadd9614a3d98f14169962c379cdddf5279ec5bf65c8423b101eb7308d0088ab744d3139f20b4742f5288d5da0a00645, 0x34d6885a78cd40062fb0dd608282b5a4ec92b39175cc668ea5f0d224b61884d951b504272ee550be43095e06baf4d115c971351ab7ee71a6c961a453ce172b0200eb7a38c8b160b4f2a6a9e76fce04133307bd65c6d5192f316c2d313621de51be06d3149fa17f5879ed6a88d6c892973a18e8bc1b9f0f3acfc9c3a45eb1a0399a273c1b6d8a5bb7dff83ea21bd5f37505d112e8e0d365d894f2da30d1b459dc5da9a6e99ad9d5a54868e0a97bcfb7a35cee1636017ddbfe4501ff5789f96e4d55fee06fdf4a572376c0800925, 0x3c55e3687fbdacfec6b16602da96f661befe7b51c9a94414ddced9c5490d3341ca32e0be741e5b5d9713092ca08ac18184eb4ef9010228, 0x51836ff2cbc652c4f8a2acbb9c1e113431048d7791ae8bed546a849645818db0679e4e476864457abe80a54e567bf89d5c1ae4ec652408056a6126665f3b45ebdf35e36c3260ae0698aea3a872a6fcb25a78cdc032678ff9d6eb31b49993a398dd1dbccc7be83b57f8438de8dac0a807026899f5f3cf9aec92b4b0b1000546, 0x92730308c234f67f3cd5e22319961d323f58791b77b81e3b6041a84ad1bbc21ed3dc54b133d457989893f6f661b4acfeb02a3cb03be58405101b83a083238959afce2eb76c33c8b7d4d7fe4c0c511253bbd2d7ec021d5136406abce320d7940856f7f7af264dfde7d8e619dd2724b5e8272925dc939329e5b9ffc3e979e07f41db4b532d9945b2af96a635c6e0b053689f3f6629dcbb69400666, 0xf4295427e2f066d464b74d46c13a9f5591b2913988c3b6284dbf5ea2f09364610502e215f96637f88812876ab23e19afc46e4991696c16aa51b299164490d5d81cc1bfc7efb6d330e4a33301076c1b632fb9036535d7d780c22009a93b04f5eeb233fb803678840b6dfa91e41c4a9290ee5d40008d5245447b4b499173de7ec4e65814d7d3d2251830ee1b78e88e845282a7d039fab73950c54dc383c76ecdd5361b87dad00e25adec08e5f9a8e9f0f20013c6d564464fce072df60e75e1e9312dbf787edb4e2fbaa41d6d4efd92269e27231c9393a3904763a1b8587b821d389144400fa9f48ce6179c878c48bd33e2f83ad9d2b13b9e2b141d77aaf3311d3bda009e5, 0x38fae76f9ca5004827812cbe9364200640aea378f0f9948e17db6aff328cfeefcb42881b8d17731425ea20b8ef055622f3f26d343b6e56595913059866019ee5c57c5c28f71769522c58f4b14da6cb56ef314e21bf5ea79fec62080d195c61b67028a94a82a8e063ec9c3d7cb11acc153adc6d2e13263944a518edfdacbac9076dfc9ca8416129a2ce5cd1d913c57ef050c15cac7bb8bdede7068f8315d3ed8f81b870fba8ae3a96944d9c40a95ad665c741c2832c30897bdd1c5a400c280f1e99038d10dbb805ea0edd797f1e554271b0fd375a1c3c268bef5bbab581e9d54b4a24af911f10ef4bceed1dabbc380330abce4b288509e620d4c71a009299583f56a404f88c343fdfc6ee78cb6e60499f15ec34b38ecfb1f8e3ea915e78d1dfb828a8830cdbdb24d707c088b77298ee52f0cc2e325dfff0f21ab54952a4809b64b3d697b234d1b71fdc2a312b64d1a81ee7d9c629c85fc11a3427dce247cd8874fd0f1954d75aacfb5761422c644ce99c50fda72cd5af5e85de4a6e5476a7a33921f0435d84dad7f58e822404d9240b0cf53d52904036011e6a1501da8f59b023af3e1dfa63d6f7085c3acf2e39d55b7337d37a6b88171d4665e47efa4fc0f6fc386aaa39cd70c6daac6e04c13d535f57c869f4b2ecab13c72eeb0dc422a03ae1e1cd90d579fbcbc79a8b9dbb82c70aae8fbab76bd6cd8d1e195c0f21262700337cbc1c87594c65b27bb0c45bda1618573f5773a490fcbe5a8512d9cc780602ca2441e422b91dbedb4bced41c288a3b5d51c3c7a7add03aec02cd3e96ee429d9326ad9dc59a03e5c6abc2c6454198a95b462c972e0f1fdb936c1a5dec7e0ee41441e55e16070a4ad38a235a505a2c6cb252b502e72e5ddf39e6b95b7170f0fe4bc4238a56da8bd2648c8d31774d0ba77e5ceee175438864fa0412870adc08c92f19f204fa25d178e229549ed40763915d59a107965cbae0f7ec92ae76853709c59d2df0481b1e1e90efff2605b0520f49721447332695c7177dcbc3910168dfe784bc0e8612849c5ba3663f2e8c12dc6aaceea356edab42406e445fad105416854c31524218d788072f388b29210f1990d3ba0fa3adfe08e0fb66a29321ca6033f10e30d0a7b0ea1fdf42df79d47e2f6f74ccf74a4b8d424640ecc314bea6a440b0766fbf817ede9676fc2ae0e730cd672336b2668a4852175c7a0f86caf6589bb0c6e78489f3eb8c8b952eef18f8c32774db6c2cac8b15db2677231915202489f85a45cff26cf7bfa0f9523411292cdc52fbafd107d898ec8da3cc953459bc29065fccb1d4e270e0be96364e8b09b415d11fdabd234bee5b788033d39620e5a68174855dc29ad174e175fcd03e168a2c2d8fc48fa6241cefb6c6a065d4771fee1f078095a7e6a542a2356514889b09aa76d40d8d9a1b812f80bc65282f450f47dbcb3db20e1fca83aa64edef233be4306a27ec9b33da1c2bb478fb5082dbaee05462f203aad7ff06f654c7b580a897ad9a6fc9be4a21f3fb4bec83394651a03fe92c20e28d99174d5abf983b0b89b4b1d11ba345374a186cea4df4e363aaf6c5d957d2062a6347be694867f9408524d1d7b980ba3188e706ce3a6fbbcde6216056ffb9e5812de4da430a7338242a44d6dbf4aeefa310927443a98382e11be95bde214169bb1ca70cb6eabb77a7807537321da1db3a994f9fab4889f5e5c09a3fa423b4e14ccfcbeb8367e287c213443c4272eda920af71d8313c7946e02071dee537b94d2a9e485ad2045d53ac47d018ef3d0607b224de917ab516fb73bb20a703390158765d671ce664ae1a104d6e489d568896a4321e71af4ca0118b5686e0a1bd66f1084475986e37289af5f614d975e065a3be340127792ddf7038a0ef244466982a5a1564, 0x524593757aaee3d7de6dab09a8f1c15a21637989b383135c204dba3933bd726e090206e58b0d3cea289d4bc0f6feb4aca56a4f0a5cbaa18bd96ad85d7ae805902711ea3cc21020d82983a82a9bcf0280c98f716ddfa178915864692ae6554d55b878088d66087dfd0a0777fad850036e0d7a6d6199cae2d8d81ab4a791446382484ef753ae4e26f45e8c6ab52df52aa24dacdb5258dc8932287fa6767b41c2759690e678ee34ad6589e9965e30a5a56906d01327a0b3ca85e9cb8772e93af8ad3ab05787e9a3129847a3629720692e650d9c9a3d6133f7e6ebc5bf4e9fb69b9c9140267498462247c7716cf7611b78042ea4b2aeb7cca5f7dba6be0308ed8c81d7369e3ffc134cabea321245f8d2fce8b9568ec38ff49573225002db70f5a9acd8571517b3768ad547dc15fcafe5266a367d90eed9f31e2e432cbd2d19f9d0477056ee8e448c9b306b15865f55fb0c73e7b012de1c61218147d4a2d9bf54aeca562af6d2e7a2662c070659fb8d0e618d1400857e950894004d47752a7a672d06947a3817c2203640a82c9ef7aa07dbd3dacba61adcddf78a646925aad9912b0770fa37e153f780c0dc210f72b2fc29856e77d58b968ba2664a8385e2c62ea6c1005fa6626f5a833f7672967538d39bef42195a88c58150afd344725a5d838fc4a9aad811e453898417049e7a2b4cf96668c7b3795ce4fc2ef85aa2ff333c99c7eed8564245cc423900cfb5ac30a200606be2df1f71bc8cf45d1a0d1e04fbdbf8b4bcb5160068207c2829bbcef63fb46d90767100244192bbe940a60811a03dc0913899e6cb420e1aa081b41690b028cdb45c00f3a800d3204b3f757ba35f7de82660c875f8e5e75fbee7a4aac1a7747fc6da5cde9a8168165d6fefcf72f2df561ae9f8b40909e8bcccafc5d19f22d49ce03b39e3e5aea7ecd66901d9de9e83b057c6f847764b7d6949812c0e94b26560dc0c531410fce57b5123cbfc4e31bc6caa8344fb9f0b87a7dcbe6ec08a72703f5b39e7cc22bb6fa10ac72f627cfb37a94b23f67c94b09f48e945a98af0e7594fc56c5266c4cb47be8ec1c929c497ce49c613864c10a69e204da8fd936fcfbab2c1c509da770458a548e95b1bef47d5d84eb7262b9854c6bb27d2ece6902ed3eb39a9ad98c97aa7bcd6875171da2a17e56f4efb2f26b996fdabd6542caf8319e6ed4dad18c8dde1e863937f8c855f4fed7ed76b4792edddd83b86851fde9547e9bd3aef81706b825f1b97087e1fcf782d1aad03aa5d7cbd60590582a434b9063de408df31d2cfd867c6b78ec250c03f3341857863a1ece89818805ff94d5c776e85f7a5333541aec08a746bf3680b2f7195f0493e573512d9b896d4649cd3a9832d7528c55b0a2a4b05ba57e76e19c7edf63c6d18b66d4e3e304525c50be557338d1cc35040be9c5cd26c691f558aa5a49c6241803f1bb4a472f358a6d494fbbb1f722af957d5af08f871ef09aa03bc8eaf8a907286f1af472c59bb8dadffcb9a737a92a23a025f5141d1449f82a50cc8a1b926cbdaaee772a7f7d40811f266743627d5da5a3b88ebe65fec321beccda7478ef0de020956766142915492e7cf637135942cd5ecafba44e9863823814c365e2d68865d180122fc86bf29ad3622141d0d828fcffd8b6480a15c1c73a95abc2a98d6942581894d3efa92a5964e5c1a1735ed800dfddda67af588954c7b241b9ae8816acb9af4181c2663ce06fd12140be95c3ad9df1b5773d7ff2d9b1af3686d1158754665f52a2ebb7a0a83b3522fd2e67c48ae4a7d5a98e696471eebc16445f434d27bfbc97f068484ac8417e770f78ae5573c200be589bf774ec55b869382e0a51be4451dbb4825e442e35ea9b5ea9a57350f9db683003a58f7a1909804027804350e9d972a3f6458a81e35701fb59bebe665f099ca71ad43dd1c9913e01fe3, 0xe8c08da31d0ed5778e0b671f3cd106199ccf5dc4c58f1b9daa5c011d13e6e82d4c383d06100987ef9970d88a365598a98a7226cb6f91baa8d6f8aa51246bc68b2ec6258a6957604b8113fe47fde72537ac923c59e869c0481953b40eea2e7fd20b21b299064dea2e7ee37d85d7693260716265fc91e674b6496b74d0492afe8175f293ce5181a3b191d27e809314ee3bafd061d5ce613fe84c7af68327c74b63f095394ff55d89ce566500f60ae8f275c0fe7bfd313d27671a058b98930c9620984e5b9669f6c0cbdcba32286880b355616a9ee8fe09389e1e46d80c0c5fd814703507782b55a1a4c7e363b3d7eb5e74a4fca99d929c891f334117214f865ccab9aab624df5dfb4d9a3c0cd7ef797ba17350581404bd9afc8c234a180036cf0ca26d4228bcece7091650924a26d60224984648b70fd48ad05c8da1c6ef13a6adb3e2c10cbc786344d7d28d3b7da002d6fa8b5f381e0f25feac13a5e551e764d67592f0b990e6dd9470c024accd3c6e0570ce853670771efb15e28c975c508432031e15b8b9ea7d8bdb49bd627ee135f4b02059d02bf7453443c8c826fbe3817f19075b21b0b904df62ce0c0e63f93e80c5e48af71dd6fce455f5e1af353c47c49ae4cda497ae1d5e804297e2fbea3f77a4e0f66277d8fcd3d59ce5f20489f7ab6bbed53b89f59b4ccd5a773ea3b71695662037d00e3e5e470789edb7f800bf6b6fa0ff3e3538a30d1d6779e4574ea0ecd01d30524e1c4a0dd6ae8f7182f07cc85f1c92e7102a18b4bde2fc732e17aeafa2b670c330ace385e2c8675fb26e10a550c1b7e537d3424578f1e6bdec797fa6d2d5e54604acbda156f8bdfa6767c3d23b11fad3b59082cfc99a6776ef7fe2535ecadde7ef027c658ecebc1f576769ed8644b626c39a74ef79bb8177f70d240fd525ef83502f97556e7cab86c27305011518bf2c24e5381a119c9f773ec0889fa447f0c3ae4e8f592f87d88ee5dcf6af3c36b3cbb2359c386434c9e79c479758ac04f504b68c29ba0730294c25a46f4f7f1723dc5ee40f15cc580a2de7d4fae404760cdc6cc997b2046c0d5530a27ef27ea35b33868f0fc661e4c7e985fdc3f16a8c437a655660ba6d218dd00770c6f1047cc5294ccb5dedc21d6dca0202f28eed2452b06f1a83e938f244d5968a3751443e872b886e00345172c6512a04d5966578097d97f7b86319b54b4111ca117b0951fd0ec390a4711e10458e78878471546c0e204e0287aa8c1b4d1926e101bd7229faa6d071582d861bc8390b4e608105b8a1e4c477c6387107086cbf5e7eae78d19cc183b85c564688efa518c3fd93c3fedb3f7cb5356599e9901c9d95087e57c1ed507c9bda468e931d3c9d4515cd8e6fa9201732ae2dff6d5ee65afdecccced0a8745c4010b4e3f933d37325caf6caa2299e93db28844c7b1076cd1dd195d0a1e18c9ba37f698f2d01e097cdcd60e5a4bbd5ac3f82b2f919fe6e21b6d0be19abf1cc4b181ea0f085bb19b598c30ca64f8b5dbb406f819ac06c6cd6b2ad2836ee14e10ba9a332d52dc69f6940accb3ac23b0cbe766710e779589460923e58c09421b51b515cac2997be8e94c2bbaa33ff5c305324d852cd8f3017a84e89dc6217bc1790b064d883fcf93ffc195c2eea74650790bb157a08a6984ae35b2d10ec972363d97f6368e95d37f909ed47f8c2e8f751017dca06341d1c0bf379ff6d3983462, 0x906884ed3f5ade3f726ee51b4d4401c6b07004f2c2a8ea219014fc92b9c1c3eb2691977cd6ec540e9295b01d754b0cf9fc44825eb007d4313cc2cf29e69f890c83beff9c81f0b6592449c2dafa43e865a99adf283b1d6a8c742ee83133cdec8c813312ff2ccebdde6eb75504cb5f1625756b1eaebee54708a63f43ee02b16995f75a663a753cf686f4b3a28e5122b118307fc6fb28a52e1702e02cfe93a78d3d80e56e5fffc5d4c4df985fc33fa27c83ef45041555e5345e77398245e7a8c22546ecdc149ce1db8e810d2b5bd36fda3c1ef0f3491d53cfdf3546ee8018ec084fd7a7f566709d3da0538e7053946e8b7ace3ae6eb7fe23b9930bceaec4b862a525c0f2f6f88392907a73484cf387fd5b08ef19a9a4f9cab576edf861d14b32e1e3decad38e50af85ec21a6db0b42e9c560c9a4a207c9c78727608daf62461451bd25fe0ba5d0be8b3974144e8a0fc213cca928507cdaeef5e7e9fec4755b8af5c1a1694444c48759eb50302a364dfe2def43ca63e0be2665099c2adb85f883324729d3e0c95399a03c5b298d7a721c3ac1a06b3e01f6af6859d8be788b82277bb9e893888452b1c1144c5cb655c5b62bbe14cd97b05ee14d6ab8045c986d78e6d8e4472f9ef14156a8ba1a70c1a352a44e06d8043198c15f0b39e289acb5febdd901c9a18a2c766e5f23228b151ec54e85246255ac148cb590ca6edeae643de250f698624176cb9878ca3a949dd6303d06eaa1a7f75f96096e4167251f5749836cb3606d4c40f471b441d4933892f531007e195a120d4410eeb3c38e906a9f25094232335ed58b3b9ad4b2eb53d85cc7bd087eae8d1e18debcd7faeab777304ed2dc2e48a56b5927ad855f4b8c3fab7ec7be68722e6523042f9f63863fd2cee00f5469f4dbc0e0dd20be831711516aa2d479ecad2a1277037d602de54bab6ae8ded6c0b3e5141af8a975ad5632fe7eee207230c52694c20f92a5ce6305c08c0bfe24da8be013221149e7953822d3bd3c2a5200a69638e48a6cbba1f1adb13e7469c9cad4b9343bac8a2cb79a3156b715f383613e7fc939b6b8ef28e20d4d87d871b64e265bb765f0f81594dd5f8d891ec5d53271bd986fc4dc26edbcbb7615c5195e1ee36ce6bebe7656da3877ab80c10d302e9eae1f1417e82c26a33308e787be59b19072d579dac267d7839bf588ab7caaf5774b143a8c763d251f674e07ef290d428efbcbf3a04d26a442984d4890a8bf86583c3c102221f41a680fb05437f126195ed5de705923adcc3e4b5a8d81411bcc3d201bdc529bbe8a8103c7eb22c6067c2f38c409ba9b4671d0c04f2c18aae8acc5e7d3398cda5baf9936bcc80283f1310bf2e098520f102a0592d861c3621d86a3769ac307553663234afb3777260d48eb5538f13e46ffcbe7c53e3121378cc2630605a8687f8d85df54650a59f1d03d8cc407f004dcd6ddfa5c634924cfcf32e70726f71058f87f995336ef81e5b75d54adc7feb83b66e0245d043e7de3d1ae7dff64ee9338cc6451d0eebaad3e005be356e8307fa658893ecc8c0c828c0d5e3cdb7d341b0393f6b7cfafe5dd8d035c2a508d7f888ce31e14a4d16ce0b7c68e59e817af1723f44e5af1cb26018836c147395bc6708c75b6fd88047decefd2cca70c76f4d2d873915b970c2906e25b9e93001ec64fa2fad7aa9aceb36c9eb2d220b510f1f51a6dc7380758dde081fc3d61001a1eb4ce48e465469e5d00ed8ce5bd3c68ee5d4cf7a1a543718a712cdb54008fba8f59ad6e25c3e7713f6ab046f2aa645939e3060658ca281db89f5e9a4e1f1dd64ecbbbd0d1a57547e2f391eec29aec85f9472c79769b92f94055bbf3d0cc26ef2909c5e6326afd655f2329fafa3a34e212dc64da1fe71935489b08d44a070fcefefe3c1041bac2dca9ff51bc75837e43f7fed88442e28c4b987c027135c468d2bf33899c3b9ad789f0fc327e79377e64af5b211bed7d045423413a7a275220824810e4f1df7f0bdf3e7f71e083767214c451b9fd02960a2a32c69ee1d8fe0e6d46de4adf6f856137044f1e9ea1cfd97a1c9ce223e9126fc807f8b082655c62c45ded6c162c10dcf6b53187b69e1e5deffcc455a8e22028880f3dd90c6af29e4b03f8d3aef60a295942ec1e3b46edbc41b8f3a2fca003087550559d1909d06bcbecf2a07fda535b7292a4b6f2d94134fad292d66c546fd9a3de807065de399c31f86651f46c48370a0be8a8b42c7838ac3fc7de46a33a1f4fa19666106841e842f119bd4f62ba86b2ab19b4ccf47d4a0bca7b0f7456c9ab0eff7d4537a9725ed918e4ef1a15e8d24143e0840adcdc7390432356fa590b77d387423c7abee20c12398077c89b97b7071e332a7508d70c8bfd1181ba3c2a93835209a761d64b361700d32ab095997ca849d88a22ee973582cc0b9411a1fb8b3d837f940cdd2873b544291678967b87358b60d2bd4f1883ea4a80c8efffb7fad6aa7498a40a2758d2bd485fe5331cdab3ddf514b149a6fa587a1372c08f8f078bd3faa13a82811052d79d7aa7fd6a865bb3bd077a7cc60b7034701c01c1958719e6ad6d469827fdae21015052a27bf191a1e573f53303540017b25c97c5abbcbdb6443c062577bca5aa9c39cf74f3d8a3f3ed3d0dd7066fec2803bc8a2dd239008ee1580bda50514d6c5d0fd424dc3b5d1517f05c0a32dae3ceb5994f7c6542c54dd11a4a451d5c3b6b6812332bd9fa0b9fcb4876f324da1d13a60fd935b95979bf9441d7433b8445f058d8189244d6bb5617ca209db613408cdcd0b6fff680e99b6e3002d4bffe6cc678a9c01a9f34ea7f59c2cf900b64629cf2e15a3ccf6ce7caa3c40834e96f87a0c50fe5a6bc598e82a2801444858c61fe1ac54409edb2825b8c2d21010038a4852cdc64831732424e96d8d742cfc04b96eea756586a93a792ec5ea83c831909d381f6b3744c63a4effa521de5dcb821bbd180eca05a778fa945388284a3de9eb5b682f8f374ddb2393aae6036f4480176a184e60c007ec8f1bbd3f6b8faea1a07b740dca9fc0f0c63f40a168722ea66fce8070a0958fa3fea1d4a9645401f4b2369be1b915617a5b1cd2ab9f6bb594469752f54f2eb4e7eb4a617afab70dffc2345c4f5d468e23173dc642fadbffa16c05fa7d5cc08acd14773c91b6b96383b517ac14d7da9d41f63321efb5ea30846642676463ef2898955a406ba6f993e762f84c15b6d5610f27c3120631c0b9b4c06fb956ea8307d0ba665b3620133c13f4676773538577f3d7e099e14d660f3ec904042, 0x3614ef398b464008f24542179e65cff6d243dbd8a3b39277d94673fc20912d64b672c82ab0250708dabfe73ea2774faa15bf65481344bcc8b5adfd8ac99fbbf6f3d69697c8388e1b8ffeacd83cc86bc8ac1d0a8d46273c979e666a72a557b7da7b1b690c5d7e78338d2fe58011577366e4a7f05310133040149a79f186222f2c82009b74c39e9d3c9b6b15f96246e676b7cc7981d2270e11cfcb5149a5cdb1d90e3c9eb350a943e46057faf19226595a423653af4dee85a82cf5f6970ae1c1dc01799ac3b7a15b4b60c8a17ba066b69ba848284ce66913cab63885e8b6782f5e86fe1aee8bc1927f9b93eec34195d3d485aa6785482893f6c2d709fba5e7479f4db67d190b581050e7ed396c3f2693f9b72867078726072dbb5732fbfc5c15c709f4cb75c26b45d6370c77c6ba56d45aca05acb00fc41f3004fdcf1db02c470ac2e958c572ff82a1d34cd52e4f35883bf7052f5bde02800f158442c8ca208305d5b3b5c3b28144e56f7efb80763c2bb159dcbccc1fdf2d0266ab9005a805c5a546e05f3fbd3f3e3c8b97fd1884915937c1c96fb4c6168555657068e1db5f615643452129df9a779d6675f8d3586430f965a7e7001abb8a2493d2bcd81df933a3d20c9724940e5b7d7c8dad4b8997911bd7b71c35ab342e1ea4705ea49530c5093642c3e355acdf6fa671b1a3d87922e21d3cedb021b0a39b9eabd252ae9a900bc9d20401b1412124ebdebfc7e2ea19521589718b3a347e27182bcfb750ba33169844e2602ea65e6e198f80be0a9640565c3ac765aed05be9e44fd328ee6447e1fb69cafe00adf8accac11d61fbafca076eedfbaf4569025ff7686e9ade5ecd41bfc53a8f21e7d46ea83595fd9a4fc01e7f0901ab266eb5dd9734b1c5640e84c5ee7f65df2a0f6485895b26bf2500a75e2a22dfe7a4d7ff6b383f1eb8a85c48aa26ac62a0f052d39e9ed544639103b8e8d5cab856deac357e1c4ee912be4195ba8b67ecb56f24f2269c4af5488322c40072cb2ee44a8095f9265d576bfd1c827776b14886feb625d80d6d330c6970ba555458cdb3ceff538d20de6362ee5d8673d2fc35f9fcc5c9dc8972a797c4958c28405be58934dcf91e94d4958f62fdfa55dddb912223a4d4af695865a1d6ec084af7eea222c8f6979c572dfb48426ddcc7ca739d35e36cceb852b73271aed446d50ccd423ea97473a74332b6715c68dab9ad14f9c96a5d3ff91ca7294c4e3aac939195349c751faafbd40116643a203afdcdcf57763ffecbcfa07fb8d81015b634c58e7f04143386f08fe690d1fdac075d450ded1bab5f02267993d67cd8aa14f3bd0074d2cb969c8fcfc155d47a962fe746042de397a240ed295b14c15949913a69923513b5ad760ec6048385035eb7bd81918f9aacc70b4e563328ded282894bb9765824e38dae4ae0e125ce1933348cc5e3ecfd64bb51cb55274033bcb5c54320d796c8b12c29e58f945cc736d743e68904434277d58b6c662efd24d44cfd793d9149db1b89f422b51b2930fe40fb385b067c784c94a825ad6555208154d14387bfd20f4c2396b7eaf84deaf791abd437091d66ba3d89bf4bcecf3c28749cd31ab203a1ec702be054d08ba65097045f4c915cb5361513b5fc27b2a27299216dd24453e47fec32d71a5336df65700d439acbcac774eef07f78ad6d792d9874a0ef7e02f858dc61e3abe00906df1b543d01360f5cc57fd49277ab7f168e6f4e33245c8afd9a6a41d20bf498a1dbf35b6ce0b227a4010c275d81de6ac8523de18b0f3fd8ec3da3978c160480c68bf63e971e8d5cf63fa9ca68e7505b7f75cea8280b66c3deff613771b81e278dbddfe9c4d712a1805a2ba74ce804793f0097eb1265acf859744f84af1c969e202382063, 0x102a74e2460bf42c459d7db370db2effe4a549e4e8e079470c1a93df2e7d93b8e8b2e086d559712ec9548135955cda82adba0967282d43c4c34fc5177720a1620d46e45a4c53915513837e02b46f0a13c2782356b179278476d713492ac92c834f5bed357e3ff1e5a4a718ba42702b17f86cd8592660ce136750a78c8728b3eac455e871d8b7122cacef5b354fe9bf7851ad8695232c2897d73b1f7a6d73f12c95f69968da9fbc20382ae4f8cd7a2aa4d8d8ec8d67ce4e3b47fec6c905381d917874323ec76c1b708eba34c69aa1f296e3e164542af0fd5f7de3eb00adfa68ab3e5835b167bfee566fe2170aeacc01f85193f1b83e9d86051e6651ca20089d2648cf7779548811d02b7432105185509b6a5581659a0bd53602898ac3633f690a9b75d68e20b40d719f999bd5c35a6f004ef860a7cc651efe492408821520d8fb95aff7ca832f7add23b98bf36585fefbade891507443f3077950b6e36ae46ef4839d3e418e2977219e090ab0a5be244b55f73b5ac8ecdbcc909bab0776ffab55393e7462d921b6ace8cf0b621413418d2cb99ba918a5eed7d6d12837ca6a799de74106103de79d3442cb577c41db12c7943b2846749d31ff69aa6b51f7073985594a9f11d0c3793bd9e59a17676740384671670b901b6cfde66e3ca1ca89b688970c21364, 0x4b0877141d562cbcad9ce0366dc2bd3cfc7d325a287cd04a1082ed1894774f8dbdfe63dffd0a2c4ceeb5bb38a15dd82a1705325e268773f5dbb8738464496f061c34d8efd6671f71d895d661f66939d83200471e940e4c82a58c8abf2c9e9bbe575076931ad2bdaeab1b1ee069c6f0dfa30ce666f40adc4668bd80c7fe3e7347e3f20da0ef8a951bd7ab0b1c57432ea526f31b4f8c302acd00275554d42439056770260033133ba3ffeb598e90e27ad62545d9b36eaef996bc39d8d254dc151f8f237520f356091fef0697f1f8cb1bed249e3afc375efcdf1a575d86cca4895d7735911410926, 0x12681620d981a4204f862b9d577428a0f2d4ed39090310cca7b5648255768b37d62a5a960c0eda0dddb17167c66957c9534a11c77775c4bd118cfb9e003f5d31c7e4c964f6b8204e9d792510de1f6a76a9fb43d7eb6cc14bb69fddcf83b94b7e0e252dc116064190738dff6d9fba8be106f1512fe9622ec4142325e27b39d4667e18c0cb7e9255f461e17c6dd8455d164e55258e1f34036d6759099c391c6ec3e4429613113866316dee18eaf7bc59fc51ce4bf8c825ba949d9d65d9aab1dc4e2205603750e8b702bf485a59f4b4a25f0584582d5b2b7a65bbe7ae0c1ccffa74e6d93bbbf02546360e95264af12eed460f62dd212dffb2122cafc9aa00ae5f556d398ef1914e7be505b078ebce9956233b579f33ccc5ce44647f14ba8f5dcce4900ab293c6289cc56fa21f33a81d38f5cd06245428f640bfaacdc81f9120c72b933d5ef8c2d0a75dc4c914ac10bfff07fcc11b335720362dfea224ab6aac915f7f5d1decf85b619ecfaecd34163ee0f92fd2e76d8b52ff7e2193281e580c2ed2e05948ddb28bd50a0ec3ae5e838f8074dd0d7230176c0be36388d61c38da62b7c1906fdbac181d51da6e0b96a6ee687fd9390b454dc3e5074c92f9a9dbed04b0a1899007441264da2e6786cd88769f41d56b1549d55dffa200e136a93fcd6db42925b33d36d15578118f5a4cedd812ec3fca01a8987ead04af393f7a367d4479cbd0feeca4f6382bc6d6a98bae34f0b03e2e891ba01fd54498051d3ebaa06ac68af7dd8d9c78ab5494f373d4aee3b58a44c15ee197296501c497e530b87584177adc0b7ec9cba6c3113dfbe438e86d870381d4176cff50281fd096951d00ff5eae6634ddefa02f45aa6b72907b110d6480124e2b7908d551f3743ed6ecc5d5506bcd42304f77ee67fba65d6e1990c3bbba6375b1a82398a45d193fc84c0673e15a425d165317164b46d12c902eeba90f2e834841d488e62016764d98c68fb7adc9f8b0ff6b3d78cb1ce88f29ac1be133abf4f09796657e5d2641056b0198cbee463a325dfe74bf82ad102321b8b2badd43999e67ecaa7f691a697269616cbd40cad9f8fbc3501dbe3acf63468cff801e1bcdb6eaf0f91d13a72b5b475cdb746bec8cdc993d56ca51a99fe10b853ab4f243e4cc35086a7d9ed6155d998eb0df7b4fd4cdc86adf960838e1a6cc91e46383d366d60565a79938e235a6747e48955c26acec7c412c5f6e576df1e4d18be5e469b09a5238a2422bd015ea50bd793c4a37f80b720bc24e9101e50ecd218d168287812e65112bb7b04bf7b8e365fb6c1ec51ba1a37bf78b2ac102adbfb83b130734f7a6d5869bfddb7feb2c392e4ee242d18e7dbe8882d7e6923ded745938688ee6be3dc7c81908729213298d6adda80fd1b20196372dd21869211fa0fb5d2a13bca420ed09ab49159e3102e2ab56e7283b3cafe0c4f74702c20de1f505e9c60968417eaf9d25fd0b11a35a19fddd3eb32be2b6b475219deeb13e6dbc29833394c2d743827cf39c7dc66bdc4b366d2540bf6dcbae716e5822708ee4887ccdac23236ab3b41f0e03bae308427d5e836e2a220bcfe6b6934b74112a78d38aa7fca4da72f50e5df1b4cefe5c0c01afc3bed79d7599f94dd755023f37224c84969808ff9155f75b599492f4e008ea749c945f1edb187d1c55d39b00b3255a6bd1c398041c890b87ff0b51198ddbf92ad0691d168ce6483c12b6382ad183d97f5d0a334f7944cf3cda6cf95be731e1ebd290f4765adf8ab75b1ba893e691a58e92954f70c2cc80270e51a7d6406df1ee73ea48c939f6522235db07eacbee134ddd95f32eafe66257a5cd230b54950bd21620c7ad104cd4c9b1e42b67abe08001fcbb24139a157571852442a151b0a3285e25b2163299ff2fda679e20faae321e5355c635107265b1ae55e17f7feeb567759d57c276a1a30eb89fa1940b2935a38f99f57ef12376269a617415c29f617bb6c99ecccd561af3b25354af1f48fefb851fb835566366376140587d7eff6429faa5330fbdb3cf0eb0734e6359794d9ccdec57bba1ac3e5159d13c7bd3b9177796c638bff5fc603b1ccb23810eea6e153a241e52025bdee7ad9765648744779ee34965fe87ca60f099046b79b00af5cf6749fc01e639e5c0198c8bca0f0db711a52ee933017f2768cd5bfb0957f20a9a75f16d538cef4a21e62c42386d5a7ab0d743385f84f086c4a49643b625446982ac166ae7659079af4c6d809657805c44733cd0d6d462ddf755d66dcc9d8255ae18246b4e3a185bfd78503d9296cd8c2e607261ed2b97ee9b303e7014af5af1992ee75d51ce7992d2c99fd78590cbd4084ed79c8c052ce2f45000c819a50d2bfbb8c75c637e6ffe8ff5bfb32dfa5f20d7a4f65c1cdd035ba6e61db87057d47853ac2b26b41c305921cebaf86a5275050b2975fcca85d81f056c5b67b5284ecc899e758293f751fd378e5876cba36c23134ce7a672d8d84fb99bb89aac1d2731aebe8ab89d97a2664f36121593fba4a3072b2828f3f5798e4a873dfe6bea1339a5befd5599f8b2a893965374f6376d2f58bfab323e98a8674ca8a073b99d7865fecd0fe23a1630276d81a9e90117d930af295d74efb4d2c3569b3e9fec47734ddd2d2fb20eb860601235f69b09b196db03434056f1e3ae0e4834c8bb20c067faf688599fe03c5d61171c2d364c60d98c242ce3723c832f8ad7ba5a7d359a80e1f11618b142f6ffc17cbfa79c6fe3a31502b4b2907ce9bce1072d2a9f2617ca76c9afab7ad7f482b8a7def60cfa2be6b7b7c42bd294057e02ebe414a6fa8bf238a4fe2094f0272e3b036dec714f58d9ffc0b7ef8983ccb3fa44485ccfcfa48aa68c646579b8765225d658ebf3f8a8631840d7f9d2d70cffe83b1ee31a29aa3deb0bfec26f5939e0c0db84c74e0ab074673bf8d987fe9fef3ba92ca8acc533faa6f0e3ed9b1a0249cc9bd757c521b84812c858076190cdb61139212e68eae31399cac179d373bc8ecb558789d465c815f78a6b6f9b5d45dac3ea12f1aa03edfdeb6098c0ff0861a4e9eea6f1739e928db57a1b186fef01bb0dee6cb1a1cd88160d9288df88ea6dad3155f05a8adb0fa1d3a955a57c5ea76e8b610be9bc8ba20d727060c29b2e2b5ba87a1119cb6f9188b2e9445e0d1ccb4740a35edf7d988e0f228b40780eb3c288b1c182f1ba451cb4682d7f2cafbd33aa499626ee682588448d17c7ccac834afa80a9f19a7efecb5c40e57f1af86cf7721f5379d8d54649a9c65f03a1ecf1390a4bb77418cff0a3ec687f939c58d6acdfe5c8a2fc404fa38c6c305acd4535311b4db8ca0478dff431fb29eb2eba48ed33d41427fd581914a65508f5e6a6a93c1cf9a412a9ce3f0138288473f9be2fb5bb2c4bf0ef2f810ef9fbefc2f209f643928c85317682664bb9b061fe822d623d8f8bd189d5eaf6effc7090fc7fa02664d7880d8e02cabb47d6708288255efcb196ae3894575a9beceda45790d697293b61923165501bf38e4be831ea755986fe4a294911634617f534ecf0817cccec2a7714ce7248e2680606539bff1883f04b7547b19e3b1d76526c8d1fdd790840db21c8900d04df79e54d261dc55fb3fad6816f753fbeb5413ab3113a1ee101a7711929491dccc171ca29955357e09df3c8a1dc631ab9fb13d80c394f09dfdb2acd63b097b4b8c7af4888c1f0997cad28ffedb15963923aab7879620c9605884eb995198f26f874444d55e4a1da04b90b544513b4ae2b7be6afd79ed9417d9493d77b8a21600cb19b7a52e40254beff7084bad1ad486890f3f9214f7f91adee453d12491c41b37c238214f0d7331bdfb9c5f3c3a83d23ceccfda981af84e9b78037a869967ec45784309e1bedbdcbce7fef9e4dfc9db5bcf29dc24659c8b3c23bfeb6e144a8aaafc65de36ec870374b9847b4b5f793374dc5732e41b8b3a8ef493eedf3fc3e04bd06431213f7c688b5f29e4495591315d4504fa3bdf0b71c7e175f30d7a1be9b13535eaee5d1d016e4d9b213e077a2130ebe32e925506292452ea2b34dafc7a629c349135d125b89be33f57500e95a9189b0875886079e94cfcc12fafcc1b84a731ea3528111b1256e0882ff2d304d1eba83f410f96ddc120bfc695e7806d431054af664a5ae9ad127ed161ecc7a6ec572af8e4478b53b71ff15f02c89b1cd646ec470681d090e367ee530d8adda043060a01eca67997edd05f8aa688ff3e06f25ed731560d7bf1a625789ccc5ebf1d26afd0497567ecd7e537070636c276f2cf925b4d11b000ef63fbfe4617c1d9a9bb748001, 0x4130a526f2142ca520bd6b8e9b36384666d5b970c19aa1da3f1a34e537e494d99dde780a941c0b44ad318b057fb3725b930337f0fc7f9a4955d8dbbe14b9926034f7946894e466f459c5a7b92998da49364b2992c20c13236a1ff9147a9d91ca96514084912deb4151bdfdcaf46f7e61b19db2c73e7243d7ff387bb297ce42ef8c8110bd43bd7f6122470895eec7016fdc45e052c6b05e6a7d0b1321517f967694abcd13c37e194f6bd1f33cafed11c27fb93432a1fdbe0f7da89fb75fb40a3c0ef36f6b7fa21d14e0d574fb730b3bf074b7f8ae51e4c58f5178d69ac8ffcd7b013d8a2962915ba949908ba1470a2353ce540908c3f2e96d1620ec1cb6552886f2aa95509fcbdb2ee6dab50cc1241eeb1c3d5837e1610544405d993303f528d966116c721c7a5d2da60d389eff05f7d78463f50b3f761de8b017f369edd96d6859118e37f490f5f169bbdbfdd23e0a1f187f45a6458e0c56e361d864d138b5a45432f52df940e631ababcaa6b9e81caf470f05a12ad87c77a5a08822207afdc4d07366a9f3ea1c1dbcbb2bd6c4c4725872aa35be2a1f34adbddd271e6b6010b8a710ae4f1cf45ea389469b26aab964a834bfc204a871c07364a6bd1f02768998349a279de7ad7f88f9b06b46128748df38811b59f3b3e6c70bf0df07003781ed954d023a105d6c44164bb23c4c7ffcdf9537262609bde00dad3aa6ca6f646edf9c7de46c58ae0182f993c883e285d313463be5dc3dda3205715c907671cf2edb219b202f606d1478598ea2d7909993461993d31ff75ff422e42709cb3cdb923c6caf0bfb1c364bd179e0aaea29cb16bbfd343148d22ef7308401e8077a449158da9f2e8ce97126411408e64c71369c3c154c02e65b1bacdf7d6098434477cf04e1f7107d54cc909e8587d4fbc33eb1b93d3ce9758ea56bb970cf64b175702743fe7104370b7ee2cf8d5905cfd7e414e8692274f9f43a85769e68f2addef9d3e3e99e7c270c3aab3f30648ff86e7783d863f12b1641368bdfad0bb3e9103671419335a5326853ed5c3052d5a0ab1d9cccad50ab7863963a8be546f16be01f2f224cd38477cf0d531ff8a91267841564717684f3595c4a08fcaa129027561b22851028c2b2efc7ae17ec289d83d4f9eb50f10700612f6020aaf81b8d11f1018098aa23d50744232f084099ab3de9c5479eb791c1f565890b0ddd0e74bdcdab4a91fce13ba48da2018c6878dd11d47e7f20b29d9b7969df27d55dfdfe22f1ab574a738c744acf1fc7bfe9cd31fb9ebf6d292d79bdb068f1892a2ba5d4c51d1416e2708d217a349b3779f073d597fca4c4ccc006307fb182d187424d40bf61505c41b340085e5ccc12cc684be5c7e90bd26b3993050f180fd47fd0693ea213bc9c896afb0ac2b1b3b115c10451e67c55f804040b30f302d0f9380323c63c1fd3404e0cd250483ad7793977e041accf144a2f09d59ac3e3e24e6e4692f8fd971a9b0aa655c6c40a82757f5658aa0eb168569418d50b385a30cefb3825cb7723454852e25525f35426d94d4b0de52267bf34d5dd2642bbc8440a38ae8a5b4755d0af7de56225e8ead75aabf645fd7c6f66ef0f8210cfad5c94d7d9de9d82f8b2603528c5ebb08704489ac0b9988c83c0a2ea472ce655f71e19840d87ea39ba63689b742fca42d5cad6656f804b65f92457ef8ab118c4d224a032b2c0026cf3da0cbc23d8672ec0645f572b37c9609454a58424458048bd1673d25ca67597cb6266eed09114bcd6d01522887a0e729f19c0bab77c4e7d2f1de7555280ef0804b48bab79cee57d51d9007e7e2fe5e786b3ebda70ebf834fa267f36f6fa2d2faea0650258acf300415176f43308bbc02803, 0x2eaa8e9cb948ac60caa440c99757cf0c206d74b5b12a7594718327e018e100668aad20a673ce6def0a473b22a4282de0590ceb70eb35e20f412f37ac804446086a6300e5765b6b43b06b1379e2f179a26ec4f70cfdc8c8622602b2e8b3c9171b57294e5c39750a2014872a62943a970d8592d70e5c91de635d053af89db1c7cccdd308fc5c5fc41825840f3369a6e2b052e5eb87da1249430968100e695accd4befa70a731a4eb3cce99be4ebfafb44450b46b9418e4901549baf0b089831f6c91f9f4be3efd17d309de1114c4f832bd3cb2cf56a4182a3d0b0e8b9c02ec3d5365ae29ddc38cb6baa5875dfdb2ee925dcdbfa43383a6b457717b2ddd2f99a8fd99e2d42c96d6e751415747d801fa7345d6e9dc40b1429130cd40bcf75b73cb338053b4a2f08e4803f6fc8616d9b9a46a76a14a229a582921f4946294e14894f8c36cedda2ba21275263746a1ec38bbbd160ce73213c4c8f7adeee4b0bb03cf62fadc3c89ec192b1f7f8064cd400ec834ffe599744d142c4902896f0edcca8569887696697711322bead6aba1a5cba9eac6c6278298d1416bf99feae03aa363c201d84ad247d27f7fc363093c6a866a4a2726a4e51ddf79b259c4b3b3787dfbd0d5b04d032c2970968800c48d0d9ebbb1bd0a5bfc30ea28be7cce3af7c42e389f9dc946d4dda30ac55c4058d35b4adb9e875835c6856512edb9baea94a55d48acc52c180a6912eb5cd7e93b7cb8a7ea0c3670d4b5930b01b318a95170a3486f8c16f4b1102d668e428cd32d097c6b5dc0a57b0c33cee20934e2c00f15f1402b72e9447739d11bfed64c408b922dd3d181efbb439f3420cfc19fba1afdbe57664b7d6e1e6bdf89429b55b795493ccfdf8a6e874d41c81b47547fa270220d3a6f1e9b741339e9764ba65066c2eb72df12997ec8d620aae78524055c06de6d24184da1dfd62e2833f72fa0a93572756bc80c2c91e484c41f0e4fabf6cb661474fbfa6e3925f3d657af3c60f212d45997f213858c04ee137b8768838722232a678836ff3c5445290f1e83d9788d6dd242d1720b112ea1680db3156705509c06b5a34f6fea846833e8a9e101af23a05177ff91fa7591317479e51b850229cfbe8bb88f5b2b891fde3547b45ac094776129fa826dab00b90e56f6fbe679969162dc53631002837b146ecd3d1bc347247f923a9d9363b369af1d89ad96a81ef5d88268b39611292c890aa6308b5a8de496c1a048ec758a134dd802f12cc1379752d63c0294186aa36a5081796e009873ce18bf9de9060e6749b83a3034962cfa44dcd837c96d74f4c7db4c1c8566d19a2285479ae63f7c6bae9e16d2676b1bb9d648487a2b60e56cfb91b807d53a15150ad966e2a9bd17819653bc3597f44c8d306ce3214a517ffb35b2dcbea58677c5bd8563f78c9f65842b212dbe69a87b38a4be746cc49b495f57a0a9b8f7a97a113b88e740df9f697bdc87de80550e52e4efb2652239e854855e951892ced838d0914bd4787f3547330b1cb35c1d4fa46325fa591e36a4f119b9d3b83196d4bec3cf98e1bc8fcd163aa43de47d15a10bfe50c04c25a398a7150812dfe29e49846870f75c96f2deea04f5198c7c89d4d17d488a37959c9c8c4c1a8b918ce96522fc6ec38d76ed030b114f07bc62d821e122de7f56b217a2676aefa936a40df8e748278e2ec852999b646b66b3de6f4321fce7b31daadd177fd62e20a09145bd6c93d45da876e8a8358a7d5a3ab6c29576636e4e465514e512c20c91ca9f6b162a58e72cc14b212ea99d97f3bafd672c5e934bad8ee895796a2b8159fd5ef26e32489c3d5d1049dff4232c7a7baca10930000f650cdb4fe6c2e791ae892675f47d1046a5e8ea644cfddeb766517f3e5fac78b3c1fe1ec91eea2e98a839804af6ec6dacdb6800bda68fdb30dce35c1954cf2fe767b786100135da6533759b816e97c6a29499b129eb7f01ec19379f289e23be286f6f7331949ff7da94e128393c62e8c8183378e85afccf4e31377c4608eee558a729f5884c8dbf54c35122b53dcd9474cc84347fb896142bf5aa44b5f155b0045f15b543d73614737168db47e1c48ef4bf79ef75b451a1bca804bff4e8fa2612833c3878a3b4dad0e3306f5dc654baa9e4f069e714e2a16fb178bd58f4bb9c46542a7bd264fe4cb8287eda0f3592a73422fa2bcb62ebfa1bf92626e939382ba634dd93b8053ab97f8feccd54322fa896e4ade5d47dcbb28499582f329c296d4f7b416ee32dd71bb31529e244b83ac3baefceeeefddc8c2c6dbff59ce1b4646cc6fa379e1be3617b163d354ac9a16dae6e47e8db96ff96a1df88aac12fc3c23934042, 0x858a859c64780cb2ae036a715eb87464dc583b3ba3ecd0bcf2f2dc79093a07c1831ab95dd2d397bc01673e7880d43fa41707b6247ab5e9e5f52a34ddbf22a7f8e3ca30fdee65a34f6d36e08954102405e14139e9cdbf11312df9a5f2e2c0ab31827c831e6234e5400968ac7134bb69e25d1345eaa7e3be957253e55de9bef3d122531710bd9f25e1f06574264004dcabced44106590adfa06a2a41e2468969d2f931cd6288cf0f5ccf33d68b3cbed807dcf94ef8bff65b12fc02fa088a37807c94591db5cefd21e51411d899541975fcae7464b25fc7651babcb0b525e6b1d384208cd33cd6373d238a1582395dc732cd36276f3873f097bf6557c7a3a9757b3d70ba2ce566bc78cdc1c946d539ed3e58745e97efcc9bc3af7dbd3579b4004876d8a7433db93629edc6d8406bf9dae631b9889d0b5fc847dc973b16f175d8e7339780e3b65dccaad1a244d2b19f218437daa029049cbd6dd49452ae83e8bac600d85, 0xaa1c15d8615b83a031955b331f49880d47b1cd04651516c677252d5c43d8339febb23a9fbe82d47fdd997bba07b608f38bcc6acaf95ec57d1a6e99f4554405a8bdd2084a8ed7d166873231aca7c9e2800bcc7ca1e4bd39f053129f355d934b70b8b3c4ef78e6c0a1fe422b7be82ce056792cdb5810285d3ce0272b0cd0d14a37d1099bbbb3751b7880623567e1a39f471a01ac85e953163a36945908a7a5a5565aaf66cea0d6857a3104b67abfeed62ff7e1f124eb2f9e83c969b39c67aafd494fec1b47af105723dc7461035b9b12ab189bf6159c60060dfd62f47f8506fd618ba9a193889462a0238822804f72b8b290563fff11e8ef258f763b20a372543ac582e82463ec4d96b993def4d356fa1d3a0eb3cfaecb4d9d22f64007acc7035869df0eb75282e66c11bd6656acb86c375c2b748a1f6e0635e77236602e5b45426baed436674bac03d8da5a35a77ea7355cb468076d398063eb6a8cf89a27b426278cbc98ab9c2e4d8184658065505d861db9081a91047bc437d24f39c6fd551bdb34e11dc888fff4e143d5612c8a7f276b9759a552c65ac8a0f80c5052c8b0372f6456f27f236023d1ce91e0e6710c0ba677c116c2f75ca969b4cfdc89d21a9df1590f06748dd7c524b8fc33e71206d244ccf14ee3eb7a8b874cf3d06f1d7b1747a901b2a64cd9bb6cdcf12b0202dfa1b97ebdb4669c2646669ff467f7538248fb2618a062057a8e5cc559adca30dcb326e71f2a56f444c68948bb02224e272a44a35837d568c1bfff13970e1bfe7d7711141d85e908c38638852f66ef8a5d07e752c741b0cac729359d46df189eaf10d971ab162e16b40fb0a4662451de363beb88c70334f2f1ae11d9eab56919a86c33ce9d430223ba3c8d9e3c2532165e3da36005c9d09407e443176e964f90f71342690fca26f9acb7630aff1bdac3c01baad30ad7be844b045726a5a60cb1981b408ebf6fc8d068235d7477e61362555e7815514c21afaa19c596f32121f909d4c2fc33a07741aed0480c0d5eefafd77124812e3315443c9426cd74a3ea8dac25f0cf7a14f519361b5a7aa6db1d457641e770f8e019b0b17b8af512b25dce8aba4281f23, 0xa66d1e2fd0b9294041b227e207026e502073910bc99720a45f8781b1ab2149f328403170c8a6b400131ecbe3cbc6633ebf219c417c8c340c25621ff73c30e42efaf53b49e51e8081e3d8e6adadc674087f07528989b140aaee527ec865449a6158c12e42519d8bf7b8e637113d614b4e2c374a5ad0898993f958bb8087eddd5b9c2d3a5b110f0feb13092f4b72ca2b082e14a3d5b2c6d51e7f282e8a357b40b89d5b3f5684361faf6224f2008eff21ee573db5b730f99c97ba2873a9bf8ef91c2f96dc4792a71aaa2517cc0692e902cedb4dceeadc24ec148ffe908c26eaa289f00405e2f3fb8d471666278b9161ecb0c49ea47c9ee656531cefd7c538817f50b9d63021f676d75ac12d8aead745064ef569057d393b2890456cdfa16ef93ad4a367087812a4e8532d52f77c57a39c20101892ea46ca5262cbdd29ffeb78a819492933d8179b42d2fa99c12a93940375fbd391e7fe4e717f7412200737d3fcc1855e25535f9280038ee4caf1be7992c84423cdd551a68a696d135be770cc8105a7e083eaef0e9392ba21b4d9c7a46042fba6742f7b612d5af4cd72bbf20aac5889c4db14df8437a1f3f9087fd654684b01421a9eab90bb8ac331081c6f216513a70209f6f8079297ebe7f58b49b57d9fc1033e9acde2f3cb463db56ba3e02e2cbcd58a4edbf718d159a1819ed3f2515340609b03a9689d260477863c5b5b85416875879d85bff86466852437ce7ff97c09d976526b5d24a235140b254d25e613c4066e0acce596debaa98732613a8e2467ca004a80f2a45912b6a335e6cb20f5ee7b134aa9ce1f39d1fe7f9c219f4b7b16b8b5549463bde1a0aaf3d0c053dd06c70617aa5e0991d8ed6de63a40b595fcc539648bd96690fa51db80cbad4a2a3533bd997e61528cc1bb6cb8a4b7c88fbc0335187c0b2ae55f07457e807119aa7524a2eb5798b7e3f3c46451062c013e4bbeb150e5b81e046a919ef916d3af33c5b0163c450484f1b467cf414e009e9242164d58445bc0d68eed99862cdf8fb599d9cba340595a0ec337961ae6f0d824807da104ebe6e1a46ab2604d98cb81c7128add6388837a746c2eb24364d3d11ee4725f5fedd531e9ce70a31936f0b05fe544aaacb6cd25e39f3597743ce9af621388607be78ea4e2b1e9856c4258ee3dc2f69094654843e0555790193c8e9d8495ca07794dbef526fbec2e09f8fc78a02263, 0x73d6744a2c31f798821365effe82591766554d3b6061fe39bc61decba2a0f10092a1028e5984e73695251116f06f35b62e221606cdb49ce208dd1eadef7a6bdb0cb9fc69f56b0b3e4d9b3d6117eb35a8fda2d7c03ca095cccdd5273d20faad104f482c3bfe18667ecec316de632d21576cef4214c104f9ecbff9b22d12e04fea9a10540e816cef3b819a600c7d2c2a9226f64ad2ccbfbed4494fd7d0499689fc9783a9abadc59165521d72dbceac51ddab33af8dcb831c95e4944f82ee59b07b82c149f1b15f738693c99c97cf6934a5b34375376b9648602c23b4c700208c6, 0xb2c9e3fcc1f19ab6895ab273a2a1fb761ef9824b61a99de61e2b9ac7c0b64ec900e51575c2283c95229b7791841862d73884c31b240201a9, 0x107639687c28c67537e3e5a774de4bbb825e97704554ed25cafc489ca3af0a68f3535e5e13d589a890710c7df9e00eaf2b61266cba9a70faa19034dad02090f14c9f68cee4f89b30b173e0102e8, 0x2880586690340a72518e488d99de62f8f7ecc0645a4698d604c838a1e039f8c3f6814cfc6284eddfed7da90c4c4182c742cb815431e07b3fd754b5aaa6106821d4a40ea545a9f680eb6b07b00a95f397f72e87fada98003a6, 0x3692a4ba1be0e05ba4f28c3f9878b76de6122a2cef729ab7b69314e5ba58d04baf4cf4f5e45919b50c7aa8bfc371cc538826fe3bc1bc9d48893ec721a9be1a1801862f8304ce14f8fed6f8f40db0292e2f28628f137582a80e6b48a5de196919ecf290967a5a87b3e664130c453d011ad1f988010a9c7ceb98a4e0f2550f34fc4d2e46a1d0559a8ff9391d0fbc119cf31adbc782425c9dd42c5b89330a43a6c2e199f49fad0d17958087737c79261281fc7467efff7c30f8b4e84a38463f464e5e7aec677807105b57cb76295730e54843e7ef480bdf1cd86eba4b5b729ab5f8b3d36f416be2e1ee9143240fec0a10d93ac5a8cec7658291fba034ce163a37ca8f70e1d26ae0b7e8bb8a5eccd70ddd48ba70c3c8ef47329087a6f6f9d6b29efb8f8a5fdb7af8b9efb2f2c4a4366bdfba4d16ce41afcf8d10034f5b9a37e4a3edecb2a22b51b51565e57f3b7f92b71e58358aedd3830436a270a88d404300c17f61630bfe115f5949ed90dbeaeee5967b631a19a21e27a688e118f21614c518c7d3b791f7edebb100a36edb01ec0d10538829cb7a08b11a939c012d0961b000d945241f4a8ba4ec1205af89b06507b9a49e432726af58acc9d973147c092cb7c49f8ffa76a20cc45a40927bc3b61b1d40b31ce8b752c4034a40c276978086a431f19b165dddc1748d4b99818cf58e0d8911dc4532ef22bc5d5231ff6cc1bd95d33beda3df5550beb81e03ebb417049ce567cbf6beeaae79d0723d339416fd033407335390ab0015c5b225d02c5db73bef2e9b170d5db10fb2e9184f4efb7500fbb78ba1f540d7aa8e042a6e63f94fd40a9033e333825d8c8d779ac3b33074a80e83cd9a44264d115532286f2caecb41f97fb5f42e6216aff515b48fe010ef11fb5657dbf2a9036a8acc54f72f27c0926b292e6b87635ec983a1117a4d4b1fbc561fdb2976ef554cda011ab0fcbe31a01a03, 0x1d70e1ffe2601b9aebba5bc5b99760f4468b6ac804bbe2552b7c660fa3806ea01118dc1f44d78567472e52fc92a6343006c5638d9eb73f040908635cf6de7ef5dcabb01412a8aa8ecd388897124b5b05e72c762637cddf90543562d2ea66b283792a3f434c9763b2d4808fdf1026ba9206cd4bbe4c69fcb1dc2ddeaa4b05cb71666c236c95894d66d87b678e73901aaad8eabba98bf5b22de0168c7d7c1eb1e23290935bd7447cbb22820905fb8f5fd7c97454d9580bb3125bdcc60a5272765419a4da7335728421a9bbe69e55bda62a57a030a6d65a9decad26a664aed16066ddd089099b37efc51f9fb8ecd6a7df1975aed4abfdcd12542e435254405e7e43128d02dc2587044961e3a233a2705e20a7b0b31774b8f153828981178f49dbc6c998a2d1cc4a6fdfed6ba0bc5a8a19e77d17bd97bbe3d0c2972691725108f5d6752007f08b7db314cb70f8df3992996ecc20da034236eb39bc244c1d84fa9000e85, 0x43ddb6270024830cde77557038b7a770d73e7e96ed2f806f8814a77af74dcc76b97373379ec631efcbe99440377fcb99d300e1b70eb9ed1b8bdaac25aa7902fac655c2bc59e71d7591a3d6674b2c417c21d80751f6d59691c3522b13de1be7b8b71143d6a7b325687f9a2e011bce21cab2efe0bf57e828bc90d748d321f7e708f6ded33541077c1e8699a3bcfe06752235cdfca6e9d880cfe20cb5faf54fa3c0d584613deefed622c48f954f4b2d18ead4760e29422c21676dc6ae139c476d1a8be877e01ed76042978df5eba7bc115ee87d7bc6c1fd6a27cff768a73457e8c423348367f3fe5789da5eefc2b26f0a3ccb44800a33c6d990a23bf6c362d52f6a8463d94fefc4d9a23ea4bea2ed5c236a81df4faab9db09d22d6e8d8a2d61f3dfd6ca8080c434e04e259e7d69e186da5f611a683ff3ca1636da26b285893aa5f220c79ad3d6293f781348945d14272dbe0cbac1c4d37667901d41fc241f87fef1df9f8f69c8abce38e83d46bace8885880a34d64e7e6cb99d4766333281b1ab00faba513e29c74f4f300af44e4a67b1f317750defb375eb7d536b0a7fc91f8d87564a215e436f25cf0296c3c71aa6e1033ada103bf4966605ff0b2b62a8dbf764e16932e525ae1255c40de362356a8dce3611bacd1ff0d5279dc091ff54277455cc9fea68aaad3496f62b22db550e6d63f1910cda824ee12bb443a5cae49191a9217067b5c3e5cffb4c0192a8a38ab2782d095a40a5bbac1350e95ed0ef1b3e07c70254e278bd4caa993252d249a157ead20cd09d6959c1f30a4364ba0e27ef99cadac32d2f510419c3d48b455592fdc0b2948e78367ffc1c408980dfdd982dc132c87c8448129f0daf799f24f25d23b83b72938bc8c8b321d886acfb8681f3561fec325562a07b432adeb4eb16e2ca85e92bcd0ff770a3c844a056171653394ed4f2fafdc5578acb5e9c9e74f77eb5603a7989c978e8ba6e92d0e3b8576fdaa7545aa9f69cefe0503b40b5be90b3333fc92f8022868cf6f555f8d834632e871223a9fc343e12f156a7d485948a5105f0e40ded1f029ab7df04151e1ef008e601b1b6b6291920a852efe7a5a450a2c7567f01907b814c91daf0a2220289cb3d58b16760d0c069855db4be9d71c0a6fbf5e67b785b0b8f4f9e8eb393141e2531c3438dcf3ff14fd2859d49f45e88baabf663d41df5b295e5f7a6a9ca5b5e4765a19cc1498394b1ac1c23fd8d7032dd34e637f46e9f390744704fddfc87eaec635f2136796226e59ec0b8af358c289ffd720ee561fa94c1de33d51469fce8ad841b19f99afd3028508bb7c7d7357f6f7300f4bfbae3b93d7189677838bf372051f4bf0e62110c10031c14feaea9ad92cd6026b674252e051717c362f6480ac60e704110e9905544b64946b4e9ae75853c20e532999011d5b52f151f7963116ca7762529fc78d94f1ffceaf3c1bce6bc458927f452b7e07963566ed2b11cb3bd56426c5512170051959474e6478843290890d183ece3ed0454316ab7e9d20233eb3abd410d9057e83f3f7c6e043c90163601f9dc9664f6c22aacf132463ce7da2516c3cb4035e3ab5425a8816dee8179127db58ad28e9b4cfef5c4f222ca9bad8918eb561b47c41393fd08f38044440e81e4f6bf046bb38e4e5fc08914e0aae2ef1486d35996f72a8319969a794913d28eb70a98169d47d15c12c657e072c0c63bb0c22f1bc027f38d34f9146f49799100f315ed257ef9407095295bf4dcb8da28c487edde181c8b1371619c55134e34d661f58460b2f393850e1d13717be6c3d46cd31dbb018595e67c33042b60db06f74155d9ef4ba219f771832fb29fb0c1f474c0d573bdec883df15246c209f8e9c7593a4f648f23f88fb93a57134bfd3a41f3289d7386d8328c8ba960bfb98dc81c3aba11cfa42d7c5d9cdaa7ae14fdf8673f8a290e43a52ca2f3a9a3bbaf5bf25072d0dbd0d8f93929e349997c50b4383b358c608287e42a32cb47837332fcd8bad6ff8345415d7c5d6ad1aea9942a98589c6dafbe5700a88959b27bca526227ff7d1b115e6407ab9dcf8c02c6bcb4a6b253dee3e2cb3dcf999fbc6ec2e441e4e9a68136c9a9e5faaa267652775ba067b332305a3e23b23282393293cd17d9dbad7dfd510b47e83120210d3b538b7ce2f754a2c2e1ed380fb33fb517b19844bac53f382b48d878997db2e6e1f762baad2ef0e41965b0833cc8af8ffb6057660baad2ce10516f05dd4999b0e7c33ca7596153cf40e78e1e09c05bf8a6040e059266be802804f33dfa09240304bf130642ab3c5ad310fb7ca09895fdf87be06d24f83f22743ae9873b4d28ba53b9171d3a370baa38f7c2409a29efd768f5693490d529a7503f635dc843c84041374c3f5a1adb2a0fc137c341ade119ebb1a070efb1a0a3ce3454ada3bec9a6fdb2c7fe58b64d895cb921ee31d16c4244b8e08acf225b68398d69ec114586739421196ac3e0112be1c1837a7818857eb10a5db645a0c02b9e1b8381f0cc4de25237ba0315f7e8046644a965ee467a841f55548f0cb004a396e49cbe0fbf1c4b038d50b47b29c53cb325a6dacf5952be74d464a3442f67d0ecde169d3609374543b5366fda054eedbd68038209753d8becb7425d01737aaba4011b9a2a7be492066b8085baa527e1ce0db2a050b5e68d344ae526138ed5a4b75433c193ab610504ea3eb3e40a2f88cae9f5705a3dd3376f09136680e63d5a95bc978801ca89db6de8756b86b75ad4b1dafaa04cb907aa20ea0cb6b1fa13cde0efb134411d3e8dd6a298cb732e34d037fcad7ba1faf2eeaf1206ff74b64f4a9c71fea14ad7843a3b3186eaa5f0bba0c44b371e4f84cef0a5ad593250a48f246ce352b0dac259110a46ee24f193aacf1fac67c076a742fd4e912ad60bf2ce12519c839093a319a5503915ff4c35ea26410a4678d858d275cdf97ea22b6fe9f02d9846f15380011337f73a822ebb6ca09fa7969b9bcafbdd1ce9258b91903a9d644e54985c99e782dfecf6da1ef5c381efeaa5e0d8f2f78ac56c6a550ff27a84a9dfaf36f62dba7599a2798bd38c0ec3aec7268a8ed60a63d166936255cfe9f27a38c788494996708ff2b47d3440a802465de0f0d322122c2de402c898cf855449e83f3192158baa2480b3c25e565b3b690acc945f6c689dbe3bcb341f6439216bb4db946a71cb222d333cf4b182e82, 0x40e680f30394973de754f0f2f78ef7b8d247c9d52e49f8ea0e5254d376480d1752beff8e9810409c5627265b71708a370666c024070876a68a131820b58d24addf55bdd4dac0fa155508d694bcfcf9d186ca6ae356d791cf7880d9e5606e40245f4ad4f414e19c3f753126e32e636a133b62b9719bd58f416b1ef377eb9028ad8bb28670b429a6e8551f67238a843197cce544659ae88d589f06e6382ac7ff68ed0dd62e4ba074eb220b2f2599ddfbc19d5a18b907d02b08c60e7851188d8ac7e1a4855ac891e54bc5ccc8bd76037e12d82406b2af9a55c40d78cd4eec1b5424f7d16b1c24c9309c3e02fa6c5f4fb02a19cf319b8bc74057a4d6f9540ab95c734826cac9150052a75934faaaf68dd66617958aab65577796dd00d54313c1ef05a9b100b4adefc54cfab1c604d7e3125a6fc4da47fa66051effc7ca1bc2a17e06ffa247d5d468cc60a1946c5cd18d64f3208ea18f70126cc1a1c84a0b5d2a98809cfa973436586e5bb0a857d9bba06914dab288b966a50561f8ce1a843c0b221f3a4570bdad680f0e54147f70cad3a812f9a51ce3bceacdf1b02ae000ee5, 0x672708e99a057cd547d1dea68635234f1ab0e41127453c75d6cf5091971bc43dd3439c4663ffae754b5c4cd815505489ea7449c619511c220e2807409445a97c8b6af6abb31a67752eba5f3faa0068e5cf1516ba4f39021cb0cc515e4e74a198606a6913b4f0756a5e525c9dc6937afdff1a86c547b90248e6c31a96cb4d740928885954774a764725fabbc8c3ca143770c4792dc1f498a7ba439373fb5b35107a81807119411be531afa48f6cfbb00936edefb659e90352832db69eb9b53d57e96e4f30822e0651b57e95fa5a9faee865eb0817923a575c746b0ade7f9e798f04cc76114c0a8364d0db70ccfbb3df5c24ff4597bcc8518370aef684422d7101e103ff13b578ab89b18118336f40435f755a9be3d27b6c9a44d0a4b1bd91f358725f907090d371f1ae9f22e44d2cb5839f40e15a0dd4da4bb2676f31a39e13bc17abd9d517b6142342b03d0930aaa26db4b5e469680744e303c4908ab2472d6aa5554fbbc8103a1494dfee35d63adf79461a501602169a470119d2ff48d270aac30c339f534faa58491e3ec9b5cc9b8e275b7a1c552cf30f7910d5cc3f8c215e0cee6cec821f394523954cde4916917db951d476d7cc6a8e5f7da0ff307478e0f2a54c7931022653029ebbef46ca3a57e270431151b864a62824534fc92031a3b4e5df6d38ea721104cf1c536dfe9bd67db4ba38573041157316aeaf19972091ffb09d03b9f544bab3560a65df75a7052b5ed2623d8d27a26718ca43fa1ded3da0ddb28dea067b5625a5ec4625d73ebd02442ef2a0fa9b15169bbbbb31aad6937e6eb60d6a1833f8496560a46dbb145be833cff493ad2b475c17056106b9144c126fa8a436794ca12b4ff1c187a1bb7cdbf920d1a5d732df27f92e2ad0dca54a8795f6ea14424165e3353019f91e8aa0d7582a5b2f0fa54c2602c3efa3e1f008a805922086e5db23f823f2675b5af7d93b53f5c767255057c192a5c23e5365fc59e36fabbac693867d0e9b3aeadfbdb8384601543d1c2e690be6f339a9c4033993c68bb7f66b8c8e26e558814ee477667da8dd4905ce749cdd451af8b2f124402137521214534f198a0a7768bcc1ee7843858afcd74c4b24c74cf79e1d624f19f48818a947f940fe225ba08bc06576ad67ab4921f2dff2a2458d6d2df1c9db78fff75fe7c928736aeecba47aac057f6bf96c525d917df045b39af7be73ec17460d2cc9a2de6bd2898c599b9a40141166e19a1326135a95cfae4acc0fc577342c04c0845b34db4a1af91c5d7e856a3d5c66b1ea2f02361565d05e3bc0e0abae84ee9de6f7fcb873139583438047239a492fbc5e69431ba43750ae97f9de9381638238c672600ef43320776411bb28130ee10dcfd7ccf516ec068a557d217c4b271464, 0x2d0a67682b550b15b1de9ee57e708756ab1c7f2853cf18ae1b4b8b478188082c983ad3ebb1f0155042540db7c64067ccffee90d09aadecf120720d47c22f9e232716854fde2adaf5b5b9bc03b9f42074614f2cefd6243bb8ef4f2d5ce740f449d9027fd7412b40d7dd0f4dc3877363f8b0fd8521948fa852fa70fa62af836413ec77fb9eb353539296d6df285973a26f32e80eea67c35dd9c3a2d3d0ef85ef63e564d6a0e89464c9d55d9f43d4c0e916eb3ded0d8cdfe7ad33050ac07ad24ce3beb58c630bb52a98c69a802825cdf9883f1fa7f80138f1d7a42fcfbf9677992dedf86fb2b60c294f2eb88488f020d532a3806fd189e917db0e6a25fa9964e41c4afaefbf98d9cc7a4f1d89703084f8ff19f27440ffdc467dad04a99409984eb2c27a89a79eade4fffcac9f831367e91ee32348f973c40f29e3bc8c26db7aa1514dbc2e2efd37e4a540e2a66668b9c9dddcfa431ee7d020f7b3fd0b50a4e64ec5ae8599ca655129f9f7ba3a73cecfb9d1b34a59705476c69aaa00efd6a04acee9f0e8704efbf5fc9e04b50198e107b4319026b0d9d68e4a29b9718e54ad961792b7395703069908a4b25d49132fd59c2d1737bfc31c073c01967792c513673fcec6db22c050398e51ede3d2ec4eb379b566fa8b353b2e08e823adb8f5963f9be136cf1385788b638885a8f96fc96c1420203f1e2d1e033d76a86d9385f78e0dad7f5ea7f19d08a0c4dccd716a18abbe74a7825356802a2ff198f642c072b82df4b25878e21fe10f13ad1d6974d5d6a7fa974cbe1bd5b9e8c1ba4791df649456331a174b139282f77f802c100e33514a31a3163314c013215bca15da3607ebcb474b513f7ff2e11b735ca4d377a649bc88eb19f1c0d079588a63c032f7e1892f13dc103364ac0d4aa8dc6f37f797f68a24571de7df2bad4da617766b499dfee443bb7667aeaa4bf347bc2db83c33626ff0fc200d3112056bfda08aa84ea5970a1253c99217d1c1437aa4efab040239a24baee2e94e7cb26cccc42a4e0ed26c4fea0572d2171c067f0aba26c5be71b0ffa5a52ead110fe0d7930d36315ae9dfd7b1c021262100714a2985698cb6437a928114d859300bc3b0e4f017ad383f44bb68e6130eff92bc1b30ec044988464910f81c1257452a78aa914fb85a2b48eae9cada08cf3434d166c5ee16bb1734eea6919727d1bdb2c3e26ed3f82e08e012fdedb7d9f2f2fb4c6b532226354da2e15c52d1ee90a2066ca9ceaac657b34366a8437609a2062929a23156c9028baa80afaa816b5030b3ab4a552885bb702e3432bf05d910a9c3b69f820edf725ffce9b53e2660c3ad4e159da0a8f29555f61a9685888736359241bf1a5cc50b4c0648d41750c8072c24ebb736294994c8ea6b6baf55d0e09df0526df9ff76b445b93f154266f1bbb068710c77b24eaa9739b7ef33338ae0a640e843791b7032ee6c71947b198be22d24b27e41a5229b0a57fd65a98bd12a95bbc81006911d27649dcfdff684cf3b77a2df8b8f60d6d61dfdf96920c13170237023f76b408536640823216f32ef3c40156499e804dde97466f88cae4647e40dfaf7acd96f5532a905fe58c1a7a220c3fbfb3f438f75470be85f5eb883835965e5e3bc836e48495d8d861aa55ba58f1a559c7905297f54004c7ae9b23d484bcbae279d4c98c330ffc6a2bb3da86c8ba17303aded5714ee06b0c007dc2638cc944f7807f9bc15085fe7343b5ed139f13b0ca0054835b41440b053c783db2ad5c0a511bac31eaf01bee76889ad80a2330dc88f16e7a607afc1285d77c43a36646d3ad9af3e22d5a8085e76fc414a781daae8f9d163ba884f8a809900413d58b7a9e394126dcbd9a0d282c0d2b47985ab34831073e6c7e2b157e370e53a140a51017e5644bc10ac9c01f595a85dbc4ed07c3b6582949057d7aed769f0f7d70c0ecfe9edd9fad84e9a7e2475d8aa2029d39487302e2ba2fd86ae436cd288ebdeb6ddfba01e70b792fecca55d48a76c531954f27b64d2c10335462022c3b7bd02905f42973b6e1aad3e3a4d1be01b9d42d5a5d10651dc1a12b17c7be5466193d47df517b3775f88d8090f273fe4a7ca35bb1feecce2a3f6af9a5f0e62dab7e21c15e4a179b67457899e9ecc87873d7a4c5567304e94fea857e532756a932b65be3fcd16eb844da4e2c71ea5cec7c61a228f4a178848bdaaa7750af528164b4809e1a3011c40a584b76e2eba193e4392da219690e0a40fa922ecf9c1f5ce6e9c66dac5f5fff44d769e15c3e21ff8544542bdff8ddc0afa0e906f1bd47dd68b1b6b1569a724d4aad0fbea6bc6a0a0a4efa2af28eb9a543345f2337632211835f12e028f4937596e0665b5b4f4fdcd89479e1c1fc6e69222edfd62c01b70ba8539885e7f33c546972aa2484a449c5bbd4ac88f7e21114df5087eca05d070d1b16b832671f0836a9afb969daf504d11412da8484b75eeaa876a43556059c64bcbf9a8b2666d02576be746512306ecc8dcc0795360eb9fedec18a10f8b2d77360f828db0e12015ef388563e523b1779b36fa234bff7d166ecf09ec912de87599ec0a7ca98de30c73aa25b55e48b8d33c3c9797243c3da2b65faf48c7586a6b2b16d06f643cd40cc95280dd68b688dac1a681908cf4a2e0d7068d72ce12a7949a780827af3ed3a0f2528a0e6a9f3f709a2f032672ad902f1c08b1e218ad4f3dec67c8b1318b3256e1d5193a5b50836c69dfad0f03d40d36d55f07ff23e33a77905817ce7c956cf1413d071707dce2a8409cba88684bb6c5a26d4f6147b0c14d4dd2268586e7efd13daf8a836783176c310357c726b170dd2c3d83cbb5c4d40e5387a54a207d1c5397ecae0b4660f9a5fc660e9b0374c703bf6d443ca2, 0xb31351a85a86cf391d77a726e6b75aa7f28ba39d8f9e3f0c4146c46d29447cd2a411a7bfaccaf9996d1605204e988d3588502691498c2dd3b15bb14d5892d8abd64b92dc20402104951911d993ad2921c2287bd9f7078b88531d669003f5bce239ae5c11abb6d3a175494b1dfa7b8d06a6fb751972ff8685f33e87b7094002600486daba108b4c95175933bbcbf57cb7b2749e75f30e853a20087a4bebe17b4ece2f05e438acdce57aa3fb0fa7588ab2162a53929ebe16069aeec3a448fcd37754562beaf7ac4d9ad3cb23f9137a6a63417dbacefb5de7952fd626f38fb07e6b9db73b1b086a676418adc1647c78c5e411da826937e1f44f2c3ce9cf7925f1ab69c047a4cdb7c85e7ecc38d62d1cad4f00ae88d62c9ad43ceae5d6ff7cbe3d1b5c9b7a1795395877735f4ca056c1d1e46420b7fc713dd200db1bef57bd3d6c15a266b5ac57ea05a4a066153267ff512c27495186092e1085eef6bade2435128089ef9cc012c11b2e47b4f919756caf5d020dcfc0fd94f423fa183f6d23d31d93c840570538f117b9d523982bba57fa5017689c372f5d2861055c60505762170541d4d2a9b5e37f477ad4cbb586f0b4c997c1ad0a36a853d896c229de67389730a2fcc0b866780b198ff9ed5ab097ce0a8e4329fcac9f8ecc951f937173b44759f4615b3fdc269c04f0a4eaa21d64fe1522f98897cdcca0a5bee59ccbf336e96b31e20a6752c1d4e353c01f632e645bc4a18878af18e6b780cde1c338afe9b1a9501c8193cec8ac919b9454dcfdf00cd4e4d798e5210d65eda47e92706130818ef25d1681b83f62cea989ef7bc7200bd6f8f3c12983be250720587057cc10783034ef290f00d1a1f9174a43f0bed6e02ff7eb838b349438ab5e5061adeb19ac79a6d35afa1ff43ec2287eb0de9600fa119f1369c1d739c63f11a2cd700d0c5b025ad6885a8c052ee164b858c1dc500107e97ee2f81eb6696b5d22f483ec523a1cb36fde3646cb50be71554c2a4740f5fd53976f87a227cc95fcf10305f9a4b4299048ded503b35dd03509db7c997847f4bb9f76935100b8caea08d9513d105d6d12552702696d8a4885718fd718fe6f35dba1b7ed3e6ebef5d53e4ec6d1882fc6f17237aad931d8e529d5ef577709747a0304fcbbdbe5898b411f53b977cd2ae938c718c6626d51210df76ea72e108a0276ca43a9db54b611f568e1c36657ce2b0162a53a8245e35b314398b957a61891c3349131148866beae9aa8795a66088976ce33e74e4beb592ee95662817523faf9d60f17c8dbfdfce0adca354431c6c7fc0c77d59e3cb28de93d0f4e8937ff382cffa4fc0c1a2516ec294498b7ca140a9d599727e8f1293a65f37e13a4f1ad5ce820f187eb0a3cce4595528847746ba93accff35a1ffbd63cef84d3ed992c2cb4b83c1b07f9c9ee807863f10b06e6b3a777d8fa5f94d56963d8d1522f561a29955c8dfd59672ba80b952eea1fa3c345323fc735a0729333398a7cec153a6b4a84e3278227122a19cec811e5a19c26afb26ce816c709a6a500d93ac8bae63caebded26de107f6fa269afbc97c4bba1f4201f6efec6f9ebf08754776bc57cc3bbfa11cefa7cfbd44f387ff090dbb36cdea6c0e4d0e00b80f335d0507a2b9e73729b59934e46bc9017699f23af1cfae5acc9b4d4940d21b4331b787f92d81d7dd79772b9cda1aa86bc35d6066c1daa950efda230ee26c1f259e75980d594f5989976e8198dd9ac2f0bc9ea7d61a774a8586826c3, 0x368306b37386b8e85267ba8c618a33c0ca2634f9159417969f2832c56dc13dfeb5806c0302562ea8870be7ab2d943a5981519d104804ebdcb4402ecb7d8f898a857c131a858321763207aa9d6fcaa407d6738df9ac3e9bb2d158e28a64b36d8243b68ae6afcff0885a100101c3247dda4c7673fb83b9236e2c25b76f60e70ecdccb983f8eec72f671fe441544fdd219577663c16aa5021f22c7c4d1b2e43df6109ca403878dd51655d61ba81061f449e7fafb273446c2cba407e19a13e57559119cd610c893a8860521186ebbb66930f7a93514467cd839c1cfa02a83e4218a41c3f18a1d6edbfe67b5156366fa8e8f034b97b754b9fc2fd1ceb07310cc4df6ca36519a6ed304b05887d58a303de09add1cb83417a775e52fa15fc1ee9721b2da47a9647f6ea8ee4c6b38e86a7be14b365843f413f420ec25d594419d9528d631c72d41950870428b31b1bc7114fc8d9b33022c23fba4909dbb6633c9d1d147e2ad10f2030018c9350dcdf06120d552a89d66b43bfbfad00790fa98ba9f8c1a43f3c78759072a8107a00b1a7d1ccf00ad3631a2ee732663533eaeaf6a70c239383ed90e9297fd4dbf207226836ead05d81c2f5c9d0af0fe8a14066a5e2c301ed9d75aa43c4a75c7e4a47b71f9c41c678dba1e70e63d0103063bd60bd6026c01e98ce9e217ab00b97a576f47817f5e71b110a6a1d27be680cae2f6b36d2b4f87b1dac3214d7e654db9cdd555573a643d3e1dd5179e6037fa46013c3c36e2cc964ad1bbe5e328af4b2a4e3f31af7d3a22d223c631590952cddbfd8bbd859c26021d69c493179ff964f9c3f91d24d8c5f63c97ddcecefad389f3886060f8b63fe986e792864e64bb94271924d2cc05491fe08ddfa594330469cc24748e339cfd85a2bbd9cdfd84b4b9f0e7f87c311a4f20733a7073561f381004818a85500483ee70bb52f22085e0adb24c7391f3d45aa302f260c05a351e7a91d75b080b4a38dcc88ce565fbf89cfcbb0fff3d1c10d80e9d4dc55f77a7498c3442b0e115eceadb20028a7b1d43816ef391c6541a095453080c9b34164c7c69b2060ae5e84ab3ece427e93e551bf52391785438e08fd17f238bd79f098367a11584f44f4ed3d0ad797381b99103f65a4a8c8416f100b1a319128327f5fcc52af83ca6e396001b256e779b57b27fda55dcbed0042805d278f14dd8ca1efb20bd89cff2c29f5e5e50a40261cc72ad84e6c7571ea82dc9db8bb6311e0b7d04fca1f958b94a6cbc3ffb074b5e6be9bdbcc496178abb92e058c00b20d90da3e8f768cd445e4ffafd9e56a4f4b15594203b481cf8ca45bcb7d7a974a94a1a00a553d0799d16c15a18d3009267a78d17a595556e79dfdf36a87600c3c7c41d7d95cab4652e7ba4b74775858217083060b80acdfa4f5799cfaf6bd93cd72c3868d5504b7df7dec69fafca689db972f912a1901ee63b84bee2d5f729fdb8e43960f480785a0dd69fd63fabc58dca9c37b2b082c8ba3651770fba46e6c7d869b3aa8b392f2ce30a7a87ba53459b496f30047fdee4ca01ab8601c2a7e9d4994a58c1c24bd8bb5e4def8a61393c46a4246dfb71d01c3e70feeb8c9f496afb04cef42af9e30f09980732ceedfd1698c727c2e5c8407069221c5001b9a90fec72697ce3dd3ec9bf6f98a1dc09f45784db2d46969db1752c2fb1ddd461b101555a872a1a0262840d29ae9d29b9f4f586d9d467a64f706f861de4526ae3f554d361d4bb4405b6a65f7b8614612aaed830b332ddf8cb05bc8311fc729042b8851d47f5a1a5ee463fb2b4f9d8c74c6a364b5f6017d41ae09a7f40c0138cf190f8f339409ceb97d90a58952f42c3c0fb61f086e2112bce52cacd1d625bb87572f00e8f363186d91c37d5568acc845f9b92bae118ddf7342a2971753d2b75521d4321e5f28ccf2c4c27e64a37ec3f697b8dbe1dacf663bd5be3b049fee2ee64b0be2dd3612d42a481f0695f90cfb42ca2c8c44bb75072c31b326209a1a7e6d98395a0b51f2e226ff76ee06831e0a586c854321c50bc9ac2cc6c3ba4d6f7194b032bdef0bae206827962d25d82ed2bbf57cfcfc0f01cb7f8f7af2457185616f3bf1bf1d80726a0116e1880df3ac7adac3e6d0c2158d33d91de18dc7f6b68eaa7a4979d47f3081e7d8d8d99989e3f84d089c7c44e3a5f93c64b5a9b9baf90af89fe587485b2236f53bdd04a076c1a6488528670bf775784681845e7b8482a23, 0xcea31b86c2af2d40920efc89317a2b9a8281cdd362e3456e988e53145fc8af8f326ec101a6, 0xe3e4ac20be9a9c203d9f295c1a2fe861da20c50c771d07db46a51458ace80324b9f375d5bb6ae36ba9702ec9b21e60c9c6d3f19cb31465aa676315f9f70d549afe5d7dc7380ae6dc94ca0f2a61342701895812813bea57465dd2dd54d2d6018fc517f4db2eeafa2c914cdf283d3bf9392ae05b027d410d7017f3648936b2018d89219cc28f8676915c8bfef7c8aa0ab2d98b8ad8489803a1f50e0ab585f45a0eb49d0a58abe2d6005d846c71e58ef1a61c9b6200598674a28fd0dd0cc9d80968e93a851fff10fa2640a1001f1fea68618b1b86dd56bd8d2b2b4e2168df87192f0cfae10903d977515160c5fd4ee09b6536d210bd3af6730652dbd4ade45509de6c46d80402e2a32bc1b12823121aaab77911613a74c8493f0945d31a91454c8cbc5ff933908e9bd9516c04187e73913c8ea84b66761d2988d4327416197711c0fc0142fec4cafac6d587f9a8f27275bdfe0c559eb3940c72a5d36980652802b777e5514108021b974da7b53a64a5b79e0b677db1014e7f449ca1f9fa55ab4720f9f93ac736ed654d452cefac5bfb17976c6c45360632380f78eefa63e82bc3238277c9ca9101104, 0x6ce8dba5306af3a46f771ff2a14def0139d849c42d3d0e6aed312d79bda9bcaeec7830bd5a07350cc480791d441e6bd931020d146339d8bbce2972c6513c4f89ae964f5b2ee2861bd748b2402cd6d3b0ed19efcb427ee018506486bab19b5cc62655008ecd7c181b400e652f3defd1385c3f1337a992046aa3d1657e4bdfc7f3b8aa505fc25eb575de12f60a5d7a7d32f77c432ff20c80fa7ca3867bcd8cc05021b7ec9e1ccfc9c69a0f0b391c1d84e11de29325572da09413326c4ee78d1827cc53a89ee90eefd31e92e168a166f1735b6daa2af5fc07dd05430b04655186c66dd1ce2c653d9f453b1eb3927423c63949512091810866, 0x7f94012c0c93fd2ee50ce83d7eff1dc587c2ca69f2703796435553f887f50845852691deedbdadf1192ee8af1003b8e3ca8f9a1acf7f237c6d87520e7532374261e71c421b68a06821a4f4ef7f853eca91988a0da498dbdbd376fe3da2e08cc0b13bc8c99e888730a63b4baa2ed91bacf9c36980bf4c03a15507049667c56fd037530ce11e5e008c2e37b7a98855ac40aa9379c8bbc3a293303aaec477c1df55cbe3f93e056e2b8d086a56ab5d9eea7f97db0800706, 0x1128e2b4912f3aebf293397207dd586ad3f1a3312d300d90a5998af9ff056036ec613ffd6cfa832420a27618eaa82eee8148bc2d11fb67c1c493a5cd92bb573b7ca73624159b4bcd5c36c4fdad1f5d19984ca0b52fd191da89e03d5a37d631aa142ed88ea54c1a6479aeb47bfeafb0f08a322d5411af531beb433cb37a208b4d30f5eb199197dc1b7207807ebfd7254dc5468ecb089578f88b6ac7847b2c5d5cff5f2da8d23008e1967117d1e8648b9e1f946f4788a4a75e34228dfd8b7f0e5ffc3aea6b998166ec89132a1ad06384668b6509a3b82c96e5db6b87e728b8bfa30d78a0ea1accf5e470fe3c363a67b6b17b29af4299ced34f913050559f7a6fcffbd5b5c31078e8c9cfa9c92fda0e46965fd200a85, 0x10b132a7efae7dec213c33cbdae7b7b93dd4895d89f2a851c27477d93f50b8c2bdc15f44d7123eb12cc7cc26a02f885bcabb15ef90541f3f835d6452a58cce9bc7391f28938ddcbc8ce79055bda8f2f4f75f74162adcde5cfbaacc5b2324e2680dd99605aa4eb164af2ad362f2be708394bf6e109157df1a842f61a41c9071b9f6b4876644d4c739b1a7baa64000afc2d40131dc63eaf0f154ff6e14cb7b7443f709cc49da01a30d5cff64a987431e9b4f8412560c4e7b7112c02c5bcab1bebf3484c71c3712113ff18ea196e7e92d41cc6d8fbf0372a3c5f74c1a3b40efed9dca2927a488bbdf30a556d3573e2c12b58c71583eb49fcdbbaa91cd09c423c9eeb0ceddafc84280c5c02bd166a83b75d7ee6c87ecfff1a660ad469b42fccd154f5b9009451813d97894c82ff9289ae717752920f889b3641b27a7e4e3a76ce45ae80e82c9b1eed5e8624684eddae6c92c2df5cb777e7ebf48a86954c3f1b6b2da992904ec7db420abaaeff259b57f1cfc4d2973a879a19568fafcb05fcf9384989db550e9f3157b0c1f3f70401747101827c237b4a8f89e6aa5f9201f10c10b84a7558286ba4a043cbb444fd5c307bfc1f071c1616cd7134e881a3d476cfb1b8f18fed2bbf692f688737db10a3679fbcff5b444f8e543d392c18dbb7e2efdf9ee65724e664d7516df6e6473ffc1ee8bcc28a95a13b2f7b111c8c6c2a52f272659862e06b5a6973ffb10ef14409d764a504195a5c5ba217b84bb8f315772e7330dd20310387921e2316e967c94ca6c91ecaf4322cc161a26de41b88017991930253970db1808cad4ec58083c39a1cb4f727831756b3a69be3f07b1bb225878d13f45f47431f5b97c35c04912ad190decd308615679bd3ce70d880791f562a7b86c4e59944e69d2b0d13ab1efe7bd1feb045f3f2e1c260906c247a03c04a2441eaff77eec7150b78b015de27668286a71976d93a53fe65a15e297917971c06024cbe61fc8c17759e25805b4f64128653e8b3b571502584d2cc85a02f2e0b48220b7edbadc3ac04d1e570f311a46e9e7ea9d6a9060a0aeb32efe6c69ce5621cc38baced4cb826cfe1ed2023414546542320f105158f698576272448f2f4bdeb09dc06973b613e2a7cdc0c03ba2ac4d0ecc59cc2aeba996e8a9fbb9e91d0bf0f4bc2b7a1d3c31f1f3029f9fd37b9ba58577c0f97a0a54a413570c2050fc5859af122ddfd9c9c2658330235babd6294c73b169b3144670e371d51defeb38c6bb226be8a9920156dc1212cf8f59a8c212c0f536ece7b432411064940dc46ef92b98012bb8cf87e51ab62a97a8cf561cba9779f06dfe8bd5f035d8d03046fdb2cfeb3e1274f908502863, 0x13a8ef5ec675b4dd5e87e0905b7bdebf4408f8d9bd7a19c41cbab1ce0c58bf14add894191b72d29bad5aa568018df57c2da43e72815f6f22c170f703f32e94a0334ff59f793f19cfa0a0a2d7c54dc06a66e97de4247058afdcc14327ee77f83f77a509e2dbca994d4b28468c8cc81e2e4bd53c97fb8017864784446c3cfc9e8e536b566fdaea0692da363fb541b9b8ae216bb12df9abc4a385591f3dd77f0878d82e8b490b406ce85717df8ae2cfa2f309f6bc4cd6cee76d493b58e77ea0a35816d0edc624b5fb88b454312176d8c9df6eec51401713ff1cf5618285a8a142c4298d770f461c0a30b21be256a81f6e79b4c5dc6ccacc3c2d67ed7b31abf14e49deaff8294ffbdd33df9f98f0d157bb85b3ed1b829f757954d9107695fbdd24418674575152a1ace09fdc8d007d7040337c75feabd11d0e5c9f68296f86f287543164c31fb8b17796e9648e530c9e9de82bf575b1dd6c7f50fc1426b58f2d9fa1c0bf4ba11faec2b0f98a4ef9528323370dccb46196f0e4e411adb3dea6cb61115b444cd6880915c82b58f2ef496411d9ed5fc7f7f776e7663279f972783c04e457010e4, 0xe45a2e689165d9bdff74205d96aa0da4a01aa133e377d7b1d3a0e36436b70afb95d0b95962b72571b846ac2395059c03ae0a0f92a25bb3cc4bab62ce24a5e6017baa66d3ed07184916f530b9ae452290f8e9d1892ac8116daf4374109fcf80a16718ae4d2a72c120e8fe3dc14c529cb3f13c2fae0468d8e905f987a73ec2f6c253880520703943e6878496f9e6b8c3a98197a4b1694c2dffa03b97bc8f400725, 0x37275a6f7108320d7a909f9acaf2a7c3bcbf3097142be0301bf6361aa835f622abea28a6355203a0c8d83bc77cd196727633020d8f61682969969d86e391adc18102e7, 0x1b0958b91b383967d793ab32d21a192a2698909fc58477cf380d48a8e680be98c2a48bfa47c46aa6407b97057117d468f178cf1ff8dc0e97e9b5ea6dda66b94bf64c1fed5862cd33426014c968e9d5d966ad9bed61708dba46bfd9dfb3fe697ebcfe20a6a712cf6d5b375a960453b2ab1e19f84f26d622042692b5d868e694e3381defc1ff69142a07237cdcc3bb1d2eedcc10b9c5b0f946918bf8c081f385ac266943c3e712efdca7b2b54999f3975b68ef6ce50ef1b92ac502f5d3bdb23fcb42bda3a9004b78f0a165395f4010a3a3ba1a62af125790f31781b9d7e7084a405366a1f0b6d1a6941b2c3971e75b198abf4bce485b575ba2ed204c82e0f0180ed362410dbfbe79b426f7cba630ad4ac099366314cb9ee1691b83495a5f89163d853e4e6f47eab9f66d43296fa23c9f6c2c0d98589e8707d6c0880ca11240641d1ded2cdf3e9d5f35e580b2a7bcbdcb34c1660e3d6b1056f89f4ddcfbfc1175fd6e005626584e92cda174be2f0d2cc8adb3a9d79359baa953af5f8af62adcba5a2338c10e4aabb6a8f0258a3a611e427a0a8d428d5e1ca7daf3cf43e6dd860f5520576c6b6348a48c9748ab2ed004ea11aaa3f838be7983acfb95474b531018db294f87d349dc17805e37364becf05af76bd6395014ebd5de34bd24e0f9509e4f7e79b58e52497540d66bc78ae3ffdb87aa3bddaaff0c483f14e427c8d28cdb2bec67e506e2d7b8136abc4b9dc33b4f0c8715e7a3cb79152a5211b2d6c53fe3a946fe10a970ef512c10f5ceb2e749b6d1cb04c7505aff14d175282c313878a3ad37b746cacc766d8069224dc7dae48d4f6bd8962703eda440f0e0686d8bdbf8f07c548291a2d6eca72f2a49f1ac686550c0d5f42f983d7aa39b254484841aa0de14b43e900cc624a6143dd6eb0ca967e901633402dfd6956f02b70f500f8199914e3436fa5f076b9435990f5faa457fe0215f4bd9d7edf4071171d41fed6bc83b356074ac6ec97a02970510c36921fda3d6605f76cc6ed79cf600aee48aad04766f461bff00968dcfdf741f887b7528c48fe497fb5092478feb39c2546094a486a22820c247da7ee37372d6610f621ac56ba0dd8399745791160f779ffe4debcc365c9ac083d77be1ef271d641651b4d18e2598029832a648183ac33b5211ca80921be18d189f48d961b7f649825aeb1f009fb03f0e0a9fa2ff20500ef4ab173487a72ddc49a2a3e22f9408e56103eecbe9d60fea9fc8c2055afba8ec4d0bc004df674c921672ba1dc4e28e0c7add27cb5b8e109b07c5c02ec605765bab4e56e6c7ed7a421dfdb6da265e6f221f880557ae8152da2c802e8ec4af96031bae330cd59b9f5efb3c5dbb8d9d0a26fc30d609891c03f0c9da4a76c3043843809fae6a4f012510cae2659974ec5c262eb760167c6c78a8b507d3cd5cc89599b7475a9d41308091c053e430c78f58208e234f885fbeb05e2c743861189c96cba2c358561dc467003c6bbab7e647b45cedeb010d659f30a4b72384020928c89fe35a9dbaae823d6276d049ca34521cf1dfb70cb1117e0da16007a817a77cc1d3a7dd9180502a5c797467f9284963261cf8bea5ce162d82163, 0x2c9a136dec62538c74b14405e10f0cc79c781caaff736d4c4f06898887c7529ae974c0dc3f71ba62478001c7, 0x95327cad5c12dcfa6bde746de26f3377221d065f157206b1410125, 0x1cfc0bb2359f7c6da112f26f744310a6c95cc8babf4c8200e7, 0x42f09fd1d7868efca3d5e8d10477efceac9b9c517a9aa451715ab6c36e0d3c5c0b48f0419789d96b6b99ccdce6bcd2ce10225, 0x6ae473bca452130e1e25018d60373850114e9295b760622b82e5ea0c60edac3a3e41966ccd6867d7c0f5fc43a14d711a5ec4b5c71cc904486aa85d2c4e9009bc9ec6fa1bbb7c52a47e47fde49250766c205eeafbb3796b21d9b9714846b4513b92adbf26d80d8bcc6c811ce6bd5af4623ba311de3a2ff8437008bc1a7fa6e4288b1db2c96b82fa7c5172312f7455438205e7, 0x388bde41bacc8a1b8ccee86cedac211ad286e3624802f357ca0d363e62098f2832a52134c1de4211304197abbbfd7e25e9902c8e17c105b4c4f3aef7209a5695937eb5d03ed9b63df02070582ab6cf4a0089fbef36d29199074ef76cb908c7cf5c6d02e7a4e0723101a5e48edfc15f21e3d21267007f4b25c9bf4c8ae05367521ec2efd0f7e4f7f2afa18931a0847f2384acf791dd4eda230f9cd0e1b2fa55f82f238595e28864e27f4174c39d0739098cb74a8263474999906c5fab2b47f890d504362d3d390a23c7db3545262acf13e5061f08045143f5f96a85c115387b368e63fda19d0a647ce6cce052a98400946, 0x4528b8d9916140f30d192a7fa16c7c2c4186c50b70529d259b47aadaae0f2b8eaa7d63bdc7c6f981f3a291da0f663050f1c2ad849cb6d2684c74066a0b2437b117fd61e02f70440ca1155a429439252210d6f7b34b5da104618e2e2632bb1eedf42c6f82c5660e13898ee6a448249a8b7d11fdc9db5a5f3611ee75cf4e1b0501d6a29b6bd4b62de6553777750d8d1e515f6cb589a6791974ce89d62e96beb89cf7651290839ff824cec6e30de3c63da15f2e378690fc6d1a2190af5878b6f9857516d16ed927a20e8343ad26649fc9aad1be2ccce3c56d255d93fb20939fabeaa759dfd6d30b3d261d1fc963797641f31ab6e90a19796230f536f856fa0169b1aa7525d75a82643b0715ba88fdbfc8806fd04d9178fcd1745e30f7e57282ca92d7304fb0ed4323788a6c3caf03fdc3c14b7607db3cba3a7e770f161af82f7b567fb214247692f3bf75fe1fa5cd41f4f740ecf2442579adaaa5fb63f9128b84e191781340e0aad8d9ad1aa35901862a95f6d5ab3e84839f0108be4e7320dfb805d99a01dfaa79ca13488114f5ee24026dc9e62cd74b3d2ad351243aa2daf914285707d300dad95fae2eff45490d3cd368003dfeb9a79568d0736c25a318639951b9e403e70426be0d1aab5fe7538816340e0cd3c8f81b03f6236146032d555da5da05b859c374a0fecb9c30387bb7e07aae882e184d5f91571ab190fa6b574752ad1fe49f890c2223c3e5b2c3906d07c11cdc055d747b808959dd52845501d3f8b70b9b1a78bfddbdf343a3f890d0f8929f4657bcd04a96dbf01aee2c10f941cccfd593b5fde57fab9969365df7bddda01864, 0x1d5b38c76ae46cb5c48968e55a709439ab172d8f7013e952d88f65c2d8c7df5920bb0df528adbc6013036058d7f1eb45b2187b8c69925cfaeb9426a4bd4f684c0101c9, 0x1a9f6ffa236df4e22b386b2dcae75ef2e9d83b28c030c27f0afca791be6be95fc5ed29408e28ccea5065cd392dd5e3fb43dc753473c07261e87a2bb08af55a1e1c6287e2073348ccc094cfd67b89e7397b40bbddb5cc3ac9c2296692fc6c086705b98a31c93ff24c4c419463945f1cb463421fc34252035865418fe0108db9d846ea7cb0a615fb9b63bfa22d39f9d94fa2fc94a80a28ea90da0a0ae10ec00eb7c9615c60a74d479bfb33c58a62fb095d955f37c571f19df21faa7a8df6e1c3bd2056c0e79e7977c8081cb51f6a33f91b923de51fe4ab708b93cf758f63c55a1643cb52fd17f3dc983aabea7899e15cb8706308ea3850adc339108fade218eec266e7a7d131f61122975f200a25, 0x214dc47344e5c7e8f85b596df34912cf418883b8c09379ff204f7453f7e78118913421aefac235b604067e9471ee36504d210ccfb2765144272c1f7df366f9b6210b52b7a07b88ac9b7a8be0a15026cb7c089eab9842da16384cf1f90e037348348e5d90c587403c50788743462d09e96d89c012ca5486a2d3f43bd4b9d02cad7764c7caded5afcc7da6bc0dec4471a301b2cc1d627f95913f88a71743a324b566396557125b4d759beaa1e301ddfe98bc90d6d63722baf303571acc14e01436b59e4406819f9fc8b42b85ae0c0f959c263d91976effadeeacf53ba4c9597f3bfceb0646e187c3aaec173c03d9a9a4b2423f4a4ae6a5682cdd58a937d9798f835ce0022fdc2de5fed5170c2ed833bfcc2b96dccc25cef6e14e1bfed690619fa471ce64f46920c7c5ab4bfd372a1971a255342c63d0b8c51587dcdac4968fd8a8d72839f98aa8310f2e2520858d480bd3b48dfb9a78c3f20eb0c2bb1395d5dffb33af61b6ed3b9605eacd852600344abaa2b653996cb1593f18900836b4a32a3e32b270a4069cc2e2208f6b07200b089bcb365a9b5ce02fa2de4924091ce0e59fe21c4bb9d81fb8bdb255cf5b7469c1ca541cfcd8c586c473deec219e1f6d6de169dec3ae5c3cc04959b55f5b194828e64bf49c35b2832ba15fa53ed39c4e8393f4b481aafebca6dd6719a4b8535e35e499daf91932adbef72e51af4ef552ba2be080908981d00cf3997027a9424c6f7ec103cb78ef49ffb3d903f72ff45f7a3a29dfe3ea39039953207ff681120748c87e74246c631bc546c3eca145e2261c9e722dd3fedc070c9a36d7149bf3c0d45565e7edca8ef2c90bad5eb306c7e59f2a632879b856708d9599cc90c0fe07d21dd3476aa1c51888d76d1f590d31e44db62c8a9b624ed0bab503c196d1498dfe742acb746a980bb921d34ffcba0ac623a9bbdc806c2f92dbf84e6ea76339935486b1ab016080db5f7d7e90459af8d55ebcbea5c4b4ab9fffa4be8b0fd1766bd3a111f787ec1971a7ac974e626538cec660441521a1763366008b94e90d11a5caf5a710e556b7797d6e4f24b95cdfc6a5863b3abb2371cea714d02bacd712e192e99afed40033d467e946e8e7448fd9e73adad9e8a201c58354f664717e4928592524a98d9069e8cfe3a24498fc12abf5cc38fbdf0305318144a62f0042bd173b04aa1e60f08531eca61bb2cdf27397820fbaaea25de2a0dc156751b120f64a76df5f31d2d92dc5c75db0d39ced8ffbb64065935a2127d462d02bc7f446e965d17b4d92a0360c7c16fa63e084d0d6c87cb2b9be1d46e75e768e7358c7613b74cdfc89ba6df4facac46c75a64b56bb1f691524c78696bdbb26c8ed20978717ec252c0d33c4ef29125bec540806940f9fa68626ce71223de84f2bc33a4147e552ed2f37093ca40168bfeac4fc08f30d380c76b1b3410eae8a01025231ed79572a10ed87d918a8ccfd73e6072b9b327bcddf189b012549c1a42d1b286d93aec42e579ef21f8479c7c0a500ba3d7ad38d029b5d0753b50dd6f597efe606509a9a922a76a64a62a2a82e7190f7b2fc7c00bdb70fe31aef3935a5aef28366e7b28365905dfe3804219e9539c6d005cc12c8ff053a3fad10022e8793828d0140dfb3f9a24310b124aaacf9afd97ffff41cb896289aaba178c11c3e1a2b66cf64853e36fd744d7317ee66a5f20ea714fcafc977ef4d896d4a466cba618831c6bdef8a48affd159351e173e87aec1ee9b0b6e9002a8d916106edef38d5efb7b6ad6a46f76291a0d7b9ee7452df434ad4b33de39e98fb70f9e021d297504a39162180502c549e6f8581fbd1db0b65d4ea72e8f5bca62a700178b4a795c30bbcaa42f26a405d39c6dfa055b810d051921390ad84c5e0251c941257af2da1a26130745cdbe0a2e2d0dd7b36e7c92a60d5c3da8ac156b1c78c72b0229a9020602ba7bc456c7655f0d4bcc11553b17e570cb2e97e144188afc610d828bc826a90a700f89be51c3b2764bd1431591cbe889c73f8f39856e591f09667309cd2e00563c8e18e917aa2a495bf3942ce17ecdd659c7d023e447aa70bd92d2a784c3c32f4ac02a235a5eeaae10a7071021416f552651eb00a59bf1fb8cd346fe86b503feec418016ef859ef87be947f544fd606a6a425fbf45f98dc3b05b48917b06547ca0d9585cb148ce16f8370e3c070f11209c376cbafcda5064474602e235a90430fb67e9152b43262, 0xe56cc176d5cb83777f9144ac93e02e9b51913f782aa1c19735b97817bdbbe962905bd186fc55f85a9e9141abadf623d17d3df4e0beafbec20286, 0x30506bb68ed0e6e5b66133e059a4a670d4474f2c265d762f15f62fc9f31ddf28cebed61d728394968ad7c297180038a9e9a2832a1be2f298956f6b4b2ff7315e505474550c6793eec0d6a105c67e5ba7cd9f8b26e1bd42430b83410e1a56c8c29321f410862f701fa20e7cee5e7f46c2eb11ca4d403c0c61e07e07c6e2b8aba845e335f4f26816e19ac2f27d27f63fafefb96be3c940c995e52b662289fe53376f62c56dc5ea4101bc69bba46e7a81897d91229b872a7e44a34800746, 0xe2fb49bf799cdce4b97d7da8db3be64e20b234c29a88f564e4ee121c77fbd207b60107353ca1f23f88c7ae92a62b2e6b75815d0f6c841673278d9fc169b350e8b9bf8ec901db7a654a558b3ea2a514dbaf440f85785c145fd9331a199119ae034010058470974848510f5f1baa55fcb3586d6c743f6597278430cebf7c863d40bcbdd3acd286a64f17af8544af187c3bce5746181521b58c1455ed9a6cb9e2d0538a246b1c4ca6dcc75040695fafb4c0e7de717210dbca3f9867fc65d7796343de8c630473a776e33b2d2069c3f3830931d167ac8f4017efdb8816d5dcc7fb1aff90d6c06cd3761ca2c7939a4512e672fecc012fd6b54f562f4cbe95d27d73b3b62ab0e5c660cf9a36397a1eadcf0749f09cb7efc3bb06efe919957bec5adff13b08707a2bc91df59d7ac58fc75d369b068abcfdda7b0e5c7ccc69277450aa109e4c19aea49aae23a8ca72f13dc178b92bd0027a5b971f713efd0035bb201f2fe506507fa2f2ca00508386e7f631bd1f4c43740d8984f02a08ff4325fb016e17c5c92c8170a790eabb5bb0634a637a59ee32058c7b194d3a9c7c9ee0e80aa752dc3736c91f0928e220ded474606ac11d5d010a4, 0x49e3723ffe9077692b5f195d6fd37444a335c21ee052ebcf8a3d67eed66f858256ed2b8607f8f8c0970bd286c2557c9de23775e8a252678131f2f87c5b59b85fb6543d9cd97b811a4c9d6a737bc19cd9ca65e7f0efbd220e1ab34909e7dc4fcf844d470877a5be22bce793194b08f10f6044d9f0e38b30635360eddc53f26622d599767e03961992b52d3d0290197b3c31bdb76b37a494340ea0940c92621399e6a2ac52740275e379bf9bb5f563208ffbddeb1ee938f85ae89ca1f7cf9eb97723e0ca1c53987ef589f431f549323399c3ddba07057a78270fb9c8269ec58bcb87e7120b4b51ab26734ae5af8034ef5c5e1fdefabc342f11ed85127aeff083f58d011687c4d8065e3853f50dacbb75d26c099c677ca5be2e36515a332817ae365f35c1f1d187e5f4f74ab3e22825a68ac90d3000aa5, 0x5f92657268b3af6032c3f6732a42e1d926178a3ebe17886c464ba883655e30b8bda9e679c886353331fc61218c7a1aa30a2854d48809a6402ed78d43b0e989789ebbc595cff8236d62f7bb49907580c8c45ce7549a5c3d8891277cdeb085d7964032e8a2836de581540102c238f77cb53db69ce91cd30b47c3d83a6ffbc9928f40db5563e8824a26eaef64ccdff24f020607, 0x89aec88923dc4630c93a1d1786ada2e24814d8ff1cf1f3d59de8b7091923830a657d14309e6a287e4f565d302984cc5305d8ff37baa09e2e88b6f315e6d2c7a2c3c81dc26fa35b83f33b2720f6de4164817b5f9fae4e0cf8d87834c219468fc880777be8fcac66d01d97f014f75253fb7b5c0b8d53d6fd02d50dbd5eadfcd9ccc66dd05c575df0fccfee68a505c0b2d9fd83b3a851887f478a2fcc7f51da6701f2614b888b73ab7e778106a8c1ca446bb9f315ab1d111564738682a2474eac5cc89e3d514068f1e00865, 0x15dcdae68ac25778be83d56279868d70352e3ab3c564ae265d0cb0972636c60c7405e30b3e40319950d746dee4a2096895522b8c08cb930ff2849c181f91c25b5b4f23b71b5702541844a33d9df31cfc407ae511dca072667d79e3b31b69098cce72590f85c3e14bca93deb6f81126696c74c4a62dc2bccd7f639b180c24bfc60f2b5854c57a6ae4f0c4d6fc237f5ca63510e8cb226c603d925eefd439c16eb3e425a2e39c16e7be815d19827bfaa8a7ce255d037533b0b8e08113fa9c1251439f672e8952156ee007e5, 0x73acea5a5c9f9a60a8f271bfdd4bf940ebf2fa5087e55a46017ec680f0ee87e5a8d7c70af83d30176867f9509c0e365c6f62a893d2c9585816f2a0c6778bc52b4a9848b025885f661e089d9748084e56910caf40f5ad10875aa609de9b9f1be725b5d6143a0a6bb16b44b4031a6c6ecd768ad61c30265a8545de221f0ba12901f08fb9c4059ce005e84e2915c5468162878aa52c54db7074b2973c3b0df9795b4f5f33ce9a80e93f5c57cb37dac2ab4683621a4518a5ceada2a29d33eecb597a0c61ae935f09c2795ae3b98c8ab2112a73e2a08e45600f801befcd6be9f309a844f22cae6c3ce0317d485affb0b30ee6b7952e64257af67d047a0ff3d7e612eea8d0969b825621362092626250adcd69f5cf31839da5cd5c65ed6363f7541ed2ed67eab1615ff9c55f154de633dad2cd7dc8718594416758707be4b810fe61ac93ae19decb45e049dc106f91d43e4236d9d57a9f7d8836c53ef4313e129e9ea74c55d09e101f353496e2e01d5bf7d60daa67a3a9b7fd04ff21155d54d8e4f15de7a981859962bae48136f02dea832cff0ebe705453b158204cfc4222c5414c9ae7f14a44883e534ee22e04ce019a1e631cdf767a9250a35567b442d0b978775f09c5eb7ff9af892ff034310aed28a28020decaf0662e519480eb5ac12ded4b57771600e616a206d7c280954f2a60dce7746a5603ede9eddbf1295a2cac30e33f0105a52cbe4395de76038942a6585cddda2ce458342fee0edbd9a578dd5b2bde1327674f4c510aee0505e3990945d73b3d7b814453f536729b0bf8002a4d4f5c7328784fbaa7a9fa0b78eb40b2ecee53ea9fa1f314b5eb258d798f0d076ff8fa7c1a6b18a9efcf1ca8ebbec3acf557cf8e8cd3bf07f6603c39e468403856976ba939a63640428093ed20e7409cc5cbceb36e83b2530c5d26253e7b6aa8a756c5179f7f7a4778142096c1f1757cee599f0df6fcba276acf7b96c3ca58c9fa03b208f1c3c097a848d27805977fca56278e69adf094cac30ab35161b59ae33979af97caadcf837d2d148664f419912b2e1f8f80ddb345b866ad44414ec2728f130f75780808257bea31f549e8c97fb8095a17119d50c3c92354c56dc6b81135f38fd2738ca68f280b5ccc806d55910bf590495365a3e1269e50b1501e47d154dbd6a479a4cb4172daa48e8aa34c492fd2aa8034e137f5151f3404a3f27270517c113a630ab155447a08742d2d72b76b8f7e4be98ed1d2095fd8f06265cc6d55be4321392572e53b5eab6416f7ccfa27745b798891a071d052f47991d75c187b426a53388eec721568b791b3cc561870c7e80428cba8bcc0c4e59af3190092c3c6864249d4cf703010b5eb13080864e663d4781b7d1e820390b4d5cca0be57ffb73416915492ef15b7ba88b623b974eaa66a6f1c6f6eb787294d40c7cd52b4ea8ef5ac1a410f5b4beaa3f60868b381dd57e892b4d4184e86d0daeed9fed20c6057086df89d3886ce6c6f89cc4d2e8769309b8b0507fc7d35faef1be042f4a629006c84f30215ba2d739939edde9c4b21fc0b2037ed6c57da6d18b21bab7eaa601075bcfc0f7b8962c611fcb00852e30c2ea1f616762fd8ffa457876cd1afd985f4fe66e6e4b86ac2c79340f4823b02860fac1a82f07a8bb949b65a5d04c846d770eb9a37e97abcef08bc26ed4e488dd5e6b412814dc1abd121f76a2ac9ba9fc2bcda8d013abb96ef54e1820958de36149ff0a8f9f5e94bd8e5860399e7b52deff32fb3a95fe31b2ad3259beb602c98d2fd1be3390e034ebdf6669b98c1fa99286504573a77e4d18bb357ae6f7663d5d2e50eccce6fda487235dd7269afe7f3fb7d37f2a69c492cc83f0c25c335be6bb53aba026f953105fb9edb90299ab01cd64e4d532582316ba6c6c7c5a04b4e487eb0e67bb5cbf8cf4690c32e91e19bb35a200d367912c4cf70b5fe98dd70255a937886915333a244a582ef9534d61b405fabbe21a9e2441591e077d53f8cd4617133790fb8224a081b57791a1782f9770ede14346433fde529f6854ecb622cf3111b1177d16722722705ffadb60d119019b6fbd429753419bc52eaf030d5f767110ada545828a06733abe73b667d0304163c36af875b312abae0ab58a0a4cb7927abaf5ec4f47faee958759a26e2b3321dd6ace71e5ac04912220e2f6a157ecc8b708ef3f2c32ac050d860153b0f374fc377b75b9b1c1aa985c5525b3f4751d4f6c77f0387d32be3770fbb81b8c5145d5aa4ba8592a6c6524e51ee53937d7446d902da1a1814b7112cff8102319cda64e809625fa3bd8a29d317fca74304b775f1e731d52f68e826c8826c765c7e63582ee8a46f73b6f7fd5c404b4ee109f9b932f7445fcf72b38400c8afb9e2c34ea752f265cdd872265cdf5e8450ab7b031eef1b5a9e9c8a602894a47990a180f28a267a4b8a88219b3fd59a401acb5c7809d45c02d05e64562441ac6cd6bf58f25955c56d895567ca4f964b9e7dbca351ac302451fc09791439bfcf1a2bb41b11bda7f08a6cc978f23cffb1555ff6dd863fdfa769389184b2bf9df20c6064eb639e694677e9ac4da0085d71419b3f61baa829e51db15d22077450dbb117ecfb13f1f776a57b5c8ea0554db890462faecdd3a68827bcfa945a86e69ad87e62c78a448313826034d7dad84d788d74026bc9336262328140ba6c26b42beba1efd31e04cae3250034cd6df7ee8bf31e94f1206a9e10023c151ab41a7d9b4dd41439b972698e5cb1f8194e856d40ad14c72ba9565b6c77b67ea7113f0abba38e8c3d7a7d7da39cb0b49aabef907c903dd139789f15a126a77d8abef8f240059c7f11ab67616b3ac5f07acc137a6dda4e3caa7805e7c929148f322390936d4ebff180b65a238c545285d38f3552a8c0e753740eae4b14654a878d27052f87823929e6c59fce2d5427b63f990b6629c7df4bb4ac4c249af0f47d9fc6208cc80cdfb51dad53d2257b66fdea5f4f0b4625a3717917eb82d8e8621ad5da64de41bbc07968c9c5bfaa680b06445bed471dd4d01a8eb1659661844654d62417053d7b4a8c3e7abd041e7e908bcd5efaee2f0764fbe50f89c5f24c16d2ee3d616080ff8622aa2d02b094c8746acccad4c8912ff648022db3ba0a0447bd5b2eced2bfb88ed2b7a095b0a71e11a54a3f2b74173b95ea28b07451409cba7205390d0fc2731e17323dd9dc4438564864fefd023edd859b66113f26eef59b582b4c75eeb501d48001e6d6ad605693d82e7f239032918ffa38a9a5be5c5e7e1dcef12f59af3b4a0b3272af5e25bb10aac8e9d8f98a2a37ffc7c6cec055c1, 0x3e2cb64cab6b56bf21d02ac752d8282e1eb22d89243085b311ed5dd2339cd034a6ecd2e1dcae4f55b6a6f46ef0d72eab37d63417f87bf14342337ac1ba69344cb906b5a1131ce3ac91530105591daa44970540d9648bbe799683fb833e4acfe0163b1fe0b69a2ef9c30beb0e7bc0e05f75ce3b535c211706ec6cfc4b17b2c532f9433ddca901fca5a800733595488ce1b3d4bf0650179dd07629791bd8c0ffcf4d4e22c5e1b4a61ead20be4df03d095b4162d967b0591684f47c2f206b26e41b00a828c76c305117a0923b384dcce3a025e94d0b914649df7c3a80c7b3ec65217725d9213c3b3834d6e8e9f690ad5ad3ddefea90cc958ee36c756a50c4c34b4b698376bbce6678f20f1982b5afbb0723d0f24a289bbc27fadbce2a0b7e26ca2297f7eece88f15034237adf3db8ad679cf51cd12e7935feebb63dfa100407eb30e22c32dbd7e2e5f53385e2aaa61f4d3a75f177291b46b0f27a98db95369070add7476086080fabe01ab63508859a70bc3531f1fae50b94184fee1c68dc1364595c3cda332194a1311b7bd400f65, 0xdb0d96f85c865d5feb34e93cb862a96493f938b4c0ae5cca524cb196ec85ef8ee381e0cced4ded0a4911665376456bc994776e9921dddd466bf4b64bd31ae2413eaf786c0a5f2d0efa434bd9697ec04a083473d830f7b1fa42a547b2f7500c9fefddfdc411473aff00666371bb431c7755ba9b779793308bd095fe8dca97a1af1e60fa0b76c0e6fc4828dba42da092976b33b38fcab54dcd539b15ef36a7ed75da16d7d129f22b403ced86ab123831756b381931f15928b831315d1666d06aa2fd4c424c18bfbc4a417adb76bdaf388db04746cd9c3144e57b02fc2a65381b82d4af6192ccad820ab680b3bebc22ef880ac4c955cdc80e579df68f37a52efe36ad73a032ac28db95d9bf1b8494fbfd8a1fddac2e19d04b0f2c09f70a59062870b990e869184ac64abbb1d232af460f46e3047750fec86937d9361665555e29ab4b27f9200b7bc382c4b63ef86f04fb9c9ae2b4754ef32c6375e83429e4e5a5b76102392a5413bafc2777e0426d9217de12d1063ddd04c80688e60b198cee7a0cc519062f21ecc6090c802c896eb1131584efd947343fdbafccf14ba747bd6673fa71df75a268757cea2fd222ef827c653956c32b55558428504784d831b381f251d3a1064361af56bf09b7bbb1efdc75423ed7ef36f971cb516f0ff9249c44fa1124ab8ead1e09275655df97c950bef8e4d8d3c560acb2b074485038170a2d10a569087a1b010dbd5d99934edf4f3498456bc34876d9128d27048be648707a3c2355f8454bc81f550c5df6ad2de4e3163533bb88a106d68d3452a1302720b153bc3533d211c09973ec89a6902ea36b423a1a1b3b5919537fefcd801464, 0x51ab1e2f766310fd3fd51d965f4a5708bde071b83c49644a5e4a4a2f7d3a2ae448d0d94207ea1848c0202, 0x1c8c6c9432b9d7b9c2972c31da94260a22ff8f3ee240487b62ee00a3794798b528e67817be63b2bf859d7f50df5377f3a884827627a82ea3c46350e542aef1f8e7c0ab114c79d6a012fd3456373d18d823ab95c3f4630af22f14c3994d6cff9fc99927fc1f899c92c0fa6a1ef9ca2cdd8f41d0f7aa933ea805dccb96743a988a688bd16475441688b830c1faa7b2bcd3f4bc1903ce3863b077ff426d579d32d6a06b03f3388737748d73c124ec7caa5c483152d5fe8ff9fc1647365ff4c863c41606087e99bf8dc2f2bdf96ab3ab1051275f12b62d4c1817c5556e7bcb2a5d2202414086f51fa5b0863f0977d30e3dc8103b2318615cbaead2b36da6628a626f07b3f622f4afaa7d385434c596ca3db9f75200525955a6b7ca6da99751d47ef1226692486879e063f9b9a7d2f44cfc168c0d39d5cf104e29fbba7f01def2a43859535ae4b46c75c90b9bf05abe32ed23c27f9488cbcf6a48b1c3cc01d1688d0563d64e335c67eafd0ae2691245e76ffb7832fcb0aa85f214606e73857aaeb365073753601cdd9a4c64c38b34c816ea0cb5e73072505475b63afc1735d190c200c2f077bdba13e6ed0faba3de386468f321db79813ef8b691164ceb4b6e3dfa1e0f46fde16ec79e3767d4ba2a109b47b5093d705481dbda9d7da165a26222ed8ceec3527dc0880ee6cd916995971bc499a47ea2174b7847aca988826d6bbd84e710cb230940123b74e301beef82d4415bf5bc5a9c216a4, 0x5bce0768d1173ea0444c00adc3ce805b25f8ea7a5ab75bef28fa617bc2b429aab237a9af807cd76e78f760d64fdf89ce8cedebe18c13bcbce2ef217f3a5f7e720f261e953b225b359faeb97435a9ed28dbf0fad46e3fe5d01785d756e4f1a0df8e32ff092f29381996f851fac59a48e11eabcfcd12a22ec0173df58d7cb255ebd8fa991bf1ba6fb277b1c34074c2bfe612e4cb04032d1ee994a0c55406b0a1cd27214c8e7a78c782b2cf1882b286163c5a6f5dbc9887ba2f70a4312d06efe02f8f1a763e2d4b88e6c7fe731a1288843b2cf9c5b11e76e28d01a85a2d249b70173e1ac28667624a36e8a44a9cc92edff2be5ebde7f51f04ee8fa4882de93784cf00418516c140d655006db960cf93977efe6b272ca94f372c0952ec291b0a10bc02e4bc8eab910aa2d3ce4b72c3f21d90b1613c82e8f1a1593423e2728fcaefff6797a59d4020e74684a511adde0929f2df2408de149e0c5180e2e27e745f136054bc385e829796f2f635442013e7bced5a9befcddd859fe526162616c9a90bb45b399fce9bef2be1e06d62c707ba57192e1ae0828940f3d99e7299268e8517b6c0505ab425f7afc562ed3ec5dd91df9d4d954d6596eec81da8dabb4b04fd3c6d07c5778020f3f917487852f2431485d644690b60d3f9310b2ef7ef431b81d75cd7ef8aacddc50a01e1d3958f53e185ff922733a68262677327d8c9fc666f827e2081edc88d0ace0598b559f55db923d84e53b9332c1e2fd4c28b05e5b493fb632ecaa383fb067ef67d846dab389a8c9045f3775cdd7bae733f07483e5c73812bc44c3434e871d5b17bc201a6466e5dbb550c29d9931136420dca0c839661100a23a34e718e47da4006fa99136d90f2df112eabd0ba84eca559bf2421b0ab58e5d80f8b166b8624bcfed39138dd0e060aff6f82a89490d26128fe94e4910d0a875f6cdc6e0efb7c34404a0512407f801ac4, 0x35ca91b80956b06a18355128192a050e1322a361155a6050ac72927438bd7885b19a285de5ffe08b7b153d88077b6439a5800cc1effbf264654858f3ed8a7a896b9bc476b730a90953997308c2a83ad6966283dadd25f8f187d6ee6f1411dd9f66780e8c2172867b2c6194389cb469dc5cc4f4cd3bd67bb2dc28dc94ee0416df72a38721609c36d9116c4b4c24386baaa800a153b267b12b37ca113214492249a5ee831141802c11472702466161fe60e663f3ba5269b12c8486c29e6d8a8f5d0382721f81032308a5, 0x34834609f7ddfdc608747e2d87405fec46a579a41c080c83858a03a13a37b188bc4432aa64a80cf646b7b14a957b6bd57b70e232fad5c0598baa22a29e129883b5797dbeb80ee13a9570ed88f8d79f8e09ebfe76f0f08d7c68b8cd448339a86c110734e3a497a375159ee2f0159fb6dcba9304150bfa21417eb07fbc5f4bb7976ad6240405d80a1f8c10dbdcc5be1aaa3f17060df518d55c9aed6d5e34dbd44551e8cfde8af778a61d1bf66478ff500ed0c5b585dde2fead227ccd1ba6394beaa8d0609c4df6bda0734a9b3611e7ca4b264073c8dc13e22a1df760c6d3b717f21ab7e4ab061d764dc9be56f936bb4bb68963072debb6e2cadcc1725e9f2bf76364dea69af7cd2f292415f6b0fb656642feb6904b70dae8be3adb470de708761d0b0e1b5d51d2e0cd7f2e11092d9f412b4e7036d6d0932f47b4e81cb2f8a18336cf3333ac9a8d6723b3578ae2fdfe8d22bc278b9e81e5730d9535583c73aa544dc17aa24e0f6ebf3309c85fb8b48591c590add18eb84fabb4036829162a96000fa5, 0x2768b59e81947df21c60bce6798c3bf60a7b089710928fbf1338489c0775218c6e815b6095983d1eee06fae63ca6ef3445f751b792e6b66172f11a07cd5ec719703e046dc38abfbeb7b2248d333656895b53ceec654a45073ea759cca319032e9ad87697e32adac3cb09de3c74ab837d235e9629e703ae656a3015cc38cd2dfe220e44b61c04cbde97aa4a0f68629ede3434b839727383810c66f89081be0c1de653713d3779dcbf9a1dcaf7b1fc96bbbd2ad9bceb1568ae26ab712507d93083d05f41d06d2e99c8ec74726d2f2228885680a5bdf2b5380844073ca76fe3d99f17f7934ddb9c1888833656c1ffd133b25f453e68d65a3dc6229a2c1659e17792e10c3ecaa4281d55721d8e8b008e82a18f9922ca485d10b6c9bcc61c8b2b90b913e0dd578c316e97438128c3e41a0aa2f134d0c5695555dcfbd639ba2737d6712b34f81fde2e91e64bc758234d8784cf3debb4b4e9763e50e53fed6ea4b75af921574c4da3a26d56a44051e9b77eab030485caaf39c9b2715c2c31c134af604e6aa0802cd095dbbaf3ed61ba4619708730d90698f36a4a4be01c917e831d8f2de37c1dd51b469ec75922cef0c3a31b0afc7efeb999035cb5d804672309ebeb2fd154d7ea8fb29d9ade76f98fec2f7a433bc2d696c52df49ed5661c389fa5aeec1f1ae11b16eceb010b3a4667fb3c236a4368b319eb804362f694dd2360cc58922e98893f082671f41e1d491866b67af502eedfffa288170631f6fe8e37532cd1424b28e1552dbf8eea04499c02932d32eea2be525e6a01e0c20b9cef220d82c8114f7d2ba070a23b1402fbdd1a58a06ba5b66ae266d4105cc5d1c8f52fd65e2b4dccad7c7edfa4d09b21d8a1960837e7e498bb1e050a02be5cc062c29dda2d49c4b38f2cee12d4ed60016984361270bcd60c95a1dc0a7c283ba0628445a2b3722737018e4, 0xff438dec945b1861307a1a20174ba766ed7481d7e793b82d8fac31f372bce12c447e7707e250b60e394ec9df75571c48f83d5bb8b36aec76e0a01db65acdf20d070ee56eb856ffe70f91bf97c861bee4e5cbdeba14b17d78712f1476bed90115aad03ac6f9bc47f4d344bb82748d64fcc5d818a951e3d501783e741485032b77d4397feb9586026e2ffe1a48e645eb4a182bacdb6a4be4ae21c1a1d1d539399af34661b08fc79dcbdc3ec14e7e6313463e924f80c9cfee4b6f5ab6cfe84d5fe2972b0c19f89f25f9699cfce592a371fc91f190769374ec78d47364207e6, 0x7a4bc89618fc425525392b9903d7ed92b5d8340fdfd97cb53c470b8efda39e5ac05dc029aa6f73d1e4869861eda8ad993139ea7efb059a4fd3071f9034fcbc11226da1f99b3cca5f59cc890d8bdba78d88aeaabe04d3c08f1b7bbd311c7405f12af3e7fedd766e0880e0cac80f11d837eba54d1c8b33f2ea09f507b4acc9cd48adecff0ab8d934341b697b30919ec00606, 0x7c6670c987c9d79f13bcb376aa1a6e8d8b2c0486fdf900fc85a4564a069cdda247e58652bcea7ee4d1594858bf6314bdf37fef8f3f124eb3fa008bdf1d02fc791f4d5d827c3ed9ba92a3c5648e4ac3da7108f5e1ad7854b4e8dddc2af806fddf6d1f052d4371edc7b0ed2c1c14449c9ca7d028e4d5bf25b25ac105a3, 0x357653d1fe5f907eed352041f9e9a5943b2e89c5a8b361c2151c177775e8aac66f3db6c2a598d7c1dabcccfc9e3f85166c5de9cbb62f48bfc408ccf1eea2b8bb258505f53ad21c74d8b5ae2f982fe8e1c3cb26f11ecda4d18d47375e02445f32b030fee2ff39ee7634fbab69d04b8de000506, 0x3e27e05c2df011a27f02611def7451b2c6c82e0f39572b55dc67f038cb7eb97a890b076219dcf7662fefcfb631f346bd2f11e37065c910ed662659e92c02cd2d8314e7fd238ef63cd75bf57ee851c647881b02baeca16ea3ef7df4ffc8f390958992aa9a413e8a62ef88c4e59e8dd566ab5c37ddf6f17ea7ca8d3321b26d2a1bc3ae23fa3a43d78dca571f5a057fe7367688c4d8fc01cb45fbca63e1e83fd33371b4f8d971fb8cdf739e873cd57256c453c1099d05b989499ac2a6617582410a5303cbdd45a67c12576fc0d6383acc80106793fa2a7ea249ec62f4bae565650cb12e0f3c8216c03fbb19f3e239df728ad53b97a592210daaeb0a53d97ad84ea26f1a3359a38124879b7c9e84635bad8024b2deda5ea09167388110e76ce807d810d5ad41e2db2f8ecc0a6d99d345aa390e164c1edc56e6e8792ba4cf35f05e575148590a3a24523182a016344337c13cc5a08771c17e062f9bcc96f87a19d1f889e4b582b6a19135eb7a558b3206a3d72ced67f6121e6cb48e49e828d0beae3d70d46f7b77da4fcbdb97f38282ee304f96d97aa2fad683d73ac19224177565379401b8694ceb75adcb68fe90366dbda215c70088f6f24dc57b21ae8357a9978f65e420530a05a8af95d845754c06a853e63998c57f8bb64fe0b94e5380b90e82221ea063b495938067bd351777c513d078a0ff7d55bdebc774eff8f5c16e9d1fb0b29ba0ef81abe4968d126c069bf61e7da2a319322225ae8912ffec3e154a645afe760cd105377933bb8d5db25c8236d346a7dbb3b67294ec8e7a76774439c731b65b12faabc2766daccfb2aa2dc3744522833786c2dda26f510157b667a4ce3f3484bb44261edc67ee34cc5a138903472e2831466fdc2cc6bc9ccd369deb5202bb6c95555390fb37eac77d47614c54073e9be176fdb5faaa9c604fdcbb19d12f77f0c82f17fabd4c2e8ea93607f17457b384f5548f15b40008e9f371d20954230c8df4c5ebabc4c791e651f00ff13409f620ab1d14c1db50699a61fd778b1b5f0b6db170c82b935e9e1dd27f46c74de5bf23c7818f1148b2e96445bb20ee466fbe0098a25d20421ef0a8ab510a1dd42845fc51ea52c6d3a7e23c1c9fd31e4ddbf47a32da733ad00515efb1c7f701cf98a26117b61a36796a0839c8b26a0a9cdbc7006ea937ce9cc442986c20ae7d470d457b9728997a2120fd319bd1e99fce3f7e7867894306ca36b114938b26b3ed4efa60ff768896c4655031a0be5369af8e2ecaff3b9bdadc218d9294ce497acff2dcf9049ffec7f2a04971f925654a5874d9afd3627ac6e37dd2aa223a84e8050e4c2212e475ebc98b6a83c10710f305bb8f21a9b811286f2e9532e3b4b2e6a31ac99ca4e7598d79aecd6c74c22ea8588bdfcef14940dbd3b9160ace755f4ab8f6a0172dbe17df8035e218256573068676f3fc1a1daf14d33759380989f536c6b1fa56608c1c9acd56344d82f856b0679d8886e15c46ae14088fa09910b75e8d5cfa8db0cc0382c9315bffe4095a277284d8b8efdfec939d672a7d1b54c3dbcefe77cb667871a8f5bd4167a3b5d54a821d65ffe5bf7928de3ab08b88e576bdd6a33a9e5f53183e0ee1d3e9acd7aa10931c995195943b92077de2c68a5dc23bd270a473d930f8452f0c79fe2aa1db37f592f7b346f167bb2158ecddaaa32f2a3898bfec1429db486b70a6032c278bb1b8e5b95d20e8e6353a738597b5e4f6163f44c99e631cf98a9d784e41679878f453fd20ad0910d1f7bfd9b31ce2be49616d5771a36eecf48becd8d8a9bae22ff9b8c674bf60126559c0d50e1a8814e97e24ffcbce6876a89b045e4c787bf1589ec6ed62fef4d02d2cc25f6723378d070bd5bbcb34debf7714531ceff10a5d798a094c72549fddaca45986ffc21d6d75ece87ef07bfcccf6bf8df8c5351563cd027d0fff7b0a93dcd7c63d993eef20f7a2b965026ba8ebaf8fdd853c4b44ce403bee1914bdc168e5c2c95772655439c562044e46b0c583302b6d060938e253a28ebfa02581e62ec25e93332f6141e00d6c6bb7127b2cd65ecff75247aa15ce7b4b5e8552cfab917444dd54425ed04acec306136df848e4f967d162857c00fca59ef90be35a7e13b5365aad170a67be4b35b950054ceb3dda8bbf5161d61ebddeee86fc632aa5b70618e8e7a23a616cffe06374a74771a8bdccd2cdfb555874f8dbca76a8b1f5f11fb6ee0ed57b4be4cd61c5d95979e0fc506c3c1cdf2f0781f0210717f3291f86f8a6c0d581552bc2e897fe67a5fb887c3a799793956a6225059599589a21e7e20c6fde2df00cdcf3cd6dd671122f36db8c2068c229b06ffa50612d2572fa1307b59bc90f288c82ca3af8bf2cd3550e83eba4d047b2229eb58dc69f6c27f2b725fcc13a3c9c4548cf8b7b902939cdbfe2d70cbf3ac41720779f94392c1ec7f98b8b9e1a056e3ada3a6365da127bb699ab8b00c99248841fbbb9cedfaa8b49e21c90ba1145fecfd95d781095c4534bd1e8993e324e7331c09d559b2234fcf42dd55439a2479a68d9ad4dbd342f9995daa360746b042701b469fe1f91da8fe5c02712fae54d048dd3b5251f23d606b278e1b35f77faba9a30aae41cbc711291757bdf53af10a72be8a8b521a0f7c71f78eaeb84908bc636bb7ac4d542ce249a7344d0eca937d50a4581, 0x262d15aac1d1f1acb2b13df8bc24537e525615aa0b448be3f8bb71d1ae3038ecc1d205659f8c1274f19004cecfaa8718db9f8db998095ce34b3801d53eda1e96ce4dfbb2224cfb09330aaacdb953c67c9ce43be28f72e8dcf6f53e13b6ecbc38e5422787bf66c61f553c25ab5d73493de97b53ecaf9cffeeeba1aed6a47c3939287fabe5660af58975448da666f7db884ca520dd848c33ec1d151d5a514e578f19bdcf4f3bc1e2d7020e25015839a1f05a49396196d5c0c2c70d424a23c73502a468896649975d796a934d8a41282889ca30e27c666f9a207d51e598ecb16efea98981600965, 0x26ea2fc1e37055eec1daa68c875b469bc1479da699d7875264c59f5ee0c010108, 0x18a27d91bb1727140d5a37a947dac7507e257af3ca80fa415b99ac9393fe9d81053e18702765cc47382cf3475fff28d6fddc018f0b407500f3c0f4eee723a383ccee6de250b280cae6998fe22c0c3362a7f4f91df82eb5ed175d3074bd2e86787a581a133c963ab14b4f652ea4bbe9b7030407, 0x2502a58e7425fb233745ff3bbe568f2728ab6c6514abc5079cfa39e79a300e1f60908ba4c9ae4aa745c675c508daeacd1b0a4cb1c432c76a4f001fd86a2cc6f82626ba1f189190b2f0dd512fb17bfc20105e3f189a05f5fe1f094cb724d135ed7d240eb6579f14e595931a29a9bd74ab6430a999fd8835950ccc0880e9d32568a4419d127a493a702713cf48e299b7a400fa9b0922dc5f43cd56416a12163abeaae82b8e96060c6cb32505a0209238b385863fa1e2531f00214454c6d6503390f87f19e1de03a9d09e9fd9310e0487da1426e639c76350ea20016f7dec55906ce2ff3788952b8775f5c47a189348a4ef684fd63daced082d02aacadb622238f4c301dee84ac98c0db546acd9fa894266aea8d2f685485d8a6adf95b94a22e4f9abd1965d427fb5a47bdb069b08a7d67e68458989693822229eb6565442eb11017fa76a4a10aaa3c06ec78d092c1406a4ad2c84a6527ab382fd25e6f5db4b47f6546f3be09bdf922b2c2a8f3c91c5ad9a70cc5fe67b0db0398a39ae7c58a4c09e927ea9eacdcc0ae6f7fed93e6a852bf2d058aa6732a5de8dde1e4416f5b7a0918ad72df52eacdf071c36100dcc1b3914eb81d58a9405646fe342441137f5e580861053aab66977c1233890c11685d4759beea9143e2c5c532e5b2504ac57ec7bcf96601604, 0x1bf500b06aca0255f534aa23c0c8ec2f751e12bab2d3dec05d4f64c2b37ee58f831067913150b8464834802c6dcce6206e6e326f08010249, 0x35d6060c0bcb1a9c4d4a881af253c38efc2a0d97ff73800abdd6aa03b51395266d400f76ca89016599253a8bcf3753f68037f03de14c2b0d941ab96e6fd98ac38383497c0b1fdde26cda87855a8365e478ff38dcfc0a154fd022d2f82ab6933a41d50b1c10386, 0x182cf8b6b62843da729c22d02eebba78a0568b070b25782c8f70c245bb890f876e9abc1eadccd98997c3946f0b08b0e1bf50e30465d91a2ff99eebeedc6937049b72b8fd1374e00c326312e53c0b04b075853eccd44391f086c664f33bc6872325e8d8f51ff6ff87d96059c5122f63646c7634a6aa672ff189abf69cc595f73a1ee2f9d16193484e010c2165eefbe8c2f4c7eeabf4398f2057c8d2e38905337bda9f153be8dcd6b48b4cb08f18574d318628009237e4ca8b1ea9b019b4965831cedc4b3c8a6c36fc34026b8e92d15165047e0335d97f10eda94207cb031d4d0174e255bbd15cf8a231fc4223392a430cdfcbb81f702a078787c7e41f3f8079d15d6950a6b851d1671cfc9358193d3bc66b8994d797889c409f7166749d495df2fe7d9b0d898323c7436310b387a154c6aa42ebf567f5af32a5149e7fc196ad3f30df1a5e7e967d1860d19236dd445593fab644fdfa1c4a809eaeeae86f3e65e36cb3b61f9b3c8cf501a9ec5df2f5af9bd4926dfc7c00206956790981b63b86824ca4f4fd81fa4b631dd785d367a7950473bcc245d2036310c86d039f63402a99ef224f2d559dc22354a740fa77df8da303af447978924d7f1ac6780b348c41bb4ae60f6be0fa09ca711bcec1f95887627a0ebbab32dd946ccb816a80562b33c66e068e3f06cc0745271bd1c394f91b405e4ad7b523917a2b131fd19d0c6473c588f7c45406da11a60ddc7780a8d525e001e36487ef5ecfb635db70c2b1dff7150220d0f15533167b718beeb71d6c62101e1db95fd936d8803d004e623eb0e74a60e3f266ceb344466f1b61c633f42b482d9804dfca74fcd3482c98d29b0bcb418f7a4ddc36360f0f754c597a1f0d195d3c276c3dc3957942f88ff2a25b2a06d0966b3145898d06c0aaa1a837cd15acb91b9957cd08e6e3728a91810e4681ca23343ada3dc3cc89c7320c09a51fea111d56abc818355451c4aeaf8a9fa4faef188da1b8ea59bc763eab936b5dd8fe751dd0ac1541922317a5ca742b53ad03adb5c8bd859e1d002c2f006e8e3a9a5af78341dacff3bece1387222b7ba22273362156f264b68dcc00a8c30f1168f9884d903d291b107baf822a6d0228e0b7b096c9d719cb661fab58287e2d5d7ade03712b1c1359f1163884727e0ee40e8569ea919e2bcc0d1843b26622dd39427131071fd9f7617d92ae688a16bc73e8f5c9b8fba3cbe564d65f23f48e9821a3, 0xaddfb4e55a98ac43dfb2146e484a4c69c8d40f8eb51381acb5f6a2a2dcdfb250046e9b9f539e921e31b0f79c26d59176bb72c2ce9ce1dc0fb4e8671b4b2ab7679d3d2e19268203c32e02404323821af2094eaf7e0c686c895de5521cf0241d69c0cef36cff22f728d3ed22a3d87d73777a40178ac0e300e2509e46bcd4112a8e35eda9e766e929f08ae9d0324115e667373e706562c98bd3502a89a4b5989ebf736c201e523c5c19b69623926832a7c3555bad3a821182f3491a2098893b906b8cc08536510bf409748605d2f639ff5ce4f378b5c0b6743f6fc040a5210e70520a82d3dccff6149461707bf29a06e174998c36057b40b45f21efb36ba9496fb63f50e2836bf36915119a6f84c7416bdf93c27bd21b2857804f5e3b473495be848ab757b58d6af8a2b2acae78429ec2c693bfe58821301a198d9780116bbd7c9b555a286b3e35c62f7929e55dc839ab3f94e2600dd8b3be4af8f6014cb72cf74584096f7fc6a38558ed856d065f48cc8881fe08fb27d258ce4116ccccfc8261668d342e5faa9edb9d04a8ba9cbcba372f556b72c25b5bf44d19aca89f3dee9ab136f8d0e1f8bc71c4a230b93f45f0ffe4e2ab52fb0bc28b842d081dba9f687ffd69aa622e24b5afb65a367181d4377f10a95a1e5f66b1d5e642d913a3d7397b55d0e71d00dc795508414cc74f3d6d5ea63459ce1171ad20ed3b2f70a61a5a107c70abe5d646deedf0cc1af2ae71cfd7c07f3b7eac841214e78f56eb72d4d7a61c13bca95fa2f2906aaab0bd1a27b5e5d1009aa7079b8cf1bb2871f4dbf4a2cde03adcc9c0d13cad457e18075a2845eb6dce31a839776d4253a0e45506d12c7ac2a21cfaca5f91e835015d7f1276a2999ebe9ad28cf73abbd28e8ff382426e7ec4cf566802d01faf9feb5189ad218e451f4d6aec66f8dbdd198bc8e20451098000b4b5d41174cc89eaee6a11aeec792843eaced31687558417dea998a96955becbfb63cc959844c49fff33cd2ddc10e6874d7c39cd727fce2a26f9dbc1eefd172be32b3d8684799a6eeeecbc023a8fd7b217105befc9d19f038048375bc99136b36fade87f5e3eacb83433e5d1023e50f7ac8c0e883f4987278750e13a1c81856f0812d81efb4e2b3969cf13f91c79ac48d0d85aea307b9b3c764d5d9c1c32ff8a2a1f5994efdbb070d22fb82e38baed68790e986637a5e9cfcf29f1e001ef973e1625730d93be4438ee459d587f73ed3d6582227fd4aaf4a4c438b1de3c4caac3da2f822257c57df9de7e62db6b46e8b86e97fcfa359483763dc9842385985813a5a7905974b40f44422069dbf6141972739dbf0a8163fb83f05bb260087c98b565184c0405bad21b65aa1f63f175f0a4f888ad64d18aad556287afbb81a1c0c0599fdd2094824c3, 0x147f0c55c0b2e11035a21a5db24e9feae610124cefdff22626e78084a0f9a496b3f440afa496638ad32b7c1820225, 0x5a69ef0619b205eaa3eb42e01aea2f2aa1139c1b7c6a12c2ec1cf96b725b327ed43259493c05bfc1ddc68566f4f7b6ae81f5106f012535fda207ec218ac3fc12a42d24e0859e12312a2fe2c9c34d67f9f7bdbc0b6c378f5979a6dec581dea31f654b25256cc09b8fc183f85183432d031897522bfd73d63aab837bfdaf218790fc9d6ed9f21bec5e615dbbb416b99fea1ce33cb72136a6174877f86f43bca4b413bddbeb5461d40c7e891ad12d3a00d6998854412867993ca5f819c13cb55e7ec1bcf750797473f4647c7176967c421192d639034cc007c6, 0x5327638c76d2a78ae7373ce3989f81c4978936e5ee86d3d9ac909c8410148cbf17ad632971dcfb6d86950dcead839e7413cc33576b76ab1662389ef009da6c7e1c3e848686f02fddc8859a6ebfd003e96c58c9be0da5c6cd18a344ba636a640f0cb8ce0778cfa2a895ac85450d7d8ecf88ce96dd8b94f6fdf21ec428b561cb3952d2a07511f00fa0c406ad3dd2b7a007b7519bb6bc2e22e94a918ffcda7996ee7d09cd4687470d6f3e93c56866fe7b8369ecfe0605804534ec46ebc93ecd1445c0cc6cf67e9da9f5ed346af1f4e7212f92c6fb132cbdc3d852155fd3150df36789b3fd69fe7a5e726b88486e5347511fcc11c2317d89a464f7ffd9f71beb060dffd2ca283ffcb72bc2a52c8608455aa23811e1dbb3f995878067ee4f658b0cc9b05bb52cf5ee9035354346c3ed60b38b4878aa81057df2137bced11eee57f90956f846d35dff5c6849570df4a997794ff5e050a6bf36d10cba9d45bdf6e303a2d0054320eb0de6424938fe6bd5329fd5f950cbcc84da6b537deb18ecec31c1f28667b95cac69f699de9170cff12ffa0a4bddc378d7064de2a3dce6fa3c4e1584d5e3b683ad5bfb798f66d1e86ae6986c2e2fabef448f2c6b641d828e080b144eb828e49d843aeb4468cc1e9fe2eac99b5b7a13480b384672472d2d3b26a8fa983281917f5456213665205f01524, 0x101f4024b2dd7ed4d1abe9a185c4ae059bb65d0e102e7cc0de6e7021c3f75cc8a544e152383dd9d1c28678d0c4b94400eb7488b69b69c365b312c2ad9edb5844ebe59e4938fd68af6b8066ea06dc654da01fbfc55a81151543096b4e9f3695d6948158791abf3ef5b46cae50fe18fb78036d5db8162a68014f1f6808da0f946ffc2d548a85a7de29e5ba9dab8f1eb1d9a04a65846eebaa49f00707e7011cc62152d396f422f14b84c07b8e813509c193f8b9809a5f13ce400a9c6311e71fb6b8598275797dee0b979b4a9c6d393568639e2f3f662a1a9dd7308c9970744f9216299aaead9cab2b480411940ce150f8cbcd386802a72878f067960d19a6a65b1fe98e491cbebd3bbd58e79a00615c1989f9968ca533a8f7193c985afd1d46a06285fe85cbcdafbf3f08a037cbc21e992f63b555a5d3f68335f54da7e46c74d80f962dae0a473b45f1124bfa2d7a9b001542a6bcf05d87db4b5bde68e0ede3cf4de36f87a6b4d05b2d5d0d0258782781c5ea2a93295be30a61426643fc590e63085de098a67c4de5bc48315d65f1dfbf6b0f07108e1271f085f94794fa4b57237f917b74152a1edf5cf6cebeb6cc20963eec24373513ca68860219a9ddf8e65060e9cdf393bfcc5e36d15017ed92d5e9378009d7b1f47a76e591fc8e68c864fcbed20ae94abdca3124b9a03fc3e48e6bce96cbd332a8c853381706e8a8d2c19e9177200a28e2bac70f38b0b9bdefbc77235ac62b5dd2c31fb7712001724, 0x4802e923770e117329da2f97855317e1622c45b85d826bcecae8f54c79e04fe4cb2e378c50243dfd8b37c2f7202797401224e317e47d7937042d3a058ff81ddc6b2561a75533a47933700cc43f17bc942adc6983ddc00b05ddc81f4ac0b4aebbfed9036d9f35887bf1b469c4ad04c8d9228c9c2a3cfde8f9ed19e526a27a48e7c78dd157f969ede543fcbc11d75468d48f8e202d80655ee5d1fcb631e58bb07284e1bdb0667db52bbd0e11b241efc8f75f9c726b15ff0ce693caeca60b27baf45b3667990d4d5a1cfb5ef1d990426223fc1a0c98f9a21946b653a0d457608fb35b119ef7fbcba0b0f9c8326cd97f2c5feb04b2ac7eedf79b6a3ff93e2f92ed961030b47cb247174944a87ea4ca6a9177fab2e30e1e320640bd1be9b87590fb12aaa2708a012be5020b10dcd01ac69c6326bd1224a3c479eb212163e7ee4c51ed230824ec12df04097d5f0ad03894038dcb43422a86784e0ee97a807db4c2921649816e436f07b8880d32929bace49ec5413bfa49ffbc75f5810b142dd613817d5e754a2cf39eda8ce1b56db431b1d2b51df70ed43d04d714f5aadf944c1ec3889faad790c43b9d5a37a914dc0bc8d357e75d137c1daf32c4c14c960987d71927e5131f85b30d59457f883c36c019c56431f7cf22ff914ac07ccd078b56f903011da70d4d8cb7bca41ff477ee7e921e98010b21248edc42e0eeb031275bdb78242c337bb6c071f4807216b3cd45ce49c7cbe15a01764, 0x116720d9b64e68c14d7434530238be6773f5d8f31a64f49b5ac5ce3a85d6879a769efb3ca456a097ada3bd5553e27e6ee2852a4b798100c0be835102c4, 0x322752ec70dfaaab7ff6f69e11820e0c64bdf085c520f75b73727d526e5830734916d4d83d5d65870871d3522db6965b45f0f3f646db2162e35f147c9b592e9d18b8102e6, 0x2712870f86c807c1ec27b809ccc8e3a8867436fd2b330f4a6f267b8d60ddff077a927aa7c4ecf7b116f2fbc7df38fbc183eced275ae43e35e4a4ceba451b199b18002c6, 0x395521982345b882f73fd37caabdd9b580ea7979de8a00168bdd9fcf1069434c72286d55996176a20753dd7fbd0e58a99684ad9f71aabdef4c00246, 0x51cef244dc5992c4000a477af6710ce96a3aa70634efe884a2c3630f8a0581c9cd527d0b5649184901f612303893e8bed7f7638d32d93b93d3b38f46631ff1bdadcd3e4d3dd801d8edc6f1ebb9ac0e79160602cc3d379b3faecbc8f75edcbfed28dddc6232919bdf0a549f6cbfd7315560d294f7443947ad0e28b787b1c1a4b5cbaf3839b6d861779c9f4ad6fa4084b09aa197c6fc29b3561e8431a16138f49052df1d9924174889d9ab72b16da5d23a312a6d8037c661ed235e12cf2c084f4f02698ab57a659ee9bdcb377a4ccaa6252b515a2cdb43e11577d5582228c6556b5e420e2a9200ef58d6564031619a0848e735fb32c5f6d7b0b7a4a3330ccf0b496eb39ce42934d80a8a5fb5780fc8cee00c65, 0x1311ff5c591f567a30074f1672c05efd133afc6ca0742fbe60e2c83dd6dc8183ff578d491f3cf897c4d0ea9ab3a432d7f5eeb838f8ba88ac37f002d1718e99757bf56543f1e369e047bf732caceea14b60eb7900c27791fc797918906158c10349b0188899e9cea6ba12f9b2a7f11ab2d94030baa111b8225c98d167dae068d38f7e52b709b40f38d07dfb50cdcaf23c87693fee2027a37f269353e5f1f2fd8256a097f0ec7102bc91ff67675414499a1ededb63e8fd0c3d45cda2df3b7a3fa111de5fe732258ffa5c77284d0d74633d48706c7dd4ac5abceb02fc58e7d81f5d7f27ec9dbe8f4f1913d26dcfcc32fa07785e16d71bf816e303cff0bf1f1c930cc5e0dfea4b5eac035808a395ca061151427f051c3c3fa2bbb551c87575ffcd6915f7620b9be23e81c4bf88906c68f508f870b9dd2590243b36c7400946, 0x239902bf614144663fcd182bdf82b85c07ce6365f19a4f7575ca493513fde16095246e780c79506f9814a314a490cfe9240aaa449c4a021d92ceee4453bafb571257a4625305a00c95df47414b4bdf4b062797f801776f3a255009d954dec1a681de551378cbc2e2756ec5168775ad17790f4b96ae4478469006e8f1d1346f68912da03c7b93d8acf4c3f9895289982fed0bcf9e62e3af058e6a09601250b68ce6631146173884bed6fcba6d41863bdfe049e0c007a6, 0x4085eb0a1dc1fdb4303748917e1f0c904c9f9fa137ad6b4ffa3e22e44be68d1baf3fb752e1f5240401ba48de0b526512f70a0300ee2b7bf480075a817f8df7326924e205f0ee47f8ee330dd8cd4dbe67a2a8bb60d10ac4f6d336f5476924e5aa966ac9718a2b0470b7a9431f76f4783b59dbaa2b2caa0dbf4e56b240f5a3c82490f24de0515abaef2919495e8057d26a7364106c008401728b75061cb4ea8164ff6fdab2c4c95075bd382018a275093dda928f741a4ae7511607a900916b3d3007fd1f99e88581614c9dd5442b71b0ec44a5d3ab4bad7b1f0c26aaeb8047572bd7724be9b371edf1f6d981a2aa88069bc3c8e93f9ba2c4ee78f1029c76b42216857292cbed1d4c1c7a15fc6d616ec89084bce600a6c70a81d7b4880f76e26c2709b23aa206c576c3ee7250d39ec8bac966e48d0f832e067d2e6299c9d390a4172c30dcc5dbdaa287b2b827f014bbd3b352a1d5b8686154ead9c3da85123cb26dab435c7ed77f4c41f182d75885a8e6d728fd52d199d5a608225b0951cc9ad16214218a629bfef35e7333d49c7dece116dae34478703a1bc2effb8d5457d97b352faef8f40e4bcf97a1ecf40367e17e6c73a80654e6d5b1d3d1bd3e8188946a6ff93b68c614c0e5efa0775e438bc9c5114c1dfe99fa205b0d1ebf3b0d0cb222f24ffab06854b1f54829425b804e05a3f9a8d071c659d3b8282fa536ea73a7cd824da5958a4b729d9d52379e560c89ce62aa2b48ee60bdd950ccfeeec73acff6996dec59ac134f9ef8c2270ada993c9b29f8fa0332e44ba1789c94dc0d27704d4546200ffa66ca77be7878dfae8ad06ae29203556a242fa84de4c20ece7cbf5fa5c9e18a7c8a1896d4cdf32a371f52bbb93a517541280ec06e837461dfb55b8ae8ec3b9a0013afdb613c2b0e23d764db3f2ff7e862ed193b953af83d83f5fa0f79079581eb8f92e9094b30527e736623805b9bbac4946e60a5a8ef2fc558b70cfb2db936d4a22b1fc8edd8a0ff3a90bb2ccab1ee353a5ad89492579fadb194eb499d98e775b0c6c34bb4452e7e83e01da3, 0x1125ee7f9bac0bf3f79cb539e11cb66b14462b607cfdd82bc721354538efab2b41bc33a8c4cf5bbb046373c494a7cdacef943ae545f73a8390e0157727811b4152bbb46bfabf58bdab3fcbd5f45744fb607c05785328bf3f1af3babbc8a95dbab78203e7, 0x1fd3deb831315f9695d0523a16362f8a56b731d4a00967956e923b5bdfdf48ec09a858706537ef8b25104f82ce42242b810226, 0x2906fbc8483f0adf06e85e2c58669a93f4b74a8e3d251bd8b8f0240125, 0x14db52290feff91d9aa1379df7c03d0c34021ad7e400e5, 0x1171146d46c7e6cf73444be4753a93b4fd08d6b52410936d83f4a40a2d23ab8408fd81c7ea75ef466d37f0959ff7a4977b060161bd2cfe491d495944c69afecb265e13046a0d1d2759dccb7fbe719e3d8ebd0763e22233780f57cc57515be7cdb32c7ccc99c32976a4479c67020c8eda11069f97dc2116cf8baddb1226e2664a97dd9150a4c4badee1144cecd8548aebb2b75df4ace766a6bd77cd8d40134e3a8209e22a141dcfe0bd168e0db3f656b066b76543f68a8a796f3b35c61522391bd1d02f13dea1414f2000c4c117819b2e8ebd5975ea54a7f8a52c2782fc6e907b235487851796083103f2e08571738dd85a988b128024e8856ff22550914c7d58ed01dbed48bc8495024a7f1f34b582ce98d3d800bddf35ee5e67ffe8fb7161697f0064d51b842f09f546021aa280994ab8f058ca91b2cf6ee4ba7d5ae6e22aab69051d557ed13738e9cce18f2f66093312a6cebd3747acbc7ac9c4b133bc4874e41d538e6fdc2633bb7a966df81d60b3d68b1bf9687b3d5fd88bc30e08c8e4c3a57f27d774738dbcffa7ed6b935e67a0b00d9cb65f9415ae1b4bd499c6ccf2ebe32a3f7de3cbed08d288d6fefb50213020273ca73dc229104c13d61a52029e51f5c83cfd51295c01330bb10712c89f144067ee5fd9ab55afc6bea7fdf1563e360a353b710c70d7df3be84092be9861ea6c3bbd8055f4edc1db9692267886bb821a7caec2fdab12f48a52f04fa0da3ac554e39f9c1f508fca88167eef1e7fb7ed41b3b153dad86d6999b68f7fd914e4a886971f97f67ea0db4375e150399ae83c2137cbead4d45c3275ac38a0c1a96824bee824a9c1538e5824b287873f7104a0ad46ef6a0e51d12e172113935a85f4d3e86f0aa64d9a17d491d6329ad03c6ce7cc4d0036118fa5fe912c28148c55aa052e989ee7ee089b781f7cd298b2bcf01be961ed0549b8422a5430fd1e42cbe1e15d1f2af48921a97df713b366f34395b079678916576d0349512c740d0ed564129c515f975d052b9c544cbef5396c9cfb45958532b9caf9be20129d67aaee4ea26c8256ae6e768129bcbfb446047af0445222b9f4ff697005b110b99bd0fee1628b978861034bbb9b55cb121f115c4b9eadbd2932d69820136e7c6bb935b64b9a2ec783e8da4528b37dc3936a2bfc5d2d80d02366d86a2bedcb806c87b9de16074bc111f98f495289d2b39f6dd4b4b905a895d747e83d3b880f32d431951ceea4c03ceb7a8ebbe51a0cbec2b912a3946d3b506fbd414f7d01619db8db40211e68ba6fbc8fadccb260c17916d2e86ff02cac2e46e47268d7ae09623625dfb44360250478e480f18fc084d46c04139a27c05d9b3145bf570cbcffac9c8562fd3858b233bebac5c40a8e4beb5e78457a0f5e3bf13934e7666fc4cbbe7cf7342c468e5656a9f3c6b5746bf226c79622844200a3644f5cc2dfbf13280f4d8615a6187dbaff73e568063fcc0bf53b940c2c29f7fadd6ffdab17323aa93256b39b0edea0489272ea0c2321a503d46baae5c273ee316ebf6e3260df97139da2780667908ef0841ec11d6ba193c8f66f8437984a51c7bc2f0d9759d0af3fa279095d4f7aff76d50b9d55b147acdc5d01128a41f00274f54205495ad86d716715747b2afc3654128cbe9c12e2d6d7c1e365412836c30856ecd940046a3a5f753d3432206f0dacc08a83948e105ae6cbd64017908a26611bbe4ffd04ba0fb59826fff5ad0fc7b1fef4e91b518709ed14dd89937fbbbd76ec9229f138d28da1a39f9d935a83970ea9df1e1eddefa1cd1e8e020193183ce34be8a5b491d324c2845496a09264b63cb2db9d5e67c64126c906c4693fcbff135f33a2b1ed14f58c1aebb21bcad097a80c29df896b905aad87103b0641ab7304e2a2477f800f0b08288f5d0f5734cf852a408f5456ad06fa52552e785f035403cdb2975181aeff75f0e73a2fa050d993efe3c259df0b75fd82f8029a376aa258db280dc95fbe4eab85ba5ec2d4939eca39e0788fcac11c89f71f647d8541460ff9b77f63efbe38d095646944dca25ff40e67f5b88a954a8eca39ccc9fe245e50004cce3dfc12f1bd93f52be03e19e3e86a5513d119562c2f9068ec50dc08e9bbccd9f626b154927a9593e71f289a12ec3a8abb25f3cdd3ddd604e4dfdca42d3d57dbb7f14281e5cb44f279763a634fb9449b697dae961418c1692a1eeba721ad72cdb5bce93c5e2c34dac5991ee7b940c264023d861ac6dd14ad7714a6e8579f7372baba03ff83d736cd6d500766ca1d53d6f2ebf373db09859c4e703f9b20b5897c25a86a1b25498b6b9f0ae7723c3fbf56e0c3fd9fc4fb29744ca9987fcd4637ae5933f03c1938e3e9f5870f02ac34aa33f837e13565965d21f1ec0d677f72303036f1fa48d9cdc799529490c131dc384ceebe2c8e6a5128a76a92274662f382b7325a165377b882c43121061a21f1ac47d364de88aaeab4c28a12103f3d1e91d8992434af6c9daf1a3899b82b392de3f50a6f6385d958d78b123f96d150c46a3391a569a2a93bd7476d71b46b9a477d318915188b5aa9daa77cfcc7f9b6ae7a94f0693fae44f89cc659fa42b4598931ea084e61830bdb7db21b4aa0d2e6988b62058cb988b7ea4c9ee3154c18dce6aee31a1818c61cc3e3d861f0d4e266b8aaf1b25203902491915312b1c8dae3dd570ffd6cc0dc4381ba1724c6205b4e3db85a509a8c883dc4d4273c4250bc11783a13ecd78ebf2f1849664f5af33e9fbc7c0471d4647fd6445243f1af082d5db4411f2c82e2886c2a6b0bc634319156437bcaea0bd5aba4a6e5dc7766623bd264392935a28b08a735fa60c04bbb951484edc367ebed8fe929c69fef1be9a4c8f43bac424ecba5edae5bcb71b65abb3d08e17e6d14ee13c512949a49c797f07351165d492d5f99fe4909806cf790c2a1023890a86fad8dbca0626d538e26f80518693a29fc7903ae4fd766d95bea3c06750c72262924104b2dd5223198aef22331b179e8c2611553c3fdd2910bb98d1edabeccd74b506445758355a72e30d297e484c8ba5b3f12ad822edfe4b47a4c3868b2fbab77d1a9ef2d365ee3adeaa6b3b16e5fa6e44e281813f5ead5dc6ba95b027f287911465be5041904506ab107a09c749294bcca0bf23f2db03522, 0x1e6520ad6285b27a35771458c7565ce6202531b015504e7a937dbe12bf03c006a5c1656f6d3f1d19aec2bfa5f0201e8, 0x9c12ace1333ccde22650e239e8be132352485a3c322ee9686c3df083901fe64f094d5af4d4ad4062d31d1db65508aeb9f8b46c00ffe362f6219e6d18f678bc0c4429fdce86e77c5e7e57e7a85011be15321f245fff5eb8c2f72db04fd90f6a3a5ae14eebd58d7dbd4b2b828b47dc3a36191e8d641aa6f43e1122bf1e477122089d9b63359eeb2f2142d609cecf2089c060dda173293514c25174d9965ae40099cbe7b85e0cf3800c43c4f007e3049505f2faaef986038b22ba395cfdc50a5da7a530d1e399697027ebecca5f0b9280f63a25414df1b8b4a3a7c33746aefb5328bf46169378d58cee1207aaad8f7f8990a6d58ac3bd678cdf4865900977e7876055994c1e317b165c7d4ebed108e0fe9d274a127d6ef2f87752dd42cc0e10ae5, 0x194ac5b38c7824a4360128c41b02c9027005a907b437e370b020da65bbd2b336a7b46e41305f90ed4d0c704c0546d7faabc8e0615be8382c8a2871075e3fdb068f1b84f18f8d319d8bef862c9d0d22186f1ec8247713d4b03b2e61aeede577b0dd188a1345c7e54cfb1df905e6155fd6fa2a256ef6d70f975ee223b87e270da71e9255d686a7134f3407ce884e16c78e3da4a50ac224c676850ef588fe917acca3976861606c1d1d62844846bd46b5777f24202cd448aeae247ae7e5c264875b4e746bddf44d57fb54b973c8c0ae0ebd244c9f988853c54f0042e534b2e26862b8bf65b4779e6bf7335531ca5f2463e8231861655c1db7bb0f020195f9099812d0e6ed6676e9ddfe34e82b8aa1a2975d5c02ca21783b9a684423cb2eed7a66c6fb6d97dc6beb658e62bdcdd70a8f7134bdf8bde511cd6744d89aa1a0ebe29194c73e0e89e2fda2c01b04c77c883d8834715ff8b9766f140dfa5a2142adc6c8877f3e8ea34ee39ceddb42dcfb493626dbaf019889931614c1c3281a69265f848d1d2035f9234d4aea03f6b19d5cd2f1c8c3d6978999c54a4ff121f11b568616220fdd224bb2c9cb11718c773409496237e7081b852f1afd13924b71ea56baab377cdfacd5b8ca3beb2806076eb82f273fedf3459235c7ca6a61f08429ad53042487e59309fa5da1f5c34cb6b6685241ac9965366bcd987589ba50129b5932daa2536c951c184600e2d870a9f47ff5f44b274989a78e4393eb29a6286273f49f820072a7ffd6e634dae33bd5ac6c44e7e7de8b3a659ad27c80c3ea280c3bbba61c9f242304872317a15d69d66922103ac0d64b013ecf37226e03d7be27c531e06eeafdb4ac95a005b4499c02120f641547bc369443ede76468b82fc502dfa2853bf06b3de7133802b25a8cd398065f83eafc8fa6fb1a3a3435a2f1086cce58473957f6422df6ad11bf9c9d4061be9bdfa61e95fbb6c1362479cb898cab5c76018f82c8e391b8f13b8a8c771d0ba95e600aa49e23efa06d03602f2c99c8bb2acd0f5e8d2a354bd69ba6c87f70505bc950615e1971ad6f89c4f5217fddab7f2c664c8d0b4ec88b99b0016648d2bf067172a6b41117fc7ea1ed54f58b2e47c8ef9eec3b3c9a7f094d84ace15c202ee21dd8de31110dad33c2fb08fc8a1f7e07eedab069ca95edd69037c866e517edc246ab74eba609e6cfaf9805379fbdb1684697a1bf59737f22b4462941bb4b9700938b3d6cd877e3a9231224e0172931e758048531c7a4b3f141e561069fbae2c0bd5d58f6ee45172cb1db4d6504241bc83c101990fe229a925934d235c9a8e641f5c26d1d2fc3542e46f53bf409522572ff2612b4a14f206bc492f2e74d1501a1916d06ff4e18931830162e8bccacc7883fb51c49b491c98ecf66a1e6d78fa6b1a3f5c8132dc69721a7871eec995a5fe7b51d058242ebcab7c48067e33d6560965219884a4b663780cf151d036a91c9acfedbb4789285fc9751ecb3a9249dd3aea1b0183dac060833dc132028c3e285fa876e0c7b4828e1e7329af8f6b3a7996bd038b2b05bb780e267862fa4a732f5c065ab8b7de965d53871fb7a4fa81c898eb166bb3dfa7cfdf403fd4a305ef1833570a383769eaa04a8f9bea7dfea069e7a6131726c5ba51e8d6b92da4a01842cbc194a5de33e857090d1f86bc1564add1457c2d2640a5829713364bcd4d7153adf4ba5e5754493bee2a26ef5947735fe3bf2b8394a23b0411aad633ceb9851289cfba179fd5c606090b6043406d3d5a990072d5bfd93d55eefe8ecaeea4d163ee953ca8c6d3ace322349f1401ee9b5554ac197bdb826e3f5e76e4d780067adb2b273b1e1d61791db1842898d184bfc2dd3092d6bf6db0b2e0f8031257a60e60d3639c4f9a8ca0d8c34e31e41a543c5e3b40dbce5137af0c69d3410ffec1fc65ace4ad212e28d1eab62ad5d218f982ac305292150de6cb8f3e91f65b9c0d2d16c751351598860d4b83173761d26c7074586eee6b4df09aad1e80b58af244aa361f35b68bc1d4a4fbed236f1f571616b74e18653cd6e0fafc6edd36de70f3ddcbc7fde61294226eebee47342e68bcdfdad29851bee335d21a5899ea7be2d4d496fc74c3e799309c36e8d6b70fb93abfaa03c70c193d71161fad38ef55f7db9d86bf0ff8d75958bd2a1a7fa9c62661a662da7545048f415ed0b755c56595b4a3fdcf15748c3f583a0a600c563df98ed97e4bfac9631ab8680f7f5a1e3b2172e1d4b7347223d4575fdf3f1844d40f1f4c8bc15b66ba336a462191dcba09fa272095827114faa20f8600aac2d741cc3bb75de3a663afe2ebd378068f3b26825e1398f5e3be890c476849e70e305bd4c870d0df22644665ede61555736325a6ca9ecdd4785b3316346d13eee48d711b3f9a570708f58d9d4699a125851aca50ffb19f4fcbaa0609094e80b9df87e998d7962c8a18b3df9e29f6d37f4cbfb09b432f9d937e58f0ee16596a5ebce9557f07c3a7e974d614464fc497f9920dc16b25dc593ccf044b009e8505f10e38e09a1e1fa6b379b70c7fce42dce82d2a50c2631a42f25f8a21e4770f1e118209c93f2edba42b5d2cd1033fa3b810ef865051d77d140f2661bedeadc1016468b8fd25675c8c9949b8c574d0473dc0565c7478e434a3c2fd1326aac306ec01af1de69847162f2e0c3aea3c0c2e860b8402784904eede76b21de973218833aaef0b70739230ee158d4dadcd00f39e9c35b5ff6bd93578f1796b381525c6e088964c6f901052e198b6bba95f3adcb6876d49aca1325b7a67c6ed389012c0dd0994e4c2d473b7740b6b34c9362a167e0b6602b615c1b19adb7d1d59864eec65243207eddd3b57737499dbc5c945fb321b1d022809b9781ea4aeec9ac844c3ac145290bc4d622ea6c4887caca652d1fbdd9b90560a6f61c21cb4da8bf3f2c8ec25188d4bb57ec5074f64f43029a5177cc9979a756f8d350b34a90367a19b3f211f34d5893b821e0dd30034a09cf2af1951c1d13c65834ed4ab4b80e45cb237b33ebd8d34db256fe763ed59a04dbf58af4b99c5815db8a3a0317025fe68144a94390a9840e45c5f5225054fa406cf35b666d1a1ee40b11a23ffcfb45213cc3dc2, 0x2d19a9814a30b239af88859c5b3da1316003f7a9e50efb752906b3fb45c422acc9ebbfb26e2c6486d1ad51178ec411b73b4e8870d0233ba180eaa2deb9b98632d7cba7a0a145366e423131c65426624b15fbe489720009cd52f01579ad88551564104e481977337a977883566457ce071588ea7a2b4f4da6a5d098da23c3f596ddc9336b0f8f56314f1aba96af0f999bfcc792270bc80c34c629867f50313275ab09f0c1dabe0006c6, 0x58db0235d455ba83a5a38cc0351ce7d4db02d6ddf238fefeb11d42140cc5c2bcd477d32a7f46ae33e1aaefc50f4a8cab15f3dc4c3c2f3b488ecf498508da8aa0a6fffec300785c6854eecd89dae9639bbd4cf95903cb4c25e99cfa99c5525101875b8f99a4424a7d5fe72e67de071f03da1ac68c27226826f011bfd9844bc0a6b9399d9f0455ec11ed7ed343e83f87a6bd784b167a042337d51353137c2cdb29d1cfa9c1cfdfd2ba077e084ccd8f92dd505ad7d67b0648925cb0d47118e50f1cddb0323d572fb56b316a9f06eacb74527bb770e11cc6528de57b064ea2ef2005d47bbb42f58ff4e93149500700b1edfd313f3b866fa1f39f36775ff83f6181bf320d7379e21b400ae5, 0x2cc77180c1227c0efe78ae5a795ebd5ba7d0a0999cf8c91c3fbc2f58c6e5baa02a3571e5545f43a1074982abc44ec4a8b739c06c2d8a3020525f412dfd9bd4deed374b3e7768e439362e2ac933886fd4407257d49c234a1e249396278e707cbfec8f960ab7abd3cca601ccca53436a8aa60d4a998862e52b1f29858de26b734870e50b4dce68968cc715160b77439c965db91d1840006ad0aea8f3da1b322ed6ee947346b2447cf1e57ae0bfa4f9ddd4022a862c2d0f8d2ee17397b345afedc9d70b6572c196621a85d0b433fbd08dc108a5, 0x3e43904b160433ea41185b1870d794048c1c543c2ab4c6e4b177cc8f0718d3dfea6e465fe2f0afab65060179711fd6177bac206f5434ae7cbfac21da5c0853ec1768998d52779c9648d6415e273e62c1663a9bc83fa4bd05c6944a342fd1b26ffb8fb3d8902037d897312fdcc8ffa511d5e2d9ed04a3292732e66f01dc0b9b73c77bd7441eb971c92d4022db799b97f7900531f166fa9202a9e27c5957c906ba2dc0d799f77ff2cb5e6cf470daab8ce9f1b397839a4213ec8540594120b5af20275ffa0a463831ab23c816e925ae57e26ca6b9adf8018c42dd8108e6, 0x516a96e683be6ddeb00dae949d76f2c50c1037e4e01d1a1b6a79b94ec6303ef440010148, 0x1b0f10a99e450a2e5adb2de345cb84f02b403d8d86f7404a3406f8b0c9e9897e33fb13085feae7995c8bac2785e2d40add13082adee9459c385b352014a2eff4e8719caba2860287, 0x39f58ce5a071360eaf6f8a1d3f0e8d3226838159c8876d49df01eaa21665ec049319c4b91b2a5ba16c3ca09ff0007f30d5f9f0baef00189d30b327aefbfa8102a6, 0x681de2fb865c13043aee87f833bbae11ac34bab2f9b2e43e8a1710b56c6c582fd7605ca1e43976f2e8d88464d6eb5e4d1dc16c8c52e21ebf3142a85a544206328f69ea26cc3b987ec6bcddbe9ffc1d8ae4553afb362cdabb754ce7746d7cbb6b46917a1cae30f2c5b0af8ce11081bc75803560e5659fd6b7d41750f7f80d2f905b683663a26a60aed23e39e0f212adc26564d18b698fe2640629d08b1d04557dd8b9a2d05f506b3776e0594b200ecd373431be53caa014cb510e93a3962ef4df004489ac20abc70fc32036f5767a09fe20f352a9a0b9ef3b3ef2b7761d21555f914067d5b7f0de93b6e52700f4b8fd8a486e709aeaf4addbf7fa92fa2750ce74470b5a15c9288e54182e41c3a0ed0650088429a10727f409cf55add0a8d9da89434dcabf76e883b4a7166a0167df43de1df8a9cadb599fc7234decdaee443a1b06b06a6825cc415f109a8705039008b96eda3d5103a3acc942396716e1645ca5bffcdce240fd217df9c65e687dd9ed9336c1d33390b5129b3708ae6ecad0c9871f14fcfaefbd4e12f1b39250cd0e72e0d90f3aa00cd16b9ba5436895e5e33d6594d637eb454bbce5e30ec3b6f27e4cfeba8852d34b33e04260897b23fb6cba5df9dde0a94c37762f2ab6a19717d02211931f8487488270cda83896b0644be81de3ba11e7ea5f84026e3b9018c0c2989dcd1890b2c89dcdcbbfe5b4aa2ad4f88535d0f92f05c17a91da6fe068a8664c2feacf5e19e7a259f42741384036f50ca6df5b74dc36e12c0249aa8e51feae55361ac8abb0f896b51930454bce16723fca505a7a35814c97cce087758fdc9cf1066309c3bfe5de9a56f0c32c4413115e1bcaa7c3a33fa495bebf57ef185c04cc75c87e0a046e5016a06328d8455cbf7bc54ad21b83437095762c213aa9909638db9307c533f867081c4708ddca6b826493934515636b42580ffd514651060449a9aa17dcd84a82892575243ace1b38a81bd5364fa35670ffa025d1d0c84fc8117b473bdadf48f655d7988aad3e75593688e9b54e5325b7f843202dfac5571b6799f2bcf193aed8013a4, 0x12b3556c103ac980048f4ab0db9660b19ca8bfccbe0bd2a28bb49c84757d5cc52469d32fa3809143dd44c443a59d26f55c3ca670cc84a10189c9f6dec217077fb5526ed8e909d66a857b1041db8731482781fb09e5eaaa1621d89ee3aaf05942ed0bea61802c47a5ab1c74563e39fd09ac823908aacf1e85dfb038512672a3360aa408973fbde21013e74a81f0d9cab01d41830b20071a397c78f5ac0aab33da161bed5083f7a6100527d9d3047ca9add5d1100bde57629d72eaa7f2994638c26ac30140471716037199429009633c710d970111487f22e02cc3fcb5cf6c1f2f1e50cfc26abf05696a93d1b56c27ecad356cb514a3a554523941e8a99d64cc6851eda46b2e28a538ad0cc26c943c84be12d0ad20b8240e9cfcead1ffd0e979ee51d12aeb60f9578aae97ffc5cbdd44bea7ea6a049fe0ca1e02709e07601621946326048c9cfb07f86a4c65a82cf859d20a6fe5b2cf4f0dee0e457a3a2d4e8116e87a10d05e98dca0ebc94609afed6231a000494b60ac2e52a5e801f4306134141a735de2cb3fe908f136bbac45ec730d6dbb00ddba62683f029831d2bd7979b096bc88bed596818c77ee68346e69f2437525519e5d4314cc91885bfd67cd42ba50d0a71404aa76be163a3f13e7a7a084bf8f4a1aac60491251036cf3bc7bd87ef3c4172c75e2491a1377090c669de19de11188ef5c5153b541fa79736cf48cca37b8a8765ff987323ae6ee88d681f9c0ed3f3a6f0de0326103a7254a00fd1306d040689f56e4dd31e35c6d9736a48f92c98f17bdcc0c60960599c4ce9cbe618377325f2149b1928d0935cf660b74609cdc06e3dfa91f034a837dca6d5093ebf946c4aa074d518eb6d8be53c6bf0688c57e889af83024abaf015cf080af247915db19cbf39dc2774c8018f5fbb830a06b14274c9f05478afc06d8d5b7e2f491e0f9dbb69958656c15c14183f20c94aeead86b7791d747dfb2f95293beb32596a66e5f0a72779b7581bfb4fba5723de39e3ba41073ede215ecbbb0de7adbc5e981ad7e9c838c3ef7c5b23ee59e31a52f2cc71072df00c8d60498bfde309860a6376c3d4e933c3b36e3837d06daf7189dde60db314e287f1a3138619b64a17f784fa71c9c9ad519489e7cd38b7d0d82cf5de944bcd0a0605649f37470d197c5e10ddda2d8de35fe933b78848f0827ac2a496b63e6de73df7314762df208fcbed7ea2229e0b815c2c6ec1ffe7f9a9e95c1bbc23852ed86f47378ada349125836a1eab79043057ca74722868e0b12fe8c15d7d04cf26ba18663a8d55ec1af0e3dd426b2e72073cf56a15dc4d1b43044a285fc3131a404e437f24c440f3fa9d03e18783c37ee8f18c80731388462b30db97c56d92764116101a1bd697c07a66713416432123593a0a998b22b6991f5cde57a01ec37ed0d8b135934060d427d05d549d233f7d6d9bb1feaa3cd514b98802df1a201086060a711ed4110db8fc24aad2ad46da1b0f78da987e2d9e17cd081b44b359029eb66a1221221f28f22883a346b29edad34bd1b29f00f4c123c437abf30e34433412a31e81834e17a025fa1b34838f0af643dce34599884f740ba31628e8385be307b071f6116b844281bb1609aea790e5f54923737915d7a0b72ad19964438762bc0c98e7fe8b2b3714694235fd7a80ad700009a6e51e2d7fff48d145beb8e1817c9f1d986bb7d822d52facd317fc1a8a9d64b8856ddb53ba004c0616e6725d5ba40d13b312bdbb06bc2a316477700c0f38260a305ea7dc6ef3fc49b23a0a704a71d927100cbfb87b396c2164e503cf2126cf962a00d9f4c150156219970c461c1a5d6a0831e2, 0x147bd1f4ef7b8a09fa5e41df02d4ca51a5c90771424aa22f0d158f68dd361187fd50ba49e8827816c873c722192a9f09993d3d267942fbf8fda79ae4b8865fdfeb66781a949d28ff9c6baeb1bfa3dc18467de61f46852eaea42dcc39c44242cb85a92e9aa77037bb36456a190cb03b2a7c63728541be8225703f1347a06ad2cb7fa2f876b1cfa2349812301ca55c8cc275f3dface3cba906f989cb1674482f2b1c5c06df097332bf4f1034010d37be8aeee1900692b35069f8c00ed7590036562b6425f87bdee5b3addbaf5986c9a40ce223a472a990027e46e858c0319ad92ebc4f36c26b58414b820cf2ae6dd3bbbea88f1b9858952bdec89c99c28276f6a745c3b6747b71254d4dbe91b15aa6b1647e7405b81a5d188b205a9babe0d175f42a53b7037e71b8c0dfd9c9b327ebcec96f881834e8aa49b99ea5f95df535543d10d7ef2bb742fecda495c2590923b1e7e0f3e18f421270b6e8665fabc84f2f2056cc695fb5ac177aeb678545de673e0f5ed0c074ea18712f18893c0e0b6a29ac38ce175255a8a58f43c738589620b51450625fba8c3a4c2e51831328da307599e6a233c69ef52ade69d776b02c6bab2f068d7a9ac0788f74e3c439d7455c5df22e7857aeff7603d0971ebdefa7bd7fc38d00e030380f1e523dffa119f3ea15c1d475e28ec74fb129ac1ed7e01b4d53afbbc35bb813d3eb7d8ac22768b63473399502c6ac2030a3699ebeed9a86da71e73c5dbbb1d0b24f52060070a9c42972f794ff91eef226d5c5f5411f8761dc0b09f4162da0b57c3c5d2571c93e231a2a2b87ab6bee8188df6436e5a23ae739cf94a813e97693406a5e68b7d9ee87226038e694a4662b614da07eff1ddb927757fb60e0c47de39697e4d93b8ccc42f4b077098bdd392fa8733ced45e39c926b8eeb4a09094c0a810df4c542a4006b1e5269035c83fe82eb0b45f4a23937e2c53f35a4e6545e73d1ad97a8c3b61c43c4bc52402c2935dee232f842cc8caedaaf356da6d49cbe8d303e30b5903c21e8685a7cce7baf327810f6a102226cb63d23d06901b5387a53ee46f89d28e74f1e4f1f08863e6390b67071fb7d572ddd84b4e1ed3f38027480e806986777a5d92854aa81b949a8f668acc558627ddcb566c2f3c29a216cf59a52cb4891a2be3667885b91aba6e646a147fbbcddeb5e53361979c4151a31b2c995e1a5d70ee540f7b6a796296221e2f9e060afda1417ed10cacb77142a9b83805f8c9fc48418d74a6efa097f65a409cd80442c530eed269d59bd7bda3d75213cef0bc1ef41778f2f1439c334fe06e7aac173621ab17092597350aa3c4ae6362b82626f2fd2819631da38abd9cb27d041b9778cfeaf49979941a3961ed5d9d446e95cb9c2809ffc84b2946549b94b7123f70f8ef72e1029156492a4b0be28642891534a9fc825554375ff0535fdbc49f9c525e61b2254561cd3d14a2783, 0x9cc24fcceb72df2d16c340d9be25b37d285b0ba8edaaecea7b38bfb7249c03d5b6bc9ad70b3665fdbcf891234d3bd7b5ceb23e7e67e5a087c08ec28ad0cf3ef11bed39564640c41815a1f26d032cd33e27862a83f774f6e41c7a5adeb63323c4aae75c19f473c9278d0b0c2e6c5d3121c6da72e4c01d6ef4b33cd37b56acc27622ed8bbeb9cf6ac83e9384f3337a06db31ad9c4495852f66a72873344a09a1759fcf9ea39cf8dac7cdee241fd3fa0419f0a0802937728eeab3faad74171bc49257f22e92b3db1cff40565afd3c42b8c26bfc116ba6ecc244c5eadcf543336621653e72c57e4ab09225ed7282f688202ca26782fc9018062aeeccd2b32bf116cbcec780d773284ccfed5c8b7b8b1ef1e7406d7067c98cd24d5dc620b25, 0x23b98b3073159777088d299941dde6df11a12d6c7ebad4f9da675590bbc915ea68c9d889f53c6d897605e43a0dc09b0a29b1b56692690c3368da77270fc96cc92b1de874a99afa34f267731541a5b193aacf7d94f2d691b68d0f633d05becb0badb79229b0a718bdd5d2513733cf9fb6a5c19df659d36fdc574d53cb9614c32dc0781b26bbe6a1e13fcfbbab1462782be1fd4105a6, 0x38c9ab898aced6df468f828c8163bacfb328533ea66b8a939ffb67b594909a86dddc88e6ea1e7707f33c16d1640bfbb6e6829e7333928ee0c14ac190ea151b8a79bd7f63ada2d649d51dc28747f16d4757d987ebf6028488df11f3e866ba7d0c2da9d72a79a71b4b4967b2e33bbbe22d8004c6, 0x7f4ed03f10d18cc845cb44db0da624097a02de507a5a416303be55f0d5697000842651a8d95c8f3e0eb25a4bda6a9a46af308c3efddf39a9738391ccf4ce0353b70fc7b93f16d5f201df9f5a123c5cf602979683f8ea109c8546cf22889020947d88692f6ae888c7f36e01a900a46e878e2cd78b8bfb645c6fb0d7861507cfec18d15419caa10545, 0x301e7ea9e938fdfb73b34c1b9d54d0129f91a986ee263fb8c76388c2c2cf320164, 0x30b98c23eee20851f594abec9793c2ef32f0d8640fc3cb8917c0123, 0x1c3602c329f9f663b67bed74e0f193a9acb724a64308340dde32cfdb2374f87dbb27e06ee7117b02101a5, 0x72c8e384527800d4759ee92ace94625ee5194f9abbf9fcd2f6e8b08faa3447c6978506ab770e75912d106767fa5d6cbf0c4e3525e8d356c08fed3a8f8ccad038d8a5da50086975e92b0e4c00ee9953b348c9b1098a7633fa644e5c9f26c5236513fe33897e272b23513ad5ac468c65d899fd94858e5af612fae11ba6aef78785088a6ea1b1a0dc1b94c388ec457d3b95ab26323a2f22f78d4d062f07b4fe4b479dead339f415fdbc0be1354e0f020d4621f5078ff952e4880b0c8a554f7fd73f1ae461d83428534e967e7e5a60776b49137030f62d2f9da06a1d966d71fc5cd172f325d58606e0d6a2df6eb79cdf94ebbddbfcc0d9bcd577dfec96f6b840adddcce7231fe368a2229f57fcc19937981458c10532e017b4a99cf35057ff2122d1eb546e68c58e4611c799549c32ac3a32f4b3228551af5364bc04166dd64c2ebe26232567d87493f1a8eacb027a2385bf04cafc7bc23cc04bb073e4f88177fffc5a782eaffe563ad4437a90a23ba7f82839db776ad091bb6e618f4b3401ef29ed520d4b4fa2e4b1793dcf073fdb570895719470040595ba599ca78ccc3e708dbc4431ef98c3cfd0fc58e0d3749a9ef3ab49ee8bc9cd7718768ebb57ffa00f44, 0x5c5cb347d55916b4aecc0849867b559dc0f5ad069944f6feea615563c8fbadf38742901c3, 0x35ca2e92aeb9bf0a93eef8cc02a97ad8fea3679c762f9b2dde6fb7cbcbbf9324bdea58b6152e8bf5c0ff8bd2de5a834d08e01049d1daf50fb909a087f26611d12ae0f34b4f237560b01f74dd67adb45643a06f1caa30d71a16a43bf5a8f27e8b20029a9c069e8c5c72ba6a88b41c877dc686a6c9269e03323da377a36484cbc8de8189580a5ec9bc889d9f171bc3040aeb3a28607d462844c52c8b4c3f04ef0a71ed1900390bf0bd9d939b63d8bdee8921062eee9dfb67ed94f6e7f569f8e0117d69adf6f5a631e0e9a6fc86331507163cd312768fdbcee95de39584828f6a674877f753ebdf973118e270d3feac31850d0e1c78b1a740033c8631e0f5a7d0295f22380c5751ac6007fc623da852c6e74c0f559cdffc7b9bb5e749508a3bc6c8094f786f275e8de4539d7c396b1ecc3d78eb772dd3d92f17fa58275f2c1963e5e2b0bd8bf195924739bc9765cbcada18b113f4dce5c57d321b81f15903978d12658f06090744f3772ee19aed6ec0c42e7279a36d4e5665fda402b4645b0cd23de5746923c66e3ac07e0b0a7f6a0e83c097f7c0f6dd088489225727d07a7418bc85867d384529c11665ecb2e19d701612e7ed92d2ef7fa3be15b0aee206f880b58cae8f2f753adb1278acee72649230a55fd0b5fe5cc255469ceffdda8410869d7c62e374537f6f55273d213466362a8d397c62cad22e8675b7e58828b504971bfa8d7a714bbe64c80fd2634dd42be9cfad2cd0a01ea42a773697752bff73081c9a991f07d8948cc5d953b6c76e1abca7102e860159fc728a6cacd44754a2b9bdcee4fdc1f8af778026e17cdcdd3b6fb3925f29c5b38fdda47605ccf2daddf62d31604596b15036c7c84c3b48c99d73b13aa0d66ec20a1720299e96e822b0fd0d269048c1f01a9b360881ea03bed0194373721d7471b702be45c9cecad88ee9d827053ec165aa4cfa2d819dd163a9850438da8561e7464edd57a7141a3e7ebd9069f4eb63be21561c7f089cc696dd4e9c9fa9d28c502fa7df7e4c915e973acf4304a3c89a0b66ca93724bae8a4c7eba3d017e4, 0x15d611e80f3f6065b02f5b064d5b642fbcdc64a5b7f58c3d8de90726ba1ffa5519f281d98a1d12f56d03dff99b2bcbb3c02ce41038537bcb010267, 0x31be779732c05d82138d0f937d65a090277c780bbbf54ad4da2b4a26c49032b524c98680559f0a46db37ca0fa7cb5525339cb848ffb1f6b4f4408168976e304eeb0bc6c000a4ebfa98410c7b42b4dab21e7fbf951e8d80e063dd83bdaefbb7ec084710a2e597041f30bd43d649fdf84a58ec9b0910cf72b6ff07c0dd2ebebc5f1f6215fbb06424a680737dea2a3be161158c21828ccfed451b62010586, 0x3e7e20c6a5ed72200cb4d32541d8f54ea4e04dd63536becfc3805dc15771e71634ad05ec4c39d308d7dd5660ff7d8cda9010207, 0xdf8c2a5c708e4deec96806a30c0c9813e1a5199a09670c1a0bd01ab42aa39fbea37b0a49fc18a0c1f2d21b32e215fae41d4895435242b14a373068168548176fba7e8865949d1c1d00ac8aada118a1bb70d3fe6c3403cbcee7b0585aaf7c09e7b7d8875ac6cf6524da942e3c0f4950ee3e59faefb026b702c7017515df9af9b1b1c347dcddebe54d87a7624bf6f1cfce517042578a3fbf48b6c965ed25bb351b41e9195f047f6988f69fd7b0cb6786bf0c155b2402076c4ece86fa0a880b8d008006c6, 0x3caeb5bf4115fc90d953765ea3c01bfe33e7d018d95d227960ce012b3578686484c197689788a9855fc5094952f18ee2ed9253dda58af282fee376612a4de5ae0bf5731d8e76252c1d5cee37010366, 0x1508144dc4af3c4cb17e93d08129286e059aa84e5250cc1162e43ea7f841614e435f135649d5f92b961290ec2d2fdb4772f242d7d01de4a965f21026a5ddefe574c82095c5f183427eb10daa58af67ed252813cd1e1587724e6472a3a98765d89823f9c662882b3d3d8e5c48e2bd7a90eced90cf737fc1ab387c7135ef06a34ae94dd40313ce9dca54412596cf7b67ed39e71b8c6d0b00ff4e2864b80dfc8e9d591c3a8cbe193da4c4405ce61e66a2f00bf9cd2e247eea7d570886087f254d856eabc0fb8007ee2b346a7cc93ff3f1038226660e77f9d82d149da66eba1a1099a5aaa55fa38973c8806499c2bdf53309633b1a6b287c37dfa7009ee74483432758b39a491016ae4d7c99867eb1915932236145642937ca9d7e800946, 0x286df4e01ccea834cb43a162103d0b1b6bf0cc0db6f8b6c29721aba77a6567a80bcb3905fc0513984e7f8f291dd28afcb9ff39a1c7109e715d01175d36a856252d199431f0cf512c2548d0a50160f928ab34e70762c536f19ed5b16fd2f52c936d0c63932987a0f77654417399998a3e5d5fa357471d045472928d4f7166c87b293c4adc4d55dcfc8fa612d2228a552c127cde1e800b473961850893c8f6fc6b20278dc1f520d9230347049f36742ec71eecf4d32c3400ced3c3141872cbe468c89224f972903286688afd9baa0442720b3763cff6438655721afbc0654c045cbdc00786, 0x1c5deab489e26d3253f83c4475ab0cabde7bdb79c6ea202b5d62f765ac107827a62417e000149, 0x292e603889a72b1c5f2584bf4b5524eaa0cd502e046919f41c0642040476b432c75de84be9f29d644f4cdd0f4e687bb9d8534ab561c306575ce43c8899afc10494a13738889ab18544e38c52cec6ac734978b186a424d061ae6e89e3bd10f51bceaf74a0d8bf1ab91424e35712e8570a07299853e98dbf268764b71ba1f388c4f0cf7507b529966e0c3f38b3f4c299e4ed5ee4b8bb41a50768382de2f4c02b130b537814ff9b10e816af7fd55e22f2ab86a9672e45462c036baea1dc5f2531602c5966dbdd85be72269a23ca6f20f7120e81bf8dae521400bc3389d314e344c2f56005402b11ba1f12f18681e24eaa900bfb6278547fb9f6eefe35be9f46f25bff73e4033003f429b8c5674059752c57300c007c49f3f6cf3b2aac89719d058e1ce6682a87f4ef52b1b63f6142506942f289235e7092df14ffb4653a02e8002b7499d53152a301ab492b72f39400885e03e10acdb5c61e035b6f52caaa7026652f519e939e18bbdad4ed519f29667943fbfceed8368df08d95ea326ff95e875f4d210dc9b894a453d4be93b7b820719d48b56e99610dd00a77a8f9576f4724ae5fbff7ea1c839d41a05583c7fc3c6b61ed6c5a50c08398597f2002eb54dea9c2519f719b0574dfc2e6fbe1f590cde89f96fe7c6802705c78572246b66aadc821d64d953ec73057d4fd9b7b10e61d4b6d9132312af2c011e4, 0x187c4b55eedea512fce005eb5e6a7e6442143e460adf956ed427e03c55ab49d34d6e5498eb426e59dcd31f164e3d34a4f241c3d32238489187c9de2abda99248e4198f7949d5a88bacfbbfe85e49d022a242f0bc8919ba8380c49d1fde9c03068b0200225d0010407, 0x78a993152d0fd0d1e68752a5ac233bc19a19dc4b3175421936ed66a737df8555aeb10df5000187, 0xdb64e60b7568199336b60c4b090d8a5fb6fe87ab99553cce5ed224d2ccfcb18f8311fc6728c8b113f75ba6b78adb4baed467921560b3e793037bdc58563b2d32049c98102e7, 0x536706360392fcdfbce47ce6f87bb67179e1099e27df2cdb298a0c5b3f52649322b124abda5d35c9d5a3fd97e8959e639dff05733a923668a913f525d0dfba2935d126131ce830ae0edb69bd2c5f73000308, 0x2df66db8f91fef1490389ada13f410487c062a93227a2fe35eb7a56310e2f5a154ba3edcbea7e451b90f64eaafe73927823744b27e259fa6939da0aeb38003240f9f4087014f5b35bd48d386ac1fc338a789021c8f64d7ac3712cddb674424f6628f5293639bc5c1cbefcbff8f2d8a62baa8ed8659ef87c174e874fe45268d3f7be7d17d6468d1a53165afa538ed8378c7d17cb78c799c63529b5a1415b793a4bce12852eb9d3dccacdd2d91370be2413677fa2f89986eeff3e42fba870b82104d9eb7b48cf6df467e1eb8d41277829b2b2a00a0b3c90f6f035b4dd0b37fc0b926ec7447162be2e1f52551cc16b80f421423c9890ae37d2ccc9e2d4017860712bbceefd36ff64d698e8d0f166ea2e46c95ccb88a489c997960faa32f07dd3fa4df6c2c0cdac113a9c612620c2c8b25df9736b0efa9f6ef9cef2c6281ecfe909f7536f758faf2fddf5a1163b1152f5c1385c74dd50b5354aeea0499b529a4138a9250753ba5458d180aab44e810fca94c58074686c0b8b2dd70db053333580eeecd506f9d64e2d8e8f35c259e73d5122b2550874e0877b215881fa7e0070bbfde0853c5a82ab67924dd1a614458e7b8c6277ed07910870b5321b88d213ca25b2bd0cff7a21cd50e054a2ef07236e5737de80cf7ea4d75dd1e3f7b1bbf4d22b561a499b91e6310b20c5635388d2c6650f9cdfb991df8606e6181656c1ea4f3c13c653260f423860520ab6bda66fce029f7d4b9d2d56829687fc8e6ee5d57edb40c5d0954f5010d1af5b51d84e815b88716c3e88f03893035dae83b34bc4f367e8599f6ac7a41b7e8d1a4ed82c905cb27be0f61a931d597921833830ab096d9cfcb9cd7de7be003d1ba3fd0c9a74b316ac431143e5657448c752e5f628598560f5bced407c98ce9df47120de2698eff481f3457625cc2cdfcb401684, 0x3c930730093c9bd839a3e96b513e8d8908ce949e14ecb498df7570addb2da8e10185, 0x374408b356184cec2226237112a3c3755db24df625cdefa66573a0246df14491ddcc4531a25d091b4be44a3aa1ab79585d7130855cbdbcbfc50b5d75a0d5efdd217d1d9e65bbd8cb085ce0556263fad28015bef3da03824ffb5a8ccced5fcc8c267c3f74952303757d8103a7, 0x30a4e679c4f66a0a38cc04c7fa1e387ec75767a4ffe5dfc5cfabef155dabd22002cc3dea8f25ae005211426f3ab3418c3bf8c423242197446ec5a46c2cbfdaa1f718cce6b4ed75481498513f9b7f7f1a65466312bd12914dc14fad9848e8a4b2e40e19e1834e703ef9d960289e25bcfbba7e4ae0fc99549ceff207a1c090174e5d80152e50c922d30e36022e5316b9854ba38b886b5d10bcca889154efb3538f171467c1119d0d04ea2cfeb52fefbb2cb42bd98d0def6738526d241d8b54de8860afb3ac64bf2e9355ef8cab62d8589f6e85f9e8fa87639253a72276f66cc8444e24aebc8daee0deefdd931275e1fd32063ff605acaa326feab9301eb46bcdf467d60e709aba5d6f38533cd8c8004ba883be8f494d4615a894d2461585a8369eee006b8601f9151d5bbf473315a9c55e2dd243f7f49efbddc889d580e7b00fc67e22084753c6f5b558574b39e196971259b3e0ce72e6736619d036bd805953fa5cdf4c71b0c0831ac09336eb1b58b225b1f2d19707e8b5b646caf84c016f4791e56f7dabb7e4b9201244, 0x58a24d44b7b34980fd7e732ee34319dc238dea3398df5a2abc05287a0c8e7bfdde2dbbb1e4eef58ce000101a8, 0x1e684f13db07fd7a6e738be5b247ab7d60492f7e5a91221d76e857bd927df0197d2184c1eb64af6c2305d19f909f66586cb2afa6b4b8f2dceed426001f7f4496244bb0c181e2d4702f19b755b1e93c7b3d9ae0b2751b9323ead256ecbf663b0323904c945b8e2a148d08ee3e94f0889851b7efd16dee956e95efd110c3e9e56776f76ad87a040a7889096fa658358c2f2d50d7d9d5bed6d2d6042e9425eba02f961e1e6ac2c3f9322b9359bf1938081960d3b0878ef727618b499daf7ae44512af19c313fe828992a636356bd8f99f1cfccda9c6ea4f182c3e77cdf336914d602efb6b3311482e44283d4e9055c11c6f00e28a000a45, 0x2d8065c2fa91f8dac6aa2905d7903020a4d84140a2bdd9b5aef477d68761206ac841ec30d09f4ce8b9c7b2217e000871be9ccf3af51985dd5cdf93f2c3e3b207ba273a02c4f259430aebb75ee559bb065173296d977e7980c46eb83d0c1f360bf22444e783a9ac23cca22e4cc75326f9e53bc7c27ca636d6c3ed6f9f152c0eab3788c1418e8edc702f7eac59c57aa113f0002b292114a2a32ddbd47d10e64f10ada5c61aa9c9d5c1ab04f993c3c723390f7d2eb7db2ec276b4630babba41064fe034fee0fb70b2e060d553d26a197846b40f14e62dd79da7518e68ce74b8abbee3f5d531a3cfcb45e0a2495baf8e9cded6656a1259beaca27228fc8a05a0adc09e9ac7aa886bfa11b92a2cd8bbff37a43b600c05, 0x56e1b038b51f7ddf71b9969d7c650134c1e1c59806e2b8965f22d88cdd28c1abd7010168, 0x39451811a26c570425aaea988bea1d5f0a857c6b871cd71d494a871a47207bc6690f05199a5ed147590d80c43cfc62eff3325158c5cc22fbaa0871dd2667bffb334921ac00cc7dc9bada269d0449bfe796dba19d8b0341cbab3e0895cdfdd09ee6fbab9b131e23f838c3462c461eff3b303c76b6283373cb4eae30c3365d522a265c06ec3a3ea652b342db174527bd8fc332e8406c49c7d0dfeb58c686bdb8ef18a8d98de3609e0def15eb12fb9e8ab265b79618de5f59cdd4c202ab24000d0cad8f628247ecd8322fccaa3acea3e1ce0f7db8b362c77205a09b96abd92a9435cd599cb8a60a8a794f8c7eff5e78dd82263dbb3542604ca45f2ddfb06af85cf946bec553440c6ced336c4cdb442e99b07f6eb7ed2c5c55cb1b7812b7700f456d749a3f70f25ae9fb61cf9be0a10d753263b1e7c1d349a990788f3a26452ab8700d44, 0x54a56dcd0926a4a113b7f9ee55e2ff2bb8ec4e686544a0003b50c624b57acc27449537f81e3b7d7ce1153ccdb7618314ac930074e56b80d5aab0f4c027ec7ac502ee6ceb45fa5f8b7474ae341e15f66b998ca72fd139a18e0003e7, 0x8ea8b37d88b5dd5fffa9366e400f4fa49fe5df4f0434271081b2f19f30d423412eb010148, 0x8582d614bf742c43695099d469fe7280235877ff7185743fda659cd10e4233e95e2c040149, 0x27f31260041451ae0ea978e042cd2590c87012f9dcd4365c5010107, 0x11736e2cc4b5103b7635541791596d57df2c4a4c1d9dba04dfba65f7fb1869c431e03b56d43e2b0591ffe38757671a6721fc447037831a3c7e3ac0fe791824d5186c40c371f022ffbc473c09e2718003a6, 0x4e420613f5ef3f46a0e5e75c0e90e229bb2e0891c437468d0509074e3989bba0a399b76ad3ca574f0814a934cbf993bdc15d032e459219670f19a4b49ade93766ab52d2af0978678ce65c02188d50651dfeea144c47f70fa9e8a6ed541ddb9d5e76c5041f854bb89689f85573200d4bbc5a78d1017bed3f06f8d2b89507f9c6441868d93c06e158603ed1f9474a0c649cdf0c138ae1781b7747888c994eb8648aea674ce35d1706959e966f0ad08cdfae07b019d858dadaae01285e2be50c7812c6e6fec92328c1208f333dcc9169667dbf5900df5c5bc17a3091b487623b1ce71763cc4479e7d14148a11c00806, 0x1636a466a826be4f617f2ab115d6894db12729fbb0c96ed99b22c161310163, 0x17c092bf0419399ca03d4a0b982c23464945eaafe5205131e266e9f54ed77c04cb35503e428fd52f805514bf5899602e5d1bba1ce93fbf6fcbc2e79fa6b6e202c5, 0xa57d1fc9db53df20cfb4ba20fa9e69c3f3d72a2bef1f38ee5c0b01ce4de01810147, 0x5a8f4d4ea1d4dd6c75c6b0bb98259ced710c9286b1b866eb440eaa09c017e0e66b8ec17bb1a3fbc9e02202258ae55d8049363bf51acd1a47684783a48db2d235983972e5de08d3fce6c6a24bf95693d8fb5086d0d6b74eb507350dc88d61e24fc0bf96922d9858fedfb48b529759c4995828233de93ae18a7cc22891ba6fe1256f53069d3a2105c5, 0x50cb7dc1bd1b202cf78af5359eb62d165d4657c15be9ec581e9f12841071aacb27ee1f7f3ee3174ed6925efded9814d2c13aa06bee6b1cba62c1be6891e3928a1e6eac8c4af1eadac048f2946d506d9227f940185b391785d857f97ac42674dd0e9e2c7ec003e00485, 0x1048e44155225f4e54b2c62e73a09273e86d4b7762a5e9d616e5833af3b69b86109d670353b2d38152f53fc7ccf408e11e48066ce75a375c11256365261a5d6bc18d0fc0e5e61d9d304d437de5e6561a12e03e329a1acf8c93a5fb3c3a62026146e82ba380153fcfab7df3b224a24900443058cee0f7cb10fd0750c637cc4637b287c4fa8f3ceb0ec3c6e603874b83b705b6bcba22e2ffcf438297acbe8d8473ac95dd93b18bd9d01f69622497436a2c14ae68ae941c5b145aa4b8faf6e7b957df3eb9753354b783cbd46d4a342bb0f6ff4e83e989c058abbd8e23f5cb4fa3803d9838cd7a90a48d64207d15975d11ef6768f40e333c3f97800379c64471db4adbb8938503343f508dd4013163fcbdd97becda9829cb03418135c26849b437ff93f2ec676610100a4b602cd506d9828c1f5fcdd27cd9c470664f286fbf5596ae3cc56dba5eeede8571582584852e320c88edd5353f4c8716286c0fa46cc44e87997326ac00cc8894fedc1b0e298ce6cf0f3eef0adcaefc2f5cd0b42fb3e165cf3b72f0460f1b356422a768cc1230868801f65d845b06953ccd193c892499e1e92d981d1251fda4efd253c9ef44ed3673f70c2a11854dbb58a5a6452937de7f89a5e0c0935b5ae1c587f87286f455793448ffd6db159c68f2f4eefc75aa95bc319bb487dda1777957635a8dd2f68510878cd5b406a0fe21c76e15724077417d81e9d56de94973af15ca2b00d460b41a6c38d2cd7db2baeb2d10dda3b809b5563471347cfe61321371ebfeff7f00be9777306b5c5c05ac6b115e3d309b9888c90d32bfc4108661e8e98936d69078ef2afc36ac427e734ef76cb4d09454a2d4eebfc5edf2cb626ee392140b58ce5a467f86f16e0b1c581b03, 0x1262032af809c008faf8a801ab8f90c1306cf2d3cf8f0de0301a3ce3c7b3c16ad56a0d9aa34522d45f1ce0b2fe5c6f0028a22077377cb37775c2ebe752f41e18f33b292b2c3b5f495cd63c560b10a5cb6e3b5991feeeb6c5916bb9d2e79cd235191a573ee301be7b9af48a6c04762234744405daa2cce625dec4901db54a19dd4066c0310f173680873182d0e7ddfc2b09abde64b1a2bb589bbbdf053521e29d43b4efe364b096359cb894d1d0007e5, 0x4fa1963016afd81d83a08b6a1b184a33e10e5fe12a24894ff9b67b16a75fd8910184, 0x4ced325bdedd238602814fb76cf503bf7e0f906298371b6e8cffb496385619c2010148, 0x24b9ea4a9fb68ff579e0df6e7bc47f96025c08d6bf998cda778d2defa38852dac4294e7df9b782d92490001e7, 0x540555a1f1233e3e6399b25fdd4903f696e8bbcb3afc4d80a6401dd17fba972bfaf26657fd7982689d3999416a89c5d020cba3b0d8ef5c17233fc847d94a7e68d6a36a674115fdf70cee1e1448bad83fd8871277d5f87972104f299ebd04af6997956f2aa921327487186600ab77bc0a257eb907a64be2bfa94ba4096345f134410506, 0x15479b8b3bc50aaba6a5339b8329e8a7725504b89bf9d93f2aa396a6d8fa35610125, 0xbfcf3d932f6c981ed67fff1f65d7b78ea8d1a7ae88c1af54a580791a6d6c0158780a6d2060402342f40bf1c47389dbed1ff905fce9c42756e617cd0c243f34deaa9c810046767661227be1ec737269e2497ef53a4ac4c7118af69f0ebb84276bb996de078ef775bcd7cb7fe015b3bdd46b432f662e50a91fdc511f596d4aa6238bb9fbd15d6084781979a751fcec09ba1abd9d9be154d454e5cf2fae4b149093fca68485e99af50cccb5bdb341aa0e17ce578f6e6a575fe69a4c734fe1db3ff49dfe0db03ca0f66ac73f462954441ea183a51e126dec5caeb294d13ff736e398fc48af451c7116a8e01125221b690d9be02a4309f73477e9f049f41bca3f8525b4f0f0e580abe6c74809f22c02568de8ea053a60a430959efc7aeeae8fb0a571c810f97f6db2e687fc728c5bb2806f0da3fb42045312a2506fc90f3828df18c9f5118b1e741468813deccece4798d2d64ceed480094186366ef775905c1b2f8eb2f415056ed55bbf1cf57f4bc685e47cd0649e3d8f8d3ce2020883676b3886d6fcd935f1384fdb6cf429c14114f043d76a142d1996d0d3026855d0e11520baa225b7c943cd46f5f25e8b21789222dd3e1b8f0012d5e293f689073e05a8ed238d1fce0b35229afc757b105fdb3d21f4d26f71ed3db06e90528f963a53b4bb90a5b897a82a78ccb7a9d1c37ef5af83567a05063a86a3fc4eab1456411e0060f50740583f82558e21899c74c4bf38c3b1767a454b06ec8475cbff50062551d098e1181b9833df5eb9dabc4c898448ba756df796e818f02fc7ac519643552b840847462bebcd96483f351f8fc4df5bc247c1c5064c23264d1c192095074cf9035425019909dcb1bb8852b46e95402a09fb071fd89b84312f77276f2ac9e00913cd06291879b3c2de1be0478ee64db7590ac2210c6f86615a74eb266d0f276fc89f1e5206391019e2def97bfc1aed81f73e9ec80385b5a832fa4b0008b7ced4e5bfb3c133179593a48b13cdd90067a5ee7496f940ba8f790d4f54ebff5ef4948bcfd7c10a3907989f26e735bc271cb3936b42ee01e8537fad4d669507c438a35bb95f830b8876b744a731831359cf8256527c25c6db3dd5b0d98721726dfd3637d07c60e7477250884ba1a1faf104db0a409478b4afdadf8333b49103dd02900e5f56095d2bc58433335da2e786604c17daa905ae1f217363c2bf95a11b1230923d57d2b0e9baa68c3b99721025002797bab752d9f235698e9462afa4dc2d3de24694b91e001fa3f80d44c38ba529cb34d848e239b89077ea60d51612cc4078be9a6c16dbe15809e4b1132a63bf1bda92e735210d32e46a7dd4f959def5ac21e503cd3d4351e5a759800221a69ee70b1b577179724be701e8b1e901a70f0aab16dc5ad7baf3d076e111508f39be660d765b6e4579cb653415fbfbd45031a6ba7a4e74a86a910324075f9a5c359a5a5a1d3f1562f049ea9fefb1c63eed2412ac530177f83cfd7a2ce03b1d5f8387930ba194657181591c8dd7e0ddc5c1164543595164d5bfb801b03016091e02483e3630daa540413f4a058df6e7b29c88e58c3a35936e33f8933808d179b9623b7fe4db5c293ac9d08e86da78f4446b576e0ecfa89d9bc6adb60b350b2b1856f5b1895978c2622985ab7575a15750009caddc4e7e3e3be30ce368442e933fa88dae2ecfa4489b3082f8a7568192d3a50a5db2ed57b9ce761a831f1cec6749689ccffa79a534cbfd142358e4cffcf303e130f3be8a71067ee52d4d4295511484ac4c630d3299563388a8dd34bea5ef6f8fb02ff33ba76c49cf5151e265134ad4b48fde9e6544eacef922bac5443f0fe76a4ea137c8cea7350a92f3655364e020572eab456238bef86e7e2e97483319523e1b8791763081fd0495e524ec66fecc19b43ed0525f2be47c3c50793d1df66795f4c40ff271c22d879e959264f913e6e061843b56db3893f591717eafeccc1a6c9794310fc8aa9b4cba9778b42cb72f0954aba588da67832578fbd3e09363306e764959a549123b3ab412c74a1264880e60d14d342e42f22, 0x19804b4f237baefdef5047a1f72668ac2488bb65a694e48996d05f9c6fa208cf55b1a01f51f958c7cab00e7fa154d6d3fa719e218fea71ece60fe93dd18a8a5147b8af7d810480300dff0b35656297cdb8d6eee4d737c4ed6823b0d456263f01d3a2da83d6a0aec62759ea6eba6c0ca51dc5b1a39a268ff1ca2dd7bbc2f3b96caacf7d21de362b17ad9005e2844570ef47eea80ac1916d5bf79f41970862ae8fe4e460212c32b8bc4fc0b683a051b1f3f78018dcc50603b3806c5b02d453a20e36534064a7b9a0b1fff2a4002d49a04a0954714afceacd7c76bfc747f9293ad3bd53a5476abae1af172d2ea3eaefb96c7cb9433b35a4c1a450b27ecdc2572b9dbe55b7f10d56933d0f642605f5454272e1b8583b96db99b7c499658c3268597d77fc52a793cef57098729b129653c521217895d933d13bed344f6fdb8681225e9757c0de6ce248f77eb4b281a2f275b30f53c72cf38a4c57d6bc39f05a8161604a29c8ff1bcaecb3fffc2a7580edb00ec33a9a8593a8d014d8071eb67babafaffc84041b3ed7e34a52f4fe3f54572a2c0c88db06c043a29d8ae856c298fac4a210f4f31e4511b9c9bed8a5403163e6d53d0fd46bd5390815abdbf9471855ee5ee08d4962bf775c504ab46e3c7c480d1acac4473e15be78539f4ce4ef39282db528f6ddf1f519679dffe5a440bb716d4a3526d1c81fbfcafa1520f639123817dd0d803c0c800de13d14f1656122b422835576487f8b7c6a50a75dd4f6dab6457550320c8d44bdd8a93f5e0421cb7e6a849964de228b2c92db40bbe320519529ed8723d3bfe6a7a237056ecf98c5330f54b4aeb10cb493935a86913b0fdc6bfcdd6089435eb2879de507eecacca18648d3c616ac99e786fbc18d5ae8220aefca8ce20b0e2aa8552755630dbb0cf207ef4c7adb02f3db2844d11aaad86cb2477a34c989f1971e403b8d1cdd6f9e13bcf3562a6f4ff0e7a1d9b31904558393c6c6f9f9155d3bb6c760b618f9535f8d60bcb15970af4634dfec00270eef66b979106c179d49f1d8bb1373bec9a969e0bf1e950a047e93970db8348e2cc2c2089184f5fd0ab04b6be994ec8145582b0f9845ad7502d6e85e56b9efe89ad7f47456d7d81c9b8bfd8864a7699f3576420f122ff7d239ae7339caf3604e1eb01844, 0x3016a941e7835301d5a350236847e43e9cc09f6aae14ab14f3614fd82e50d105b21fba09bb43f2d4d6faeceda6e73ea9eccc79b5cb8d30531d95a191eb3ad9377017ecb0fa658ddf019087629660f1b3ee222f1deb3d21ed2d9ed908b14003ee4dbfc58e3cf56a6f911e371d98855bc45100db2df0ec295355bff0d6af891527cf7cfa2fb147d9bbf414ea98fb2bcbd4572ee67dcb97f36ecf8dd131b16f1a17ab1ed8be81293bddfb513b4c5deafa38f9ad9b74f7ea198e427c5621a398d43c78f1c880515792aa872007b1215bd296f71ba4c90c7d6774c22e562d1f4f7e326767d5d935b6b2a65cd4df171b1fa07a8961cb4522fe8212a875e90313acb386d0d5d0e242c3349fa69f497be1b85d0ae4d61a815a7a247cdd7f67c77f2c755ef68ccc7c29bf530b6c6a7c4627741ec9cd7cd39fc0931a05556e533b8a189fa9ccb1943bed3cf1693aa437e1cee35b048d6b48f17e03ebaebf50d07d46396662fd13e4a9e27fdad8f26d52c38bf2477aec241a952731f3b8cbc6bce09e32cd5b35428146eb01f466f375a12bd37755eeb53299fed5adf882439769c339155daec9319da91df81413894fa24bc28fdefeb56cd0e7158d3afd4462547941daae5f6591ac4c1ea2a212f010b50509b6af9be482d4166331d142bff43098902026ed45b1ef3203721afdbd4838412c8f475f810f11c0c7d25248353c7410aae9fd77ce12d635c2cea3b77284849dcc804f686e8a398d6a72e1736f41ecaa9d6285214d89041d45fc83d1624507869472fbe98d71dbf15ad137494b9a2889f2e2013e4, 0x2ae9ddd1e57918fafba462b282e1f3388acf7049756c8e39a01a0211ef3bbc10d769d080cf5b7c8188f0359cc0253a93c677f0d2a795609d200da6e6f99f683b4922ff84da6825373208e95c5a1136f97a90c0dfa09ed992834693c63a8702877e4facaa8f39db3f902b22992f041670ae9247b2fff9851b5a47c3e8aa909c404ee7a42ea3c6f24b137fcc485c4e76e3a8f796329551008b190c6e50d45f71b05e4a8a2d0d0757d093b969608df979df2c39e7a09ed5afcf18aaf45d6c05d9a4f16b29254e737b8bbf606ded60da6e01f5c7d2c7bf2e02f05084ef27b07362d93105bcfe74daaf31292cadb707e4018d5ddbe0630097a8b6a828ce0c8cb60df91fedaf349fa0b9cb9f0cc71f6f3af1e0471dfe6d08e5ab9e506eb36a3acb0bea8303460d4ee52e9dbabcaac0ae4afb04b2406c2d55940c9e22bb78d355ed17125e96c7e442a48bd5cbd4f0c8c19f4e7ee3370b8f7458c8313c0db91631b61c33c7ea961c1941ddff33c7255d99cd517ad720a7ac2b43d3b61045d66a02ba98717abe50a00f6294c79c427afb4673dc8f410c9f7d8059abd1f1dfdfaf03bed5df75b6ff35ae8de51efc9ebddf5eb96921a5db2f191a4ebdaf16068c7987199a5db607d01387c61dbc687d6e9d0763d676d57c1f3bf2da08c1d83e8476927d9c6cb72688694d37c5de5ab17c73c16978ff10d06cad325a9e8639734cf6aa896efa8aca9c30a37127126bc272d5c004bf859509228929c42669a74df2bab7cdfdef66e2e31efc89e108e6f54d53944eb52e779a20f351e53df32a00bbd281458bd2eafc97f6f74b9bf3adcabecd4da30e099b42b517c611be2807bbbb6e7d2ffd4ba088da617022aaab880aa61e7c9ee09a94331a1177260c1495090b91468018e9a296de1cde64a707ebde9f3d2627541e8f4261fdf3ffb1039572c2e328bfd9c700e2a095f9caed335956e1655420bdcb8f5cf482fb4dbc69daab5a635238445cc1071b946af55277c5bf9b1cd9a5015e4, 0x11b029a0d9655c808cd3ae3807f6f3fd1a27b02e607bf697b12673208fafe3fc4fb75986151c7127ec56d74898b6dc241be6f7caf39177e5791cdfb574638b5493189fbda46bc3d1217023d37df1a1858908ed9dba4bca5538d24948ca86dd57fbf71cfaddbaa4cf626d78be8858ec23e6da341d8edcdc34d5b5016075a67d87a7b68b6e790179b4058473920f23089db9463b281044f53356d74c434311ea07377c05464931982cddd538ef7de37aa78b802c96e847d4d73f1ebb0a54006e6, 0x17483321b1b6755bf2e2420e23ddab175035f39b9d78a4d43c58a9bd544e0ab46af8dac03102f0db47a8a8a06637ab762dc3a767e7db255c989b9330890f589aa2dba2c7d3db9e03ff512a90c00346, 0x33300948ae90e929761eebbb1ffc84e04c446c0f71b3c1ffb094ab4405e50928a8432b38d986aa000189, 0x1ec2632b18a4e26903ddaa357efd6aa214da7325408dbf653a1afa05fce59c586580e1563780efd978dca85254b4e3fe8a08ee62ea5f386039d505bc2c09a43a33b1a50d4e17949db6263d8775fd339c4f15ef3001e1941b6baff36aa7009d670a513119276eef64f3da730f8492da618ba26fc4df0c738cedb1bff46cff397d9ec92d19a9fb7a77e191ed428a5a975c51e5737b1072877881522811b2e1eb560a80fca231fc3275c9a644cc64754ca77270067b4470ae64ebb4061c006a6, 0x48dd98c67f61af8d344ccbaa6bf447a2c20d37637e3b4de8a32b465a4a5b74a28bfa6c5ad2c04c27a2ae737755d4f235c0dce3bcc8e412033aac4df8db7b44b4ddf72b32b86581878a4b63e0200137823467c443d5d41e04aa84847f8f4e79436def3a10f1514afc799da551c6d441126df6d28e3b0fb5d25e1520626c5ccc34a39eba54294cf2d257e18d4b87170f7429bc744180ddaea008fb5631369eee04800686, 0xcaa5885bf4ac47fb5dcbb6c9b64a26183632418e9a757750077473469c7cb0c097e01e1, 0x29a21623715ed4b29f399a1cb1b0bc6a8735991471a027cec638809ac3de9cb5c233da4eeccb48f386eb07e361fe8c0681b0ffc9e59083a7daca606c44aaa23457199d3d9df7e83378613025bd1c07bdee945a598f0b32dbe1375a1dedf432c15a6284ea3ff759118dada6893a1671da8df3f045b3020e662bb7fbf1c596d4e68d3d243a158dcf47c8e0ce7b7be90621fbb843b62bd14d37b980da34c43544a0443c8bae43b34f9e53d1595245539f3db6e96f6eeb727098c17bacf2433e2929c7bc9b7a125447ddceb48a6785414e2656063671ed8d7a9915e928d04baea06e2e538527069b4b58357fcf25f0ae23351f093ddc5210ba70b5e393bec155ecb22b9873aacd97b79f083627be536b03c076fb3a6aea78689e71fbdec8e494cb8f58ff43f994583e835571cb21dcec149eeb4e5735e4c1e19acd8c072d53557c8ea2c68cba963411db6e39d95bdae00223a0c6708fa4eaca79cf8a4fbbf03fcff5c24546f1a866a29cb1597a87f11a878d6b9008d5a1547c8a740c7bec23d694336feb78b401882907765faac449ca3134d6d9d03e67b6fa45c56c389096483b1235b347e20940bea02693771b9c9074b5652bcf33711d0d48a6517a72a009737c7f2579cfe9f6e3c28fe26ca444bd8794bcdcdbb11e96f53aafd4c94b34833e5e1b648905406dd25b549f2afa9bb0641e51807a415ffe3b1dc4f8568eae2a7e0c23a11856f3f51d700e9b5c3317ff5d11bb8375c567c00573458eb3bba642f5fd75eeacf13d0c58f7379cf2fede8fab04958306e532bc443fb95ac5381233f4fa6974771813ab0669ade222dd98564c3d7edcde01e7b7d412ab0a168f6e1b1ed2824de2b83d3524ef12b79d30abd44cb3c021bda873ceae1516450d47a1defb5c9de5ae185705bd04d967fc4a5d21011a21745a48e1bc6bad9c84b89a415b923078cf6a0f987ada66901127097c4c1b554705f97323afe8168fbc113ccd4b8f4fb16afde8369b6cc430d8f6c64f06b732ba2268ba615f208554ed3a81d4bc0ba9cd68e8e3d4eca8bd88904177e7fbba0c6811901d03, 0xfe49482bf878864703cdb9b1513eaf9b13e0acffa8dd023f9fb06f84081162e6685eaa5045fbc1dc65282a1eba0313d2b019b284913fdc571f5abca122d0eaa3ca2b0a72874d5248c317412fac73efbaa831915547f36b7c27771f8b67f9fe0c70e053ca2c071ee021b8d778b18d92ea1d405ffca1c9deda0bcc18401f93c2f5c982dee7955ca997ede2e8c6ff6ba313663dacc40313b829da82e5ecad0d79fd2453ea5664b6f2043f5862424ad69fe206229db165282937582a0c11c853834894b8b7096513943b37089893414409e419105b3e62ce89c9a7f35fff1dc07ae8dc64d2d4b8014061f9d19f36fd51025abd138995ffa4aa8a8c714b5e37065582d30ac98ffb8dde7c1e6bdb1e4c3c40317bd7b062abbf05ab8a5fd717b32554f8024e7804f258afb86f1fa263a510541527df804f4a89599e14a664c70d29807b6b8b90f08844eb7c1dfe559dc159d13dad17dc719f68c257f4c476214f6269c3abbec687ac58d2a6f08d582ef2ef2b47de56e06d949acfea5288c0a840ff9f03228c09afb5a92b3c862e9e5ef341875c6354bc47687508d85b9da6d01064b5b90d0f545c2b2e7dc6e1dec69439f6a81933ad09fd837f718c0186239ba58cf79d00d166a52f30fadb90a1f60ee22dc5ca966718b2ba7baea96a0157351634f3ce1018e19881f2bef1ecb41921d07289dc151e360f461d69038984004e55b206265317bb8c26ba0ea35bf83351bc32551f0cb9c465189f149778ad83f9619e3e71e4011e4, 0xdeac473c1a311fb23e07135cb13db0a04c3dd15ba00c12c4a76bf442819057a9ec82d98c3fc9e195be4e0851e0ced78010208, 0x3997eae2ef86e8bb01c1dec8cbe54a23dc63700b264b635ecf9a7215d1f38b32dc7d48ad54c7650defbda44ba8ca87e11b44568a7543ef7f16f16a2063ead2b25677b9dbc9467c6af60dae2abfdd639576e06ee668267f102641050131bfacb0dfe555400db228e080aaf0e58ff17ee08c45f4f22705f809499e07e47bdb3b5f2930ad01d53a60e0131ba33f5a413255db72d8538f657c39207483a327a7e5b624294cb928280ebccd1bbf58313fa56f5230ae938d46c603647f5178e1c80f609f5205a9ecafd5e245e0fda16a4871218b387e377dd1c515b1e094b213cb07a176c1331759eead7b44457aa7e3061887bf12a229ad14b3034dd6607c3cb9d2b3f34dfdd6fdf22f1bbe6e59936415bf2c4516652c35416c52c73b156834b771d25680189fcb6ba442f05b1f95a1507e0fb0bbfbb618c6a8852d86b451ce777cd811aa7a05683b08b36ef6186b27c00d9f3fd6e8fd57a9d1b05e877c7a62a05319e07ba53b808e2800d45, 0x33c576bf432ec0e895f42d95b90f91769b0d57314049c0dd78df4fd6e4e8b68fe9035764b46949a871f7279f0a8266c0cc527f3cc241ddec7b767c26066b95c3300bf294b3d1031afd5796bcb0368eaf187f3225cfd6e5de6a56930ca7c2ce8fc92649aa1581a2a889f24a4b7122b6d84a74389cac667cc69f194a779c9e96811ee820225938592cd496ff9a66f35d7c3b49d74a17252887f87c7db32db6fee075738b99e27b2e275622538ba3c44218a55aa0112f167fb959e4b279d3ea83f4e58eff21d2958da4c16e0b0612684a8b7b69aee26685cabfa98b9d6bef916974bd84a3366e6f9487fa3a84f6fa04ebac0d123c17a27bcd8c562d43f2a7af43303234c9987874cafb191cc3a59f9ca3b9697199423a6e1007cd2886f3113267aca4cad16090e85e641d63f87f1326e6199f8c60f77db1bc3aeccc82350bdfa21752f1a77c4b7f176562abc5e419d51688f3f2ec35ca90b25485c9340f8c9ff21430b869de286f9a37d3033501b1ec9732c3f063dac8b5b4d4c123f683076a5b44ab0a760624971cdb84c4612fb468355efad2292573ea6232d5e405b756d049791b515ac242e354a5a1420b6352b20e500a2cea4f756e09d82b9b8cd9c3fdda09c50b4593a4f075e48356a3750501f8ec963bf322a8534bb8d84c095a423952fe6033aa93408d0248551cd57b67fc3723e0c27a3b7033e5c2c42a78d472060e31ecda007e249474da3372db0ba398251f8c95e29db7a687b205bf62599945476f2482304de15e8e1354c3291346f398d5f1ec93284f07c1d5cce46dd49103d3d94e2f25e71c06542133f58f85a6746f7228845b0f564659c3a37452c3c77696850a4b64c4c8d8c3c86f70555d2881a2255f14dc3be8d12939cddb8e03e7436c8c6f03f9c69707226c7c49b0f33f5523aed52ba833bcd3415bf87a35fd55f2800f3abaa19a6fe2e36696c252f634b2a59716242a0a7ef47edb01944, 0x4c8befc166392688b1f7ac576d41abe4779d187aec60e40b08574c63bab1b23788aa848e7b46e1d2814ef12f1a44adf1ec7e055b60cf2def8d94a3f836eb2c702e0b1db9d5a34e6920c7bed8034a0c06c20745eaa5c14bcc8827edca30c0fae0d875d6ff3399b44d875d32da8ff3aa2bd0a18b41b3593f94b8918a73ddd3952a6394aa873a0cb78815785874b1ecaa038085fc2b8fa0151fa70168c0efd20c77be5a501bcd339dfbfdcc2022f8bb5ba977d8bd9363e5fbb45f96f71cd65d8175a3ad2946b1396dca0c3a6ab005f4cbf21a73fa2dfbada3aed1a11bb10d4550bef62c9d091c9dd1680b83241fc0e4a9cc0f0aec31c1d57d25baee9de9dcb01500a715b66e9e7afdb16e638935ad4e2fd35a3a423ad151c70d49555c1c76d514c381423a2e3a069f1ea4d1eb9e01ee7138833522d88484bff56754eabb6b9916dbe1ee2d318d1954619fbb690b9263efb907119520c38e70979a0333bae7eefd2f77c33fe8498cfd4d2cd28fe140a5dbad355f6c604bf33a6ce49ea25d7f794d612f5d6e0ed07f8812de35d687dd52ac8b8bbfe7c7c99046b304ccd01fce312d61a3b4307e0bb81d967f92e9721ce06801186373a867ced2302196d32f23b37c1851ece77c31dadc7946c7cc3e497881fc7b28ba942be23d86644e7a953f59c91527d2525862da8b95ea8599930e5483d44c0dde3e5f88e83e9797b7a7d29190db0c91ed9d77de871096033b6c910961231bd95efb90fcdeb73f56b4bf0bd8f6033ff51ef8495736b7019f86c4506ae5e508073e417e62c2f848b8c0e3ca5266e37f7cda60c15aed11274c662ea0acbb39122f596841c27504c1ced3876b4c1a16d18b801773c6cb69a55921f380280deb032317652c4b604fd79fa2dc49605c9d2e176f00f6f842e5fbf31edeab4bcb161b1007c33a24e58042ba14622db4efe54e32ca5e9f308d70d31299c1d0dbd84c0fddc674429a6803dab93715acdb2cb35e40de0c708e6bf7243dd3b4c224007faa45b640df583f6e8f0fce9cae602ce2f341a637179a604baecd34eddded24958192a2b88b9979c9f56fb2e47a6a17846d05ae248f440373533efef5f9dd3e47e5fbc8d905dc2e5ca4c0a15001aecb83d6c8a92bd4a0cda2665a760cd308afb2e78b98a18cfcf533aea4d96a9cd00d27644bf0776b9bf464204bbd960a3109c5f4edad50631b7ad8cf2d8c2fb5fa74104b7c22aa8fe994be35c13f8357d8d01018943d25189e6d1126960b2a661f20574473a899a1006ea3b49b4566291d227ef4c8e0b077ddb5f3ffed1bcb55a41f059fd5adb718ae2576ae8be4e3584a2981d4db4cdb1491c52785d0d5f300f5f0e980493fb72a21aaad1d3a17454c110f51c1d6b17b46d3e60005c8a85eed47ed05d6d70cafc349ceed6d417e48e067f32d9fa620b8368fb3ae33d1a436b194aad2f147ea1ed511d8756f1680884c5aa9c5aea8538d25aede485180c660a85e74e6f7e4327041bdfb86a8746ddc7f3c3821ebc5d6d57ff5ba05ddd579ccd96d286b15bb8e7016c181dab09b185a7072d37c649c5f6bb7252df4c1c42d9639103d1d8c4cb8986d8a3acfa12534a772a5c65ee22643f04d6bfb66f78dfcabf01c6f01438206da078c2604ee472844ea5de710bdfc3ca5f27dcdacd22867e7b98474ab92f2455b854d35eca00a80f6c08cf143cf879eb3331f445679792c3557a6f149fcfb05da18678cbd9cc496b445333fda522cae942acbb3436f80a4fa8e49030f339472dee3873cacf99c6f8e6ac57e854821efa2c2d86c7bb1565f93260d6593071d0995375234bd95d5c05608fac228c2ab65817b15afc76102b613394aa3f4f37e7de146ed876728c45c42dcd4d74e47045c3c373da44dae49b496c2258267a838421ce45417a8e046a84f0d86b8a97b9aade50ce91363bd82ea3, 0xb668504f213e75533132f81914a0a5d344390fb5b7b0f2c4521d70d851c4cacf4bd50761855d7098540d982ffe409862d0063504655fb8192b42c98737c60488da53907b8cba573d239566cc468d51cfbffad977f11230a2f9ead67a747b11a944096104c5, 0xd0713f779fbea3599acfc7f36fa31f45da0c9f30ec4360d73abcb29b3754cf687ed5d3074e5607438b113095e64b5f06b897ee05804082446dd6e3835e206107a5ac55790eb426498092aa6469ba0440cd2e7574305fdec5655fe4c1b78014671cf9c61380d70181df479b66e11c00426, 0x71f308f117268aa5a98ea19badd4a4c92af42bfa2c8321d45170440f126eeb1dd1c1a4147b58db785ddfd052a3f650c0fc65c0df4940a33bf661099a3aeaf7c8e525cea6c440c6a37dede3d4c88d7c94b4c0c29c09eb4482eb8b1f747a15d355623575f9f2c315b4b0c3d8af9076dbc24e8b41000368, 0x146d3c8b87e3828a73eb44591f86ebb43d65f8a18a6fe978d49e1d084528197ca2ef610277c865d007c743ca46679092a6e8531c00266, 0x2180421e3fc2c1bb4fdaeca9b052c5e5ee1396b2d9d89be0343f8c14cf590fabe8637d04027e7d162c86ac7a30d19ecd7ac999410302478ab64c75b03687734c8b3133efab879b9d7606b3e11551cb0dcbfe619bcf7ac810155ac35fd8613fa45b01b44320021ab339ae5df7554dffe39536c89c573e74816f5d95f06d5309d34bd298fd60043c9d821886f4687495d05c1d7a99dc7ac7598a65bef4813c32a1cca446758b12a9817cb6ab294b21ce09267e3f45e20dc4fb91434ca5acdd1cb43498b5d73f4e782e48ee53fb32a091ebe8ec324323b4a072b30537646a1ef6fc0ac44d7de1ba53b1da9709aac546df7ee33e0ed586535b884c0c47607fa75eee94ecb8593016cd9f055bd297c1e3f964d0571243a4a2399e4304f745a2400a45, 0x28bb9f11de113de5a00350a01b7e4a772643665e69011729812874eeb62c143c82d166a4e8d9c72c3fa1999cb77254c6b9240b28e22e8f68a67aed430db7c242a23b54501ec65e975c4348dab74cd594e4549009f16fdb62cd6a729fa78c2f046c1bc3715c5cfc749e2700a8c8d79591317ad412828c6dcec568d1f3992b339fd21715ef3f36ba51008ee288ea6bcf3706380c6e0ff3d71b1dd1322166cba2d508a0ecaa75a2940e7f1188a401b3ef8c4c0fb70cf022791caf42549d415ebc741c620da715a97de4f3589bdcb389bd53fa063474eae000cc9606664e04b3b67c768e4a2352cb93021d1c1df9a3ceef2132bf932d56acb19eb8b5138b8cd26dd881b97b28ed2856258de7f103b4269aaec4aaef4d03c152a2646d016fdfe89f954388fd0ac01b4904e54ad3f45aec7e871e8b427c82f39432e8515d4285bd6590a50fd9b147fbd04daba0bf5c0456531d339bd32866dd3d45a0c775d25367331714b7715b5f98a01b9ac52a07b7fee41d8f4bf2a4ef07e8501e98dfd43f3060f094a653cf68363c992c9f57f77b8744a1269f72108306bebfe35f0e47a8042d85e7c1c76fc8a2db9eca826ee61e4371cb13efc2b5d0118234d14b837c4d746b2df3d85425674241dfb4b26d055e83f78ab4df53f98c1eb88add89939fa1f9813eaf1e72438fb8ecd2497a31da45548daf71fd9960aae0929b4f2c1483245abfe8e89fcec3ba977b83a41b78cce3c8bb0443ce76a54257e89292c4975ae5f0b8bece84b37bba041077b262f25dcbf657b593dc2aff0332b9341f74da421fdfa4a654fcb9df4f1ad6cbb7c97536fdf81497d9ed901179c1264a3582a4b8956bf4ef27a7f5b6c89383d04ec6c2088fc853402a8a487f025c29ae957dce71b78d17d4092f24822a1e0859304ceb2441c665cc166fb0f07a43fee1800ae8051b3e421cc50767ee97ca41f4244c67b607289c66bbe6324fa121916aa816a38f43f1a28e18233c65d07245b7d0d5a4d13d3afb6fce1ee856ecb6a44d9ff5440a376b6f629768ff9d9eecd5c21d85549b0bf01b3234ee3401bc3, 0x132ee48740eb9e4c1ee18dca0484faaa6c2d70e062b5c0bef22b7cf0cbaa100b1da760b63012d0c8402256caf25282d8de13043d3204af32f207b5695d02147b4983a75e943da5f511067f10d63e0102c6, 0x346344d587090c6926f5086e2beffd65a87aca054002ca44cff3919ad85ce48aa97d082677dfe84e4044b0f2c4c12e08396522acefe12ebdd498eeb99cc1d863d47f2364d5bcfc0724c142e95c811ed4c5ee720098b30b1b6e2f569aad09a4e9999a3bd1d7f41734f825cc5483b2a8f650483ff68336fd5610c577de0ebd0e53a99bd9313e9b7fa63297c1ac3868c7094375cb9448437dc725c3d38073794016fbe13b743665ed3e2ef19d93039da9effe351324c58e5a0914dedbba7df2158636ceeb48dac48bcd9859842b9a68b4b35c74ed9a312b4d725364ae7085dbdb5f210eae8a1f1c504fb10d7967db036dfd0020a453b81d41b0690654496c893862fc4fc781e09fc87f28d451685ab6180df64422a28b7a269bf40e74928f0edd34d370e148e23779a030e393458c3759c6ad7fa9498a9756fd16dcea485e7b12227017b2cf52e23fc25961ac73e1d3b6e28c03a398d0f2a2deb17be62c788f03bdafb397ae57d3a5d765cf75a99f84880c7989097122073c9c9df51d82b69f3ecfe1ad2df42a4c9cdac460a245b68a6bd46e9b4bfb664f16ecb4f4aeabc5ae266ab15662ef3bd5ec0a79a7f051f417b0d4b4f5bd4d2078a46afe884b30875eeed85925afbac3f58e82f9bf350ea246be11c11939854af219bb1bcdb1e14c784afd6e7bd6b353f100d1e2d56a8ea70916f2b75b9385895393b4943f85bd803d41eab21447f7f9dbb751ecab3fc4cca7576e58a71054c90ab6e6ab950e8564b0e05bdcfeaf49d3d4816a09a70cf78e62c6115f12b56781a043468f0cb0d121d64779aec32bee997dd27ffc8d43bbc5aff668ba7d5ed8e2e23a66cd932cd10c3fe82ff923e39d7cfefeb71a033a04ac1387be211442641c73c5049595fb2ed3d88bcdf0af6f37e57f91901ba6be15fb21f343fd8820c57ddb4c052ae6073c75e6a2a098d2e25457a6a49551b53a91d7226447d63a7e36eb01979d6e3a9f364d42646039bd76357cf97bd1aec52602f18a3b908dee30621b5a9c171a6cc6b20b3898647a356a791f9829adf7c4beeb4f3851fa26603f91dd0ebaf625aa95cdb33a4020c22529f5e16dd9b2a0a38936cf7a2c18e453d4591893f8147ccbb3ddf692aacb6b947543044fb573bfcab7fb6bd1c294be7d9fce35798fc53e41cdb371d65290f33979480a8a2591d24e46267b1f70bbb10e8adf05b3795ac52dbe6366edd49b16760554a293031454f86e27ad69ba8e654f69094bae036df58418c8457dca5972563f7d9fb85122d4abb755db2002f9eac5893f2134d4a9bf0b4c88898b3914d87c3f5f9db411e25d25b65aa6eb08fe7552612b2a23133acc393f70197d8e6580591b11e74086808b1de953db5372fa32c7380f49de948e8ef2a4eca09198db475ce6ec93079b78063212f1ca2648543aec9a2c39454bcae04df86664dfbd27b986e9b989d4bcd3be57a896945cb9540985a2794577779c1823bc0c20ddc10d534213c4d53a1ae4edbe6601a4b4c8d021fdd37d9fe362695c84be7a9b37e6c35dca9dfb7890e620b26e2bd26c7cc4ff5b335e5d7514fc1340f8d7dcb964dfdf2fe82125ecb1906cc4d67a11be6108df8a4cf98529fdc36c4be09740d3f2e8944c9e6ac5f5e41dd345a6fb5fbb8e0244c969eeb6dc667569d792d3f6126aa1f33ebdf3cbd51eeab796ed268f51d461cf16cc481a379c8a43b11ae6873107edd66cab308e588014b1fe596acdedf912f67c17fe6c02cc3, 0x1156ae8fbc02faffe66b7c83dd66c62ca022ac884e18a57241ee0fe65e02861b2e2f6bfc8cdcc3a32fd6180e401a5, 0x1c5456aa6119a0c50ef5318634882a86cfd446e15e85a02f715f4ec690f3983fb5e96951ab3875656b37061ed2c4a41cf699822783a3c1ef97a8eb5209f5fd9040e619b50f6ae6a01e8b90d581c781c813a204d87a0489e131db6dd5daa2dde58ecc813411d9d40a9ea2a6efb3353a1899f9a4193ad457b9832ff88debe5f7a3ff70fe650a63d95bb1b23c0a359c72fdf9114baa2183ccd8baab70a3790d020670a9d7e78f5266ed812a17d216a80bbd9bb27c87db0dfc1f75ffdb5aebf67515dfc55fa5807b083d955c656e2219000a1539b5cd7973def2c00726, 0x1673e10b1d371d208577215f72c6187480a10cd9259238dce2b708a63a4ddc62f07549fe287c4ec285bc0f18d48425e5e6dc87365677e378b8f17be25a9e9e4a2d8f40a97be33c57afe5ce89f356e3af77a7f0b3cb7d13ea7845b4cf1c32a9afcc20af18fd76b43ce5a328e94d29b8e76c6bd9a193772013de6af8c5f98b2320acfca6a577b7b6f50ce907f7037ab76afda6f7a219015a7d3e4908b786bdf4549ec0312766e4b38e15689823364335b7ae446b13488999dc50e470563fa2a0954baa15ad1d4a0d79d6c3d8e6e4d446b5ba7e34b411fe0cfbbf199dee4e85db25988764b8431ad47d22d91f8a107c224df0150df04898db735aa54ecb107062c7edb022722bd7d5d5eeb72caaf6a183e7e6508da5c1dee23b1da71dd5a1faedaa6230ebad34bc6090cea482e7d1bf95aeb51ac4f4f1c95090cf6af1d3110d64950ae6af55a1eaa96c280f121ac73c0d678f086c5832aaa7bc2723391798260beaae15c42910ec4, 0xfa01a2ad1eba4368fd99661df551930e2c918939252da15b1903ccfcc70ef1b1d782de29069135191d3550afaa550a12f3bff6936f4f142dfa6cc963f2f1ff57e2f5c9cdfb594b3d67867d609420325, 0x6c75745fa7ee45837b91d9d00a106dc4b8562b25c277b69231a0e7a940c675a3a1ec4c61dd1c1b07d9822d4c3b9699debe788f5e327686c3f63b45b0610265, 0x40d26ad10e8276d4a33a474f4094649a1942d318493ef9ff9a70459b2e860a6aee26b277518c559cc45c8e93d1155a57c5e67c37fd76214e4dc54a2a75f3efcfa643745a531c753fa3b3efb033297371179af2b00f1dc72b4055a858a53dbff9b7c9ba5170ddd11383446d4f608a23daec43047fa9e865f1eea0104964183125e689ddabe021994a88d740b5f69ae3928b2481bba01888b8317f34e030ac7621a32841d2f423341976535be131000726, 0x817ef3a9c2a775332ebb94e947968da59e83a916100e5, 0x54075626a26275dd456df7920508b611a7aaa81eaaa6679203aea0255f8bf553f85906e81f1142ccc79883359a8c4811aa3305873702981d1f57a85e7d1321d30a0085686bcd3696beab98bec6fb1f9ea388ed127c0988e50f5aa30dae02c42f4a1776fb4d6dadb3c6f6e0483c39c20e20902b65e944c20525, 0x196b8b9f79d1f738c67bd14be4725f41a95a4fb57f0f5d2fcd758e9b0a9eb4174fed0daefe2a40f9df3d257ff364691c0ed5538b127ad2b09df18f3426411ee749b687c318e8b1e249235b29e6b7eb3799ffb1a60ed2d4f177b3f2ee629fb9f57b194f0ad4a095d334e57bb2b4a774e83f7b5fef11a80e02aa26bf280518e3fb77fde375ecac5987645bd812d35054b24e4f05495dd8f36bf9f82398274f79be26d0a2b6107c4, 0x4e470c2bc1cdd7bee257a735b765a25090dfd30b0350566cf199bed749df3f03758923f8bde2181f4e4ace4c80c8e45e18407de8f000228, 0x87d5a749b893db968ffdd13db6683325c043851e25548ce5ae75dfa5d24b7ccab48092b787dfc4e531bbe4b752affdcc12cfd54ee8cea1523bd0085bcb8eff2d43c1d3b9ab6ede38c1c2696be369cbcc6777de8bc37cdd0accb7ef0dbc07eb72b18d54c1b6f25b4fb4fc43efc7f749010467, 0x9356670d0c1617fdcca5ecb09e1f10cf1d56100c5, 0xd963c406decd92d1fa500fd5fd93ca78aad43c2a750548db1c8a4210eb04f119cafbb32b0ebaa3d496fc778a27373950b28694e1c8176b55f1bb9f9eedfff18e58ef338f1c59a519fa7e8c1aaca52ec56d5810305, 0x1b7747dfd80e6a80909287acaac392ded136ac508fbb76dbddab475379fbe8ad0f1167d195a470038c231909d7e551f74fbaa52e686742a41fb80b27c6a95c1806d64f27923d2e8ad2ef2fcc66b37947534b86e9482ee89d49ec46c1711bc875c6491024762f568f8649bccbc892580534e7dc6db05cc6040c754131cefcb78be1bc618b42cdca9abb6646fb4a39a8eedcc2f6ad7adb9fb6ff1f5238eb0beb62280fd9dd998006a5, 0x1c4b63d3abe4a6d06b6fdf1321a450e7df0812c45ebbcc5bb9f0780caf3117a66a432e0ca52117480b8001e7, 0x1aa7600358752e501993dc3c4006741c3ad7af0d3c65e7bc5f0127eaa35f40edfbf5d28fff0b497f20ac50fdc17fa06bad97f867dcbd858f9d8ca1ae80a4e9aff43115cb0948a4035e97a3df5b1735a0f76fb7eef5d29ade240163a3425e10d17fdf5ab6dcb5cc1e870a500bd6ff693685a0c10f5e3da07f58ffecbe4b2b38b724b540d45ffd5357f7a36c5d2707c64f3510c62e6f032bbd3af03f354da180a088a998ce663c2529d966a69b4c68c9989406d4a7baf6e0445d11c861be0a90faa114d0fd53efd153b39c9a0bae55e64574572c1d70f01c387cab8995c300f1e63ddf1800a05, 0x3016ff8f86d801a617a3206ffcfc33759baa580725f4c84cd566159071729d597c6010168, 0x297e92063f48ce12638cdef1b161857b99e2a609180981fa7b2ac1759f41d8abdeceb3a5fc1f3f62002cd3506a5a2f2461c507f1423eed3dc1370aacb287655c80ae6d449e74b9f678d530402f6b45955a71248d422978cec5b5a3fda0be70e3f54f7f3c4c265514be24c1db3ea75bcc2a54dc44dece03e4402d78fb00b1cfd47c859e64d1472640424d6f1d982079fd940a85e2552e995655dcaf1dfe38dbfcf88dd615888f2cb2c6171422772d38a77c9e6f2d7855a419a46e30767b86c9b8d761c7ec860ab86e813a39f480272564ee75668045b1629776ba5e05d6780cecf652e3afb9cb674e49ab1bb934608906089f310bae42f02bebb728d428bf9e645bf8457630b713cd93b1f0a47908f29a2e02dae7be953386af14e4a300686a8943fbd2daa501c04e70ad6f36c00f5bfd5924515aaf00d84, 0xab2bf45b459331bbbff9d3d914e78513e2ac3a5663f93289f0645087443b367a3f8c3fbe733b97afbc11bbeb6fcbf34f3ddc810206, 0x1e8d455cf83a5a6b6ed975b5368c1dd50213a84b5a4b6de420125, 0x47e34a2daeb58a24370af6a896d46785c3e6706ef796a614085fe732ac10146, 0x38f05881d0e57b5da9f22fca75fdaa53691908d4d810105, 0x16f128ed15672e35d5b30963400c0e1f0923ddebd1a603f53b2410126, 0xab6c5ef85832af6e627a5f671c43bebb348a171023c73d745525eb40b9a53ada76c493278e005ef72520201c9, 0x1e98e390cb34b2e3cf0978adc92a9fbd530753cf49dc5f2de9b84eb2301e4d6522d7e5f32d8fa65483e89c7b082732c18af540025b1b424fd0eb2bc8587f2ba519d57b01debeecd2fe6d6471990683f5691fc737e26d1217c52253be0e71f07c22ff9257c9ab46d0f649e0fe32ab3a50ebf2087a0157184ba1097d26c08466141f40f95b8974f2198be773e81422728d1c04f9e0be330a4da19935bd17c433e66b16604a47ec649a8add621344dfbef7cc41d81adc4a7602d77b6defcd17b276ebc2593061ecbe22bfdb5d126e5886644f00fcff68e1462341af26337d5776a27d3c62810846, 0x6c3e68818aff0041669ca265be461d131ce3c0b643abb9079411e2fa574c755b720641987b01a5e50743af5ba20b89cc1d6b780deed9672b70aecf9b0b88c80b73a89f8ea62bcd2ba391daff9370bcebb5d1f80e025767d828aeb991e72bb90413adc16c31d393369589d6973a22de8658155b07929679ab47b84abf7bc0bee8d0b3690a38491d7fb28fb6e0c7fcad92bbdc57c7994d272a6bd57b17aaeb222aa9dcac9b11d573a5198f0728cb69b71e80c55adc0a5374401534d1a17dd626f24ca355043eb70812c8b070d7e9c64e68f32ff7be84007c6, 0xa21894cb6fad19bd44295896a903b23b6e9d28a0923094ec198d47ab0f75fcf19077fb9269fa11cea5c375040edfcfb52fa8f34a5c1047d4af1294f6c33157166ceddd5b438630bc71bee2caf8800306, 0x14849cd2783ca6e2fa5561a62f11c04a86aa0ee89105c729bc9e4a711668e87223aab5c8721eb3f45fa98eee90dc7da83e279928fbbcd49064e323bc236e23d32682726efbdce7632d85769f8f3bda7d017c3e7eaa2cf6e6ff41fd13896df7b0979189f17b1592f4c24b7741f742b542f32bf512adf05bbb3bfe7aff61573b6a3a6f0ac5a50dce2e14fd13c7a8763e96d65ade8fc5ec80e5e3a0a1e6033b5acc812da49de1b10adbf4d30ede33604f02b2bbd5c69dc79e4bea8bffa750d32c994a344f998c999812395786f66d28d0e8e86febbbd7406d29169b935492484b796d40641df15984dd71eacd111bffe83d804672ab1995894f78851473eae136b28bee4d000d6cbde6bda53addf36917cee1b9ed614097d6b5c0e709bc6916539daf66e8a59988eb12449cdb27b6e0866e0555b1ef047c688b442796230bf8c75bf3ec8d04e88559f0a131dd66ab6f09e989d2bcb2d305023c1726f219404dd9ed713b5689ae98b4d97753b2a3fa8e005104651ee8aa4ceb310713e42f277f128610cbdf387c61226dacabda6ee9595bd569cb8ad697f3a38f711f0ca117265092b1d98f2e469f30a1d84c16dc392d302fe370d65501b637afeaf562a706c51844d54222ea6ded30f601136ed40d4cb9ad40cdbbfa53d1d388116d1e7d737ae10c92b7f6edfc1f2a92103a0c4c938509cd89d7cbbfc32eaaa41fd1a4c3f382171373efae6f30c4ac8490744cbb94039437678c21578ecc7bbd5bb6aab53501ad63bdfbbe5b7dd01783bb55544149a38429466b55a7275ce5aa9eb550fb339cef368fc13918ac8432ba96352673ee6bbcf55c76efe8f99cfa0e2bf09617b8f3aa8f5c91eddbc92c2242324d57bdf13033f4d116aa92f34e60429e8b239c6ebedace4a839692fd90e2617d38151b8c3d20fc1eb1746b70e70d01624, 0xbbb706d645c837c638d3e4aecc36f0f3f15e5937ee7447b5caec80550db22d39b70f8eaf1d65c3a66cd709765818b28101c7, 0x123dd4dddb4e636265fd283682482b01ac9b4585f5f1fe9eb0d4ddc411a799c672cb5e21341a29f4de7c89e56b0001c7, 0x7dc71ed6d108826c03236d80beeb801028a309c076ea6f0e4d51b5becced40a1e03f6fac5b2e66ba09da0769d08ffc23540934d030fa9e8ec709b460790b49604c21c28b4bfbff174bf3dfc2c1ef0dab34eff0b7e59fe038ef894773df7e9f2d6b74de7d023fa093928daf5da5a10ac1cdaa540b8ed2e9490cd119cd32e5baa6e6f8e02b1b71fa7257ff72db52e7dbcdefc1bd325439ea2427d1ed0a885a2ec3509e85f00160d2f1dfaaa7b0953474494b0c4f2aa2a1d8bd6ca46f7ffb754ad2d8d1b4d669325d4bf691166d9b6b3ea630ffc998b67bffeb21761969f8e64caaf40c859053f8c24a6c57c2ca969f55c27aa3ac46ba99bd22cc1efc3bed2b849cda6341c7f7203e3f3c7e6856e1898b93e239b17e387ee91a4b683d314692cb777eed16ddcda67760fe041445874dc6b4dc594fd25e02fc913a5c0f30fae5c24a1e08a4f529df874475d7b3b89220b0643534e56d98114929548f5f5f0c4276400a65, 0xba87c51a71f1162e6875cc910ed89e2b35b32c8390b52c3d16c6e2465b7d126dc48b41607c4ed8ab356fd6e6b6712587218a0219719cfc00391d10c56d7d63328a6171f5dfe7d6c4a1f8348eed17a7ef4697c560cfa3691f41ba46e06a122e9ddb2db0c20d410426, 0x16cc4a865ea088ae07c4dd1b13a4be62c20ab881538da1afc2c9b72a00486e5706dfc42d86be0ac8fe90906cd5214d60a82b1e0ce2246daa958196e3df4b2bc28118a5c5828ca314ddbd31171cac82d9a1e881c03e2031e4056aa5794540ef534bd92c2f85714ca45268900c8876d4ce6d719c9511e901e79a30f9a515e9ce924b8f05b6ba02d31ccb690754ff26ca2e136e10db09fe0e4b049135f01af996e175b1f36ed03d94968f1d3918923d1bc7d89202f5da8fc4668af078b965103a5b15518ac37731068cbe6f405cd7c052851968c8e1ef8bb5b68f4fd97b6871e97664a06392bd8d007ad3d6b3fb243b376313a414516b5f077ed1d6b444024fe73bfbe545f4f8e077624fab484bbfbbbe363e86a5ccc2bcc770df6a940a3cd29ca76b313f666b97b2585f651aa314a32c7a475740d289e5f5e6c8f8c847e4bf9ef7ecd8f0b4450ac7a12b684bf7065837a9cb7f20d3676a235d5363810a65, 0xaf761e34b357b1ac8ae567a99b45ba710c92819f8b53c501d34e2a1350513785cf004001ec2e1df017e379682c5f12ba2700fb1e4007de2402ef3cfb2881b2c717ffe51103f30b94db5626aaba41b5a33d0c4b50eb8728e4d478f89b60b5dfc6d399b11cd6832e4323947cae0d8919c6765a2f31d631eb3bfe2113375a48e49a9f2a2719c9bcf980918d0112d08cafef5e33c29ef11f2f9cab102ce890880ff9239bb4c8aeb0ceba573e816f38e5a712e67cc0217196e343d954ab7c05d32c005c6, 0x2003de2186cd96ef9b944b1d068cb53504ef7fe3324c6be922799aeb62589c49917fe6cf76ce0a90ed6b99710069a8b20141ef9d4f7b9fecfc870ffec8a9902c00e0e701cab360ddf735b905676278395afc94107a4966ee8b528b53545da3117a500d85b97db8266e6e5b7ffe94318985d4ee1d02995eff8f34ff5693c18f470cb51d7fe5d4d7f227f5e7c2032e2f19d610a1d001671674f8b17bc44f67aa4d65b851924f52ff16b3d722eade39d1ccbe345e67e18969ad82542397e6b30470c3116d6e1cdba8e62c054ff0d8c79f33c20866176b709a84d6ec930e2baad46e2b199f1a654eec921fcc381c66a23582068c02d8c928cb41c8712c23eac5e8347891650046a9799d0ab69a6bf14218221fb887a7aba27d0e0c0fd2ba60430294eee05ab0a596de4da37e255048c8655b7e484b88323014508eb4a563c1c436dbacd985d556e6b4c0329156e2faa0782259b3d56270e37692cb0e441c3b45ed5fefc600e45, 0x658629cf6b956610ff723b202d39c1ae70b9baed4ce58c5257774ea251f0bb2648bd347d50f12987df11e3fec42814a06c9928960dadfbac5f10b751734624ccf5c08a788d41f7be2675179762d35ec7234ec25ed688b6c238dc404fa7d17d07e3963f908f262118f886e83f1c5490a3f502e3b7f783411e2da3960852103dabbfa979ee4e15d6ff9123834b0deb72f0abdbc76d4f5d364c100f1493e10c984d1c4d8f9ee6cdbb9aac6ab094cbe64525cb55bed7c6ccd4b4142f8f6638b38d7f0f8cd8108a58c76afcd413250fe76b149c67b280a047798c178a0a90b1217fce63fcb7dcbd0a9d3264e3078ef3b410965, 0x8dba1beb541898fffbf861fb16ce40b85daad76cf897f625dc81dde340ace62058350809b57ab2642bdd96653b6906afeee19d59ad37b911d581e56165d53c0eff89df189150c4c06851a16a46fc8d85894a7158240289830b6b580c458889c1a07f4bdf857584ca3faca1f851e0eb4e3f8aff44f4e630606c24f1bf5f23dcb6dd8daa4ae95e812f20d3d051ffe458bd77d8f6f65a3268a5df154c7a0264b9166fec1a655388448af6d8fd37881813a67ce0de5934956979dae4c7b9330f9d629c2bc1f41b02f9f4fd0fd4b106d4d253ad8fed5cf28c0b0c1cd24469839befc5e34327fc35d2405f7a4305da7849ade4a6f72889484a81868f311061648a561f0da532ab0c21418998215b0cd8d06fae67717e464b499a19ced808266d8929fd24d1c6b80c0df095272e8d3cb52183a2aa95c4c6020ce5, 0x70c06f31be12f4705a5862f65665d549ff9d7a91bb9fa7afecd7901d8f41d20164, 0xa6500a4b564e7ee7597989ff20519908386f04cd75c6a98317556468c6f1d14b4c9d1ad840b723a7cd2b79feaa513915bddc7c99579549c487ab836309532d9dd7bedc94e57bbb16cc73ebb394b5198253d4e86df47354818f4ed617eb9e47129f0d0d7263e3ed668603f07a657b52929981ce7265360a307a4813b69a68ba70bee594bf07f2b42bfcf13265bddfa262e24eda68c7c82460478c4c03f86354306d5b4947a5724aed35e76a48e0f9db55ee00625, 0x486aeae7a734b3bf2e3a8eddc130a0f8e8f8de82833b2db3d3a89f9f74c1711c2325fac76e10e5b011df3665b01259faeaac81710ef774eb42d4b71f2daf671f08051c6481374106a8f9923ebba278ac0863a582d6701ea3776a92de531ef304bc997028e56b7c923b434fcb4108ad1ea466a8bb9b99d69bf76788021c37e4a82c30a25d4617bebd2dcc7ee0a03575021550c32117a1f16f1a7774a94378dec8bef1ee8cf654ba3e34582207e38d1cd53a9e04bef5c09787a48e8682f0f39f99ef82850c49a4e2e7b188044265ed44f6e740d94ef009b3b16e27662fae1b07f3a0d0e5d3e2e1df70e43d53705b0e762317dbf944cd3883776d921d12233fcbb5e9d3aab0aee2e8a29c0ea41cbcd0213d4896411ccb864aacd7b6bc0690da728b7dd8cf2510dcbc1cad176dc7db7d0ae9dab3e338d4f9e2557d2eea42d501129cc5fb8a5f50974893e5cc1b3fadb13686656b788fd1b750ebe6d5673c6634a228862ceb5771ed657fb15c208cfd486d7f6e88d925a8e9afccd22d55b909b767b3b375ce7e16cb2e4c3774be8fb7489930701b78d397627afdc3a7c048511c3a6c3dbfb038a606c4e5926575c8fd23ef6a9432c9dab336e11bd77459de3c4d70acda6a7bfe71522a6bba0ccea1de8a92adbf1db369a1e9e20683380cc5bd3730298e050890a444e3b72682aec29bc7740d8c2424473433d8a49ceac1a6a0e700f60c0eb543b495f079e2b7e4e01e4df5ea4b51b82e9be3494fba89bee11676ed996cd339dfa7004dd2530388e1563d5c8db513371cdce5cfc507e229049d9876bd9eeef4e6ad16e82b8ac1ff83a7a086fa03d1f7a3084cc7fec0c38d8735641c996c930185edb798bc231d176ad2a9c5d654d16b1a1845242b935835a4c1a821e62cf6bee304ae2ff1d64f54cf1b4a2676f5a8d4ab1e9c2274b8fd5673cda09f405e4fb0944131d66c448c25d50db8717a31215cb43b2264582484026927248631bad481851bfffbb8aa088ed019018e4, 0x3ee34a678f3bc8b5f2065b98ee9de43493e2120554768df6923d497bee5f99fd3d13dc1dc6d974f3e88e29fc3c4452d0f40cad6635631303369f53d5bf540ef0639e83c04a07e5a72ec7eb9eac1e94dc7226e5abd65353a1f5a173c0543e6d371c08fd9794f968e381da434dd75339f1753fefd1f2c80ac20d608a3ee1c206edc451f8d7db4959b17afc944494e5e899fa07bde1a26e020547, 0x1c4ab8bf3725687bc6e9d0cbe5caccd0c980ad20f9c5d1dec9ffca190acb4ca7bb6c2f299cd327a5ef04a6d509fd48d417d91a956c4d4c208b18bcbf6e31e3e104db1cfe99185d6976f8620c3f4ba55c176d43e089a22a9131e2ef767ecdda3e4ffa3e55b32598cd1a7274e37275bf1d5cc9f25c1c36f2b633f9b404ce7eeabb3a444564ea6bcaa4dba6cbb91762bba1b754c8c932fd96b76be4e5a380440ab02530128ee0c97ae277adf7309e41fe5d1e13f2007b2d03e7bcfdfc9cd58937a27e5af4be012242c08136bb4c43ea809b2146a064d5c5215b6362311d44d459e54cbc39ca4949926815b58bdd5336e859d29b84f5831d2768af7896963dc537c698b8d6f857262a75079cb3c60cb0fa173246298e63b3f7c5a83687735813c5563e8aae09cf8f31b464e2ac2cf336073ca85262bb6c9c85458c67592b4a71010e453eaf44dd088079fccb36541fd70ef11314fb929c8d0b0918f94fb545723241acf0b6dc3d10c8fbfa9b53e2a9999c7a6ede08d9615d438322f1f690cd0c954167e08e80ab62c794ae3cb4cc2684a27e44bb2d7f562ec7fd905d35a278b2cebe67e456a81723ca1ae5d7696b3907cdebee12ba19ec2fe59acfd29659b680d4c514e3618b232bfbe4ff2cb4e5231a007b8fb2eb27f5d98b3802b71e864c18144cb3c2d8b1a69ce4db2d3cf703e71d1b613215460f29957f240e1254f49291e7101b1e1f885b4359a378f5174175f36752254beb9c21ec3b0742301bf03c607f0ac2230af6b7b0efc734c49e3dfca277c7f07a46a656d2ffd74c81958eeb0a390683f92458bf288e3af238ed42e7e9c9e64b95d3f918e2d4320e3ea7854ca9cc31cf5d96a26b8b1d530d146a68137cd9563fd91a41cf0c1da798b650ed53e9c331aa225d97d53093bfc16b86eebecf3d418e82151f2191657d82e03494252cff0c442376e1f0bf1a44e393ae4bcbb9c068d954e13bb1f99f557c5d2ea470892033757c60718ff2f6f1bb97ab7863f6b956b4ac0f59a0a4bf78faa2aa8a1dcfb5da9a5ed11e308750ff7e2eccb85cc94ed4a044521284143cd8e91d9702912f0c48f77af69fe76959fd88f9d77a2540bc8961e9af3e62400400d47b91a26f97b05ef5c18e2f972da505c5dd9cfadc76c33f71661073eb79d3b400aa02e8716e62cfa2c7dcb85b444db3e159ffd465c3447c9f8770a8be96d76660e423231502ea46cf7390033fcc9a0e50467f1619cc10beec0674f1ab536653b71481000f72037be8db9ea276f43e2e19948b7bf508cb7f9fbc4e477ecdcab127e076ccf34317963da5f2b11c44f45cc843adf274d528aa445fe08b7dee6b8a95b4b41abeb5c9073d2b517e04e86cd44c1de0513e3746e41a925a6840aa5aab7024b17a23c9950c2aa7d850c9bdadf341b1e6c7f561863f7d1526a78ac9b0c1bfab59fba89ed2cd48deb4e171a24834581b625351251edf4551e6bbbbc71907ec876d258074ff98cc360892f5ab054679b1d3198c0f00fbd1f860ea3bd527fbd642b2a68694d10ad79fd2353cbfe6bc3a81568d3f6497a82081ab1ef860c3c52874bf9b9563ddf707f1f16ce0cb1a7f0f29a52070358e84a0de1cff8d1dec5eeed2ae2dfb9212412159d7e3d28c3fd5718a69592b8e6660ed76879fbe9b43970482860d87e1a56af432ecb79df52fc1576ca0b86996c4fcdc76899c2f63926a8c9e23d5cbaa7c22316f3be509d154056f52441b8054489bd8094209801c0fed1232aa159fa0b800ee228175b3707073394df75bf1dd3b032f07900840aa23fa2467138e271f9b3fc2ea4cb871f03, 0x41fc2b3fad05c58abb882507653bc1469ed1a30bdf9619dcadc8f7cd740f1bbf2a484d508fb6363897867005830d4e081c396b5394e23aa9eae2ca8427cc458626a41aed78e4a114889a62fee519b56529e9a9eff804adc30386, 0xb4d803ae43850540aa17ce119ee433fc61bb209340d4240ef78fb66fd0bf293bdcc7fb56cc649bc178c8b305007a9b40d70bfbb26952bb95b20b4ac4547da80f9a34dc39bada864d3962ab72281d808622f5499d6e8fce73b467926c6642329ee8fc4ca4546cf4e6da6ee096dd83d321b47b6a7d24d713f45ae2dec36a189a992b9ed93658b1e519847ba5c11dcb432b62ff3b19dec8feed071b34ff97e94e7f12b1ef9e569d599afbe71a6e80b8659d322ccf9b325d772031e0b19ea27c724f66363275111357655ade6453d366890f03029d9d547d446dded5b193af4b3679877f1421fb11fa06e086e59cfe873f6555ea6c29006ec5e7aba95264235509093132216ad5f7045ae2127f0ebc87b74249965012b9c20da25ac0ff4d0fc0bbccd35e1dd8cc7f7345cc256000a78b5c07b61b7160d0de9c03014b208e62a3fae41eb470c3a544dc57306d5b6a9143aba1c42a0553f1959d3530a2180673f5ef697f321f3ac056df72a33003b6ac5e35bc55e595200886561ad9cd82b7d13e8f667404dcb0700a8b92f149dc86b68ec0c9577593c9f6b61f189b308167ae51ec0c71599b17e72acf5448736ee8e4da869b3820e39443676e686615454b32e5d34ea9949e3303c814fd9a8d0dedadd9acb6b4a6f1b401c657126a0468cfd9b724fbee2aafccada47cd845818775ffb99bfd615161f08d9cb2b2a70f7ed4b13d9b983b66bed07bc0cafd6e75dc1f4646b2b0743dd6d8332939c1f76249ec52e518ca3dbd5cf9a47db76539bb14e7ee0c1dea6c4f4a75be11e07050c484a4ea0771ef5c0f0149f095d916807df13723d3e868891a4b2d3bfc775ef46c286d4ba009b1cabd5713c4285ea07ec96a39231bf6b7396536be0f63bfa7f08ca0ba7c98417c916fb64a016fe394b3fb07005dccf99ff8d44838720883bba65c120cece694ca9abd3b8cec3ec47a1066e13d492dc27b653897999f3d52d5342bd53d1903eaa6388ed072cebd94aead8ec71e1b832aca3ed368f8ab5337609068351baf01b04, 0x3d13e9b947ea064cedcfc7178ea9ceca69ac42f05ca674a04e065e7cfff1747594e981ae2607fb88c4cc52db3d1ace24c84c9c5052d2c66eb9be1ee6da19d8535d263627f2c0c3562ddfb5388725777a1536df8f934e6964a0963b7fe96811e94ca9303da54d15913eb2a4bd0cb9d95dcbad5acbae78caff788a3034eeb3aa1b99423e5d6e2e6689c1d362a9840a00a7f4fc5668b7ea121eb742da559ef0682d2058f79c2c051fe3f1fc555ec7ffc62cfab4f36e269eab5e0d90f44dc06290a408babfeb0fd4d218b26db0c6943fea58090429e56279c5266a97e0db81d615a40621bc971693f2c975f3044b48415e513c1f5de14760c38484340a0c0d0efdd2b56f5c681146fc3f471afb89a6a287bac5b829b89b06289292dbacd3b51780a27d9ee114fbc7dcc906d98208736600ba5, 0x16d15ad6f174a9c5d90dd609b4e2cec3b5a9b36a50914a5052ae4cee402aa597a8f28f8b3a2d16abde3f1a387c072113dc3fc52d23663739b9ab90dbc9d371b217aeb0d8e3d3a92bd1572510276320f80efd47c38ab64f7beed415bbfb35a8b58ce9ad65dd64bad97d40bc9afa0b3d62d1b10ba614e2e8131e45c37736929ff2548d14b76864a6250e7677ffec4e616fa331d89dc4a34fdc0cb95fb10ac3e759818827f5692b2c1106fe459c88d7c216cdf7054d3df151a205b96603c89f3111c17ac5863aab990b39e11453341735a0d010f72b8cd368891638fc3432170ae9d7fe93bcbdb8437f8252cea32e35b4ea887915dab851f4d9aab841ff213158f772ea53c98ebc8a9c4a11c6353a5ffa296b9c340bc3a1fdba0b6d2340ead94281f46af125173b0a4dc8b57cd9cb95eaf0758fac115976525a04bb9eacc23ae07984041b4b9bcc00ca5, 0x75e1eb709bded6d320261e199cbfb34d405e273c1444d62e9d4f35657ac8ed7abed9db5cb3f29e882fa3cabbdaae007d7e9a44559de0a021200a8cdd1feb20acfa6a65152ee4a91ff76796a202ff97df9dd47f04f8dd9d7985a246bdb3fba82a8e2f10cdee373d7c5cef6722169adaa67a5ceb64b6ed3d7dbee5b964140c234ba1f882b82194ce32f1b9f51144920dfce00d8770fa16ed315d75bff6bc460ba875290829b576282b64f54d2db523dab512f6b87326203adff32c89048deb913143ca504272506bf82260f0c8245a2da4e438061c6995768053de20269e67f88a1353128d250533e5c9b9cca0c7dfd8c4bd2f089e9cd7b002b946bfc9907e432567491999ec61b4d994e030ccaec129f09a6598f54fc22d0c836d4aed00bc28259cd30c2cccb9b8fd624d0538355af67606bd299175b338c806704303cffc73874115061442563a0a2ebdd98c1dbc9e2c56af0327a0df995b6ba9dd8bf169bbd095ed43f72d71f93bb5153585710292b6080f86a9087b4e207bf67139ea20693825a2b013db46166f68b2a6e41c1d6134d80846f1e1c60265f7e8cfb710812845f9057f44d56d1166d7077e15f1ebe1fe4025cb57d32fa94dc2e57824d68643b9888eea370a5f351cfc61279b384833810b95d996e347ed708b7ec1b3c13cc102d0cbcf555ca0d6911f11705f38ce3c01db790049ae10d03894544b939a8531f603bb901a2a5be64f0a09835064ff1ea801108d7c6e1bf2236507fe64f2e35eeb3bfe706427dc5a3ac16cc017405385e4a8d938802fe1c5e54e221005b19b2921378ade538f094152fcb021c1abc6d0444ebb55ea992dc5fb3a91d0a4b208e0d343c979b44940cd52308475318501de91ab174765666329142c5ff94998d35aa67167d6abc00d32a91c43c866ddd797f81de0f8b52d88b1fe03fcabaec047d83f76c90858287f12fb26dabf3800e4fbbc63345b13d515dfb678640301ee17b62db4b0d49a21504afdeac3dc30dde3426a6d573d13b07bae33be8f8b38e71edb367d8b75129d1cb86ee7ecfe27bf5aae7f71c5ea13a31296450c54f866b11c3d77fddcf33f16a2f28b97c112b14cf9a0d62c885a60fcb1824303f47d4cef627b7d1297b90595b4552ee11810d9ff32fa9671b02dcc77e5b9f87592e542940a281a20fa5ca458814e692ad029e59cfb6e04784e9eaff430e89ede59b59ac1c45123ed048dc9bc5a3146f2f967fb440940bf0509cd7836eaa6edda14039816b7990f7ab270fa67d00931d1101b9b8059d09709b2923b5ea3d51b20c9273b66cd141dc6aea3795a8a4cbf8713da96431a6b34f0a12f4357274e1d7387f153639f537871b3728eeaa5a7eb77a3b220e4d7a3096b3345d314be4beba4e30172cf5fe409ab5c44a2aa306507de5a878c4d32af0b13f4ca5ee798703aa07d719988fce19846652fb754d8e39175af8f8655bd08d38eb012723c39f2de74bbedcd9b4448c4a207736339d64614b4c92f2cc033737e754257675f2b8a30da549900c63626a2988ca28a8327b3094aba5b6c2bc24e27178c043524526e5f453f94bf36ffb991bafa8250dc5f2c063d57dd2c9cfc2cb4e4b8da1000dcba6fd3d9749504c88e77613bfb9d14b22b18286c188d3e007d2db64cd31507898a633a92baf79724712586df53f3be6cb6b56351580df3a9cf8569443908f2ced2b9206c56fbb947fad1945a5b73f9c00d1f3fb59e09bffde65c71436824f8adb97e0f95d73a920f7c32b89be5b8d9b883cc6ece5398554b9b549381852c570c01ebba8725a561ffd34808870d0e90d44e241d3717df5c04ab1d44941dcc345bd18f99846f42de0fdedb9ab9d0ad04dc55f2eae0979ae6ccdb5e2765848d3588b4ec1573a697ecd8204d6ae193b02437560c4462648129a08247bf66301bfd6def6ee62569b9356781fca92f1c0546e635b3af8466c02eed7a43532cc6a1d1d685470d3e38fe7e79d7693f1e4d4922a95be619f8b5c6d48292009b6e0168d71f13e940f5e18ad0d6ce0c30155ac1250a570107d7e376b1ef6ab4b6b089110d8194dfbd664d7b29f09211a49659f4142d1361c34ac6143a36557d6aba3be8e5e71f8ffa8606dfc38f5c5a104050804c30f0266c25771cb69e5c04ccf501b6d2daf6addc9a67f6f7791633ea1bf2d36ddfa4601cb7b251d19ab3ff9481594091033adc7bc73fdee6ae8f05ecbb7f3fcd7b6da08fe669265813a0dc1872fbacd377a37cee29c14f87346a0ad8e7c5fea56425c68a0b7e2b14d3496cdab0ba2b880d7c911858241a2987268e7c0967159c95d7cc05e355d7841213ff72a7e2f5d9277282638deb20c97aa8793162ba2da1dad1481d5a9f10b05557fccdb34ac9b48ffcb865a0205061ff342e27393a256ec0e59c044af5a20503e42, 0xeb069bff825b8d0d3cdd75601e7fb5fcad1b8200001118f9354c0e75b68061ad317b097fb2f33b9b2f164d097daed2515f8c06864f535864a7c748104484499bee84929095cddead2caa44de67e1bc4d3ff41fea428f22a4012c54148953707af0429b3a4d485f36eaeec69a220d67f6282d1a26155c8baf4859656df9b01b3a882b946919f6a3e96f8b23a65fb1e66cba78c76a472301851da63cf25a2a279700896dd3be53ffcacce09c6addf16a2c0b816d2a8c5cf2b7d8b68c4bff2e3db1408d5b10f3fabe53edec895d757559d85c0257d04b21e0c63de91849ca0914288211723aa26565ddd541b6d25220b67216e896167d02e60895447ac6da3d6f11aaf84454b76158ab1cb8a4b6fae46f7d5f4147b5b72e2fe4d257aa97e9eba2e3b45a117a41ff41cf1bb22e0651f2fd890db35883d0412a6ae3eae6a2ada40d71d5c3c57e80e032d2f06ee7e152d29e88d7c0bb89ae78a497570c6bf8e36e0c90bee9cf53b1abe78d0b20e84, 0x129b2c46b04c5794b74ba62d055c64faa2fb964e34231f81559bdcd94c5ee4678ad84478a101a5, 0x1be3207bbe3dc4b30be17c807a3c9f5ab2384a871f684e82f6a4ff88032a1970e8ca4b1dddfb984d9842fae0bd7e2560421dbf752c1e43dacefc78a0c22062113d146fff99749ff16a3c72a50e8db1bfdd2191b08ea5ff06c32ae5a5fbf9f8d9e097cc4cf9c8164beb968e075b90ede372a3ba9203e6f4f5b6c9f41bb0f91de79a6312fac82c111db476730f2ae9510900837c2650cf9e5c87b0dd12b65f8bcef5a292a2d92c4d807888dc5c76459c884f90cb899e7f2cb63a8818a5e71a50cb2b18f34d84eb7835df4655a45dd0c5f03451fe4800805, 0x6a45e31cde2ad522000292075caef53240d6c38c54009f838f325adba6ca9771291e2d05efcb6a92dfc83829681bbb1b7942440e9e4ad1e6317c97d07746f6d0e5b89f2d9da3b54f3fe4e54628cf56da78098b30f0dcaae5c97e922622eabead2820d81c7a5ec0834beb72cb94c4660ff7d2addc9f71535646af049eca98ef49d95efee0a84e7c0e4d12816ce243d054a6affabf33b22f9eea518dc660138ff39743991efea5876e8bd8edce5b80778a1f45c6c8cf388d2e7f212544ee6edc3b509d363c9eef698af11e0453136980391062d0ed3178f37fdaf7bd037c24743ab55f5d484946aa87de267d741a5cd5331acfdf81a9961f1efd1971f2fb4448071f7b32558fd9cf18bc7358a1af56de235ecee47ff03be16d66d43e8160efd8c21ef1257056c7ccb4cefd2b9be4a95e65149a8154dd35699ea144b673956d1661ebc41948de5376899d907eeba8db3b3b1509aeb6ae450dac62bea484d08cedf2db6590b2e14b9011fb24c088d252988fd1c9537d722fb7d7f0b4efb77af049668a37c028dd27553dd573d53505ab426e9ca275e78bd09f3d5694cc12bb8f607786a9747aaeaab5a0575351384b86a8fb0123969561777d8d718be09f3c35503434d24631d12727f7ce0bebaf770e37e9a9ca88a9a857dce41b9c69f96fee7a4184975a68a4b5b74e883f345b4585a904044b3432587f7bd2cbf0a8984c249988779ea11db75037b01ffe1b5e75e6309dfdf6c1a67b03deee5509c95f69d89ded18b2f49f9db3aef651fec4d97156e40740da7003d8471b15467c4d57039757370458d6e2cc9c7299a8e4b9538434bdf4c1daf784728f0315ec1d0d60ab0c16c871a5a97560128a93287f16707ff9f6050072204c7008c69d5732eaecf14f340ea8d7c7b46217f526400232c3e6f9083a05398e212091f1ea0752e848b81bd59a98ccfd8784eaddc9ce451fe6642793026cfb714913a67ce2c098655d5fd06f80c1621f7441cf4340b56b88dbec4e4877155807666d903dd18928a38a5b3f67b9e8ea78cb15a86abfaedf92ded67179ef1eccf3c3ff34d63424d30dd98b45a2c745d3642a2ffd164c29100edd7c4030213534e2cc7e650190853b01051cdfe66b3c01be3, 0x323c51f845f856c1a6e959a8655886af28daa5751f0ed7610d66f048f0dc323873975a5a836e23c5631a08bb25217a7a4eed321ecb40b9323e7141a2b59b1454f0cc0965877428669e51881a961e0d773dfaf838e7cddd426c51de115584812778a47736d93e62feada70dd5a30fe21434f52b3fd253abb1521aa0d5e5d0667f7517e644243534dbbf951fa393da0ce9a875b3076091b6876a18d2fd9563cd222e5811100f13fcdfbaed05083d4d05bd5ce7f6f17a60a5135ba69a2710d205b253d958582d54f7af0107c6, 0x1e8efb2bf4ace8a2962e0304db0f565b6e5ecf0af6f02cb8a124884fa2aad1047a1e572bd7644831d6817fda7adcf52613a72c9f7badb9328f24b1c7e42e86df332b7dd9da3fcb5b7c008f0f2fd730eb52fc02009cddd983e81baa7e4b8184b38838b0be3bfe23af20c1b7f8d4d840eb4feda2541706d6cf8e181bd45980724ca755ab0f54a2661bf695d3096b344b827593adf884253d0ac35c4f23a57ad89beea45af83d24fa4619837d51a2ac495e2740b8cd04ea902ee186088652c9a4bc3f0ff80b87c9d37fc831abff7a64c5f6dfbc41c9abc21783ae342befbc40896da58085d38b10e8dcb9501d13202984ab1b561db42f42d16899984d70fede8c09c375191aecd52b368499ee606caadc6fad207f55562ab1c9a8ccee91194562c39408398415ff7e94b0c1dcb05576a2581e2165d24e1e7714d2ac8aa966ead9db997b4d1e2a42b0b0fa0f908b2938761673375098f264e94a4cbbb7f96ed58a60466000f31f01e564c015b2cdca0f985e0144db9efec60e66cbf189813505f2302780984deb6842185877685f0feeefe4942f570a3f5525a5ca30296630c5f3ff828c701daf45b7bdb05ff2ff9dc1ebe632f702201cea1a979f94891af6b71e54632ed38a5fa0d478b4cd3deb2a8a21243f7b2eb3fa7e6b36c6ee2660d7bc3cc024ec1bd677382e55d5149e249e6a6c77d77cef0da8c892187e2d9e844b04a53279adf1bb963a18e18c8096efc189165a915ec92259915d42b30b017657a483cb7de82df54afa50b407902a11a8c1c87bb2fa4bd79f5491269c2726774722443a8be0016e09607fa797e3544b6226f023e3c014a7928f3dd3e8a74b47a206c5160d1e306f8ab4fd743f28e54fba2474f719feccd3cae293fb2215a188be69c7a9a3de8984f4e8b4776c6645110216ca72a88fd53cc869ea9efb056189e5578e26c7bae40b73ebe84c769d69f165696cd16b9ac898116f9de881f7714c7ab646b31e19f9463aedd724475591b67f7845f7c477aaae380cc11b443bb93ec5b34d308d6bd1fcbcc6509b3029e695ba434efbb40751930a9526e65f9bb145b145bb87cbae932e2f220127d1bd6353f22731c3e3a7c7e19fe2b4c4a910bc08892e0140290519b922bbfe549f04427fa46003d4aee04a20f3c3fec577a91b235cbb8327cac479f9ae863404d71d9c13851933e3c26ff5a798c28d39bc4c4ceaace01b1c36c47237cff9f36365fe6a1f4bae6c69dda6bb525aee7323f8eec9e15931eef7bc4e8236bf37a1c30f35e4286f982343, 0x10772ffd055ff213b2d747c6ab94584b75a043ec0a0c584c5c644dcf297f32d4f5de5b11648010168, 0x5fba458c23b1767f7eddc203a6b11447bf88a13228318a1a88e277881fd5d5268dacb07ec1298769a6e97cbe597aa036c103bbd91b78ab1feeb878d68fb5b407012fdbde879b531362d35d360e94530002e7, 0x11317e4e8b171b8afc6ef9b1612afe97a5193f9cd05cb4a99d1ac04f95e6d8e66a4a46cd2860c4fd7f476e34409d1c4e32efc51d1ec835cfc55715bcb4c682f58aa2c8948407a7a03a42df40d0ff46689802f5740a56ccee9e94203284c7642e942afff3759800407, 0x75828bb445d7b1010edc1ebe9ce5041436a982d85e003aa1610100e7, 0x8bc8f370175c8c44c19bdadf5e019b9d4cf2d20ed7bc9c3a4c60aed4f64b5a3a380a152bcf1562d3a5ad2b6ad463d4af9430876a0ca78576a6568ae51414e2d33616d997b1c011d586034bc34caf42d98991a13efc159144160d21aedba9c8e4e45e230639dbb82beea5b8009ff19acfb42725c60e00187a4edfb2cfecb49a2b201413145657fa57b47ea727655d95f635e3c3075f00a330fb4b8bd68081428702ba4a7a31685e3b39059e8e103b1dbd8a167eaacff9a6f79901a9e2492765799b7336978453b5e94c0ab7e5ed5d70651d95d2ce2bf66dd49d4d94a9fb9be2f8dcee49604672d98df2e1b054772edd481f1890151c1945342ad82dfaddb41178e7f7a3513c9bb942f9a81be60b64b574ec9be8318dd165996b32955082d74c1013bb7d51aacc54f7f1a5c5487b24d423d24b02f55f2509fee8119506a2ae724b7c05830892478b9368dda80825d203d60f41de5904eb464e47bbe678d86339db4f831ef8439bb34eb7643f857333bc6746c82dcb0384e6cfb2cf7b54eae854daec6b7db735dfa9cb538dbfc403afd3148902d5d1532646168d8aaeb87952c1856008fec81777ad0c7e6f064f6dedef57d535bfcdc9160a508e27c854923fdb71def00e6f94fc166d54a2d1a91cf70d20044f3d0331469de75028bf7ace39f67ced3f32c70c2831e219ee7b16451dfe7c1ca8dc2050fc3c333f7baf3e90c2a4b4bffafc1c115249e6629c4e36e9928736063aee3360a27c123de68e43669e4acfb06cce6409b9a837e8a8ce929a94d305b8c28cd3108cb12632de0a3f423fe1dadb859ef4fbf2b6c818ac118d38db0ed82713b5999725fc28ccc6392b7745558a8acf9d6133f5957de0c7ce5ff8ad5353959c35dd8bb2b80ccce9981c9ccb34604058256feca91e84e96d8e485d95c6aa1f8fa81416f440e4349c57a3ad5e6620a3f718af3d0dbe389a35b4a637236fda501df8292fd7a2455b39dea62cbe8a9ae92573e9eea201984, 0x13e451f45c798a689f6599bfd23a9f92e1ee1875b80b11a2e73955e002d18ff04a5dc4710dc4f02844fb5c9373178f03a16fc19e35bed663a6c627a064e17aa39956de971f0bc9f5ca6c07fe410365, 0x24901e20cf1fa78b6065f8a360a40c277ed107ea5d4713bbd6078f40e22c4efb65dc3381c740543844087a468615b1082d32090ed7334dcd400ef39e71b1b719d735c71c5a8cee3a3d5a6eaf3020327, 0x525872e0c4d2c809e09bfa821abc04c6c94a10ab246f61b98a238f280dc1bf9cf609bcf881836aa917bdde11f69b8ea43d3ea9f225c479c5f5f64022834001ded264da402b97581a3a58b5295c2bda5f80529bb11628dd49b78115fa52763b19cc69eb9adf570e89f771b26e0176a6b158a450e31d78cdeab4a1999b5e112ea67de9af033e5afb436d5e44784628179fd0d716b30157886b1486f623609ef5024a031f631c9570c7a509e8422a03b5acf62d7b8c0c0babdfc6654c75f5078be35150bdfe2bebe922338081d148a91b82f9e7be346def432803676c5f72463c66d51704ef03ccd77a12fb76dc33d941daeace7c893f141e6e4cac9e74ed3c9906868f08f59b947c2bc81881fd25cd0873aca16185af2c3c7f26a4b9288e7f4184dbad529b2cb522089e4654be226e8d0a0fd21d5721a4ef41670f347b5ddf3f9f2eaa092aed2b2ac9e1acc00f8a36643aa23113d3cf016b14c071b72cbf9d9dec94d6aa4c67014a1a2eace4545c3d3ad5377535f813aa1cf20fad1552cb60dee7772460709ae82edde1ad95f943dc7791ecee51877453af0b0bf94d4ff9e6b64d47f7b87fd87a4d6726a7da3d2b54cd40a4fd884366241d31859f070fefb456877cc3ec1ee7f6dbff40d9baea3c4afbfc217a1f75e71d4843e59cc1976a9380439358a88651ac8a569c61c1e1e54a64b82ceea098f125e42b2a36864055551c5e39e0dcf0a52c0f48bdd4aa64460d440da4edb6316d6d6f2d78de01f0f85ee8e111c185b4f86d45f46b3011f2d53d9c98445a44fa86a7d3942eb0a2688ba0fff112d2a72997aa1d96175f5c94e069948ae9c96628c096bedb4738dca132e5a3e8259c42b74d44afd1a5a5181a46bed87bb029e915ebcd8220d3cf01280c66181f4f7e231367e8681a0cbd540ed74abae172037c7be5aa089c9298356e55066ee27f15682d4dd998b046cd15e80314febfc8b9d38d70b72ca09f75709b87b71f07da298803afe6a7ff79b97211951dc3c91526bdba50a0dd28b8098e48c66e7f7146ac256adea60196c2bd7bbc91fbc281bc3, 0x4b3a9cfb4192c922739e795ecf3a811a4877f3c9ee81a4178a15ca55ce60dd2b23914002ce1d0bcfa5a174765430c617ce4872f9241aa7923c40f192cc285c106608f4a4b61bcbdde79e7a92b706941da457f750175e998cff7c1aab722b82c9ef1a93d829d5e5195f14be7d692875dd97a7cd4478cbcf242ce27ab1f4ec84cae0b393b162aa86a1815b715a7b728486b342c9866d102fc67d2cac40358147ff711aac138e435a260dd70cf2c9e75256073eafef8b9651fe6d6f1356f96d4b327b13c21fa5051b66e7672ced94fb31df088e9cf55dfb1ca567e39d45d0d8c603f2175bf4dd6acc279e10717f354c61f59242da6a8efc45da339435be6cdb98910576a966f3ed56886c520fbc0f3d0224ae982a1cee3ba1f0eae589f22439e7cc730117bbfe4b3a99b3fcf0967a9177e537fda67ce75eaf766141a490ee23dc7ffca14b0a61973eee4c07ee920694e8e774e287fad5e7b62d1871bca3d946da942f806f3254940cd200f65, 0x29d23915a9ace9a03c98a5ef10ebad15f770a2a4522b757743d722408205e17b14acb8eb0ea04e55da26ec8979f6e766b90580e8cc0c88c8a34095927109aff0e19ddf95e6d357b8581a6c0a28a9c321e97584bda655132d28d86fdf1cdfb24765eef699fb87d66ab76a2c64b48c49cb2f068304e92a556ce2bccdf30fa5528004a7, 0x951ed51a474bceaf0a95b1d0e99d2d6c271548aecbe59b10b1fabd3df32dd5c2d25b7ff79ef10d675ecd40d682ee3dbb733144b061019a2a0241da1d34cefb152d300141e4740a03889b7b07dcd91a372ded26a62e150968aa120797b1269246095ffbe88ac27469aecf474eb582708e684a18d4577338a94209e761015b59bf537eaa1fdb0910912ed41079dd00e002e5e7afe6882dc39faa7fd7171397e186f1526ad410686, 0x296c7bd2dd5e91e37ebc0f05a1883b02671e0f7d8cdc100e6, 0x39b02dddaba911c2ede3053ae57bc81fe04a071bc30194421d19f29e85929b9600eef28cc74967ac80eb972b8d59b24a8bd0b2d9551f00c810ccf20a212a2214b7f5fa75711c110a5c432c026d01fb2ae175d4ead3f38a9a0f7143715dac59a78545fc10386, 0xac003c39c75fac9982a47b6647c3b2759a7b8a1c0c3566334b499cd73cb0c6ceb8b34725b03f33bcefcc21f748c2feddafa2aad59b3ccb92010286, 0x6c449dd39100eecb371447d18b0a1de13185806619f5a8a04baafd4fc20145, 0x9d12684f431cd2e1842e3e007a057cd8a326fdf4578e676669102a5293f2d3d031e7c553a9f99494cb2c91d9af7f41a941a0765ab07ee9effc7828bca07a053fe90025e9aedb58027e27f6d8f759d727186b3923f7794a2f8915aee901b0ddfafb1e5d27db7c9552518f9291c58752e6458bf37293b575b7c09770104a7, 0x3dccb0bd5ea52169328c4dd7df2c5388d1958d4d0ed36ccaf627afda1c67df92df6010148, 0x42958d932c6169ce1d4add1606a57428ef4639995e0390df572340ca9b20de10b86e361d92c33bd265c0fff54615f9ed268d91e3eab01e4091319a044d92afeb99c2466022334ae584e3e0102c8, 0x18d5a4f63c0ede5ef082c2edf79328dea4c454f7da352d0862ea4e095523e40d76855a07ff42e83a77adf525ba24f0db8f2ac6f0fa020266, 0x3a33d75763714707ea9dbefe9b4554ae52ccbefd54e045ebdcdd8fa8f1072ada746c94916258bd31106a9c1e582c52559974c4c41bfb5cc3e48f54cb868e9440c7d56e3649823bc335ab51bb25a2ce84bc94a48243298e73c67e63b336dc5bd9d6a256fe0ba380f4be78e47f2dc0e0eb6c04ca785cbda1827ff52bf0ec84d60c5cbab0a81fe75b9e6d202deeb74f8e93707c9af184972fb81d707231c636aa53761855d7801cb9fd1df7b594f6029b1660677666d8f11ac9c22064fa838738ccf5dfc8da317334e110aafef19068520a69a20d28e90d6f5886aef675d0ae31aae19c89cb3c124bf2de816f02796e1aa6a5522fb82d94044d229dd70eaa9036af057a731beb61b08a914de7b73351e064400e5d9fed8466418db251b68381c9f82fc650216871b7653d6e6d602dd997331c6f26bf69494432bf239d235036e3795a6cde92ad813ca71efb3a298425c20e64, 0x23cd931f7209073c2818a47edf920b74884074ce0400c9, 0x37817e320a7967f5de9842cd893610f34f5c300c5, 0x246e1d0c8586aecc48b8e6a50ff7eb9f1d136ace277c0829da6d8e0b5727c0223cc73ed621da09f4c44b54b6480c0af2db75e608707b299ddb9dc4353eb632b6be10e9d51a7e83f05bced348f29569a2b74c351b48ca192ab57ebda05aa3e8d640880b62b00cd1826871368406d16ac5927d75010307, 0x4afbcf16e07b420b6c2e3ad46c3412d762bbc6571af196991896b11cac881e54cfe63f06546f32ff0adf653ccc46ba4393c6b8355895c7e0f3947d36ff3224dda3429a0c2ee79003ebc80e615533021c9b9c78d966bc10305, 0x1ac1092e766fea18161258a8cbfa51f01f7e1f99e91584f1ac959aa3de0e0058ad532327df19925e40ad263a186884c06ca1879bca050e5f99d62b80f3a3b0f4d5e82efb56892ebd48446b3c0ed1cc78218a1d19b3fb28180d3ebf19b681f0fc11e63a271a2a43b6e8e9800487, 0x60d913987fd8dc15b2b40cd1bcd410d88de86718ed1d4f95fe0935924bbe57030f4c0734cf70c12ab25f80377781af582b6d2983b72031a5a69f68d76a6b7e43a11f1e8b2d3f9deef84a587dae54a646f384caa1fe4a4d61e0ed7f87b441d50a3f324efd09207b6d86e214bd2e5ad55af41788e1f6d70d6e2cfc30f9635652800a43f67a2dcf87c5c4709f2b5146cc9083405f635d3a1c623cc1dbf3e5dc189c5665ba4e9a1612c4f942e9299803040766, 0xbe957e2d07a92b7cab6ee6d5c721ec56e383565fa392a6c310065ba8bd730df00ee128abc42892ab29b95de585d3f09cafe0122561fce1d4fd729807173856c3750dc5f3dccb08e47e864bec2b4a837593fe6a0ad078ccc0349b0a1963973a8e1f1d67a50c808419f36c733fa143a0fd749f0c435d44ccabdf73ae7a96bbfe41d42755bd0afa341d4880de93b137ba761aa24e076a51ad9d19248949ba3f33c816435259e5584116a92bfa9f48da40ef0169e2da62390deafe6c34cf59e58305d551a96c34726db362fd9033838ff0bd43dfb477def463cccadae507553e44a03d81141ff6f36bf9546b6cac3b5011941f504c0e7810962f6ee4305101362237c8ca0ca7a46f06eec4d9f015160a1e9f1185044faa020b9c1d49a4cf3b30d90fb3299dcc59775b9683dec594c62e62600bc4, 0x615bab18ffaa4e55209920e49b0a0d6c02494cde81b13f9d8f69785ad237394aa0df87ca16a7b994c44021f40c7d3e32083cc75ef0a4076183aff5a8e232e2afdb24f1f48fc41423f68c397942ff8517ba28c7f2763de6778ce998028bd37db22f7000406, 0x2b023cc22d568ab6097190ccaa9b49d6b55395ac425f2d258632c12b1eb479191aeced809b39668b5904a4a6de0fc1011e9022c5125f9733cd338a7e420f32c72250b27e0c08b749a56439adcd5bd0f7b8365af10f2e7ba8b3205659a25eb04bb98ed999da0f30c30f0213cc88c5d779ef602c915d4df6c04de75db8d8cf2b3ee68523a1c540d43e4d2ed6a33cb3c841bdc4b557ace27250ecdef0126eeb333e7ae44d7d4c2c624a9c7c8288af8b2f92c1bcdeca4db10880ed167c9ceb10154201c6ac1630eecf6bd9e6a27d016499185c553ab1f6f00b8f91fc58620d8678b03e5618c27c1ab64f23b04982e55973f160a737917e7c4931c86deef61c754c75ffe454db537c547564cbe8ae63cd50d51da043e58cc8b6a5c1160a96fd830b9a94cf53c639527227788526ae965468f247d5e89d410b0e7ad26c9c4f2bfea957270e5e4f12572cf959403c523c768f8060ce8eaee22be804327fc1a833a89014d2cde8f3c31630b27d51f73390d4f70d6b155d7b5063a86ec73352e7f0aa11785f017b9b675c51583c4caf5cab2a9a10e4eb26dc5552689ac330c1681f7153eab718e974e14ee68b3aa12b3b20307c7a1e0e449af9eb050821acbf275128fb7743ecfd8b0369dc0da904324a0e9e1bbc2491f7e07d0b4f042d3b6ae3d43e32058388caadfe99319416d3a5a96b9aae8323fed301bebb36ce34242c93f092d768051eb21e8e608208917d8191af828aaba9afd20ed2f269d453bed7cbd1676f3e88efb7ac0c671efd13769e77c7704d799a3ad89efeca213e4, 0x137c53720e988fde43cd2f311718960ce85299d869c37553b1bb0ca55e0a0ace7ea20df46045557b77b5b80d94d3da1c99ccd61477b362d8e9fe32a547f43a9acea70bd7084c608e697b46029c3a964141b24de070c9b5953aade42a7e4dcd2d157c0c619039da506d0df1452806c8dc3c8f1b1d5c67cafacd3e622012b8c091d1891a4ecab04acfb9758c46106db28f660c7dc305e65d0394bf4566cf0e6effdf248a8239692eae33a49c68e65a427ffec156a37444314263856017cfade2ae3940dbaef1cbd1f5f35b7873ed32012ccec128b46688d12d2a874b6d8613de9eca6242bda0fd34f10595a12d6c646c7651beb3d95526f20d5ad758fcaaf6920c73b4d0cca5194256a49b107b6f9b9dca7ebd0bea930745231f72676a386b7899438d0d694b87b85c63729ae4aa121da2a9d7ad40ff9416e71c8f2c8a08e8785d336659c84cc1b13e1346394a6e6c445a88e52ac16d2a8004a55f292d2dec2307c02a144661518fc6287c183f9c7d6d579707663a0d74028d50b140409cc0fb0043c91b19e7cd3d11bddd15f2668269ed57fea89fe60ab8ec451fbcf73cbe32d1e69f90311cd0cd217c2793b750fa5c499c1ff0aa5ef08dd1d321952e4c8a030e675c98783dffe1bc3e8d4e54a6e5d26db4bba21c8a4466068fcedd4e5ba11c8aab850b3eb6de2610f5c580b1f3b011e4, 0x4135251ca00efc08f5df4d57281d09f8a7430f9e30651d317efdd52f6dd495f1055241b5c83e1d8e2097a90ae2ab820d4839159f20c734a674369d8db0b6c5b8e17dc9ba9c3636396b526d1db192a9946286e2b61a65e881e4596602520a1a465838250082e49393d6d15914f21346e7bd80f4328edb7d6f65f0041dd01de6b56f4764ed909d40c5d07f35ca67b45ee028dba592c9504ae278a9abcffc79954cc9e3655d3787d864d8dc1814085fcaa30216262e46eaebf49a7dd92d9988b69346788fdd88caba3924649616b4082c1f0812f5bb8bffacc743e2b7c9c83e2eb5bb97753221edc6982436770205fd54013aca96df3bfee7ca3f6c3d61265b70f709b97c8ba68e543e989eee91751f234c737758ea9b0b85fa889498536e0cc2ab26987e94aec892c23ad84c0fd0514724f7e3c4abb18afc5468e48fb29ced3048d3ec25c6162ec9b177548d35c2bb6d4ef3979b59361b82c8734ca4813340d1a354da5efe491fef9d49f6b755fbc131daf7c293d178ea93c7374b8a8bebde008f6e2f734779148be6ce445cc5f6589a8040f0ff1200c84387b818860a11c7ab4acaacd1042a3d9020cba147e274315d9569ca5cf05826b4d3e6e3756ccd3619c8554162b855e6ae0b02436b006a2a975f82c0349c737e5533f8d71773cacf80abb372cae0c1f146994a1b18b261a0721e5504efbe8a014237619c6be2e4967cb8417e3d0640a49cf28a9ac11980986902598023fc654843fd064b631344ed41dad1a76557ece82d18ab06756c6bcc8c502e5d340c871b503834ec82052260790b3f8f2629a4f66757e2342e5d14d15ccce2bd3d0cc45e9b364f13ce4545f6449d7f33456cddd068d90e00c33de56a963ed5df7d8f4c5b21571e6a888a9b9b8d92375ec030f449130405b59cd7fcd0e7501e2752b1430918cecf141c6db29af060be0c882c02e78d4870ff67f1529cfecc4c9b5d907a0447d077f904def88f1300a4a8324dd69f0a8d00f70915fde8e1e92d806e8fbf66cd6eeb660039a2774fa73a545859230e4e260f846dba46a4be0d0f676d410629a6b916b6e89280c003ef5b3320495e9b6bd90f745f4c3b1325cef350d6d055bd43205c0ca50e9cab4f293bde16eeda344abcca1c007b0ead8971d0a56675c1a06532258225e78c575baa51c4d8e7275b8a150fbc64267e046d3b5db0b838f8c9d47e162e84281b82a74601b937faa45c815f8f45fc27193aafae9868c4c36dd827119993dffeb5ce3836b8754489ee64d4f1c186317e27ff193b519a9647662f589801a1e23e83cb677d4d5f1b1724be984d8dcc078d4b2a44d25dbc0609a8a57a7829c8270962a2995319a0dc8f3d49aa9f7525edc87804f6eca34f0f6080862e5bae2f7e673be852eb52d51ad18415d97ee0a1a84a381088605b631d5ebca9e64176b19e01fdcac464fd454b2911f5568867525a35d00251e4f590c83ad511c3e67f71cba7a997173a4cb78815b864e4154c1795ddac7cd0534069680b63a7344d5334e7210eed83018cf7fa6a846a0bf8d76b84c94344564adfdfc97dbdfeda2f979102397c801e0f05a035551d53715e1663f99bb3651b538046a27fc30df28a8d66bf2684d07b3bd29df967825f93e3b8a33119b280078cbea14632b5dfbdd10dcd686cf0488a414d9b5c42f34be6c301fce01d458b07f02329666b4ce0807d14f162bef4b917f1b3630fa4c454fb45fbc73c625e7c7a325ae77e1e23952f8400e0466af7ff09ff5092c50179dc0ba5550a753e830248d0c88a0d88a2c73e5b85a9a5c15dd469ac4694855d28af6d83a395ac59e397f91f994bcd7fe776283d0d94caac8a6aa3e47ce7e23dd6da856016a32d8a4bdde0ef0708c924e89d848ca47d95cb6d6e17fc3d7133a5a8a6677805c96f7fa11afc053f084a9f0d9b303cc86c259be380bc5e2bdd68c181821d0f2b775e33da72933d39c1ff793579fca2b68dcbdc655fdab608e6810b7b505feed8bc1536de27de68af634d9e6677e0dc806b180578ad7d6032635e591fdb68a3d4ed4a42332a6d91ef1b46594522b513eeba1d75632978f29bb24dae1c9f268395006c0b79fa7c9cf1e24cad400272e5898cc1e39eeeeb44d042e7e423f95fb3231609d68bac99db4cd515545ade6e713822084baeceaee44b928080d0e2d5538381e98202e16b10b040f34bd87c3e0aa3b71597dbd4f69b2a81c22c96f64b30f7014debe16d20dc04f1eb62351f7d61dabbd3b5db3bd5d89f72132d0ddf3a37bc289d66de24b01edc4a37ec3bf2865d85d7f777e2524854a9d01d2dd01681c6a9cefcbf2be60784ba94dad270a03dc2, 0xd8509871bf548ba6cde671db4a56667df8c9ea17c2f8d4227a78c2dddb18d82bf2b384f3f7adc4aaa373139c1500b859ee4fa979091102d741e734d54049377c899ad167dc694b684be8f5f194ead39a9e2d880a4ead86a5ce27a68821e27ccc485424588b36ee408e77961831fb3fc5d335fa64be4b74578d3f10192a2771294b03abc9f72f141f4c501edd8f95aff171e6ea81e16d5e10c90a41975f1171775d5823c92920085fcf09551429430d8e60786c179d680ca01436c6b2a8e8e68adbf10fcfbafa208292669a9256a965bc5979d2434ef0e76bf8948a4900ee6c6d3eafd51f953db949132906420cfcaca097a2ddcb28f320eccf01616e7b38b2924d270c3af54c2f8349ffe7573f001d71912d090317f88d15a4707becd75f20b698af1876146dd5b5037ae4b9b98e59d61a866f3bc6f67b0a456d2b483046f5a35188995bc1b08bfff1ef309ecde51158ecc1f6f56cb298f4f79dc6f8281a9baa76512f4b16b151b7d4549d17ace66d912d7abbd66c09780ece3971a13f2d850228edb6f695d67caab0ddc3cac1373774e5e7340b00ea4, 0x241c6c4b490b62e04b7093bae654d84d915ab26195bb488bd56b70188f8a75e1dfad1a07228160a168f801b2219e7b0ca9ccc8cf354dc14f6c46176ebe6c048de905f7ca2082dd6888ce176101b9c282beffdcea0cfcbf9266e3b073ce242744bec436ba8d77b1b087f76914c406460abf73c7b7ec8e13f149817c03547eb956410daed4c0c5d4830bf434e7df5187f9cc87daf3b9d17c3aea1baec1d9f98e32e18bea198cd1a9b216077fddbc7108352d42cae12d1e2d87e7af35c0b083fb7515aab26c1a6c143fb309fe14a8e82d29b89bd8fa3492e6db9281bd2488122623e0623ccbd908a2f4d2bc6a9dc9a58c3d1f921c93700f83b57e3957641ca90e6b2809ba11e09e4dcb77c4afe39b281a3e2e01c94f78447170c92bf5f801a49518c2a55196366390ba94640dddf0145cd5c9ea1a607bfa6b41f5cbb78efe549d11627b2be6c260877d3c11e74a0587611f794ed20cb71392ae47d3f68476c505f14efa4f6b200e05, 0x151518e00489d6685975f303e2bfeedc6f4679df41c34bea5527cd9a9ccad0207fdfd19bb2583a40e67ba223c930db1c357d7c4eb9c0bfe7314dcef0a34eaead801ccbf71b55e1b05559836443f9dcc7664f5c93fce695bbbaa07d0889cda966f38fc6474fc7374d7b4a1ac37d0927e1c4d418725730592645bf7cb8eab4996acf55586d7be8b6737095c7ddbad58af4dcf8f6ee22bf0f0be43122e800706, 0x4f2096791837ce3eb7ea1007acad9ea46f151daad816378f0aa44756e2e4cb8e8afc9c43d4e5e552fb76827211256b44e433b5cee0f3247ac38f5f4ed7a8be4744c3692f4ca8566c216c130929366003c5, 0x37895bf5775370c5e89024b55dae8a428c2d71a2f6a674dca8298d7f3fecbd1b4da8fe4335af617e5ccb0a0b6fa549a52f0cdaa8cb55aa17e4a723c7e38c7b20544812df978f4b22df0c2db39514a68fff4c0bc9ae7196a65299824633f7e5ef60c1ce1f1a18e1b2e60af831b9aecb46b56fe96a220998cf9e92d4c5ce9c39a9357104bcdb37cb6b56b5b5b1801c64984867284e7022dd6d720f9c72f7626d920b4679cf852dcbb9ea46a918d23038a0a5e291d6e27c3198069e31b7ea860cf4367d5c5103764d1cc9e9e6736723481357e7ab273db874c942505c5a21be34cf09ba9c29c80b45c12143572aef2938fad2b4c381dffed8510a84, 0x1e82798ccae174fde0f37cae0b329f31a3a566c32f4fc0a04b7dcef918177915053ffb666875731b8e6a0201a9, 0x612e49e17ab1ac5a0e3ca6fccc380255411642c67ed6105f8eea46d580c9a53893ed4cfbf20f53d5f8e9c8b00224, 0xc5b134232bfe38bf2d5a92cb97f7f0de58d45ae2128e39770fb24402ac1dae20a694a36d47fb0c12877f07e6469e0ce173947dea933514a2446f513c857a026aa489364a3f4a74493dad4436b77061ab1975742cecee7c0b942bf554d9b1167dc4cd67e32a5eaff819cb45006da87301689a3848bfcf047c2c9dcbb87af1f2f36eac9a81088768503767a402fd2e2634a0183fea9231352b822c62fc4b0faf6e990205c7, 0x272f9f3cc4f5887bfb32e48dadf42ac3ebe9021f67b58455dd636cf7c72dc5de4a6201a4, 0x22331f163ca70aad1043dc3a015da217750aea212e064b5c3c48b776ec71ba3693e7854b9ef862a6fb99641d5f1ed87342c3b0ed3afbb21612acbcd4bca525bf776fe901d064e68e5c187c4a79c353215c63db651e21ab066469a57e1be2a7177a0b8712eeac2a762a0aa5c22857bd0060a02b8e732d934630bf3b777c5b599851134a7363a2a86dbcc69cd435cb9f2ad223ba9655d232cb1520506d823ebbd26b2f3385f6f2237a7bcc6821427e189e85b8319915441e274598d2921695dd732ba3ff22e5d3bc5ebd2e75f094ecb7430bfa1fee92fc8984f5f95413e3a5e138d77d8d007de713fc2494d72d39d9cb99190ab0213f96cd3c4f8df0c7a7b16f21c8de92032c43cff1377bac318e5262eab1c420f1280df9e7013a0cf9b34bcc8f1f1e0edbe5a02d540c3db8ec2fefe3051a1f949cddef621903c810182f77e37ac6ef1b2ed738a8897cc6d57c682201e64c7edcff448e831073907485eea418e26e6010655290c782ef656fd80d2f210b6f26615638ecbdd5e34ed1a64effccf031fd3bd143147f6f032681f7f949fcf6a84489ceefef4dffe15e7136fce5ec712a0e16c2af701ec86d7e0e48a173b71712ffb422d06a1a6ae3b52014f3fefbcd94f95b9838d33bcec69322573ed4ef07137535ee5bbc0c5e6f2549d19553e488d1f082b0fdb65fced1439484669b785119082a19ecce654caa157c159655892aec9a3c8370859a93bd02fd7c28eb3c822bf4ca2784412e49bee85a91728fae380d8fc4d3978e8e2739fc683f92a5057cfff84ea8a96f9b57ae30846b7874ea5c1b11d258be83b959858e3502d4201bef5e9273025ea80fc30335e056ed7557ef8ce2ba1bb2ac15119b71ebff4bbb9369105b3de80f9af114bccdbc7fb45195c83c8d8e750e6e35743cbc39aa0bad92419aeeb05fcba827600ef536c3ea1e0a82366d96fc02ed1aa8fbae8ad4a17379e99242d6d38989c2cc8795e912ac6c8d1a282c863079836c75656fb0b8d8d693b957bb941186d217e66e25b1a31d19d3a6a96057e261e68c6712b679bf2b82286eaeca25d4af8d83e86ea7156187a740a420464f49c33714ebde323491f02a1e2b2f5f6aaa83438b1367696af07c46c81b3be6a7649b02a1401b44, 0x5d28baf0c3fe7f174d55d1ba636eee7b57a366dfc9ea81d8eeacf0623a38e8acdb0730abf952242e2d5d71e8c3bfd4ae2fde7b54d01870479c08ce6f787ec102f8df1df799bda4c41d037447e8c6fd6f8e02f54ca738b9addddd970586a0007d626d9a0287dbfa5f8393129940f8ac9649cc2903efdde6b2aeb6b34f51dbf1a939f9c37013831e39fffa5072588b6ca7bb6e6718933c7cd15a3ab6bb8d51a4c6e11dd9f820586, 0x1f7950a175b38f4db327aa25e60d24635b03f941f13964384aa34ca333e67ec998e127ec7f4fcd64b4b9f9422a63b345a20b72041ba2bb21cfb1aa90c8f492ef0392cbc57330e23bedcf6f3d7720d86b31b911942c169fa6e86783ce24fdf3aa72c8fd890e8e65c2b4928e70d94b2aa148dea337e0f029c73b8501db8375a18ce4049552b17649e3d17c8341882d8fe68f11dbbfbc383f2f5a8f176ea8f7371f4b008aff575f2005a61b91a645273357b4947294a12a969f33149897116390b4d329559919c0d1c83c50a87482cfc78d415717e43e3b481c2996b5cb4232f611911a2239f0de3625293a5c76dcc8869934f086aa7cd4d8d6f4ad93be83523f11f4d19b5431c1e633b236c44957022298451ecc69b4879b2a15e8b97ac80152098f5a255c871102d895997ca0cbcd0809acc95e7b98e7cbb8a0ee2fc2c434a122c2f47c734fca9d69824da5c183e9413653d93e49203518af0cc8e2eed463b65a10c94f7e4deac9ee58f5fdb01a9ca2a35fc8706d03d820de9b61774a805f562f88056b016a1e9ac93a93329fb16e4ecaa591e3b87067cf2002380a79ee7af350043718220ff78beeaa4c4d18a518c72eb2f67d2b02155a3e69a75da6a6227d4ed3a6f3ec4bc950f0508a5d7c6d7356cd3fade4c8bca255fbec46ad8e0f2e082424a24fb78014fdeb4247e3bd85e17ac2688173bc6e21b501eb011e4, 0x14b3083698f7f7d4ba6d541ef947d3524ef8979deee1e45173dd477ae58c14f93a886d63e959b23a05fd5886b06b557ef0fe924a02ed859bb2fcac036e32502c75ac5d2e817345b7f010248, 0x1848f4ab89cbeb2866731c16f9469b5baf0548bdc03881483fb61103902a917a10165, 0x1a4d5b826d2b217a94c4eeecbb37e0aa02b79146c8fd96601d49f87e94aa6fb8da20a86fdc8ec81205b18c39bc5dcb1769875d615ad9fde24190ec15401b03f90476e0f355469276f3d14a4f3130cad62448a6dc3493fe4308e8c574cee0aa5918b7743354964c2fbe0b9a16655fac53e96e849834d819fb05580568125a362da7ffc76933349592795e6a91d4bca620822a6db80cd0b000606, 0x5db5fadb60f28aaa3dc6c5d26e04e8be2f71376a22cf9dd00c4d04084baaba489802ae95c92cfed245860adbf7d3e18ebfeeb2876f859287f4c22936a808a62817ff92e7f89aa4f7629fb7e35a77de1d86b96bebee706356801cf0be548ff139a8b68f9ffbb33821026f3dd1ec266e6dc75fb9afc332314dc8248593749cc718b95b6965c86054dc0a4c3809369c7c2290560c0058d980976fca3a096716a14886cba588875e85911555e7ed5e234800686, 0x1e353662827149942011668fc7d76ee8ba99d684211170c0f712b27507a21ecec0c74ca551a20c9edb8f54070e6c0101c9, 0x17212958be051fcc726e0bca369aab5ee6ac0e7cba9c0a847efdfa33a0af64df715b299249383f92fd3fd4fc789bfb982322ccf955eaa24d4871e39d992103ee7d68977d45e537dd8f85883cf16afe9d42ad3e253c7ea1e4fc95d98f5b24a00da51606f2d77321fbc192becca41b9296f063502b72547634009c62dd2122d8d6b6e4e2654ddc57e65cc260281406d16701c51f85ff11186e4f597561e4181128d2245f6dd5f1df3abd4995601ced01630bc7fc8d5a57392e2b69688b96d5fbdadf031c1817a277312dac7dfc299b151bd20e2517c8d8db653bf81685c858e7918c0bbf9ee6f6389c41b5564401e73dbf1fa2061df913ef962da9c4de0be13bc7a839993b662404d18082b7a49cbb485d81991bced8330e4f4e990fbe54123f1ce542c20082f05994d6452243d182574028a5eabf438f6190a451068ca0390bc1107f8c71c9719254fb1b4c9c05b0f50a8ae7dfe70cf698e694ab9d4f71f8b0380a00fff446af4f403d34275ea179620c47820d111e166677ceb43466077e91f485ef531aa13783c3bd7dd29827d74aac2075079ea1b4b9461489d33231b2423077eba446a7a7b137a4f889471c1aa897a0ebcb4d638ac7e22b3e044fb7ac4f7aad36aa7c3b2d013f0f091202735c71f746241c0da31d5ca73fc9b41be2ec0788b051a9ea65b4cb5abd80bc2c61938cfea350466476445c539f35284c4fc4af8a5b41382bc3413e6786e021d9dcb2fbb7a7386133c1b6ed8ca4631f8dbb6dfa0f61f6d8da199a8c6fd4699acda3745b7e1af1b073d5a9fdd42e281ab07c109b673e1616dbab8b58e0c0f7a71017bc47a908813deb70204c278d3fb279eb0d755ab8869e8107e6ca13c05771a4e111cace731711f6fc68367280e739bdf1efb33b8f77a428b2d4e1632f226c00537f90e427cfd7d580b3bdad956e771dbb5b0e05c19261deedd127d648e766bbbee7971066a772c789d3733978d16100c701032b803ef61b77647b7369e52e1ec04303a778b18179edd8b286d0d4d71bc4eeed8d984413427f462bd3d11ff1ae3248013e95d8dbf38116f595b16eb72fe7be221dd44ae9a947a53a5d38383191fc86b38a37145004845f3d10a52e93c4ef341319c00ac1fc9c1abe61777354982171d62484e0e3d067fd101f1ccd45ddc025adff40ab86a04d0f0d13bccf3026396ea0f168bf7db0581e47fb0f5e591393714501e6b4697cd7dd4cb8ae6f2838a2081a20bbd7b2e3a5d84ea1c13ff505db5d7678474d31d0fdedd61a4547c53ed2bc5aed11bf24d8d659abfc2cc36b0aa51dbcd39ffd3864eb704bd3f694f6a29bf0215ae849fe110cfc3627ce4b233ad2d68fae1ec97e73a8323f2ce09ca236ccabd0164c9afc524ab6cd1b21c0620d8c0de242223e06c741874d0620af2371a0d68ff89916714d1aee976b4d7e61f470346ea583179bc2a82, 0x2fc865fa836df91c664872c36347cd3c84ae7cec66e7a92f08e11d2051601b2545f730ec128d60637a49833ecb566d2c6d665cc7d63a42e382d6454a7bc163dd335ddc518a3953539e1a99a963efed99761afffd2939f0a3b4237d8bb8783d15a92ba1865efdca10345, 0x13d048c00295167952251193e02114baef40d63e80d541d4f22c5ca7776108d736c89a5b2cf4b982217c88f3924787f9e78f2074e800227, 0xdfbcd256c81127701356fe27ec0836b80933c405b4b8680b13c6685fdc212222b792f90abe148d24b00f451481103f4cb7a977847e3ae653f95366ad04266524bf71babe54b254ef3b10b53189fa5810307, 0x1eabaf43dcd6e35313d2fc642c40b050d2c99976c6eabea171eb369167a66d51d750fd0e427789cf725ac4eede3a110d6577abde6df36215409fadc22fb9ee3756d3212af725c39e34a6384b6c2dc0946e7c7075a2f52e88e4a19b0f9efc1a91c3aaab8d8c7489fe400a3e0c0fd8dce513a4e27fc288cd943f7930a0a6037ea67cc18ca0267605006552b421cbaa6d93f6785c577f5d9da0a128b276b6f0e3ecc5a6679d0fd66b9dcff273360ec02b5aa617dc8d6f1cbfb0e5264f6c878b15b3779ebd4b7813616b859e04afc52c9c5d40ef105c7eb95388310b3023cd3f4773e7708278fa74a6c028dffe989f89d147348ef21a1882e02167502a2b6e5b87fc8e3790efd3f500a868b81a22e5a35c75b8335e00b05, 0x3b5abf3efb4a7d76b71b78547ac57ee56efffcd0189360154781fea910e84db4246bf592626b4690ca220efa77afe6521f567de74c510be7176c9c7423710da1318c39088bb11476fe96db8d40ab2db1f7d131398bc8641c36499c2fc27e8bf473504bde0774bf9d1e864d218701ebbb7269b7ab0e4465adb58778b86a6d738a2826969644b069e6ecc68505885b20a5ff27fdff07aa9e62cc0d30eca3e84b51392a38a7d5303014e2946566d7360b40b667e917ca697a075f3c5fe58775ce4de11d327e8ec317a5a82296ea3394bc8b65ba0ffeb0a40a82ee52d35d07df61f193cd04be36067efde149400a45, 0x17f2110e16c8302a466f487c5f1bff6d0c7b731869e483ec1a797f33fb790dd4fb1dd1a739927e7435cb128f88aa02d72bca7001f3d328d37481df78462882aeaf16c01df4d68df6d503efc10cc70d4b4d4ac8ee4caf90975e8479596ea03225ade37b1711e95798fde7f2c554e86f6c405dac4afccc00506, 0x693d19aea6d3c17e06687c5c81d59934d75e6d22209c6edf60dc1d170237270e3d316f123db3b537759f2b4018e44f010227, 0x21207d85ed3b2140a7ca6f310fc286b04e5a2a63767cc131aa7c5014f19e20d1b7edba943a37d5ca3045f06777d32c82c8537895cdd363c73d141543ea9bdbeb349bd4ff494ce32cb204fea29a23ce319f9f339b01d83b66207726aa071d74eff715168d6f1c526ea25e7083b02134fea308ff953b81329053aa12bf8950e9489465f664a80a782caf77384a404f9074d1c589c89037e06e679231b6b98a2fa4906f6887fe7549c72428fc20990bf370a65a0b0c762881eb9a8a8ed240098027e926f802e05706820dac82fef0fff9524aa31abf30b0b4b3be70546115c2ad6339755f07efe3d98c52f5ed6d13de1d371475ef53056e8edf8f2ed35fa9d5c0c0b1b9447de3d1f0cb1c8c4ea190178f17b6652f668aa567184e11e20d5b22a363fb81d104f706f00f24f1d2665846bd85baff6c5949b09194f0f86c9d2999e7d464bd5ae2986416aa4cc0d549ac5941ec732b12be1e87cf180dfe4c4269cd413dbf13351bba836cdbf7990ebcd3bf9fa51297b4b2954efe335268e02f914af4686ff1bcb0aa22965dc2cf9760546ee638b1602aa624c7de27127e2e3e16416a689d4462da31b2f5369ea26378b63486168cf73d2528b3baf6177d72364928a10b365dc2ee74facd4a0636623a2434508a9709c71f06de0d2255934a864ad5a41bb634dfb36724cbf0c87d68762bc8acc71b7d874f551a1e8d4c2311a3082ab9c18e2b76860859e0457c5290232a1a9dfff030269d0418bea63779bde817c83aa68b052e52c05ebd71952d5cc6a6f5a831ee5da6ba38d5cf8f216bb46e8b6bb7178c061a83e91ce357ce0324b015736383baa2d7503bcf224fe091dde9fe9dc852a00bfe95802db665d31aa8470d5e580a0b40f88ec1c2feb7ad8c9b920143df309d0ddec3a043a2ff446f3aa9e6262c7b82a430ae8dcb3255c2e5bfa19d3f53a0aab38601c1bcaddbddceb0ece289036145e606c6d1d6abd182afdf16c3285b968cb30b20e9a412043322ad783917b5075e8f8260882dbaa2d67e2d6440d79701e0e2c1902e34b754c80aea8c931875d7b13d7a4051b931fee5720e8e9e68fb42dbb22f141ad3c9c3f3ee8b24c7352e545591fd062ee36dae34cb3d474596b8ff0faf4e65ba9d0d02d3d68ba449b502143, 0x39d331898e405c993c554ee40d0c8f1a498468f11c9ed3e62b002e41813b3f907820185, 0xc8f8f6c709e18f258ec171f9902854f7bc17c5f95750e96e89cd67a00145, 0x1f3fbc6c12954c28cf70401e6352d645d89a5a70d9f276bb95c84af4952fcb89c0f9281cbd8f7849c7a9ebfe88626760879e0355417f52f7c4bff02f6e5589273a922baa0d5d67fbcb491d08ad4784969cb14de165c14bd027b449c2e975cd82ded285676ef5624a31d1ecd0da24849b120575924557678307e8800f0f4d023a7f283f17faea0869859a3337240e61c230ef6244f2184bfe5b86ba1dc4ceaf1fe7cfcee9dcdb151dacfa62252f76ce0fde53ed642db322eaa68f22486832d9ea034f8f42f420805, 0x270570f44ce38cd11583eb175b26bb6324c6a27cd7e8add6d350bbaf1447d245c10146, 0x23699436eccd59d253c92fcac26d3b28a674dc114fbbab4926a14e5f9ce5d2bf0875b894a03e548db634dcf5e760201a9, 0x36f16a71baea93721a1798c121da4af0867fe3287c031fdd00b939b4ef7e66339dced04a49b37794618efc1efc11ad88939b7768508a755270c31748cc0c584ad1f11b567e172d17957f5df31d4f5bb435c139d3a65ed1e3b278f0bebea6096d1c62920146f198e5ea670ec26f700cfa5d078fe549233216e2c9e7e8f18f89901a345eae99a363eae1c024690c8e781bacb372bf1b49ca62feeaac14872877c6622247d1a01f8989064006e5, 0x163951a231095ee6bb0865067ea66ce418e2e563fd8e043020b1a3e9fcba10c20165, 0x3eab902bc723a425efbff66be37db31e372fa3cdbfa932b96eba20e1e6245c589eff25e31240ab900f0101c6, 0x3f24ba6c864dadbe1a9d6f352268b2dd1ac7f1988c7a24e8f5135f2734a044fc2f715e3591554028ceddc59ff2cf3157751d5020208, 0x2100a53603aa20a8bd727d4fc8b3976414d64ff0121ea82caf2526fd5aec7f682a4a83071e59d039fc9156f41840b2b5c5cbec269b72cba2ae06a8b66d4320d4e59d251a0660102a7, 0x17b1b584fcd76f550065c828c9b8ec214ed31dac73542cfca881402d6a5e7bdc34759fd46dffc15c84405301f11a42978bca800246, 0x1b9daa798f694bbe398e0c847e6c9176f62012654271530f7e91026e2e2f64219839597ca7922817c9a68f3fe7ef61a071e4393064bcf0402509d63b55174604ae92e8413be011859677661ff6c54bac2b6d6b4056317dbc289c7c3e9b1d5c75e5717046c30406, 0x374e807f5ed5c17ca9ddf8ac389bc29be9c3b3315f322c2b937193a6a1f62351a887f262379b75125427222e317833231841fe30414bdc080450da675855c4e11368da0d893e9ec7b7f384719a1b1ae1c25572f85e5142c26ae8ce8a278a792039d119f020465, 0xb5d8edd618da28c5f289a1581a898dd6d530c56e56f095482fdb234610145, 0x16ebd3ac9952a016ef0849dd30d78abf21d00f91104a8209e8107af8da12e1cbeb5dfab11da6404f479fa3fbeffaa88a78397c793936c85a2aa1b54002a4, 0x138fc54b421b098a93363427f6e11a15986de7ce9a91658a0a9e4e2199f02a33dcf72155ddec3c96f92e4cdabf88880613070811049eadab09137dc50f6a552890f5c531631ff975f5270d1809bb430c8b49dab94633c973e940919f7ae7fcbca3ab06d1226c344013013d3f25a843102932b75a6869cf0199331bf31b93b8f4e94540db94f9b7f62a7668021c558f77af516cdd5f119d378b9f79041a052162212ed4f20398bced08599abbe848aa04c0edc1711aedf1470e5715996d9ec750372e74330c02bda3b3e61c430701543e1361ab0ee7044e8f57e5141ea772573e00fd593143fbd564a991ea58200353bd25b26917a1e8df8bb9d7549e01cab5520083cb672c13983e4748e8cc0b8385a6e61aa32be5c16421ee3373de51e7e171117a3cc29a8a9c1f9b02fafb1844713ab82b71c82b992efca72864d541a854d67eae286d323b854d99dd360eee9832f692db6520c8a5d9062e16ec43bf25f1f2ab788c92e6cf2c320655704a4aea37efdbdb5cdd75bfca4f23cdd107970b0d1eb19156cae5048a92b268a24526de94cc10d344f84f6fa84e84286de8ff1ee44992d32d846db0b019bf4f4a50097728adf237afd630f45fab0c0adfc3b2f2519ec113b8788b48656d5b4cf9d7205f05e0053a2e2af82d7b8a98d0553da1561d58c63113321d65bbb9c8dfda32cb704d40d8c801e80e56b2eee66f6330f3659b7fdd8f69a354c4a58d2795f72bc2301090945ee48319b46a88a999c254f878ef07eeff445df2016e4, 0x189907f015c34fbece9e28e820a013847720e5f28ace481948fb482880d253c1ffa37e0ca250ef21fb75cc5726ac08740870199c96277f7a938b154f5db214102c6, 0x263771cec8a26a57e3f77f4d4d0c9f6e56208419d11af1a0bed6c2a912325637668214cdc00480190918eca27d7fea600da5236f329f70e91941476e6ceac9206393839c4fcd8aef54207a6acf99c3bd15308e0e3da20594d096ffd02b684c103e6, 0x1cc06c471fa6cea88c970e023c7eaa66b5de0e423313c56d1c2338a05a3878faa363047786d62af0c6aed3ae953b611e9ee983b60614fcfc642b9cae2b6c9765b0c88c552f8d88d395cfd9867653acdbe855e934556d81ae648854d60322873e506228fc396e10dec11af222b4140902b4f6209dc09e4223b61552999137e1e36659dd32a13371802fe51f878eb9f530dfda355c21d45a5c4c1eae5de0d234f0364ffc02cf8aeb97776ab2a6991e0352972c1378a5d8b11a55184fa760938ac2ac40841e8b829f20f00176ecd8125d3123662dd3247c5035c07cd245c3ab1ef241137bde761d9557b3dc25bbb9a91502e57f66d3519e6bb395b8df8adeabec708f1a820b574d571dfda4e76d33c569362422924f0ef6dac43427a7e9d26bc63454eaeebbdbc3f8454dc74308fe1243d615b7f74662536064ca531205b4ad53e1a93bbf8d941195ea6c256979613c330bfa679697ec0a13c752df80ce66decdb8b42a8b70e211c61a491cdec2ac9a4b719ba466efaba43d306abcae73eb4ffc00ce5, 0x6d60365695bbd8b881a828493e84de3eb1ff7202d2d00e563ef88d7c636d6ce37f6ec65368af1c5acc616b718a202817d9476ca52a900e0751696d62764902bfd2448e78d0202e7, 0x2fd512b3badd7d0b3f2ea038a43ffaccf1da3898b42226f96415a6277549ce89fa1e0d5ebf4aece70d2bc97199873a646695283b102318814fb3f471abd58ed89ae86f78226a4f454863d730d9263cef3cfa0a959de00327268085a23671a719f7d78c7e22dc8aa859bc7b91d3039d3b470cb90b0bdf615917d666524d675b35aedf49f6330b0c4421676ee97a1368e62c205e6, 0x54f17caa95a514dbbc95c959840efcf26de83069477200082879050fe488bb33d22d67ebd96fd02ec81a0ae796665f4866615daf968298d793e70f52e5609cdeca1c6cf4e5a95648e717bbeee7f8543a104a64078ff35305ab5dab96977bd6c024fbc75d6396976036d56332ee0bbb3f03431cec42dcce8a9a15b11d9e0c60861937ba9c8fe4c005a5, 0x1106da3e4a1669eed5af2429897c1403fc173e8519b796dbddf9b93ef97c45f9ffd76a72105567f106b240fda9137585ac74a381bdbf8b0b728e3b243b3931154ba1eae7c8f6f03ff8e3400e53f16ca28e569675b82729d502205258f8dd53de9634e1b33f9daf40121de2a81010467, 0x12ba61d2fbfd9e2fe28fdee8c97f198a224cfa27e889cb70de1d35578dc52720aef1e57dd95bda486246787cd8bea2fd9d1b094c7000228, 0x52da3a54e4cfa6d4f837fb5aebc477c2cb125a6d484228858b66df671f8472271451847b60064cd48d4b7d93f6fc99681ec3cad721bfc8836cc9baa0d7526955beb346a6bd40959d484e8e255c1da9187b01718c896c171a318801aab0ce82b9b8541e0cc30bfa9215df993b162255432b3fe22b686b727f2b921b6fd3d41102528ae304b24e7131d62740a0820626, 0x165da0a53ddb019283fbf8f0896bb225cefb787b37f7b9b1c4aa53903741c1c1e6cc2c84fe72a0f8df239f1649b510fa9e38e32225a8ed40fb3fc11cdb136e4bc6811725eeb46804bccca1cbdc1044adb5f9508d20bfa1e3cd7aa346f6ae24e3978185075c1e5a20916ed500d3559dce468e6cdf6c633c029e13e297744a5ce7c6cb5c3a8e2626b3d93d1a1b93c3851091815eeefa0ee7c0a3fe8ad7ec02ac00dfc9fb02f3e0986253a015e7d32824b1413d82efd4442342d62735cc90de400726, 0x242e2f761883ee2814a104b221903d55f80d58eb6293419125fda67cd52e076b68c1e7801ec9b5e15e19f0ffe4443526a4d2d900b5943f3142a0b943bca6c99d1b7010ec9dd9fc84ed4f444cf6033bc5a7ef5005166ae6f2e5c2122448cafa1c97ddc1c442c7fca8249e7a8f0b0c2be7c91c5f0c68fc1b3a2853f3111c45e8404339471f41f37dd216341c6e4ef66cd45f82334007ac9867fef6f5ad36f2984d4b7c005e6, 0x255736ca4d06d40c849082d511a00de98530086ca931d4cb5646c193d375ba9d353bbb0c5403ec25e4dc5f6d6771e3f70e020fca10244, 0x7a13ee19fa5bcd7d5a74dee6360ce0de459a8ccf89ed00953478c07a793462a22b06a10e9be75ebf1d501a55da07eeb25371d321347b28ae67df005d563a0b8a501f4f34268e93946559cb859aec6c0841843a1cfb814bf08c70ab160c608c98572fee212e386515865c71edb0ccaec8f830d67484755fd7c548b84a413efa41ffab3fc52a7fcd07c4d02c616784e998290dab60ebe2b48380b3a02cf6673e914268317cd835ddc23406c7cf623b2a5e3fef3135d434445e50fe5726547a4bfc9a09a8ae6cf351c032af72a0d0eac84ae2ce2fbce6f575f4802631dd6384ceed878871f659f1991878a4364b6fedd64be60de00dc4a461113f646292cdcfdfbd704a90d099f78001507147a5ae4cf491fe09f4541bc1f7e7cf88e29fff1abbb6fc251ddd4a59d4bc5ec7f9d7b904c301f0e960db8ebebd4b4b9e3a0f5c94264909ffe89341abfbabf914e4be92228603edad8d7082b05342a3b3c3ad9c97baa5e067b5b780680a519bd23f66522b4d0a7009d5b3a4c2b3509c279de769903226b05cf5946bef20938a03089e99a80359941b30b957a078801d652744bbb9c60014b91765ba6003a05d4f9d7a6fdef68742e687a6c7c3b2a57ac2777bb208571453697c0a7d4d9f33a56bf3863b0628e81d21be8500db3a670957e51b9a8c46f70027b4914277c77191a1e0f4c61c719756f0c0331c6bf9657568ec7ab8372c0009e77860732cf56a1725ff099d5f8c887be487b02da6c721ccc73b7f446bbc17daed5d13d999f1065e498b56c5c768c6d4a9b3046711715c86862fcabf983880d7985480b2673fb1153d8d1e374d45a7c42ae20e6e5bb2dd04f3698173498bb410b3b3d5800b0c0ca2c8cbec2d659de2755c1c1ab162b27c105d6abdb2b608ffc9f8e00d4da5b63450ef3f95c36c01f49c9fe8e752f27b106fe722826c81346acc538e7cc850894ef5e7fc5d1c8008d68b473119996222b3b1e4923db8abcc1134e3c10bc743cf23a9c90b77e327f0107a1e69533052bb57afe875babc4af53e863e955a5916015cbd0e9660369cb1eb847550d23232942afa9bc6ed359d8cb884e5081bd5e5297b7a89ba1cfd32deeb305c7d9668ccc31a0551204140be4b67e864df34e5e396679da76da19d70906b191b1c9c7954c260219252aceaf5058984774ffd48d9080c93259bb10f42a06f90caa2eb88ccde76318e2f31961ca5280e49660c36b6e4d4f2cc127e94a22a8c78ed8a96911c9597f0a4bd38f9e1ca0a900c829e6d6b9290690a4cbc192ffe521ad1efedf63c32c6a96a20f213b9f04ca4c23cc2844435881d2affbd97ebbcfa16fdbeb2267ddd90a9ef9811c47562000c2b9ffd5bdcdac9c4292d73ba2fa7a1be136123faaffe0a37b3c8948bc4703fbde79b661dd5bfd0c88571b43ebff076d3b3427d07fedab54f9e010bc0716ef9d9197b8ce2736c4b4421a9ca8b8ddef09e034b340b768efa84a089d00deec15fbf31dbd40f3424386e9e9bb9fc84c7987759081116fe28a1c3ac732db9875622d47083f799982df9e9d072b20a382c0b81256dbc6ae47221c881ab4c1a9807d183b3691821b97356b71b284f958e6d29a14b04f4b8f5ffbd0d2069eff4636f8fee5a78795d10e74224b3bf267638ddcbd5f06d782f2e5b3a2ce978327add647b22be5a5b166942076960b8e027b3cf7e54e303f0eedff7b373ac1985cbfd1dd7843589b2c2817b0b9d2941d746201c86e9c5dad333f103c204c1c16d5e5769e8d41762ac49ebe60aef5f422b83b2d62102d3151a483c3b9b9ddfdba1428bff752e2635e53bf64e6e1530f75b771cafbb5035b2bde25532baf3d3a6d4660e63a2dd02241a6e46e5b9430e2, 0x6f882a476147beacf4db85cb79bee12862dffab726d7dd7541005bec51c14655040bbe7f5342c526519dc00001c7, 0x2b8ff65e7016b3fb1ff5fd1e1fbae5a79cc52dfafa85058666e61d3fecbe759e58f95e5c1eeaea19d47554ac0a26631ddfbd4ccead2018b1cb79800aaff3b8102a7, 0x11ce07ab185781ca9f3d24073234c67a26a5ca153f1bd81fa05e3fa6334857da3c09b38a45148fb2ce66e7ba59e00c09ed46646094ac2ec4eb505664a3d46de10bf85c5206f3b7ffc1c2b7d89cb385c7e4463cd515f50f9722563a323367c62a6331025c6f2d8423762606d899d6c1196a5e0f48fc8c92fc39742dd0db955a9077ee69807e6c0d3a9e5c052000586, 0x10d799244d0120a798ebb37f3d4f145ebfbf29981ef8d1597efa94a565b1a84a8b0e369767a89350ed3ab09ff18010208, 0x786c64d901f90ee5b3d60a59102a047e816f2eec11de831495e6f6860db528e529fa1e799b48a90101e5, 0x8357b20a1d86d2ffe8752cb72b9250eadff99375c404a8100e7, 0x2b5baef7671e4e5389ec533f9b34a8dd76c7103954fdaf4151bbd1d43c6185dc64401461b9fddcff9c9ad6f62ee47fae99f8be8e99c6e64fb48fa9484da20115b59715f85afe54fc678ccd050762e4a0368df742fe63f195ee75760829ebd645ba77e3cc35c6addb6825f115eb466c1e64c453f62cd86bc4a8b2e04ba92f6eb312566a34960a5da09a6a5709344b1cf044d2d983a95daa751feea97ece0fdc8d6fe4b76410905344d1f912de7619c036208fb7a0ce83cf1b1eb1af6842edd81c35da898c6c0bb1c27b8f814abf6657ca299a17172b72d50ee95532e5b158fd4af037e9e5c1099edff63c5a10cc90f8f03ee186d465a1ef7cb84bc1b6047a7182f011e9deafd55b4cdcb9fa006be7acd3c392b0dee6d2a1133eb96ee017b41ec263420bc5, 0x599626d3ca02d927db1fb5901b9a08479eca4c87ddcd2caa0c512b9dd725b5ab010167, 0x36f79c937613a913441ada8c3b9b01f649f034bc4589f278b46349b7083baa1d8c3bb3ad7a4e267eaa8201a7, 0x5c40794de539c3ebdc368efd1f2ca0a45121ace6cfdcf07a622784bfa439b9870f6189d2b1a9eb499885b0563801c235b4f326fe0733e725235270f906f1bfef92f46e17a0a21e7c78ec1855c09528669dcb05cd34424727a207d29f8a5da94410879398e4c8dc99c067be2bdb06246938cccdeec01ad6b479c50f705a5c76935d5f99b521999a57469597c9d32fc86fe62e9985184878b08e59fafce8c5d083e42bafc48f543e2b88698ee41ac052d94dc4311d8db13060d0437660b9c89c3f268acac5b53eef82a2fcabb4e915cb5f53a49c3eff97e6ba2fd1ebe5a603d2108fd4296ccc1aad56cda588e9829d67aa3d15606f730655050e8b3101147ca8129bd423ef2bab785a38a5d5be4c0e33c122180767da208673c098fd8d0b286423302ef8c403d4fbd3940760bc4c5dceeef71cbbc2248f0115292c42148c86a0ec9b2e07348a5dd46528e8ce39b465ccd4505dbe9d5f60ee117cf445a43e9b21a0b377eafbc47231936018d552596a6cd704ebc57aef234ccadc7a13d579aba6b3c47f8ef048e327fec0ec4e1d4df4563b12a5220ed1a55e88096d3b2df37755f7935a1f75b92a9cbcff9787be96d9624a0be51fc2313e48076ff81bdfe942e9fc2affc678db0b2a85a12a48411375394e71ffd02f75c508d93bc5741f5cf5e7a67beddc4785fcfed19ec9d4234af387abbd156d8ab0f14dd93e6ce4d8a474e5266c51670d40e563ac1687ad4cfe439b713cee88639c37742dd67703b301c83a54d01584, 0x1c1c46b65dbc6e816caf929f13ce5d490d5b3e5c189477fb59ac5e9d60628014f99bd2aaa35407acd47762623b429eceb42d6262658137229235260875964b2a775728f36c68ffc4c8f6d44683bdfe50114b2728a2cc4449d909c8cb60f1f21ed4ea839ea9d661161ed4edb1ddd2bb7068ca19ec0ff3c415944371f759a0bd98d2b572fff77963e74c85eb5c6d9034553451443839ff34b37a6746f6b34f6015e864b43a80581604777c9b11e1f9eb26b7f70aed306250357bbc5bb992d24284deddc2b82459df548f4453ed97e00f4486e4c551737d82683293a572eafceb4b17197be587faa1f698c76bf51ccf774633d1bf741c72d72c450d39f24f0ee0e98be3d55ac71b54081db66d06a50d331d19860cf9c94cd9463e2990466f79dd89ba9fcf160f1d373dd54772de447b7a2e8759854e82e994dab21c7334f1b633fbbde870ad14d824d0318570c628ce177c16837ba454be80f42be6139d6771a28c7dbfe35892d05549e967e022584c3328f354d97914f734e10e05, 0x10b06e50c38c2fa6e8394e9c938b41b6f16f3e7012b0200e6, 0x11fb4556ec39e3f252f54abc0cc7e2ac2e17f4d9679a053c62857b387e2664bb477d31ed2df3dc4537af4d60364624b9d5bf0eb95053fbca3c96725f9b0be50e78abd8ff3d1e4e031c703ef69cee9d0eca1bcd01d2eed928dd1b95cf96773f71b0d8a8aed9032ea8b78f444e35373dde4010367, 0x1df106be44fb86d239cae67b9fb1aa24d0a0d9f25432780e8941bfd617651e60cf96b45387f5968dd436478cf3b0b0c752af13d364e30ba1b308b7020248, 0x793b5da81f2fc95fbb8e4edb02478d8927fbf4a744b18a0c31fa47c524e4e6df1ed20d421d9d61cec2e144c61eeb035ddfc0946ce2e697f5906e81ef47de6959b73b707b1c7619d232021ddd528664fb826047d0947e6df05d05da272654074f71712fba799fa6728d762f32bf6617ffec8547a72e6db8a8398054707a856d4ef1c32a69bcaecc24dc28d25217d7d4b37a986db12a16e72905cc51421f07d89307b1f26a50a7dfd01640d37f843f09813b2ee1a695ba6739fc8b52a2c6661f05233676eef226fd8f813b0f5598948c5deb9016d13dfb9737a7964b227efc030c60e7e95fdd976d14b1f40684d03c15b21203479d0c5dc78451c45c053c2ee8be9bb758efb2c5c34067715d216c33fac15258ac07e9beca7a21e9641f47689ad61ef60c763e7b25c3120861bc8944e82e3b94d6152986a1a22dff7ddf8c8f168c427924a6a86fa3788339eb8a8d7c4f2fb0876440375159eddb7c353d70b7378fb96e495b8212e7603488411aadfa0e6f87d23dd0266a0283c1d59df6c4fdf9b2cfc49f99200f44, 0x5dfb8f8641254d397eddc8af94160c91a94630bb5f8038351a3f26820127, 0x67a292f94957c7cd072d2b9eb8edf089ae7406c4a10b08fac8bb292f2ff057bf54938a934ed1e36389b41511175a34153f1f3d9d6020247, 0x2292bef2a14dbb7bf08a33d0f83d4126fd6eea7e4e987f08393c6bb38dfade75ef3cb2c5254020187, 0x1684454d45c97283d4ebf8ea09ff77e14e1ef58bbbbe61315f23edd23810146, 0x8d0f456da881c11e9d14f1cc5cd65ed6248aa0e6ad13b954a592db2020c3a516cab27238157e52d6c12138c2df4a3b46614907a52da68c8dc82110dd76398d2a5c67538a97236e43ccff412036375293095c806c01fe7013b31b6ec14349430326, 0x1c47c424b17bcb7bb7978b4e651a3e882672fb332796ef17e77c08896704efd1fbe659a11ab3e7c8a6bcfc27a8e0f084e2e90eb697eae47efe360aef158ed9ddde9bf881ba3a253dabfe49a01797e486b63158c94512e68bce82927a43d489b45bb927c29fecbf3a6145dc0e6ae3abb880eb3479a8b8c38190a6e66f720dab1e92af0459c9c40bd175c73e52304949f0262295296a8601988137097cec27241a783ad678cd99e76abd38f7146718c078d00ebb6e6741145280c652ae0b4d130835110c5dcafcd94ee627a767b85553b6030af6ef9315a83ff8c5f2054e5c9602d5b423130aae427045f5945bab3b62155be3782b652b31a514b60d1b4e1a9a0c6995ab7e608c4802d3600303c64765fb06618a156e43b973dbf099a42f269bb60b2f7f2d2d1a5ef46fd2c9bcbc0a144794fc455001f798c92686e970e6e6613c127045650e5c66619620c45]

theorem t14 (a c : ℕ) (h : segR Tb 14 6 L14 g14 a c = true) : Rng (NoCfg 14 6) L14 a (a + c) :=
  segR_sound (by norm_num) (by norm_num) h

def N7 : ℕ := 0x18421f008c21f578021f087e21ea8715e057815e07703d80

noncomputable def e7 : GS := (readG Tb N7 14 (nth g14 7)).1

def K7 : List ℕ := [16128, 15888, 15872, 15744, 14872]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem all_checked : Cov 14 L14 ∧
    (∀ M ∈ L14, NoCfg 14 6 M) :=
  ⟨cov_step (by norm_num) (by decide +kernel : L13.length = 224) ((s13 0 30 (by decide +kernel)).trans
    ((s13 30 24 (by decide +kernel)).trans
    ((s13 54 27 (by decide +kernel)).trans
    ((s13 81 29 (by decide +kernel)).trans
    ((s13 110 43 (by decide +kernel)).trans
    ((s13 153 47 (by decide +kernel)).trans
    ((s13 200 24 (by decide +kernel)))))))))
    (cov_step (by norm_num) (by decide +kernel : L12.length = 106) ((s12 0 25 (by decide +kernel)).trans
    ((s12 25 36 (by decide +kernel)).trans
    ((s12 61 45 (by decide +kernel)))))
    (cov_step (by norm_num) (by decide +kernel : L11.length = 46) ((s11 0 46 (by decide +kernel)))
    (cov_step (by norm_num) (by decide +kernel : L10.length = 25) ((s10 0 25 (by decide +kernel)))
    (cov_step (by norm_num) (by decide +kernel : L9.length = 14) ((s9 0 14 (by decide +kernel)))
    (cov_step (by norm_num) (by decide +kernel : L8.length = 9) ((s8 0 9 (by decide +kernel)))
    (cov_step (by norm_num) (by decide +kernel : L7.length = 6) ((s7 0 6 (by decide +kernel)))
    (cov_step (by norm_num) (by decide +kernel : L6.length = 4) ((s6 0 4 (by decide +kernel)))
    (cov_step (by norm_num) (by decide +kernel : L5.length = 3) ((s5 0 3 (by decide +kernel)))
    (cov_step (by norm_num) (by decide +kernel : L4.length = 2) ((s4 0 2 (by decide +kernel)))
    (cov_step (by norm_num) (by decide +kernel : L3.length = 1) ((s3 0 1 (by decide +kernel)))
    (cov_step (by norm_num) (by decide +kernel : L2.length = 1) ((s2 0 1 (by decide +kernel)))
    (cov_step (by norm_num) (by decide +kernel : L1.length = 1) ((s1 0 1 (by decide +kernel)))
    (cov_one))))))))))))),
  Rng.mem ((t14 0 3 (by decide +kernel)).trans
    ((t14 3 4 (by decide +kernel)).trans
    ((rng_one (by decide +kernel : L14.getD 7 0 = N7) (chain_done (chain_step (by norm_num) (by norm_num) (ex := K7.take 0) (ks := (K7.drop 0).take 1)
    (by decide +kernel : seg 14 6 N7 e7 11 (K7.take 0) ((K7.drop 0).take 1) true 0x31bc2fa9c5102058d941340e21b319d1e36e72c849b53342132d21dae609075575e054c7b7ac65417df8e34790db48be82b152aa25ee308a63a1f = true) (chain_step (by norm_num) (by norm_num) (ex := K7.take 1) (ks := (K7.drop 1).take 1)
    (by decide +kernel : seg 14 6 N7 e7 11 (K7.take 1) ((K7.drop 1).take 1) true 0xa722c51da9807c313285826ee29d7644d6146998a461b48e913f56a0fb4293c2054a0423a93bdf4587821a6bb085af8061c = true) (chain_step (by norm_num) (by norm_num) (ex := K7.take 2) (ks := (K7.drop 2).take 3)
    (by decide +kernel : seg 14 6 N7 e7 11 (K7.take 2) ((K7.drop 2).take 3) true 0x3f7a376a635eab662c06046f24eda3550d390face56b4c946bdeff92c31584bbccd2b7fc7e5e2a7873bda66591ff506f6e12a0463bbe1c566c3aab9dffc7a4abc1f58b6623813d04091f2970c783e5d91c95a6cb74d04a942231588624e233d36ef94474d8730a98617a875a84f7f5071cbe3d3089c44b9f8 = true) (chain_last (by norm_num) (by norm_num) (ex := K7.take 5)
    (by decide +kernel : seg 14 6 N7 e7 11 (K7.take 5) [] false 0x18fba4977df486fbb9300d9a777cb348dd855ca01b8fd50d1ea7a80b3bbfa580fa8f939bd32532cecb7a184 = true)))))) : Rng (NoCfg 14 6) L14 7 8).trans
    ((t14 8 6 (by decide +kernel)).trans
    ((t14 14 3 (by decide +kernel)).trans
    ((t14 17 1 (by decide +kernel)).trans
    ((t14 18 1 (by decide +kernel)).trans
    ((t14 19 2 (by decide +kernel)).trans
    ((t14 21 3 (by decide +kernel)).trans
    ((t14 24 8 (by decide +kernel)).trans
    ((t14 32 1 (by decide +kernel)).trans
    ((t14 33 1 (by decide +kernel)).trans
    ((t14 34 1 (by decide +kernel)).trans
    ((t14 35 1 (by decide +kernel)).trans
    ((t14 36 3 (by decide +kernel)).trans
    ((t14 39 1 (by decide +kernel)).trans
    ((t14 40 1 (by decide +kernel)).trans
    ((t14 41 1 (by decide +kernel)).trans
    ((t14 42 2 (by decide +kernel)).trans
    ((t14 44 6 (by decide +kernel)).trans
    ((t14 50 1 (by decide +kernel)).trans
    ((t14 51 1 (by decide +kernel)).trans
    ((t14 52 2 (by decide +kernel)).trans
    ((t14 54 1 (by decide +kernel)).trans
    ((t14 55 1 (by decide +kernel)).trans
    ((t14 56 4 (by decide +kernel)).trans
    ((t14 60 4 (by decide +kernel)).trans
    ((t14 64 9 (by decide +kernel)).trans
    ((t14 73 3 (by decide +kernel)).trans
    ((t14 76 3 (by decide +kernel)).trans
    ((t14 79 5 (by decide +kernel)).trans
    ((t14 84 1 (by decide +kernel)).trans
    ((t14 85 4 (by decide +kernel)).trans
    ((t14 89 4 (by decide +kernel)).trans
    ((t14 93 4 (by decide +kernel)).trans
    ((t14 97 1 (by decide +kernel)).trans
    ((t14 98 7 (by decide +kernel)).trans
    ((t14 105 4 (by decide +kernel)).trans
    ((t14 109 8 (by decide +kernel)).trans
    ((t14 117 6 (by decide +kernel)).trans
    ((t14 123 2 (by decide +kernel)).trans
    ((t14 125 1 (by decide +kernel)).trans
    ((t14 126 1 (by decide +kernel)).trans
    ((t14 127 7 (by decide +kernel)).trans
    ((t14 134 1 (by decide +kernel)).trans
    ((t14 135 1 (by decide +kernel)).trans
    ((t14 136 8 (by decide +kernel)).trans
    ((t14 144 9 (by decide +kernel)).trans
    ((t14 153 10 (by decide +kernel)).trans
    ((t14 163 13 (by decide +kernel)).trans
    ((t14 176 11 (by decide +kernel)).trans
    ((t14 187 1 (by decide +kernel)).trans
    ((t14 188 2 (by decide +kernel)).trans
    ((t14 190 7 (by decide +kernel)).trans
    ((t14 197 4 (by decide +kernel)).trans
    ((t14 201 2 (by decide +kernel)).trans
    ((t14 203 7 (by decide +kernel)).trans
    ((t14 210 6 (by decide +kernel)).trans
    ((t14 216 20 (by decide +kernel)).trans
    ((t14 236 9 (by decide +kernel)).trans
    ((t14 245 7 (by decide +kernel)).trans
    ((t14 252 3 (by decide +kernel)).trans
    ((t14 255 2 (by decide +kernel)).trans
    ((t14 257 1 (by decide +kernel)).trans
    ((t14 258 5 (by decide +kernel)).trans
    ((t14 263 8 (by decide +kernel)).trans
    ((t14 271 12 (by decide +kernel)).trans
    ((t14 283 10 (by decide +kernel)).trans
    ((t14 293 1 (by decide +kernel)).trans
    ((t14 294 1 (by decide +kernel)).trans
    ((t14 295 9 (by decide +kernel)).trans
    ((t14 304 8 (by decide +kernel)).trans
    ((t14 312 6 (by decide +kernel)).trans
    ((t14 318 17 (by decide +kernel)).trans
    ((t14 335 12 (by decide +kernel)).trans
    ((t14 347 9 (by decide +kernel)).trans
    ((t14 356 13 (by decide +kernel)).trans
    ((t14 369 2 (by decide +kernel)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)⟩

end OpenTarget

open OpenTarget in
theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H3_R1_H3_R1.H1 := by
  intro C hC hm h7 ha h6
  by_contra ho
  obtain ⟨c14, g14⟩ := all_checked
  obtain ⟨v, -, hv⟩ := Finset.exists_min_image Finset.univ (fun v => C.degree v) ⟨0, Finset.mem_univ _⟩
  replace hv : ∀ w, C.degree v ≤ C.degree w := fun w => hv w (Finset.mem_univ _)
  have hc := nonN_card C v
  have h5 := parity h7 hv
  have h : C.degree v = 6 := h5.antisymm (h6 v)
  obtain ⟨M, hM, f, hf⟩ := fit_of (show (nonN C v).card = 14 by omega) (goal_of hC ha ho c14 subset_rfl (by omega))
  exact ho (occ_of_noCfg hC hm h7 ha hv h (g14 M hM) hf)
