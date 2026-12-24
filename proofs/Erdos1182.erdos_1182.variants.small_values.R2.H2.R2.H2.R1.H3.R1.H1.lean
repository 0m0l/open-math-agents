import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H2_R1_H3_R1
import Mathlib

-- Credit: adapts the kernel-checked OpenTarget maximal triangle-free extension and search engine
-- from R1.H2.R1.H1.R1.H4.R1.H2.R2.H1.R1.H2 in lefttosolve2/open-math-agents (Apache-2.0;
-- Upstream NOTICE: Copyright 2026 Guillaume Baud and the Left to Solve contributors)
-- to order-10 templates on 19 vertices with independently generated order-10 certificates.


open SimpleGraph
open scoped Classical

namespace OpenTargetLeaf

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

def TR0 : List ℕ := [54, 13, 139, 54, 9, 73, 32, 4, 512, 256]
def TR1 : List ℕ := [54, 141, 75, 54, 9, 73, 36, 2, 0, 0]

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

noncomputable def root {α : Type} (TR : List ℕ) (m d G : ℕ) (gs : GS) (x : ℕ) (bad : α)
    (K : List ℕ → List ℕ → List Tw → Fs → ℕ → ℕ → α) : α :=
  nfN (pats TR 10) fun P => nfN (vsets m) fun vs => nfN (sizes m) fun sz =>
  force (Nat.lor 18446744073709551615 (Nat.shiftLeft (szUnion sz (d - 1) 7) 64)) fun sz =>
  nfN (rowsOf G m) fun g => Bool.rec bad (Bool.rec bad (twins g m m [] fun tw =>
    facts P 10 true g m gs.1 0 [] fun kl ts =>
    nfN (pats R8 8) fun P8 => facts P8 8 true g m gs.2 kl ts fun kl ts => toWs ts [] fun ws =>
    bundle ws (Nat.mul ones8 1048577) 0 [] [] fun fs =>
    force (closed g m m sz) fun c => force (clos tw kl) fun kl' => force (minus c kl') fun c' =>
    force (Bool.rec c' (Nat.land c' (nth vs x)) (Nat.ble (Nat.succ x) m)) fun td => K g vs tw fs td c')
    (Bool.rec true (Nat.ble (Nat.succ (dB g m x [])) d) (Nat.ble (Nat.succ x) m))) (symB g m)

noncomputable def seg (TR : List ℕ) (m d G : ℕ) (gs : GS) (x : ℕ) (ex ks : List ℕ) (z : Bool)
    (D : ℕ) : Bool :=
  root TR m d G gs x false fun g vs tw fs td c => skip tw ex td c fun td c =>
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
    (ih O A u e t) (tb sk r)) 10

noncomputable def fixd {α : Type} (B n : ℕ) (K : ℕ → ℕ → α) : ℕ → ℕ → ℕ → ℕ → α :=
  Nat.rec (fun _ _ sk e => K sk e) (fun _ ih T p sk e => cut T 16 fun r T => force (Nat.succ p) fun p' =>
    Bool.rec (force (Nat.lor sk (Nat.pow 2 r)) fun sk => force (Nat.add e (Nat.mul p (Nat.pow B r))) fun e =>
      ih T p' sk e) (ih T p' sk e) (Nat.beq r 15)) n

noncomputable def readE {α : Type} (Tb : Tab) (P P' : List ℕ) (G m full ty mk dg t : ℕ)
    (K : ℕ → EN → ℕ → α) : α :=
  force (Nat.land (Nat.shiftRight Tb.2.1 (Nat.mul 36 ty)) 68719476735) fun T => cut T 4 fun kd T =>
  cut T 64 fun row T => cut T 16 fun q T => force (Nat.add (Nat.succ m) q) fun B =>
  fixd B (Nat.succ q) (fun sk e => roles G m B full mk sk (Bool.rec P P' (tb kd 0)) (fun e t =>
      force (Nat.add e (Nat.mul dg (Nat.pow B (Nat.land (Nat.shiftRight 0x798a (Nat.mul 4 kd)) 15)))) fun e =>
      K kd (q, e) t) (Nat.shiftRight Tb.1 (Nat.mul 40 row)) 0 0 e t)
    T m (Nat.land (Nat.shiftRight 0x380200300000 (Nat.mul 12 kd)) 4095) 0

noncomputable def readZ {α : Type} (k : ℕ) (K : ℕ → ℕ → α) : ℕ → ℕ → α :=
  Nat.rec K (fun _ ih z N => cut N k fun d N => force (Nat.add z d) fun z =>
    Bool.rec (K z N) (ih z N) (Nat.beq (Nat.succ d) k)) 500

noncomputable def readS {α : Type} (Tb : Tab) (raw : Bool) (z N : ℕ) (K : ℕ → ℕ → ℕ → ℕ → α) : α :=
  Bool.rec
    (cut (Nat.land (Nat.shiftRight Tb.2.2.2.2 (Nat.mul 24 z)) 16777215) 512 fun ty x => cut x 512 fun i dg =>
      force (Nat.land (Nat.shiftRight Tb.2.2.1 (Nat.mul 12 i)) 4095) fun mk => K ty mk dg N)
    (cut z Tb.2.2.2.1 fun i ty => force (Nat.land (Nat.shiftRight Tb.2.2.1 (Nat.mul 12 i)) 4095) fun mk =>
      force (Nat.land (Nat.shiftRight Tb.2.1 (Nat.add (Nat.mul 36 ty) 8)) 15) fun q =>
      Bool.rec (cut N 64 fun d N =>
        Bool.rec (K ty mk d N) (cut N 16777216 fun d N => K ty mk d N) (Nat.beq d 63)) (K ty mk 0 N) (Nat.ble q 1)) raw

noncomputable def readL {α : Type} (Tb : Tab) (P P' : List ℕ) (G m full : ℕ) (raw : Bool) (k n : ℕ)
    (K : ℕ → List EN → List EN → α) : ℕ → ℕ → List EN → List EN → α :=
  Nat.rec (fun _ N a b => K N a b) (fun _ ih z N a b => readZ k (fun z N => readS Tb raw z N fun ty mk dg N =>
    readE Tb P P' G m full ty mk dg N fun kd x N =>
    Bool.rec (ih z N (x :: a) b) (ih z N a (x :: b)) (tb kd 0)) z N) n

noncomputable def readG (P P' : List ℕ) (Tb : Tab) (G m N : ℕ) : GS × ℕ :=
  force (Nat.sub (Nat.pow 2 m) 1) fun full =>
  cut N 16 fun k N => cut N 4096 fun n N => readL Tb P P' G m full false (Nat.pow 2 k) n
    (fun N a b => cut N 16 fun k N => cut N 4096 fun n N => readL Tb P P' G m full true (Nat.pow 2 k) n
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

noncomputable def cone (G : SimpleGraph (Fin 19)) (m : ℕ) (f : ℕ → Fin 19) (u : Fin 19) : ℕ :=
  mk (fun i => G.Adj u (f i)) m

lemma testBit_cone {G : SimpleGraph (Fin 19)} {m : ℕ} {f : ℕ → Fin 19} {u : Fin 19} {i : ℕ} :
    (cone G m f u).testBit i = true ↔ i < m ∧ G.Adj u (f i) := testBit_mk _ _ _

lemma cone_lt (G : SimpleGraph (Fin 19)) (m : ℕ) (f : ℕ → Fin 19) (u : Fin 19) :
    cone G m f u < 2 ^ m := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [← Bool.not_eq_true, testBit_cone]
  omega

structure Base (G : SimpleGraph (Fin 19)) (m : ℕ) (g : List ℕ) (f : ℕ → Fin 19) : Prop where
  inj : ∀ i < m, ∀ j < m, f i = f j → i = j
  nadj : ∀ i < m, ∀ j < m, i ≠ j → (nth g i).testBit j = false → ¬ G.Adj (f i) (f j)

def Tri (G : SimpleGraph (Fin 19)) : Prop := ∀ x y z, G.Adj x y → G.Adj x z → ¬ G.Adj y z

lemma place {G : SimpleGraph (Fin 19)} (tri : Tri G) {R : List ℕ} {n : ℕ} {vf : Bool} {g : List ℕ}
    {m q : ℕ} {ps : List ℕ} {t : List Slot} (hsym : ∀ i j, NA R n i j → NA R n j i)
    (E : EOK R n vf g m q ps t) {f : ℕ → Fin 19} (hf : Base G m g f) {v : Fin 19}
    (us : List (Fin 19)) (hl : us.length = q) (hnd : us.Nodup)
    (hv : vf = true → (∀ i < m, f i ≠ v ∧ ¬ G.Adj v (f i)) ∧ ∀ u ∈ us, u ≠ v)
    (huf : ∀ u ∈ us, ∀ i < m, u ≠ f i) (hind : ∀ u ∈ us, ∀ w ∈ us, ¬ G.Adj u w)
    (hb : ∀ s < q, Bad m (t.getD s (0, 0, 0)).1 (t.getD s (0, 0, 0)).2.1 (cone G m f (us.getD s v))) :
    ∃ h : ℕ → Fin 19, (∀ i < n, ∀ j < n, h i = h j → i = j) ∧ (∀ i j, NA R n i j → ¬ G.Adj (h i) (h j)) ∧
      ∀ i < n, (∃ p < m, h i = f p) ∨ h i ∈ us ∨ vf = true := by
  let pos : ℕ → Fin 19 := fun p => if p < m then f p else if p = m then v else us.getD (p - m - 1) v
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

def Fact (m : ℕ) (κ : Fin 19 → ℕ) : Finset (Fin 19) → List Slot → Prop
  | _, [] => False
  | R, s :: r => ∀ u ∈ R, Bad m s.1 s.2.1 (κ u) → Fact m κ (R.erase u) r

lemma Fact.perm {m : ℕ} {κ : Fin 19 → ℕ} {t t' : List Slot} (p : t.Perm t') :
    ∀ {R : Finset (Fin 19)}, Fact m κ R t → Fact m κ R t' := by
  induction p with
  | nil => exact fun h => h
  | cons s _ ih => exact fun h u hu hb => ih (h u hu hb)
  | swap a b l =>
    intro R h u hu hb w hw hb'
    have := h w (Finset.mem_of_mem_erase hw) hb' u
      (Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hw).symm, hu⟩) hb
    rwa [Finset.erase_right_comm]
  | trans _ _ ih1 ih2 => exact fun h => ih2 (ih1 h)

lemma fact_of {m : ℕ} {κ : Fin 19 → ℕ} (t : List Slot) : ∀ (R : Finset (Fin 19)),
    (∀ us : List (Fin 19), us.Nodup → (∀ u ∈ us, u ∈ R) →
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

lemma forall₂_getD {m : ℕ} {κ : Fin 19 → ℕ} {v : Fin 19} {us : List (Fin 19)} {t : List Slot}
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

def FactW (κ : Fin 19 → ℕ) : Finset (Fin 19) → List WS → Prop
  | _, [] => False
  | R, s :: r => ∀ u ∈ R, Mem s.2 (κ u) → FactW κ (R.erase u) r

lemma FactW.perm {κ : Fin 19 → ℕ} {t t' : List WS} (p : t.Perm t') :
    ∀ {R : Finset (Fin 19)}, FactW κ R t → FactW κ R t' := by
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

lemma cv_fact {m : ℕ} {κ : Fin 19 → ℕ} {t : List Slot} : ∀ {R : Finset (Fin 19)},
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

structure Ctx (TR : List ℕ) (G : SimpleGraph (Fin 19)) (v : Fin 19) (d : ℕ) : Prop where
  tri : Tri G
  mtf : ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z
  max : ∀ x, G.degree x ≤ 7
  min : ∀ x, d ≤ G.degree x
  noemb : ¬ ∃ h : ℕ → Fin 19, (∀ i < 10, ∀ j < 10, h i = h j → i = j) ∧
    ∀ i j, NA TR 10 i j → ¬ G.Adj (h i) (h j)
  noind : ¬ ∃ h : ℕ → Fin 19, (∀ i < 8, ∀ j < 8, h i = h j → i = j) ∧
    ∀ i j, NA R8 8 i j → ¬ G.Adj (h i) (h j)

structure Cfg (G : SimpleGraph (Fin 19)) (v : Fin 19) (m : ℕ) (g : List ℕ) (f : ℕ → Fin 19) : Prop
    extends Base G m g f where
  ne : ∀ i < m, f i ≠ v
  nv : ∀ i < m, ¬ G.Adj v (f i)
  surj : ∀ x, x ≠ v → ¬ G.Adj v x → ∃ i < m, f i = x

structure Sel (G : SimpleGraph (Fin 19)) (v : Fin 19) (m : ℕ) (g : List ℕ) (f : ℕ → Fin 19)
    (us : List (Fin 19)) (C : List ℕ) : Prop where
  cfg : Cfg G v m g f
  nodup : us.Nodup
  adj : ∀ u ∈ us, G.Adj v u
  cones : us.map (cone G m f) = C

section
variable {G : SimpleGraph (Fin 19)} {v : Fin 19} {m : ℕ} {g : List ℕ}

noncomputable def rest (G : SimpleGraph (Fin 19)) (v : Fin 19) (us : List (Fin 19)) : Finset (Fin 19) :=
  G.neighborFinset v \ us.toFinset

lemma mem_rest {us : List (Fin 19)} {u : Fin 19} : u ∈ rest G v us ↔ G.Adj v u ∧ u ∉ us := by
  simp [rest]

lemma rest_cons {us : List (Fin 19)} {u : Fin 19} : rest G v (u :: us) = (rest G v us).erase u := by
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

def Below (G : SimpleGraph (Fin 19)) (v : Fin 19) (m : ℕ) (g : List ℕ) (U C : List ℕ) : Prop :=
  ∀ f us, Sel G v m g f us C → ∃ us', Sel G v m g f us' U ∧ rest G v us ⊆ rest G v us'

lemma KO.below {U C : List ℕ} {K : ℕ} (h : KO G v m g U K) (hb : Below G v m g U C) : KO G v m g C K := by
  intro f us hs u hu
  obtain ⟨us', h1, h2⟩ := hb f us hs
  exact h f us' h1 u (h2 hu)

lemma sel_perm {f : ℕ → Fin 19} {us : List (Fin 19)} {C C' : List ℕ} (h : Sel G v m g f us C)
    (p : C.Perm C') : ∃ us', Sel G v m g f us' C' ∧ rest G v us' = rest G v us := by
  have key : ∀ {C C' : List ℕ}, C.Perm C' → ∀ us : List (Fin 19), us.map (cone G m f) = C →
      ∃ us' : List (Fin 19), us'.Perm us ∧ us'.map (cone G m f) = C' := by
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

lemma sel_cons {C : List ℕ} {S : ℕ} {f : ℕ → Fin 19} {us : List (Fin 19)}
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

def StepOK (G : SimpleGraph (Fin 19)) (v : Fin 19) (m : ℕ) (g : List ℕ) (C : List ℕ) (F : Stp Bool) : Prop :=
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

lemma Sel.swap {f : ℕ → Fin 19} {us : List (Fin 19)} {C : List ℕ} (hs : Sel G v m g f us C)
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

lemma deg_le (tri : Tri G) {f : ℕ → Fin 19} {us : List (Fin 19)} {C : List ℕ} (hs : Sel G v m g f us C)
    {x : ℕ} (hx : x < m) : G.degree (f x) ≤
      dB g m x C + ((rest G v us).filter fun u => (cone G m f u).testBit x = true).card := by
  let A : Finset (Fin 19) := ((Finset.range m).filter fun i =>
    tb (minus (nth g x) (aU x C 0)) i = true).image f
  let B : Finset (Fin 19) := us.toFinset.filter fun u => (cone G m f u).testBit x = true
  let D : Finset (Fin 19) := (rest G v us).filter fun u => (cone G m f u).testBit x = true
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

lemma Cl.imp {k : ℕ} {C : List ℕ} {S c : ℕ} (h : Cl G v m g k (S :: C) c) {f : ℕ → Fin 19}
    {us : List (Fin 19)} (hs : Sel G v m g f us C) (hc : (rest G v us).card = k + 1)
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

def SymTR (TR : List ℕ) : Prop := TR.length = 10 ∧ ∀ i j, NA TR 10 i j → NA TR 10 j i

lemma symTR_TR0 : SymTR TR0 := by
  refine ⟨rfl, ?_⟩
  have key : ∀ i < 10, ∀ j < 10, (TR0.getD i 0).testBit j = (TR0.getD j 0).testBit i := by decide
  rintro i j ⟨h1, h2, h3, h4⟩
  exact ⟨h2, h1, h3.symm, by rw [← key i h1 j h2]; exact h4⟩

lemma symTR_TR1 : SymTR TR1 := by
  refine ⟨rfl, ?_⟩
  have key : ∀ i < 10, ∀ j < 10, (TR1.getD i 0).testBit j = (TR1.getD j 0).testBit i := by decide
  rintro i j ⟨h1, h2, h3, h4⟩
  exact ⟨h2, h1, h3.symm, by rw [← key i h1 j h2]; exact h4⟩

lemma na8 : ∀ i j, NA R8 8 i j → NA R8 8 j i := by
  have key : ∀ i < 8, R8.getD i 0 = 0 := by decide
  rintro i j ⟨h1, h2, h3, h4⟩
  exact ⟨h2, h1, h3.symm, by rw [key j h2, Nat.zero_testBit]⟩

section
variable {TR : List ℕ} {G : SimpleGraph (Fin 19)} {v : Fin 19} {m : ℕ} {g : List ℕ} {d : ℕ}

def No (G : SimpleGraph (Fin 19)) (R : List ℕ) (r : ℕ) : Prop := R.length = r ∧
  (∀ i j, NA R r i j → NA R r j i) ∧ ¬ ∃ h : ℕ → Fin 19, (∀ i < r, ∀ j < r, h i = h j → i = j) ∧
    ∀ i j, NA R r i j → ¬ G.Adj (h i) (h j)

lemma eok_fact (hG : Ctx TR G v d) {R : List ℕ} {r : ℕ} (hR : No G R r) {q : ℕ} {ps : List ℕ} {t : List Slot} (E : EOK R r true g m q ps t) :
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

lemma facts_sound (hG : Ctx TR G v d) {R : List ℕ} {r : ℕ} (hR : No G R r) (hm : m < 20) (es : List EN) :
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

lemma cone_card (hG : Ctx TR G v d) {f : ℕ → Fin 19} (hf : Cfg G v m g f) {u : Fin 19} (hu : G.Adj v u) :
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

lemma cone_start (hG : Ctx TR G v d) {f : ℕ → Fin 19} (hf : Cfg G v m g f) {u : Fin 19} (hu : G.Adj v u) :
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

lemma root_sound (hTR : SymTR TR) (hG : Ctx TR G v d) (hdeg : G.degree v = d) (hd : 0 < d) (hm : m < 20) {G0 x : ℕ}
    {gs : GS} {K : List ℕ → List ℕ → List Tw → Fs → ℕ → ℕ → Bool}
    (h : root TR m d G0 gs x false K = true) : ∃ vs tw fs td c, K (rowsOf G0 m) vs tw fs td c = true ∧
      Sym m (rowsOf G0 m) ∧ TWC m (rowsOf G0 m) [] tw ∧ (∀ b ∈ fs, FO G v m (rowsOf G0 m) [] b.2) ∧
      (∀ x < m, ∀ S < 2 ^ m, S.testBit x = true → Mem (nth vs x) S) ∧
      ∀ f, Cfg G v m (rowsOf G0 m) f → (∀ u, G.Adj v u → Mem c (cone G m f u)) ∧
        ∃ u, G.Adj v u ∧ Mem td (cone G m f u) := by
  rw [root, nfN_eq, nfN_eq, nfN_eq, force_eq, nfN_eq, brec_true, brec_true] at h
  obtain ⟨hsym, hx, h⟩ := h
  obtain ⟨tw, h1, h2⟩ := twins_sound m le_rfl [] (by simp) h
  obtain ⟨kl0, ts0, h3, h4⟩ := facts_sound hG ⟨hTR.1, hTR.2, hG.noemb⟩ hm gs.1 0 [] _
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
def Av (f : ℕ → Fin 19) (l : List ℕ) : Prop :=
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

theorem seg_sound {TR : List ℕ} (hTR : SymTR TR) {m d G0 x D : ℕ} {gs : GS} {ex ks : List ℕ} {z : Bool} (hm : m < 20)
    (hd : 0 < d) (h : seg TR m d G0 gs x ex ks z D = true) (G : SimpleGraph (Fin 19)) (v : Fin 19)
    (hG : Ctx TR G v d) (hdeg : G.degree v = d) (f : ℕ → Fin 19) (hf : Cfg G v m (rowsOf G0 m) f)
    (hex : Av G v m (rowsOf G0 m) f ex) : Av G v m (rowsOf G0 m) f ks ∧ z = true := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  obtain ⟨vs, tw, fs, td, c, h1, hsym, htw, hfs, hvs, h2⟩ := root_sound hTR hG hdeg hd hm h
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

theorem seg_done {TR : List ℕ} (hTR : SymTR TR) {m d G0 x D : ℕ} {gs : GS} (hm : m < 20) (hd : 0 < d)
    (h : seg TR m d G0 gs x [] [] false D = true) (G : SimpleGraph (Fin 19)) (v : Fin 19)
    (hG : Ctx TR G v d) (hdeg : G.degree v = d) (f : ℕ → Fin 19) : ¬ Cfg G v m (rowsOf G0 m) f := fun hf =>
  absurd (seg_sound hTR hm hd h G v hG hdeg f hf (fun _ _ _ hS => by simp at hS)).2 (by simp)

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
    cut D 128 fun i D => force (nth L i) fun M => fits g n S X M D K) (okS g n S)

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

noncomputable def ext (Tb : Tab) (n : ℕ) (L sz : List ℕ) (P9 P7 : List ℕ) (full M N : ℕ) : Bool :=
  Prod.rec (fun gs D => nfN (rowsOf M n) fun g => Bool.rec false (twins g n n [] fun tw =>
    facts P9 9 false g n gs.1 0 [] fun k1 _ => facts P7 7 false g n gs.2 k1 [] fun k2 _ =>
    force (degs sz g n n (closed g n n full)) fun c => force (minus c (clos tw k2)) fun c =>
    force D fun D => loopE g n L tw 5000 c D) (symB g n)) (readG P9 P7 Tb M n N)

noncomputable def run (p : ℕ → ℕ → Bool) (c : ℕ) : List ℕ → List ℕ → Bool :=
  Nat.rec (fun _ _ => true) (fun _ ih L D => List.rec false (fun G L' _ => List.rec false (fun N D' _ =>
    Bool.rec false (ih L' D') (force G fun G => p G N)) D) L) c

noncomputable def dropL (a : ℕ) (L : List ℕ) : List ℕ := Nat.rec L (fun _ l => List.rec [] (fun _ r _ => r) l) a

noncomputable def exts (TR : List ℕ) (Tb : Tab) (n : ℕ) (L L0 D : List ℕ) (a c : ℕ) : Bool :=
  nfN (sizes n) fun sz => nfN (pats (TR.take 9) 9) fun P9 => nfN (pats R7 7) fun P7 =>
  force (Nat.lor 18446744073709551615 (Nat.shiftLeft (szUnion sz 0 7) 64)) fun full => nfN L fun L =>
  run (ext Tb n L sz P9 P7 full) c (dropL a L0) (dropL a D)

noncomputable def ups (n r c : ℕ) (l : List ℕ) : ℕ → List ℕ :=
  Nat.rec (fun _ => []) (fun _ ih N => cut N r fun i N => cut N (Nat.pow 2 n) fun S N =>
    nfN (rowsOf (nth l i) n) (fun g => Nat.rec 0 (fun i ih =>
      Nat.lor ih (Nat.shiftLeft (exr g n S i) (Nat.mul i (Nat.succ n)))) (Nat.succ n)) :: ih N) c

section
variable {TR : List ℕ} {G : SimpleGraph (Fin 19)} {W : Finset (Fin 19)} {x : Fin 19} {n : ℕ} {g : List ℕ}

structure Env (TR : List ℕ) (G : SimpleGraph (Fin 19)) (W : Finset (Fin 19)) : Prop where
  tri : Tri G
  dom : ∀ a b, G.Adj a b → a ∈ W ∧ b ∈ W
  sat : ∀ a ∈ W, ∀ b ∈ W, a ≠ b → ¬ G.Adj a b → ∃ z, G.Adj a z ∧ G.Adj b z
  n9 : ¬ ∃ h : ℕ → Fin 19, (∀ i < 9, ∀ j < 9, h i = h j → i = j) ∧
    (∀ i j, NA TR 9 i j → ¬ G.Adj (h i) (h j)) ∧ ∀ i < 9, h i ∈ W
  n7 : ∀ J ⊆ W, (∀ a ∈ J, ∀ b ∈ J, ¬ G.Adj a b) → J.card ≤ 6

structure Pt (G : SimpleGraph (Fin 19)) (W : Finset (Fin 19)) (x : Fin 19) (n : ℕ) (g : List ℕ)
    (f : ℕ → Fin 19) : Prop extends Base G n g f where
  mem : ∀ i < n, f i ∈ W ∧ f i ≠ x
  xW : x ∈ W
  surj : ∀ y ∈ W, y ≠ x → ∃ i < n, f i = y
  min : ∀ y ∈ W, G.degree x ≤ G.degree y

def Goal (G : SimpleGraph (Fin 19)) (W : Finset (Fin 19)) (n : ℕ) (L : List ℕ) : Prop :=
  ∃ M ∈ L, ∃ h, Base G n (rowsOf M n) h ∧ ∀ i < n, h i ∈ W

def Bs (G : SimpleGraph (Fin 19)) (W : Finset (Fin 19)) (x : Fin 19) (n : ℕ) (g : List ℕ) (Z : Prop)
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

lemma facts1_sound (hE : Env TR G W) {Z : Prop} {R : List ℕ} {r : ℕ} (hR : R.length = r)
    (hs : ∀ i j, NA R r i j → NA R r j i)
    (hno : ¬ ∃ h : ℕ → Fin 19, (∀ i < r, ∀ j < r, h i = h j → i = j) ∧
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

noncomputable def fx (f : ℕ → Fin 19) (x : Fin 19) (n i : ℕ) : Fin 19 := if i < n then f i else x

lemma exr_eq (g : List ℕ) (n S i : ℕ) : exr g n S i = if i = n then S else
    if S.testBit i = true then Nat.lor (minus (nth g i) S) (Nat.pow 2 n) else nth g i := by
  rw [exr, brec_eq, brec_eq, tb_eq]
  by_cases h : i = n
  · rw [if_pos h, if_pos (by rw [h]; exact Nat.beq_refl n)]
  · rw [if_neg h, if_neg (fun hc => h (Nat.eq_of_beq_eq_true hc))]

lemma Pt.adj (hE : Env TR G W) {f : ℕ → Fin 19} (hf : Pt G W x n g f) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n)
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

lemma Pt.all {f : ℕ → Fin 19} (hf : Pt G W x n g f) {y : Fin 19} (hy : y ∈ W) :
    ∃ i ≤ n, fx f x n i = y := by
  by_cases h : y = x
  · exact ⟨n, le_rfl, by simp [fx, h]⟩
  · obtain ⟨i, hi, rfl⟩ := hf.surj y hy h
    exact ⟨i, hi.le, by simp [fx, hi]⟩

lemma Pt.fxW {f : ℕ → Fin 19} (hf : Pt G W x n g f) {i : ℕ} : fx f x n i ∈ W := by
  rw [fx]; split_ifs with h
  exacts [(hf.mem i h).1, hf.xW]

lemma Pt.fxi {f : ℕ → Fin 19} (hf : Pt G W x n g f) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n)
    (h : fx f x n i = fx f x n j) : i = j := by
  simp only [fx] at h
  split_ifs at h with h1 h2 h2
  exacts [hf.inj i h1 j h2 h, absurd h (hf.mem i h1).2, absurd h.symm (hf.mem j h2).2, by omega]

lemma Pt.deg (hE : Env TR G W) {f : ℕ → Fin 19} (hf : Pt G W x n g f) {i : ℕ} (hi : i ≤ n) :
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

lemma Pt.degx (hE : Env TR G W) {f : ℕ → Fin 19} (hf : Pt G W x n g f) :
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

lemma okS_sound (hE : Env TR G W) {f : ℕ → Fin 19} (hf : Pt G W x n g f) : okS g n (cone G n f x) = true := by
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

lemma fits_sound (hE : Env TR G W) {f : ℕ → Fin 19} (hf : Pt G W x n g f) {X : List ℕ} {M D : ℕ}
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

lemma tok_sound (hE : Env TR G W) {L : List ℕ} {S D : ℕ} {K : ℕ → Bool} (hn : n < 19)
    (h : tok g n L S D K = true) : Bs G W x n g (Goal G W (n + 1) L) S ∧ ∃ D', K D' = true := by
  rw [tok, brec_eq, nfN_eq] at h
  split_ifs at h with h0
  · rw [cut, force_eq, force_eq, force_eq] at h
    refine ⟨fun f hf he => ?_, fits_next h⟩
    subst he
    refine fits_sound hE hf hn (fun h0 => ?_) h
    rw [nth_eq] at h0 ⊢
    by_cases hl : Nat.mod D 128 < L.length
    · rw [List.getD_eq_getElem _ _ hl]; exact List.getElem_mem _
    · exact absurd (List.getD_eq_default _ _ (Nat.not_lt.mp hl)) h0
  · refine ⟨fun f hf he => absurd ?_ h0, D, h⟩
    subst he
    exact okS_sound hE hf

lemma loopE_sound (hE : Env TR G W) (hsym : Sym n g) {L : List ℕ} {tw : List Tw} (ht : ∀ t ∈ tw, TwW g n t)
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

lemma Pt.start (hE : Env TR G W) {f : ℕ → Fin 19} (hf : Pt G W x n g f) :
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

lemma na9_of_symTR {TR : List ℕ} (hTR : SymTR TR) : ∀ i j, NA TR 9 i j → NA TR 9 j i := by
  rintro i j ⟨h1, h2, h3, h4⟩
  have := hTR.2 i j ⟨by omega, by omega, h3, h4⟩
  exact ⟨h2, h1, h3.symm, this.2.2.2⟩

lemma na7 (i j : ℕ) (hi : i < 7) (hj : j < 7) (hij : i ≠ j) : NA R7 7 i j := by
  refine ⟨hi, hj, hij, ?_⟩
  have : ∀ i < 7, R7.getD i 0 = 0 := by decide
  rw [this i hi, Nat.zero_testBit]

lemma Env.no7 (hE : Env TR G W) : ¬ ∃ h : ℕ → Fin 19, (∀ i < 7, ∀ j < 7, h i = h j → i = j) ∧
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

lemma ext_sound (hTR : SymTR TR) (hE : Env TR G W) (hn : n < 19) {L : List ℕ}
    {Tb : Tab} {M N : ℕ} (h : ext Tb n L (sizes n) (pats (TR.take 9) 9) (pats R7 7) (Nat.lor 18446744073709551615
      (Nat.shiftLeft (szUnion (sizes n) 0 7) 64)) M N = true) {f : ℕ → Fin 19}
    (hf : Pt G W x n (rowsOf M n) f) : Goal G W (n + 1) L := by
  rw [ext] at h
  generalize readG (pats (TR.take 9) 9) (pats R7 7) Tb M n N = z at h
  obtain ⟨gs, D⟩ := z
  dsimp only at h
  rw [nfN_eq, brec_true] at h
  obtain ⟨hsym, h⟩ := h
  have hsym := symB_sound hsym
  obtain ⟨tw, h1, h2⟩ := twins_sound n le_rfl [] (by simp) h
  have hlen9 : (TR.take 9).length = 9 := by rw [List.length_take, hTR.1]; decide
  have ht9 : ∀ i < 9, (TR.take 9).getD i 0 = TR.getD i 0 := fun i hi => by
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by rw [hTR.1]; omega), List.getElem_take]
  have hE9 := hE.n9
  obtain ⟨k1, ts, h3, h4⟩ := facts1_sound (x := x) (g := rowsOf M n) (Z := Goal G W (n + 1) L) hE
    (R := TR.take 9) (r := 9) hlen9 (by
      intro i j h
      have := na9_of_symTR hTR i j ⟨h.1, h.2.1, h.2.2.1, by rw [← ht9 i h.1]; exact h.2.2.2⟩
      exact ⟨this.1, this.2.1, this.2.2.1, by rw [ht9 j h.2.1]; exact this.2.2.2⟩) (by
      rintro ⟨h, p1, p2, p3⟩
      refine hE9 ⟨h, p1, fun i j hij => p2 i j ⟨hij.1, hij.2.1, hij.2.2.1, ?_⟩, p3⟩
      rw [ht9 i hij.1]; exact hij.2.2.2) (by omega) gs.1 0 [] _ (fun S _ h => by simp [Mem] at h) h1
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

def Done (TR : List ℕ) (Tb : Tab) (n : ℕ) (L : List ℕ) (M : ℕ) : Prop := ∃ N, ext Tb n L (sizes n) (pats (TR.take 9) 9)
  (pats R7 7) (Nat.lor 18446744073709551615 (Nat.shiftLeft (szUnion (sizes n) 0 7) 64)) M N = true

theorem exts_done {TR : List ℕ} {Tb : Tab} {n a c : ℕ} {L L0 D : List ℕ} (h : exts TR Tb n L L0 D a c = true) :
    Rng (Done TR Tb n L) L0 a (a + c) := by
  rw [exts, nfN_eq, nfN_eq, nfN_eq, force_eq, nfN_eq] at h
  exact rng_run (fun M N h => ⟨N, h⟩) h

def Cov (TR : List ℕ) (n : ℕ) (L : List ℕ) : Prop := ∀ (G : SimpleGraph (Fin 19)) (W : Finset (Fin 19)), W.card = n → Tri G →
  (¬ ∃ h : ℕ → Fin 19, (∀ i < 9, ∀ j < 9, h i = h j → i = j) ∧
    (∀ i j, NA TR 9 i j → ¬ G.Adj (h i) (h j)) ∧ ∀ i < 9, h i ∈ W) →
  (∀ J ⊆ W, (∀ a ∈ J, ∀ b ∈ J, ¬ G.Adj a b) → J.card ≤ 6) → Goal G W n L

lemma cov_one {TR : List ℕ} : Cov TR 1 [0] := by
  intro G W hW _ _ _
  obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hW
  refine ⟨0, by simp, fun _ => y, ⟨fun i hi j hj _ => by omega, fun i hi j hj hij => absurd hij (by omega)⟩,
    fun i _ => by simp⟩

theorem cov_step {TR : List ℕ} (hTR : SymTR TR) {Tb : Tab} {n c : ℕ} {L0 L : List ℕ}
    (hn : n < 19) (hl : L0.length = c) (h : Rng (Done TR Tb n L) L0 0 c) (hc : Cov TR n L0) :
    Cov TR (n + 1) L := by
  intro G0 W hW htri h9 h7
  let P : SimpleGraph (Fin 19) → Prop := fun K => Tri K ∧ (∀ a b, K.Adj a b → a ∈ W ∧ b ∈ W) ∧
    ∀ a ∈ W, ∀ b ∈ W, G0.Adj a b → K.Adj a b
  let K0 : SimpleGraph (Fin 19) := SimpleGraph.mk (fun a b => G0.Adj a b ∧ a ∈ W ∧ b ∈ W)
    ⟨fun a b h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩ ⟨fun a h => G0.irrefl h.1⟩
  have hK0 : P K0 := ⟨fun x y z h1 h2 h3 => htri x y z h1.1 h2.1 h3.1, fun a b h => h.2,
    fun a ha b hb h => ⟨h, ha, hb⟩⟩
  obtain ⟨K, hK, hmax⟩ := Finite.exists_le_maximal (p := P) hK0
  obtain ⟨⟨k1, k2, k3⟩, hmax⟩ := hmax
  have hE : Env TR K W := by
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
      exact h9 ⟨h, p1, fun i j hij ha => p2 i j hij (k3 _ (p3 i hij.1) _ (p3 j hij.2.1) ha), p3⟩
    · exact fun J hJ hi => h7 J hJ fun a ha b hb h => hi a ha b hb (k3 a (hJ ha) b (hJ hb) h)
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image W (fun v => K.degree v)
    (Finset.card_pos.mp (by omega))
  obtain ⟨M, hM, f, hf, hfW⟩ := hc K (W.erase x) (by rw [Finset.card_erase_of_mem hx]; omega) k1
    (fun ⟨h, p1, p2, p3⟩ => hE.n9 ⟨h, p1, p2, fun i hi => Finset.mem_of_mem_erase (p3 i hi)⟩)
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
  obtain ⟨M', hM', h', hb, hw⟩ := ext_sound hTR hE hn hext hPt
  exact ⟨M', hM', h', ⟨hb.inj, fun i hi j hj hij hbit ha =>
    hb.nadj i hi j hj hij hbit (k3 _ (hw i hi) _ (hw j hj) ha)⟩, hw⟩

noncomputable def segR (TR : List ℕ) (Tb : Tab) (m d : ℕ) (L D : List ℕ) (a c : ℕ) : Bool :=
  nfN (pats TR 10) fun P10 => nfN (pats R8 8) fun P8 =>
  run (fun G N => Prod.rec (fun gs N => cut N (Nat.succ m) fun x D => seg TR m d G gs x [] [] false D) (readG P10 P8 Tb G m N)) c
    (dropL a L) (dropL a D)

def NoCfg (TR : List ℕ) (m d G0 : ℕ) : Prop := ∀ (G : SimpleGraph (Fin 19)) (v : Fin 19), Ctx TR G v d → G.degree v = d →
  ∀ f, ¬ Cfg G v m (rowsOf G0 m) f

theorem segR_sound {TR : List ℕ} (hTR : SymTR TR) {Tb : Tab} {m d a c : ℕ} {L D : List ℕ} (hm : m < 20) (hd : 0 < d)
    (h : segR TR Tb m d L D a c = true) : Rng (NoCfg TR m d) L a (a + c) := by
  rw [segR, nfN_eq, nfN_eq] at h
  refine rng_run (fun G N h => ?_) h
  generalize readG (pats TR 10) (pats R8 8) Tb G m N = z at h
  obtain ⟨gs, N⟩ := z
  dsimp only at h
  rw [cut, force_eq, force_eq] at h
  exact fun K v hK hdeg f => seg_done hTR hm hd h K v hK hdeg f

def Occ (mask : ℕ) (C : SimpleGraph (Fin 19)) : Prop :=
  ∃ f : Fin 10 ↪ Fin 19, ∀ i j, i < j → mask.testBit (i.val * 10 + j.val) = false → ¬ C.Adj (f i) (f j)

lemma occ_of {C : SimpleGraph (Fin 19)} {mask : ℕ} {TR : List ℕ}
    (hTR : ∀ i < 10, ∀ j < 10, i < j → mask.testBit (i * 10 + j) = false → (TR.getD i 0).testBit j = false)
    (h : ∃ h : ℕ → Fin 19, (∀ i < 10, ∀ j < 10, h i = h j → i = j) ∧
      ∀ i j, NA TR 10 i j → ¬ C.Adj (h i) (h j)) : Occ mask C := by
  obtain ⟨h, h1, h2⟩ := h
  refine ⟨⟨fun i => h i.val, fun i j hij => Fin.ext (h1 i i.isLt j j.isLt hij)⟩, fun i j hij hb => ?_⟩
  exact h2 i j ⟨i.isLt, j.isLt, Nat.ne_of_lt hij, hTR i i.isLt j j.isLt hij hb⟩

lemma tri_of {C : SimpleGraph (Fin 19)} (hC : C.CliqueFree 3) : Tri C := fun x y z h1 h2 h3 =>
  hC {x, y, z} (is3Clique_triple_iff.mpr ⟨h1, h2, h3⟩)

lemma ctx_of {C : SimpleGraph (Fin 19)} {mask : ℕ} {TR : List ℕ}
    (hTR : ∀ i < 10, ∀ j < 10, i < j → mask.testBit (i * 10 + j) = false → (TR.getD i 0).testBit j = false)
    (hC : C.CliqueFree 3)
    (hm : ∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) (h7 : ∀ v, C.degree v ≤ 7)
    (ha : ∀ J : Finset (Fin 19), C.IsIndepSet (J : Set (Fin 19)) → J.card ≤ 7)
    (ho : ¬ Occ mask C) {v : Fin 19} (hv : ∀ w, C.degree v ≤ C.degree w) : Ctx TR C v (C.degree v) := by
  refine ⟨tri_of hC, hm, h7, hv, fun h => ho (occ_of hTR h), ?_⟩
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

def Fit (C : SimpleGraph (Fin 19)) (v : Fin 19) (m N : ℕ) (f : ℕ → Fin 19) : Prop :=
  (∀ i < m, ∀ j < m, f i = f j → i = j) ∧ (∀ x, (x ≠ v ∧ ¬ C.Adj v x) ↔ ∃ i < m, f i = x) ∧
    ∀ i < m, ∀ j < m, C.Adj (f i) (f j) → N.testBit (m * i + j) = true

lemma cfg_of {C : SimpleGraph (Fin 19)} {v : Fin 19} {m N : ℕ} {f : ℕ → Fin 19} (h : Fit C v m N f) :
    Cfg C v m (rowsOf N m) f := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨⟨h1, fun i hi j hj _ hb ha => ?_⟩, fun i hi => ((h2 _).mpr ⟨i, hi, rfl⟩).1,
    fun i hi => ((h2 _).mpr ⟨i, hi, rfl⟩).2, fun x hx hv => (h2 x).mp ⟨hx, hv⟩⟩
  rw [testBit_rows hi hj, h3 i hi j hj ha] at hb
  simp at hb

lemma occ_of_noCfg {C : SimpleGraph (Fin 19)} {mask : ℕ} {TR : List ℕ}
    (hTR : ∀ i < 10, ∀ j < 10, i < j → mask.testBit (i * 10 + j) = false → (TR.getD i 0).testBit j = false)
    (hC : C.CliqueFree 3)
    (hm : ∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) (h7 : ∀ v, C.degree v ≤ 7)
    (ha : ∀ J : Finset (Fin 19), C.IsIndepSet (J : Set (Fin 19)) → J.card ≤ 7)
    {v : Fin 19} (hv : ∀ w, C.degree v ≤ C.degree w) {m d N : ℕ} (hd : C.degree v = d) (hN : NoCfg TR m d N)
    {f : ℕ → Fin 19} (hf : Fit C v m N f) : Occ mask C := by
  by_contra ho
  subst hd
  exact hN C v (ctx_of hTR hC hm h7 ha ho hv) rfl f (cfg_of hf)

lemma parity {C : SimpleGraph (Fin 19)} (h7 : ∀ v, C.degree v ≤ 7) {v : Fin 19}
    (hv : ∀ w, C.degree v ≤ C.degree w) : C.degree v ≤ 6 := by
  by_contra hn
  have h1 := C.sum_degrees_eq_twice_card_edges
  rw [Finset.sum_congr rfl fun w _ => (show C.degree w = 7 by have := h7 w; have := hv w; omega)] at h1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
  omega

noncomputable def nonN (C : SimpleGraph (Fin 19)) (v : Fin 19) : Finset (Fin 19) :=
  Finset.univ.filter fun x => x ≠ v ∧ ¬ C.Adj v x

lemma nonN_card (C : SimpleGraph (Fin 19)) (v : Fin 19) : C.degree v + (nonN C v).card = 18 := by
  have h1 : (nonN C v) = (insert v (C.neighborFinset v))ᶜ := by
    ext x; simp [nonN]
  rw [h1, Finset.card_compl, Finset.card_insert_of_notMem (by simp), C.card_neighborFinset_eq_degree]
  have : C.degree v < 19 := by simpa using C.degree_lt_card_verts v
  simp only [Fintype.card_fin]
  omega

lemma goal_of {C : SimpleGraph (Fin 19)} {mask : ℕ} {TR : List ℕ}
    (hTR : ∀ i < 10, ∀ j < 10, i < j → mask.testBit (i * 10 + j) = false → (TR.getD i 0).testBit j = false)
    (hC : C.CliqueFree 3)
    (ha : ∀ J : Finset (Fin 19), C.IsIndepSet (J : Set (Fin 19)) → J.card ≤ 7) (ho : ¬ Occ mask C) {v : Fin 19}
    {n : ℕ} {L : List ℕ} (hL : Cov TR n L) {W : Finset (Fin 19)} (hW : W ⊆ nonN C v) (hc : W.card = n) :
    Goal C W n L := by
  have hv : ∀ x ∈ W, x ≠ v ∧ ¬ C.Adj v x := fun x hx => (Finset.mem_filter.mp (hW hx)).2
  refine hL C W hc (tri_of hC) ?_ ?_
  · rintro ⟨h, h1, h2, h3⟩
    refine ho (occ_of hTR ⟨fun i => if i < 9 then h i else v, ?_, ?_⟩)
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

lemma fit_of {C : SimpleGraph (Fin 19)} {v : Fin 19} {n : ℕ} {L : List ℕ} (hc : (nonN C v).card = n)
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

lemma mtf_common_nbr {C : SimpleGraph (Fin 19)}
    (hmax : Maximal (fun D : SimpleGraph (Fin 19) => D.CliqueFree 3) C)
    (u v : Fin 19) (hne : u ≠ v) (hn : ¬ C.Adj u v) : ∃ w, C.Adj u w ∧ C.Adj v w := by
  by_contra hno
  push Not at hno
  have hcf : (C ⊔ SimpleGraph.edge u v).CliqueFree 3 := by
    intro s hs
    obtain ⟨a, b, c, hab, hbc, hac, rfl⟩ := SimpleGraph.is3Clique_iff.mp hs
    simp only [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at hab hbc hac
    have htri := tri_of hmax.prop
    have scomm := fun x y => C.adj_comm x y
    rcases hab with hab | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩ <;>
    rcases hbc with hbc | ⟨⟨h2a, h2b⟩ | ⟨h2a, h2b⟩, -⟩ <;>
    rcases hac with hac | ⟨⟨h3a, h3b⟩ | ⟨h3a, h3b⟩, -⟩ <;> subst_vars <;>
    first
      | exact htri _ _ _ hab hbc hac
      | exact (C.irrefl hab).elim
      | exact (C.irrefl hbc).elim
      | exact (C.irrefl hac).elim
      | exact absurd rfl ‹_›
      | exact hno _ (by assumption) (by assumption)
      | exact hno _ ((scomm _ _).mp (by assumption)) (by assumption)
      | exact hno _ (by assumption) ((scomm _ _).mp (by assumption))
      | exact hno _ ((scomm _ _).mp (by assumption)) ((scomm _ _).mp (by assumption))
  exact hn (hmax.eq_of_le hcf le_sup_left ▸ (show (C ⊔ SimpleGraph.edge u v).Adj u v by
    simp [SimpleGraph.sup_adj, SimpleGraph.edge_adj, hne]))

lemma deg_le_seven {C : SimpleGraph (Fin 19)} (hC : C.CliqueFree 3)
    (ha : ∀ J : Finset (Fin 19), C.IsIndepSet (J : Set (Fin 19)) → J.card ≤ 7) (v : Fin 19) :
    C.degree v ≤ 7 := by
  rw [← C.card_neighborFinset_eq_degree]
  exact ha (C.neighborFinset v) fun a ha b hb hne hab =>
    tri_of hC v a b (SimpleGraph.mem_neighborFinset _ _ _ |>.mp ha)
      (SimpleGraph.mem_neighborFinset _ _ _ |>.mp hb) hab

lemma tr0_spec : ∀ i < 10, ∀ j < 10, i < j →
    (618970019714747783169716278 : ℕ).testBit (i * 10 + j) = false → (TR0.getD i 0).testBit j = false := by decide

lemma tr1_spec : ∀ i < 10, ∀ j < 10, i < j →
    (72057645653176374 : ℕ).testBit (i * 10 + j) = false → (TR1.getD i 0).testBit j = false := by decide


def Tb_0 : Tab := (
  0x4102593876532091487653120948767613092548986302514798723051469871305246987530214698542301769862305147975302148697310524869741523086975130248675412930865432190876987302514674152930867513092486984230517654023918763102594876985230147697130524864312590876530291487665302914872103594876320591487698130254765203914876432059187654312908769823051476732105948643215908764125930876532109487654320918767213059486430259187621305948766302951487652309148752309148764230591876230591487672305914865032914876730259148613025948769302514876403259187630259148769302514768973025146898302514769630251478942305176891302547689523014768903251476892305147689876543210,
  0xf9532f400ffff9831cff642f300ff962f300ff976f300fff30228cffff9821cffff8911c76543f50195421f500ff632f300fff5232f8f6320f400ff630f354f5421f400ff963f300fff30238cfff213200ff765f401ffff3228c98731f500ff521f300f7310f400f7630f400f9876f400f9864f400ff641f300ffff3238cffff533f898631f50097310f5d0f9865f400ff971f4a0f9863f4ecf6310f400f9630f400ff952f300ffff2338cffff20100ff4213470ff521f400f9421f400ff941f300f9632f400ff763f300fff305298f9431f400ff974f300ffff313a8ffff01100f9843f400ffff353f8f7431f400f7641f400f9754f400ff751f4b4f9730f400ff421f300fff76f201fff3013a8fff5132f4ff961f300ff983f41cff982f478f9832f400ff3201400ff630f454f9542f400ff631f300fffff534cfff543264f9764f400f9521f400fffff9430ffff43380ffff34380fffff2344ffff352f8f9531f400f9310f400fff543464fff76f301ff975f3d4fff635300f7631f400f9841f400f9821f400f9761f400ff951f300ff731f300fffff7301f9851f400f9631f400fff5233f8fffff1334fff635200ff984f3b0ff973f300ff931f300fff213300ff3201300fff321300ffff133a8fffff4348ffff43280fff732200ffff312a8fff420200fff510200ffff132a8fffff322897541f500f9861f400ff7312474ff986f3ecfff321200f9853f400f9831f400f9430f400f9830f41cfff30445cfff732300ff7302300fffff7338fff4102fcffff532f8ffff21458fff5133f4ff761f3f098630f5ecf9872f4e8f9871f4e4f9875f4e0f9873f4bcf9854f4dcf9862f4d8ff975f4d4f9731f4d0f9741f4ccf9751f4c8ff5423464f7541f4c4ff6305494f542134c0fff305498ff987f3bcff741f3b8ff765f301ff751f3b4ffff56350ffff21358ffff27340fffff9330fffff524cf9842f4b0fff5402acfff3012a8ff541347cf9852f4a4fff712460f73102474ff985f3a4ff971f3a0fff41339cfff543364fff305398ff6305394fff201290ffff2328cfffff2244fffff4248ff981f388fff520284ffff34280f7654f401fffff7201ff541337cffff21158fffff1234fffff6154ff983f31cff982f378fff712360ff7312374ff4213370fff41f36cff5213368ff5423364fff30435cfffff6354fff712260fff30425cffff56250ffff27240ffff21258fffff7238fffff6254fffff9230ffff56150fffff514cfffff4148fffff2144ffff27140ffff0513cfffff7138fffff1134fffff9130fffff7101ffff0412cfffff3128ffffff126ffff7f122ffff8f11effff6f11affff4f116ffff1f112ffff5f10effff0f10affff2f106ffff6f103,
  0x4e05428628431828806233f3c03a51bd32d23f31f12f38f0c00a63832273853112333820bf3b11b50b70af38d38b0be3b423b09e20f3931953981ab1b729922f19c13e3321b629b03f18731604831330f21e28733909f3a93b939e21f33639c1aa2ad19e32631d1b919721b19f1bb39f2a11bf3960bb39239407c1370bd18f31b1a30503a80bc2b13142402072911350ae21308730c0a32a82a030538719d3911070a02380743341a438422307e3191332931b81ba1273293240a428111f1b430613b08f23513c03b38021521d11710f08e3032820ba19b11b09d3992a932138622a0b90aa28b12c09c0ac18614028030018003701711c2a230820a02f2112361b122d0b328a19322630b0a820e1190912282901940402922852391a533819a12d30d0660642192213b011d13a32822901e12b1312a418b21c0b823122e22502b20c29808c11038810e0953891a93a012502a22c30a11803108521411318318218e22202703e1392b018a10c0a901a11a1231a818408411618c2890821281300050580b10a102309319808609839010606838108301d03930401f31232239b0030970b61ad31013d30213f23003d0ad02d23d0ab21a03a09b12600f13619603c02e11520d18501513202502c0960b208b21810d08d2012050701b311e21207812904632020818d1b230101b19920b20909910b0360a50351a00b020418900b1881040891051901211032001012241082021002060261a11a20b43091b000d1810240941240220060280a213419211412200a12003001401103800710900e09220328301609a01c01821603408a11108808110a11202910213803222012a19101223223403333001921008004206001309002104400100900800200c010020004000,
  428,
  0x84c1624901634ae1618802e11ec16084e1600b20e3084161ce41a20e43800fe0d11041610581616381601720d0c806e0c0e1608681614f4160c66d51cb22e0472162cf21600800a25ec160000933d441904f2160c02160822163860161860160c661a04042e00007b0000823080160c181608a61610a81631161615161608ae166c3a161e5a160000b228ae163034161c5216083a16043a16684816280e1624521628521604601608025c0572161c5c1a0002350000572052161558160432180c6619313816000070106c1600c20e106e160d2c2e00140f0dec160cd01a041ed56c64160546162c641608947865f8160cf81604a61620f616323816143a1601560f0c3a16089a180904160000890e3816007c0d00005100bc0f1c7a1a0c16193090161cda1a00040c0410d5000e281c041a18321f005c2808aa166d621608bc1630ae1608042528bc1600006b444816394a16040a1b155a16046816080e1601040dfcda1a096e160cd01b00007904a216216e1638901600005200620d1d04160000563c042e00900d147a1600520f1e381604e816f2381640cc16156e163d1c1a116e16145c16c23816710c16195a16002e0d0c0c1a115816006a0f081e763d1c1900be0d00041220f016082c160c7a1a0c9e1a0ce41a08341618f2161c3416183a160c961b1c801620021f68021f34bc1600004118801f0cb416106a16044e16086c160cf4161ce41b00022810ae16055a160c90161c661a04aa160c3219086216040c1910341618341624ae165d04160ce41b087816092c16844816244816143416001e68186e160c6e16096216046a1608f2160c14160c0a1a0c80713c3a161162160c0c1b0048283d7e1a2104160080137c0e1b00320f19461600a00d201037184e1604901600320e00f20d10901600008500020b00760c1cc21a00007a00c20f01820d18661600e00c0c6016089e7600380d00460d18bc1620105c00a60d040ad5186a1614ae1619561638f416086a1608e81608041f19f81610e81600b2283c481628481600005b1484161884160434165c3a160c9c1b04ae161c101b0464163cc21a015a0d38042e19ec161066167cda1a1c48160d4e16044816088416104e1604021c10f616040419041a2c08901638481600006618ae160958160c101b0864160002090406195c48160c0ed502140d00007200840d18a216046e160c4e16106416081038014a0d15ec1600980d14521608021628341600040f08105c0000800c341618641600780d0c201a103a16089e3801420d15941600040900006108521604781604061b0000480c7a16000064016e0d107a16049e1b040c1b003e0d0000b52c481601840d1c2c1a054e160c841614f2161c201a080a1f1c0419000c0e1084161c101a00003d01620f081037040216086e160408161848161cbc160cae160c021b0000500c961a0466163c0e1b081025144816248016000058047a16089476fc0e1a3c322e08661600100e0956161c0e1b187a16087a16040c1a1052163c2c1a14801600040b080c25055616000005146416040416013c0d00005400860d10801608021f000007003c0d0c2cd508081600041c04101a009c0d1890160c321a0484160c641618521601ec0d08761600006f08801601460d00007c00000018801600004a001e0d0c64d500002700800f00cc0d005c0f200e250000390814160404d50406d50004130414161c0e1a04101b00ae0d0476160c48161c321a049e1a00080d04801601620d0000260c101a0402d5040a1a000003004c0d04041a0c0e1b00321304061a0000230000081c961a00003a015c0d3cda1a00ac0d00003001560d08041600004000002d00820d0000690c2c1a0c801600a40d3c0e1a00005f00002f00760d00003b00140d00021c00004c00520d0000210c0e1a0000060c041a000c0d000e0f00420d00680d006c0d01e40c00160d00007700400d006e0d001a0c00aa0d00003500480d00002a012c0d006a0d00f60d00003400001d01580d00003f00002000002b00100d00060d00000b00700d00001c00a80d00b00d00340d00000400800d002c0d0000aa000a0d00580d000001005c0d00001500000200640d00660d00020d007a0d000024000e0d00040d0000110000d4)

def Ms_b : List ℕ := [0x418a244180b014c0b0541b42a8148201502a, 0x152814380b054c0b0345b422818a2015c2a, 0x488a305452b09422b054554a81522a09522a, 0x2a82b0d452b0d422b0d4554a81522a09522a, 0x6128a89452b05422b054594841522a88522a, 0x2322a8d452b05422b0d4594841522a88522a, 0x530ac0530ac051552aa45a8a0550aa0550aa, 0x700e01302c0515d0ae05a8a0550aa0550aa, 0x20320cd302c011512a24528a4514a28548a8, 0x503a0c530ac011512a24528a4514a28548a8, 0x4248d00e00e070570ab1142a05588a0550aa, 0x2c0980e00e070530ab11422c418820550aa, 0x1a01c01c0e0ae1562a8550aa1550aa1550aa, 0xb02305c022aa0522ad45c0a1550aa1550aa, 0x10c1301c0e0221522a44548a8518a21550aa, 0x4a0a0a5c022aa1522a9550aa5550aa5550aa, 0x5a0a155c0a0aa1522a8554aa1554aa1554aa, 0x380380c2ac2ac550aa3550aa3550aa3550aa, 0x460b8045542a455a8a9152aa1552aa1552aa, 0x260380c1542a45588a9152aa1552aa1552aa, 0x7008aa8558aa5552aa5552aa5552aa5552aa]

def gs_b : List ℕ := [0x3dc81717d371151589b45d91f6f883888fd47b6876ad5d52fa8900b470a5100819cc8d3cd8e7840a30f6e1aeaab043b10990ba546c6cfdfdd7900b9f3c4188284fa6cb66aa04d6979de56fba6ee0ae00be281b95eb38b37fb0980daf9b8c0105c567676ae198ba685688232334444c17e2bc692841e7b98c0d5935f435b4682cab5c48fe5937251b29839565518291e4f59791e804768bab5101d4, 0xe3621f332afc8e86c73e0cb3a51200a944a1fcdd4f8fc4950587027697b1a1d62e06640ac4954137553b3f41d858d92ef87870e56bc24e5b6a1524abad4ba56e2fb283d4ac41d775ddfdf6319c11a5db9db61deda74f3e6d8fdb33b9408d81f08f9438c10116, 0x12ee7fe5adee8d086e42c76bc4b76218218435ad8ed19d05296e2f7fb74b35f6b6d904e4d352470f9b755bc686f4a353dccd02afbb6aeb3ec7f7540d1c6b21b1c9a0f5a28f69e253ef9f55831ab143156d9c497d6db0b39e273fca9ca50463ccca05d491eb7d40fd885c6cadcaea76dfe1abe6ee428825d63ced9d6fd4f6cdab61d121dd9f5c3bdde66ba04b8d38ba3b72d5ff57af9341d5eadcefdb93fa0ad250d4dc64df0b50a48b81f236f43dc8d98cd174c856463e07d291a95b588ae6f4e0bcb81c38360158d2d14208f879f004117f777eb565e1e9e2686f3815e2be33c59a64eb7df312f8c633d7c73eeb45b994ba972c037b0c8805b07fcbc1fbf12228def3be92feca64c1fee9c8935033705af6a604b68437f030e2f5aec004a7bac46798e9b14d34be3a626d3e49ac246fde5d11bd4f88a4fab50e34fb1b9a81ad5c521cf098a375b3e74699fd68cedf869142da02ad08e8f821b4943a31b28c52d2256e7766775709edc607a7029163ffa258868c5ea1238951bbc52ff4c80a63db6b0b4494a8076d1236041b245491e71b4d54c788ac2cceb1ed2293d2fed3441dda4f6a1ffa5e9571421d486bd7fb54b4f3624c235240e02ccd37c287ed2435110663, 0x18c8e87683974df46f0bbd28954ad1c34938a34e539fd4d5f2cff50844549d8e153f726fcc2f20b463bf241ea6826e2cb60781bc15b1206651e4e4b818d1109e72d38c985d5290b0f4f241ef4525bb0fbd013988c412b5d46a4df61a80732df1dd9c85cb72a4693eaa8b3492b7481ff2987f76457e1cbcdf88b309765cde9804d6ef520c8c7f9a208557e012840eb65e64e52f99a99c643be701fb2d0b1c7eff8f5f56ce6254d29cb07334513c0f6a7f8bbc2f8b2e11b932c905961e81ae01c7ebe42759861157f546bf04857a75ffefdaf6718018ef5c8eeed1c55d3ff107ef320258ad8f9b42fa63db11e67c5e62ce082c7fd8770ccb057d43d5e14bdaf49bea2d5b01a813b42cf105d4bc406e5e69f7f18b76b96b1ffc8e37341909d45eb8730ab1c43fd6a641472d2f9c8006a6d2437307f14cf20c46c5e6baae4b897a2f2a6d731ebd465db7afb7b915049940193c43ded52cbba4b8481f2169da4932c780c67883928182356a5d41625445eea8d18b2105f71bd7feb8e6025729b41118e0e10424, 0x24327e973881e6b963e3fcd904ffc789b7763d3b99a18c831eed4ee2c7837d28fca2ef9c091f8f15cf8edf7084a11b734902507208965d2687f2a81d82a6660c13591ff82760b3bfc36201465a103ef5722b7f3606f5c2bd090a5e24c95d587797d1fe1b0b8d8a4dcc3ec8652ea00966c107b9f88c11b24dc9535e48d52047e78b776852964b9a1cd468bfb2e3edc9b2abda9e0d7699bf3aec08c1a551781a1cd588d64d25ffcf98160c0072d1c8a02181ab717dedafd49e231f1f58cad22a7d3d7dd9f7dcc178032c4333f616cfc138baf7aec819e557059547aa23069a6a9852c0a82fdb8e6de42eba60d29d1c663ae80be1c5df57391b519b6ef320346a5fdcfe7658fac3289e8aae5eef4beb7499fd2c3b17092cf1324d99762cfd8252f1e56d72da28ddd1c7113ee07cc0592ef3f36577677e9a01dbab46e3827b856328ec3ea5ab10b504d008331d9e34f001268b85386c88d8244e0a702c5dd9826e7b352be8fd40c98952aac9d424e511a0dc4ffa7bec67ab5b799da08cdb99ec01fb34f4a68a03754f307291f2d5b83c7367d88069550bccbd453228fe1330e1d57fb9e080f3501e855df5f0970f862584dbd7ea4b06ee8278476d8dc18211f6951bf69ada6f788b58a869883735f234b342d03c5bb7ce0ad5e76287a11c139a378a53c0ed4179797d0b8d20662c75fb43a16207bf4effda53c6969c4cf41f6c5bca1deab795c7d5d085c30f19e43e7ce922e623de67eaeac02ec392e02b3240a09643fb8f00289bc022cdb70114c0c32fead2fe5b6c14c0bc545153831c0c3f482d614414bddf97aea7b075ab529832c02ddb584926196426b9bbddd57250afc8e66556e979425b6c49bf16b28cf7ca396d410cca45d4ff409a07926e5b3272108cef3b8f1f89d5809092a159c471c9c0d582f1fcb68e088626bd7e090817960fcc0bc5bab7b777ec16de5e9a0565b20a00573007dbc9b8ab5e42a7d5485e0030d6e3add4b02107a64ff232321e19724b77a0a0978431778402d23b5476da29a00cde9c0503704b9a767ff33371978423831897846d10c6b338fbea440ded3414100ea1f264676f42373e8a19e8272f1809a7a78b5102080a7b1714d85cfd8d2ed43366c9a3664ee1c584ddfab4a87aa50f038c91f777606e1c02159bec587fc6bcedb5b35f3daff27d42ad0dccafe2475d89b352449235b141439665063b216649a5128e82411b228c9f26d30d6ee9fb6fa9dad34001ec84869ef97b24dfa44545d3dbb1596c1d163c43f1aeec161e1925ff06ec0170a831c3aa32c677110e477c375dfac26d82d6e489e400180af6d55fde6be7f1598ea1345aac4b0dd99a107c5a551dc3e4e51f555d46971387809b28d38e18e4e1e4dbc57e0acbc2e70a67dc2517e50781f6e26a4452889499f822dab2df305e09d3fa743033d8e3c193ef8026e1d8596d2b8ff4ad2a598e5a32d04bcdc06a65b59f667fc5c6208e0ab64be21bac2effa4c6781723e5fd164a8599f548b5d18996d2c8823e3f2e54e688223826ea46be5b7ce5c636114d5fcebe6ef24ee2411a0fd34fa09c05047c9288ece1e6bef951cc62f74036c8799f1d978cdc0963796f05e717f3320d3f7e28b49ca8aeb45081c4e4ad61730c91cfbd03ac50a4ce3791715d795a3ba42ab8ddfcaf2f213c4dae65cdd35aaba59f973d354e37f38c61280f6b86ab494ae3b83b7bed5a71dfd6afaea1422fc723ec1177ec32a65c23f41d78b4ee8dff21a72de6d1f10358fd781201ef94164ffe77b6ec100ba059bfaf2ba0a92dda6d9e505c6078940b043a68ab6571779b422b4e56e448a5f6a2fb6f28ee7522a3c7717ecf3670d8fbbd735254a84832e25e5297c426ee946080a26cd312428826b203a2611b085dcadb7e6a3dad3939c6255fc3702cf6f346225a085fa3746d592384bf152067102a88928376acaac2824c1f3cb1c22d99b408e4e6c234e9315aa46a522c6144b931a8aedac2a99d84fa2fdd7ae51b6b5273c227c6f1335e3c0e26bb1ce936c6428f33ab54974003b5661b1e98c8c1a20bd04a5057088d070d69732efe3397a06b7c853705bd9956fe9a204a06aafc2392859119a95a6d1cb40000314a8b7eef894875a0ae6aad9c83555a664f1c8ad031fa4f78cedc7a254e9041cf8fe1f2d6e5bbafe6dd3fdf59d06ca9338d352602a279262d0b0c66e3df3354a3401fc13872de687dfd2eab9251a31f59974c1133cbdffb21ddd07f4b46c6a693a9f533dc01746f89c1f924bcec110284371fa882f34f05a1fe4532c628160243903761ea79c124fba83c66c7cd590f64d02c0d08ff78e7ef782dcfea56f4dd2437ee1b71ab2f91ae093c29812f6cd009aced70092b3f17101eb44b6027d865569353aa028fb917dddaf05b5550b40dde5f3b7de976b6ba5de4ac8f9ee050dfba5ed983d611955f2087c6f9aef94ec092f68e77f5acc94a6e5b5a531f20c52809be9f2f48960a152bba3b4cae03d018bdb9ed6d8f64f93f2d86a3bc4731271f909a6ce5a73c63b88e56ac96350e520d8783105e52872082a8e5c4d8df604ac541204f02bd716385c3036f14680d3d04a0e6a175bac177aaf674b1f317743066297d1fdea4f7c7b54449263f3367e5b96457f44bc181c691a009a2146bad168d1d5986216a54cc0448521de3312e250e95056e2c57688b6874efa6ec1016c7b05b8a40f7637f4ceaa6e54ef6efbe9a049d31d7f86a4e577a1f5f8c911b96b4ff9c5d656767ce50ac703357fdd4f8c49a247010f2dc5bd5862157087edc73108fecf664a0f6e86ca79c080b3aa927b0937d8878ea7e261f2b051ef2e9af500a841a4468485864c6d0e034f749fbb595669e452eb27d21507b6dc69eeb698052b547fcd9d661a1b433af8e7ee50747325f716aa00feff4e37ddca6198018119cc4cb3e8b7cc7418a4a77daf7e63c7bbeeecf57fe7efa8f21a197d607227d9f96c9ba7e9964d6caa23cf2189ca89a31ca9c13b96e021aca0fd2e25d42e126c972b045300a1bd97f91a5bc1a1b62577aa562596c49c6ea152bcbf60d9edd814ccc33c199ea73994985302bc3aee3b1a176738d555cb7e42b173e205727a3a83c572fb6f3eae72ca8b9ac74599264d873aa8c1fef7258f1101, 0x17a7bb0eaed7a8686e3206576bd9cc7abc5e973c82f8461936c091089741fe12b5420635e156a02f568327d255b1c8967817a96c9fab1139037b91c1f75fff9487ced680c37d72fbe70de3511f9fbd41d04b900bdbe43eef851d2790b3521f79a9f135a7e28a85fd1a79faa6cd21c8202d6d191c63b27e7571eb6f51dc65ea456fe5b7fda0a7a3e1734cd48d24e75b657b57e9f295f0fb3240034a71afd13c80d48c2a0357498970a8742540b4dc42cdd33a5061ac23e6f27ad2a1719c01b9251e501dd15606ae60d2deb0edb85f3989d98b9094d4b8559b3adf4b2c1f40db9bd6ba55e07d13b21a98bbc391543fc064c5d752850bbbb95ebdcd5386238dfcb07044a7b3cdc6923198e6eaabfdb214b3bb794eb40b22e5106321a186ab0aab611bb43353e9c5904cbc12462c6b42d844fe4282b7f46a37c1e2da03fec2080fdd95420e917b342b445cf229b12070b46b3934fa9b8d0500cbc07356854005fdc260be02c9535925f5bb4030bcdb353abdc99702b4b53b21cab0b2d700287019739f32fded5fa9800e24b09e71d85943097df7de7894c1413f7123a3adca390fb30c23d8642db3307ddb3a4f37212b67b90683ecb6c161287f8b30a91344150cf23c3827ed8c1b96a147d0b39f99c218d3731d5cb07da579f711f84c012aaf155f096cc2a7a397f9ff2314591cab3ee147ea2178db6747d804e18db737dcf8a36251f5bbc04eeffcdff69bc535a5f6a6c20da588ef90a29eafc2e32d7c84fc195a7a8f84f527e7395799b0b3cd0f2997885e8b0a58bfdb04bab20033bfa58c79d2baf75bf01d189cb2cc01fa995ae0844cd2f0b1c9c6142b696244fb302f95facfa176aeeac27d4573e2a1545a3a58eb071223a95cb3f6775f64c959e68abdd784d1826dc465f507b6e736ae4c65635ee7e6fc34a9fec24cc006fa719bc3656c3d8ff7ffe9405681bf9196447eb1b5c0c8b6b9974fbc48d77d199d7b41f666e3263c86d04aefe72829373c0ebe443708c392217ef7e18bce70b0747c4fd4c20c01a67453b90687817ec9f0c7bfef7bcc2aee9c0ebb9db111bfd0501db10d05cf0165549276f1049554872a2441a6050262ccd1c0b4d5d85c651809e7bc691febc8c204c2ecb79230d8a44c2fe94a46640ea109f3225b7a39d696772fbf766abdbbe0ed29e085596d06a7d064eeeb4d525cfb0c0de5c715ed100937f58b2920d56f5141aa173d45dcf69b16c012d92dfc475d72b578433e672dbc3f923b34dbf187b5c55f4ea712efe940ed9d4c02568daecc3f94e72d2a8cf70be3bad9f067aca50c44b6ee642ef0da66c8bae3b435b070e261338a55b2b044fcd371db4aaee8d28befc6a6f8cb58691db251a778eafc725d80daa9b0b79491002289ac5d166dc67f5dba5fa0346b514bcdb69b7331b17cf7fa8e7f18cdc8acdf5c00c3d12a6647580c5001246853ee009a9b0e181d32a53e373e4075c360152cef1d0c27f22f08f2fd70cdb494c101b90d14d25dcfe37e830bb4ae7aea37232aea7426e3645ff3253daf6fb275a84cbd8bb713e0d3228b1c6afc1e3f39358cb0b8807af822c291156c3abe4223f488c3a8bff76d18eecdf2ad2abd0c74e749d49b994e29403fd1b90190432e14b8c6c7311f70f904482a43c92b9f3ccefcdf00f89d80fc08fc6502b14d27bf52e48c13f40d56fd21fb6467a37c7b397e3ea60988a5da404ba070ca861077615ce431c54c4f837aa7c7f947b14a5238b9408fc70735534191c3afb6dd80550d249792d3a21177e66b64b16231dd55bf74c2e8911b7899250a329804ddbb4e4e91ff166c4e5335c2abb3825099de550c47350300c8ec2943eb4aa28e000583375c12479138fc1c2666a7a064a387ec458d21b590caf1689b2dcea0b4415442177bdf3f6cf72c4c9a276aa5e11008bc042606c567f633cc1cf983378e5c92ef222082d4f1170cf177089d0f53d6013f37a5a44ff39136677434a551da3d17056c929d706b693ee101dedc57ae5aa8a632724d4740750de6ab0d9a955a32a6460ba2176b0ffaa7d46bd8ce34ea5cd1d731d6010c6111969166c3ea2882a982d21137e0a94b7616807d98d5af7543a560f31c5e1ed750232fccd6dea3d5c6643919d5c4cd0ba3ce0fda62c563f3718a90da4da4aeb122ad3ce56e987f958703dfdf56e33a0d647a503940322fd71bfad939eaeade31f1f8040a03b51da9611b60ad3734481f3caba657d6ee14835cdec8ab8e6ddceb02a9b3dc3f002913b5010aae91fc68697841b77219278b2c9ef9ae53f8e29d4caa4e631e085d1efd9631d90e1224475e6435bb7d8f3d08fc353fbeeeb64343fd3fb92846b05a4e8580870f32, 0x63f0a49add0c3e5b8e75dc0aa4f865337186b64d10bdb543ed3bd7dd2deb6c8e31afb8ab96a98b4d3b2fae9efc2da8609ff6f29d26a8ed0b4499b125175579e26a8dd7b6f743d1b2d1d9307c518c61d5c9ca5763f6972d274ddbea976e234c276e354b4b39fd2ec58ceda9fa7673ff8b13356ae7f5c22a98c607170ae251060c9d02b9955470f5e78683498b205e63f1815411d4a3168bf8d170b1cb421ff98cd0ed734fe4420e2785877e6143bc6b3da00d4b80e9b9f49900b697e842a57dc733ccb3dc6a99b7d6fa4ea175bb7d6a5f08f818929c3d8b45ba017060f6164441ef0c10a74d36b359eeb133c243aaa38b3469f36663ab21e38844f15e61677eb93c62b5981520cfe7d40e90b68eab0e0ffc0ab6fc9a1b43ecfc0f94f48a8a93481afaf331fbbe844c100e24e539e04fffef9cba52f466d7e43a24207d0221abf8fef112c278ea3191ed85aa9e6016be34e9d31852079c34623e0499d999013989039ea77d67f3e9da2ffd0bb88ff3d343c6b291884ab174a96b251972d8e5fb1640587388bc107727cc2741f5fd8e17627bb8485cb4fc240ee9dab5925f73abbc0917826d94278a318ebf3284bc9e2567f1d992568236430655a05c16dc619277f03b81e7c5fc5173f23d69529f2724eacdd2020c445fc546f8c576fcb9da28e6ca186a5170ce23601b1719edeb92605d55b2235f40326ef0ff6cf3b84059c6fc7dc09338404a1212950e232b20f8603b59ce0f626e73e5bb5c0f9a47d788b3c33695ac8450477935516ff7533c188be993b1039d8dd3c548d1090d64fa1470cadfe6545c0adebe7c0d4ccc05ce4d6160eef517dd22de9c27374b67c703fde7e067d553678ad47e5fa24e914e1b8e99db745756bd6f5ccb4fd65d88c4da2cf3410d9dbd398e0995ea8ec5cc1fafaeed9503d9eb832fbab10c14a8347bb5b6f3ccb65113f3a1df2efe6aef1ff6b8796e4c85b8ac64c090d6f1814cf2fb5b5da33670e90866af57d539ba494f491595d0ed8a353854653e8e4793c484cbbba207da94e961243b1e42c5371a6b097baea726ca8d4cfaf82ed40750d5a51713c61ea6048216c81eef3a95d37f4ef53b4b351c0c7a0f91c3cf0827e841a71b48dcd6d53ddec7f6d3029367c097e72a79ca7397433c50caffb46a021b0fcc2125209568d9b049c1c090ce51a22b51bfb5c6729576a3907f1e64b77a5086818b637e8f591b6bd105345ab7a67578dd3497ef2316af93c4cdd08b6788f1289fe30b999f7c477497dee19ae37c41776a836a6bc9a4c5c22a0c221c11f0d3d7c35a36a16c5e8bb94ccb7951753613ffda4a06c9c080ec16161688023223a9c26a135d3410716fed688f745604275649ccdd8e6603ed5817fae06919fabf135c22fc088ea921ca6f07d229e26ee29c7b5e6a752f47c32d5a1692d452cf30828c08d112c0349668a29f16190f37e3da85f55324ce8aaf897f71a0eb1bfe8e465a4a7db8022aacd2cc27bfa90e8e04c1da381d7b00e7947a5012de9585860a59907772ac798c9ef4d43b6b450c6643498a59d1c8f549afe4bf180e3d96d301ce534c7e096248032407cd3503b8def5d1b5d19979146b5f7844b0d4ef199dd3b7b2fc80a78c533e7049c39fcce331a4ee8332e23b981cdfa51d513206b12e438f2c59da1cef05a0ba9c5ed660453bbaa97738480663deb1bcfb4fef9dc2802852dbf95b3eaab163632c9c5c4f9fd8d65aa7ce63382a9be88024e27cf27ef54f0b8c5807e1ab427a6635c2487f40a35d9e0cd7d87e7481a7e9e023c4f36b6513324d5ee059912290829299cc5668cbd1b4b9ab6ae965a85e02b36569e95685622e7493e12adecb1c92139e9ff967af9f4db88a6b3948584fefdabb5676f0edf39dfa077360d660e9e284bef6ff907a2f4021a2441be1fd1abf889ccb24cfcf97cfae3c2b2baad88a7a1e46dc8d5ca87efb4fac35f94ba50016e8299013b4ffec126e603b87669a1a7bd39bfc58f19c50c502e8cac539809550005a18b14f50418766694c64323105b5db78af1d62990cfd827ead085853ea22ab96c855959330821c9c24623a6cf5f2099928446858a012c619f33d3836b5ba26b05d564c2cd24323c35272afb99258a7861f3f7940f762a5497db1c7f2690a15ed141ad2ac092a7bdf510be27a44a3ae99bd852b88114700b24f70acdadf92fa2716cddb4c474ecb319b29bb145a3291f6a96132bc51736430dbe145ccc5dd7cf33db1cabc67c67e7563ab372c99700c4696754e9a4b68ed9177388ada55cab7f37bb8886a14053af081a2f4b90fdf701eb99f2c322c6caf381a3ef3b25d51a3f9a954518b3cff7c3b81e956dffde4730e65ed5c0201bb15577c3440612b9422eeefa519cf65bc178ed2d23ae47ae4d78486050fb1bd666a03e85a1e1f48b7d6e68b0aa7d70067f887a40f017e1204ebfa8aad6663e7999908b8a82a42d2f86b507e2aa18dbc854e43ec5be1560bd52af262d3b873fcd565b638f1bf34d77d09f575a94019c96cb535dfbe9d07a55869218a9435de362f65a092459e282355515c7bc2b18e1fcf8bd90b5a06ed452b7d8836478bd095704ce8c9e7f8095ec3312f0e81, 0x702c8e25df3cd1c1665a8279047d461ee530c993b9c86a1511c8bb8ec2512cf822a9393d76d7ba10389595eb5791c6495d4e80b0603a1ad91e8b05f60f4092099f0764859b8d47806017c101c6, 0x50a3aeeade09281da10e665c6aa5413a0aa39caa73b72786e895eee96091c9c093451fcf77040b4b6c60585483e79e308d0cd9bb410df09f8b1728fe6b217cb5f6c4527b176ef1a71ad8529c17108308b2500fe18f2a1f0cc17a3f824bc886d947b597a02f29dc3f7053128c546f742028e19f7ef55f90ba4b25302f309a0464348cee794eaf2a18ec91a5fe0280de691f47371a6970eb3350de6ee271f5c76b84ff3fef82dadea443a24605235565937519ea232a708e692892e547db14ccc4dae82c8a73385035e5b8e9fe8409188b1fec1a47d2bf928bf1f281db64c9978976515c87de212c135cfe929a42ffe4240012b4ae2e2da7835f4e68ba7dc03260ceaccc939ad9a070653421977a5c085a9471a6979259f8d21be957b065bbf414a2c10f362a8ab45bf08f7cad8b79e3f7d161dcc0e69c2074c45896f3062693de8af499356c22c4fc9bd74064e15155490766883a642f83087ccd9dbd1fbd47b9dcbf960561a3800f74dcaf3f56c8abbddf7c3bb9372c2cd4ff1bca1f264d853b9e7519db6e7804a0a33408901231d3a2f3597d8081d5144a037f64b52346b0183435956d39a8109e77ce93905515a864a6fcf458696a7191e2108447f54cfcb4ea5864b38bfda90f421ad44f0bf19abbaf01e6e5bc3f234d31e4c082c628c2ba15e390692b7f04ef8d15d6df221c5f1da505197084f6b6f64cf8b1c281df165de4edb3568f0d3f98975c653b27f57ce5f9a1b00481f844aefd1b883a57ad1bba571766342e4eee330e5d3bf8cafb374bb6c6e3323b0efbdff5f7bbd2da4e80a15580ea0b457a652ba5ceb685b7684158407528dda2ca92414b5533dbb037ab062528698ba572a1a7c1afcbca4fbe69abc5755f4457f78af26b6ad14bdfce7182b37095589ae90b10fcd047ed8e8b64e18bb4bb9ad1d5d080b8d567d1673ea88fdd9fdcfbe6b6c78203b5d160b4de772c8c0b51387495e9e5f290e8f4aa914d546ae3ba3870544c7244f9e3edf14e6158a597c2a0703b9b059ed56c89ed2ad384a9a5d03b1e54ed369197bec64291ffdf055126552334eb230101b929a2a80e83f17e833c70f9f2c6c7ba90826c29faee3e47d5e4b69ac29089464c9987570b72, 0x13ee81e657da0f4417ae9fec0ad1ce3be93932d936e5bd4585b21264ea62829abddea4595089f07e308b3d83787daafdce9e54a3d12b39e0fbad74b55ead06ffc9fc70e25f5d102401cc9adde8358a24bd8a16b6643933de1c7938a9eca5b48384462e46c99a4c569527949c621b9eab92e657bf6926fab72beeb30b37eb2ae3ebfde5f4efb1937810af0adee3213fec91319655a0c726cb6a9a6715fe3a8675411d117279d2faac7d45efbf20cab8b220ff6770b707d1961e917cfda530d6721624620b6a07d8e8e0c68159d8f8807e5eec56df1abac72f282b3c9c147ed70b5e8604b220314d6f295c20014816ccb845d2ea6bc31c56736a2e61bcdebe1af7e9a5c5ccacadb4156dd3aedceb9d1b7ba243539db9f65aaec7a149b2e5c3eb2c4b8f2b649c62f52414e3745b3c4f3d53c03ad68312cdc435227f894ddd71e702fd035b66ec75038967fd97c8b108bbbe86afa76567fd8e05fb0fef24bf0c687f1e7bcd557b34103e467e209e2cf429f60c1066e34ba91f188bce4f11877198034de68fa55755a15fb36ca430cc249b68371fa300d4df9aa7ef8748b7b48925cf0d95170b4f8ea0a1ab29a80f05bfad91d413d19707c36d120b4310de267b0f5e0a40421b12946d7de58b95c66a04b96ca2929e3a0624888db666e00dd3d5d257595a88b83ec83e329336d3a245b3b0e8237601db0e8579f8cdcddd3d2bc0ad1cd0a049bbbd1268d4ceb8ba887abb550b5e5aa824453da846a62ba7f21cd7e1c5ff638472f91ffaabf3775c50b8793e09865efed6e42f7600fba30eef8359d013aeda84b3894a0c14aa5b8a5bfa33791950f40a1556b24535d7efcefaa7fff85d44d5dd0e0eaef8f84b4a87a8996624f61cf1219d50af44d3d032bfc3ac060febf3af98cc4b7b1663b95bd9950ae2946be2800ff1625e97017d6af343915ca64425b9d7450ab627c8d7ec435d98fcde0095d68730e90d334e39478814afaf66feb288132078eeafd27935d7f639e294e22e61780cf6e8a984f53ae62d3d63f2c6283b7a3fa8d8bfe04b46d416d5fd8132b05fcad15116805fe7ab608b5c9557c1d3dab0dec4ef99c00faaf1a718310e30753200873c1f76743c46577d2943bd8cc04fb55313ba1f8dc07c6cd26f82cf1d4adc6c115f22687e2dcf4c161312f0ad7fbfcab06a21597976f90b6bb8dd979778b1fd1aedbacbfd185ffcbc16ad9cf260ea0bc9e62777c32b08a3897ae289404fe86a4a9420736bb3b320c36aea1719171a1eda851bad03325a7d1ef9a7384570fe0903089e5dcd7384b3f3957efa5d3d0100dca9e6acdc2a94dca984dd504b6e9d20b03945c3c9f24a9dfd657cb7022b52fb6e0d69a9a5f7d845318f7320accba25f6f171c7f29c8502f0b08b0efd60ea4a2d9b6024b9b864bb0a99eccbb8e1ea262ce0cdda0625de0822fe9477f095373877655577abd012a39f9717c2b2daa3825911c316bcb7322aefeb2023309c431ff9a325e84c479345fdfaed674f26d4fd5b7202ac9ffb8cb59d1280af44470bea72423d238d7284f49dd23d120d0caa698156b2046fe25b4bd386d24d4af783d4b2de0de41e0f58576595396f95f86af67895bb0f608913fe1ae001d162fbdfc198292c1d29c869396487b05a7adba4bbb1cd975e0e1fa6338e3e08fc50138ef407c193e65abc36f2e7c9031e57e2c138c1f91014e01901acb9df92288fdf9fea2e62f9e0085833c92c6b69df63eb034312ac9519c576cee2ba6936015e018d2eca6231b0ff946240be27035131957fa69c99219cab5e170ad02746b98f9fce0b67941482230acff8fdfedc1f62c6b8a4e293ac8837a50b38ae94022ea214e7dff11daace8d30f177f093eeeac1637a7c1cfe1cd31399e8ecc6d971aabdbdacc244be617d115fe68b67c021ffb0fd2bf5037fee11e282a96e251ea4c0a045e7118d97a443b21e929d4bc6a0f244a40d462da02650df7015eb716ab1aebccbf110c7f345f6d15e2b9c46bebee30c8345ededd37e1883632995abab7db1009951440172c562d9a7c04ff5a998eb8e3a7268a32e5240e58fe89746a7a685d53e863312c7cac1063550188f3cfb7c5ea7c5c83b681556af84fa0a8aef41d78e7df2b710ab537d39109759ab1ad6bb838214aac98bed19f102cad19e40d559e1c45a7e7942adeb1f4dfb0379e316b777097329764351fcd479391f09b76a8da31264ed72f3efa0f95bab4040c8bb23ae69aeaf78f2ae44174b6fd083e6bd1ee5f135ec7820c3b59e7802881425e5655b57049d23f0322b2456ed2be86b564b3fd9c1a45755b806b98bfd7d0cadcd466416faa77be46f1ff329ad9f147461eb9135115e71e5e21e92c8dd347c379147f00d68cd081bd525c6fb22e6caa8ae1b25fe5d8d06c33ce910abe7ec642e33f6cc1f6ac131eb213ceddb5ab9942d6e0fadacad589c3cb561052ce3153490f3b576d5edaf64a00986b4f8b0707f03b16c0d8abb905a455fb289d30a8757217d517516f222f630ca7e178aa1c41e4d5fd239ede742a1493566dea3fc78999f237fdf25834b2c87cb3f59b19cd0fd1007c5124e719b58b529364cf121ee06d028de01ebd97838caf69c55769af92e9bd761a825d0ada7019325df7d40f872dc7f6b7d413196630773a2a720f40382cabbd571c5cee8ecb2f7110c480dd7ede9ffce956b04faa62a75743a118c3b69ae31ea6c3852c12e999017f363340ccf13eb87ef7eaa3e38e8662585ed3f764ce7c266e290b0575cde15362a205619757ab190fde2b13cb471fb741e6f21c8952176693dca169a5fcb0ff623e7615827ebf95c0549f1926dc2cf407111126afff382acab712e2a524e53be81f0cf03ece4009b1d78e8d332d70ca78ad0c959a6d9e76991f494ed36d45068ec07fa108cf23603bf6e6f638ea9f55551b5a4d28edf5159ba66a53f265bf73aafdba4337a219332aec3d5adc47b96a1700fbf6cef070a87c393f71624dbb78128ad06a2251005129a7bc806f20cde4bfe311a947d6d717c298da8a1b5a25609d47b74d2f73da6c915354e3af3f995fac4143dde88b64c1f09fc1eaa8235e6e7ceabb0ff05df27c866e3413f3cc1381aed07045fb7c3ab529222209ea1b5088d8bc12d3b2fb15f29bc4d41f0701468ccfe4a75d3ca195f0c6149e6eb6905d59ab6d1a7883b5b029d0dfb4ace0c7a19e7d171723ae2657a6d22f0222d11b6bf7160a5abd6e249b5e92b9a260f47659a7011ce7a03be1b2a430bab2782ad2554a5ccc11c6f3c8445f61d5c7f9a8150c311c1bb4ebb4d508f94954a13cea72f1be185dc9d6a385372b23f41724b8b7403ddc757c0f986a4d957c3b4aeefafd0dfafcbd660def6c3c90bd0fdee028777e94c945d81ed68af291e4d997fe12e77293fe6eceecc97938965b2fc53e1fc90adf2b91b80bf011b302c59b50b3dea1a596a98931b0a0fc5adb3a5faeb5ecf56ea099dcd51f795230b8a89c4834d556bf7d217d64e2857e59c6d243503dc2e854e9ba11980dd7dd6fdb7d205780a3f94cc697e53bcf4209c100b81136a49f0fd342a69679a604eb657ca651bf84bd098d98f501204fa106d95559ac56fd5b09433f7e0d186d636e47722f65f860761a97b897a6c324f47a503065a969b909cd90d94447997fce2ecaac08d74740d6eaf4ff234bba2ccb962367d1afd83f8469459caba7fdd38e8e5ae3773d92f9a5507ac9fb1a56593280440aee6bebe6bd33c42548e4cd65884fbc0725a8c3d875fcea9919d7f965e0ef13d3138b4f19e33316b4d27b82bb820be1fa31ef8e24b48bd0925754bbe1807e8b812a60f07e2094751299352ddfd7818321e1f1b34c2b84fb7f986a8099e2d71238f13e0e7db29faf751dd4540226d8ed7e289feaa8752361e471115cdbf49903bd1d535e865fe3d2092f0eb4a5988ca71b8a24899f6fbfa49783cc4624e667562f8236833f98f032a9e945eed40a8e2f80ba1aeef7cf96f36dc16225021ac7fb9c6d96696c6177184e97070a3dde2bfdee66b3d6cf9836ce5102159bc99d0a28818033573c60a2ae55696a079d3d34c4df6c844ed555c6aca4ec2ef6199567130bd86dff45a02f748fd8a7d16cfc9cf4d6f9f9e2261946b53a42ded2afd4d122aa7c6d455c45814a874f67c1268b33eb011befae67934752a079f99acb7095a6ceb266c77dd9f996f30ede2b16778a668f700a4073d06b63d3e280d550848d5662279ac9bd14206f8d6a578a2af05aa4af8ece63f5e4781c606e84a3dc4724489edf3381c940a09f86922b9eab109282db074b0252f1cd4427edf353da40461596f532a2bcfb5169e0354a6ed21e5dc790873b873fc3e10d76b5c368ac89fd1aced32cfa9562992db369c9886895d1347ddde6823aad60e7b8ebf8b142f24ef54cafe8b701ffdab4cd8e07877be3fdc993c179a8275effa381814db94f6e61b281381c94f985998e1ae6e7d12f389724880c2046c4367dc3ba32546ef13b5de123bc92e0f90669fc690a584ec4dbd2a14366c8aa4ff9564809dab6df5f42022312c015973c738b871f0687ee6d010981ff9ed5e6e1966e641fbecf151f975f8caad117bdb07774ea57767e5e20c84619eb021bf30fc2ffa48791c02d5282f1cb3b3653466a5a215418270eb85417f8901895aed314b30866ae2398ac70331cb92a341a0cc9d0c6e875ee69b9016250b2572e281789d11c6ee29a5946d5d02839e3d40495262e67551298fc1c8bd3f8f22cdde74df52351373d80079d4211e3b8c1908ea9f4aad8637ad45336ebde28547731f515c98fd047f5ad2f117392daf4e492c5d755193c736dba8da20cfb01920dc5380e35de8867191c20e0a4358e568a5ff86349130090594a74aefaf3b62eddeda6defec7769ac5188af2323a4c2b9d3cb171bab686005fabb36b43bf25227e9d866c74202acfa472fccab69becf29ab9acc436d816cd4a56173d30edf66655ff8cbf0e1626b7318afbc7f801bf80666b9a2bebade5c904ba9a8592e0dfd75676cedca3c93bab3bf7ec470f14a347c5aeeb0a9c262017fb3380439a79e283fa2a544d5197579e60a84ceb06947c0eb77d5d36bf65dd4c1c97797bc41d74f6a8f26fea192211cc773c0e70e897081ac1cda64eb54e2e32dfbe6cb6a5d54f1f7dbb7a2516e723d5153e646f240eac11386550a2d14619a93f2b4c245c9e32258946c2b528a60a656cf4cf85cb663be0849ed4637eb3fcadf0d004caa1115563aa384193f2beff0093870ba673b197da348b05cdfa9d0c9a006ff94a4a68d7c7091ceb79c176d4d4ea9285a217472eeb3081b59a6976143a16caca15f5e4f357121ad749c689e8f4f361f795609e3e76195cce9148d0b95e96ddd8e79e4a6c71fe2c0686feb84749d93aee24afa5b4f659842f8425c9d4cf21b15d69da57bcf4b8e6569a4457d2900a7228001b34b5358082672a06666f594d551f1680d19d5694e815799256b466189e05f216db5c0f2241c9c778f1ca0e71e31ccf58bcd38408184dcf3887797af51e04c37e54e57311197f37ea837670876a8e86525fbdacfa73d971b8c13bec734f93e48f6a7634a499accd1afc8c507bbfe998d2bf59312db2d1298518bf66d9b06933bac08e72d087f52040d4b45327a11aa12b5f7a2d818435bc26fe76b08caaaa52a7ff7e81e66d5f4ddb34492af28452da02d5a40f5c609a60808e9e32a36fe2fa92b0877e3f77cfa8e706d5dba66a8403db090bf9d16958595f49fa993fe7e44a42e036f283f17b11bb1112f2a1f86b796fa6e303356ded8dd4b8a4d234f4d90090f9bf7d3ee349a79390d0f0291b0bda499018d0f0c2a123c2bd3cea47ac50f99e7285f19b49b7c145413f44f07e127dba77bb2b3ec6846c0fc3ece7e0f40819cb07f0b5680597fd319d1ee89d00cb3ae15a6dc2dc7f282017f83d39a1e82000fe8726b436cb2a5c5e08c0a7278a5f1b24954a5ed2c28401079061a1412c0b48ff84794955feef45605b7b50670fbbfcbdd17dbf70147cfb63290c975cbfabea264f32951955962a099f8ec62fb09666b6aa2777d437b568b802d7a924113e4f86cbb69b8cb66d37edd93b3d3e40cb77e250147e3f84385440041d2b77a206aabb923285d69ca7e0986bee5fcae14adf0344d9b9ec129444900084cbf2b7a8244df3a8ec9c6a65332c9917f09a41d1db28fb852bef00130979e9ab7fa7c59df561a2728f1cf052d15e0e56c53db1fa14e73c71441eaaea8ee61791f1b9544dddf132c4bb589b886dae2bd6863c944771c83c6e5c52badc572534bc755749cf67c242f2eb62b32ad17785a64031b2384196325f757a527c34f93d4f35983927b9ee1bbe05a162069eb52fbaa2f3ef98456b7977a2d35f11b2776e2dd3fb13d50bb50ace289867800ddced1357a72fe5d8c145eb8d5b7a4020b42123d1f0087d24cf7921adffb100a5d3f6b862c20a8e904e4720d98660b9fb0c751f47827a8e9683ad569e0e655e3f3d1d98a0af35d5f30e1b5f83e725a14042aa712c789bb0263da31ed9e0fba818cccd11ac180ccc98d39064e061cce8c91782fd88f8ea6cf53699889beff64519632f0bc1d392ba8fcbfddbd72d040fb462806057f834fd432c473b51f3bfc85c243447afe838856c4bd741c9a8f076010c3b8e0195b8941bbb700d4c633f2ba95ed7d779af3ca674bbe39baf5f1904c2a585392477fa2c8a43e0b8c2cc04f4fabc1d01aee4e5f0594fe0e7d9b959e3022d860eeb86e3c5551957ffea01f3363a256b6a3d89e5049e28223d9ba8390b5be326694db13268b92bc55410420cb89d9cfaf777eba659ecc24171299769b6899de95dcaa8155dfdd3e7a67ab644179c679662950fc8a57bd32bef8c53e2ed736b540783bdde609adfa16d47c8467915f936f36574addac39d091d0a69ac9fa726cb6bdaa5e3c718b58bbf10d882e6d56e0cd26402dec98e4eed366a1544c017e0338382d5ac0235e4f724cad9e029292d13feb6a5d6fab652eb17be8f2669615ea94d33ccf6b33647f1e7fe379433bdd204447f497f08b5d5c5921f69bdfee455dc455536f6972cd044dffb3e14e8a6b775e3deacc43d218c095247bdfea2e4c604f43d47da0e6ea078afe994db971d4c84cae292474d49b00cd4d379ed852de38d7596f20a7a0f9fd973668c7094c857d94095c7fc9447bc9622f73f6a66174f986cd8f50c113583ceeac26d961394e85d8ba73746a8d649a534a2d9bda05dc61fd40dda2b6e7a8d838ced01fcd22305dc9059fe58205388e6c13bc34052ce3958df0d10375970393a030435511cd32a27868aa4fd3856ac3a939bd4d5dc0639c94131e357e81324cab506593349287f3473b816184208f8e0c7dc26e62f4a1a9c3ff67b967ba63ef40961f5c64605705dd336cb38807a5c568dd8ca490caaa34cfedd8de9ecfe218f088d07021acf5579c44709a109bba0c159256fbf68c42cc6678561c9cd300acdbe2f7a4392ac3c214a187ff6adf7dd7fe66f7ef5579f1150be4292cfbd11ff48611a9830302a53763300f7360c2875f0fa9573a761ef63acba5d68f8107cf55983c31a26975d628a27ac91f91770be9caeb5a2ae6690c6e00919c29fb89ef36f81c5da41954f76d7fabcb6007f4153236f727d126e14fbc5b69231210587d07bd0aa3758c7ea628210ff62633a8f86ebf29723aa46790b29d116d89eef650c181bda1421bbbc5abb2ff7cdac239db35ed071d7414ac48bff586cb50a540f0a2fa04bbe080e338f016bbed267cf6063b407c4511dd1d8f4b2b449d878fe25767818227fe84e0f6c483f934bc8a4bebb890c483d8f1f12a56601d79a2b46f13595bdce49549de8e6f6cf43b4212a7f0f3c14fa833baef0b15c04d9790b5c5b06e0b8da2e944c7c723da06cb415763a7916becc42688b0c804a814beebc52871ba35524e5b8cdbc9bfd6e8949c453c18feab13923604c555facac20dcccc740827895b0ab2d5081c787626f97dadba76f26b1, 0x1406281a5a15fe1ca5667effa0041f6bb6153a87badbf8c265e33065db631ce00f0107147ddfb603f8ff3e17f8b056efd420757bcc37a518eac321b5e8eb8e618f201d434fdc940f1ec94bbbf34ee7b1f647bf83e248b02c7a60b4b99548d451ddc16e83386494ccd93aea052f2f8eb701eb46101e4, 0x7feedc6092710fae0146cdb250727e4344eb191bdd097e3f0a4541e1a54dd7eb3712a6aa8bdaa5d9a46c1a83f63ac040705243b0ff6699c68f4cf0e086d9b815aa87aaee2019492fd0f033851038a29248dad015076a138cf8af2183282c2fb65f5964c7ec0a863aa7ecc6894397f44083288010147, 0xb0089f7f578a2e67973c514396787d90dd75de03d349b003d01ce511b7cbef1d26f2b4b98eb539949bd1e7ee478fd74cf051f829c37ef44f6fab56fd89a5a221b9b318bad9c58368f26915f77bf44fa54bcec101a4, 0x311beb3b1f7f43b49efa5f906952b44de1cf163fa3d4765848674818d5fe584fa776b7de2891b932f92c92837b2e88438cbeadb5b3b2e8edf35daeae001b5a39012de3ce5edc852d792ec8c666bf81f6d96ee45d63301753d93a99eafc73c474a560379c7036c0262b2e5a4c037102076b17b92388051c80dd04d5579044e2e77b5238bbd828adf313b8bd12ef19b9d3a1211a457afcfb88015a5c4f71cc06182c47063d16ab527970ae9ebe808325fcc9c4a693088dcd1419d939ea0dc246fc7931bd83f90e23bd1741f0a71529129f0af6b6f2dda3f5977fa5b8a17a3045edd23690866db2cb5b7148e7fc0e8162359fcce3e999f4be0ed607241a7dc707bdc6020423, 0xa4cb1215819ba22666250a2889f825c46498039fcfe026f7a1627f21e7a1ce708dbd9617c2070af74cc32704a9e63fa21beb8c45470de74f38ba55bc2842746b11c12d60eb681512979dca62c2209a9ba5f2d147f9c7ba9761dacae527293ba4c19337d8cf032f041144c517d86e4c636ac8c7551435c24429234d7159fb00a6c691906bff2b497361b819e030efe6f43277d06892a03b0a3efc660863845e644f6541584263477916f7a75c3556641f4a5aa95908acb5f81dcbd18118e06f355f78ddb265bc494b7583cb2cbe4ae2649866c98a06a38efb3f896072ffa73ff3013eb44dc42edf6f2c556f17c27c0afcfc99081d680e0833fac4bab7039678c6f13b7fb81a40974d6ba10e259f05acaf31bb80e92e8e605ca8ccfb96e89787bea7a438c58d110481edbd7000aff2abb1ade61d6b3046117fd446b24c2b5da91eb44fdb2065a1b0771b73e31d22c9c6baabf5ed92f648b3fbe1f52601f8566cf96ddc0443157ce022f828e7475943bb6c29986c265600073a21d85071d22ed46bd7fd0aaa37d67347f1a904e95978aa8a04fabc3350f6c0ed9deb8dfe021efef1ab00306bafac2a33fa2557b3b57c8cf973aff9587f4c5a21dce13fab89d39d7b50d18ad28e6773ecbe89cab32d3391698463b59cd395b3449a4cdc644eb311dd19073ef5768975ca3fe64678133c5a8caa3af5a6f67ebb5527ec6d2127639b0f92b69c121ea39c69145fbcc76eb80ab2de2f4571aeb1598faa0e15574fd95786112420907a910080d01e07b3b0fddf0e5f5635cb2809ec876d74662c7430c903770a528e8de03e9a9344bec95ceb55b965b997d68b535b2d1cee2bad0fa495e541c2182c80cb7966252800086e96d8c1142aa1acf6a22ff0832, 0x1e4daf98241a8519e241bfd6bd13d335648bf6265b871b1a98de4e6f28fea6cede8dede13c055cb1f53fee349231ed928b526e1562ac1d18ca9cb306ff7f572dde9c7750d5347aa3c95292a6296a6ed5b62825c1afb33c8225825b283dad6708101e5, 0x11201e80ed1b8bdd472e4234fe4b3bf3f46e8499b7a833bd3d6f8639e40a9ba06ee2e1ab1af242862b290cc1b32ece22c57dbe04aafdb2d8396b7fb81fcbf6e203eabcc5e641ff65e921f829bfe509416df76316952a84d83023d7587799e247762c6238df720e4a605e853c2cedf4a16477511bd39ae813a73fa8c657850302d192c99f9984207d8d8c281ca907a66d582a40d10107bc661fa7b91a089af5759fea15feb3ce029cf9191b989c5575f06883e8b024ef675d2d9d567598cfe977ce759618cfbc84bb7d72203063fda18513bdf22456652b1b46641cb769cc3827ac1bd8d4931ad80b431b87e817ed550d1da0b366fbc4d84e3726ea053cdd2dbb6afcc14603a8bfc92d4da6cac0314bdc084086150ead69240c58b1573eeed3554e39f02374283c585ef130e48b588f8ebf94f5ac35e0e5b485a9cb895a1ad33b2e40511ee45ad88a628e7d05b5221293b1bdc371cf42b1f3102d04e0af0692b050a17fec990f5a606031b3d5d930458b46a07775054c49541f44b51b2f10a9de8dd7c73698995393c1e0791765582d696b8939f8d470237ea8e2fc80981e62e364cb02d8d6a7d4934181572e9baf76eec453ac4c9a25570bb846f6b9b88637277c2ac5da44366946c7e94faf8ebb56802b9bb16661a3b9c4b36018e6d83139909eea4fc7d79cfcc15f57d6402c3bb6ae4edd62e5c6d192cce0f6a26c9fa296451245c0b19375363f994c12ccd49de6af72bdd60b070938879ae4c42f7719f9de7fd2bd0c9d6ae8aa064d5d1882c691e570f5fc90ab500c3ce46bc1126b76db897f1a78c29660b9a0ed1cd2bc546661b837758ecdb0fdf151c58f1772711ce9c7738104c99edd342389a36d0fa6cf7800e6720e12d39953829e0cc83f590208573a12ca198c7b4fad2defda83c1949d688f2736535bc9bc954b0622e1c36ddca4231f908f0fce74f3b7107367a7d2a30491a676ef1af3f68c12259b624ad8ad032b47a2dd4848eac72a411f29babcf1dba565de88ada16e778c87d19920b7b10666cd0ce04a425e846e238cbb5b79fa4e343ad1ec2a6df122181ee6c045626863854132400404355feaca31b9d33bcbb29afeb54f89b290498509044c3bcb283ef4a97bba4cec49408ba0fb24c5e42a150d4e8c166e43304ad93f70ae754c17d506db5deae4d876755535c52edeb7da6b3befd67040de74d6943094b418cc45c824eddf53ef618e2903c61c98d3727d3e3bf93f5c80492b4ad448d90d93e1f32a33f2e50fc28a597c82ad99a3b33596773d36020ba1efd5c3f2cb99aae707c98fbc35221376c6e07e86a7008639161c297521229dd27423645bc256bcc795892622ba8937c33f8acef79bcd857468b33587c5b5da988c17143ad772871203e957925083237699761bb2b1353792a42541edb5a54bc790c37570c275d1c1a58a2ad0bae24e823213ccb4e73674e2a34d7594d342d1c57bcd6b919cdcf72990135e35e240f96e83073a303e402908381a688250dcbb1ac1b5bd0f2939a1dba577dc9540811cd94b21e8d634e9d3942292c44cbdc5f3ba01110e26232eacd40c3f01ee65ea06c36d33bf8d440fcd825fd4b735b1c27cf6768c2087ce4fee40d02810c954be2ba3fde83632eff33c3a020c8064e0c01583968227b42ad18d4b3fa55dcff688ce051fabd82687f2fe1aa791d6919dc3252b8cce1f22bcef76b2549fcff85eb59802628f712403e80b0f20b67246a5bdafc398699375e25753d5e042096e9508f443f6193e9fcc463084eb6cf19ce92d3785e07f0127f178a73087008f4c9ed5988601fac9a73f11d68930e732cd735797cab9e0de3e41d90b40457548a28bbcda4c602dec9144732c342561efa9d9340044394bc2d437087b49af03f23f6c3dae3ef90f5ed2c0e96d893cf130780195d51060a7fbe0e4eabcc022fc86b672835dbb9d7e3c39793960b789178c05c4b1482b950ac7ec08023215284e6e7daacfb7292d00073be75c2e0a7a340dd7b0433b7759615aa5e25865e430be215572427f71d6d65db01dd10fc27e8d4c337845bb9d10799d73615c7e1de92543b804f1b9334c292d91a4f0d26b65b32997bf4c20675773bd4470897f94926c74bbed9ef65494c5de7171ffbe587a6a2d948e7c0440f3788321a91c2e10ef319e0e446f9bd946cb7cb26f81113106d1bf78890627563dc7d0390f5678481c78c171d224123c58f48aabef46c737f58dc37803ef70c18c6787fd1a8cd80aa44af436352dabb882c18c9e96600ee5e09fb93c5f7f87e8aa8f887c1ce52dc223c8a6c5588b6e819418104e764c2e4765c92fd4a867049b531f78e3f5e7fa695fc5c4e71031f4eaae8bfb898ccc7b006387deaaf0bb2cc73d2ab7c94c8f7d19d0474db72958c0f090b0875f7d5b603c6f133e1db59d9fb59cb93131dbf6dfa6c5b99bf79a342ff514214e86fff62e7e9b34c594605c6680722c2cff9f935815de0331023f4da81bba9822deb42eb35c35e5d902067aaa534568dc96f69db841d890a570776448c7ab665d3bd5e707b14ec2bb4057d831c8eb32b1227ae9d97dc86b076f6cb6b260f40791fd8a766b92029543eaf6e448904da3bc3a09278a596b65a6a7a76ab855d3e2e2909a452bfc7c737495de48b3e9fc5f2acfb97167fb7a77c8a59ff6ffb882b6ec4ea578bbf21a01769cd13e341938e8c1d7d42533a1396cab4466f91513efffbfab1c32244cd596b92c5f79b773295f17723e577bd66704e461119471cb7625f3c43063e1a52d376c130134b9af869793447e1546b894e4fab7b8a3f7b592cb866eed7c7e1305738423edd67188d854ebae9ae79f892c118126c675b07955ca4393ecbbebc0646f20b6afe95e9e642f1b8c62bb5c6579e5cd39aa3907aa4526cb809e01df8da6b24cea948fc97243c0458e411c3bb91dbf1b1e9ba11b2adaf8686d6627b718a142035082c772765efef783a3ba03bba0dfe08f6c0f5ed4dc43bd94ade43d89f544c784d0c4bd31e5ad764190f02cd4d171180a5f7a5d4fd8ef358e8b4208cf8f3e315c82ae08e03fdf55099da31ad202c5d31384f3a40eefefe7c093aca868667770968bb647cc88aeef5a197886f083927420f8f35e3336fd326f36a2313c07ff0e9fdb50fb5c735de44611b5eb3626a739c6e67e289fc9da0f6b225e8782d72973c38e29414d4f7488dc1c7f98073e5c299c96afe9332a54d57ae0642b0c4b0d269eec336a8ccd7655dd24a1a10a97f3ab57e53e8c0c76f705d000322887cbdd960fc618a7804d68ccf804df4869b91a690d4cdf536165ccded7791c9b50fc999c1ca83bbb0e37f2d73999cc919fb1540e3ad4e8e668920de090ecb1b97f3e17e858628680d8aa61c05a38c814db93305d6035e479fd1de1619e268b19b222ce911bcedcac8bd3128b529cb966efad4017c002184be819ff81d6e190750116e1ba0c375daa3dc099dd251fee50caec5b97b54fca8c8620ca8e562f7054ebdc5c5172f47626a06b83e177ecb2e0fe18e7ae813d7f18185f6da9b02d1980cf47670c0cd414ab6b10cf043d777fea658c70629a9225b173860eca14f4c32f9b64a63dad7e6f81ac186e36fdf13de2dc834d0b69671179462e911fa04ccc8487d546895ec46fcc9b1659af3fc8377f75207d6006794b0b0f5520507bdb12580f3a0289387c77bdd88c42c0ab07d7700be553281e8b6a6e74c58edefe7144f3c875b4ae99ca986d35e9172490f254a07dfbce39f6429a7a4553eaa2f39848e8c4df33e8edcb79f8c1efd216937a56167039e0ca8e8d10094e09b0039b3c7e0c0062440d2e2577c9cf4337256f45b0896d807a9f825c2d2b934ea3279fd9497b8d99b97c580d574935f2d63c1af2e753007435f8471b4fa66dced3df4d59e9a9219735e8d078912333db79050c44f8ae3de12d4d94448e8db5177039163b1c7c9b07f97b39f0a04ec96c505e3e625fb478ba4e41bf7d302de55c1ab63e4ab4f2f6f77bf142a09fd84e77d2babd24427b2e73fadd4f18e7e91f5ccceba9a637b94e045b1238d647fd99dbfc7b5d60e1d00f05e894439987aa03b2ac13be8f9fa72c01d0c1bb5c60727713341d588217879e191c0b1ebf6a471306ac7932abbc3bef84d36b7293bc58202c677460a7e11091119c90a7cadb48201651d254b9d5fd7269305d9eef9df272b939518ab9ebef12332007a2d4c098cfefba92f59e8651dc4d891f2e64d70d5f84d05139e8d48b9ce1487a85a724c9b5588126e6717c8e51b55a85a7446fd71730417cfd448028edaaec93f2300facad5af7eb0a0e50a33f2dbe038673785b22941544732cc7b3939c1f5d3310f37b023d14a3898ce2c69ff096337c6a93ff7b913b64c2ed85a531391d3cea64f4b94dea1af9c8bff36d1a535bc992a92deda4dde32ad9111e24313933a2c04ff8fafaba4c23a22b78382ad06c105194fab7e21ccbde713f3c798817d65e2b02e4e3e603b2e57be8c5078f2fab223c926f3aab1133806d1bff4320f5a290671ef7512caaf8987894058602802773dacbc52c6159f67ec77ed939f492d0818b7739d32d6f307ef8cb0be509e17b77bbae579031c1a1c74b15b6eec064b7727973e04ed1768321a2ac7fe1eb2ef7c29b170f7650c1e78f05efeb5e29bc265bfc811a947d0d0b0671df5061215f3c225b5cea0709fd084da28e51e9ffcf80d45bfb3e20167bee09002ec1fcb62ef865922d1e33069fa9b7e4e07fd172c429bc8d52b324b5948f79819af979a6bd375f6b2c214f81194de35252b39f97ab9465236c2162b21640588ec2411f4dcde5402ba6a4561a08393208fb6a0f2830a9fbff3c6b5fedcdcbfc83b69f1c48aafdea233ca143b9e45567515ef11bd139e381bc22628d953651ad53aaba67de30a5c8c6b67b86fbe4996a3dbf00dbc7db3b293672d8f61ccf160fdfd121d36a20ef62f1aa9a9cd9b85ee6e0bc17b114713ee27e9531ed05788121adbe35681a755c345513852c5abefa820a8fedf653d2b36c3346791d5e0164e1054a8f0526ec86c7bcf1b9555c7eb8ffba3bfedb29d329fbaeb63a177301ab7c6778f8c36113e8b9cc1309822dc0acc2a0810ac7ad3facea42e2d6923aa35c94c110c2378b95d5ac4d4db2c2c43ca599157ce65a010105439ec0797e65e36f36b8790eaf23fcf4dda4b2e5fa8f61ed8c3f9f0d478c4c1b731ef9f08a27de200f6aa23d058354ac42c76fab72994f93f0b66a28c2f4e0daf48f81395a92acf72f2977b728a56bb8691d46cd5ae12fa6c87f9a48e18bc8198ff18e25272157188aabac75abeb94fa23ae5ea0d1254f6e13a40337551264d76e1960e3c8ac4adf6aca9952a0650014364bed18cf770dad1f1bf111eb7c89ca85d3c3eb2a3564386269dc0b61eb03c65c250a308544c1a9fb328b2bddf53324cf6de9ae0942d422e7a2f6a26f8a597c8cd9364ae4dd8a4d2c592e4f36d1ecf32d5d91121d1c36de5b2d0efb3e52653b2d40ae77287c10079aa569884d5eefdfa299b7764e54a783604b01901d89fcec9108caa11017640aacfe58368e1b9809b0090d69f1f1f2968bee32a15f5a5306a976552c854396f305d6bb91e73814b3d6578e85de5dd45b6a81c83b6ac27a6a2c1f120d9dd3da571e984a54dc6e9ed0c33f6d07bf6e1bad02b3702d980a2124e1c2f9ff67aaa62a6f8b70af3bfa39390023f4719d88daf739ac226f420334cf78c3bf6cad74812fe060e1aa1eca27c63c447ea7e911350b67ef2166a19a0822aac6de367519d5059761450a824ad8ea8f2987891f4a38f16d2d97047f7958cc53169373d923a09eaf1a49ec6feddf71c8d169075aa8130de79bb424a8bcb6d093f67e57da3c87dcf878b8c4ede5157e7195830aeba38521af176bf9f3a37f6e60fd291be34cc7fbc6ebe4f24650516339d206af6eec5e5cdbfb75ca568279e7dd0f92c652b0382391bade5d488c44c851a6126b37f3fcd0e86a8e7be6a808a6fc0179fa095d9507890ce12133793707dd943ff45882cf5cefee19093d06fd605d42259baac5435cb1a6e5c9d872ab9714e1ebed168392665402dc25fecfe6171b5a094f2499fecdb6d691f173f5ebcea25aa2a9d866329c5afa984dad66225245f3e6b4552f730b6be14f7366e77cf749e8ebe3e9a4b7233823bf7a4fa12dad26c0e49121cbe0e14e998df4abc53a0e70e17088db0d3d879bfca281517c56bc7e9156d4c9d708be6b6f77bb37b4ae4384f774fb180015102aa6248784fb63af0d23cd28121b4e32f465a219a238d0f5e0e9b3212f30f397154ed50ed5c741d151f90ece7b91a22c82fd1672f1ebdbae06140f472740a4f27f922c8050d2f8c675e09211bd9139fa8d60ea512e56344fda1b874f12101725728583fb5b03b11010d756387d5bce0cda16880635006427887718b43f310ed99a28c01a52795eed785b8fe4b24e8d359a261527979c8aeb30bfa08e7c29488e3b93a04b458fb2f2e5f5d0084e8d15e1de79e1c36501f7a40c461adb1c437e79263518f7169bbb126ebe3763cf4dd32419f4439b47971135b8f7d44111a33bd52f24b3bec50077c8edc40dc062b9cb41e02e980314e81c785b9365ac3c40725381224ca4ba56152f829a6e28d8611a05f41fd58c73503ae6388c12c903c724a0ab28643af2ab2fcaebbd5970c74aaed96880f9d09e63742b022735b9c3dd8a3067a4ca3f371007a621856b30344a8aa4fa671adc9be15198d6b69452c8d86e6f8da1de6adf2e36a0915fa56a2aead042f6779d8b27a9e329e2a4f85180c6163eb4c2f7341e41b58f4fef737731c6cba915d8688e8c77c7a4ea989b6e273e5fd2cdbd9ad3a0332d47be73832ec735f147464d56232cd4d9470ce36182251cd486ad7f4058b49009099b238efa669e9d07229e7b24d41d2e9597afd6ac0c40e0cf9b1845dec019a1ee30d80be4acfca0f3ac6052c02819fac18b55a679e0e41d41e274e015f26013f59b4be0ae0acc887f2113225b069a52783d3e97b3acdf1b7e7b0a9460315aa4c24aa45b1fdfe5ab2716e00ce261f6c9e5e606529571b25d7567be196a7da054bdd93867a89632c8361033c537fd6543007f14980bf84dab9ce649bad664d483f4d9b1ea1af0abfcf6877749b4693bd3a84b50ba5d2bf54e8df4961c0e60b21046d13fd6b1b2dad83980a1b03f45f458f551ba1878f654eda1590acbe8f150b323730626e84c6c2be88eab5e649a4d3b988f0aee4b9f28976a40a0624881347687d20d4ec0b8bf3c5f6bcc1d4f64f461b5e7ef982fad55e4f1af3e0ffd17833c9c37cb2233762dae4f23707d31624b27ba14e2f43b6ae8cd63dacd5714029fb6fb4fdb7f33f2cd6867b44ef1031f990f8bbf225b180fce7c9dbce19be694b6ed1189617de1a150aaf7bb17490879f6f377e667f8f87a1e912f724d3a789a873f4fd2a2a94e150186d90e8bb0e4357e1beb3d89ac6878cd0cdc6beff7728826496b8561552fc21a191d285f59589df83c59745c1159ee1dbdb05da9e2bf7d0d5415f3c6e64c00fcb5b5dc5e8d381187e2fd913b942d13aaf88c44215a2f71320283c5098c1a1598332c0fe8ed2b00ff47df891f74e95dc9d5296fb8fdcac3cefb535487790ecce8b460af62ad303964c0619001743d8bdd05d871ce53e961db078b52760115571a4fa8890e610440d386370a345437bad884e747d33e4b76bb685a9459d31069732a0f0ccd8412e6fa478be8542f336a2a9d3677eae340df63e70dcf0fe9df4f6d7f861648251c54912eacdb0b15cba176a554ec03fbb67fe630a15cb0f0f49fc84757fb2ede6464a445520a36771258bf9d2db8be2d7722f4a33db1aec0ac8032b7f7440d31ecdd552258011e840ebc31b78b607e44b22f4f8bd4d74405af7cbf175ec5e939a4b8d68f81263d15dd115f504ba6e6ce5ca14eed90e06d5a2b20ee67f1893c72347647fd67e4732ba023ef72f3b42091bab4241241b6a2657c50c1d6c3a9ed774455676d747f4cb8cb293e3e182a2c3918d43676fbe67395ba5df05e808326fff8579742c7046495613f9fdb8b396d2f1931, 0x39583b9d53ac4a03bab9d4dc3071e02924478bdab6837b551a550732ccfa75f564cea7aaab9e49d86c3982a8760cf580600b6, 0x1de524d2331d501c720db8fdd5ec3af1982c9757ba87329924230af178ee7c8ebadc646e181b96246a524945358788ee16a4d82dbb43807edd826b3dbd5d46a93cbbc9366ba10e86ca6cd1126d31b2c7da1052f41d30ea87b71443a843fe544d284bc9842099d08fe9b270830050090c3b84a4fac6c65fae51260c63763bb4cdb7c904a4e989373a6096f662f470fab5b28b327797f7ca6b88ad26324ba7801d470cafee2b6a32e8008a3312f6a65b52558a9d777c126cab16c8d0f43649e2b887e422cbfa11e287404eb982b22bb48460e9d992064d7cf3deaeb3e27717ba23d3f39a2abf59e0816902b2e6387b75fa5f52667cc2c5d1e74ae0f0dc697e1ffd5590b736761a3684b615755ef4c689956e62bba76771c73536336dddc184c3bcc3fd8a86df22e19f0d5cd75388d9afa681d629c928902027ad513c7254794d8abd509f59cc72a8bc9a9636740b2062d5e4ada1e25c628db78708bc4a4930c4293ec1206991f1cf58662ab0632743b9643cd9a94c0221e88a00a160c30f482ab615b880f6d89d9498e0f974864bcd5eb09080a4b82a759231a2512b38f32ac6c16f46dfd76235e421bccea6f20683783c0de2daf6159f16fa7c3d855c6aebc8bd8bda2c4b495bb9667d864cb466a68ad8193a5bd1094e571b941bb81c4f2c30799dbd931bfc83814785653c542c4909190a4c3f45d85d11487e8919641150482b1b543128333cdcc10c09afbbeed6cf1e84c862a22d56f655aeb808b673192d2e79d77bf5c19cc857158807bfdc7c3ee4c1fb88ef673273e17df5b01c867df23615ef7d86bf8f1092280dc9b64548274de0153df7518b2f983a3e619bc67b4ed54eab3a2a5595562d35e958fd0f4f1652e83189c9438f89bb5077e40b9f3084305a6cb6c059beaf5fb549281281815b9984cde0c80000979d6fbecb436daeb27aaf217dc7c656e0cbeeafb8e90f236aa32c30325ac1187906ca39c5df3af42e8aa71fc3664211bc6811bf389d79ca7aa42b5eac470efdcaa0e3d5d57bcd6a75c8c291152c67261875db5f0ec73657eedcaa5ef7b730722589e24f5f07d647237fe4c8f42adc366d63b8afedf7f484230a270722a7820d5d2da591ba1b690f924180c5191d120052a91d3dd1bb03484b0f908006ce7a2e48c1f12feea8f654f6c889be1dfe4488591e4565ee899c94bcd5f9ca043287baa52c3bce9bbee4338ff18f7f9b260cfb11b54a7d5449c69da43f4b962e94b7910a7d1b3aa5ec5c549990009fb96bb9e3ae20faa6d92de50ba618cd6749890ea1aedb043e66f1569eda1e14470122f140c996b3e9eb250c8cf3c88f946456db59c43b691c92eab29b671b78976203bce4d71bad380ddc0360abc55279bc5916884bdff7c282789727df8e0b248f5dc8134f146193b1b1e890265e298ec424b5f4955e0d9962d48aa60d12d0bc14deb86e456faccd47be6da8394f1a1d670efc2228f29fa41deab11e830079cad29d1d20f35472e9a4181afc184b7d1fc8aa14a4cbe1161ee1057a947bee0c411192aeae2f1270ccc771c7e90164a338f2101181368cfe93d98e4bc05e68b351ae1260e0d4a46699ce7b895120c122b6fd0ccd66839651f3359d2a42c817b09fa013ad23c9a6e9ce3734d5b7a7e3dfab48f494db3cc005f96172dd264b5133d5b82fa7cf30a8fe4318ff1e453dfbf3a5d9c5e84a998869183b379935e5d784dc3da95e79dc398d5d869a619101feab8fbf8699208ac58f1a3911c8bee5150006342c20fbf49737eea481c3f65c788d2f0fdb4d5c42f56137bab8cfd70e38134cbbc42ebe24c233e420a82ed141926b38e832f6abf5fe5d2b28fd49c5651bbd3ed83f0eb0b4d4fad1b1ed49a3bdb5eb5ae9481aedacc201593c363502a0957945b2b9f06d8a9528807a53910255b43af4537c96abecacc1bc9692e0978558b276033015dec35207590240d566db89da8b51e9c10b0e86854caee5df3fa2509f0f5ed93710015e94b03c99c21590a3157fb1fa29b40388c1fe701314382de9d5b47667a0a5e9b34145b77b33fb3a3dc71fed437687ef820878d5d00e5cc6160222b74f0a4ac2d02b0b404347a72e635d24dffdc6b2a6a9765c3bb1034257136dcc909fdf1488442d1a9d042eefebaa53849b9738fbda62e36cddb18499a1147939b09ab05c927ecf1d12e32a70cc56ab6fd3d5418980cb2f85f3b6644f5911d256eb8a5d5a846ae72a65bb2c8c9e55695c036437ecfaa099ccd93e6f28db9d15ec584900effc4439439d813b27b9358e646b0d07ae2dee2af27ff29ff5a233adf67c3798345e42064f01bbc5a0472e93e313e210c2634dc106c4058ca0e2f2f683ce353291380c8267a91759bf7ca3751ded20a4325b452f90e5483f777d7011c5f8ed1a9f7c359e62de4635359de87cbad1562ea49eb2e54c95d15692d9df5ca3d6de3f49887c746f703cca6c5b215f78164c95d3674b886e3aa0f2724fe277910314d71d44445c83f69498bc9590228e3327c12cb14dda9bdac77327aa67fae69c63de40201bd7d2741eaad051b45a8407d97d9518673d1a4140b00a8863f70c240525f865092b02f0ab3547ce533bc061540bcf0487fa754d57038675a620053a8809f749a87fbeaf0c82f3a8fb2acd3e56d70b6fd7cd364c1eea6bc1766434271a5296337b36986a42ccd1b76af5bd446f05776dfbcd7bfa961ec0988ab3c61163b3163d49723f921fe6251ad864a8733d798fde9ac1b7bd7b1b97ac44ec934683fb41e5068ed8421cd4579ac202ae75f850a90844c00cb52f387949e3a08b96a90044946db689568d3933004893ddce146e92e0a84ecdd376db045bf47b03a3f6630e7a2a5b188c4feabe0bea00dbab77210c5945346974321b00209fb4dfefaef6ec9ebf1136e0a3d6155e8de3c3f5167395980762c032c3af245f34c838a2210cb6eee0313f301f71b91a6248712485e268f71de4288c39d0b7ffa012ad76b3259b7dc9ca18df4d9d3e6f5239a98063604d5fa59e87f0b5e6cdc247094c6b01745a537b21fc39bc2440cbee2c0e8d28b5d8a0b3fd87e6e3529a6189d7755b883413897e3fd8ca51d8fc720af1cf472d2a23482960817b023d5aa6f1b4f643c3f59ebca80fe2b67fa9b30cb0a555db8a533fad97297a9f764113a30fb8eddb25c0e7a6d811523909a7f69535aa01e2e212bd4e48fc53d49b4a3aacdcd0522222dbc6ec80a4f030ea7ef3d1d3ed6a3423034e643f4c0cebd2aa304be2d357bbaee50c2d568504864d523d53888f5ef2d32864ff5529cdc4d1e6624a8be38f328c348757c0d2f95e36d7a882e4ffb76716ae2a6b2ef212d4b7f3fcdfe53fc4b3907ed500b74eb267086ec93115d4a844f47157818400e375dac9ff8138a41cab59f39684398a6fc96153689957e78298df0fca5e9668d6a32932facdfdd901732053fd52f2def998fc2cb8c6b307cffc4f7c240903717362fee1a579aa2cb708396335139797aee14130e94ff6a25e5b17d87408031c486656e6c7e67cca9cde3c8463bf85bc595186e32e336d60e0a1f421e27bee9c90a8f0f5e89e32c350403719e1a08f1a5f1092c0e6db6b79a6719ed5dc4636bfcd8ba315298518416aae82f773d2e4d9c1630d56ed2d0da9a29e4cb878184b4e8db4a54a94007662a9adefd0cea72a9d1a937b2c32b218c8f1abea88a5a71498a82993a0024be0a6c10742610a263308ced9d2b60f6655837e66bdfb757f5e97b24469b8c7eca6cf6998401897d497ccfcf1e4d1bbb3d2a21fc040e8cc17642ebf7de4b17ac82cf3d50779dd7d301617377ee6da73a6fbed9b2c3f56c1eed85cc208662e345cd536b0d3d82f949014fce0a96a892f5f21926c86a0e06538ecbabe633247ed412b501b2fcf232eaffbc633a070ce982d5e66906bd114bb46049d10d814fc14ab1003eaab81abd1b9222e240c459586105f00ff1ce524c8ae5aa681b2c8ac74a4606bc9ce0b8f03d4826f0e64e8e85bbbd528c12a80c4c54bc57f88ccd85c72f0c6acc3d551c4f2f8550a5962cc842ea97edd0b0c5b137df811f971aeff8ec8ef40722ec6c567498e7ccdc59649f24e01e5067f95ac0d45f5d06d73c1bccc9d7fa6a3c4e895928d3d595d8c3f913bc59878442e5a2642ec766a2f25942b9db0858570e82394665774b9aa19eca198169e8d7319f9beaf6aa11e575a02d312b4552908a9dd4ba20eebf539e823dc3062d8f61d54c5c95fb4b265c055e1cf97f24d49c36df62a61a1fff345f64dd41f3edd6572e857f7d633f3e5bf8b7e09e626aed5ff1f232a793c49595bc6b8d4343d445bd84ce0010db6fad7ee9e016675c51e8a47237db1e00b57a638c6af6d310fcd2c770ef275a4721781d45f4e5a9d7c430113f35fbdf9f3eba6183410c4dcdce62ff3c97cfa22ae539a289a3662d6c6e84d96c633100e734992fa95b1c823a1d8eefd6bf3f576ee97cd7274d044a1901c6193a550f67416441988ff22a9e4018ccd25ecccb0fa20e0b9d597c1051bd46e0d05a8b45c24d479288caf938eacabc62fc0af558f3972724e7f1b8f27575bdb1ae6acffe40f25b5f39c7e65a6eca81949114e268e58243bc65b1b94e0b3d2a893485d2e62d0cb2b23318b5debf30b373e2e59e6435f35a6db6a7e8b85eb0ffe55e026bf843e95177f69abaf24033b740969441c54895930a18c3cb71d03e045d9df6d65a206cc4acc6089accff658bbfef6909e0a9ebe3f0383b69b2d5241ebcc5b527776f10e0f8367c9feffdd44d40f96d96dd1583d1e28902468231fddb91a010dc01bab203756bb72bb45c8b1d276209408b03bba3e24efb4b8057cbc7562898bb74d5919e330cd6ff1dec8decabf7f21088c3587ba60f474e3c6669e1b627e668da3add36c1568e3e23fc0ecfd8735b25185dd4bf4c8cfd1515090ec04c1aeab60ffc19c2ea29d60392eb5a54249c29391fdbb449bf8da9252837f34822565b21def39c0cfcf84368afa127fdcdccce9364ed9a08c65f99fc861fcd893bfe3bf485a33084d4eb4ae31a7b0e2e2f9ea2bcb1bdea7bbe688e27baa35530287ff4a7885762389f58ce5b89ff6fce9a9afc41f49fe33205b5bfa0718fe2853730e4345400e14196f09d5e3b9a3cb6b36cc5397132ffadf22db70d69f63ad1cb308ba1699e1af0ec1392f8ef06cde526636d22a2dd8ef7847ea01587073a309c02b8983bc5fb6ab6436f7e6b0597d877eb25251c2e9e15f25f26b3f96ad42bb815e2b1127cd0248893bfca5b39de89945a9b69175d10c0dbcf088b293a54dc2297c39ce682d00f3145a0f924ec542e1f319481e1df61c2bf069d0aa9275e14f724736b36bca6408a9f15519ca5fe6b2d76495d9beb661a1dc12fa9f433615168f208879c6e2356f30635abd41bcc65fad7ef6d2d1cced5c4e5343225a22c7916d1ae5f605842aabd6a9af68e9371fade2d67e8d4a27d987cf242103e0fe349150ffc3052dc618fcdab35906f73a70fcfc18919e1215f98f506c47e08b4e9d74769c0b78b67e4f8b45a2423441081faabe7cc561094e82996b4757d89b2bc7406d1ddc90c30a3fe01ae1f4d230be47a56aa455ac2ce02c20b76933a4b0a689a7023271b5be6e9a6f0f818869f3141d6048257588057f1461, 0xa4d7f6eb28d6a0c80a0494a240ed767c575470d9fcd59754f56b196eb25a3ec588cc70901cff2e4964649f5db16b25709082da23575507fa1d92b2ffb66af348353e7f8bec28a7d73d3bf488f5df9f5c34ffbd0d0542d3244a2a4fce607b6b3cb0eb1089f58176af7645cfd9014380eae66d6f021bc648fdaebee9a3766d8ffdc23826b2d1cfb607735a2d020f5d12ea55362afda49cef355f0a1a7301b14d09ab85afdd16522b6b94624010a313516bec826f0de821f087e625ae3cb0456d9b5d4c5f8442158cfb3d7c8deeea32894a49b2da9b82ff8a4ed49454d6385c41d4ddc11ea35124e32bf75ceab458cd945ba7f29a5da3134e71b8aef671f20f7cabdef128c0fe48bfdd390ff474902b22d3cb66bfe75eb34dec324ae2768b6b7c94bccc5cd0ebaa5c6e79bf5de0d453addfb447e701fff0eec5ed40d1e01dffd18889c757c46b33492eef26b6cbeb5bbe04fcbf50115cf4f6c2c6099f42a340cd54746a668b2058f58fed5fd20564a59a0f1dd15d3f186fbfdd4b73bd0f90dc9b2c0bae8fd9b43f292f9301729f3a6010e040150396c26276a3638d49a18cbadc275487f8ade17d6813490fe7c268102879dddb6daae847fd4821deca15154d302fe9404eba9796a5d1a4e00f4772688c2f45840a1ce579f1fddac549e7047e38b9ed4891a49f63bfae5028b66abc9b856899b46729d976f502aeb32fbdf655885d7ea381ca1de305a4, 0x2df9c07c4f0dabf315b6ff544a5c3bdab3bc394e4c3a03e69c0c522a760d7d2585e05f263efe5c70881c229f9665e43b8deede882f166e9dc41547171fb23f1447238ac7a13f989782b701d8b7256f89b751d5f9432a4c57e3764bb1ae73642e524e45826579797c36ece43cc8d0d0cf7f59c418d8154eec59ef099ceee50d74acf44447ca4ed104f96ef4722a8f1e1c485b2712eb0185089f7b2321babfa1060ca0a309ecf52d2475610cb4f1a18de6b483a846bd7d9a9e52c6a894ce816f1af188ec7a92378fd0c682466a0fb25a7cdb3f1116083c443eebcd325e11664fc11668cea8f03216d75129bc6864b4deadd63283966f2b275a4db3a6abb84bdd45580b700fcd989fcf5baa9b6e4885917a92ddb10e0f2bb42a9d42ea93a2592ae2f65f2e444410f528c52771e3eb792cbdb8d2b28493e7b6c6176e8812cceacef2c83279a16f77e1902215bc2a7e9f668c6a425ebcbd06b50d29817e1684259d29a763897e83f37d9f482bed1eeda3815c3e1f82a482f68c66ead1a0624d157da9db94f2187ea39441f987c0f5bb2320d4240f00633d00a132ba00ed08c0eac20ed4a66b1a85a8d073469344c464c5325ebdd40e4edc9feb7610e4148a03129f9470159203b9acae7337296a5db8dcc42a0cc79228675b48415f122a0ee41501b379c8f3f0089ea8679becb75e0517f145b9cf8f9f99eeb7351bcb098c8162971415a582008f5cfbbae8bbc9201998d718ceed62a0193d052c4f9ea62749aa4e9c78d9506cbd6dcd70d82f087acee4483c9991b89e0416c459f4940369e8537492ab5a7de940833742a573bfc6136a09f6a9ae3dfa32bf76affb201ab2137fe76909e7a0f0d1ba51cfa3e5cd80f5d60b7dcdd89c4c3ab412774c6eb22725f03ed016cdf41ca7e83c69be215d4ad6b1a95671ce0a47e277741a0a1e54695c6b0a3340ea7ef3327cc8082c3bef5a5e5d15ba98ff3a2b162316f109afda8c88306cfa19dbe93e6614c036b5a2b155650338a3f5d146e02cecfc57fed92a2e4fb79c59187b1df03c6b74ac5ed6e7507110e267fac3e96c4e16b00a07c04c0dc363585c9322eae0b90fde9ca5235fffa07b6cca071c0b38608e8da338bb25c588db140b704cac9cb3fccda981cd28043650f62ed169e166dbb5e40384c0d1f1dce63340a73681b9fa3e9c1314361dc172411807bf8b390230e64d74b4c2208b95dadd99f12f7597360633b3f8676576cef476b59ed910fafaa79f47b2d51d5b3d7c053480f20fa99b2ce1f96dd9acd387e949b54384a9d7cb0af283b9717a5d3537fec6bf1a0372a29e3d40b87572eb5c8339a1fdd98915c8af402b06cb9d0b8227151926ce2e1b47098887551379d42dca32b13e145b5cb50a0357d5f0201620fa7dbf2bf25a15cdb59088283e807b28b41bdab2186d2b500cece3a73380f4ee331cf2ce29111d77948b5275bcdc35560caad31d2cba18f3f19dca695b6df9e63aaad72347aa8f468443f444d817102ad7537cf07ccb826151895506b3f24d99627fb25f12c01f7042d4eee84f7031d8423b166e20b69bdb0da8ac04a837b224af96e56b55111c46a0c0b620deffd4a942d19e93810f0d6c17edfce1331f848ca1bb2f5d33e122bada203871a53f9f1d32865bf855220a8874fa88a65392ee1f20486957b04ae65cd01a1d72ab0e06e6732575227d0df0253118a038f01031f371bbe032f3d9a0f5b46d0a5d6644f522078ea811cc35f0f4c69c3a093824c8445c601403de9a673cd35ac9557aa575952b15c872439e192a30e1f8049947829900931798532e0e0af816ec6595b90c8dae6eb24aaa1aa26d1271a4480521ba66ac8c26895173deb07d5d509a2b850c67b4554729d547a33f212b5bde96c81cc07172a2e6b0807a7a56050a8bad510bf43b0e07193028d089b7fc18709c4197696d5f4001cf4b3f9c633ff16d8227aff7012eb270cdbbfdcad631339f4d787afd9830444]

theorem t12_b (a c : ℕ) (h : segR TR0 Tb_0 12 6 Ms_b gs_b a c = true) : Rng (NoCfg TR0 12 6) Ms_b a (a + c) := segR_sound symTR_TR0 (by norm_num) (by norm_num) h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked_b : ∀ M ∈ Ms_b, NoCfg TR0 12 6 M :=
  Rng.mem ((t12_b 0 4 (by decide +kernel)).trans
    ((t12_b 4 1 (by decide +kernel)).trans
    ((t12_b 5 1 (by decide +kernel)).trans
    ((t12_b 6 2 (by decide +kernel)).trans
    ((t12_b 8 1 (by decide +kernel)).trans
    ((t12_b 9 1 (by decide +kernel)).trans
    ((t12_b 10 6 (by decide +kernel)).trans
    ((t12_b 16 1 (by decide +kernel)).trans
    ((t12_b 17 1 (by decide +kernel)).trans
    ((t12_b 18 1 (by decide +kernel)).trans
    (t12_b 19 2 (by decide +kernel)))))))))))) (by decide +kernel)

end OpenTargetLeaf

open OpenTargetLeaf in
theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H2_R1_H3_R1.H1 := by
  intro M hM C hmax ha h6min hfit
  have hC := hmax.prop
  have hm := mtf_common_nbr hmax
  have h7 := deg_le_seven hC ha
  obtain ⟨v, f, hfv, hfadj⟩ := hfit
  have hall6 : ∀ w : Fin 19, 6 ≤ C.degree w := by
    intro w
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact h6min w (C.neighborFinset w) fun u hu => (SimpleGraph.mem_neighborFinset C w u).mpr hu
  have himg_sub : (Finset.univ.image f) ⊆ nonN C v := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfv i⟩
  have himg_card : (Finset.univ.image f).card = 12 := by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
  have hnonN_ge : 12 ≤ (nonN C v).card := himg_card ▸ Finset.card_le_card himg_sub
  have hc := nonN_card C v
  have hv6 : C.degree v = 6 := by have := hall6 v; omega
  have hnonN_eq : (nonN C v).card = 12 := by omega
  have himg_eq : Finset.univ.image f = nonN C v :=
    Finset.eq_of_subset_of_card_le himg_sub (by omega)
  have hv : ∀ w, C.degree v ≤ C.degree w := fun w => hv6 ▸ hall6 w
  let fn : ℕ → Fin 19 := fun i => if h : i < 12 then f ⟨i, h⟩ else v
  have hfit' : Fit C v 12 M fn := by
    refine ⟨?_, ?_, ?_⟩
    · intro i hi j hj hij
      dsimp only [fn] at hij
      rw [dif_pos hi, dif_pos hj] at hij
      exact congrArg Fin.val (f.injective hij)
    · intro x
      have hx_mem : x ∈ nonN C v ↔ x ∈ Finset.univ.image f := by rw [himg_eq]
      constructor
      · intro hx
        have hx' : x ∈ Finset.univ.image f := hx_mem.mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx'
        exact ⟨i.val, i.isLt, by simp [fn, i.isLt]⟩
      · rintro ⟨i, hi, rfl⟩
        dsimp only [fn]
        rw [dif_pos hi]
        exact hfv ⟨i, hi⟩
    · intro i hi j hj hadj
      dsimp only [fn] at hadj
      rw [dif_pos hi, dif_pos hj] at hadj
      exact hfadj ⟨i, hi⟩ ⟨j, hj⟩ hadj
  exact occ_of_noCfg tr0_spec hC hm h7 ha hv hv6 (checked_b M hM) hfit'
