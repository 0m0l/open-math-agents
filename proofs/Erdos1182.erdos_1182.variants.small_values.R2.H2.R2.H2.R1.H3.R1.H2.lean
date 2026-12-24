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

def Ms_b : List ℕ := [0x4248180b00b034c0b0b4174248188201502a, 0x380380c45c30c4a2b014514a09522a09522a, 0x6808309452b094a2b054554a09522a09522a, 0x20c2b0d412b054a2b054554a89182209522a, 0x60a8b09452b054a2b054554a89522a89522a, 0x2a82a8d452b0d422b0d4514ac1522a09522a, 0x6148a89412b05422b054594a41582a09522a, 0x2c02c0d302c0d15d2a24528a0550aa0550aa, 0xe02c05302c0d15d0aa0528a0550aa0550aa, 0x4c0a0c5302c091592a24528a4514a20550aa, 0x981180d04e0b0530a115e22c450aa0550aa, 0xc81a01c060ae15a224550aa9150aa1550aa, 0x430a055c022a21522a94588a1554aa1554aa, 0x380c81a020a615422a45882d050aa1550aa, 0x520a8042a88a5550aaa550aa3550aa3550aa, 0x460b8042a42a45588ab150aa3550aa3550aa, 0x4c0b004554aa915a2a1552aa1552aa1552aa, 0x470b8045542a455a8a905a8a1552aa1552aa, 0x42ab8045542a4552aa9552aa9552aa9552aa, 0x6008aa9552aa5552aa5552aa5552aa5552aa, 0x555aaa555aaa555aaa555aaa555aaa555aaa]

def gs_b : List ℕ := [0x175305bf579ffed1a48b0d38bf7eede919de8328424dff942e9aa8a71d3877553ebff2c46f10dfea577b34ebb8c1c030a69655e5aed0300c3, 0x1d9c3b3de3b332d4b7b963e0febfc4344bbaafac7d91381a1d623eb7ec2bf50df02e514869ce6c49f407abf893f29c22b71799f858b752ed39e057c4b4518d67ffae6963e277c11d36da7d0d1c50901ed27b05f98cbfe1d332f189cb04832ece482ae7fa87ac844c440ff04eab233316a4b58665c26f29e2168754a20471afd977e97912256ef1f4c9c27fec9e3471eebb250037f90b8c0d0f79fd01ed8c7d70f5b9fa4f7353b329d3bd31aa8f83a0197bb58160099c6bce5c91ae27e55aac13fa4ea0d1c82f59a4111207c5ffe1ac6a4f8c3a6137f9461aa1d006aa6966553ca6c4ba66e4f6b1c833b684f69cb7a9d001f54cbf4a9e50426285bc34e3bf72736d3447b14ae725a69c494626babd1a8299635b0d04bfba656c34e1f1f0239e0814d5317d413b5a50f0e031a905bb3c45401441e486cdc0b9cb9f61a439a5f648d8beb7272f3cd71980cf4c368df8a104d4, 0x627b0b0108b2cac41db622ef53923579c1de3b0cc66a2a5fdc55a3c0280ed9386a4b6f4a708b6f7215d091efc639c6a65b35e83d023792159211946b2fb57dea5ad60677535d82b9ab43b346e707f1a6af91b9f39c153b05954c2f87783ece425189e1166bf342f61276cc80e57faf4721201a40265, 0x8e751130b80ae54695aea7ea941d0f1c88027d64dc323e077fbbcc7844734f6c2537948baab103f6c9560db9d12ada3f73986e0b6dd1db75f39f19c3ab9d1cfd7995d2827145d0183a906cfe283050a138f5987e93c62ca6b3c50a929a9c28d8b81982f87d89d706b9d2b9f70b6658e721f12d0324a7fbf76b20bd13fe2b0d240f0df065250082bee7817506718f847dce15dad8315fb57c27e7d8b23f4b408b60ffb32be2caea3acbc40a0b32d0acfb9309cf685d3d3ea84d619a8790f7ca3793100850e2fe8b204df5d0330e6481abd7e5cc9e695826047a7779be189c1b8c59d76363c825cec010315, 0x13e89f833aae686009009eee44464aba3d293acded839c11efe135308550a5192a23fed001aca0f05097113043369d4015f0576a194f645beb489d8c1f5230d88b801601148f86424d7b884010ba64522fcc63998263b9308905f5f796dba1749deb3f788e6903fcdb8de3fe4336d03596a61185f7170ea5e28e26542e24daafee7688d5af44fb1ed2e52997316ed138a11502715f37bd3bac195b780fb66e4bfce2b8fdcf630515b07da9100846e63f41b616a24540a61ed9f0690eaf8b5ba489e726f16550bb1f60bf7f752c113cb35a436a349d4ac900c42316b1d600a81d35b78b168390af0b6c3f9420bca21a0d5cecb4b8225c757af44e2d721c05fd44b9cf66caeb15e9a019388d84ffbacf1ab379e96832b8edf46a9da8e324489efd337f504c1a2139696f562fc74a41be05778ab162fed560617be762c27fbb3b01faef320f8787cdea62a9ffbd9c61152a87e884b0cc48b845d6886636cd06e235f1c7f769e3c4f85bc4f05c60bee43114ffdc3fc71c10a12ff70eb57c69440840da5b0a344e094160c1126f51064e06292df4f854256cf4f65a91a61b9cbdfb0129c078f2b7097c19d366a97bae89442ff3320d24d6938b6345540403c9eed9fe952c2063e22cc35f8f1801f853d7ebc7a93b32e19ed4bae9caeba615900a6dcce38349223129236bc8665f5fd1eca6ff29fcbda699676fc3d5a1e724b4ebd9a16c8056f818c22f4866bc246a866d0d2aa81ee93682d3b133a6ae46573b922b82a9cc5b87b1c776f36f7d8723b52a948ad3e3caba00cc5f27ba2c23a036b9f5101c50bae4f66753c9031a6a2c1ba2da563c6d61867ec2f1bea2b49138d17edefe15483cdf0659f87baea94e60c1cee0be049db513a5803d639bfc8ee1167fc1231b9d1184048c2cf29257aab44f0785ed9a71cc1882315804e41df5e8a72e3fe2db399ccae5ce69a47a0c696936975687beb6682a4162e69804c2dd617f814dd071ca2ec677d101dece6bd7e90aeb2bcefd19f46555a86c74b636c2937c5cdca69c2c3756a463492269bb71d1ae2f27684a8ccde01b2c1bf35445ae241303e0e6272ca2a9c612db78d7003272169357e01c6d0c4920b7f6df2bdf91750318e1ff3df039925b21b9262c9cc1d327f0128cd5f3de86b8c03e66c7a0398781a895bcdd4f7584fb075f3f0a72617b85af853672274d50ebe848c43ab01613a514e1f5ced979c6dcb2c86737834718352c825d77513b25e9cae9af93ba7a332db8f61d2d6b10fa6adad8af1902e087191c4d25a24623880f882229bab6b5b9782bed95e61db9a069ab12cb708c9a0b474f9c135e67890c2e47a9d0b979bd02a3ada2ca8fc2236519a68258bc16a2e14fca1fcc637a12cf7056b6bfef58ced0cfe14fb99caa37b3163ffca2fe354c95a6bc12236a03b6bb1bbad4a7d5afbac55a5778ab61201ad8f69ae3360a26953b7740a1af10d71b1ee7c6acc8c7639b9404e4581a78a8af1ba8a02798568926e54071ab1c20e4aa79b6a8a5361143c11bd37c8f5ba78295ecbff5f2c50976bd08fcbbcfe94aa63a1d973144d6d53925bfbd7275d464bd6fd1ddea6929dd1279d9d78277a154878293722fb4c24a567babb945ae92c56e21d1fb49e28c18d1119547b0984b5abf369bfb19ce0c98d20f1b33d1b1c33a1b7562ea8decf48c175339ec776664357d849f388b34484a078a4331dcd4a86decf163235b14ac11dcf73b9e2726ca7084e59ac31f69f160646a1bc62169734a2feed95f9d810678b438aa7b8f58865e49ff99ad4bf1e78d8dcd5fab5ecb70a1add49fbc4ce06e34d1bc0002e130f6815122aaa86163d493cef0d53cd75b4557bb70bd863a4149d5639067bce400b66dd65b82b7cb452e55982320ffc4d48622dd0d92193c52c822bf01e9f2a39bd948e1f5e771a4b2541839b2fc9afa9935eb036d75aa319c5cc281963f787199d32573c7d6bdc7fc36c643ce90246bd7cbe46bbb2281699dff34e2052a351215021a2bbc2d583b741bd22a079afbc612a18abf21cb42f40efbab7caec6f7d463b6baccce69ef48f6cd8fc40c13921625a5dc63fe5d2d1b7ae899d4a14099746978fc82cb266a2cd41d97e35d0b52, 0x2d2ba12c3216c771a6f44d945a49de63b3c78fa0c9fd1c4a1ca0d2135ab4255706d45d7e5e8ede6040b4b2798e7a23cba9869d9b3dd996402ce142c4c2cc1c79de64f2df8230912dc63eaecf730e031ea0ffd8b9d9443b620ef9c84206fa9eddb27b65c50a9037a2295aa1b65c13a03ddee7e72b8efb190898da086036c0804e0a572ffc1d439b42ce98a1d8fb1492ed236d47d86d2b0cae7f33f31e441b3a5665610b2e61947e7119224d1610dd77a8b4bb7b3925b04eada65e245f6befa87a19a7b50930d0c148311e584c594b996dfddb58e2cefdb2e9dc2997f9b6fe0201ece847f0b8757003fc1969acf54c22fa43fc29746f8d2b1bd496f53d66be7ff644daf243c64cf81a45c0bf01b993f5f7393a2ae0938ca0eaf4873186d86521bd865c003419954f8e69c062c488bff3a9fa847f9d86ccb84391765d671639518d4cea2e887377ec9eb7ddcad2168bfeb485f729c9f5e009970fa6f0299963601430cd286648e6d71e62421b30c97f9c028baae033a0e34f3c319912605906e804302c5743190e22790b9a75ffbe531e0fd58d30f44312c1eda10d757f54a3d4134e4296234f058a5af23603f22696d90b6bca36386bf08a9d9051ab67a02bbe33d7544586b87140209a4b225f4fb69cb7cb1292a8a302c14e30c536b949a0333c185c4fb630d883b11741a002e959a3eb53839ba8cc2dec6b6c61ca7d80a4d345fefe5912cc9338f306d904de4ae1990a4b8a676aecb6e01ac99ca86b095cd38f4d34b5eeb2de5b1a0a96e0ebe0f089b7410644, 0x4735978e7a43d514f03280b1dd13b5a5f9b7694f78185069b73563486e8a32e7388aa56ce8ee58a3bfbadc9507dedece70eac3b3caac610b5d04c03ea6cc6fbc666b93808c8ec8f689d7ea7b3db7fba69e5490c09d525dbcd2e893d46d08fd576745e5bdedffeb1f5aa8ff3cd2a71ebc1719f8ec5ec9832378d5e9d72f968ebe5966ce23b322ddd943163da5b400b1c28c11ebef0414e765352359fea5980aec8bf80986fa36daf62f021d2be9be332e0c713594c45160003b83d361218bbcbd57b740c5adff4c6a3966dae0d926637ce5444face30877948c99ef80547c23fa6330de901b7cc0d84f2f0b7634ce9ac4066898d4bd4886948b8817bdf079189cd76ab622c4f61c5ccd303d9574df2e9d536f0dfca04ab283475b5940c697b93f4ea28a25ec5f725f02ce3e3590ae3c9f4eeda1fb0dadef57e5a627b2a337b6fbbecf1dc763fd365cad60b50f0a63b7e4a54ba83a8fdc885f14f627c525481c2189e2cfbff7bb335b2985dedf6c5733b4f06b45cb9effb862eea483956b8d14434d1260466e5b6c84af226a435a9bde424721b311b6f612ce145196e3c4092e08957122038bcfc14ec5b079068665dea0d2e157052497a2a4ff8d113e6aab5d9d1facb465b22c5a643a8eb4bfb22a0aeac35552a7d6efe89580be25161dbf1319144c9ce597ad9e05b37a18a72ee6d2b6bd583e17884ee7000dfcadb5c24ade22c0db49ece1967f608d08cddf97d859b28c950933f0e55523d5b2f3eae65d3aa98f61f21fb617f0a5bff58f12a34cd18c8b52298dab9f4cdc6de9806cc1fc16cf1ea975575f55aabf29681860d77584671a5ce31c8a233d2714ae673155448d80c55de5461a8b9c84b6203b2f0c78c0b8a36cfe29210c3789bc3676fc0839e6bb615267ca81a5337ed5ee6899b52b288be23bce190676f29f1a8c4c33b0a14dbf1009620ec39dc369fada37480f86f15d2b66c44e771ce5c664aea4d24589197e6809e183494ab81f9949417aa47cd158ffae3bea42d82b34c1c7145358c74e47f6f562748aeda2dc7a2aa3510d4efc109e8d100ff50dea9183ea7ef1294006d3907e3b0e394f4d4a5fc371b475020589b0558df9e6c5dc8c7aafe87e25361e7867674359a1637c8a9b43c1c00daaa7b8e56539530f9f5333ac0b779723d2ac522f4354fcdc02b0e373d7fe2b7c880002bbdd961885fa5c6231584da53af4ba3577b2cf9a359b4c927bcb0bdf9d69813712984d210b2c69e3d39f8881b40236390abdd1b4f218fc25acaf5c660d6b571079c19a68092ed750c09fd422ab19bd65f42f031b572b8e74e59229648ab6d66908789ee059cfff3b98faeab1eaa19891224c4681dfca98193fdca956690ca7f6ffef39319ad737fc687ac87a6a193aac4fc465591cbf2738efe23b47740ba317d5fb39a3ff012d5539d74dff0ea7a072c5571da7122969e70240f9d31d48ad4279f920463fdaefa3c727053ed61d9b437a2ea286d4b9662ad55ac815a325aae6a9bc321d60ec5649e839038c3b712cf6c263297bb1f738fa1ee83e653959f7f7974f70a814abfcfbdeb25d7bf515855ae5133d9107542b050589d21699742a44694dddc2942d6f5e43aed5875edac19d4e125bd7238b68b05a4c86fbc0aa627007988c694df2dd66991d6849078116980c3285462a47ed3be30872e29e1e647b708186d08f237f844919566de781a1ece4f82770c091f921ea37b89d18bdcd6b68723aab1df13795158ccd7494c12852f6b800114fe9aacdb8adcaea295df71ac275067efd4245d771bec90a1d89aa8d3078c8785320f10a13c10af00ea324ec24b4cf5948d770c9a2147afb61e4a14bf6e89ae4f4e6b76dfb0ed2a849eb435f952b2665881d213f4b66f865b33f0a71be95c4f48ec2c7b98a50c7f3eaa90f86a2d41a34900d426dc7f528526a74b79bad44156cb96b8216aa52a5ef31be5e54db5d918b680801dddd2585301947d5aa307ad30888d40acc9f707e5e33c4ba5bb342cefbe3766ca7e572f1ec2a688545cd8c197894a1262ceb17f4bbad21514d241db1be4a03cc288f10fe6d67a181f74803e59f3daad5619e0311fe5d2ed2f54ae25caf2bd9c331dae4bf3399edc9d7762ec5e8eca78c9874bbe6e6d3e6e20c2d0c5dfd8b5dbecf4e02c05bc23f57a2a8a28110cf268246e01688787d6fa4ecf446844ac6eced2099e95b10f2cd76ba4bdbdcf1d3cf5f7435e4fab1def27f651ca9c4a38534e8bfce80eeac0789e801f78880975bd6ea966bb8f3010f02309a3df3aaebc70304dfbc9a0fe23f157d243bf38d6eefb6459c52777cc21c6d01197b91c2bc789f59bdb72804f39092bcbbeed6c191eff4f911d62418672c8212ef3c6b4cd19714cf5dd69df7d55801ec99ff0025d372c438493016ec0ca44be842966d40920807336511024cc5da3f249154c6b39a3e81b691d66165c99edd1528f5d1b476b27e494c51b54cc5eecb6ead7379af9e4621f45400c161f9fdf2af8eaf2560f5757bdff33a226625c46d1fd8289865e53e81f7bca2c5ef5e0ec134ae2c63ad0c336227081703febea154a7d9425dbd782fa495eb183601ae799547a51395f9cb4872bafd27a336690c9ea66996e327e15b79bf47796952c6f42ebb1403ad0ce9adf5a67c4acba214138e391c33785b5ec8fd78085b53e4f957d5070372ad8c39abf98b4fb2e343b93cee353d70e784083f238c531ab8f9f49e9fc07d70436d97db0b4685608d20bac26b7875c4cd43301320287f890daa7bececaa473f6dcc77d10f54ce0048942b7913e0e7bf85537831a6c3f97f81de38b27539ad09b4888add3b627b9a7b22aa97480a2ad86a9f3f67a77ee6201ece25f55c210c781eafc729076b8d3dbc0e495498bff6e6c0c4d388c2708a5c901b2321a0dc5a3947b4ccdc77bbaa2376b2eead2babacb9a6c0fdb9aea10f557fde3567adaa0a037ab9556fa6aceb4027b9280ff1d795ecdf0879e04c4045ed7bedc410939f7cd418a8352bcdd552b3104e4e4c71b6015cc8767989dc787c78496397e9c9e601f008a435d879c7af24c11694729c6ffe19bb070098da59b0f2bcb146132e0715dcf06906727f43a74cf6bb11eadabc83fc6b55674481372aebde71a3552f0ead900fdac94a8ec75c4665cbaa42789487922c93cda55ac88c0c5b781c383b8343949dbf70a15e66439eb8bd5489fbca5b469a3fc209e081d4c0376b38cf19b7651c3fe7099021a1db627ec6fdbb122679ab94e755bf22b5e270e825735082a95c5e3a39ed8c822c5931b8b0cfffb902ec88fb8fd3e8b9dc2e55ebaf94d15fdbcf90747f5697a1fde263b466d886aa73d122190bcc0625909d3fc4b13d1ac981d7a11ffe6ffb23f0d064f4d66110ea38d7a44e5b34dfef1b58dbf1963258f5ab02071e30d7ead07c72b770f432cee8087eac38be0444e5d73eca9c6a3721571c0ab1e488d0319bf7026c0ae73c427c438c59528d77829053bc67fdc5e4251ca3546488a0d8d2c588dd0d5294e5f337c19712e7021440a3cacda5b844c2ba1df750587346314d7be1f0703b7f0aaeee6828593fbf9fa5a86eb4daca16e6bf3a67c13e1d263284b2eb6b6703bd06059dedd8aa1780c89d59e667ec6800c2f1791, 0x5fbfea9a4ca58e2b60a3ee001bb025737c1e17e726c11f6f3dc9f5f501a0798eddbc149e07b674f4c063ced8f8277f9b90d605ed6c6c3205f2fa92e2da15a010115, 0x564f534078fd120a92a1decdec4d3d4cafcb097c0086bbc7bd4777d78e60f6e9b961eb75f34aa11a721babc8b0cb2ea0a2c82f8021850c33cee9353894a8dfa8df3d4220f68d358c788da0e13dbd648f7eb0007b5b7756e61a65e1e8e7e008f158db1fe709b308d121936c776f5cb0261b60b2d19b902ea6cf5df9f525e04deecd8fd2e9c54b5ac3a1646b31d335a010255, 0x1270937025a4ff16267a82524fd9727b6c30ed28fbda5477c2f7efe2c8d4319d83a39e982878d67040cafed4d19d3ceada00bceaf6c4acd4745a1850e0657e1528b05a66207ccd3ad03c6907fcff4e0a8b29c3a3d4f9ea3569d4c57dd4cb2e04f5e796d75258df78cb49eae9681b8d2f7622b23b9ceaf5d930b947e64f96847a3f22e0531eb0a2a6a2e44419f4b03020b22d58696888de12c1b9f8f1a19f9364668c3c23ad6a3bc86154ec2a926e3fe6ef2261316a8d59b0d742e095594fe4f1c176c620efb09de4068b52149c8c266022a2f17b792860c1bfb7535c70259ef68d0df448ef7a540ae2e498d195529aabfb9e92304773fefb242bdf51874a88024c642ccbaa02882e28f1059127dc0ebe9d7096d25deca1e730395e0398c23899dbdb9e09d75ef75d11bc2c21be251c7d8c6b54face0762a7c44e4b0ea95203518157f9ef563aa7f8c422a57e8bbf5bbc824d5f0b3e64174fedfea37ff4c74f16943694372599ae2e783bcb3c99bb52ceabd3fcb2e16dea2cdc5f321d2e8145c0936350d1d4ca12fd9c3e25d60444db8e84c4e6ba235208db9352b83fa28eaaac33b8fceccd4fef254963fa5fe903f3df88123d34cb32700a1716c5637400b4702a70d3cbcc68f52c4fd450ca2d254c8f9fc399fc781747c248de7a724483aae9317a984c284263b1e8b715aa192093138ec2f215f853239506f3e76057296e5b2c23baec521882b565cf64c434046ba37ff5c4b235ca543e4b9af663a1feb453fc45908e781bbc16eca7919afd518fca7d79aaedd455079f2b73d8c8e86955caf564d0e5acd4b710bcd629f9fc4d2e5ac4d2be4e7e0b8fc2a436f94dd2cd40a19a9ea7c0321348630ca83deed7a2ab6e497551d911703ad0a04ddd8ed3db3353802d77c6d38bae5813571136de841cfa4b3d2839b707017cf804e413c1e8876782d05e7ed2ad1d8b5b00237dcc74d00f1a683ed5c94d3f2538a906850c544412fce8b6b614d5250abe4ad87405713d0ccaeb4f1570bf2, 0x442a3673527f821f13ad25f36e0da4ec05b74a67a2d2b9449b7d32f7ab47bbc9fd8b4b5940d22829b0ddb9aebb4ebce2772e7929bf5f6a05f193f37148fb0f88aaa42f7fa80dd1a4cb52e35ac730b7f08824e5494ce7b00263a5204ebf8524d04c01eda361dfcabbec4a2f56d83a0890283, 0x7bdc6d0ef3ff2cc514124da19089436fae2849f2898f22bb35e9e65d69a27d39742692999c51bd33941db8c778a3e956fd0e04c44e8531affe8fa83be899a7a39fcce9e0b02b337dfbee8b89b07a916cf508621ddd7dd83c0794e3ac8143b847242266c4a7d54c43b830d3d49fcbabddcd165c4c010274, 0xbac2372ec9d1eed94a2ae96c8b430fd5d12a75155bd041f618626b65960a8c75040af8116db0ab62fc7174c55b43bf94d8e7813218b00cfc36d833ac88c0bf585bc56999ad923d940c3ad187b58a629ade8d26dab0049ec628ea1c4cc37106e85c33fe7d45e4c47d51bec01cec37fa1210de72c2fbd8e1f6d1f582aecfba2de161b2ba14cd6383e2756f44fd6d247b5886db545aad315681308b0fcd4c0d2d4c7ba572c978c8e21fad2e371eb7bfdd06e95c234a729a10334916478c0b3f678b8d7a8b1f2003151d4690e651ad7069533d98fc06d75e77b1629909449c2b41a519542086d9e1fd94e110c9873ea10f6038b6491395aa61d6955760e4d000aa6fe4beb9c81a4d66fe41fc8de9ef78effc55b968ba7b06a5cf7974a1e8f92492f337de120953f57107257deffa05591f145b970839b0665c100ae0dea56e9d383707ea7f26fce6059ab067b13e3ff89d2d5f028255cb7408aa69babf6e3d0791f09e50f76edde6b8590220e3f5ea11d9d462cc7e2fe392eda4976980eab4b21d29bb2ba2ad1506531d42bc5346db90a5843b81daec0a872e9afdc9d231eff033fcf63ccdd8cd7444a4731f6f4149ac97db0c1dc415cc6cb261514329abd34bb4c57bc2e2afdc9ec23c3bfee707e3e4ae2cc3066987b0bd50bb4396ccdad787e0989b9bf43614a9a9634b36e8343d0a2acfc668140c6bb6c7a9a79983b0a7f9651002ae18a27de02f8a02ebc2004ea0e34eae61b85b1e3a21de0eb4491207f63efe6500c328444f84c8321de165013b0c4ea23dcd7eeddc85d9f12dd50c982e06861ebbf09f0737e51d62238612636411e38f3050d799439fa8828c31f63c46a67df8f046d561cc776ed1c201118d67613ea88467044d50de9d3858d48c37be4c33ec160840954461966084bf41909e8935cf1338a121cf7cbd158a5645f50de9d3c25b4ec8caf561dc66cce654d2024c5e33b6b478b9c90e0a541ad3680b4d50d3f1dab793c506234416bdd17eece08c7fb31c1bd1b15da439bea60bedea9356a6e85d28b6c0a4d65d20f7e17c90c97a686edffebd895f992664046c0c72081f5106c88ab97af7e671183081c3ab89109cd849cdb1d688dfac47a4dcabcc7103bfd1e809eeac45a26f25af5fb36974cc523de6f0a022a22f4ed85a7b9bfa8f46aca1c348c855f7149fd1fa0f8c2b24d4e73a4264a07e81699720afdd45bd69c5f869348eeeec85c1d986047e1c058118913dbba288c12d3fd99fd12e9ac47c7839ad88dd1b946b73dfdb4aeff7afe6a35d34099c0582a8956ffa4ca89609e54f363d48e52c2eb1de6af0d3745592ab68b518efd6e7029f3fd60fe9fdcf1509e4431fe97b619744543640b0db3614afc6e27092ae0495495c8e1d23ce71bf8a55b46d40e3fecfb02a22ff660c5a1498a9b0360b71d2fd8a043aca5bfd7aedc5a54be94f4d70a73b42f9e1b613278d6469d2f7b5f228092f25191c61dd1ca6b5f244bca6f7f6f041f60c9b03389aff26077c8679e9502d82167df34e6292adee20c0580a7788a235d938bc05fbb2b271ae2ba6d28c5e41a933fe9cc1115a9cd4896b5ff9ac149cc08434b1645c7c0fb2eb6ba7f9207987dcd2620b24bd90b616c21013edef4f83401bba510746e4c0a08d252b4b4a4ebd60af7ad7cc7303f4f2db4f6d74f7cd972d68540c7d67ecf7fdef5a4b9bf141bbede1da9ac674473f6fe298bf74eb14a90f9e1acdc9f265f5184fd84d75aa2a320f6e839487385dcd0f3ad8ccd6851f715dc13a75cc537e4cc990f059d4c8e5c0dc01e6585ca283dc0dd3cdff09d94f0f1b5a7918719da4c2dbb8964177a6445a9f93c307645cec04eaa4a745f28bf82f0a4c1100afd7d41a3ab3370306b2e68e9e12f4e3fcf371c68a4061b764e27c6a37eda57be296e67cea5f324f66ec3c1ee49d84b0defb785487a3c427ee86253cec2653ee2f7efaa3bebf178c4d4f98214ca4077921723003a3bd0d73239e4386ed778ab000db8db23dfdf9616120050360c932efd0440b274bc451436dad004e0aba29e1c972810b9b9723d4204966c9216cac43ca8069b30cb2, 0x263ee116582d3361e8546b86d40920769546a23a49e2d720d5ade38a96206d30b887de01e7fca38913b386f393424eb49752a5b5d1363f9fa72a13f8aa03702e567cc6693a1a791c0e00d7, 0x51a292d1d67449d82bf5dbe2bb914d1e0e92a9ba8952ef8831159e602048a2757a38694a07640de5815d8027d23cf943d368eb083f30123, 0x10a7b33a9a233b893b65fb189e7fc15f2698247d250459586fed652c37b15de182c0abc484b4a1457e4ddd067ae39360ca615583fc6c57a6ef0137bcec6a48d7ec3a6365d563288315afce68ff20303723d3db86c5a066445ace61010204, 0x7488898d5a2ec47aaea35f006af36031e57955ae1ac3bf431c1680ea10660c80d065c759d1e06c16d2a87ca5732293cf4de17ac1c80a3b46f86163f03a2fd8439a6686aa132e2c3ebca7f00564ab3fc213ca8363880ae3fcd19b0b969cb721268c1bb6a454f29b721bf47d1df64e904ddf1cc8a4f4077ce9b973fad406e88a4a27954c06aa1b34e082082439cc5604ea59254c3514c87e640da382d864e4130d33d569caae9a2edaa44c7e1fb55b732b80556389313e1e0f6228d61a3fcfff54972df601f739e89b85417fd61461cd374cc2cc3186f3a1abb3b124feb41bfd0de37565554b254ace1c26da68ca0754e7a45a747be64d39eb485a879d1acf7a1284f3f94f31a25dbe36a2507b46679814a4b035b590add54366755005564fc413fbaaa9390d96fb53aea888fc60ff4d2c54716f504713fc003b7c8d2de3993320d9043b54b7eef984532a78517898c55a9c6edfc39ce1673a61867605fc499a12d4ee5cbfc878e2b1455b983570a18beee96fff909aa6824c2cf08b93812db1f5f6a0b190c1dddd2c89487c6e816c4f7bd3c6fc8a7b7a9fdfdb7f4f7c8c38cf2731ca87dc1d8fb1a6b9e744a4b69cc9cb48840fd14065a83ec295e4b09c3e7e315bea6db5d4823537edf5b39c9e3a85211277debb162010599b3b1ce8c01a464bb79825758d499870b0db552a91b9ff8727f464fb9799278af96d3c5bfd627b6b36ae6668f3b0475131cfe6228f437f4cd0c475a868dddc92acf28773162b0161098eb3a425f363caf928c2c041a13c72b67cce78318ebdcda01689cabd4de1d8049db790fe2188194288132708138f2b08adcc7af53aeaa968518a656b2ffc578ae8ab8b29976a53d7ab79be7f33b982e08927b0965941c82253ec9d744ff442fa59896da9725e656b04c6dfda6f346fa44a63df5af022c35701f72d5a5249fec44f8a5ab41108f00b1c55d28a8b101f1b79e6debb8f471ed09a56683bc482a1aba3dede5fcec9fc33056bed670e067f3e10e8025fea29a46a17a4413714a41e7d680f5f32a6da1b765ffc2e4d893d7acf86990c485efbeb57d8b7ffe9a7100f8fd52c7d685b4a39d1178328b21b12e48fa172362ac9fd7b13ba9a456c0bf84b2fb6e4303b728117028deafe626f0c8a8ea1ca381acb5e357ee074c925691570ec3c75a8ab0a14f9632dce23043f29c7ac554f83c1851d2f6721794f57798c8abb2f71520fec181cc8a26f42910efb18ecd641c54d3b1a80b9de1a0ccd2f72a48837e2f2a4bff87d1e8ed8deb814085f03bda7cb24d2cd9807b604fbc69d60f862ac1e55644cce45937f690fa0684e6abd745bdc4486470f7a75b43487f6a7ad67470955e28e77afa9a9afe7c64aca6998982b7fb031cc14d39ffcdd6fc4346b8eb3854cf35794f2e438192c1e56fd7dc4f85f4b2005a40edb8a1e1a5067ea52ea22b288a39b9feb290eb202b6eef7d338fbb498e0464bc2b1759bce5b9ffcb6146f29288a1ea4f0d8b519669540cb81cc8f982456344b0e042abd6a10f5020b3a623aca8b81be3271be667fba74f14e20ef07f40c3226aa7277b29b5f539213974bd00ee60354677c813f5e46c21a52ae307d3639d71bc9bb8fec9d2de5a168d59ef83277a919bd24e1c8084dcb0b7f1809e137ef93c2bece36a89a455135d6f0fadb51f9a2575c445bc7f84084c28525034ca366e51f719849ee42438e30761f51cbf8a0242e4d8c34cc1ac7519f753aa4303273b27f63a7767047d03332a926e376d0830b6336f179cf16e2add52be46dec18ae2c1432dd1a6bc5f4161b683a90903073dd1cca403de21ff1956e3085faab4696c4cc440783daae8caacfb4b9b8c0fdea8343d8e0e670763f3de84a00844b626db06622257608d9b98d6253541609e91ff878f8c8e3ab5e61d6270ca22d35afcbb171e3ee309d7003a254cf8c6a209dcdd00750f31a2c8e16cbce08150b90a8dc0a3b7c700dc38c8a170fea464f30a6c08797ab752278826c2d51f67a17cb35cca4ceb58576e00fbc4b28eaf0fd1a819563b218219179d17f4ad26f17e8ccebd4b01aaed8fa63cbc6d5c156a17505bc5dfacf92fe5c2ede5688a4244e78afd81ec87adaf1f2e28b0716f72a319fe78148c670c605849192d96fbb7ba91046b43674130a90c5a5d7465fbb08a8f617299a75cf5caa21592425847e55e71c383d4d5f34cc84165ed69f13949d3e88ae4e1a3ee131c5127254d7d9d495601e1ae42186a9fbae91f67bfd58b4615993f04a9ef6cd68b078f815a278b1dd63e9544925a36b7da0ca259c38ca2d32d186312eeea2d85f71806b64af1d6c085ff44b582ebc51a73e809f0badf4ca66754d9aa9ad38bf304181fa9b5569ed0916bf5dbe8186c3c0505454030a4de0bad4b6005879371a57d85ddb7482d9184d42007e17c91c60992065654e96a3b735c1bf5479b95c98c787ccb7ce1b52e8c04c9c23086fbad29dc68cbe7b06d1d9f7399fca7a9f955bcdf0712c7c41cdfb74cd0cc62b5528b7370b0f6609a2a255c4a8542845a3c18103fabd979b0f18545b7f3d131ad05b4b666c9a10b7a1f1265f93482902fed05fcccae1baec32154928f88197c96913d26b3d4f5638e72f0a7d862e2a2ace5ae91df47006b945fb3ebde859a2b0b55233355d90972840041020e9de98b12bce0ca8ea81bcf47d94778d76967d981a2c7879182239977b5d2b7dc59520d0e983b9fcf14ba861dc970ba2277df6b4bfee98346e6c2354549cecbc017259f78da39c5f43c3a73729900f0eaea590de39b63ed11d2a175b846760615177c7efda3764cdd542ba22f583078c75d12c237b4605c797959ce734bef7a73b7072bb7c49f324886717296b058cfeadf482eba25d276acc40918f12b39a6424bb45606dae0a007b5d2ee65ed5af867549975b4a8bbbae35b8d3f63e33cf99af15a0d32a816e668fa2165e4b3c80afa246116de3681b943f1a37b47fe48b2e699be7cc737e397e851501465c6b96c09258f6b2e55f68e3be5235b674854391a71d68bfba904ed64901745a5a7fd0a9b4e12c893c662e45834d2959b05c67b90c9496792255113d86507b112dc5f01e8ef72a27df02c287bdb4d682c5ed7c708bf7414e5e3e1aaa9519638b0899248bf0aef8d687ef3d30bb074fd13231c2a3621d276145d7dd3e82ca0c60463596efe26afffd8b94649f938a7de5078c31ec7d009ea36db9b4698fcb59cd196b1313dec5b8ec997e1ac5166f9629ff31b4d04790b503f2144bd716de722316586d9bcfcd1ae3e3d4fd6cd43352e1a3a6fa3ad15fa91b20120101a09f3786e59bed1c8d17833b93acd75497f0202095a342ba6f9a55c5a4fdc1167587444569f9375321538e935be1c5618eb477f1b1a1b86b2ea4a80d87d1644342102cb2ce1fd648ea7053a9a273bc6778fa7ebe0b6e38d05e0518ecb343c46e002e439f0d92, 0x3820d3b66eab0a0eac7addcbb6f2552f552c945c685dcd1db09baf1418128e376574dd4c2bc84b0ca45e1ffc952cab5139de98331c28220e01622e25d71fc7d5922635383fb4d75f2d2b408726569fd90f8e00ccc9ced735c2f724839575585b64f595b46f7136cbbd5bccf28f1e1611c917912c38d339aa4af4f52dcefcb0ebf13cca68743f28f93e5896f3a036773556eceb69c54c9c931dbbc674e3d96a164f18ca3cc7dca53700330a29558ddc203d05e9cd2ec01df123fa7653bf945ff470df32a3e7905c23d2eeb7dbb0a9157ef89a9d4157d8dca65880d5a11e50f8300f6c776033a3be7c3bd999add1bbc7ca978ca47e32014bf5ca5436ecc2721f3eeb5cd7a37631bc46e383ff7594551c8758109c01f32d923bb6694d7913f764aed670d0accf5ab694f8846bb895d5472ce1f615bebc2a9257a53e0f5700f51fce4374ae243286310b7c9ceb0d2a9eb6e41ad9c9d7f3d4baf344e243ad46f35245b79adf3fe9352da79c37ce1aad32d7d3dfe778275e6de20caece289f11c016ed295e4e0ea8ddfe26b214f0a79c5d5bcb2b902ca1914955e835a7d018e8baa304c5ea198462b00b2231c135a6304a008611516fb27c438b5e0da384570ac98dfa281680a7c82c9271ccb671607994246d870c7f69d735d75f638aa7e3de8a5b7dcc90be07eb92ebeff782b181067d754b9c60353875bcb138d40142406402a829bcdf64f478c9e7372b97556d4a07d197e363d17dc5d0733580e0122ed1346a630949574304b29fd8e572724a3b0046c14401a31b800449023333340477e0e9431b7edcca805b881b0dce6f6ed6eefdf0dd046723678e0a1a7c5299f4fa432631d50ea9c9d8220a3f9af7a51ad69b852e904bfa37f70ae1b98074be555ee6fbc8f610c3b64999ac05b672db4fab286a60814717e753adaa7d4556e2ddfb505986e5d6831d5985de28921097237255e568d7d537bde1dead22c06e449f012eb5646bf0af3437107ce427ef82f6f7ba0cc53e111737e41f52003b5d05b9758a89447b0f1a630a240b2923fb0fdcdb2584d911c1d3fd309773016645231c609dfc5f87c43429aea411a88b3556f52309853f59db91c92ce7e81e66fb96bffdae47b1f3ac9c06ef7aee0a124a886115321598316937bf394c9bf11753e8925607a46e12d066d5817f5228ef4a714d61c31fd6acd55194e3ecbdb6d8ef5f8d437710f64a9982ce4dc2d3b2c893a51de503f36d0a55d7ca03aa7fe23065e0ab864dcafa648806e1a12afca557337fa8e10db637c70e52c83e13028f27b3d24335cec3999b23926ec98b0a5eb235442d668930c1b608c1f737808f5ec394fb8defc50375593c15ec29f8a7be0658ca5cae0930b2039947fdb67175e547a1c07feb6fd341eb8928fbfc1fa6fbb345ff0043e71dc8757abfd25d62bbcc310e44dd754214653f8b2a4a2d4f1930ddf31a9ae979e29555d7570cdb3a02c14a6feaac26d3f33b4556612788dfa5b67bc0265e315cfdb76c99b6e6cd99795cf38367fd82081d145fd41840ba149776540ff975be3c38beefbe345a3e567df95796f7774dab9c04be2cd226af62cac11540fcebc3ee727081f231505bea0cea388ada8afbe1beef52a73721469a54976fa75fb2de6757385e23c1ea288431a090856b61475c2a13ffc6d3d824b1518da64051a4670df20a1e6874993c7a0a582821790e3600f22efde66ba9b27dc59c3876e81f15b2ebf5feb40f5cc45addd76a4b0d274cdde82e4b3a865c53ce07f3abc62d6692eadb7a0207ca00ce76971a0b06c6b5ce7be97c3767552b4aa077cc9b5e7bf50ed8d6593c088f6e83d2521f3c96b35487393d624eb0716116229a72a8b5b9f3771e2911686559197b8fe97c00e87d24f3048fb8ee98784cf90a110afb8adf98ce70e2b7b04a24a237e9ec7f56d8cc5011fe87ca528baa3a21f53526a2f7b9266db72268128ee651a862d808aa6520127b178c29e2d6df0ab013485c2df760ab6aa2ef3f176f658164a80dbaa35cdd4035ab18746980090761bc6e042639d0a983ddfc6c9b02215cfbfdc1170a2a5ff7a91eb9a7157b2a7fc12c0695c070d7b7ebb0866e2b2074c062d331a0ddcaf94db786483d7521ea5baa8a1c239b3878a61f3b7a8b7cc0ccc58d64c7adcc0f06c0390d80d6cafbd6ac707503f8b36b671762c05fc8b1ae52aa92e8d8b1a9a5db06972dea931f99e3a035c0c23f45270c372a9eea9fac1231b5411ce935c96b1b9f876f1f4133d99a4ada7e44ee08bc8d2d29a7c58654626abf18cc7e121057728c58dd7e162ddfc8a23f840315e8110da393f1f5c47e63336a0fd862fe3cc63e9314e8a041986aec59f21d1d9cbaad2252a95bf14761aee9e9ba1230918dc61e449827814dbcf34ed150c8271df90aee5fc15993c737a942d9142fd1ebbbe56705b9f75c715e2d90df6da828056a68f74d592aa7597a25c5bffbd31a9da05dd083d2dc349fcbe97cb386f710a3e55a9f32b3651d6957cc7c0c8eac82feb2a8c93afd22fed725745ed31dc279b99919f29e946ba7b63a8718f24cc0f3b774c6cf250f8539ca8cffbf0aaaec9f604038e0618bc16bf38e8fd6c4308824e14f906af86bd2221029391ed801b705a7272868b429c57d3c8b5715f48a24129a5fdacb886090564e387d29bd306b106dd687cb9ecdaf16ea0ece2e727b9a53f5c655a5b1966dbf10bfcd212d9c6ac2cd564a671dd3675031f7d75fd517e5838728b9a0ceecb4a785bbc0a3aaa9e61f57151a204268b63e0f43ee687a8553642bf584d56499257e4f3b85b566657d466f6d28219ecdbdcfcded6dd9258d2658cef99372e4c0901c283aa3255c78a68b51cb172db6c4c2fe6bed63bbef3020e4c63d64949045eb0f938e334abd202d705df60780af32bd8ca69d03ee6dfbff7f352fb05ae03ea3d6979db21e5f5b12036c997421d780e287351ae9b112f613f990d0cf56c1a54383a4fa4c9b66b309c4704cc616777582bd71bcabe9895117b4f472874454038601ea2d9de602010f89bb207288df174a01e61435348262675f366491525e2b97d1d9ea912b254993b5a820778dd58d28a4e60ebc95c7b94473a730aa02875af8fc11120d7d86ffc2b7bf3f72525610931de7a69c4257ca53b94386a02fdad3e485c04c55bd5b0307a47154853ebb572448e514a7c9534d5b1b570c45bd92a2ad242ec3f7b1ac51a8c560b943424609dbedf674ec884cd66bf2194e9d0d54cba10329c8c67de3684201641648e4b5610b566a21bb1851363de5c6e9366fa1ee04cd6d8fb0bd7b6cb7ad258027d02f762452d3c7d07e5604e1efda8933bf9f2e5881aeb7ca3e868179fe51b6df96c45254fbfd222214a005ed403d82171a1a46bd4e29ba830429c77718091042ea294a625cd0ff95c7189a7e28b6d057e7d531b28dc1396f0e116f36a39e4c213ae1ee2d2136a09e8ecd142fdbbf46ff370d5dbbee2dd5234355328f4f4dc8e4bae7a59931a8e75c55f0ca3fb8834a4c4bed5563a1ea03c0f0bc0cccd1b384bfe8c1047aefeab6b02b324362b9b05c0d702075f7904dcae256ef86f6e11aef9d07f342c804f831ff43e230bc69f06fec315bb7e4a563977a5febef07218c4831ed9480681d766bb8acb024367fdf083886e4614d286e46a5f1acd812fb52f58f8d809d915883bdb925c1bf4d36863abacccf7c372ec036b278f010d0dcf5785a85be276e1e25477e6f0d257357c899a6e7b083949b1d377617361ad648ccad214e14af20d2c27754a0a365c67543f4eb88b7dbfac9985e38371f9601033d46af630e823507b430a224042014f9e21e43ad2e544108481c5bfad03d705dfa0ec81d43f318a6490021062ee4109eff3e3eefaaf1eeb5d5420a83a73ad25a3c80500bbd71f01ab4c7c331f4892b7fd8a9306dded8ad0eefdcffe4237ec33ba347358f119c4817ec051dd006c4fcca16294569c4b281ddefaf606f50140bf9748720a21b19ea3d798516464f083083e2247c27e7b2edc63727e5e30ee27d4b71382c69e8e5414ff521a946a0f2c905e69c938fde4221f801fb1987379b9a41cdfe7c09b9da9ea30b905488bc0c959d4b7eee90c564124f255641a136ed96e6755d0df948d0911aeaa0ccf962624fe7dad4f789c4603440c246b56713c76e0461f25efa25cdf816e6f2a5abb7cb589f261a1f5594a74940cad964755773ff0328a31bf4ebb449caafc47092068c244d56fde3771f29ef09a45042f5c0d96b384f48797004502cbb28631222a8104c046cc8562c34618677346c796f09d2f7ae49661576283ba30bdad0d817e54dde783dfc01591c08f8062cfac157fa815e2f065bf9a736cd411494ee84e8f5a35458231d5755d8c1e3d11c9435d6d5eed34e8cd6480cb1b2aec9d81672ddc60f8136288bccaab6a79e3cd9ed88e9391dd1c79dbdf7f0a5df7b0e8ca8e5e248cc73c3dfba051f7248203edc81af9b13c74907cfd89443e85fbc3744068d12997e788e8cd026c0e24e14d8312a33ea14fa4057015eef91cc799b1c2d300ccd9c55bb5a447ec18c25d459d9ad95558bf5c2d6ee5d44c5e4eabc1b27057edc1d96e543dc0059f884fcd348b91162f93d4d6ee72872faf99657fad82c3c68cc177eff8c88cddaa14fd06054c9fdb08934f66aad633b66e20c78d35c4668765ad71520b521300b5943d7c1448c771b5f3b72264aa2c524d2d47eaef0a21fbf8a52e20b866bcf5e6897c95379ad1138ccf311dbf50cfd0538449898364512b2be026f7b2866e6d9ca592c295309a299285ad534925fa0833d70d393b4bcda6a802a9e25291ed96c792582c5668668ec9ba121ff90b172ab58224eee71fda372563f964af37e80ef604c33eced5d9b3e814309ed1b624d0b3c1a2610b99975009098a4d4a6489f9bfe11660dc5d80765468d8697ebf67d6054e325cfabe7a180a9db5f71f27bed4b74429c95fafcdcd04ba96135a77098dfd073181d943cf0c58a5ebc41c80d6079cf9cd37f6fafc7b955941364ef0b5c38cce147e91d5ec2f20ebf87e3b543c9e88274019c57e8b341c04340ad15f787b04c9698c6f007f556370209ed1f27d03ed226f1c23ae1b6a147bf88fc61662e83acc7a25e9078f5e68bae8315202133662078c1fad15c1d6cd63a27e996b3b08261eda5c45a0d85f56908a07d42274c136c6d4151a17430140b56fa0b45cdeec16b389a3500cccbe7e444c38a1459dd0d9dd1000bc2c5b8b97cdfd8ea3f61121daa5699d097890c0d16d3238c449044eba478bac60ed435bea4aa9ee8b815b7c0c21b610aa66c15f8718a040769f30fa72b79e244fa570ebd3b94f3c7a1c0121d108c033eb6c3b96ce84c4579e566d154122f842758fcfa77fbcd0648e50491750923fc7b6e552ef0083935d6cde0a2067dba1ec23cddf4ac38493cb2897b9a73b413328d24f664ed8de3779c4ff3a2a667b06e21205b386f8c0473b0178c8ab8b9674c1d4d4165959471bf1bf50da31a7ce423d16a079efd1919582878f1c858a9a4b7f1898a1998db8af3833294701cb2cf024620452698d9dd2842ddb69736b53053e72775624bb373ba0faf5682cc1675a59b4810ba477e91821fc00fd3f77e1116c1c07b7ef770ac3da4b2be591b95867bddffdb2ca4e7b7f7ffc0ae91fac2969b2c64b00380e21128a7f46a198a29605a8540ab7bdc63a4cfea1cde4e84cbf265eb3c852c5954ebf3c1cb0a5e1331e25bd754e77f07513833e2f3acfde693f12ba87d8b708849143cea32f64876a8b58e0fc30ff533f425e55c8dbd28843cff78bbd628297fc21157ea321fbaf42f76fa5ca11efed82cdbef9513bc42c49e78e8ffef115193d489b8972faa61bc978e456a80349aaab6f7d118066757b62ed27e3ca0cbe0ceaeb8f19984200ac4e6eedeb0c9792bfbfa074bff10b41e9744da983fa77faae54130eb323f8ec244bd153cbd777fc8880f364a80b202250481fb0c4e44349c29f35631b4033f7bdd27919060c092293b180a210655dbb33f2f5582edcba4e4b4a4dad1e927a41460e402b03ae913702e27666b3e4ee257c068849ba795783b3e225a5844a8aac18e41224c100722df2b68ec2c49864e5253fae060b17484928527b92db9f3c5feef9a4884478ee0899dbaffbe5cd7fe9029ccb50049c76642b16df7acd51b3d47673c91a17038e1348603ffa26581259d95c74768d3eb9aa89b5b72d1b6bdb29bb0a934b581d870f9c228ce727ce3800b2fb22b2fb4f95c1877e3a0e18ed5af4f3211f5477ee32e74309a739596a4fdf85cc423bdf0d9c966e100c5a21b796013ff14db78600edf92a3ac542d0f47897932958c2785e4134f4830e350a63a8bd24baaaa46e634f9675f13e7a0bd99f67b04dc6fc8bd591ea00567211d86daf1adb2edef6c62a568865c875e35b184b93ea1be0d3600ecd942d713463247b17bfae2b7b4414c4189645ff0ab8aaccfafd9fdc2754292fbde3267b96b1857322e71f7f426abe7fdb118d3846306b861c8456aa95abea9cba751f1c96f7403533be8add5e8a35c302c6c19be67490b41cdc380ff1ba3070bca5e61dcc263d9f0e07c39579f0b407f8216356d5e1c2426b0a5d997e42323243f6377c549bf190885749ede409074900b86030fb69ba64bfdfb25ebefcd6b17ab5b392cdbc0ad5b69aea2c5336c845be00726f42fe124d1acb4c57df777bbc4a0dd2ff1b7671c5d800debee36d5d07ff0c4a5c7ccdba629eadd14e73466b65251972260961b48d48d70492d9f3a79814a0421aa201e748bb658a44c3d764698c85632f1cdb807350138f1dcf1dc76c05ef09eec30c1434878dd8248b1b53f042e6c642bfff3cea362e03ff812844bb91cb4425cc3dbae88451a20c1984bf1d8d41bf601df386d0ceb2155fb1aad54760735e2fcf4737876a3adc2b3c030636fb999c26b7ac06563ea929db4bb35ff299b912f07555f80c4a2c5e55861c3956501ca431f82afdbafb251c2784e4be491b3cd847caaa723b06da579154dcd0127a11730c431059e9804249a66ad27b03c31392f9b479d382bd44686cc507c033102ccbe0c796f1c5921953e6965ba81c5e78c470fc056e20bcf715acc26c852eb2d3e5719d2d78e987e6b04e5f0b2aaeaf2e97b90a074ab1f9f25e97dfe01300fe0c2df85f74c44d854b302da47b9704922443bf7e86e938df68d2c6316542115854e79c965a79fd545209174472b3b3fada172797becd52894d6673cfc9cdbf563a78b6824a37e32e1ebfdb5de4eadcb99a8f016617b518dfa1d8b6cab7446c49a790679f1566a11cdce66bf44028c52bc7b52a7f5addd84f240e285a20009fa2270f7b70b1d8d084997ab95ba7a6daa12f8f2705150407959c0b3cd419efa9a7db9f074ee206d47bce1ea0de557255e348f27f1c0cfd7b32f833c3a95e760b487f29ba0577b4ebfac0975686e2c6bba9c2498aadffa54fec9a4d1ef7091c5b326d5ee4069b237680ecbbb1de895af5800658c8e779ea80b7ee8882ddb1070ba93662b5dee9594f46dd29d524e7c36e3d93fb23e10af739d6afc727d70a054d7fbbb6a9b0843b4ef87236c6a66788bbb459cd21757ba9e1d616206aa3977e1828e44cbeb5ca92b2af9cc0e15ab569eff9e0158880dfb6ce8e32c2c460806aec655e63d2f64141353bed03501d82f72a9bb685f9f8cee8c0648891f18a79332ec0f614de0d20a7a2b8303ff69c3dcd2fae0dbaf5dda109f6b5c0d840046c6f25dd26f0c48088427663a2a29f5f0e238d0fc2469bb4b7dce11386f030ab8bb19a8325bcf5a2001f147d9cd875770c07bc9799dc87f11bc57700327585af6d1b7ed02881f81a263d4ebcf8389cecd4b43cab96ac2c2cfc655c9451f6be6ba0b74534d50a48965d4470d1714319d545792538d260b22c05e7e26a3b5f8a92e7e9868be9988930b2e3184bc9bc24f49da7cb32429b6de6a5314cb401739970a5acea1cffdc940c939a3a94dc8457f28f879d0c2c9b8c660fac0392774dc0d842031dd1e7f7b143bd4589f8547b2abdaa519cb009d40572a402675cb363bf102efebd974378ece1cbcec7709ad0c33524be1cb245314d64286deaf2832b0725f2da63f1010121d08b1d326e3bf597c4708269987f487ed0e0684775ae7b73253bce54f7b32faaed5bfd2c0ebecbbdd6682acd6f00318ca203e55ba7ed3d72deae6579c195a9cf6607ae5582fcbbe6dfdd7ec981d36e5ca087f5c19148ea64990e1cc8f1109212a5078668e19652afec7edb1efef1ff9c51623c016f7988007587a9d01ed870c4bd0bad4ac1b1e6b62e0ca40f7eb342a95cba9a8a60619f4ab599d00e4af0755d94b50ad7d5760a252b991ac04cb2717f88261d8ded64800a87dd15a8e22651d7be4435757e95acf421dfe226b92f94ab380bb20c0f8e99be479dd64994991f50c6c8b456a0d35c8b13732bf21b32d07059c8fbed25aea5da83ef9b081deedd9c5224cd2e85d2f1415555116dbc3811b0da638d15ce9a28978639ca4c8e6800e38b36a29f675b922620eadd4bd6ccc2de69edc39b44146d81527eab3691fd6515a3aeda99499322a802a59d7d3b8de13b1fb840ec8d36afebd8f1e9bbc859eac46b302a8b340e85da6237fda734e53e7ea07072585acb80829b494909fb541f67108bd29a809c492c02e4705bda60510dad16fa7f18ea536cd336e84683823f6917ea0ce696264278f042a974a7d6ef4b54ffc71153096d7eea704c18b2b10cf419cb85532a7f9184f7993dc31fc4f0dc5f2c6deffefc2d1b3bc81363b65142841c89d2b6f1185a9dddd234cc1068f6bd5a05c7cf1c8e328014dadc510653074439f0c372cbbdbd9319296ed923df142ecfbb08b8736e4ef6394366d1c577188954d0acae0e873395c595a2024dfd93d342c315864e909bb99b6cc36ce920d301f4fb182773ff9b3b43376a9af5a26210c67f23d6f8ce28ec025598d97ea569be8e132f27ba18984064a37d535022336aff1d45f220288366263985947ddf14e460618c0e19b97334c92d6ab3b81e91f5c393afff6659b7e2ee9a5aa72ae730f837878b40abe059d231d508da05d9b668efd1a5dd65bb58df1782055ef9eef167bf378e9a5de997f2e469e36844ab00f16bd726a71f8852fc3efdaa57c8fadbcd569b7b4bd069f079941e9a491191ceb9db5063d2e459f7228b79ccc4bdd80e2837e2058591827bfda160de89236eb8985194809ceff369e850e00658e3b86b041abd673921b9b4af0f2c8dabdabe38a2ede121844f896828b0e27e20b7b7ac2e99f63ce34a07836d90b90f6a92269078cbc810bc2b7d66e4fcba69769065c0bd0d31a0d4fbb9dd86c0af1f9445e07f2bdff2ec3c6253c0aecc13dff759a33fc27d7b52242d43dfa49d51f52df0a45d73be204ab2bb2d3924c65a34f4dd4079c2559887c892eab5c1e167307fe9aeb53b59c2ae86668ee703f8799667810fa47de332b344cf6fb5117e66cf1fc0bc2d5e2f254b15d7a86e7da19a6fcdd3e9943471aa600e83bc67d1e020f8cb8e2fe2801ea1be057d54879d8e98abfc26a0d03328d80f488bad1cccd16566f00db8f7d6b484faa9f33aa262bc55872606bc294f30b619110e6cdaa378efa26d46d1d8ab56f3520ab56f38deb5a5bf637e34060c927284150b4c85f31c80735fca5251284b0607735fb3c38c39b3e4c603005d6797730e68c57547aefc3a83b2426669d6846ff1c42d4ca513d1cc53eb3f30bc2117161b75ec9b8bf949166d62db1aa474ae1419d8bc01a668f8b398b890d249e4fb77178f82858fdfd614f062bf862d2e08de8351d1c62bc524bceea855e5e0f07c962abe2557b057ffd702aa74ffb449865bb821f593714c1f5e4d405812aab025142222ef26de2cbb04fdf7c7d32400274d4bc465ef2270d14aa16db99dc4d0e7b674f66fdf5c3b2126b1bd94144df32e94efadff5c12edac2f606b5512270c1b475b6f8e896539e6164acdb0f3e44b4d3fff556bb6f2ec3e25ba31305121d896c01dda9be420bb46d1512c6b30543076ba51db903d8577b250e755e062445cd70a0ab2a183d2f3e327f0ba2c19f9c4b861eb4b8d6b701ab8adabcb735d2729308bcb9618e32fc5c814c5ef934bcd4377edd123354efa4c75576cfaf28781ea675023fa31ff4ac54094a7d64fd4160c9fc1519d7e8c8f147fa34875e698bac54183f82797c7651977a2236684f2308538e4ad29574f45313ab3fc013d7cd45aca6c051bdd2d16ac03846aa183e51a5f88d8c01d4a052e6d7d1e8cd64a8780288a73b85259e60fcfa396f5d08f62356ab8659d96943634fa047881f064e02d07c7a382acc094bf43e7fe11ac17f747041872311312f7864d18c9fbed131d465b492e32b56b484846c4fee73afbae898983e44b66400d27bccc83b98e36870afb09a99ac332a118a29d8598180e9012dd8aafe491683389fe3281cd769402863cf041acd3880b3c2d6f3bef733e3e55cae86445b1093ae29a27dc1fe9bba959e123cf38d676174baf833f7a957c386730a5726c44535b29993e9fafe68a4e5601ba4d0cb7f3db6484f948cd82cf9e9559d02648726f8b8397cbf83db978f6a0312143d02f02209fb2d81221eb9788be0e75949daa503d077d4d8aa3cafa1633b9497048af4146d42b0f6934ed4e96ee74265724f555dfad40c9fa2caad2686fd586531fede55d9420034b18c98149559ceb9120ab05e12c31ad5378435c261419d4a63f024872ac8d66dbf51664aa6543d11825db83b347bcea0ea607880b5dc099fe02d0c1cd0f1bd8e9b1f6ceee71adc506a0aafdfec8af5e149e5c7bed5df65ae9e1607fb83458a4abbed03d3e55bb1f9810113fc0bcbf044f8d30ab46e4b18a4ca0933d6f795eeff9f5544a9d4bf4c90567b3052b90146ea2269b65d81ebe16ca4e3ab21e997189b92ac6512672916bda1b34363be1923eb45a169c718410d0ca0283fd23bbbec774e06177ef2f297b4452ea0bf0220f090f23d1fcf28fd73cf7dc1670f8c2f47d21eb05f9a1a03d8c762a2afb6fae95533878f6481f7f00dfc86f21e12e6c7f5452d928a227c0a1726938bc0b2df98cb9435e26dece22f7d2eaf73e08c1060f2e335ee672101824deb2ff07b90ebe41ca3e56a35c955be1a9d17de562236626e54b410ad74d7b8afa10779cdb13961522ba56ddf5661be29c76d95f00329d28a32b655e979cedbcb14957011d6f44380bcbd0de1e556fb2ab37614a9ee72a6adfd735902afb14d35372c7f547d325bb652d88065eb649eada507798f228bb2cc0715f4dc80399f2f1ab4df92d23a4f9b313ab07e6d16e6e0c9e1b691d34bd9dfc8e80d24422ab13214bb52dd32e0328f4f1864e8d95915bcf7dd67a5f9289589a01b0c2c01492b32ea759d781108e85037c630ebcd42c012ba265f9c16879fca3e8503c50cceb393f6e50154c70e05d32f9a0a2765a091fb37a69b122f183ee3946fdd7d5435ff1d79baac18e55f3622da366c52bb29fbe6845a15c98771d446c71627fb12a126f8122eedb1e8273593d2d700cfb4c871e283de54348cd1675f3e7174333cdbf6a751b3b7f9128fed6962557e0397d0c6fa875d800b646ce531c85922ea59a6ade1ed4c63fa4f71425cac985c9075aff6d9fc33889613c938ddbae674ea5558678a558cf1cf1, 0xeef44135a1c4635f0853e604e1a9c2ac0f0dc20c1e4434028ecb270c5bc65499c0136fd2b7d3e45c35baf6106268471f211f509d79576900dfe16a57c76383fdc2efedd823a079340865e0b58e3927186663b04b130509ca2b85b1dcb9d580f6781f15615fdc9e1c05948800d808b1cf3121d9be5502c363aa0957de08293de0bfe013e219e5d7fd4b270c2fb13d2cbf0ba8539de33e4078b445d408ee86d9d77792ba8b9ea9fe2a4d27492639b3c78a05ec065fdafbf70b723a31fe82cb880a4daabfede53fc6b5bca1b132558c27f438d7c583cc99d78016627c24836e93fca17595457e8820fcbd88acb820f02d991aa00483965304e63674ac2300f8d58cfffef699f6efe539da48c2bba654a9e61bc5faf1ef8d1f191335a2109742e75650b4ccc5b5c4b061d9c332774b67e1487a29dfff52f1f5cdd8075cd95589cb9451271f08c2d30bdee5e4aa59f558e2233311b9548e67f75ca80dc8208217d7b82b542ac2c9d90211afc2ce75a177279f2a7bcd89253b61d884924b36e9a759fbaa4be77048ddef869cd3f5b7bfe65c902fe135dcbebb0b184d7c399053a68bf40fecd451362c44635f9d979efa74e46203205b82a9afe91c07e122c29fb52a9ee5542b34df4778ddd10e0c67d0f1586fdcf6c6214d89e2e99e33f66d29511e878eb70085092547316fdf9e7e3e0095c1a304b95c7942b180459e471ef677277d9f1e1e1f009ffd0ade4998c72ac2d371c7cc79ff52a894f0cbcc226ccf3bcb71430202a3ec9b236266a985caec00799db7e6105a3eed2f8f58c23c16bb7c2246055495619acaab2db55107fa15193dfc05eab3c0c27e63c1e665a687162dbfc3d0c29bd7d470d87ab52fd1cd103929da5f0a9ffcb97c25afc8d9f27294c0e392640bd6e3acc17be194d5b1a9d76ada6cbc77530163697cf3c9fe1333750444ea395112738808ab31e64543abed2634b49518358d5144943af71390c703b7a97ed51fbd995b546c2b87d25ba26a5e68650afe00084c98123db799d8700c9dcc6d86f04de6f5e4e42b2ba54a880252fdae3b43fc99d89fec209ee49e4e550a400001cf77aad9fc75643eaf134ca7622db7150cf0f6fd5fd887fdc8a2739e79005d8b68ee1d1541b6c86b339c22a14428f297ef17a5111fbe8868cd67dfbf15684f3162211a0f0869bd43a1991c1e096196ce3f61c7600468ce1dbb79ce2e006ad8acbdb8965ae4527abcd8daa9fc86f8b948caf4e5b5bf314b30a4016c886bfc3bdfde936e50a8cc6ef78ba62fbbd731425eb24be27ae115054801eb6d0a7be1da95442f4680fe39b9f480da65544a5126f7acf1b79086eaa84ae6276c7b299e069deddef1d17d368cdc880367a3a7c8f1a1c71fad7621dafb445b599e1ddcdb3de413524d6af5ed2d129cf7b80a761df699a5372e6e528664e3c246032113c50a34f5d375c75d06463fd6c03f9b088bef4a711a6c57392301a5c5be97106cd2733db9986d12bd3e58e72987548dc1e999f632b765a07c74de6ba1184ebfe3001e8be8e55b3c4b8defebc1e1315384a64f9f768535298fcfb8a33a5492805a8be52e5469c4cc8b542611061edbfa4849cc158783236465458857c51d6c17cdd610069adf4d63b1387bf7f9594f61733e6adc638d1fc51495b2f2d69036d28f4d835a3119c2c800cc6b3b270c2d84ff4ed1c702e032c68e55ad22353dd20f74826035a9d891a9bd6bb713e9be83b6ded9a88ef10c16a8006274d4b21e43abcfd19e8cb1c661d14094349131c6df587e3be05edbc081217af30dc23e7ecb2127243d04be694a2290afdecc30653, 0x288a1c45a1fe7ab63026de5c1c574cc467fcb5420657c21477d68b089352050a34124bdc390a255d140fb3aae01a8443663ee6ff1a882cb917bfafdc3a4aa067252ea0689640d1f8de9c8fbb0b820ff0cce88a3380a11b81b114488f9cfddb9e62f4b3e8f857cc5d4962b8cb4b917fc18fecc0faaebe257dc2bf65ce59886cd562c2a416536d02a2db822fdbd589ed6c5037086cc603c4bb72db1544b966594ba4f444a7af667795dcd094fcd7d8613fcec969a7349bc71d174723911bef68fb24026069bf31c02f1ff5c7fe36f185dd879be3552793031f3f875f65b769567ae9772eebea6fe915418db4628bcd3bf487b4147b15cc5b5d57eb4fe7e94e990c3f9c6ea014d91de5f0015290d0300b7, 0x37dccee63c5a8a897d585bef38845985f94ca10b27390edfa65a98f85f8f232075a11dc1f0e754427012020ebd44183583cae7a4b69a9c012d4ffc583e942ed93d19b9713784af8d5dc5bf4f08c83bcdaee937495a72c8c36d17ac13a11c7a6525c97b52bcaa46fd6a38df67898b9a8d607ac9125cbfb713be7eae66e18aa4036cf15a9a83b74130cc63f5283bcfe2f489741986732247d01ebb117ee83d09b2fe6da5fc1f59fdf6cc0c3e4a53def295dd5aebb80c086e28130684f4713dc7fb62c320d1f7a962304ef96a5f24b34e24e328593a57720d5d0fdb857eccec4b1a3a198c2017678851a08a8edef7e30e4680557798f568dcc7832c4f0a63c46f6cbb72b1496021d97687096dc8236188d3904530763fe7e4a9b354c1bbd0cd8c3b78aeddd10fe73ca6e472e8ef384847f69b0468f0f6e0a52037ad3e1bb8c1085938c12c434e19ddd8ce68754c0df462a478733c92286b35facc0d2a25d93e1ddbb400ce8041e0ece46bc9109d3fa04bcd36016a776777ac493dd29185368ed4ff6c49107f4132eb4d327bb62a07f311f643091c918755545aba6af2ce00a8ec970d0634dca092caa761508d14d95e7c4a6758519a2c5b1f10263a941e01d3e6d5e92eb4a89096e072bb112cdf9323b4db818abde5ef9bf8bc66eb8bcc1e783fb8725b286d9a3754d1b7744bb7b2614235f8cdb675bd842eb8bf3461760e1eb97b4d2056c7eb78c2d886e19c83140843a05d5eaaeb8b3cd5398fa01bac1bd692d481e07692e389c3ed22d1dbe499a3c1e5ec70f45b5b462aa14e9fdafd7597af81aea90910a43fe09e9d56bf8ac750a23e017a65edbb244a49a0114c836e444aa90e1b928e56d34faa026889b388ca7abed056e29aa43d2e58a2ce9e3da2b112548e72a0ac61041626f1c2189d717c34e0538a3808b61cf4963b7a36f8c339952a443537f8193f9e350561f589f11b25cf78a2ce00e2c914ec9040643b2b818663865285c7011c08c608e09a314c8a9baaf830c4b510dd008294c1c5f70a163a4c32fbde9e3ffbd93f67d235f0adb07c6af6c8ea156adc14e213012726876933415002dfd666a45800c9c54cce496713194fe234b338d65b1786ea75d08fa2f22db9b41eeed91410feea4db0da054b6e2f93e8562fb04631ebc9641d26fd10aa46f1eb2db99a29fd919675bdcd66ba8e37e256711d0892018804133db94357beb6b0f1dbeef2f62221b281146f7bf56b03e7c3d6be639613abd011937ad2e35beec1c1c90b13dfab48ed06bff49c7442f74cc29016347ccd369ca3a4f119f089ddc5d6ed9679c9f17136a04d71bebac229f99cbb82d2d136429aa5090f2948a56e736f2aac4affa7ef5e9e16532e79b77e41a55aec04b12acab25865abecb1aee608ae33d0060ed06798a8966a58d8d85f87a64bab1aa51dded7903a66f7d20974a417348b18b49b0d8e2ed10b81d9cdd7fca3662b42b674db7d4b2736bdd275da6629b98a931e9789b3c3c90c7e429f78f1ef730cb3d2c04df0284]

theorem t12_b (a c : ℕ) (h : segR TR0 Tb_0 12 6 Ms_b gs_b a c = true) : Rng (NoCfg TR0 12 6) Ms_b a (a + c) := segR_sound symTR_TR0 (by norm_num) (by norm_num) h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked_b : ∀ M ∈ Ms_b, NoCfg TR0 12 6 M :=
  Rng.mem ((t12_b 0 4 (by decide +kernel)).trans
    ((t12_b 4 1 (by decide +kernel)).trans
    ((t12_b 5 1 (by decide +kernel)).trans
    ((t12_b 6 1 (by decide +kernel)).trans
    ((t12_b 7 5 (by decide +kernel)).trans
    ((t12_b 12 1 (by decide +kernel)).trans
    ((t12_b 13 3 (by decide +kernel)).trans
    ((t12_b 16 1 (by decide +kernel)).trans
    ((t12_b 17 1 (by decide +kernel)).trans
    ((t12_b 18 2 (by decide +kernel)).trans
    (t12_b 20 1 (by decide +kernel)))))))))))) (by decide +kernel)

end OpenTargetLeaf

open OpenTargetLeaf in
theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H2_R1_H3_R1.H2 := by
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
