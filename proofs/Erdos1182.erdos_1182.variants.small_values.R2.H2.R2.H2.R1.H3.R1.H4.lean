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

def Ms_b : List ℕ := [0xe0380445430c0aa1090514a09522a09522a, 0x2b02b0d452b0d4a2b0d45d4a09522a09522a, 0x22a2b0d452b054a2b0d4554a89522a89522a, 0x6108a89452b05422b054594a41522a09522a, 0x3042a8c418b05422b054514a41582a09522a, 0x2942a8d412b0d422b054594a41582a09522a, 0x18c2a8545a30c422b054514ac11a2209522a, 0x14c2a8545ab0542ab054514ac11a2209522a, 0x542aa8545ab0542ab054514a41522a89522a, 0x412aa85452b05422b054594841522a88522a, 0x580a60580a2aa5548a5150aa1550aa1550aa, 0x1c0260580a2aa15c0a5150aa1550aa1550aa, 0x1a0260580a0aa5548ac150aa1550aa1550aa, 0x1301c01c0e0a61562a84588a1550aa1550aa, 0x2301a09c060a61522ac4588a1550aa1550aa, 0x230230dc022a21522ad45c8a1550aa1550aa, 0x40ca305c022a21522a54548a9518a21550aa, 0x20c230dc022a21522a54548a9518a21550aa, 0x581301c060a215a22445c829050aa1550aa, 0x5c0a155c0a2aa15a2a1554aa1554aa1554aa, 0xc81a01a060ae158226550aa9150aa1550aa, 0x300300c55caa1552aa1552aa1552aa1552aa]

def gs_b : List ℕ := [0x33b2bc627209b078a8fd45bcb34232b3a3f5fc3a70e81e1e61efee152b2b902041befa3827924ebcf1a6c9123cffcb646e4991d10de7297e9d1af70da93694e263d5853aa149afcbdf109312b55df063c370100f6, 0x420792428e4e76f2bb497c81cbd0c7a867854e2dc7d967a70f700573f0d94ccda16034178b9dead23b53138428f90410075, 0x8b39b26fb136e37adfb85258fc6372f676a67bf8fd01b87d33b8a9d70a1fa7580d049e93bf49cce9ea87c8dc4d4ec5ea4c73f6a45ecbed2039a5ba52c242a2142bdb21930bd3b98294d587c808f7a33ce5d62dcc4bce79e749d7c63aec885eafe18ec149acd8f0d152a378d16a592943db5cf0088c66b5e7858e9694bb403cc30087aefe42c028f2e2d1f86a961caddeb7d8975f633862ff60ec1e9bf0a838101c6, 0x3998f938d0a4a45d8becc76b97a7c18ad41eb66d01cf01638aad4ab128b10a5c968b08a82baa2cf167b8ff13ca41c29fb093a0282354441f9ec59f117d1e403b225653173fb7da00d2f56017f03c123f63b7cd43667a201f3930c180eacd2171f19455839399ecbc2bff3511bdbb5176c9cd8355ecb4f046dd67ced88aee0c9c104b67f57d930d6f41d377288edfe2ca0617ef4ec1d17940f39eb15d55212d4e1ccfca23c881789cc6195f482160886e971247ec7ba9ae52b4125336f7d19d9f4791551988756707d24973ee47534acc1c0b10bde753f46879bc5bdf68f042a4005bb4d9273cf934bf0455650531fd6ea7177e0abd3b2fe0b461cc074d86b2025864c0a1ba15c6872a69b61bda16bb2247ebbb555d053fc014f192b640a771b22786b6b17fde09f4c1ba8cf4e654ae437d5403e427f3a0ba794d2efd5504b539896ea3346f9bd033c480c12fc906c0c49ea2aad2c9d188f25150898cf448bada0b5f01234c569fea189fef2ba69e0ba06156618653ff930ece6154b315ddcdf9d516befb28f38f621810f44ec20cd2e5dedfde6c15398e5ee179da1cdd9e86ba08a13c1bbca962b3b40922528e2a04e05e7ddcc674c99c7a8bc03249f1ab81b63b167f0d06df7aad30163b8f332d691acdb15f0d5dc00de4ca034150433e7f28525105b27e72eddcb32179fe3d2a5bd23f3bdc6904d88cca3390d31a27227a22f4fcb062545a6240d5f30a84da097f682dd2322086c6f0d885ccfe9c56c74662c9c1ef6358cf619e77953f98b1f665c6e1429d00e5f8d5878bce8f96897ee9d43c2f0b5315568d9d78db1f940a8b35dba42ce3b30ad4d1087f63b0f1b7d71fc49aafe1f73c8abff7e4f68f8cb8b7441b40922e6e66f21b6e2994c12c1d0812, 0x595790c68199c2a435d677ee3ae03782526176d20c4cd9c66259e89f0e6c5ba900442c85bfea850672bfa9729d11227d18ed7ae7df1b12e0d5b7346ff8743114896cb06667946c3864a189697ed7681ecf0b289160eaba62b5ee70de52b385457b9177027283332498370af28886b7e8e9007b1986e5731b861d7c10b28c02322b85c89570face95b97fa3799c9bf8ad4deb973d4932171d78f2e0d14749908fe8057b6f88b25b3352c7cb2b1c7b325ebb6dd293fb735510af5caba8b0682340439e3fb00ed904ba443b01b6dd84ead4c05aff02e98027b652ee8ded4aba8321284f01e7437bdf4e7160f7b0cd0f118c174de8cce8c3ab15811eaf8da39a173ed7e0358f82237773c876fba3535324d6c77e0587cc8a3e2f5b5c24c74f756b77a5a597bdba25b936ed638724d755e0001a68a7eeab9d2af9c392e0136fdf70855001376c8d7638ffc1dcf4a6aa633af97f210a2cd293e16fcd9b5ec924aa45b2fa054a70493d21f51a7fa6369c786f3e593b9d4d0c35222386cdf48547a39db8b7afb1b7d6ee645119601a9cf458418c28b750df82eddce73e0ba4482889f3440d3d20ab9b8957eea82fd3b281ed2e760b97d53faa3f3f5dca0288db11badc72d81f2b94212a7dcfd1f768c6f2cebfa25baa147d46f23152c997f1e956c1673520e6d9cf18a2bd85c4969cfa32fd5436083b2604163e3ea0b161f3f50ff1df75ff3e482df07018d33134e2537914c44b0b9b1b3fb515f2d0ba874fd44b3a5acf726c2df378d8813093489a15d2bc32cd2154bde0799c1c659521938c0e42de261b56155939a5e20b4fced81a0bc34986fc9e93019cf9d18d6c93dfbf09c200fb23c3a30386b192c4edf1357da2707e6c245f328a82056053c45a222879a18001f51559619baeae72bc935153d71ef6cd0dd6e68ee77a24fb8b40e42774f5adc7af3d35ed9710dd14bb7ccac31005d20d116316fcd75714ff279c76e96af38fdc65011909cdcec814405a91d01edd78b8c01eeec4451792c4686175d8e5b0e25bb64f1bb83bee328f9261a61535aee06b78a90863be1436a8c23cb0951bcfbc9010ed5ad53452a52ce20c0b91dfbaae6b0e3f982d091753868efffe0abbe78d5ef9da4d1bb2f265d944da56abe339eb998fdedde14b6de01d040401703571198c381d660c0c177cbbc32fc3b73438c678d21f983d88930ba3212c53441f889fe0e1c2b9a2439c7292bae17e385a3aac9834d74feee0669988b3b0074e235154560650b97605a634e5773b8afc74c109f2980b3eb73f481c4f60a050c958e44189d10d0ce56e1e6e1d8088b5c3bfa36bad6b5ce607cac9753d0260a5980de99531fac539a579a8c3f79ebb17077fd3c293b14dd59035f4d6cebac6f3e16cfa600c30c7c57af9beef16de80b271d13a93f8183ec504d1bd9a1b91628b4ccf4ce7d041024e8234fda44667165e340dd0af3ef51518a9d4012d466c9524a1602e2fc52e28675f4aa1a5b9b50083960782fed14d775e8aa41b20cf3b11e0a5a8c87e00c93e4826f46dfe4f5125f91c43c17b88a4e44f7f27d31c7705653f3319d577c24abdeba1e82316b70182d6355aab5666455783761378c70249272cc95a312b48d84d4224450cf9d24d8fc2e79dedaa8c21e51b5245d4736af16090f41529bec66dbc13c4e51c5968a515c3a390f437967d024ae2c4fab80dc8aa91a95d7ec099b7b3536a95fd9c897f49d9833a7573734d0bb7bcd6c85693592a0f8ff062f0dbf13daaf4d3bb8da36ca801f87baec2c149f54d4f1f479b6a441d9307a8b9d1a44de6ac0b8cb21debec71e0ab5ca784504e131f0cbfe855210f7cafae074d9b10ef58eb5984328b5165842f816c57446bfad6e1222d8657f362eec9d29159d32457ae3406d9b15aef99146f70a67a8f3320cda3268604d77d4866d58963bafecbf6a47a57c34e4e342b940c55a39fae3051961a45812dce5087e5a4ad104a4dd98f5d3e361c6a3aa1c04286352ae69d5848359cdfae0bdf0adee7c0e607492da3661896a7ff8d76ea75c5947b677e2f12b1, 0x9f576710ec811cf35ebb93355fcfaba9a7f3144083ea3a78a6aed46082dff94191d680914b4bb195b72fbe59aa0969c65d9b48818ebd93ae9d04d09fcd187429f8e6899411d9ea3ba3653f8890314c90c45141702fdd00611b2a2d4be1a38f672c3f36406a0c46d2ea3807529d117e544276941d64e24bb35d20784227a7f16c43c239e6840aa17520aae9407cf3a7859c4d697e0b0ec9a52e662cb81f98524f4956430cd4d1e9c71b04e0334c437a9dc8e8977f4baba12a9b7348d22363769c60f71ac62fadd3fae7b512d6fb285237e444d7416e46fd148fa0e73a807f9e1a7eff8b10290423a331f1ff81b13af49496f095fd138476d1419d43be9248090634fe1124fab260fc08dd5f4eec65b6e91756d3ccd908ace065167d95f97e14a82aa8e896c896307cdba745cd82d73c54002886f39eafc37a1c55418099fd2b0c4074093caafa3c04480c5d82274c086d1e5951923fbdc64bbb70ce325452cb2e1a365781fb4331125fdb90a77d4f530d3902e6fdef339390283cb8c3641da3359350e56fd074eacf2a269fe0a8c6ffd32e0ccab9a9d77e372e2e722653cacdea10d88f6a7ae3ce8261f5273d98672ba767b4c1cc845dd9c2985f5b0a7d753889bdae16bb0f9a34f901d1efe400640b62b58a72c8b851d1c89056b2a8c0ab013556338c24e06e7cf6cc6670261a7ee8555c3aa76e913c7e850ff7dfae8f4d46b77ebd683f04bc9be31c5ce061e2868287401eb4649f1426905fd8cbf5887849f57fcd6f840cbcaaf8ac912f6100a2462ee4a4b1d380167cc298f4424b56f1ccec49d9c2630dfb8bd40dce7614388160c7c5cb571f63f3fadcc6aada1f0ca5d983da556baa7f54ba2de6abffcf342b588d30cee241b72dd4a798756a2a853de6960cea8553e3bd6d23ef50b7b77b7bfe61313865fd91b72d35d74d6db090b19428cf3c23c5df6ebcde1e2c2c27c6600508e3256f993c773f8a96163ab7ee5412e19a5ecb4d51c1c77e30e3d1c18d5bf90cd3304e5e455f1942d3de87eedd3dbe48bed0e27e4f7a27ccb871cfa42960e5965d5df6a299c5d6d0467fa54e59deb892dd11247188723b1e809e0e8dbe292d66e7891e8ec4b017029e06a198083c8a52ba7e8aaed29bd33912e9b61e31c556a723a29e90092376a88ede18f8a2db0da8c3dd4d216a1f00745be267eb6e24b14f4253c61464db29907cb9f57e9a56917982a1e1e8cd777ea4625f5e6d5258e0d1a7e4c900396266fbf4205a865387384c83887a034056fc2309d1eac4539d479c381da868a6caf3e3465c8261e684360cfae96dc5e72a97fc2dc21c718854d09d5cb6d9ac451bf72c4ce161e0a5c64cfc904580872df45bea36f414b9f9bb7371742903a31aa131568074002bd49ee9774aaf6dbad257b6468bcc266414ef6a5cb47d132e4b726ffeaa91edbfc5660a6475a78078caf83318aca8e34b07859a49ac2b82fc228cb8923ce09bc0cf73e8750678e537780d35016d5d2244b25e8bed3bd2b588d59ed3e29dcb989e1286d901fe1828d0e4e361e87f458d17e82312de826ed4516186fcc41c41802bfb643619b0370ca4b33b22021f2b7cf7d0ca21075eb52c63d68dfeed6c61649434c7993b8b015fca5c1962e81b4ac50f674e88501461eb36b84af20dcbc9a6c455e31c3560ab96b9817bbcfbcb5b80601ca00ada2348dc21f6e2f5200f20e77f17d61b66aad86e39ca9928a833e0e31440ceb5c2174c21ded1bacae954d26e4245ed8ef9835de239f02f05029eb8c5588842bfab99cd77de2b2b3c6e9342ef175895a1e73c2fbad56e9d3861699e1a8b7a7ca0960a8b97fd1865203515f92b084e791fabc5d9b3890be97ec7a1c2103dca8ec2943ecab965fc4046e775847529d72fe7402c78e9abca0ead5289a1e567499f69daae542d62e0898ac0835bc3ab65b1bd11c15b92c9f1427c9a40588887aa3f9d11c7343cc0cda3cb73e8d3f875c12b86e8ca5caf9aaf7c5505d420fd494e5206ebe232e6a1fe0f81d3a0966a000decf9bb84709bd148c1da7d9b78cb322bce9756aa1876d29e1b4ce66bbe88c1f78bd84886553fdef5911655a52e495e0ab4f9329194ebb58c288d49527e9b7faf006d5d3ba6abf87dcfa2647e2922d2503926e98583e3f3689e3efabc800dd4e2a5db0dee87d6ecd405e64bb9b01acbf18e741c5ba71bb7b230120e0549d560c5e8b69d5577af75698c0c7801ffe21ac165618c3b56e1a99a4928b7039d441dd17025634800bedc885438fce9fc1d1f23b4a21d54054f70b48d2612e450b0cd8d84a40372cb96e06c619df4f35ec69ea4259cc926130b14c8b711ef0d4c925a100e8f073c9d164b451b05d7fb8656b6e75cf8634c77e70f2b6d7a03240af696947c995e0e487ef8491101, 0x16360cccecae2670b9e697743d770d830101803455c3248275ef5d7cd8c817f76eeda249aafbee02d0d75afa1b3c21c8550febfe3cc4d404fd62b298862a32d272f402e467bb5654bd0d8d8bfafe493d7e12fc9dc5a6fd175dc43bf814b2b535105aace79739ef2953c1834d7a25ab2948725095aa69d45b97567f85240f9f759037af44c1f6a542505e3f207a41023f3e083dd2b2040a3da320ff742e195ee8d7e73f024d4c4d54ca1e985e7b2c311f31fad7ba6dc22677da5b5cff635a446c8d8e37c16da3462f2d93e23afb7290f7d6ce2305cbd8ae528de4ccbf6a72e2f74f925ee43e72960f1075f3e50b148655bdf1d0393cbc1c810a519cba728fac3a19fc8fe4c9bb0ef98a7ca05c6667626aadab2257e804ac28ae00bfe7835e8ab8f3ab55acfedaf4934e10611f7cb7def6164e45b27860fa61a43f5553b142326e2f5dd19aa071a36d6d4eab6c65ff3ab8f14cbb8e4a80cfda88459a6956895c47bc221a65ec43ba71b4ff6eafb22a9329e6b405b933ff5c5f105c3bd6815d1ed3be37df6d9f9cc512e94829461e69f22450ff16c078ce9f9738f2c18d5e56bc8431da83e3188fb4e6ea8b0fd7496aa3e010518d60b1fd9c629c4684d834fb5345affffb81235d67a5dd073899ab6ec1d80f3391a93058e2f09b9446da73eec08e07a8339575017f9e7af596bf8c7eff2adda7653770d2f7602fcc2e151977a109ab870d8a745a5b35726c45d880b5bdc912a000a668a71b6ac838e9fa7fca604c904bd9477c722c93e4ce1db743e4f421c1a2e57c938a474655cbb8a47d2be8b430dc75e5d9b7bacb8438677de3582898d304496f73801a57e2af5ceb33e11533e0b2d7121832af11c49cba5c40da13bfd0e5352419dc8d3174071a556cf2cc16dd4c0bc023dc1af3a1f2c607f497bcab34d184d4064eef90e22250897b34bbf38f6469e70f830fa5d60618d42702ab31e8764724a602118c39403416b1b40ef36415fbbd704465a212aeaed2d7f50cdca2f4d8e61a707c00c2b0a1b05e074b0aefeafbffa5333ea481e6ccb8cedfb6e39be0d7313bbccfe61e9f08e6e65bdbe645e3b4f62c9027ea4b25beb0d9338dcd1ff621262d1669aa2aa968cc91e924af2a8fd12c2d23091b838f1b61cf8120285c7ca78e4f5590720d7d937d7e8c7e81999201cfdea8e59da6193db6a44b2dea02b9474247d1b90f12fd768f5b1674ba3dfdf299a896b9abb50238e4c5c990cca3630ae058af9ede775f5a93200da435080070ac13b518bf4139fba0103bacff5e0ada06cd96762c272836566add0b78dc2703731b26e124f1c6cc29e2e0b8f4f6b687a97141f3e4bca0077ee6d35a82f7c82b57f41c6fc3735e5fac8f4615688ce4926a11512cf1db86d159b2a74270a8c4be376609b9808b706bbc40098d926f4e162d1ad59a972f8eb2d7a1c996f40a109e86b6bec7de73e8732440a8629265ae5e159dcde15808071d747e275a58151850172b90921bd0b479bf9d762aa120007966ab8a97832524eba4fad828dff8edaff9b50c85956c7317e13987c106bd5d65dcd744ed804f39aac3c31fb130e86f3895239fcc0bc7ffe7dcd701327834eb8bda41e1e4c5972e1b85d79dc065d873b275c4211c568a94871a27f5002221a4dfcb92dcca925f0f9f5928608bb2c3257f53ff303eb2c8fca7ad1e87594c87e29633c6933ad010eebaeeac0b943f014ea72a85cbd24856b7ad147a31bbca989a0c7a4fe1d55f18513890ac2392ddfe80e840a192b3f22ea01ae960a8c87f855f8405f1fdb388ef652c162f7d2128262459eba845ecba5d57bdc30ab3102f4fc7d6518024ab2a6f24af5b35f2a33d691108bbd1f8aa4fcf51bf03648b9e5eb60263f974f34620ec8c3b0e8d0e2f513b2f00bcf3159f2bb563fd8989d02d4f9e914c78aa306b03708426e1d902f8c443acb7fec51e3971e4b7c89344c8a5e41bfaab41e0c577da53614f7a35fd5562704e4a35e9f326db8e455c100be4c0d0f7bd6b62e2b900c97c04ae509983c962ce6e976e156f9dc7a6c213c81f3a73364ac952eaf46be34c6fdcf3e48fd750a5d84428e3d953e1e4090d9a251e938ba90afaa51e977da37eddb199e6e000a5f52b8f686cdf8c54045eee38d071b1f8c426e4269197253a8c5d5166dddb219218b0fa620088d4ff75a77df54b3ec1ba9ee0ed62b7898e1f5d9f64b546971a5cfd25e49a65fab3afb27c98b545e51d945552039909b9483c90a31753d19ecb3e00d996c41a06db624883a2bd1e4707e68765da020443ec3135ba9eb3b2dfb6948c84260aa1a52e59fa0de927fca8459dc5f4a6919346fef784149eb3a6e587309da48b029e1467ec26890862f0de975477826c90f05f16d1e588dd7c789253e48e2834f156b574966c17c3a974b717dacb671729394adb5abb60069f1462ba71ac4d6093bb4aebe574cbfde00cd0ce65ca078c966c8aeba23852360c19a65f2092b7200c9d43712851ebb66e9a4ad80405ef79e3b8b16933485317bd657d01942791a37824504b0ff7b70f2f5460b82b9fef5b3fcc51a26fea1023f10cc69ab162461364a2f3123b07c61b5cb7fcb0ec08abe4a33aeae32abcbbc2a2f4ebe7161b7d1d93cbd96d6202dd36c2d72dbe94f57293f9992544c2ad898b7860831005c0af2877958dd9bb203bde7cf1a2312c851f3d057cf4f3e377acea8cddbcf78dedcf0d2c24eee0c1ed93bfd70fab9e0aebbd51c454055e6c65ee391e90c89587ea92be133c33463aad0697623bb7fc61b0d6dba6eaa83ddd8ee234e2d771d06fa9ea01fd74c5c0bfab665af80971e0081c1f965b4799321949a0fd51c5cbe1ae8f84db926aa08f6c89d2df9c5a83ff3379a24c3dc2b40794a94c6359ea3162d991564372b0d73537195082fedc52f9cab81d5d82666911f28435e8691da25752c9c4892cfdd4956edcfc44a4582be30a857f6902ab290cf559f1f8cd6f4f1c18800b4ec3102b16a5baa71e06810409e39810125856a75704fdaa29378dbbdd95747b1316ad68bfa28f30c9b0e802539c2570f77c056b605b7d8977df66ef0c35be90dcda6a8091e74627a7806f57697dea92e28361ce9301c6c99a2257ef7686bbbda913b4b7393ab977c6d983ef6604e74234eb23c5e2e8d5b0061dd1af62917a6ef683e846bcc7146b98daa6946429e1a94638906a2ba0e1894a2c25de40692979b18b3b25550e77c94731c6c0c877a75a0edd4f5642fb3a96999f571b50238950ccf807a2f4ae6def6c32f65e75328ca0c462c5d238a1dee32835c08c6344abbf5676f0ec83731db381b7b5dd601f3fd404c930a13d02c6d5193e007df72200ff2d99946aeee26eebba6d9007d2563522726b8d24c237ec79039ffed40a6a1e61a4290dabefc7735ad2152af059762ea026ea5cb3a1277added2f7a0d6e1711135168c92f54c0ad980e818875ceb5717d1de169b4b0a5984b5849f91a191be88dae03a15003ab54f103ed6b0e8d1ea1054d4c3c701c68361a0f7d0b8905d8b6d3b483f7fd7883d82c53c42a61c40716b493160eb11a60e79bb8f05c863d4d9af715e4036051a9ea65d85f26c36eca0cb4b4cd6e92e5084e72fd7449323b494322f6395d5b55cd39114b5ab68b5d5374412f2ca152822370ecbc2f22098e2adcfc50681566de0096196842bb5a65d7fdb6fc4e7067ea7127cebd00f8a002151458f8afb98d95e359a0152c57f42dd253454449f658f77baa4e050ddfed958d562e327b3dc6fc93547a7c4c7c12d510ae4f122df12118b1a4affe699771fdb59928fe965e4f6899274949293434583c401af08aad50735a82513228fbf4bd3c054ab3c5804af3e5de7299bff41d7b20e34750f781f63854d73a7a6fd63404346868160bf2957dacaa0aa30c67eaae2395e43fea1d922cbd370d760e5254cda36fb3950ebf77549b77c8024d7560a7d23f1c02c9688e2302da731279207a8b7e9781b1f2800904f67c4cd44ed6ef11f037be698ef822d6b8bfea4e8938998106ccbbb1b6ca02cd66435b230c1bed745e8a0e42f7af9321228eda31ee43b7261661690ef2ba314e3cd1c1d606a11da3a37507749c5076c0b34d6eb58aa417157f8b7e78a96c49923b8f601853d49cd32b5d79543cb223ff4d9ac70a7f206fa24e705d0045b4845a4708060d99876cc74b9762c12b5fb4b66ecc1f2a64b0a00ef829bfa1d9d977eb66b4771c8c8958549152c99fb045b8de2c407707212b5e22d3674e7579ba29de19b43c7dff2f4d2b7b151db799b400c3d252d921c28a688cd375e1f3f14fd0e0b261ae3f52e7d726540d1ee338b295607089f777043a6fde2b98ebbf107bde715d9c39a4e49a8baab2802bdf08e75191125dce55f70b6ee5afdeadacbc1f114e4bcfcd9e00ada3f5c4b5a29bb179fb4d3e02cb8e7f38189847301040f00cc0ff83ffc0c1954617376652492deef0729a6d34df31feb4c19489b32aebbb1921fe42b833976a784917259beca49f0985aa0baee3036f810fccd2f83e15594f99f45740d88dc7d0e7c4020318205ab917ac98a49eaad33c1f57969ff329dd6d3a3ac71f2d92c2abbf0a0487c0084853cf5aa7f8b7ff71930c7bb12e2bd8030173d3eb9f089e9325961d785dc8b2b376bca6bbebef34dc6ecaf40ef6da5c62562e4343b0877f26c6eb5dc314607efe811ca71a45d551ec5ca66823ff0dd0e305d44fc4aa0d51b71f1b41a7d8d989162fcd84e8a049bd6ba339a224ed7f425ab7ed14fcfc2e43b5bfd77a2ab782a46016ff6cfc6654728eb43636d6f78503fc44464a0cbca5e019b89953db68f1769c0d68374d8ded175fb1590ff7ecba0e3eef31552c95ef4e14771f46b7b0077b2a7070854fcc6e14666d4f08b1c77009ccaa8a4ef7dbc863f0be58606730b9a20b645604238c01753bf9cd550f4d4599fe04fac47a86aa83ea96050b4587049e87a4732b527515fc9edd24489563e9785a996046d50211ec4247c644d5bc19a0b3f8999d14511583fda828030324fc1f1b3110af57b5358c27be5ef9d8b7b720036d98ca9480e45d387e3c1417394308892a8c81718fa24a9cd9090b516b6d9bd14257a4c8c1bd563cb0f7e1a8e713cb9b07353f59c04eac7ae9becd59287bf5b14e3315d77d8d5ae4317cf32bbbe054913da99343157385e01f875056df3055849bb2419652badc311c28b829d3a38363303274fd57716b959c40055b4ac148cfd542777fed0d3a8a2b4f17f1, 0x49905d9888249aea705456b8dc5e6676bf5429a92d671566a522b57080f4079fe5f3f6c30b74090697912a0390f7aff857ef3aa07b28d9e23f730403ff54a84d35be38f3cd4c5db283a66900f469abc2779b0d9970673e68a816acca2e427fbfb8fa0511fbc25ac5eedda578be75f3d37c8ec1de8d7ce0975f799f71c164b45ea2b868a267be6e000de910f258cba9327bbad271841064fecefdd4b773e4acacc54a01bbef3cb0de5ceedbfbf08d0798db4cd7c918322463aae86ee376bd0a5af4b378a5b1e016e956a5dcaf2f67b2dfa4097e4346eaffbba5d7d6bb924ab0730c5386270a415426daf3dbffd3a17cdc553c96a50a77023f1bd9874b3ccb46e9a2234ca902d75e20dc69169ed3e1af7472ec16650029f6ef59621055437a2b34fa1898c0ba88e2bd4a2b9a487de23e25fd2f9936a7fca8d252f0deb4adf06fa262bff163b57d0e13b5176cc06a2dec0b9f981cbbb7ca05f87f3117a8bddcd54830cca99d267fe802e2580789ab38e5726b1e89c5785cc7bc336d4746c26d52a49d869c914495f3ab248e73d7fc4d1b71ba4a6f6a1d03a6a0e7a2a83701a54de9088002a93360bfdd354185666ef7c48747e1f53592e09d9d84510a3f76f710dde79fa154e592b06b082c465f805dee6045555d83410d799ddd563f9bd40d3d8db973c792d7890855e8e7c76c80172676b8d99ae25c7e92812407db99875691a961685c8b04aee29c2f599b6e0ca20476154c6c9fabc07d2ea2cf603f57126cf81ff6bb3b8797f39280f3ed9f7ac1fa0caba9a495d489c8c9e2334a7775b3cb125021addddd79b9a8d808aa541a80f7f860fe28730b8789756662dd14dae947042b41a9e2b5a59ab0c794cf7b38fd9d31b4fa7158bf2bc9ed6475cb117d5ce8eb94c446a3b8b43a7e19bc581bc50c4bfc2cc11bb33d6f3f62b5eb497f2aa1540345d519354e21c193b1b022abf8f9db06ab427b54ef9598368caefce8cd2547fcadcdb616eb00e21f9daf291f553a57ae0684c19f68e1af3f82087f2b109f13105be8b4560e7992dc59d10131ef22f0985628f431c54182775e2a0ade8580924d51e0910e0154fe6d06007ff30a67bd7b376d3c9ac23656fd53ccacc61e4c2fd7055738e8c95a3dd1288f76e63f9271baa9f8c30a13026bb7a98771e95a7565d6f58e4ac3ebf855d718f75d3578baa6c4ca8cc4bdae10cdb2f3bb5b8589d32e58a81b6474f88513932a9e02e5e64344df8d5d01d16640f577bbb823c4f630029d890c3fa6d0af3b32f77a343d82bc016fe45b2538884aef135b164c8c0c074780c2e3520e15a89ef1bf45fb5e051903d54e424c9329e3ead37fcb6a152fd461b1b1227f4f1d1c048d817323dbf9bcb7f93342da7c909bce00f72ac1db618f99e98021fc686bdcbf412c8d3c0925592f173552dc1dbdb6e9ee0888c65d093755e835c6ba3e2da178d57877a3314e170f8f6e0d58ce4ec57ecd34ed8546c84b4501cae308571475e105ad5d97b089359ecb60611df2dcd7bd599a1e3c05ba43502266ba7d35adb89d31ef4568f54b24697754349007e77d53ff784e58a0d70077ca87a5d71b306e9e9769b84dd6f9520747a315f07507fe80275fffd75c44b26b122411b7dc6f8cd01f096a418df374911724abf25696afb34c41c91e15e2f6213b62861963eab27058dab932d2995ac5756211c7d2d36f26c0f07857c3c11f1826e021e5438e349a2ad9f577713713aea15a6cde517ffe523929a1d32a563d76e50b47cf14cb518a4170064a9748484db703826469e29a8a7d9b12a3a9249f449fb6c022d674292d9b7f59a4f4de85edbb90ba71165ec545aebffd9170e65a204e551c61e2b1708efa88d8d182847722f24d88a46e18f12cf32ad9367a5611f63ab6d87a06db1680b1eb6e88367d91fdd1a91ed16f01edac78be1d8f703bfafb7e2a6e67e08dab76eeb346d01173e3e70e94cb17aaa12684f02ac12f6469d6a608efbb5fbb207657b2ad643a9e1b3c26b04b7e9e80da8654f7b97fb97cdf8c9ea56967f2aaac38a03b6467f4a51f224560198cdc334c141bdb242ffa1789dd54ee3b7ce612a914f9f14f62c0e2afdea8f9f40fcff9fb1409c8cfeeda1604bc4839a6b05ff5fd2f2eafb60f20428b1dfb82de352086605a3178bd4e6f9e9e7bf934dc93f839257d03cae264b58b09c4145f6d9105a217866148cd7ab93093b66221308ecea6d1e40cea3923c3f83aa71e90e86268d586babc995725e1c47bcddf296477b073a39999a12d99f4a58509ccea5c31271cfb5470a2194a9513cd93bb9049cf8c24dbea037dda7eb277e874c8eb29d3d6d1e8a6c7839bdd257514523e27ec6c17c24659908ef41179d8aab0c2307ca3595922d9539a4ac9342ab2e286ab6cb8562c9895f51731c2f96f6c465a3880fa6ad63841f78559391286d8d9e9bdeafbaf0e771e80f57a6272de6cf1aa1828758b6ce101563a226f6d15b253394b6b5f9fff17b0132c9a07f56a06f0a156a0c60bd05e6245224e2fa3c6b0852ca85c2bf6a898be60106b8bffdcc9ded23ad664431c23247c0f3ef9b152638c5ef98fd321855d5231c52f256a2cd98d1f1dbac89caa76a46db3ee9c08df704d369556363ec6edab5e911e82bf68ac2760de43f92cb920f33d314754239da5c6eab51d663341668a043e5630efac00733eebba1e6fe1cb6c75f8c4e3742b9304fa980b8a9f8842857a7a5dab8991e72469f932aff064260fafd3f6c4e092f750d6490d03e9d42809ba4058e66eb0a2fbbf7384802c034bd04ad535c6163dc8dc2c895c8f7210cb1b18907acad2683b8dc2287ad6659a48d7ff8d014fbd56b38e4679d95583d93b7a72fe9a720b5a8728263dd914ae1580f56d3987ffc77ef27076a69a4e029ac0be891902146777e7fb867c9242cc0256c60a9a818e495ac8b27a0fa2d40ee2bc8ac1f7286a853df891e692d0a859118f6adb7beb4461645235862b587efa4dea033259f3f57f314efde91bcb3ec1797b4277ed5093a10baf9d5a04d817158fbd5169a97b6183574dc47c79ae07a6616c609f726c8797d15f4ee304f68fff9006e1702d99cc9d5d837b9c30ddaf50b2ded65d4c982e3963a6f27975ab7e323f8392802f06ed364a37c93816d1a2cdd59f5c822156b13c2adf0e70e920a55dd44a7f57fc24f1c87d7d36719af3777eac3d00b810794524844c98e9a6748392c6cc44fd61895b166d351917ab3cdffad283ea893344c5204fee3a19b28b1398a571971730b71bdc02148190bfb613e7e81b53727d1dd70d0d5ca2606d607380840a58a1360f6963cb879e4d6ed1aabbb5d89939efedc40a712408fa706ca0f45db10f78215f8310b6f32675fbf0ce536880065bcf7d4d06097f20467d51ea4d4d2cd39b3ddfe727e6c5a2e226926e12d1265e25b8481817401e0817f94c5df823d4d07791266f7110f4fa268c2c408f6c2f34c0427bfe0eb049f2a0544c8a85eee2a0a76e6c561e14edecffdd13a69191241e399cac59240652398f619334d9f8c358b467fd7a65c68f9232e338bc4d71bcd88231347dd1ed63989fd8e3b84607250683ae02ae00a3083348112f35cf076b0e8356b5f19adaecec3747c8bb75b1a27fecf1996e98b51393c686c6a3fbcd2c57434fd1f03391c91b1d13ac200ce37ff56ccfebcc371253ef9def64b217d6dec94efac857a7f0c22e8dccfdce1a7bcdbe955ca364fc087df6ce0e4732339dfeb5ba5bec7e3ca1a5ad54aec24fff6e4ccc035eb7dc3b0180b6044720e33bdf0503f6770da8566f439ca404f619cda7c14e2bfc01c55dbc5b710c65b65d0ffe8869bd4fef334647fe67dd1d558f1306c30e57a3d874b024c1ad2e2a5e94922bbbabc33966650809a47cdfe81d73c66c1d877278f9062d19a4084a691e44b4c2c197cd839df4f1655f3dcc437f3c63d4cb9d4d4040b262bad3bfff93e9239c13471505b62bc58daf805f02865d35d0104e0e195ddc74bb2d0c34b6a4baa4b2fdbd5541137c69aff3adf876b95f8db174f1e218be0e14e930aedb3d544379aa8018d7290d0c5c420f3d9844db00c12f2c2865b274e1d4d960141d5ab4777b1ece6ecf49f09b3fe760330a91012ace06318ebc4f0b71453c8d60af497d04b08d6ffaf74536b57f5e60ac0c4b2959aed8cf1f720e04a45e2ebfa8328f452c01e6e585d1766d115fd988fda2211cfc66c09c37feadc9291fca0c10b261c16156ff31c8cb09d8306f271cbb177177edf765d976ede993a274e85f3de5a63cf54dc0f69ada8bc2a592df52780bda6a51c28b3db1635f64d9a8be2ded5200df945c036c0547186459cd1af6ee36708008c8d6ce154ecb1e6ebd0c2c94d99548549eefaf469cd615e3bfb3dabceb50ee0cf911be576eb92a69f6df5a38a8bef99c2e099dd585f0510d2bc0827453b1d7b9ed358b6107ee29fdc9710b30275d7916a5d2e98df8d1774cd6005eda241ebda60505d3f65cf8d775c480b25f21fa769c59acec89eb595db1da79e82bf7b39ba5cea4a761e34dd49be8598a5004115d466b3c84fe2b7ecb0c82829aa9809592868c4d536ba904eaae3e2f0540956a337e3e7e85e1b15d597ba5e2a8f1b4237f2a2e7decc4a5703c4f72a5ee9ec091acedcba8eee5787c7c31c9c0cdc128d62f9a33e6eb87336eb51e9a7ec94e666c2b1e177f158882100da6f90bc4416e902cd200d61899911f45054356602615ef08de7673646e9b2d89ee97e07dfe1633f98a7f59ef6019b8f1140159f6dad06d4a07ef78610e38be09202f209f8279c358262fd2973333b843ac28ee25c9d3ba2be6cbaabfb2781ffcba6f3c2b97c895ba3b13257ffd7ee254af3c51412cdadcdedc80a1c63abbf3fe6df677af54141a1b24b048c1a42b4bfadb84febebe379587bde4b0f0680a7cd8eb1982795543cf3dfe7ebcd02aed88ead1502a4be84486e085435bbc4f7843c7af0290c3e6a6373ced51b306306e3fc0644b4631795f482bf72cf98dd296378a269ed2a1b8881291b75472bc9d08dc43f0d51101899ea7364fc503e8c98573f235b8c78abf5bbbf2b733f6a997bf56c0e3dd5152533b363d86eb434dd4fe38b5cca50a05b7711697d99104bf447146ae2f7c8f7c1ed205d0a7a4a2af0a9a6b07b861a51383b8ce9e24f6db3def10c0676a159570ab5989a08d2beb29aaae4a75885d8c1589d05c6fc28978b2c91494b15fe3fbb605842bb1d0c476a3dfb088601423e3c2d9e018803bf6199897b78f31b819d279a791a233e5149d3393c42fa28b6f4baef5ada8d4b80ccb8c6715854058c07901873ceffabe964e1e4162625301b40e8d540e29a95aeb0b1807029880526a6562ea798bef32705fd8c2e5d49386d92d3e1bc9f8ad3fa9a7d7b13aab0e6416a9f272845592bcc694e020c0747e2a9f6178c6fb83def8d0e35938ed835b057b2356fc1390db001e3dc9472206ea0968857b774b2a682caa83841423d2211bd16c8f7551e0a244607590fb061c28c7d99f6656ee16dee8f321b233efc5f18eba56b23a0a1e329c34c220a89b26867ec9d5ff6164edadc080a03939c7650024c98472b90e08f37448a58e404825dac01e88121b7d4a2071fda2f7f17867334ad67dd88d995f1e5caebc3fc5d28fc41b9380053601cd51643e2e1b87761b2f77ee15320a9d499a9428786fbc3179b74adc5320c4ea3c8fc6292532abaabed8b48be0621f15cad1e698b5dc637376b867783e947fa1c9bbcf0d309115d7778fe97befce22182076eb4c64a22c1e0e00bd7569ffe5760bd3792e23569b2e52ffc3d8a46d8bd5e36bc1921a8e1cacffc51a4fe2d1161156d6154824e6e00da4d2f72cf3e2f67b1354fb921151bc85eb7f53d4d2348d3fa0dd0586b9d8f88d97ea2d7626def3e30a7b88dec698a60e405905aaf67da71275f4b1ddabf542968edd452a5b1f43ebd7ec806dd31154366b8add2bd189deff5fe9c288addfcf1dc658ed8369ea7e708e919658e918251bbc18e982da7d2a7cf3a635b34f4bd8e7843301e506ba8e79c240a0ed140c47b16775508d7e5f2002337171cc6a07b10992e0c94f17b1, 0xedcd42739f4bf991201ce08248b2191d0294305721ab499555e15f9f18f666a14927c5155b2f018e0338ea839ab42c89e6f75ef184559bf232fad428a28db190f442ece3dec9572190f9789278295e059db5d408835a7bad83d292b44caca32b1fa2964c2c5138beee5825f0c0857340051874d717a7ab6571cc3e900334f3cf4ae18e6d821644d293d334754603078fff6d3c4a7f4ee3f98d0efac7d7b9d15f4d2deac846cb217bcb6133980891b60032ad5b3cb7bdd05e77ec0f8d3608207218419b1a201412fd81174c08bfd9db2e2fcd75aae7224fe50d8ef79cc3e41468b80127cdcad2c772a2fc00b78fc698e67dbef380530f3b18c7b0b836d6cb0c916cfd0a2f92d0329ea6361306ed85cdf1bf374b7be2eb2df86153973c15f0cd484cc62b5e9e5d1977879b17f767263158b5413b20ca1acdfd0957697e8b84ee234d98392d148ab4b231a1f62e2a0316a2fa1f7c0e22ef71a1c70848fa311edc7735b2fca9d9b88f7c7ccea6d0ea7476fa1fbca3c7603af920fda176adace073a053c35f866445b9c4ad3e5c55779491149be87e9381a87f50625eb61d9759470dc9df0c14257645f181dea50412e30a162aef01a20981104d13c4d818eae6e6cc9a73e17b1edc29bafe4e871935e4aaf0f3d7c87d525d55b991bc30155cba022ac65834e0ffc9439d74641ea453127b09be65db88b0617bea7398ea3f8ada69c34edce6d7f2dce8b184b3931521bc1624ef0b8cf6f407f5b41b0b8b555da5cf494e0500d581aeafe74db43dc26d470a84e6221903fff2e928739b90e2560628ed8154d954dc3f9ce78874db6a97e2058827e1f5a132977e6e0e46761255c3a51ef8f5e8798b13bad434bfe4037d452bb1f058569bee16eb12821d79f225dc48f946093ea521393276906130ba6994cba45d1ebacda75fb227f38934aa21e381aba7346cb472070a62e7492df6c643d245f0e4e2b7fe7dffa4089138dc39fff3339b13973754e2db771a377a379e286f6b05dcda437476714e8435ce8f82217333f0ca599bd8d4872ce695fc99c15db1b3d571d629a7f191f475f6e9866f432bfacfd2c2421cacd042e7370c6b272e60876bda6245d0409d901ccf12e50b31c2b8e4f04b7c65093af958eef71a8432a8c23b99296329d88f4124f2eea342be4df08bcb30e18d4264ef6464fb07579bdcaba6f44074533173c63c1f7c450cd93ff274be40028ab499cbe3ff77d118ea8fbdc6faac892d4cc7d9978e621ec5ba2055fb0aee959dc673e2e33692de67c213e5f2dfedc1de508a2f87af14bd05cf4555fcc4913b5d0ca31850ae2c95dc15f34118ec79a76f26d2eb684bf2ca17f018f1319e69f5d3a6ef677034a0c8ed0f4957c51e9c10a1012b0d061c76b1d06b9f1ca6f81706ec3dfb358036a48084c2c10270d49b575821f7ebaee941fcac7ebc9fa8d5a5d21194548ab376d07fb7e076c5a5b4a80db7c738ee1a8340f74f10b02c87956393ff7ee4779729948440008160182f7e9e18e53fc0139d6c7dc7e54b5dd3e3f688e8ca3316e377fc93e71e3885d9965059dec9c655c74d0bf3328127f9d8e35525c69e95a5ef1ed677dc223f2e64e00477eaaed0540de0019b41df05ceb98433fc63a7a8da25262c135d10657b5ec28d74df05aa2c35791b84cac14116cb0292aa28ef6a3d98ff89071eb6d78a32bf719bd9c8fa0a290b0fb3eb70d5bb3f538efc29e813cd8a6ffa9a1db87db61fdf92d5cda81254b346e65be3a5ac308ae28feeed12a7602ce0debb669e4aab80bf77a72c2d6de579de024a9d7579c81170668167b3d6ca0162ceae3972073545e3e36ce75f0a2e178888e0b948ab3ebb6dc48b3afec84b8bc35545a429001408110b1a5f56516135b0c99380755cc7b79d1eb378198edbf2905741cf68e7c2eb2f204833aa8d9a15dfe4b0d0518ec4fb6d00e372915370a4cd66bfdc3d70f2b25d2b70859ea717b1260ad97102176a8ace78c6cc64cc37d0983c2a090661e01a0a7af1474ebe9429e0560f46f48566d721fd369b116f1c828ccb4a1d79ee702aa37c7765a3ed825d0b672d7fb502b0012d8979dc86fc6a181822107da1998c1dba62d2c1fcb056b110a2ba43fe1c9e90290e806be53beed7014bfc5b2041f8b11a031a69a60d13e37ea44f279cb9c3ac6ebe1ebef2064597188bdcc60b691563bd1348b84d9a7211d3eedb130a7f2d5235134f9b34a7a00238e2d8f5a93eafbe84ad496376a72750ff645549f6c8dac2460964726f7c7d2ccd17301f64a951ed521b3ea2787e3c12c97258019cb22e45c84e7e336f86db64dc385b6be35e36a96027a55d6a08be5f578f5697b8dcd49db813949e05ef5acb67f6531852233c26a418be15863a4b6468a7b4ce1dde758526b586ae9651c69938cb832b6fb21f390542f67f09c2805832b2d2d745397994ec5a3b76d970c96bfeb8addea3c66d0999079d89efbab628bbb5227222fa8bc8fffc10bb73f735d10a2fbf95c2328505606e0dbdd82290e709217e0e316134d6cd0305f7034ee15b045da3c8028cf51ec5a1dc14d45637f85d618d136842d82ef17097e513d9c3a88783fe1c26e5ed0399becbe6fb313abf41f77ede762ec25dcd6464111dfc70af7b6777d401a1e516bf8cdeb05602c6f804fb720f31876de9eaa08854101d4036e969698392a6eca4c16b93bacd738d483c82de1c1813ac2ac362c2cbdfe95e61db93aef26df5ddbb204ab30d63f95121876f9aaf053afd656c483fc4e398b18d901a7a987b914e0a622f784b6af9c20211a671fdf765f3a8214ba59605189b4e9576b2f253cd4fb5f0336664ad00e74471dd3cc11694259f0682907e502a70ec4d4dad787655da4a8822a4518cb0055a0d92ab9885602f6e5d305761ba968a43ac22b48d69e23ac2da2ddc457967215a1c44ca1ad72993e29681f6409da877d3e3b5e7f609e8b9abb3ff987da7c62181a560dfe7abcaf65722605a1f9828e010e52, 0x5e5ef0dc46a6c35e28cb4b769ae4a5d9916733064ddd124e2f15f1c0cc58a8a368834b0abb26e5dad7d391ac5e26fdbcf4ba4dc51bce9b4b91e3104989e27b6a55d00affc28dc6b078ac8cbfd28138d5fa380c33e277bea85728e5b1f43cb5afc5c0855c68f8f8a10ecae66fb4774a9318b7bba600674d3cf30bb5333d5c098c402bc956d9f54030c2d078273e429ed9569ad61208eb1c8e0ce0ebf07263b49e7d725c30ed2a6dba755d8f0b573304170664dbaf412b37e041b78842c0740da579d001e4c7e05d3d6225934d25525309b6902a80c75c06ae7040786afa026dbf9e13cb9552ec28017f3b15148c340c231fb6ad0c4c46043d14d006c38ed7df73a3a04ed45a3cde4a6b6c60b95e8e9b3153b9766179aa48ff1a2a6ac2bc0e3df65d73f283aebc2765525c47a1a7b2d408f9b7f3bcb594792b0533b1deb0f03fe6c4a79266ecbe32724a1de30eb771de775df849d7555b52f6f87e8c8c8cdc320e34136e4839d815d42ba91e3d65328f6ec0ae732eb403419d500c9086724dafd7834f960775db82466eda98acfd19553698a87ad434141af06c7ec38561a3f09f4047a02ab0fef736811ccc5646eae19beb275213e98db05ffc653fe337aa9b6b288b903d4ec0d45cf1afb7c1bbb55642d02a402e29bfebb42f8cd07940a8708f201303ebd60443259869fbe291905279e9ece7844dc7e4d728de667b08f00075642856fbeb6c38ea7cafb1457a1b554fb601ab0d422317e004376385c96d977e2a996f04d1eb0e2af4070e5430159ad48a14dd35c19e2e848b490cf1e1c8c2ff1a30a4fa91f63dfc249003cbf7f75312921b236afd4f5abaa9f03d4d014237772ecf5937b85ff59e606fd693aba6410f7e267f643ac28bb3074e752dd3fc3c57ef30e155867641b434c0b8cab1a977e87ff4a32f3157b8203a56e57e30606a93e9776c6992fe4d3f1dfb0cd8b06b5c12dd7852954eabccdf7d96005c32159a5782bb9500ba662cc5a90ef4c470cdabc02749465a18bc748219aac7541e0104121a5a09d1ee603dcadea9596e2e9109f2cb9f8cdec71003d414d700f304f1ed4954ac924acc320ed4d4e21a22eedce09c2c277c1cfd23815d8df81ea8c05c2f1b4dde4b1d40b0a30ccd19659456dfb45601df88363113c2e618fc5ef5d9bb52a2f9ce8ae2c4f610bca6553b528fddfed5488f16826aea2f89d87bdc543f37e738519cdfdc838482c98277827f947f2d9cd3f7f60d5293bf42b2838bb93d3bbbceec4ac3c4e8fa1e1deb5e6aac214bf42f75f7bebbfd3c311b9390e9cecfc6aea076da6e0ea2d70576563449c39b69b48a7845631cf082f8127abd700c76892c117960a39cf8789989c6aab4a164dba3a564e442309f6e86d19b02304dc8536486035ac43af9e39383a95b84093628670ab2, 0x8ce8349f036a36b117a399535f6142920a35c0a08ab92bfef4a8f8dc9ed340f7dea54c296008ab079afc829887468ccadf6ef7e31f6fb35e312fbaa91c3e07a65d81289d23c1e820172a1ec81a9115df6264b4085567072ae1d095ccaa597e2a71d3d3f0ae32202bed262452ca2fe450cb0fb299be863a932b81d035131bcd92df64f344d7a319b94e23da5380176049b63087e2895991a6e6ca72694c0673a06df3d25db747e41ff8d33b2680d8b3d5b83725fdcb232deefec7610303, 0x38dc5ac281767867188c8522dc817cf69606d7bfeaa103c49c42634a74e95be221f89faf7b2e517b7da9f943de0838b4475f4b94386afeff01c54549c4d26140fd1d65eaf298d0727193ca1373c75afaa09d9eb286d076bd0da6f1023ce5881f76274e063491929ff6a4c47a53bb11d09a3ca38b2611414e095a07df431b3e634ff76fce0237a80023f38f637b141cbd56009f263b9aa86888a29d4e4d1613eecbdc34cc7d28b2232a43226102e5, 0xd11cd13b48440ec7b09d408a2c658fbdd7d1c082aa831f920680dab1bb95032a2be222dafbaa5035aad6bf16a30480df551cffb4cd2a59d92bdf5a99c2ac9148f4020164, 0x4c9b0e708698c6416737f527dea29b4c403b823e713a5d145f5f7a7c59b8a6cf69edba7b1c5382a10ffc8afe2602b357b307f39440faaf73a59e583f1031ce3cefcc84a45caa8b8b6c35cc3cab4d682325a6281530c5a58e1e6f801b9c289d0c00b15e0fe0b430345d2973bdb0f4f76c50cef13b6a8c1b8794cdd11a596ae916065257cb9d52f92f1c1b6126891dc5ddba8c7e0b7d30c01e9b006c70c9f93e3a9f7a2b84e07cca974e83245c6d4391a78b5f3836e740991921d4b939a83dc1d2a5dc94cfc5def5e40be0b34ba06ab9047f6e01438a219a9672b4b7091e6a7bef437900df932215c06c460fe253dea8360c8db426ca155484ea687d796afd6cd4a1bcf6e343e1b924222b34c70de427780783c1a51f4988fe7bf83bc36a68aea2e8bf4e8d1d9ebac7eb4aa10bd42e65fbda06bdce98f0ae12c566cff2619abda0bdbaa4bebc7c7265ad3358ed0cfb159364593ff26a0e91205db52bc7dfee9fe51e6b2ff13f798a410414, 0x3693b8c28ba283b59ccc6a6f9ef5c2568ea125ffeba7a47624ec29b08a6776de13f0050b7eca390d55092d90bdafec7d9ce9bd90c343676c9d2b3ae2e6361c664f46fd7613a55c2f7fa3e9fb2bd112a5d5b020f6803bd66913e4fe9e0275b498708cd0e1795e7a91ccfc7c786753f51c8f55312349abec8413128e8098eb590710303, 0x12bdb873e58f95321985c1bf18248f1936e5f16cca30ad25f9e122ca599a8c4e4da0bc6ec260e97c7477b9d237d93e37cb106450d5b3a443626f39482b1fc742ba5238133bd1d25cfb1ef6a58db7b777283fcfa779e7de135c65ec6df3331fa0c6b987dd893c25d67bad80a3852b0885ab1c8e075dddc0012dbe52d4284248967ed33f6d49f5afbf186a16ba102b4, 0x3c6987ae4d4c7b0373305994bf9a14f18210215fb01eea52f5901ca1d2cc90fe597b5668c4731b778cfd2f4ff23038779ec0049d3280516983aa5ae59ef219b4a6d86eacdfc4652bd4e9dbbbc257752590f98e5f939bf3ceb03e02256f7cbb67a59bf4321d28a5ffae3704bec0ec0d6640414584387632bfb76ff02e9a91cab1baf8733c240f5d279fb7314d1a92d0d1d68504556a41f2a3950f9c1a110f3293937910029b5d6cebd75677c3638ccff9be10eb93c5c10e79e874b7bbd65f2e4137d3f5c12072acda0720fb2ec57023e8001141fe10f81ed10e5c21ac557c32bde5a0f9ef818aff79681bcd4d4123e946fef18bf804d11e015fdd7533f1fdccd8d25a8179e7be8b64c52eaea636b655dcdaf0f700211611bbf1d287b038ee24b315f019a3041bdd7d4fdda6916ca9dacc616f2eecc1f5501c4a3a37c126ab50e7738c57d30e0e3faa4f108a637a35a77b132fbeed055c8501193b115c16cbdf89286400e8a8c132055552d7007f50ec7dfe1c6b20c84ea9434b10eb9d7cb08a9996001fbc37b0ce66c3359060ebdcc1d1d9a92dab65be5c5f5f7bcaec153a017d7110238df5a59cdf5f2fda33f65f371150696ebe7737ed637ee17cf6321339a312290ae198f337fc17da1d23c101dfc0b25171d83707d3aebc87b130892dfcaccb18e7b0859386141c421cedc0dd8ed10ba0398062727f5b479eccbc88dbe64a76e12d13da2ba4714a666c9b8ec62b1f8301390c25ca023493aabd4d25b7cda02d55f117e202856fd527177eb6c7d6156d9816f514af7eb0113ab4a35c0f27cc3ac6f0fcabe557fb5213d226503bb86a572453d2248019d63564dfabdf19e53060e75f156979887da0e2fecefa547faee8a944c772914ee6a3cb53005dde87cd1b6cebd764a56fedccee75c5f47181fa797cf8221c27663a100bba706d0229578ae022edbcad4dfda356972f1e0015cb73e8d0e1c80b92d2f458852e87d9fb0508ea830b8d0aa21d59e9679da2bd245be0ec375e7ee799523aea31d83b646787e0020657fff312dd899d6919a8a15cc6cda4091ff9c6370e109217e86a4a459274e22b050e67194dce902969b9d5053d6bdbb8f063d8f67421d2cbad9d91942ab5f815380f66a187e6bbf0e008a469e23cef70ae173ed4996b748728911e6810a7d6dc25689d0e12d8dd826978ee9d966e35f069601f0780a8b46abdc6fb73c9164548d5cf651a7b13ac5257bec24afb61c2a9f04ea970c072c9cb01706c99a47694a68c405a68c734424203c49e85caa007c657cee9c79b1b2a057953df85d498308ed0922d526293971a17db820b67dc3901f140820a88bffba8fed30b9de29b73b41fe4b506c1e77ce55272f4e194d4f8616c6ee193d75afdae03b1329a296931a1308d0cb22ca25944e3b56f1521275c86898bac6d955c1a1f96adf1a0a94a41e236ef4fc30c2f6f6f002e59fc7f05217bf4dd6320673ef4a00abc9dcf5503277bea5553034c0b3bd48cf1d5a71fdf5ad6448f0649bd8584c713dcf24e6b36e7feb3b7c1088ae2db4eab91fe816d48f976b5d9f13a0aac07cb747f726854407f004e086eeaa13e4433d32325e158f99be058cb8f1e7d4130242b0ad811894db4c2134a39684ee0e11cc12d141d8643185ff410d33658a3b646411395f7e68c51028b36c892bfa18b02b1be7d72436d0de30b6483f75065d91d08a7b9c17f2d066a9241ae61e0c03a83493d8f4e67ff26181006e534b3dde10a99c538db32e64a3be0304f9e45c1ef5065cb6cb7edcb35a72090665c3fb56774974af9283dbd5a4b54174a573310afd40c2a0edf5519366c6ed2e66c737c8d0f50733f0b8cc394ca3498b49b3653fe3434387cafeea404dd3d86aead5371e10c6148f21f43957d07fbd531121, 0x12c704cf4eaf524ed5d97de079f29481f0c009b1c2af775bf94cddcba28abbf1d8793be51abb713f377e2fa68de0b1882f175520fdcd9459872eb2008f8fc5c865200849e7c63b992caba0f1d265892bf413b560b8f58ad75bc4a365622014188653142113d5def87e49c487ded99960b1b528d98faedfa5db793b6f9f708fa7d9064beeef65c69166ff87b45dd96aab0aea4f2781a3a15acb20ac4b318f6ec1c3c1b81190994fc9f198e4e975aaacdda736f23d4ed10463, 0x1012eaf53ef5538d7e2dddbe5718f826db924f23ced2a3cd174e6740ecf7d6e24e573f47da9c5e0fb3b8154b5cbe464732a63e40235c62786defd0a284d09db9792962c6ad68c7a8a53b3aa85f573a12fabf04cb4201cc85125f6eb88385dbeb3092e8cd2ea36d5e4de075a1d87138b5a5eaa8470469499af8630f0599ab095cd9037f08b174c41cde1a991601505fa6b43b771168928cc8947ef6120c956698840dd753d86809f8f8dadbdb001633b8b6c347adf9398d8c693634e4f02502ef199874d3641f5f2aa32c1b24b4c1717f49261459e2410e1684e49e3d8d73bffdf590572cb74d3968e19adacc16b9f46295cb6bfba3bb21aa585137aae101d698d3d19c34ebb49030ab684b5af7a68091aa60ce03c80a8ee48d5a3830f383ef803de32e9e3dd3e5c6aa22cc490d8f1511a6f529fe02c9af88de66e05da55942ca674b9299be81da736a2d2711391e2221aa6cd7bf757af7df206bc33ea3279fb5c0553, 0x136323d8799095c007a167f0f68982dc59bf60c03f0e63259049e95a4ac856c25c9d251ea3a57d470cb9d1a3f272ff1c8f4b22d688e2a4b58aed16e6d85a9c8a18eceaf547cf96ff24054c4e843c2e4a9c41e07ebbf807d2e7bcfe1aa32ec243094feb550a4e179d6fc0f76ea37890d9c531afb2194fd04e27749124b06ca95173ea9a97b39dc04528c8c2765725af0ced932c6b3171cece20adba003664770c52ebb73b01fcace71f7a34b5f9a985ca857e35e7aec995aa2a77afbe3d507c7236cab046f4cc05d27b41dd1be26e924f3ef40002cd1b1f165d2f81c78e414fe532cd80e97ece27119ff0a3a0ee9bade4e10556984550db3ba381a7de7b9167fba399b1e54911c09cd7b1115a6caa03c185feedf5ed7511a6ce15215fcebf1f5804b41364439c7587bc2001f1e830b1c0e7b38a2a5ec9a5e31cdf7abbf1719a11dac0046cefbd32ce26616d6636d9f870498b411f50475f20ee77c7b52378df89e01441bc88f96775012c10ae6b9e1eaba6692f04183e157348a9b9bd33174a172251f80c1f2fc408d78c803ffc7b5115614db6dd22532e118268f1df5649f9238e93972900eeca88ad5c8da980f5df76c82c9539ae0079c088f30bd3950effb2a3a373d37995ae8e1e95a10e96e631a91a238bb02c7bce0e56fdedd051725a86f40efd3009e192ab205469d0c5a378d1c456c810165507f0bc58735bb59f22ba17b0d08652aec921ee60492c7217183cb185004408bd106515529ec0731f086144f4c4d2940eabe00be22b86828304af424f69c8a729cfb3fe4ddc58d3038dd03e2979db8c33af030d7519ce6f5b03fe9a350a9d00e4a9dce5671d6f6547bb9d6e4c46e0244f06a373f9136898ffebef716f3c40d6d05e2e2383db5067440962266d42a7f23e59b0089a9813b816fe6bf0f328cffe0b984bdc049eccab975f43e263983fca5b2211fb0a86339477a94816f6a73cd4d2e6a16a8aa9b0cf28bc9109ce51c508c693b9ef89f0efe30d08eb1b15824511f04c2073640ebedba07e4ee9260d2f1fdb0e89dad6e9731a6e29bf59979d392bd91298f77ca9dd8bdf3131d616b706d47de28831a8e12f0ca79eae14f5374988e92b7180341bc06127c61e0cd41aedfbd5fcd995d71a43c29fae7dc62650771fb316344f22bb7047368a339ef97681feba9c0a837426969f9c82710d46f8e836aa56089c87a7f81deecabf50af716a3a4785acb0334307fc36e5cf97db9f5e609b5deb75a68c931178b6b2f7f888ffbde067c6208fd58826bdb62eb97632f3773b52f7ac4d9e40750a9375f3a080d87fce97a34c6e18c20367d3a16f9e35db5d3cc1008979b6fa05daec536124eb38ccdfdb870a84f7fff88d92dd7dae2a83baf577004b7cc07c2c68b444a99495f05c6c910188f073930e4ca014f89a3088d0bf96ed98fe2f48a4c957cdff64d47b14a8b2e5d101c70e60a7e531e678f7f7432e9689fb3118ce445437b1fc9abb6577ad15c7ef298f252958d14019d160a8f9399ca2e59c8f8038dfb2c708cc72fe3badb1702a5e2452a116bc132adeb885e393d4b34d304bcaf3cb996e10ae5895a11016d0f685bd5dc0bff8899b42328f8fb28e68ffaaed78577daffe04bb5dad8e3ea213d7adb95b964ea31c9c6ba5cb5ba14c1d9e22396cc9f1b45d0b0663099f200aef789a2d306a41f21adc7d6b02bdc8fa311bcb3fc9e997d691406f1e7aa7aa2ed4c8e707623e8069be3f9f96298b1366f50b40052116023eec88ef3a221751bc1b3850dd29afb1aaa76a7becd7273adc1a4fdf18b75e47b449f5350aebbe52cc10bd0cd7dd33ec4b8687bcd37ec39f078173ffa77d3d7d3005a0faeb79a20aed573621455ef9ef2d2bfcb321de5f499f57e6a261225938590def092c0b6cb901c6d5913396f26f97b19917fc6a7da40f8c7a34f4ed7ae5bf36a4b613c84c2f625f2126eb3346545a73f6f62519371473520f0bb0617aa4f1ae8184e49b4951fe0909ecb51ac0da6ede186f42f515d61582ecee2e041afe4a3d42084cfba74eff51aaa6de1a4c4be8243831fe0b6d12db1a0397b94ed5ef39ef0bdc5e3873a699a45cb5c4a125fac662beff3756ac5c2a4f069e3fd095985bc110b8a01a46510e12ceb7d2846b3a525c4859a20493b2a213fb22330067a659c21c74617b54cd245bfe39316136c1849015d38e8fd0ba47d8aa1b1894d241a0346a4356c03a2c08087bdac56d0c4c0403dfcae7136ded4afe17f3b837264b39ab39bce4753127541745fe810e00eb94d2448ea7acdf1f7b5ab04d0d5d4de933d117f7aaa46a54c074d02fd8b056adb7c91f55181957800752fc36785eb252ed5dc03a4f1a82409ef29a0c3331efcd44d3c9fc6adbe363aa4d119a8f1fda3c80502b18aad7f7c6aa2ef1fd364e6ae8c1f66bf006ad0072db0ead51af834f88f9f865322271e8964fd69687cc8ce5ee549e77562e8619322484107744804591056467413a38bd119b2ea1c78ce1ff4d025f76838be71cb344522b8b9d6b191aed717418817a5346b7525c2f384dd5427ad7a6f1aa627a9573e0a19bad20e517617980ada204ecc17c0baad462333801d179e0f4ab071d2a28b205cf73799b73328cddc617c61e4aec6eec0a0513a93ad96454e914b926aae0e67dcf61f53215820dcfa57ea7bf987e1d7fe340819e0bbc4ce7ff8d0e8efbea71953a16f1a283011e5f5c2946170c124c3a9bc2cabef3be9132e2df52b5a3ed07b1ca9b7509729710e5b48423dfd55e187e73b186fbaf504bed30b5974b23a94929c3433896f53c1e3646b46e76ee508042546fc1798e8e964ae7d42f65ca590e46a70a04d99822865e40e5902082ee1edab71981c773adc8eaf99d5646dc56363bb361e64ea70f2de043bc37dafe2b0a23eca49153ea6d043ac63aca97eabf9d384c8f87e68bc756523b6abbcbc11220217cd0cd1b792c2ba13368ced5bab7de2c8c342b36a035d9175341debd7a90c0c8408b1895a2544c7091b749a1bb6896c7309aae8b7dba30e42d87407b1957a5b7b951a3acdc1070788bd89cc76cd0dafd4486e4d1675686b59cbca8eea26061fc5bbcd17ffdce1d0e6d3ff7d9b9dedcbf068d947494f3facffb1768879cded394d6a9879cf8ef7764abb763a1d31864b05606655e61f9857ad4e5253f7cc87fa4ae84ad29c99499b8ef0d566797f688f1a54819a54e09b91502688bc6cef27d83998db5e8fd2befaba61e87cc49243953219af738c46f655b0d5099db0ee57c92be6ef92d07bec68cd77709ebcf591661b993974c8182021e890a96698bfc4848cfe4c91a5f2e36a6f4f57bb02038fd8a92884fc2baef81482f681db258f71125ea3c9a1c061f5024c3f007713c96c945df5ac1fefc1dfe8af34a587bead1a7bd7e341b58f331afd88447c9a5e8a59e95a9719d3073a281afb2ee950efbc09508b54b97284e04f767b22b599215fb66414217445c5a1a45955f0a54fc4b7ec04be29061bb6c379b1a2190392d78968aa6e70cd632fad80cc097c9d360f1415265971dded8c4abcd1d8f5d7a65ca8d5b07027f08c30889c15af222fa4665888056f3018a5765da43b9f4a6470c5180db6aa0b93b498b664e48a3f6a4640ab045c549fb4573813bd94d55623caf59aec276b26ff442c3ccbc288343d98efaee46332afda42b907e3fbc6c84568e7f4cb8ed021f0d8c13e3358a05629c87a35dd4f67be8600df8bcf39f8a2b0e1317e27ed85072fa7d99b2f63758e5c5cdaf9a97cafa3b7334ecf3d2fa7e84337ba40eb39ffb87248d3e8c0ba063121ba75e65e2324a25fd6793227d8390c17dc44f76a19acea0fcbdbe8cf033f15c7632fb6d3af4c4793cfdb27ec170a9928681d71d40b09948e5cdf00174f175d579f817e74ed650cf6eaf63c19a8cacbb0e8f281af2a00a895b09c768cacdd956e309eea3bc073efc8d013a8e9298d6046ae2b6877d63f553a23ea19189ece66f62b37a76ec83c6967d43fa740cd94dba43ead8b737c65a5e5baeaebc5ec9e09faee3e1cb6d3c7625f1b86415de2d3740319ab790e77e059bdc668493c8655b9bc86890e4d5aa726e03961e977ddf60afa554803f914927c425f6e051ff747914ed59ffd348315083c4c81c61f6132791698cb1384db7f237d69c229432f0ab2ff87138a877099d6f3e68de92c8ab2e211ab2238a4e4a65cdf271d7bbb24057a92941cfc53593e73b857da4949a65b07ade911f37d8c09c31b54cac5e6f3a576b0c74465770fade8bd59166b4679b873273560eeb4607adba9a7e01ed8fde510831a9fc5a08f0e8586d1cf0010f16c891e457ad193c19abfe9f21ad47bbff59b562acfb48c50bfa4db9ee1e13677fb2ed4fd94298ed7b0158dcf5bda8ce2eb9ade51aa988476014671fff71689ed46cb8cad981010756a62d12217d8947a40505a41f6576ea7fdd53d5b221798de414b2944f8521563f2ccb33a98a86723e88903bd8afe0662ed75c9e5e3919a3b4c9eb13ff99e2114e59e24e7aeedd517dc1a26b8ac2a234e42edb444685c36178a2fbea4f6a66c1d320bb8f3b572d960dabb8371183d10148aad48678aff8757bd4800dd76349b11db254418c4bdbafb385196d24c43bc0cb1370ffcf8e031a67e54beda1cdb120feb281f29778d3c09f4342809d48a486d544487aee0987450650ea5212909f49d2421ba2837e0ffa6dc33a51518b15c35baf06c8be784a338426e46bbfe6ca283199c1c1376aaa1f5082af32e0425c0e5ce9c34b95962cb2006d9655970f47f45835131326e529c7f03cb0f3e912f556f2cf457e4dc530f62b185412e7fa4bf1d2e820a61b5562edf69ebdaa563880dd0298c051700b639ea814c375a4297706957de021f771f13668b8c2d16d3b5af5fdd82a0582a3b00ec6fb497b0f365586bf0f9f7f5e75e83368f446c0c5f891f60450a3ce45eeddc49ba3e7d89862c5828db512563211e9bc398fce10b50fdab7e43d9931757c5510c7630917d30113dee54b54b18cb474bdcadcb453ca49c55a0fa8b44a6c1c1fbce67896254f0206b9bada078b085b625d64a2a8386208ea07371f628ff6710b84446d4eb4b84de5ff9b795746ad1134b4c82ca2cf5b6f3cd7840fbd96b0f1193d416f7827b1fe672de0590a13ef37c61ef38a73749909f741b3ed219f9dcd17b8f1ef918dd4fd40da7629d5dadc398cd42ddd4796a4a64ab0e554031da0b19ceb1da434750073284e05e5f0e029b83fb4e567884b44dda3687a4106cfcffd6d8781091b1a282e5ae4de682d471cdd36b9af36ebeae06ff4732edcc4fe63073197edd2c8f9154f330497b9d83237a6f8f746e37654b33fd027449fc4b595ef685723957136bcbc96efd9b03175aa7e8b2c82d0e345809ffdee6d2753773c7271abe28bed27eea1c0c85910fffc7023567109611646507b111dcdb706661c5275c1edfcc6432fc3c6766c4e025d4ae36a80afd7021b838f6ada424621b2e89b00a57ca7532c0dc3dc041a7a7b395bc06c0df7ef8dc71f574cfc358434de53bd47b4058094911eff2ada23ed234190050b688fa41a07679648b2b158862cb805d8ed3d0ff239e750f69bc60b163494404025088cdf98fff937c9e29f51f484e7150197022aaca990955ed0018f80762d3ea78271d2334d93c10cd50f552d85fc0eb64e0ce3d0906d5b493f980d0b70563d5341a76267e8b4bc80191d3ed9df6c02869e318cd87d76e6336ef45c79ffae346e902a5164f023ed30cf87dab0a0b3d0f0de1, 0x6acf377b2cc5987c0ec9fd109ce6aeb44f1fc54fed741ea41a5db5ada7b913200200a7, 0x57fddf8e078e0b6454e3c303975ba25a86a8be30fd7af7921c66ade30fa6cd7b3b7400a43d665b7588d9d8478df45b4530874bfc3942ec730d8881527621cfd236e197b85513040e68cd9eafab3ad6498257fddb5b849a8f32629606a13510f470c7efe9ef826eadd8c9bff3ac56f3e68be5db1026b8b7540cf64b01e25ad1059cd71612b8c8e911fc3fef83513b438f39982d0af690b105f74010c828902321d84f9c59e46925ac0d20deffc2ac538fda800bb9801b5eb3db7d0c8cde860c336fc7ad1869452e5baa59aa77a7ebd5b207ebedf0b06e9a4830255]

theorem t12_b (a c : ℕ) (h : segR TR0 Tb_0 12 6 Ms_b gs_b a c = true) : Rng (NoCfg TR0 12 6) Ms_b a (a + c) := segR_sound symTR_TR0 (by norm_num) (by norm_num) h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked_b : ∀ M ∈ Ms_b, NoCfg TR0 12 6 M :=
  Rng.mem ((t12_b 0 4 (by decide +kernel)).trans
    ((t12_b 4 1 (by decide +kernel)).trans
    ((t12_b 5 1 (by decide +kernel)).trans
    ((t12_b 6 1 (by decide +kernel)).trans
    ((t12_b 7 1 (by decide +kernel)).trans
    ((t12_b 8 1 (by decide +kernel)).trans
    ((t12_b 9 7 (by decide +kernel)).trans
    ((t12_b 16 2 (by decide +kernel)).trans
    ((t12_b 18 1 (by decide +kernel)).trans
    ((t12_b 19 1 (by decide +kernel)).trans
    (t12_b 20 2 (by decide +kernel)))))))))))) (by decide +kernel)

end OpenTargetLeaf

open OpenTargetLeaf in
theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H2_R1_H3_R1.H4 := by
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
