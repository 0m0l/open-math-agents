import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H2_R1
import Mathlib

-- Credit: adapts the kernel-checked OpenTarget maximal triangle-free extension and search engine
-- from R1.H2.R1.H1.R1.H4.R1.H2.R2.H1.R1.H2 in lefttosolve2/open-math-agents (Apache-2.0;
-- Upstream NOTICE: Copyright 2026 Guillaume Baud and the Left to Solve contributors)
-- to order-10 templates on 19 vertices with independently generated order-10 certificates.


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

def L1_0 : List Nat := [0]
noncomputable def L2_0 : List Nat := nfN L1_0 fun l => ups 1 1 1 l 0x1
noncomputable def L3_0 : List Nat := nfN L2_0 fun l => ups 2 1 1 l 0x2
noncomputable def L4_0 : List Nat := nfN L3_0 fun l => ups 3 1 2 l 0x2a
noncomputable def L5_0 : List Nat := nfN L4_0 fun l => ups 4 2 3 l 0x5724
noncomputable def L6_0 : List Nat := nfN L5_0 fun l => ups 5 3 4 l 0x3720de6
noncomputable def L7_0 : List Nat := nfN L6_0 fun l => ups 6 4 6 l 0xabc32a293108
noncomputable def L8_0 : List Nat := nfN L7_0 fun l => ups 7 6 9 l 0x33977d0326d1aace37b749
noncomputable def L9_0 : List Nat := nfN L8_0 fun l => ups 8 9 14 l 0xde599cd44cdc7ddec3fa35f603b5b8ad7ce2a6c
noncomputable def L10_0 : List Nat := nfN L9_0 fun l => ups 9 14 25 l 0xc23786253a3c599a12c6871e2c0814472356a1a4ac8c7a0fbd1c4fa754d7bbd06ea1efb66e4df2a3
noncomputable def L11_0 : List Nat := nfN L10_0 fun l => ups 10 25 46 l 0x20be375913afca056377d616dfed5f521c9d2f1fb108cb7c6af9d60ec74fce544eb794c45adecf09162fbe6d63cdac65e2ccba56e7b2e4fa4d856b7fb67f77ae6d3d644666b496f5002535ce4c6a02a7ac1f35531
noncomputable def L12_0 : List Nat := nfN L11_0 fun l => ups 11 46 85 l 0xf1f0a825a2bc78963b4624ffd2ca493f5f7054e61f5b3e967ecc79221c86b628b92af627ece63dd60cf2cbe89b3853abff685738692bfb687503085de20dbce69645e3fdc9290c82717f02571d815127ca161be4dd4b790ac13a1c729696d458ec62069af7e529d12aaf3d074329d6101fa48134957680282b967c73de1a502a1a9d240a11c8b38fadded3def0034bddfe05e27ebe150eb6e78681e0d35bf46936b735ebcdf5e4b10bdfee1debdce79
noncomputable def L13_0 : List Nat := nfN L12_0 fun l => ups 12 85 110 l 0x1dadd540c9f8c7fb723bcab65e317e9e6d58b58cfc4ed5f686673f553b535839bfd8363c5ff886191a90e806f5476cbd8d2423b16a982f3b222a61f159b7e1c409866222209274b48eef64156ae18addfdf662b791ffba0999b931b3d0d44ffb58c65c9170451f471d3736c6ad87d6635aae58754a0d10133d9fa87d27e1f5cf5f6fb58cdff2ec371d8d36113e57b03c6852b4731f0d60b025c0803631b0a98148d368f74cf56f1621060e6e9ae62ec23e29cb1f80fceb454f2e51ab7654d4452c430169c0835360b5318cb922d1976b36630387db8d7ab476054c72f49a1641152fad72c9a388f44b2fc240861c23d8633c8de6470afec0848414dbbf3
noncomputable def L14_0 : List Nat := nfN L13_0 fun l => ups 13 110 56 l 0x4b2f762cc41f91b6dd402f9dbcc917574f42cea5483049a37acc23e7e24ed6396dfd09ba95ec19cd4e09aaf57731916e6279a12fda977d0243353f8f99518c8adc997f9524ed74e4aaea8b749b4994417606b3abab804a7811a388dd7eb6b0e6689efd8b7372e363f262801041e284c4135f976d91615240ed5359a9bada668d8e1692608686bedc40974
noncomputable def L15_0 : List Nat := nfN L14_0 fun l => ups 14 56 3 l 0x70c5105359ac499
noncomputable def L16_0 : List Nat := nfN L15_0 fun l => ups 15 3 1 l 0xf60a
noncomputable def L17_0 : List Nat := nfN L16_0 fun l => ups 16 1 0 l 0x0

def c1_0 : List Nat := [0x10001]

def c2_0 : List Nat := [0xc00000010001]

def c3_0 : List Nat := [0x100010001]

def c4_0 : List Nat := [0x10001, 0x19640a0100010001]

def c5_0 : List Nat := [0x10001, 0x16cec06c0ba0f0100010001, 0x360290100010001]

def c6_0 : List Nat := [0x10001, 0x25530540100010001, 0x840100010001, 0xabd5cd20400010001]

def c7_0 : List Nat := [0x1a4740017, 0x244800c00000010001, 0xc0600100010001, 0x1870000010001, 0x16cf0380780400010001, 0x4fbc28803600500010001]

def c8_0 : List Nat := [0x3965e84380000010001, 0x3600100010001, 0xf000001e0740017, 0x300010001, 0x7fb5f47ef423e0409f55742d0c8806a6b6274a139bc0c23eb8b8500010001, 0x8d64b33cbef1956f662203100600010001, 0x44eae940400010001, 0x200956f38700010001, 0x5a71a48616c07c22600c00010001]

def c9_0 : List Nat := [0x674e804f40027, 0x28cf40017, 0x28cf40017, 0x10001, 0xbb9ff25320e271fe6ec948f854295b49dcafd2680400010001, 0xd676c3e6e646088e0ceeb597da867f762b58159c329431450400010001, 0x11e1582b2136d9e051804540300010001, 0x25e963a4c404cf6734bd0500010001, 0xc00010001, 0x80b6ed250100010001, 0x19fce8718021c740017, 0x15181000010001, 0x4a4da63e7c72fe86a1200010001, 0xe0dcf143df4f1a0f7801500010001]

def c10_0 : List Nat := [0x3a2740017, 0x1deb7c2648cd522ec2a601b2b6e3b15aafc6b58984bfd8300010001, 0x7a9a303b0fc9a97fbdbfa21351d66bda2aa0800010001, 0xb9f9b6b2142f78606b5a03ca9cc356a0b00010001, 0x36dc822f808577962a483bd33198800010001, 0x1bd21762d59496a6a1f91f073ca2735d640300010001, 0xb60f1b50bf843c89b9e9e5b5830136200800010001, 0x25489524af8c2d2ae39cd797c8bc91c08fc80700010001, 0x2b19e13b833cf09c80a00010001, 0x99adb5bf5a4ef9341d7fc8e4ee23ea35fe2fcd38549994c45e011b65ec011d51bf601000010001, 0x15aff701bb703231c100384740017, 0x1403240a8f13180384740017, 0x546740017, 0x960740017, 0x18b8200128a18000740027, 0x1300010001, 0x74e75908f826d486797f3d50027c4101400010001, 0x1f2324ee0d106308647849d9200010001, 0x1fa9c474fda7cb6e95c62cb50d20da8d8969e35b481c00010001, 0x1f4134ec018a9af355defa97cc6ac3c4f2349b00010001, 0xb9a01f00010001, 0x1769e9926ef33cf345708ce12269dd9200010001, 0x37d31c5afa22357fbdb2100010001, 0x70f52fa28598f9cd54600258740017, 0xb6a7c2a738248084de6ec8baa2802500010001]

def c11_0 : List Nat := [0x10863016690024, 0x800a86b81e1ff0031, 0x7c7210ce2fc7eeecf168ce15aa8be8d560047, 0x11980eee520025, 0xb7bc595090024, 0x5493d978c0024, 0x23e9d18b5e306890037, 0xcd4703e7c4fb00b7f91344015c0100010001, 0x16720d34168f9890037, 0xd85601c1af73253e3974f40037, 0x47cb0ce0221520015, 0x175e6b48bbc071e408fc1b2336bc340037, 0x130a689c120caee648d2bf0055, 0x3220fbacfe1eaf0033, 0x25cbc0014, 0x2767c0014, 0x99cbdf9002b080300010001, 0x130bca2524097cd1aad092c8681a55795d301b4c70c9646f3e7065400500010001, 0x13820e91e9dd8f20ebcc14522f07ac097fdc10f23c084286df532cb712bfa92621f8b2c0d358d180db05de6841bd8128f9000010001, 0xaf9ac0014, 0xfbaadfe041c41b5b678c8d4b66fac001a00010001, 0xd44a68aa60c293e0401f1b40016, 0x68df31904d5ce4401f56b024e2862822ed1000010001, 0x2edec0014, 0x77d9bd772d326ea9b4a6b8c0036, 0x34da436ae41dede60453bfbc06cf0027, 0x1c2122bc3553b96110208ec602600010001, 0x2d15d6894d6e2ab06be8120025, 0x2e5c11505bc3e21864e911815d7e4d04f6979ce627ee5da9f6d37620df737bb9df8378fa12e467bc6ef14cfcb30aca9b9346a19c29f5664f4d892552fa0c0b7c3c29e7142887ee5b5c262010afacb3ab84e477d2a1f00010001, 0xad4013162a73b415a4688c2400010001, 0xa50740017, 0x57aeeba8fc14b0b2413391db4738bf0244802800010001, 0x2ea0ad20f9ca710172129400010001, 0xef4cc6550b47f46fdb8bc5454fc3231722910194340016, 0xd5b71b73ce722bda73136c2edb6fef47a2513eb61a129400010001, 0x47a0eb9cde7632b53cf63c9dfafc21301bc0a9802b3860018, 0x1374af3c3d3a4df5b66dff81c3e85b3fcc2718ced0c125e80528740017, 0x574910ea76e29ab49ae56682cf63632e5f0af9926dda4b602b003c00010001, 0x3ac440445d47d150805006d7740016, 0x1794b0b4c240d4046fc9875977195df1ee937bdf323100010001, 0x3fcf01734740017, 0xee31048fb03816e279806f44807bc740017, 0x833c821ef1992e3266ec6000740027, 0x97e004900010001, 0x161464e6546cd8186163e763cc8df2e404e00010001, 0xd79f23bc07bc7991e5aaea27689bbacbac0294740017]

def c12_0 : List Nat := [0x19114339290024, 0x3f94c2c690024, 0x101eb20015, 0x255ea617f4f0027, 0x10864b187f39208bb40046, 0xe369531194af0033, 0x28d140b8add5af0033, 0x9a9355db474784575728b2dd5eb8b87b039920026, 0x3de0f6f982f98a4b5a3f86f226afb5b4b5e0c0058, 0x2a1a228913eab225043560027, 0x3d9c600e10a92566f91b105a501a2c5ea719c75552bf950564a785a1f4a11ab2f0033, 0xbc89865c4034d4c0014, 0x6f1baa6f221c5050fc68c77c26dc253b4e29e920026, 0x7969471a572a5392a783265203c7f4b090037, 0x2254b12edbf8943d0edc4935201bfb6de010970043, 0x12bbdc112f0f1760719c5192dc075a568079794ac8d8f3722db416be803e8bb749c44ef9d20055, 0x485005bc55d2fb8caa9f1f33725cbe5891070551c74c50343af00e608a6478c905b16998eafae02f10a1bcd63bc5b15f5d84b8f62cb4ce49b644a5200a5, 0xb2f0264e2c327d6e39fb1086b8332a44626f96238ff9027f2485c6741f4c95746e26d20de36b2ddda65a14e2337fb376fe0c2bcc766aeb4b88c0086, 0x2b896e8e2c945f5783045bd54c6b157ef5c0dadc6ee0da27d630638adc56085ce608537d831ba99e212fd466ba022819bdf073487fffff00a3, 0x7f57ef888a4eafc9cab4bc1b4e019c440f503d8a3f8fe9d1da491d6fcec436a96dad7d317d8cb023021e681b6b86832f6ad551b83279661e0f120066, 0x957df89c97f815c47e806139b8b6c6a4f8d198e2f47f216ef4051dfef1396532f49d7566ff87fae0cc0036, 0x16af1142af7ac66c1c185543bd269600010001, 0x19ee8b353b9be0eb9529991d68d3c7b4cb1c12901dfdfabe9fb0f6fab3baf2fddab9145ccc3f7a484e85926340047, 0x168a9f7f63503c7a3626c0c512bc15b29092cfcf0ea2240b3e6328002e0d7e44d0fc56e33173f3a9c069e120066, 0x990e10290c0024, 0x4430c0014, 0x6447556ce8a74094125edc470b8b35a1215fc7f7863e78ebca49883e2d1a9e5e1b00010001, 0x3168330f120026, 0x62e720c90024, 0x204eeeb390024, 0x133c35c98dabf0037f120015, 0x2bc4f3fc81ef11f940421a426b92073bf7bb687d832ddef630b252545fc7b4e842e543bc064f8f0cfeef953f079250e3a22dcab102c1b337c4d06973f8ccc6638b120066, 0x5b496bf95c7a8a793f0033, 0xb3ba698dc0e786879ed5a642bf0339b60f8a12e097fa996c03fd44e118383612ceab663e72abede55573bd5487fca59c330da7c6df1915b270c038c5625c502590fec497c60aa6f8b008b11ca92df1e0d1c5a5324275af30c91eeadb31367c3a94db7d0d79e55d49cf7c19a72728cd88f0e0e9d985aa5e2ee3629a1b765dea88e00605ab21a407d2c34130f796ed948408fff0066, 0x2f0920015, 0xc80920015, 0x1baf8a890024, 0x287b20015, 0xd25a530263cab01373efca8abb40a1822fa4d790ef9c1727784f4017a3b6f588574f16b4d4c58f20c62b22948b620bb04a5794f520cc0fe05ee4800af00c59b4c35ec1ee547ff0105, 0x6d4bdc237f5c1e53479fca194a9f1da4fa6c311e666f2a01526ef657554d8920055, 0xadfe5059aa96e06cc0024, 0x58a13b1ad235eecbf49a94560037, 0x199c447108c7596890024, 0x30e81399c5adcd890044, 0x3528c0014, 0xd52dcdc8c0024, 0x15bf97a36f76f0033, 0x4e9bd4923db170033, 0xd69dfe560cdd8e560037, 0x219e41fa918ea55c90024, 0x5d633259890026, 0x90a662b1924f37186de5090037, 0x26f2f3cbd5e46090037, 0x1c40b15df43a3d4b9294fc97ea98efe090036, 0x1bf6debb42337c3f41ff0031, 0x11ef79942a27976320025, 0xa52dd16fbf2718d7a5144396913f0033, 0x10433a431bcdf1833d48328926826e03138c0014, 0x2188d6ae99fd170033, 0x11743bdfb8ee79b142421c7090055, 0xb9405b621e0cc5eade44c88c19ac330e05f5416c1bc417318db1d36cafb07e2ab73dafdc26a8063e03600010001, 0x272f396d74450abd243833e511e39d9811713e0301381551cc1c9f8a54691c0ea57ad0ca5e74dffab3d75550fcb59e1e2c73614f40026, 0x24506395cc6a02a34d6548f7dfce910c877008a2094a065ef2279174f0027, 0x376d86f8e53af1d93d89f517c411512e97ef0033, 0x5c88c0014, 0x1192980c90024, 0xf24029d090024, 0x1e47f4054c0024, 0x13bbb87f890024, 0xfe5c98ead0b170033, 0x243775983c4b1f40d170033, 0x18399276090024, 0xb40740017, 0xa5448aac50b6ca5c20c39abedafef66d927b6c604900010001, 0x1f360cf038017b7b40016, 0x3e4881d328fb1175f4f3bbe1e02ed25017b40026, 0x135bfcfa5d4371d06146bd51162c2e1b00a0d78eb299b77cb001b8340016, 0xd1b53179ba4d00f9e1620196e545671d2202f340037, 0x47345bd0acacbfe5ab18778f3ae8eed05367ce4aba792f7593ccd02117fa797d76d6d170dc38506518aecb6052a8c69d3103a215c87b8d299c321b88c7b49493c4851e5a5be00010001, 0x4c3772bf8dead9a2872d8a2fc8b49a376c90a10f5c22407c00776340016, 0x621601950740017, 0x10031a5a5298f87b58c229c8d790d06200010001, 0x454130643dc9098e54d860bcd2309ab260000740027, 0x451ed5cff8d1d33d46da6deca07021229845f9797955f52786d26d66d9f8e1a6200010001, 0x93cde1d3a37e269c6cd57dd4886fd822b0164c07ea6800740027]

def c13_0 : List Nat := [0x191a601d8b48bc1866cc0046, 0x21be90014, 0x1346f791c1d9b51b92743e7311311c31b381fcbf7c4890096, 0x5ff7f53900d727839a143369674853aa890076, 0x33299b031600d017925983706f38c0036, 0x1a665992b95aff090037, 0x51b9e6085ae4a46e1acc1df6c0024, 0xde3eda8a3e9ff0031, 0x5a456683e32a6f0033, 0x162006d0a90024, 0x6e05ef6473944c4aa90024, 0x75963926b21435ce53eacb7ad837dc60f5200392acfff0081, 0x379bf7f321a49356e7d19b5aa90044, 0x9f9cd6457f182e71a0090047, 0x11cec5cb2a368b9b80550b9d0a9e1ff0041, 0x145316d2634fa2084d3026fe09c7052cd71ff0071, 0x1a37a553ed5723b86064cdf4682590064, 0x6c2c05ae9d9d2f6170043, 0x38c4c0014, 0x3c85bd389fa48e5410520046, 0x15efc484f42c49972fb05c15dc32092552b7a36e757583e1d20086, 0x1698fce096b2c20132807ad69b4687bcb13ca7999e63aaed275200a5, 0x2847597822711f560ad20ae575d5a22dd7e03f014cac90066, 0x41e8984bed55de3ea7d65be7fae5664e71970c858c70de49fde64581b36197b7daef9200c5, 0x59ee7870483ac019ff0051, 0x2c2f184fd5443e60558af15c6b64f8791d19cd04fe4be54d40055fdce4d02e92259655c122630ec4426779200c5, 0x6af20e6a9590f80c0028, 0x2d896b8eff3daa14680e97a531cb6418a5fa106c1fd474eb70a3c866bffff00c1, 0x3610cbbf8594cc006d54d06e883a0c72b6df5bd96bf9cbb490086, 0x18138a26ae651b6d4027cb144d32800acf14405ed149fb083ef1a68d20096, 0x31b3148d0a0d1ededf619f8f9fe414dbd074696e890076, 0x1c66ab10fd92ea457cee41b9a005d839a6425bee720b6caa08dac890097, 0x3105c2530407408bad370206b96410fd1435d090077, 0x2c4373e7c89b14c41f827517866555d02ff03cbc0d2bb970073, 0x156863aa2ecda6bd947ea2dff0051, 0x9476cdf0f7a1caa90024, 0x2eed9dd2a1cba169542eea1f248d33da4c9b56c5f6e8c734fdb518959d1f39fd9f9a543ffff00c1, 0x952db32e6cbdc450247090048, 0xbfd1e0fc876465090038, 0x67a7d8836aceb73cb35494d3370de4d55cf2e3ffb6869a090076, 0xbacbd91c9dfc6e9180e72d651c2f0043, 0x20671ce56b63533e9ea0c7486491164f4a90044, 0x350f90014, 0x4d5d98a190024, 0x16fcb033611c44671285d3b21ff0071, 0x4014a6a74c80d2f0033, 0x3e28c0014, 0xdea1a098ad8fced1c5a8d605decd9903bd39de1f917321c92b20490085, 0xe2ae0f935e12ec1ff0051, 0x57e6614a9dc034d20025, 0xda2dcb9173874e06999fb77f34b90a3b17c57e3ffff0071, 0x293f4553162e73d461bf0e45234eb521132073c265d8b7941fc596845ffffffff0103, 0xa8417c510c0024, 0x3eeb757969b0873b141b683ef94a0acb98478a011330847458181a5d5247195fee020c0038, 0x3131ddd0a40dafef2086560027, 0x8541cd3e3a407b6c1332486ba397c2c70c0048, 0x14fc1160ea73447dd833560037, 0x81d1b868aa782f7dfb39034a8cb11cfdfe86a62c70c0068, 0x1b0a9d875076dc8d6cf35973c815163840c0048, 0x159d898fb1e2664fbeac1c07e642d46963edcf1ef326ad6871bd1cd94f76c0148f3da14516649852676a34fdd09034c0086, 0x265f33d11b7815890037, 0x5f80e0e3d492229dff0031, 0xbf99b63c7d8abfb263511bac60cb9e16a558b712539249900b4, 0x455aa69b863841e5a658f757196dce952166d1d8439030bccaa7d1ec3aa9865932b5f6c90c00b6, 0x133e286a1d44367959249628177d99ff0061, 0x442ef5de421164af2278404e3ff0055, 0x53cd8dfd900bc87c00cb0a63b02d090057, 0x13b9efca6468c1ff0041, 0x1611520015, 0x2c2c2a0b90024, 0x1a53b0e390024, 0xe60aae5318970033, 0x3f5c1429a90024, 0xce1f251182e75c0024, 0x29faeacf587dbbb4690024, 0x435c9c896dec08a90044, 0xd2c42b927d1d7d6dcc70e4b0a7fdd540c0048, 0x71c01bed3920027, 0x60e9d8794eca4480747780fcb697fad0facae73057dcaee38684fce287df1ed9ba8120def00a3, 0x4b0eb9af90024, 0x2ea5b1da40f13f94690024, 0x1c72c1677090027, 0xa0348111e1d1c38ddff0051, 0x6cdc3974f1e56d200aaf866c803fcce0b704a883ccb9bad8072085428900a6, 0x1cb39a6790024, 0x5c4e50ec3d64430b5741e8f00d9530adfcae6db89ca366991f90074, 0x623b05df5348a3e795ff0041, 0x317dd1095470c521e538724c2e37efcbda392fd3a1103e90055, 0xc815221833ebf79973ccc0c0048, 0x1229ba1b2286c6e98858e78c4913ac4e9ab175540c0058, 0x3902b3da9169ff0031, 0x4cc33666fcab690024, 0xae60308590024, 0xe922024c90024, 0x2389c745bc0024, 0x1f461e29890024, 0x1436601c8c61570033, 0x15a03919086d61221e390044, 0x9db923faa2d5288a1e2603930e6705b090068, 0xfb4a4f9e59c223f8ea3163fad098a07b0502290064, 0xaa9567ed90024, 0x1ffc04b0690024, 0x2aa2da13bfbcd70033, 0xe8953608b991de075c903ae1900c0026, 0x1a0055171a6941f346b20b2490055, 0x3bf05a17f1cd342b66579723ea86c7a90e38da48aa1f3c45f68f6e10825cc65898bf7c3972a04120086, 0x2ed881b6c740017, 0x13c876d010c41d16b9ed1206f2736a81b6c740017, 0x68df165a787ba4436d5222da595dfe8a1a81833745f0a3017e6ca52afa9cb6689207fbb7f92bf40026, 0x2cd41124cc2c6d1c1091619d0a7409d56dfc3cbea73a9a412b429ada914bd93354e6000740027]

def c14_0 : List Nat := [0x2b0b5d2be3cd70033, 0x44ba68d690024, 0x115f5479e316570033, 0x5f6df2abd18f439cb50365c970043, 0x17cef501b85da34c4ba97ae6595a99689d734395d71c76cc90066, 0x17e4394d71af20e30d393a9ff0041, 0x1d3ba9fd1d349ff0041, 0x1564dc182a4bf6b3be5920047, 0x1c1360e8b9df74090038, 0x1983afc8db1e738efe94690960692db9cd02d3ffff0081, 0xa6752b938bfcf74dcabc11c090058, 0x11baea41beeed9b18f514f1536690064, 0x2c33c5acc2d6210fa4ac98122d70043, 0x137ae7bc2c0b570033, 0x292117040dfef876200ef4aab7090058, 0xdfe1705ab0f4a88d482ed0394b54057a3071f653ffff0081, 0x17bd9432273a60c0024, 0xd6e48e69029218e20a7ce28f1e0c0058, 0x174db965aeed00e8d3e248fff0061, 0xcb4d5bfaaefb188dd115e012f0063, 0x586e0d9090024, 0x7fc39a5c90024, 0x907d38f0f29352ac01622e8adf7da405121090076, 0x11128b20d1c170033, 0x13b3bbe1b587b8d06ec1fb87acde3c1ff0061, 0x18ffe20895632ecf6f6e5034749143a5c8c090077, 0x4df5bc31b074d94af0d1c170033, 0xc0ac91b9e9146386375a9671b8b7304fff0091, 0x88d71011f01ff0031, 0x7c6ba568640232f0033, 0x491b12cc3be6412600c0038, 0x16694535dfc6a970033, 0xc81173fea717b4500df09a9c3be878d3c0c0068, 0x1289e04e0884610f7596bdb9ff0041, 0x1128f94596152a1cd55d374ca9033b2e6cb0cf0ce74e690074, 0x3af04ca3ceab5af241018b28090058, 0x3b0975d5a90024, 0x4327a7f297dff0031, 0x17aabe456c6aef0033, 0xf49e222e888bdff0041, 0xb237199ddd4cff808b990054, 0x10e60f4c890024, 0x2d56c43f090024, 0x7f7f072e90024, 0x2518296a490024, 0x597d6fce8c235d4d570043, 0x118450b8eed1ff0031, 0x7655af3e8b2aaf0033, 0x324ae98cff89ff0031, 0x1ff37aa17a71170033, 0x201ba3eda7c292e4970043, 0x26e5331b7d189559170043, 0x4700713743cdff0031, 0x92c6b33f2d04ac9ff0041, 0x2518296a490024, 0x5a8e5d973209ff0031]

def c15_0 : List Nat := [0x5eaa29f6289497e7af0043, 0x5540713b1770e7b7447d1e8a3ffff0071, 0xcecae06b3f56c2f0033]

def c16_0 : List Nat := [0x1a7f8cee76c0c27358d8d2638f58d4a5000d384e569b61aca7e8ecbe3350113295ac474501557083ffff00f1]

def g13_0 : List Nat := [0x1222574dd40a3a5559cc2a1cf0bf5b164364d7d0ea6833991dd116aecca9ff86b9cb2c6b599b29a4187f55979087ce1b8662c2469088c589ea4e211ebab7f26499015a65dd27f6ccea65093dc7b9db3bf3ea7b1fec629b8e6a4687e619db6878e346d46b8493cd95b2f43eaed4b8fa940e7f63cd187cf83bf228b80bda99f72f5811c562abea93e51e1cdc9d51e8a42f9b807fe03ac2e454bef6d01eb0cf9541891a74be590a755f6a1c1bbdad5ab19caa1fdc6104290b21db56f1b9aa597312ee61a431f29415b5789640e0f021cb53c745d905c47f2363d636a108020b802069728d1637da41fb6e716101ebf9b5cfbc831752359e360fbe9f88637604b8a739e98df1f4e2d80cddcc91ac7c6d1ee416124f004a4, 0x1032728fbf86467e540756fdfaa64b5e6ca6a84adb5a7ad80c12a06afd69cf27792a7741c6e44bbfc25649f10114, 0x7e9e4a90db050192bda288c0de85ddd00f1d705ca530fd2ff9f45d52c77b250ddf68f074f0ec9a4a2ec4a93b91dbd80b715746313a5d3209753559de519c72d07cdd4d1455720c54c2bd40c821295f729c78a9ce8412ee63e29dfee92375a40b6d98234a1d12f3580c704218f7d873861dd3785ef06ce3838e725f1c4e7b2b2edd5e9c90e2fb781fd3c07694ab391154728de10534c569ffee51a8deb40aa8b18c31f83f9f96e0e4642521cc28d964848e07cb1892c4e3ec45b4297dd3d2849fcfe22ac7a3fd3216cbe56d0d0ac1252f41ae5a53ce2d8f09dbb30d5be4f0009ca697e81e8e39fe1f9677f85f08a8b818181c999030eb42a6401015ad922a9746cb3ad2cc3804fa83627dc4e7e04ad1cacd522066402eb3043bc96d358d157d9300f46f30b7dc3f198f832294076838495448c93c8cddf211338d7e8830a8fe091f5659f5fa6ff7baa7529b7f511727515edd8797ed87a5edbab9a0033ba72ca32a0f53a538dbcfe80683, 0x3cf99093d829f8c7e84b548c1aeb301509ce9ff797c89271f9e5f595c3dc0be9dfd8edd56d7c784d39b914cd03635649dece06f10b2e796cdee147c8ce4fa888fed9f1fecba135f70d48ac9296d70738f4671915a495ca466d1b99d44d6c646705e33766b29c51900c8a4d0546d7efc2a7ba4351661140e45851157413630173a568451693a38ccd0c12f36e600275, 0x17ee04892c0318e57aa75601809f1f5f6dd7d1e0c482ad07c6affc6c7c75197d27326c5ebd00f241531264a0062356ae845fc3c630d642b526a3633cd8f267d883f9eecc028ef74399f7882a266bca12cf5c49d4a350aa55f94717c1fcd6e610102a6607177e827ec059ea47f8a1688e0edc7a7519bd8c327191e93dc25c15c643d164fa24ecd9286dee6dd0268e1ff4ea5bf5316eaa0154af7bbc5d668bac38441c9f48f1aa8792b79d009050d535b4a1944cdb2099643f0a4acb9e857ff6c9674dd75245ed6c35298cc76089feccb9377db4d7b3cf61981823a38b39a8a58ebf589669cc83dd8c8627a33cbc954b162da9a98829c078b0db10699a4600474, 0x104b09f04e0a8bb033bb2094a6f95bd5d4b0a7f04d7bf0b11c8786e9632223b3e42028fe5ba25541708d3b81604e7fc82fb53a999c84b66ebc86a520fe10145, 0x52914ff0141e423118c1d96a9f85fc4d4fe15d28316a46273a1717ec62fa7700abdaf8217027a815a8b72f9245bfcfc38a759740cb4638d28b574699529fd0b89a13eff2bc5751fe1504de85232603891aa64b8b400164, 0x3b2e7552929715649244e73e6082054bd13897d6a7a0d6007c2e50737ba4d7d0f3e2562e0549f4cd004f948ba39bc42fee4e743c655dcac2804a4d68f527a63222200f4, 0x9f034e4d185d9d2016c9f918d32942c6ab2737a28e1011de2336d25450d5c89ef74f16288ac7a94b4f8b6ddd2b3dbec416b32aa49d86cb6c0db0598a98675129f5b960a27bed7982b8cb397d3bae6ae04ef733fb40f29a60337ae07caa1a20336844ac33795182d440b35b869474d8a4b17cb87a101e4, 0xffc42915fff001c0001, 0x32aedb0f354e97dcacc2c8a89cbd59c6425690c05834f595bbde36bd7a73b7227308da4e7de8cdc7b07aebdc3c680832e0a8ff5b4b19ba6a7a6cfcc1accc56c0c85bd39822f1d79a764b96a508f8059855c9e1f5f8807a647fdb47b958e434371b4d4e0867c7ac9745ee7780253, 0x27efdb3b7052d4e568a8b6a28344dcd79718911b5a593aac57e339ed960270f81c5e492b9ab270f334406b0afaa7fa71274c090733ea57dd9b3b7dfc1ce49d92474f12b76fb10c5aaf8ef691b5e2c1a293c019f47ca7f1c2ca54419a692bbb70a1edcf9b8acb378dc721917fdf2557eb152b2cc3166182dcf37e4e0efffe98bece1d03d04f959df00d0f941eaa9d424bb23db741132efaa96974c7fa91958c05b3d08e16423bd19d010debb45c24a5b0dd97483408eb2fbd7e8b706ef8367f4030d278ac2e782af5aaa090ad4f44ed9762bb2c3fe6ab9f4bfe26a4b8086e1c1c68c2f74bf18cf46e4009b032cf6b93865b039e49472dc24827a6b35ff18627e46f249ee1101755c2b25fcbffa7a18a286dfa3d5e679993c8e9dac550c6c40a290aece46d7c883605b0d8ccad7e29094e0dd63dc314c4d698e7da194637d87a90f06a0309f7a1fec41c337088f45eddb823e39845ba4f4c1fb1761ff95eadf84c30d076eb352589ce995d504b1122d90ff4b5f7122d8da28878e8a3d71a58bd456bdcf69e80c39ee65b01e20f57006a3, 0x57bc6a27594837a19d4e5bca0855107255832fa4cf58412d59b30b8f7b7ca2ae4d8342c896f9ecdc740d644d1f541f504e1fc8bbe6d05567dea7b1c0ad667e78c72f0f783878057c5622075a7c6bba73170966100d0e6640ad80b43926a84b70d1b92d115fbfe85eab9642c4ba1ffc44259bc687d22808426af2e630f9965b83fe96a929f455d86980ad2066ac5e44efd96309b791bbe6f533569dd0317db53002f4, 0x4f353dde9753d569108809f7fd0a375054b941fcd14688309ec338b79031e0754be75a3a30192caec368b0e099d5d66b9aaa601c840172, 0x21f446175eb17c4f3d11fb83ce876e780c50fe7391e5bddcb7fde4e5678e02c443880decf34a5a724a9ef8ec8ecc4fc4a590fd925cfbceae7615022fa02dbb300bc8fe50f5ddc98b6ddc236e87796f33bb6e25c058cb95eb696bdd89d7abde70a5527d3a1e2d989cc8ea9e9c6d52d4ec27ea062444e36285277170f064fd102cfe2a5413b2f0823413fc00d0c1e02a876f097293d96acd979f018700a0be73826b909be512e1800e41ca9240a1f2b3f7f3399b2c5969d6c313f2655c55b2bb5c646c686a7eedc6fa2ba6d5e18f25dc2b90e9ebe7cf8acfd2a6b900354, 0xe372223eea6f775eee5510b1a56515f3989b48eb732691fdb3b86a76c8679fa34c67ce454af5bf40d9b70b6cb30e3721c9f1526df6523010580fa4a7ac080875159b9ff9d524e29ebda77d4b1c252e559fc3953e8b9959956d7a7efcfb9469271c1cdce6db17d1739efb4d43a028239761bfe623557b4ad7b9ab9d1520efe4962df0f5ff689bb0637d3d56878b2579cf80baeef070fe7d485876bee5feac3a7dc256a78e7ab602cd08d1450edc3476155cb92aec9b877192421b300e9c588dc4d09a5cba8b5d33aa412e716b78b678ff4ce3b6964d9a6804d3, 0x61cc0bae176e812eb792507a0cf7572d7143f5111255482b5b8657a8aafa2a4b72a04980e8b4a26e48808a2a536a716ebad768ac2104bf845e63282e653388eefa5662b192c99ff107ef5e26f5949ad097a4842c3ba2b8b0b398e289d86cbb3a75218b49e18a6248c9460f16fb604aec10eec294d5f4d1161a5b79455adaa3e9f66a988e4a759c12dadbd5758219ec651493bb8ef1354de4293552ae6ed32c22c9e091900394, 0x553dd8ac11591f907b2009f201de6329db3af7048abd203df5019f71b7853ba7afc24c2c9dd0dd3a662c50ca57f676ace18b51f5b74e00124, 0x626247472bdde140e756fac122232f40f6ef1ef2f4cf99de8f16cffb97ab851d4c975ad1161b167769564a5496206371b9fc0803d941631c24d93ebe2e632801c2, 0x9766c129daced96c5253dcddf657991cd1dc5081efd1b1853a95a532826f43c4a7ef4a03125377d681b894d84819d087491cd8ea8571e02ca3216ddcc0f41db9099d1c390d5612fef6620ee12752f3fac761ae6bcbcb8cbfc7af7609bfcffa4232c2206250cce598d1f401ee901d8bcdb9e32e69015d6c9ce0488c50b8cbec870076358b517f86c02697411bd701f0b72b9c965ecacd99cc9e9dbfc2d6b955e8a376e9bf38c0376bd70e550b5f810217fb9fab887dfde65b0eb4ce557df4b0b902bc83998a6710334, 0x154c970ed4ba56c314d920907bede991d26c44c82295c37b8dcdcc30f860054bd41edc2ec1a3bf5b8285e39c7740887f9e408c9fbee90b6a5957a10a032350d5b3a499133addf9966f3dd7f50bb856d1f96799a46da4c5e1401c18930dbc602b95d53f79ce69ef8e5baedfc693e231c0a374074ea5ffe8b5916c43c7f2fe7ee29e6c9eed67341c7d231832b75f5492b986ceec67c0426a7740437205ec0cd9d39f89000269bb9331d7e2faddb2bc544c2112a865499e9bcd6154b4d0455460b546e5d1aec8175a577e0df1690b487c999ade40e6d2fb68133c737842ff07c69ab964dc89382e9ec0480e83aa9af16f599281997c9a87da20f5eff71b7c9d4a38b06b195cf8afa00e0d49fbf4b0782944090e2e83c519dbd13a790f95af7569b039c6fea734007d3, 0x8402c85bf0f108bb7db0a4158209c210cbb6509038d3a8faf4980ff9a2594059855a8be3dfe323a19af412ad966a142353eb42b03cd7cc659bcde8e1ba2a0ece38ad39308205953afecd71603a922f8a1a587aad37d5feea3955e08cce37ff1e4a31b400a35225a5970b7859485c7afb7df5d72572aa66e5c58a807264bbebbc4382c47544628841a0b69d674e45129350c1ea45b508a4d2bb2f0caee595e838f9132d62cf8600fd3d1efbac3d928874bdfdae9645e19dbef10804f321c0fdf2f56aa989923d178f44566879f173edc4e0e97d5639807a6f38feff5d9774c06709c9512dee7653757e874720b557fc95a1e8565d6e98c9400553, 0x29aa6c49f77f5dbbe0ef6d98b495726926e6444410f425d3af8c0b49f3df1441e9836311afc17206a98a920a59fe6dbda2b5795231cf80c1e98f23ab2d045c203164bc0602c89aecddce9a8692cfbed9a834fbcbf4a98f4c7389640282, 0x756c4d1e32cc1b6ef3f32aa09261b86118beec41087caf8df738df55301f163c4170f06a399bdde42b5b0d1c8bd2f0a506bd16cde7408cbb274cb13e3a528a9c95ea810b899f0e1640fc187d5b6309f17f2426c16566e2b2d70a4c99f118c13750f6307403ecd3fce496c30e770155c30563fbb9620be1d9bd802b28faf539f9cae6bc425357d8c09b884b95806f22a23ce52494de8e756c5d7e03f2eb486c8a3526339f019002611303bc2d25934b6ead613f4ff3e8c7776564b8a9d09e808d876c3ab3daef1ac677c7e37234bbbea431970f89cf06cd7632c6fc2ace87b20891500e45d8e68321ae707d8d215969263f02b41fb34e17e87e0fa94c3256942edcf1b81cd7b45a5e5a4117cb64ca817aace41e41aa9df53968a681b750f562a4fcde1e6bb1200603, 0x1ae552903ee07b9036728909e8b17fcdd8fbe8156952f06b07e63e395c88484fde552bb341f3fa9bdd8da09c9da4d7461504a489615232e82c6f53ce674791b29f3002fbf536eb37d675b7302f2f0f1a5718471c1f7e0a8990b41979e58a80439ce6487345ebbf798a60c6534a63efe32fa725b75ea9355fd82c4a2dbb1413c5359b85bcd7c243ddff015a3409a46febc36bdb0e1ea9d3fdbe9831bc869ec1315026962d41ff9b0ee49f35822bff688ff5399bfa925a71d972edf7200a914aaa2400384, 0x7770b846567eda80d9a2c1d2a7cee72b761b26dda1cd709cd05982d0b956887c921ea0d3481fb4e71c8a83eb038bc96bc9799af73958dd504bd512088da76790b511fbc69c319346b0b6c079b1fff9815c92b72b994e9480c07dec74f6f477f9624020333fdf0b8c29d0aa49f14916118f7034d57ca6402c91ba1e7d2671f344caa77b87936805aaf7bae8a36bbcf04250406b5016897769e275c30233babd5fef1f4b91b81ebcdc2085dc451ee68417abe2283058113740002000f025e71e0699b844f04da6b1aff9fe966903ddb5405527ad03c8e62f5dd4585d31602a6f7a05a49176855044f3240a4e28cd8cc8fe21f04c96d1b39290e2fa98d731b8cedc14ac9d72520d4270b0bb5a85d8a42698cb3261705dbf118813b563ac2d639876b014f9748e7afee5dd85e0c03cf448560aa7d08e1149da2908ccc17cdd45740dcfb907deefb03b3b110d6017c9400e82f1e7ff04c9816c04221848abb5c689e97db1a3f0f4e29d73b4b98b736da93f1eb19175e2273f2318b6a403252482d5dcdd7ddb95e0062ce4d5ea8440141132596a571d0e05072b0ceeb8f80a108edb657b89331b115bdd65a583f3f070cab35a5c9ddd1d2780a5d83b0c7122e413ceb5a05e2e9484519dedd6aa4894e2d9ebb3c1bb6f719b2bbb0617eefadf374c9b1bff51dc0912, 0x420995353a7ef603b661784f44e6b9241d0c362e6adfcd10d8e7b3746f3fffffffffffffffffffacea648c2baec83283029ac21a62d7f4250b976b809631a0b210aa95d0b676b8879c9b142d10bec139e0e6a7169fb2a41dbc73d9627103fb510183, 0x51202a4edf29e349ac151c03704a866c6aedaf0e3e727c8ba4af4c9f8e9a528be716f57ca49db963d17fec68e7218ad5ee70a369daf7300bd71fddba4fa885d871db5d6e8b7b682e8255dfd1ca692e5b1be5b6e1dc4f3445487ce5a4e191e1be9dc7f0a282da949af28891fa0f7a8c9e80b1f9b5e6bbb2126e64657b3d09fe3fa61d6c0257b17246a5558cfeb9fdd275516eda5f4f1a10ab74f5987d2da465d50a29769a22b039aa67f2ee6a845a6136faf5c3cdc5c2ad99cec61821825064ba77b725982b9b1c8136d5bd42fec127c8d9c10f29fe3a7134591354edd32d14c3a23222cec85c88dcdf31c6e89199435536c85697f35d88c56f850cc44734d59ca35bd0770d26eb68179cf8d085c22ca732b84208a27899942983fcf72421477ffd4d36230ab8ddc14338ab85c0e1fd6773308140d6fe52cf0f9fbf7a596838e8176879af0206c1b424ac1d6d9fdab26916355e714092b07b7627e9df2959632622e529ad8ff2cab55a33eea18637e853dbbefc8ce1825f8feac71dc70ff145fec19f5597030eb3dfba20a113730981b94e72aa843e98db4aba4e81daa8956c017a4f4e0f7a572621f16cae351a42d94c572303d4b4da74dcfed8618e89d1ea28f3d29efb84215f38be000e56c93998c74e6f03d8ca6b0b36fc30b62b0a00982, 0x114b6c91686f83037062efee2a69531cd2efad7a2fe372cb92df68746602600c76b58c382cc7931c6f261f3d8175498d69241ff4e883f0fafef90410306d348030e00bef11207eb79e11f8ea7ede7bf57093c2c4d0b0438bbadd25d5cf4d3f5217447c1e32b007126d0f960186c0c6d2a94ea4eddff73c2b75ee68dcdd16a80536d36d9373d4bf2f3949fd7b71b5a1e623d9b7a864b4bf17406b43e7e5c82582baaaa46322852dfeca17797535db4184a1543e207a5034282397ffc9238b93684eb99a15d6e5d0321ec72aa39e4788c7cc29e1822656f798e20e1042a24cf41ac4a68d28a1ecce09b33e26c594a60d39af6ec95a71d8571d985bba2b7d129efcde269a004c4, 0x8943c07c24e665f802dde607fdbadd3ea91952aa79fd9c72960ebd5635acca2893f88a504b273155567e9638f5f66d009811db396add90c0393b38011e2da1c29a3c71808b35bfbb6bba66987c2059165fe7329e472775855e3bc79bbcc0d5d8462f4d7df73d1a6de755111ad841cb77abeb9a36d7fa9b3e775cb9540495a97f3e68907e1e820cbe1f642cb5e9386cb30ff24e0dd6fd6ad73c67d48c6b093b5561532ca3e66a6c816c673771147b662bc50144ddd406044c3fb6b64d37d87583acbcd8c78320b82fe25c5bcc08f91339004e0a1e59499d581c18b3a4ed40aa3ce3d1d46b842649e8f6c56eafaddc23abc98c66be26005c3, 0x121b09272d0208899f14cac01416cd53169f0112fb09c901cbfb8820709c21e21e87dc48e44277c219f381feed3d79c9a436cc3c99f3615c3ba5303a74f4464761cb9a3d8d36f41d3058329fce233c6ead43baded80969d3348ca1258d8ae8898e6f79befb4a968af43fbcbdc9b1c3318b96de49a29e23061a0d35539b60ade8ac6f70483d77082d3a6f176137ebf8997f988873f99236cd0baa4f66e59d328b6c3379b7fc3a21960b19bfae6b628e00d402ea1724f5662c501231c3ba037a18b2bb9299fc0cad8780037eff5d8b6854cf8f0bc3d3e91ab8800c436e31b4832453640a37dcf2f378ecc89934337acbd3a9213cf7b894695294af71accfe82f5366375a8645fea098dd131d918ba987e3498530bb7e27b9cf016c40ca2d9c64197e121bd30a60290f330c61a6e3dc53fbd10bf9ad5911b7bf52f44adac7d06f059e92f3f0cc1ad21d1e2d13b7402b82af4a6910edfc3c82d056f44f80cef270564858c852b713cd2990fcf5d0ac3b806a3, 0x1a7f6832a7c44c36342bf31aef6ba4891bf4b06ecc3ba0b2765205492f2182a8f76a3cac1fd3428c8e5df4a6d1c7aa842882d6ad2dbc2acb8825d166730cb1e0a2f3d4f57ca2c241442403cfce67da486d1a22fecabbb6093b3f905670c76390c07ebab3b43323b20bf00084bd71d6ba3f34d5e0150089a6617bce58bee2a54f6e12d9c31c587e2f555ef0ba7f36826e8ba0503bdbf352a1c5b3deb3f70bc6ca5131937959fac8e4c8732500f27539d8a5f74010a27f7a417b19121949d7c35a5af2a200364, 0x9c05cd9f99584f9d852edc3363f8db39ffc46b5273b76854be517321e9904b3cd59ef34c0351f781b70c9691fdabed2ae8465036e23b57def677c5794cac6510413a2efc10300af38f09ad689901d2, 0x15dcc1f70af79343120cf3c2c87c4d150d68960f18ee9828801fcf842d2177364c6a55e0b1719ba60862c55e167eed6cb050104cbf8c6f58415597ef646884154d62153d24fc15665ada256246da2df377c440b41001e3d9579ddc4a3fa90a121f57cfe7a8da9b333d274a8c619fc86b37e9c8c2309e5858595db93a579f637b85fd99fd5d930be9ac3ad248d86eafae8c2e2d08abb1c3ca2b2b750741cc4534487d33dffc1805c203e9645c831b80f5d0560358b5f585e930f8abdb2c13b34076ebd9991e85d8b2c8f0a00c63d79908582ef2cd5e6102140d76ae9f42668d31166c541078a47d5cc8269b0600c61637cc302f680d71c9e09991d95b8733a2fe6288b8d8d2fa1230021b0a8a4506f687a30b2f3ef1d185d323bde8dbee389a425581b805d3, 0x227ee5b86a5765d9d8e974508e8a51389cd72719ef0fdbf3d7502cb82d45fad15c283bad3abccf1a0abcf779bc55b97311d866891390d31b6c2f426b905ba66cceeed68aa26a0d6932f6c512bacbe0a92a87ae83c45ae7ccdd96c9ea8986a6a94904dba663caf793e4a8dd83deed849ee2585601957af5ac9b1938808aa20895b268c696271aff4122d0a0769feefea1d042e5fabd40f6d27910d47297223caeaf200324, 0x5070b8e261f89de45d4c8797b9b6c29452cafc3b7105233b2d989d66df1f5fe5085a0ce0ff4cbe609cb66a974e12c83748808011c3f9ca8be86fb66cd0148a01dfb8f6395aa9689a63689a9104ccf25f7a0ce94b0d760195d7db45f3e143f6c24b133839787f13d85516128cba0059ee3cef5c7fae1504f0537ba96df76019879001805bbecff963325297d0d66c6a40558a3bfe3655c1f0f86767fa20857ffe2984c7c73573b9e87caf3644a7577d518200334, 0x68c2a00fa2584a1dfdfe6c5c37dd87405097e54cdebbea8e606e12c93b6de928f71633d19cc65a8beb77f12a7944b29641b11f24c019dd47b3a003a039a3ff347a0ff0698e619c29dabb2d3fc1396f21a8c80d4f3b6a52b3bed546ac0bb5681e0d43ba8f7c1b935df96f13138f34d0605ddd5c9a20b15025153cdd300c0027ef0838e0a1abbbf9d19f685f210ab6ff10ff4bfbfc45067e753eef8bd43b43b0245d3cd8c30aea31db75d6928b8192fd7f3b9fb2b90d12aaac17311a9ba32d16c1f4e8efabcfea8079a1717a0362bab9add06b6c3074ca291ca142847d27580381375e713d1869ea18fbf3b6f7b6faed6e988758eedab3e8d38cf087efed755df810858933578f6e00d5070b333cdf78e8592a66587846e82fcd45ea78610d1c09f534f5a503aede48547e5741329b91e20fe3989464748624a6819637d64c46f8360e0b0672b8ba269ac425b6636d94b2636c589be4ed46a9da458efe0336468e99c339cbe5466aaeb75f504b291f5405476de13ae688b797fd06f8ef6543cb7943825d520ea66d29b2e4ac7acaa8ca5785bfb4ad2b26334f258dac0842, 0x2d60be6b0095c35fb99c1a3a168c5f20c01602de60bd3e8645390feda9f56c42822f9a52146fc66345755892e7cdb6bf8413917da925c3c53dba499ee516fe04d590f4585a7cd17efca14d7d78f16bfd385365d0906b9ecda86a0ae20adf815078f9a5fc24f418632ee12d79137b4b2720b13cc55ef1bd8a91a80351e7d816762bb3599c0d3cca00305, 0x5f1b5de6b0259a62807052cdcb1a5c6d6e78351bbabd9d541ceaa8ee52dad3746cc329dea3d3c2d22fec181e345fb1e739e9ec99931db08a6de6348635544b3f2f9ca14f67fe1d162b3985e2f08af76e19f481877dd94c307b4efefd70fc4a6ed5fc2d0f1883ff491df0dcb400255, 0x23f829f8fde3ee8db7b7e235d4eeaf942d0e8f6bbdae7b06862c67df9ca122dccf798ed0afd77fa9c4f33e75eb9c7734a83d8c70f420ccebf83d7bb49ae0fa7146e25eb0dcfe2a3c86021a2f1e2327c40fedc9e678be008fa672f2ec0d75fee9c1e525dabf06f7b996519316c3636f734ea714ce75f66ba15cd39d4e16e3c071df96cd1569835fcdfbb0f1990beaa4d130e99ef51f038241cc59d9ca9548968f95751e99a86a11ba2b196fc6970990c81d2dfa316ac8f4f8ac5224d78010b602814a842f81e1d5d7a7ee3ab42e1d867276eefb2b33f4ac024289f363de719dcac8631c1ddc981d339660916f803ae7f7fc88c22fa49f80cae2cb22988b451acba57270073ec51f5f3d1f44efa91e941b2bcd8678f992a684a02a8ef5e8012934489c793f784c65675dcdbdc65dc1a553737a97b97441e41a34652d3df7e8adf57987e486acdb785b6c03ed0f09297a64194888710d31ef272d473a5cb540639f2536e8efd00d6f26b132faaf955571739c6f7d7893aea6f0de6f83519923ab1f9c4faaed22a84b435849d228d2a5d6042b1845c9cce63a2fb0ef56168bc8cba54dfe701903babe8a64f0185294d3772ca51c222a1275910d307e752872b6cdcd813c9e6a44415a12b8c103639a99bb136dfa2584acc5f96cf3b950ba1bc3e9ac5c50288ef6e8ceaf1e19915c0b02d3b4f1aa45339b350893510e6f95a24c920d16d9a0ced8ce2a973346e1d5c669276c5617631259c092ae50a7d631c7ec58050da1bd71cabc7f00892, 0x348880f1c009c0f6e4ab03b3735f2bc16f0882a4051aad665e5d673502b061cb6d88a216296251b4ad658dadb5bb1f9b3146ee78001bc74df4a6315867e59c9485ea3f77485d6624f03889cf3862d1eae7f12a97b8c4cee2b7d4e95fe0282cb96bf7bad356919b2938ad3d4e317a2d66d656724f9fa3f98b73a953e87004eb108e337c80df5fde83a9d4934edb9a14945ca4038a6685565623146e5f0d23ce3b333e35d4e4000295, 0x2c064426dfbccb25a1dbc123a38efb8a4f3c98b5b60619f814b984f35aa991482a09323afba39d69f580d2d41f1e6e49e4a0cd23b8f49a53d140782c4bad5bf8d57e12b084cc9b3d1deaf70126d971245639863716ffbf8587289f7bd8243f3f51210ca73b96d9d66a64869aa0bedafab17976b655aa4c9feaaa51575270ed3815a6928a18210fd7b837465911e4c7f96866322f8e679e63e613bf8425f5c548cc0306c0fc967de512d594390f6f7b0413a8f15feea35ff98c1ce193dd7ef65753f1d5c401688c8846c30496e8810c3edebc2cb196b5cf23ac711a2ba1dec18705b6c7dded313bd5ba7145b4c1a9ca40db51033e50030068779f99a431249c7f2e8b2a3dfcd9cd16225a3a796ec75dfe2437652d5877bc2773e24136c67b92726a0add6b59a5717c01b64a0129de7f13dfa1cae41fdad19c9c54d219cdb2b7a59a86f291b4c4e71d9dab5bf9bc08aa236ee29507a8ab10534, 0x1c7da405dd6cc2b36ab1f2d2a4c694ca78383c6b8598d3f1db38b5efe205c0648a005ab12de7da100f4, 0x20da2add4c5ea946db8c50c2a0e5f5bbba3cffa98bfe5a5ce352ef2037a61b8c19673acd1d0a19b4cc19c9a768b5ef78b29fe3e30153860721ce3ece5a90b8ca0668be0a5981df18c77fb7001c1, 0x18f1a34c0a0a094939022b9957b8e8741d249a28979ee10b902f2904112209232a4ff7d4f8e11f513208ffa744cc73aeb4e6f1f2b00112, 0x19699e6ab4853e5fc3c2744deb94288e6ef160541bb0ce9ea5b8ad453fe78c04ff8d74a4b2a034c50f6fde91c9b54ae15e9a96f91cdf24b4cebb1678e46da2b122f9fa85d278cb2eb369507df004563b4416f0dd3661ac04cc6b7f5270eb66610cafb6101e4, 0xb7b73686966a632c2071d0194e37297665daa1a95c70b0042bde9d0558489adf75bda8329e34d9245958f1fe714b2c89e6105dcea6c20dd20a12a5a436ee3bda989c1b8b72120d85654fe11b3049d72396766dac2755cc634ed03ba16c101b6, 0x9da97fc25cfe5ab460dca62142105b4717a61ffe77ea4248eb1bd2abcb2145b898ce80218ccb9cc4fda52de10784f691201a9ffb6e26da8417af0efdeabdabe8472a7c10d302f7b0905a542f675e1220e8baf4d1bcbb434394538b4a615781002cb516e3cea453109bb80c46ab25e17d62c1bc98c05727e021d2fe8de5c000cc80b866b841bffc1a8308e18f80894988ee6eb896192511fc96e1d6424ba52247e62c2d91bf4027ad21f490e88cf29776bccd22abe6c108123eddcdeaaa9737794e5e59e6449d4d10b297d92a3a9b6cfe3df23e4a35e62491d92c5afa9e62c3a98912b688b1a10fbe96b5d5b9b7607a0702bd70ee9c79ec35f62c9cd4c3a6025f92ee2c06a964380fe6b4602b1485e39dad94b483b33c6568809953dc1097302420616f8d3a0fa566095ae41a228f0c66cfcdd83992b3634802908e43a8524af6a419958d428432323c754c624f3fe46d06db21bc372f3a473bfe47eadcab67d4e5a4a4282768ac6569031166e5fd0f778ea7bad0760c59e67b63f5c8186cabb59f10603aa4eff5a8b398bc8f3908853db62a6e353f602bb9854c1714988f003f1b4d1c23a4b23fdeee694fdb30c449c5483f8d1b7db49d0b4136dfa6a51a68326af1d470b332a1b2496a2cf8c62618500962ec8ec9cec6e2c83e66d7677fd178d741a78c908c36ab09e6388d876543f1b44cd6a1ef8bc7f9281de80b8d00a82, 0x290a5794c871c173cd8a50559b39aa9d4746cc7dc9b84cadedba7301566c9998f19f187f26179f8e060ad8964915a113de7b5e9a84d41f04f1dc9348e2dff402e9cd03bae767b7ee8245e91d61a03902bd2b87dfed8f7eb5d087d8a09a48d50048543ab397f39297ff4dff3c90712b835a82861c3e5751ccf4118afc9308313ec2f0fa8168ca1b0555e3b7b659308ddd1a7069e94b26f29626ac3f69de2b256a623cabcb85245f3e511900344, 0x2f8d095d8e043ae4f4b5e98c87d31bcab2253a8bb6b6532b2e40ca15aa011938c8ff62d5e1e43bc43aefc9cdab6b56544f00b6, 0x145b05c91cec7dead46257f09889ba6b8fefc342f5dfaa8cff77cf0fd0ba5b888e2bcb5f9c7ffdf519c90107b9f7a8fea61652271ca443ffa922b6aff46febfeae97a76e41f69a28b5389b13ce0cea6bfbd849b3af895fc58a0831bf98e82ceb74d5358bf9e5ecd41bd35e21d4d8974cfbac794c5eed78815358ad33cd244cae78ac0b8ae5200a16e341a09f21dcdbded5792a2fa2a38556218cc5f53e8341ed2e19f592015c6a03edbfd99ca9ec7687d18c39cee0c86f6c0004b54dcf464526e64d813d28876cfc42ef1ceb0745f10b1aee34ac8279ada83eeaecbefe9e35a09dcf909606c85d7004db6061b3b0d45b26656162ded0b12dfc6f7f2bfd8f286ef363751429e0bca006a8d60b3cac253c0be9403d1ab0f8650deb565cdfaffb71b8ccc6352a401cec39ab1015dbf4f8ce86a2127e23e3da793ee2a03589db0dd4737e847c9323c73236476108990825040b2e3970ffac3b03132d326f9006e3, 0x401a5d0f51b5973925c85474de0feafaa86864fcc142df8cb012c6e98c41be9054d0853b5f6cfad421621e86d54867eae92dad69bc6d7d9e5e2e454c3b808e5a14ee6385be929b44ecf1f7e8728347da2b9d75aa3efcd4f1aa78c267633d3bc2fd527a85866d6eaa75ab905390a0580b0838592dee1357072a1520e30d8d6fed7a6a4cae2d3794fb9ea516e653dc1e28601aebe36204f38ec8db23ccb8dd303d52270f2fbf6e9412490bec3b7c650d7db9eff1c7fd61920aa7aa079dbcbcd517f90e3d34f63e7acac3c211276270b31d0999e1229fa04717c9ba4c9ad5b790a8daf899416d0fd3caec675f8a05720e57ab0826479de593df6ea3f54ba9d3daea89438f1090bdd1a95f70c8c133a714cbb7dc8c7026e6b9c0bf667636393a15da5316c7d079d3e47dd2da6abd6725865aa9b3bad20aaca8de13e33e1f5e3c56743a9a145d4af453353f43806b3, 0x2e65775724b78640302c866f5300c67e65ac73831339b507fb39ccfbfd8ed5f590b76d485fda9a6c67f8ce54e918fffd36502160a52acdcb53c7481e986c1ebed271fb68a4db1b6a1ea2da5a90b54d5dd77f6ae7bbcff9078c9fa515ee7de01d43bb89d1a07186010116, 0xf472a9c4bd6eb1b965a0818e27ae83219f73015a4f72db6330bfc2f659ded85dd6e3242d1cc16fdf2a06ec617ebda86791e6b7411ab9e5e5403eb9fefaeb92bec8fed34eeef318d9d679611f26be153b07b341364b657c31e1a67330a85f2adbc70824ec4405019e5f0416132b352f3af59f678ef4a3ff9c3e182405acc7dc223350ef8e5c446ff61d51fc566fc0c45c621805be52f1f4d9e77a83b9423f2716a252f25704986fded63de5037c939ab91c2b55bacb0ae6df0043f2d1697706d338d1400469fcaf67d72cd4fba75cd4d52a9343c24e653c1561b01b7d4af6423526a23d521b5435a63b5268ce8d1924860639a3c0d8421d05a0f5bf4b1aae5251f27d30e2c8b2413e4c39fe4501de7faef315104fa6f2f6868c076aaabf03fff8184f2d616f8de4e1619462b913ba35488ec9297727d82e6c05e180c2aa85bfe7f6bd7f007cfaa4be4249071a3574f7f25b423519edb67a8ad4755748b310db4285698f4b4a550ad6b3eb077062884197986ef9007de64eeb753e7744e84ec697d3210ab7d663b00dbc3e0a388da6c97548f9fac0027bb0c54b873acebb067a073dbc732de40b4adbfdff1954abdac4b18840647d3209e9486e7297490c10851f9724644f215d5b0417b0833618565cab92f52284b59d1885ff908fa4d9574dcb5fea697554929b69b33250318c60546e0c9919c890a34c42a0d0a6800bab6f1061b55e2ae83e250e5d3aeaa9317cd4b4d86dab566157c6fd29e97b9f10524, 0xd5a82aae41bbea75a40ad1d7dff07b3c23dbb1624d7babbec4a1e6d9a5413121bddb69bc852e4e545f83083eb165c77c906d5bb8ef0c783bb470de87a45c3ac65471dcca2702e4fa70c593141100e95e8ef992caff4557423d397ed93893d8dc8a43485c1d1db6db4c5795e4284b74cb51f9b8278d2e13e3106096bfcfd94231b849d64bca5275e9046b771bfc16e3faadd6c47777f32e37fe99023fe139421ebd39a79f2690f66e2068c94b5c08af820497af1214740a1a2d6c635c7d0e32c47b9b0ec9745a8d4499b48037539cd24088d845b8c9fa41355653d10ae54d544388ab28559a4b2fc75d01fa706bfc5498358d6c8c3f9075d3c931fe78bde69699c3a19a03c27409d0542, 0x39a3e4638b4718c23609d584f0d80c8eee29c026cdcbbb9e4fbc15c373a98a99cfe24ce6ec32853fffffffffffde1a8114099832b3f7ff26b3b88c45d308058512bc1012c64f4434908d568c5001251f5de26ba204d89e97edd93248d94e4019a681d5410146, 0x22a5cfd1d40bd43cf6307ed9e7334a351cb2741786c11ddce1126b7952fb704c6ea033da91db88c40217910713e9c71666ac1bd0ebaa6df0eaa1ece3892dabb137e94405ce536d03dba5bdb3b3548280ba532a4b24c513c80f74c923ae111322aa1c1d0f61d19191fa881f0e44cc0f557ba17d442f25dd7e0382118f0731630a4ab77116ca462455b572590fa0ff7e44eb952902fb6fe46ad58bf30002c5, 0x1553de8e0445a6d91f040b2588099fb200cd88988b6da39812232ef00ee004a2531d32cd50493cffad3d454ad1740fb6a09df8a9ee2ea83d26e9a568165c269ad24d73af9bdbc79ea4d10f5f941eb8f2fe3b80c2c1ccd38f229a1e32df3c9790e7e05f787ad37cee89464d7e99d66c4f9c17e793907fac3e8af0298e3e743e249456acaf58035da752ddc943998ddeac3c002d4, 0x4b329cff3825ece082d595cb34d6cbfc50482e65aca921f36129404a9304726ad39ac5b14f1bc78da8ba6b7fa76721c0d0f6e10f81be49a14785649a42b69fbb82129633bbd82156e4b9a7ed20d7be6c85069c8d61809cee1393dbcaac401bb4f74a6687a2dd21cf05b2699e80cf4f56f6f3581ff0ab6b96530edad126db05458c6f7a6b68ccb9192768a4dd33d41ed938df1154c3e59e513f3fdf4a6d18a59806e5005e2ec08ee119c462fbd9efd47e1ffa638da3423bcf4ce5e1d2c0363f25ae4f688f73e112c600335, 0x1c750d41c735431de5495fbd19392fff586a2fa9b2b9ddc84bf00441c28f4298cf845955c4832fa2587b34efc960d06a39a8c806a285fbfb8c9a589dc573a1c4fa12788bc62dc874051fd13fc2fd6117e8df018d3211c6bb46644c97d708dec82d316f0e794cd347e13be0afcb99abb9ef0010bc62a44fed9a8a38110a9c8c31a36f6b105f656bcdbf3eaabeb9dc8dc0b7c2d3b6eb0161d3bfb6ad0633ebd0ee14f2fd0b53357af9efe13f85fa37b069a3da975ab91230232e10a2e42117f5fa88c032ea6f72a28382062785c2e3d5a673551788039405c16a5936f019795ced6dd9075f2b5413ddd371e434c0f8c23903c1ed5c06a46a4c58121b3ad364a2e3f98351f59fd928febe0b9e53bafb90e216072fa191353de563989c713a0afbf69ec6211a9a631b4d9fb506469f0fceec58a5745912c2a50833acd4092ec8938529f75fde5c8b8773fb8a6f0c9d500a374cbbcd1d80062d9e25900466877d957651f81ab22b802dcc39d1e387ab37bef413545abd72a8cc4e008283e4bd0e329f4e18fe6642b6b898c958079a9443f2084bcc56df93adbaead44045f1f289190f10a9f1b7ea482e6321ce5b9287f8dec1fa0cffef9f6aed3f0d67e925073179e37b680048e48b8759bccbd1ee703d898b28370ab628385951d79714d80981ed71bcc2483a384d043b05048f0cca763eeba17290d9b9304d37768d9552bf77f58e297d813cc1f6ac992303a350e9d5b2ce7806d1cdafe49aa48c0d7710998dcb186576fee360ddfb742a5b9b850aa44cdf98e015b65d5bd3689041f64b60d0beb0fd0309b924fd0392a8511c97ebf64dbe42ccbdc255b9f0c27367e9aefa98393ce99d5a16edf69743b28b8e7e4dde40ba25058c065cdb6387b69690f6454f2c5870a6523deea0a14635ac20a063ddcfa33cb0816b3971773484d0e845a1800e731f7b434371d036b345ef5a00a99889f2246d501a4838e51bfd966204e1ad5da6e5f945745f127e035773bccdf28ad617fa74457d41093617e040ddf0abaaa58ef6f94d64637d5f41e0b52cd7b2d74b6b06560965602275463f515b871c31ee1eba306140162562687f717895789a29e6b82f391989dc7f3facf8fad45164166d11bc544ebe9f3cf89e2331503f7e3c54ceebda9e4d5bdb209685e8b032f6f34267d8179c8e962e6447580bc27e174a161e0b854af13d624f4ce2ba629a4ca4dd90cc2330325712224e66b497a9d927a8eaa28e13792919b265fa1f9bc5bf9a16da1c3e9636b1d42fd4aee8a91950342a10e29a5a03ea7a528d9c2c4681c710bb234b0ec469211c6cf8d3d82046384e013c80cf5980adb44238983e9185f8a055d9b0d4636ef4c6e128b6837e62141e401b7c079d75eb378e3e68e577be156d2af91bd768093c88c17e36302cca8be9638ae2ccc2d21883face991376a5fb06722ccfd8fdf36143b1da05b91c44a853199433a41cf43cba8b717bc1d2852fa8791c6e01fc07491b3efdbb9635900158239aa7b5bab9e89760dbd0a5d5d7af50dd8c240da50428153580aa6d78876799a25254ea931915e89d9c80bef9aa0a0b0205347b4ecc00fafba5a371b01dc5791e3654dea030ae3107896cc7ef74cdc31c092698f3fda64186f5418be785f4749f2420cc4d1f9193b18d0e2e82e8da4607bfbc768a6863a1ff96341ed5c6b859824ea9c1967f26c140f3243016810fb454a8ca29a5e4f83c79584d4d9d6859faa1a62cc770f3eec4915266881a21bcd5ea3500989704c8839f55f3697d30639ed00c85782b2b6ff42b22972d8cd12a88a8c25a43b5275a019d892ed9878e1a71f83803889b1cc70741a02f09ab80ffa1051, 0x17686c6e369d3f635ecaeacb0af38caa215de2db374e85d4f1432c48d81dc7d29ba0d376eec0d187cb3f7b00e9f4d6137f9feb423466a9b58fa4659d81cf68b2fef9fec7a6056e187a0294c6a138c99c935595b24a08289da4af3be25aeb14fc338c96e864e00badcaa8ea064a9a4e2084978e7a7e6befaca8e09004674129f0be1af586557c739d2889a5587bba2cc7215fcbec0a12e1bc88edfcd1488d6318fdb6a3e5167584d8f30b98d8dce336cc303b692ac5fd6dd3a5536a040d660ace78e9a06363538d78bcce1d942d8058f8cddc0cdc36471cc9682dd8e778d2b6d378cc806bff3aa78614d33d878f11c082b8b828971e13d7a87507326843b5459691f6679548674b476128871273cd667fdd9815f80503, 0x7c817360725623961efbb77e0c7efefe6a515f4fc4fb3fe096d336ae44b60036720a6e6c701855a4de2c9a4db2401b0b7c0a60d324f482938003b3070840efa77c1f506a81f34d07421e77d8446600083c4157c1aea00554d4001c5, 0x3cbca4812ce0f78e8c64ef24cd763db18b63b84f430197b8726b3c296c954c42103c573fda707eb81b1cb06d9dbe004d5185f04eb251b1078267906641a44af970437a8ce8296c1eaee690aed87b568ce47ac6de9f9afb607ed7d9775dccfc2efee4994255e256b3dde1957b908776499b23e5a5dc357798e5c8796f668c26e61d107d58a7627f0d1673db8b85d00f4700f9a35bdaf138c440d5929f3ff00c518f017e0d2e186625ad94327485150d402cdc12f3dc9fae2976fb193bb50f90539b41af6961b7e97993f41d254634acaf0698a08e66f62062bf9c080bb82f234db5c1ac09fa0184c9f2748a3ad843b95fca361a29d8b58b8fb208948b6c4e88c65cea3a721e48209d0ecc8cbef8254ad502882dc96ba18e9c6b41fa956a24672939222e09d75d7a78011c0385c1f47f82bfb0fb3e5d6dbee6ed196a08cebb8d2a0d2a91c55e339c3f195f4eb9acb6a903626a7a082d079e2af6834793caf4246867fdedc6c9e05feb8c02007a4ecb11ad9891016d8789bd16cd3042077270e24cdba1d9c1cef28cc1b2a5c45df6295974a277566625a2afcfd8c542af60a25285ebeea8e3841854497386edf5866865ddc8db142c894aa6272934a40f671363ed250860e134c5db4fc785c07986d0edd7ba9af860d64b343cb52e9e2a9c81dbe93fc234857c891c4acd63584d8cf5063fa23d0ccd33604f2d8e6f976bb7dc8f939b5fd163f83b637dbadcdd8fa3ddeb45ea51aa8335176d59cd9a89e2758176db797d628dd4cc5e232b2b293dcac9986c8cabd59273081a0d86f4f98206ab9afd20d4c4224684358fb6846225180871099578d4e206db3bfb972b9e84b21d22d9319475fecff31fbf9d39656d40dd40b4947d8d5e8cf70af60579f29ed6b17ee4ab30eb9bbfbcf3f84fdfbd2517b8dc4e6d0e3dd6d2a93980c019373a54b5a38cde5b269d30975e52d7c64acd8e405b96c30b08492ae76a2081ac086f1ff27fdcf4d9c2813773d2a34c1e1ea5f5f44dfeff967351b02fa0c6889facdf878bdc0a680343f7db0499f4bac8bcf7f64a1f13bf101680cf0d6558f3b4f449acf8eb28785ec6dac968017ac55ef19e941a37e717b26bc0aafa460f98552deeaa44b364eb4c2d75184f40173f09e3479f221a513b4535729536061d5a0289c4edce743b128b52c5d002a93f8f3d5e395b693a9ab32828ac34cd58c989eddfda59a39588cf117323ce0ab8dbab32723bb7b133b2f9607eda915d0d4d2fd5ba6c26f52a667dd70878fc8e07dce0e91, 0x628845ebeb84d7efb53ff394593b459ab7e5f96bedcff304219a18c7bb82983e497e1c35ed6829286f768c1bede9c375e80ef727bc34ba4437ee42d76c2185308fe0c86bd4bb9151cf9b9a34715c382db340b9316303fef2e083f77c49498b9370c707b000f26f3496ea0da1b0edd5c648a381a0fee0c38e56c34409df5034fa511862e31a0265080f87a57a81510e877f8aa14f4719730b32fed45a7c310ff1785d8861dbc6f6920f4cde0d4f82386d45809a46ff7764d5c03f86087b355a9fb2ee721f6732172d07c8c9712a0fc58dfd0a3e6aff11af7187e9a66ed8dc6bce4c3edafd7818897b4b592270d3e90b1a038591b43d7a1688a45ee7b5e9b9ed36795e12e3e24fdd85f9655a9ffbafd8ed5eb5b5c3919bda1a18fe7097f8eb19becc7e9fa450031b2dfff6010dbabf30a0608368ccf09c3f9db8693169a4f216a9472e225c5171632a34b762cf86b79680e0dd013ef1c7bb292622016b99470396676417cb3cee639fe74c725eafcde7185705fe0ab11b5edd86d4b4351335333d08731514093bdd46d95719109136c3c10f5afcaee494bd4229a766cf101d95fd650ab83eb3820e3f72cfde7a9eaf24336b121a2b7c89b272b8ba1fd073bddc9089365fe62438e074f8a7682a289684d32cd99250c3129e8f3b4da72f357c45b6a2f013a0c931eb7eb0643681d47258eeca437653b0f76a4c041ee544d4b5a98a5754df29886f5b4986da4e5c2aa920c542d85318a7fe064adaaaf9b06520934f1fc9251dc7ca908b8bbd46fde2773f9fd31fb20aa982f3a04fb26d602c6bb7af030a9a805f3c7e58030c90f6e03fc8fd09a73f81355925e49a8ad829baaa4b29dc9e1e1cb5c96707823487fa64bf44c8c4bfc20d48d873a5cafc6471fcc9a2624036a7e1a95ae6fb18ee1b00387db20590ad31ad71083d8a825483352ff3c1312a697d29e9584937f439ee897e65874ec673fb149eac0d37bdce07acbbfe12726656b1f94f0fbc5a290e56065153794777b348b2976f2867aeaccb49d87cee19595c1eed1de4e5e8ff7ecbdb8ca61b26b57477066cb5074b0332f8f1797a1453830e240bf2, 0x55d909df1469fc5c83d014f12435f121afe43d05f97d1e71dbbf2733bba863d3e583826b54a0ae95d6bb1e44ea885595e0639735058caf6899932c4f5182570fad51bd42be23d31d687a8e29987acb77167c06555e221386ed9e5bafcda89a3b92591aba8debfe1435345dad0b3f54ae24687b8332031971a2824f8fb2f7c65a907033aba537e6765abf6e233b0fa5315f9e906aaa3ca186b0ff19fedcfd5986d56928451f4dee235f062c5fd55aabf986db1cf41233c22b28d22d350021a0df57da70e726c75e10c948029e194d94c4e47c4141efae28ded079031247c749efc2b54bf17ad9bf4f858bc1c3d9eae716b5b1064c3e1e103426db0f702c626d21ec60f05f7f2c8a0a587aa227be3bedebd14ad75d3e69caf286fd5295aa9e5ce1cbd1cee0e0b6a7645b74e957bbcdea91a7fe1a552784a712d65fc095b37febdf75edd9ffd8dc2ee327320bf5543bc767e08fb214c606b9d4e006a3, 0xee4130024813379ecb513af0632064c3421703c7a967afb073ebeb9162d60283ebb6e31aa7d7e1870d36ae0e5c1313dd0de76878db224942c195fc3cc6c1e6ea814d901aa288cf21a2b264b2829638c89fd9cc46b1d1e9131438601d4e6015dac89ce14df837562944dda9fe6ce0a8517a1321ded8e4bd8ddd876cac7c392a8025a3f4bb7227eb1c900092aab5ee50d4570c70d7645115b5d7991ac024b2f2b9fe2c43d0afae77097f2f1f4d05736ee033b576212873a4adf57f84e2ad0b228a711fb1c42cbe7fb3de04bf5706fea071d637bb5c85ad70dbd8daf4995416638446bb618004830676265fd05fc96f001ddb18a0bd601a99904b39b53ae353065bc42c2bd6d044dc55b1b9f4c0680b200c296ee7205d8f63b6b3edc158d530e72c9304dd833786f7883b0874b5958f3a7cffa4881971f10b879ed52de332dea1ac699214b3173327e866fc13657dd63994c5cd6b534ea2e1761cd698940738e3a91b2b183b253a3c7535f4cbe0c3920e9d4800d35a3bbc7ce4d32bf1fc2757f00966529a933d8d2a2a8fc8e1387cbf80356266067076a1e6a6a6947fe4648251f61941af782f90fb1665d955e855880f28db6ce037f6c3ddecf935f87b41d647457e881724122631c1c37eee9d66e8e77fc9b2f0f1dd034329a47601c229a2d53c3d13064ff6e5d25cf0e5f0f72eb00d6d40fe10e822225aa4cd4556844caebe63288922b771fa1b324f7afe71b3264c02f2b457653e0c8e8819837b5b64c77c0effdc5ca20cd0bce4a41dc06d44cfadd066aaf16468f454fd781618a0d4174bc47e19eaff9771f714b681d0961ed5f2bb0fe8a3f5404f901a43678a15b4f3f86e6e369891795a3b2177cd970846bd48c10de5473eb72fde9eeea606510446a5a2e403b0b1e5ba96dbdb500ee6d3550bbc47797877205ff6e68e7d9d6ed799018289bc9869f93f9f079d26c1f82a457a2c7de6050fdecffb5a5a5d52366cf1df15c7e1612cd7b24186f769e52d770f1a194295fffad3fd0253a72e3db60ddabf2b089e7ba77f4db56553210531c1bba810cf559b2afbc6a6cc04366d7feca23cba055325719ea65efec1751040a5a290ffdefbbcdb72ae9af19ffc5bd5071d34b856ac8c8d4d4737b7d4f3b21a2b120cd70b893f75424c1fcf2fba0d660cca60e2b0d41b845a2e1f025bae027391b849507aa8f041ed519b0efef43dac901fddb10888981487c37161298fc0b42, 0x45309f12357d5e8b5b2e5820c728650d8a5a563cfa4da5952f396d76086ab2ef09f5781dc628e09b24db15ed723af5be4dda3d4150d0ffb1dd399318fbe5b208e929a2e3556bea93c032c2355952425dc3af5571a4b48a329ff8ed62522ecd05f21c5435f446addf5b3ad78135222a0ced9f34f0af1911ae9ea10b3f44a6e43a34fd8a8527934e012a984dbf805505f260a3725110a399d92ff678657eb2dfd3180e27b913753bc5e95835ab34dca32caad40453d39349764be131dc5a1ded2c36c8c57a76761aae848e8104209cb259fe26c6df071672f9b7f00424, 0x111b2f33fcb6b3195ad4a61b62ca98ed1de809fe01e00f4c15b6414b940eef551fdee9e427c04f0d3a952237e7b1a0b8f742b338f07d1c6dfb1481351c6f662a7501ffde7c3922ffb6b76275b588c7260eee63b04dae64e676b6f0f9bc7b572cce65d73c703653f97742f67d7b0d2d769286cf4638d70c0208e5a74d30385316f543866ea6d852dea9a503507110226b3017fedf54aaf7af85ee4d6136fc3ef1b196216e9572b0f9857f10ecd7cc893ab0de4260ef6d92f801f7c7e13e6526d93669fdb3953b41ea2707ce6aa6a552f1c34021f622e3f777200394, 0x697e55b50138a9b40bc59250d92e9e0028b9a2028cc4d2b1e58e8ec2d39007f3c797f5492e38c5eb90103, 0xb478bb1c1e97beeb9012801540debbd37b8e5e29c4cf4529381a0ad805fc04fc7d4413d2b6ee5fd236e8f3972be48043c35a485ba32b9c9992c1606b80f1d18cb4cd4a7e3423f82429cdc6e57086eee9bf011766186cf113405427219d630ac676127eccd12de89c88b73b873bcf6800137, 0x761a099d0716204d8d8b7f1928ce31ae98fe47b61341fdf85de6a381b55c4e0645a43dc27e8b45e0e940ed2dec59a8c51c3b1fc0edc0c8eced4b437beb2cbc56596d6b99104f4e814c2a27f6d5f82c896ededa5707eb9e9b93558e865224f95759795aaf04bd8cae7e4855da3b6e38f69ee356c6db59155332fd975479122dd0a252c6810176, 0x24ae24b03416764a9af8ced7a5e253fb3a158772ec3694948205634a39581b9699ea3ab4e10a3557306097dabf4003583cad074cdcf7d59a3785bcb780586b4ef03cbb20a3fc154f87cd300a26e34970da9c20077094b525762587d6c153968c84af3b1b8a40a9119d66c9f52f7d039891e084c753e6159954066bf09f7b300c54b9fa9cade0c6b0b4da834debee4cfbdf9984b58ae002b5, 0x6fdf65184dc2bfcbd1dbc5e4c5db07c0b189037e20fdfcf1b7f9ed52aaf3b1071b175cd9bf62a406662200b562126f5f64d69e8faaf33f4ab0c1e939c20182, 0xcf8ba7f3a1a975404abefadf1ba280561a9c0595941c1a9026e339aa553e7d2677b3223a4f8d94aef9b1e5fd8c154a363c70801ce506113eee0119c4346ffb80e5893fd877ae6fcdffcb0bdb56d1b983fc0ebe14432ed574fdbfc87d8f193b9dda53f214b02c1b3680a4986550738b971d4d09144ec9f60eb947311bdc3723048480751a34dc696fb9d1f21a8932c215c5a9ea22d68339c4c9bfd0dda7491f2c7e28063bbea5bb042102e5, 0x9193f7b397a12ed7402a97908847921e9292b9793272219e44f3bec8dcb5e820dcb428800b16f4352142232ca798080faa145c5c3e0a1ee7259523fc5e7ff43d34a51dd5bc1940e3805f74bf7f03f9c1f014083ecc8cb341161bddf3a3f403aa0ddbaea6ebbb1ce0272, 0x4a44424bee54018bc998aaae28dae833109bd592f6a739ba60d22eaffce8d06f6780a0e98ac284fd17be9ccc08e4d0092bc2958e125a8456678699eb7c4b606c5567eb9986658e8e36a8da997511197129260803dc45a23807c3a82d52b004f5514a45058aa823986d108ba0162e9d1d923ac23247bb4be827b3953d425aa784c276f3a58978318b7b375d5312d32079799a39784d51447bc95affa7d513ecef134fbd743f1bb7cbd3a14604fbf09a5d2c4aec4712c82679c7924f49c5af5c5c7f13a5e81e140d2e9c4d6f83d6d7177ab41a73ef9823d199fde74c63d3f1122c8e43b2004c3, 0x2515650ec297686e55b8f8ff414ec7da06e88488447d445d97213abe581c94a8c3cecb41783ee141f4b2a695f5bf1be63f49279eea7e4ed4e40e942804333256d62d2a65df9ffd26348eba8c89d5235da5d4c5f69b9edf061a3d9369d9d286dcf36aa812d044beff11e0d4f8cf706225cfa1c6d1b7db2cafc8827d69c0d310e2b609dd0cf533806bf97428f592685c9e6ada0b5b18dd6c7f5186098c59dcdf7a7eea1e60aaf5986da663b77b7dc9d028326a0d7a0d7962f24e0c93adca86f05a1fe140c96ed6e2d0e62c0b238e16cd50e0907f37670a47c7599af83919729260b857745e6aae9d1e0ef2a34662be5088a74ae33e3a8e094f75994e679cd2487f39ccf41c7ca816c32532c68c9e991f200434, 0x401b7a08801b9b09d16a3c3c6cdcae97ca9af009bed71fb67c61db0a1d79ed63806d7e906d07cc0823ff2f6e0cd46dd2aea349af9517c53a03a1cca5a3de636822e84f7517b1073e382a26452b470f2a7d3d75343b16444a630dc9ad8817c6ae8be8fa282308a2cde61de3352a3ef8c350f2fd38c4e037b6bea63768b84f0ae4b0cec311ed27cb07cb5bf77391a1221445036686d27c5345856e9669597671facde9b69412409a1c22e5374c23965c8b7e7ea3daf5fc21d74436bb22699b9a003b4, 0x793b8434f90fe8bcd4dfb6cc25b7ef62620cadc2127a9b51d3eb2eec41c876d5f9c705b7587b6a1727714dd9d852f2e487ce139bbca9467f70ffb54d4bf82878687d69b1d557804efcb07119aa86c8f74ff836556c549b33dc069fbfb6aa44cc4ee7439d8af77b6094d6989df26433e1a2316933db12beb860b3357dfb9938569e232fbd43e1d1f115294bffcc90c9c9b8aff7c73a60db40fd139645dd21b4a7f2d95783abb969df7fa3b60e8ceeba879d382d7a356e5e18ba6131e545fe6eab48633504ef288b5e9115d086f3b4432742514a0151b3269edcce578a518967e448a7b9e5a2aa7b783dc5ffdf2fd4ed7a3eeecb3b758f47a7e710caa77f59af77be707fa7b1dd4c22a64da974298b0e761ade5a791f122225046d0afdf3e53be2be340962233af635d94d4638d58e2db4dc772cf2b95deb8abeb65f0c378d9bb1796be5b9f34c4987827eac838e53cf3e2a02a49ea4ee304e101a22e94960c3a4c597a966b5d162e4f47620d019d414de43a02495d969fe11bf8c5a1c742a58100ef0039806adc29f971f319d2c4c8682068d03761b556989dd9de9c3ed8d4462b9b3cd65acf50bd024f2d358d0519706c5796a28d8bea829e2491f258d67250775461d3bbd5faf98e6e48f452932ba275b11e8621d33054a18bd95568256760cef758a010540aede63663ff815f49fa8472c43e305e001fb51f2b0a8dd2fd140ece1f54731cd7b8c7659e78ce0c9ff8a74aca0b3bfefbd5ba366fb2f68eeb3a85c725bcb740ae3b49a9d790d7fcfad8f907aaeec3c6b33f951827e1cd7e762a5103caa46887f4c94a5d22f0a100bb1c4cba0767d9f5bed506e8d54fe2200245c13080ea88f0d5201ae0d125eebd27f395516c22bf50dc93638686a2f5a1d9b4a351091bf05ac73a9d184a3ed337b718f389400d2b732f47ca501f3276fa27b8cdcfd59741d81e6ae3cca2dc19a3f77702db065fc0c81216093d177cb9fe2671e0c33a825294e2509827b70cdffe04200478ecd2741c947e99deabdddee5b336c118dac03eb4fea134776202bfb4e1b12e6cc637808709c6ea00953d3f3e8096a5e1562e9cf6608e7769e4b6c0f7b26bea0b18cdbb151fa442d8d90cdf5dd1bd3edca2daa0b5e2d8f831c7d8717eceefb30a77d6ad03612aa24a61b5f66f4ffdb958d85e005cc557550f01, 0x10d548be4f647cd38ac423f38fd0a1c03fe47aec0c5e618cb7e34e2775c29c7bfdb67e512be1aeb10b71f5a539d5b669450ed5a06937e7a9d63f47a545816b78fbba22d2c23288610183, 0x35a001884e26b95bfadd062d7dcb3cd5822a5fd9cf08c895b364a63893d1209e2da9c52a4d067f22ed5366282e6efa049111eb2272373cdba8790c32d597c1506bd7f8d6a4dc03f97eb355d2b96d84143ceacdec3aa7ee58fda3ae2939be9000205, 0x6fdef2d1e79e0174f34c95cb98c0ca743767c95b35b90706ea955ef215aa292c4b2efc21632906a53b16f0ea35c012b6030c12efe4143f72d2b3c5f726be3faa8e6850eba7bf4a5f7ecc45d0df9d789b504dcddbef929c6caa2c3aa674b664a326e451d65b614d0960a869b00234, 0x210247cbb2740eb9cad56bb1f818928665dcbd1c7d39f3e011f462c00b5b94b40b26e60c4805b01b5ee7c137053c9d6f23f83f9f3f2762168b20b36ba0e45a15880a585f5adeca4ec485dc8ab463ea2389ca749c92e5589614cf3ecf9f6b5cf604e5ee1113a9aee4173632da602f2cad9ba9cbe50c3cc0bfb5977981d3968b98ef220fcac3271894c8e51892d61e5fce2b111ad2f658d1093818e1fdf33ea159270903e179d9f468be3b2cca4146928a80296998bc8be6e260cdb61adcf7f4631d2f996b276f483e3d2c23db5e2f65fd9c9ee521f14df07ab4f70f0388b426841cdede965b79ada466e89bb02c385d3de32a7e71c99969df3213ecfa0ab63369f6313743b3199254c117c73cebd1fe80593, 0x282f7c408298f3a7c6a25802809840850117c586f2562d660fea00b3ad04c0ac7443929309bed5a74b41bef5cc5c5a56015d5b89bbeb6d86218b4ac896bad71f727f4e15c68b046d16c983a594c8db368bf49c8f0114c3dfdb20f008c1b0ce3777f441f2d39c27668ac6b2b55b7e0c48eee50ef018e50ae48390a7c48956725b96039418cee9f7a756367cc141a0571b20f680dde723d2ac8b136e2f09451b3c74ce385eb43abccaa883d0f5b84bdc801f84a2c96c92482f3474a248ad35017d1d473d61f413603fe92a0f70054b60c5fc6110c2a42268a956a3dac2b61192611f3828ad49cb941e86fb6bd75589497c59d700d5957a3ca341d61b37f397396fde726bbab90b85c35277753cc0ea6c6a952915bdcda76c6fc12a3b601b7692fa8691f9af917322066a21ba15f061eaad0df4b4ad535569137e59b5b25d6aa553ba5581380ed765a75df6481492914cf1674da2694967674a61ffbdd63d4fdc0dc01b483445152376d0313c43315f6dea8ff2033003e8a9621f465a4e70395bf6b13813f8b65dafdb56ed53e3d5049d3ffd16ad606bc4e6ab0fac7077188f9538a8a8136e2678fa57c0db59ae7794360c2fc6ff14a71633f9f44d39091e2d7866692ee84132ff216a95a57103ae78d799820e2e917b10fb384d599eb6dd18327dfd5b42cf302f722518b3b514c6b361b02c6fef4bf22ae83950cc9fc1258707b32d4cf00a78a8dd10794662c6acdc2e7a1271cb2ac505aa4424fb66cbf53f6d578a8bf8831616df7020a82f67f00ac2, 0xfadfd0c7c66e8346a97cb092abe3180ed7d5676a9b8124b569c37f48a2eb7b12b25fcf1537e41484b468ad4e141c0090b37bc72cad32890371341220d3a14d0898214d4fa27ac2231529aa190673bc598afdcc23dc2071100db38cf685b7deced771d419af1d4acf5c826d3d10b4072e03119f1c53d793d19cb8f6ee89124b82714dbe001e4, 0x1f267a47d1d83b9ac1dc51b2b44defe625304966db4fd98a578f3ada304aabc4dc4b5bf41af1b6ac36725a41d567184c1562d039f9b4420b05cf675152898525fb8a7956aa705f725f0f40274fde3e8128b70db877bcb39074090843bee1e8ed875003ed3a9658d03ab4e38b00e743e9b1dc7fe7209bad572173aa2e3dfa622641efb8417b83f6b49c316fdf2870ad000a5ed803ef9c65a08015009f3703f2cab01dfed111e04301e2490ed8b3ac157598ca6f39be30cadb4cad3f77bab8b01b6e790c95075dcef7938609c5166a56a19a9c18c159577fae951527e9495bb9d6c8cccf36b5b21ec97fa8be4546af67d8ae8f59c704175d62578ec51f541dce7ce3fbe394d030638e55b099f1bcc7ba4760d77cecd21b91f93e97b558ed21cf1bf53a90dea9ee09de12fae130eca4d9d349bee1c11e40a215da622a0225a81efdc1a4411ebafc4651f4b43613682d14248514e5b4def0c63bd9ca02aabecb00bf5323f29a790be4b9226e88d37e08a07e50a84e7e6305b84cab63142706bfb91a59b51952cc2cb33fbbf349dc7d574dbbdafc8dd80945c029bf291ae0f80bec0d87e9e37677eba87f7e502bcf3be80633, 0x2b1c556d1ed1bd36118a279a4642823837669ede507ac18d770d92cdc7063b689d92b7b3a9be231b99a6d4b43bd31480716b3716192175776c20ffb0cea711f0f417b8b28529507bfd5a8cbedb1fb08bf8ea54a0068c3c06fa64d358d09ab858bbe1861d38c12574ae05e3c51dabc08c3ec670b88c8167ecad4079d2b2213854d8fb827235d3370a8ac3f39c45427c540a903c7d4e97b5c83bd152de83c94840b18a420050aa85d3e6df65d8b13a1c26dc2cd8d0ceaa398c9fc1e9a88d6b6a600549d2985cdb705935c8bb0311245fe18884f667084f38224f32668d23280503, 0x9913ab10539c79a4ba0eefff0ad392d453dc849c0856098d17b5b60f21a645653eb3807392a8fa93f203cb0773d5127001c185c5d03026981af076db4d431167703e4244562379cc06fa98547a93e5459d31e1745198163ef9b7c9e2f1119f7ca26f682e6206ad06e5d711c3b32a24152b80e7a6dea2ff9425fa54eeb0d675f3535dbdbba2d9f507e4134fda5adc24b57c639225dc6a0e1949e37d4caa61e2c1d657a8334a6c4ce8e95a0ec8432fd1bc340d485746c6d52d028d0eeb98e6a68856c5e01d27fc03be332ee152243193aa28e4b07fe19de9b9654b1902abcf758bd94b8295527493e926c36afdef1e9cb6c33303bb48cb09a5b367585fe54cfef217bfbac107e45ad7a7e60c876ead2ba6478d41b0e6c0e9e10614265fbc57367e5db2d0b5660fc737c6d6cb5739a5292b79fdd1d0c8a920200eaa9800583, 0x5c03e67000508180ff65747271b1c91c180589a418379292003f98ae02ae5d5a63a14d34100b6, 0xb6650ed0e88e8763b8f3baf4e2207c4cda612ce750a87eec3488a52ec69a4c8222f5dae95f73d024867829a54f8cddd95a554d1b7bf270264b969c8530f1e19481b9fe6e039004a3477032d4d7799f73d4450b63c16a34503e2a1fc58336b671dabb90ac43f50af26c19e1fde0cebb10f5729db31e75ee1c10b1c0a484063c168c6310ea2e5e82f19b56a3eeca699c01b44afcca11da5d869fed12c6c3a24dc60f1b74b02f9c3985dd427922b221f1024a568a2ee72bfcf03183c72fe14402ec16444ba86aaac2021463f0e7e86c3282394ed3fad1c42216b9fcef0cc46232d8dfcc666a65e6445795772ebf1ce709da0f3f3787a2bd033767379494839309282d906227cfd089208ee761156f4d0662baedb05f3565ff43e59e87d4ca6e593430bd5500e64fc4b105e943185fd2fc05957359cb71be13f529cdca92b2173b57c30e6f1bfd5dbb79c00eb350d4c3233e5b26d3c8666efa17feabb21d91a8d2b658d216ab006f31c53f7b9fdaaf9d0cc4e259fbf3ac89d6533393a337ac619ecb3f03d2c939f3770bcf8f4605e879c42bd19e9acb2c4764641cadf4496d77f930312e44e3d5dde7f053107866e5b41c6610a7ab75472cd48950db63710891f4e4cc6e1c1c9476d8649bd85fdff81e8bd8b130aafa8356d4af234f6de3adc394f63a16d732d22542abd8d0e8dd957a8f5a47dabd9144a38c51fcda7ebe5add7fc5d7067284908d680653, 0x3577b388c13412a3142a156c48f2e8131e0fe05e1e076da6b2fb253e9275b2369f7b003997c5d025225a6867565362a4ae34b7cb6c912fa328c60126, 0x8792ab6dfe557743a3839e9f7417fde652c1a1ac0daca17b1b8b62139d4d0b88566341ea0f9cd269af5c81ed6c5c749f919a64b5677ea6ba1385bfe1de523756d123e94ff38b35ff8cab7b9b80337029770dd0ce9e99959203f7567b5b5c2209d5edd0a96b5211a72c288cfb11c12cb13c7fc7f8059c07a00285, 0x195ced09c3ece21e19cd4799ccff6cb30d5dc4a66736134b04a3f582364a10148adf6daf503cd0aea66503b1821853c08ec2c3c86c37c0cc6fb4d00153, 0x8537e3e0e849a2da3b73b4acedbc4ef06bfb7e11260fc0af6f9cf09a88cbd8ce3bad1ffe9fe6dcfc7a9217551dd8fb057c3dad8e4754d53713c6a3460136, 0xb944b0400a3804a7c7f32eadf03d1b8aeeeba753ce7a572babfffffffffffffffffffffffffac994e5882e2d8b270dfcf61d5078b70df0a94a6e9a2cd61a8cd6dfe93a9728100b4, 0x23c2137cdc5971aeab71289129ecd6ee75e045232894897a5cd117148dc961a1cfbc62a57246863b383b343e030ef47391e2cbbc264f119f06460126, 0x12d79a9043c2b083421b1b9edd034c827ce1ab7707f734df0fccb199e90279b6c6bb85d91f647f04c016beabf641658917284e6270813749b6ca24cc4f48c804fc791adc4107b028221bb7b3f7b60364cedcad7992331eccf8b4aaece33e09a50b2dab95064c7f80bf70b7307b8f5daaa27bb97650ec8f5c1a82ef98d34d40e7ba914252165df980233, 0x1876f38892c124fa3f649e09b2ea307c87a979d28930f53398141a8f6270a2cc00d4dc539f20ac2b9ebb31ee51d061de0c4cef0c0d0ed55fe9f442f6539cc0385b0d1258966e14435db9dcb68c0b18d9c7c0e02b598e85f24d03c778df0c290941f993081ade16d002a1, 0x415f02240178911c1b2521c914f872a0d7999e1bcd2ca716f166d98b0ef2d39a516f9f94cb1217e3184be244e5bcde9cdbc76e6d76758e243435125ddcb5d9294d973796b094fd418659e01d2a023d655d37e2e7920e88a8d6b75fc0d3b520424fbe631b09f7cb1147d2616786fbd650483bb174c41df4ecf887874085153f47c10161b84951a9e630cc79e2424c10244, 0x737eccf7b45ddab37c449f1aeab319c5850022024292cdfbcbcf12b2e31296b40b16ba74e1ed4f80d8d5a929a3e4e2c44b54b882d963d35077608b423367a10d0c63dcd1806e7c846bc356d234f40805572a158af85958ce258396623a22c663b328d4b9e635a68960fd22fa2d231249f4042478ce5530b7dd187ce676074bba9639befca1a1ffb102e5210d273e0f0c54e3abd5f42842b6f332294cbeb0b6c2cc137d1e67c37e84e0381111b0773bb88991a04b063a59b0ca352018793b70c8170c53a317ce4b2565c1b3fac066380f2b3ff17a8711e9120d505509b0277ac997a7f7bde7943f842b812ba19749b9c488910df9c50ade36a2b4514a3f1d73e83990e071c08fb1ba66e5f925d0e725a94c0f0d410c114115599b261c2e46bbf945f2a1170e6a3f7423ff1e814e9344f48d0348d0f376def37040e3945218c43a93bf031f439d78878de2eae268ca4e1c15e9d28f0b77cae9b4442b2cd08d0238a52f107e3504e1f75146ae0436f49d272c25a4032299f0bf3f97ca5fdfe591ce135c9819b78f9471fc3f503513f365ba829d9be08cc0c9eef6e469cb91c97cd6c81a65971f1b9bcb8e137a3139e7636ee80968fbec0da7c547b4992e0d3fae40950214a046df27b2d8119a39373baec75240f75fda5503b1b51785d6472b1776c56fbe815747658e809d4dabc0bb3c393367ec1198ad3249f83f54ec3ae701a97b7ce8043ad737e04e0fecae5daab3449861308074f9e4684a2399a71819d8580b67039a2649b7534155f2e3b3bde17f037eaf39f5c7cb139bc77664bb97b9eead6684e0894613d3c640b9f574d98aabc1102898bc3232b2ba68729bde276a4189c51a133eef2b48ac36ab3aceccdfd8cc22018f2cad2a369ec14ffd4c938e5c28f042c3605fcca5c3e41fdedc9034cc756d5fd7e87f81e093f2b25151a0d8d1f9cb581a84021df3d4f377c88225d529eac7e4b4f045375a79b3a395d5d47786524c11575ce873d03ac9612abbab90f9b67aaa43c3c51e5cffa169f53838084519963832dac4f05515faa476e382e6125df64a19e720ec1826b9f1a6218fa940972, 0x23c12c9c1efa7ce1183bf961b61180766bccf1d3fa0e5b92224e05950aa124307ca346f4dbed4c8c6a5003d6529e95ac52d04134e147472a60135, 0x4b89f9aba57c1956ef74e8d13613ff2bd9a650447d03e4121c07d50dfb46dc64901e00b3, 0xca13d963b0733c47430826693cb5ebd4c4eda66fbe5dcbdd0ee00f618da39e2a1947a72a84f0db943f51e44667152f5a9d5433aaf255b65f8585fcd16d6a72ef1fdc1178188bc6d96a8e657254af16d909b12e6dcd8a1c3fe90a5e1d2a0c2c2efb347e89ea3dd5e7c8ed62a4d70c2d17027ee4a2c26d14bcc756774d797bc84c9decbd188a5bb4a2f4786f070cdf19ec1c001f5, 0x16365bb89e8b4d64cc1ee05bc3b5713aafee7ff748b33ce6fc7aaff6e7625f4c409dda19cc4a54d7790db06b53833730c256d6baa0542b0ed7e918fb76c69b915b260f26e00178711610aee096c65831325807f006f01f94e0c956a7ec43608156ae5bf979b958a867b3e80fe375ecf6aa0d4130b09eb12146008dad10626f10cdebcf148d667d96de2a22fcd28dc32cf6ab55c43f3eef3ede4881de42136f505e09361479ef17da9d54cb1df0d2cdc5a1b3832597c241da3bdbc5b9ed3b23a64be3e21c7feab4aaaed32debed14d5872870d2869c0fd1078f1b2e05d6f247bdd9e0ca7744954659057eda70b43150c085f853ceb6b279349323553dc81ba961504df2446928501c31d937134f900e81beba7544e4f846fc8ec55095f7584d7dde3f0c6632c18f1ab6895d74635b8e7338d37c1b988f919a81e1f6015674550a914843d1f190864802d207a2d28b9f72ef45d28c0e99cd4f6b7975b287c7fb7c718a3f8150d1a7013f0b1bbd18e98abbd9edd22f32256639cf8aeccc60d68764077d6fade1a05bfbc5b05a8814f4d008b4bc83c7c07cebec7696cf7df918244fc46ce43aeb9b3e97118ac73c86bb461f06180db16d54b42a750ec5d9cd8de0aa0859f949bd8893d9ec2517b99be263b0dd6457c448325c0421a9c38b24cdb299a7f9921e6e1a737786b320c3d5fa9b954167d58836aae87da9b5360be70ad8e5e696fbc0190025f4c9a6c2cd6c11c5888c1d243739901b58057609600a8c410fc7536547b67bf3e811de38db20e6dfa9f521e72c674c95bc50ca03cccdb4409911837d9982b26cda3a1312d360e5bc9517b26420dad24e739312758c4ec65942bf9cd3a9c393fd2550884138de9ce41dcfd6b559097f4b03be8145f14439df7867215929e5679d616ed06bdd74d4bafe35300d6bbc2c2f6b3ce48cb485c05a45caf9885528fbaa4fd87ff6dfa2706ea9774e76243bfe2db629522e1700583, 0x1b810de0238d23e6e585c92341a141665fe76c24f72addf76db6563a2e29ea9aaf41102a93a90580a29d2eb6e30b5d79ab0b22b199f88473aacc78defb0ce7992afdf436dccb4fc87c2e059c254f5cadd85821cf089216d109f81df1cb156d74a22ddb44ba51383ae4705efd9af111573cf2f599a5f9ead3c59af66779673b5b6a45d1b7531fca46f07021a9d02289de12abbf4c7fb3c19b89e106b4b797d71d4e77d100579b3327064003a4, 0x1679541cb8789e60ab4a299914ed0156cd112f0032259618180763502ac94d581338bb7ba7317320a543c4da399cc993fd7dbd44c92a8640697cef6dc664870936a09e1588319196ecaee86a91c51760dc7dd37b31a6d75ab4187b7f0201eb850ca6e6396b53eeacbd2a3f41bba0ea118a8b32fba0906ba88d3d8dd1902875385deb73eea3d879296cd5d091e499e8dd61de4a58da45c36bdce6a151139a04a6d90ad84eee2eabb5f66830531dd984ce53a9c2119cf87782aedd56723f33be11f951870c6b3565dffa5254be08943b44eca5202556d7e2e568c604a6e91dbbb25966b62a1b749da048dfc4e66a033d7033143d3554f20b65ecce0a6c6579dfbff7c1976808267f973dbda632471de0e574ec79aa94f6c8cf28ae63e437fab3fd1072ade9266a2c805dab70223f610cb047d2502a131ca53b7e58f1c435b7e390d7c1bf3e390b9eb0ec5a26769c1129cf8e6624c2f9440611a0b324dcbcf88cb3c265005dc4ecb0f052bdb005908aab4352324b16278f27263e71da545f96cdcdff4fa1017020207235943cfd2b1cef3f37125b3834a330ff487e689804cb15fabf0d9539b5eeda8950c93f32ccb6d500bf61173efe3988e999051e85b8336b3d3885f091801e6c557a7a7c308b7d0ee3746ef9292faae7537f03473988f2a501eae685340c1471e24508c717a559467cb614424adc49d0ac571543887d7540ee057452c19768d9f0d8ed8230c0246786449f3ac0017804a19555f7e8b87d7897f7673a001a21baf206b58e6590bad1c5518743196a16d97af2e14f6d0cfb15d4846d95bcb5ee46c47bc379ba094c7778edb538b55b517510456db6d3cf3eb57b9fb6218ef980c1ddd422bdd2c4da043344d67a1c53dadac7c6ac4da691f0fb4161ac37e0f77c4b0fcf87d7d8387e03dd2c51cc6c2e2559b9e5c06a42769046d58ab59c728b82d8b0d00bd2, 0x3c405799e9a63fffca162620eec9eeb121d73a71557c66442df19eaff90d2847b76b71cb1f9891769bab498677a8c4888e52ae24ef2ed62e3633a57e64b66328a3b94b4f71bb0dc91a501498171b301e2a057091e8e0b0813ca35b9627fa6d0f1f49ef1a550254676c9996069b47553c9e7b30e0b21708300c7, 0x1028387408e5bd115ac4a9fd890253a3ed2e3e60a61c588851364d4d297b352f70c59b07013240d32d67d42e912b562d6fa9be389500d2b0aa7957d063310de695c936879e2463e544a18c374fa82dd5d1a048f1f01298a52ef0ecf8b55ab22d1f2a107140d84ec1a8a63db262c400090b634f369f03ca6452adb215ebef9618f24c4240a9fcd6a170da9e988c959866e7e4f5e9dcb425366b723d911bbb2d6c1539e589588fad0579357bd74c5a3166c5edc9f2a3defb3c790df29795fbe7e0d535e2b7b6530024d5115dd8d821f5e29b923be59a82e85e0c8f5cb124239fb8aa3dc7b4942518430186, 0x15be6bce8f2c66043818ed69816f860320f93937c23f528fd44199fefbd617e14524c25df00171ed56d2ca0ae9a76a259ebd89879bf461c324fdb67fc91c2df178f30de67fe58071807452fb7da461c6d267fd7650848c671b2707ecd661bb563aae6ad212bdfe632b4fb5057284795250cd3b8e68b772c33032ffd494c2088784c025b32eb626fe7d8b241792add63cdff8f43e8570ba007808e5c2783c2a924bbf7493311c848db4dd2e8353214e40ba341e3beff1ecde284a4cc36e90662422b088c444f5cf4fc99dfde6c29f4aeeba4763f2863baa293888bc7d92cb1e79cd34d2e3b3d9ebbd9a71d07a642b5a5e376bdea04b99ba2dec5f1402ff0db1e318e3af727a27fdcb31a8bf6516d4f46a1d0f824c437d812a3e248c5ac071a01c33fac6659e107e5378baddc4eebb9aa4d0d96013400207de607f881d49e29f16094356b172944114349134498825baa16fa6de0b46394c2a9fc712b964912ecebe9a60debf33b8a2fb94969ecb60199a913c1cb24125b572936d2954b571e4b7274e276f2f00b21898668069bb661c75c4c773e352386d22b7d19538860e5a67e727c07ca9d2040661c91dfdc81db16557c8b6d482e942ac37760eef9b1f4d5acf742543aeebff88f2153b69bfe329781f8fd8129cc7cff1ab0ed2c864a7c106ae4ac079eaffb061a8653ec8324ee101d8e9f19a0d026c37fd16329db8f1b224d897810ff79ab1b03728ca4e4ed54ce5ae016317540f6b2066f8a80e8883e4c129268d445126076e91a31bd8f0a7f04e79f8cfe122cef002b193fe01fbb0fc34cf73e5e127010e0eaa55777779c3a4e25448ca71300342d7ffb28672b81b6608482c76061b0d42a5bccac5a8462c61e7613c36f1eb4006a74ae6d60f39798b1a883bff1f3afb286afcfb7e3964575bfb3e1cd7830f271aa3ba15b5b83d5b10bae3f614490cf41bb5069d30891c2c706a4180d3d662d139d280a556ed7dc2cb9c8dda5ebe33c6b7d849f760e515ea8d7c43b4139335ac684294e85e8328e22c039e5128c4f5b1f5bdd77e1e7bf778d0d05fe5f367dce41a7cacc5cfcdde2695da5e8f8426fd494fbf6cacf87f9b8da6e92221cdb5711c04324ab2f1126ffded2aab2bbbea10cafc589f5513a25fcedd26d51c22bf3caedd76b1511cc2618302609c975d4fcc68aefd1be96439f52172b1b4fef19cf0e0b50a76ac700f856b8af9a732be720630ca478624ca571ac4cae71c6726cf3a4f0caca0e3d061fd8c7ddf894c15fa6dfe3ded8b5738711f8cbed56b95bc046ccb25a3719d13381952b4782fba4ad2ad8ca6e2e03be0352c38fecdad55bb56b3116281e890c3441d51ea0b26de9cfc1ac158b073f1ead28f2ca65edf64f4500a7d123503f55e67d970e510d09108a8dc75a39b9e89905d55b9d635d4d4385cce335cc0724c64489b80cc37e83c8739d033c8bf56b40ab892f7b4ffe1217948d8d24a107c71a93ce6080e1f2167f1a9d5f247e00626af8e867e073d030b08f9ecd1845dac5c3909bdb8ad62f996e06ed71982ad59038670efa4e867dee671ebbe5ce3dc3106b07b5815e055290cf482ae9a987bb164c033a88f60448c3bdb326ea9382bdb7690c4a285e6e9a190f14cc5278006cbc843368d00cea9a50379afa82913460908507ac6bc1840a0c07f432fc2e56aefcd607e1cf3d23b7f4afa24ad3b0c4c5c4807e3, 0x10422c87188d1dafb63b7a49a44e4dec092c8b765274c13ab0c8341c874843bd402168adc6374c93f254c004f27d799b9c52289e5c2e8394ac68bbb6da8fb4bc3483cfd82e7ad258d123e685cce3d7a48773dace98bb13c6dabc08aee2d83b97cb5f80afedbf5d658da22fae4683be79a7a54bc6965d0f1f8911b3e916ec7079f3c9b497f85c038fe91da715f18cced3104843f74c583ce835f60fe5c10d8c8e7834f5d640a32a7c59cae586899c107a19adf5df96df2e35229c6cbe65373c2b649d947bbc3e4d2521a5a7423aa0320fa2b9903208f50a7466a3aec06067e056a31d2d8b09da4b657615c107b93f8208dc08095214ecbbe58910ddbb5bb74ce642345ddb5afcc499149e25bff624b0a5ff95599713e742b84f981b604b0a86646a37edc15d258aa67f2e37b6b685ec048c2302e5]

def g14_0 : List Nat := [0x112cb13e8de1af2f554c7061e4c131675be008e5cf965a1aa14ae065febc22073d01de929f3a6d3eaea0bd5d4bbb0ef6104dd532819b33d599f62095e66d26fec3d3a215671e51223fc33f9c3aa891fffca41a765c686419d8ff941224fa628e2ae4fd7d137d24188fd562ef70579942dc842863561b44ac0982605e91c068b3bd4d301948cf929375f520870634102d5, 0x252516fa41bb6a85deda9a6ecc497c92086fe586a17274cb07b90009f5f643272e30eb84a082c6d46d00374a8132e485146a14468dce47e40b654810115, 0x65372d55af2075dea94d57fe2dec2bc7633634eacaa13c884afb1360c4dca9da63162c8e1e190fe33966316a5bbf891b628f95aa4930434781ccd40c579638ad7a482ae676d3b468ee10165, 0x258cc59542d41b7943b1c128bd8b0c64f9c2aaf6bff6e341c7339dc204bbcdddc42fc2e096d560570d0b3f28d0177c5c9f899014c18931d77d15963972128293ccd5cef935d7943dc54ba2d2e8f25b47ddf4a36539d53419f7cceaa5282c8290211, 0xc9a0d1dace99e34e9f600b0074f9e1aee10218810c2e3fb5385992f292cc95566c826ebe00d6c2bedcdeb44affdff9f3d9a8a81c86f7e2a4637cd95ff61b52130e09d1eb560c9614314b2932c7701f05191b6cedb80231, 0x735eb04f7abec57234f012a34b2fbea8fb7bd864e5ca9163d835628f615af7aaaa47cc0f2b6f64a5ac432f072d989d5cc9b01331b007071973386657f15ff1d929e7691d59efc5e15681b8d19da914077bf2fd6675a9b081849590f01ec2f009bcadd669ef612c11efff8c371a6fb5e828d902d3, 0x109a5fd350f737b56238d9a871916a8f306d14d1f081dcd6c13cfbdf326e6177d892268f96b37cbe93698fe242c5e1f12123a18fc05b2c3487378f64463dff92b064ce9eb7b68a8b57db74b2f31f6840003c7dce9c5ee35b8147a1801661df773e5129de1617cb2d13ffa8384403335b9f50420c073bf04d7b421496d385e5b46610244, 0x1054a5807971b2e2bacd39b1d1b977c9d099e236568e3dcfc225cb2d1c6510286a8a275b80ef3e44075c5299d07f2e7bfdde40dee5df05c782a56e6ab2da1c60cc765b821cafd6468695b66f60509656a8e29354025415a34f36d89b24d7fa76af1a369c870c29c5cb017a29ff879f8c18b0808221efa8f4ccaab043bbe88601f87384d16ca81f282f8c91c3d2f1f26a50ccb3eeae2bf010244, 0xb22e41df48fc67d7a8c2eed1c25b746358b26f6cc61bb6be0516904124f276d409b511183217f3a68da51ec682be47adc2707e8d001adf14ce3e094f590101a3, 0x8d59f78ad66b25f99f272ba70a1741108082c630c31dc5472349d8ce64f2d0b80160d46c21cf102dee6080067828443de07569d8b59f41d2f66533498d04c22ebf9bba69af7892b8c921b33434511c1aaef9a6f1e676ea4ca0528ce10085df68059c0ae9aa6bb419b6c736f569995802e2, 0x3bf8a807e3710ff6e9e7939bcb1e988993ebca979617b86cba262cba32df0e946ac0c6d5a1e5c1d4b70590b7e57fa373098b59ef9dd92a17b2e7c003dc4eb3cb8a5afd559c417999dd0cfca9478f0b7065fb1a80236bd90e9010212, 0xb66ac3a78aea040c1741b19960931f96d52663bdf63bffa16cca5a9ea9323abe31c8e9eaef1e9adbee8d7908a45e370dfbb43eacfcf67b6e0758031416f1e86f94caa555a2f993c1f6a210165, 0x2b68ed46c592ff8b3af4a55502abbea9c80edee901776a39f09a78b447cbc7c4910d4514cf97ef8f5267c9179e7fdf28714408bb2aa2c681446eac56cdef7a364c22e6f0810173, 0x371567571799564f0eba80bde7ed2f43b21375a2f4bbe04403c47d4279ef4e039ec27899a1dfab60f7ccf480c060ca8782c080d9375dc10136, 0x4da7c919b49fb5f23d67f09aa5edba43c6fe22d883dbb3cacdaba141e9dd593a963d6dab0ce5c65598eda01ebff5a2f5bb94fa86f0ab09f49998380a89e0e767db028ebab3141fc356fedf44cd7596aa1958297555101d4, 0xa90726b36aa64113771abca37f6e9dd7b41932c5c473cd44a037556ff3a7ddac74b82cb2f83c6decc7875b73c6d4a25a076bbe146b1cc4438d3fa9072306c117e859da9d0ae35aec506063950ae4339da49281c9a90c60a804ffe37f6fc4531bb89019928553a73f68fdbd9593bd318127d81b7f5cf2421ec3652b47b94c013b4a217400362, 0xfa85177579802d8e21497533a136fa0db396f909ba0725f3d9c08a730b63cc3043dc168ee4e0cb3c9c887f9f9a40100f6, 0x7704cf85f3c702e666be4e7f3b521101e07075e2df9537ca3d72ad6d52458bfe5a26a3558e6991881a922da1abfebe15d216fd50e0b5523ea0151, 0x14cca3aa8cdee323bebc02331b3e084b2cffdab08b9b855b60186591fa80fe2f4faf0171d63bb8a7930a4b8fdec9eff28fa32de80222b948ed10162, 0xa79f7e02c6317d69b7ec102b7864aec1901f39e8aa0e41716ce79805fcfb40663885bbb36de1bad3775b3931ded5e271ab84db3b6c6c7fe69b8af28e137336936c65b87a00175, 0x474925915fff001c0001, 0xc4c54915fff001c0001, 0x3dcb818a8e8be6e15b6ff6ee48eda10a5ee04e4f4bf09dae290a38484dd2d469613e09a7f61517ef60e5776cdfb1f1b957dd1c33ebc9e1a0ee6b9b998703e143638b1b62c6317bc80a8cf32a765b90e04b56cbea7f14c7d55bf1a6dc2502ea63a85e436d13f78a77d8705f3f001f4, 0xcb74c3b21525556675391d15d27efbf609a2aa3caf035ec36ab63e0f515dfc31700f01084bf515f36058d49b07bf6940f5112198c636e6a7415c889490e230f38f62364aa1e3d432c5a57f07ff02c90152, 0x3a036f5514fcb0dff1f2da61a119eb047d3d67c741cf07f66af14656c64402541a4f0ecd9566caaa8f219171e00aecbc0af773adeef22ec0f23aeb07d03e8b1cc7fb1a9e6fcc62bc4e66768db14f641e9010d85cab749255fcb7fb0802510a99f1c0c58981c1cad0684e3d39a3164510262, 0x29baf86f3f1c79d4eb4faf5991252e3d224869c620fbdeaed7035b1cd1cda2d7e5f2181455ed0a84a62eec3787499df206858ed0d690ee6793f08bb7a985c3b0b3f43243dc3a2157cd5ca9aca886691f13fce97743bb74661b06a407d7d164a8039c4153442120933c2b9212281b70dc0ce3329171270946b474e9b9bf9b13fdae61adbc556d4c8a969425a434e2a07ee033ee112dbc84f1db6653ee915b1410314, 0x26bf7eb3c18873c6a1771a9811ff2f539778624669742d52663e4f0efb7491e187a709cb27bf7a8d90114793494e934bdc13ec16574359f821f24a7d1e9ff2f2703871507bf77dd18ec948c78fd7c09307d3307752062f64d756e5c2f892104ed8a00214, 0x72fbc6c4dfe023fb09230f7c41a0249e1e857a66aff58ac82cd5c30d15c13d4fadbad4cec0b835f0d5792c102fa126328312bab7872c764c05fc272758acf5577ad67e5f5ee33464a3ecb03fb47fa893db5e508e50f0507710dd1953d58389b157dcdc832d9e59bf65cf03f1a9e820b7a1f96130cd8b8f35f6b06588e4ddea08ffc29b6995ee4ab539f1e178f23252f11bb3bcc86bca371767fd7ebf4964807d031c7cb6a41de0f2e830a93c2fed0adff23b345acae00d30dae580c8ac3b8e6d43c899806b7a62eec8c83f1a8d2ef5efd359f5d4c7e3388ac3d57bfbd91677f0515eacae7943f0d51f346f3d9104e3, 0x1b14f181a8019eba7cda1028033df31f70f284720164891aaff4a5c12b849aa44e673be3901521ebfb5e148db5e636199668481ee6d80a779ca6da20191, 0x5c7501d91b1f7f949655cf6198654848e13b6b8a00325bc323d0811dfc29327cab95035e4d95d7af7a7b0da78a9e3ea6262f02483faa8027e495c10181, 0x201a15faa22e27322ed789ef44ea2182398fde1e0f0a893bf5050340d48aba796a7abee75811bcde7b33e27187d7810123, 0x137c7b6e2248cfd303d847d96201157056d81511f004b8b9097901ad34bdb14c7f17657afa894179215fab31fc754d0a9d7dc10151, 0x80b1fe1dd7de8dee37a224f3fd255a6a916260fed94ceec8a3071975a0d8d347e93e3a39a3cd19d7cb0fc223a2f8ffa050ae6ab6e73986390b5b22c7d4fd4d2c79d915dc1e8116d06805ee39d37101a4, 0x30111536a04613e7935a8ec0f56037a287ab06da27f42849b46b84bae6fdb7ecc2d447e525d012dd301bf1461e2396b7ab1953c7f83fad881bc554aef3448feb6aa77d358cbb25db50d3c289c0f6ece15c5da429c637805bcae0a16e786e429073ab292b7754ed7a84e87a6f8005ea58da8cb7b05ee0061e3b3eb902a3, 0x2236af6759c329a2b5d6cfe535fe3f456c9a913520324bab4a344c02e6befcc560120e8476dc071ecae81a12c239afb7b57bf57cab3a7722b235ac4195735bb4c9f916db99354935f5cd50edd1aa4bda919b432c496cc5385f1e3734cbaa882f0f8725f94041b286e30b5a30ee18e381d652826555c10181637597d101f4, 0x1fe33284db62e1ced8d17c41437bcec6e739046aacde91f39979248083e478d7149a6dfc4c00985db91d0638bd5600109224bc8be0a18f1706bbfa3fc574a186bcec55fc071b5c009b08473ac2a4388cca8e2116ad6410591b7922c3d9cdd536362b27b253d197c24e0600a038b44e2b482c5d04580032e3f073fe2e200f19a7cee6fc68fa70a2e2643883e698720f9052efc9d30f5a22f3ae19941ebd20e5c409ac4396500236b91082ea652d0b786d400433, 0x127276915fff001c0001, 0x694ffb5e1fb2c0868139056a668711d69aed7b2342c9463164cf261c6f5cd42833b011603b4e8e3c97f23072dd6f72966efd87625f556a41d63c2cdf5ee98e34f3163b59fa470feacb269d28695101e1, 0x308812824a8dd5a1f4e59b2dc41d684cdcd581bd0dcbf2432bac8d85bc3948e900c2, 0x138427258a1b194c66d4a73245781541c7126390ae70116175267bfd98d914952376103f373ef30b7304a0574aac1da6ded913d887ea826f50802a861b6ac44d7419120e54b348f1b305befaa96827a0318ed31b7e0d678a0847c5663ac978845ef45d32067b96945130fe502ee542bc4142749de1f63ca6b6950aae47ec30db07f46cc7167d2935be47fd82a8590a050b498b0016c88d9017c826a3547ab72e7fd7d2ea35671dffdb778aa43eb5a58b1e1edce80091880d230af79bc20285, 0x3f8e5daf7ec4d19bed6e86e0f30facedc565979b1516e9dd8af57e710a325a70be32755cd646c3a29b5bec865f709bb929fdff0750b77b859c61cbd2f3f729bb839a79249232ef45fe1a48dbd2e243a3eb2bd46cee51885f161938aad7778d3d3a7f0cd2dd94140b83c1929e1263987ee3e51b6c5b27e8a376cfe12f216b584dcf52fe1d3cb85c000305, 0x13ee71123edef908a19130654f1950fbf6ed0e546a762615fc930225132dea95e30ec0f00b5, 0xfffd14245480764d724914fa1477393abf195348dfbbd9ef76734ffda603235895986ce25c94ac8500c7, 0x3100d1b08bd6a14de0a0e8a5de19b3512164678d9217c9d314b55eba2ac910c6b71cc8bd29100a4, 0x8c2dde2f24e34501f981b5540789c8735bde704049d8c5f315b92660094, 0x4bf727c8247d8efcd093674e2a135759ab694c9eb112850e49b0aac6b434f7860ead0d0690ec4e635ccd215bfb78804a3712c65048b6ec6cdd320da3ab59715025972b75a8d0c11e44a0b4c7535d9a1b59a51ae2474eda883b078186dc650b8e4f567dfbade804ed22acd164fb27eed625c35ccebf47bf5c5a6101f4, 0x3d91c981c5c2d6492a9bbb15bbb92df660d16fe40864fc56e745e58eff55898cbe0a6401939968399f218fbc05dd934246f139df5139c619151598923ce964f85176d7764e18fc59210175, 0x13e7cf7c4c0c2a2e15e96c4927a07df99c64c26b4120b9bf683cae3be4acd50100c3, 0x2782221af4e0419904aa60482edc1be0077e10cd541a2c1f3026c5dceaff51c99664da6a5376ba346062eace60a679466bf1761d5c9410106, 0x1c2c6c2b98d07f2154b86acad1836b7022a4366e17cb1e7ca17b71274bb07f814cfa2936f92385ebe87c053c8d7efb4492aa904be2c667817a510e83420106, 0x55a2fefcb2aca3b7bb9fa3272f4021b59b5ff48d5552f201e672cbdeb548a573c15fb2d40c3da815ee5e4ef35db860fedeb60fe2f45d0e77e35c34f0109452f951e963bfd795b349d87736ad5f46646223ec53aa091275437963f05ad2ca24dc8ce4a8952e6d3e5b49da127b621e0408c4b321f102d1, 0x9e9ef6e240c6c7d7389d6563de1ee0bed9dd7bf6152155e22362ca7917776b65d6af989db3d3c5dfed9138b6e4fd5aaf547bd5e00d083ecbca904b2ceb0408238b912a68ab5f59c3f8173020185, 0x1c7d22725a325f6a678cc8c646decd523cf00f96f4b51612095082d9c0c04b4102c2f69ff4b8318570924300d6, 0xca81c2687cfa7aab3cbaaab91bd03b9204ec9fa3910148e2426c71fedf2818e0151acfbafd81799ac1abac815e2cfc9e76def61d63e21ab42b9f3c2054fba94e28e1b3898d3258fc28a2dbaa4190d6de3a254c7db7c0ea8d70c5df7bfafc8ba8b83eb4101e5, 0x656727ac61965450d24275b930c85983194f41c211ce96182c8b1f5af3839e98df600b3, 0x2ae0b83204b8436def8e60b68248e7b89e5c44c73ce1f91202b0dfe0dd02af956ca73ae32fd2800e3]

def g15_0 : List Nat := [0x1b4a6b9ca14c0681116f4ea8aea4d4bf66362b1d64baea33f855a844a6260a4373a0da52b6601b1691e715019253dc8099a42a61f0d4b8248215cacb39b14aa2d7a67610145, 0xf83aae725ac747c612ec8e8e96275a99af6d51fc42376b4198ddf602057ad2e52562ff9296d0896979757c83650d60ae6ab1be44fa350faf820ac7cefdc3085618941c0d51be2f22bd4abed92f90bc9e41d33d8436f17d92b928dbc31d21f16f2d7e4ba8fa91afd06d7e25c33683bf62f28a440f64fa57a068bf57e7b2cd8066e3eae584abc1b3e7cb2682c8a93ff6f88adac405770d57f1ced3f8e43c138aa6172e1b21a1ea750fb0814ab7052b1225d7fa4210413, 0x6ab9f2b45e132f64bb567b72822d4b4de32b9904716d11274e0f1e2100b1]

def g16_0 : List Nat := [0x99e5e1b01fd308d6b3788d682bcbe8c43151c644fa0cf50aaa308cf910f8b5dc8383c3ac306551956998280b3e1726e76238d194d582ea4f935b051b3eaa7d35f5075ca901c7b98c78782f16a7eb0a735fb631a80bf7023d4c5bce8f77d6d35c3adf0168957fbbdf86e94600bf7977860f94eff27bdf928e2b7405db29398e478f850974f010382]

theorem s1_0 (a c : ℕ) (h : exts TR0 Tb_0 1 L2_0 L1_0 c1_0 a c = true) : Rng (Done TR0 Tb_0 1 L2_0) L1_0 a (a + c) := exts_done h
theorem s2_0 (a c : ℕ) (h : exts TR0 Tb_0 2 L3_0 L2_0 c2_0 a c = true) : Rng (Done TR0 Tb_0 2 L3_0) L2_0 a (a + c) := exts_done h
theorem s3_0 (a c : ℕ) (h : exts TR0 Tb_0 3 L4_0 L3_0 c3_0 a c = true) : Rng (Done TR0 Tb_0 3 L4_0) L3_0 a (a + c) := exts_done h
theorem s4_0 (a c : ℕ) (h : exts TR0 Tb_0 4 L5_0 L4_0 c4_0 a c = true) : Rng (Done TR0 Tb_0 4 L5_0) L4_0 a (a + c) := exts_done h
theorem s5_0 (a c : ℕ) (h : exts TR0 Tb_0 5 L6_0 L5_0 c5_0 a c = true) : Rng (Done TR0 Tb_0 5 L6_0) L5_0 a (a + c) := exts_done h
theorem s6_0 (a c : ℕ) (h : exts TR0 Tb_0 6 L7_0 L6_0 c6_0 a c = true) : Rng (Done TR0 Tb_0 6 L7_0) L6_0 a (a + c) := exts_done h
theorem s7_0 (a c : ℕ) (h : exts TR0 Tb_0 7 L8_0 L7_0 c7_0 a c = true) : Rng (Done TR0 Tb_0 7 L8_0) L7_0 a (a + c) := exts_done h
theorem s8_0 (a c : ℕ) (h : exts TR0 Tb_0 8 L9_0 L8_0 c8_0 a c = true) : Rng (Done TR0 Tb_0 8 L9_0) L8_0 a (a + c) := exts_done h
theorem s9_0 (a c : ℕ) (h : exts TR0 Tb_0 9 L10_0 L9_0 c9_0 a c = true) : Rng (Done TR0 Tb_0 9 L10_0) L9_0 a (a + c) := exts_done h
theorem s10_0 (a c : ℕ) (h : exts TR0 Tb_0 10 L11_0 L10_0 c10_0 a c = true) : Rng (Done TR0 Tb_0 10 L11_0) L10_0 a (a + c) := exts_done h
theorem s11_0 (a c : ℕ) (h : exts TR0 Tb_0 11 L12_0 L11_0 c11_0 a c = true) : Rng (Done TR0 Tb_0 11 L12_0) L11_0 a (a + c) := exts_done h
theorem s12_0 (a c : ℕ) (h : exts TR0 Tb_0 12 L13_0 L12_0 c12_0 a c = true) : Rng (Done TR0 Tb_0 12 L13_0) L12_0 a (a + c) := exts_done h
theorem s13_0 (a c : ℕ) (h : exts TR0 Tb_0 13 L14_0 L13_0 c13_0 a c = true) : Rng (Done TR0 Tb_0 13 L14_0) L13_0 a (a + c) := exts_done h
theorem s14_0 (a c : ℕ) (h : exts TR0 Tb_0 14 L15_0 L14_0 c14_0 a c = true) : Rng (Done TR0 Tb_0 14 L15_0) L14_0 a (a + c) := exts_done h
theorem s15_0 (a c : ℕ) (h : exts TR0 Tb_0 15 L16_0 L15_0 c15_0 a c = true) : Rng (Done TR0 Tb_0 15 L16_0) L15_0 a (a + c) := exts_done h
theorem s16_0 (a c : ℕ) (h : exts TR0 Tb_0 16 L17_0 L16_0 c16_0 a c = true) : Rng (Done TR0 Tb_0 16 L17_0) L16_0 a (a + c) := exts_done h
theorem t13_0 (a c : ℕ) (h : segR TR0 Tb_0 13 5 L13_0 g13_0 a c = true) : Rng (NoCfg TR0 13 5) L13_0 a (a + c) := segR_sound symTR_TR0 (by norm_num) (by norm_num) h
theorem t14_0 (a c : ℕ) (h : segR TR0 Tb_0 14 4 L14_0 g14_0 a c = true) : Rng (NoCfg TR0 14 4) L14_0 a (a + c) := segR_sound symTR_TR0 (by norm_num) (by norm_num) h
theorem t15_0 (a c : ℕ) (h : segR TR0 Tb_0 15 3 L15_0 g15_0 a c = true) : Rng (NoCfg TR0 15 3) L15_0 a (a + c) := segR_sound symTR_TR0 (by norm_num) (by norm_num) h
theorem t16_0 (a c : ℕ) (h : segR TR0 Tb_0 16 2 L16_0 g16_0 a c = true) : Rng (NoCfg TR0 16 2) L16_0 a (a + c) := segR_sound symTR_TR0 (by norm_num) (by norm_num) h
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked_h2 :
    Cov TR0 13 L13_0 ∧
    (Cov TR0 13 L13_0 → Cov TR0 14 L14_0) ∧
    (Cov TR0 14 L14_0 → Cov TR0 15 L15_0) ∧
    (Cov TR0 15 L15_0 → Cov TR0 16 L16_0) ∧
    (Cov TR0 16 L16_0 → Cov TR0 17 L17_0) ∧
    (∀ M ∈ L13_0, NoCfg TR0 13 5 M) ∧
    (∀ M ∈ L14_0, NoCfg TR0 14 4 M) ∧
    (∀ M ∈ L15_0, NoCfg TR0 15 3 M) ∧
    (∀ M ∈ L16_0, NoCfg TR0 16 2 M) :=
  ⟨(cov_step symTR_TR0 (by norm_num) (by decide +kernel : L12_0.length = 85) ((s12_0 0 20 (by decide +kernel)).trans
    ((s12_0 20 20 (by decide +kernel)).trans
    ((s12_0 40 20 (by decide +kernel)).trans
    ((s12_0 60 20 (by decide +kernel)).trans
    (s12_0 80 5 (by decide +kernel))))))
    (cov_step symTR_TR0 (by norm_num) (by decide +kernel : L11_0.length = 46) ((s11_0 0 20 (by decide +kernel)).trans
    ((s11_0 20 20 (by decide +kernel)).trans
    (s11_0 40 6 (by decide +kernel))))
    (cov_step symTR_TR0 (by norm_num) (by decide +kernel : L10_0.length = 25) (s10_0 0 25 (by decide +kernel))
    (cov_step symTR_TR0 (by norm_num) (by decide +kernel : L9_0.length = 14) (s9_0 0 14 (by decide +kernel))
    (cov_step symTR_TR0 (by norm_num) (by decide +kernel : L8_0.length = 9) (s8_0 0 9 (by decide +kernel))
    (cov_step symTR_TR0 (by norm_num) (by decide +kernel : L7_0.length = 6) (s7_0 0 6 (by decide +kernel))
    (cov_step symTR_TR0 (by norm_num) (by decide +kernel : L6_0.length = 4) (s6_0 0 4 (by decide +kernel))
    (cov_step symTR_TR0 (by norm_num) (by decide +kernel : L5_0.length = 3) (s5_0 0 3 (by decide +kernel))
    (cov_step symTR_TR0 (by norm_num) (by decide +kernel : L4_0.length = 2) (s4_0 0 2 (by decide +kernel))
    (cov_step symTR_TR0 (by norm_num) (by decide +kernel : L3_0.length = 1) (s3_0 0 1 (by decide +kernel))
    (cov_step symTR_TR0 (by norm_num) (by decide +kernel : L2_0.length = 1) (s2_0 0 1 (by decide +kernel))
    (cov_step symTR_TR0 (by norm_num) (by decide +kernel : L1_0.length = 1) (s1_0 0 1 (by decide +kernel))
    (cov_one))))))))))))),
  fun h => cov_step symTR_TR0 (by norm_num) (by decide +kernel : L13_0.length = 110) ((s13_0 0 20 (by decide +kernel)).trans
    ((s13_0 20 20 (by decide +kernel)).trans
    ((s13_0 40 20 (by decide +kernel)).trans
    ((s13_0 60 20 (by decide +kernel)).trans
    ((s13_0 80 20 (by decide +kernel)).trans
    (s13_0 100 10 (by decide +kernel))))))) h,
  fun h => cov_step symTR_TR0 (by norm_num) (by decide +kernel : L14_0.length = 56) ((s14_0 0 30 (by decide +kernel)).trans
    (s14_0 30 26 (by decide +kernel))) h,
  fun h => cov_step symTR_TR0 (by norm_num) (by decide +kernel : L15_0.length = 3) (s15_0 0 3 (by decide +kernel)) h,
  fun h => cov_step symTR_TR0 (by norm_num) (by decide +kernel : L16_0.length = 1) (s16_0 0 1 (by decide +kernel)) h,
  Rng.mem ((t13_0 0 10 (by decide +kernel)).trans
    ((t13_0 10 10 (by decide +kernel)).trans
    ((t13_0 20 10 (by decide +kernel)).trans
    ((t13_0 30 10 (by decide +kernel)).trans
    ((t13_0 40 10 (by decide +kernel)).trans
    ((t13_0 50 9 (by decide +kernel)).trans
    ((t13_0 59 1 (by decide +kernel)).trans
    ((t13_0 60 10 (by decide +kernel)).trans
    ((t13_0 70 10 (by decide +kernel)).trans
    ((t13_0 80 10 (by decide +kernel)).trans
    ((t13_0 90 10 (by decide +kernel)).trans
    ((t13_0 100 8 (by decide +kernel)).trans
    (t13_0 108 2 (by decide +kernel)))))))))))))) (by decide +kernel),
  Rng.mem ((t14_0 0 10 (by decide +kernel)).trans
    ((t14_0 10 10 (by decide +kernel)).trans
    ((t14_0 20 10 (by decide +kernel)).trans
    ((t14_0 30 10 (by decide +kernel)).trans
    ((t14_0 40 10 (by decide +kernel)).trans
    (t14_0 50 6 (by decide +kernel))))))) (by decide +kernel),
  Rng.mem (t15_0 0 3 (by decide +kernel)) (by decide +kernel),
  Rng.mem (t16_0 0 1 (by decide +kernel)) (by decide +kernel)⟩

end OpenTarget

open OpenTarget in
theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H2_R1.H2 := by
  intro C hmax ha h5
  by_contra ho
  have hC := hmax.prop
  have hm := mtf_common_nbr hmax
  have h7 := deg_le_seven hC ha
  obtain ⟨v, -, hv⟩ := Finset.exists_min_image Finset.univ (fun v => C.degree v) ⟨0, Finset.mem_univ _⟩
  replace hv : ∀ w, C.degree v ≤ C.degree w := fun w => hv w (Finset.mem_univ _)
  obtain ⟨u, S, hS, hu⟩ := h5
  have hu5 : C.degree u ≤ 5 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact (Finset.card_le_card fun w hw => hu w ((SimpleGraph.mem_neighborFinset C u w).mp hw)).trans hS
  have hv5 : C.degree v ≤ 5 := le_trans (hv u) hu5
  have hc := nonN_card C v
  obtain ⟨c13, c14, c15, c16, c17, g13, g14, g15, g16⟩ := checked_h2
  replace c14 := c14 c13; replace c15 := c15 c14; replace c16 := c16 c15; replace c17 := c17 c16
  by_cases hd : C.degree v ≤ 1
  · obtain ⟨W, hW, hWc⟩ := Finset.exists_subset_card_eq (show 17 ≤ (nonN C v).card by omega)
    obtain ⟨M, hM, -⟩ := goal_of tr0_spec hC ha ho c17 hW hWc
    rw [List.eq_nil_of_length_eq_zero (show L17_0.length = 0 by rw [L17_0, nfN_eq]; rfl)] at hM
    simp at hM
  obtain h | h | h | h : C.degree v = 5 ∨ C.degree v = 4 ∨ C.degree v = 3 ∨ C.degree v = 2 := by omega
  · obtain ⟨M, hM, f, hf⟩ := fit_of (show (nonN C v).card = 13 by omega) (goal_of tr0_spec hC ha ho c13 subset_rfl (by omega))
    exact ho (occ_of_noCfg tr0_spec hC hm h7 ha hv h (g13 M hM) hf)
  · obtain ⟨M, hM, f, hf⟩ := fit_of (show (nonN C v).card = 14 by omega) (goal_of tr0_spec hC ha ho c14 subset_rfl (by omega))
    exact ho (occ_of_noCfg tr0_spec hC hm h7 ha hv h (g14 M hM) hf)
  · obtain ⟨M, hM, f, hf⟩ := fit_of (show (nonN C v).card = 15 by omega) (goal_of tr0_spec hC ha ho c15 subset_rfl (by omega))
    exact ho (occ_of_noCfg tr0_spec hC hm h7 ha hv h (g15 M hM) hf)
  · obtain ⟨M, hM, f, hf⟩ := fit_of (show (nonN C v).card = 16 by omega) (goal_of tr0_spec hC ha ho c16 subset_rfl (by omega))
    exact ho (occ_of_noCfg tr0_spec hC hm h7 ha hv h (g16 M hM) hf)
