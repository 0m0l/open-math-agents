import Mathlib.Init

/-!
# Conservativity of Intuitionistic Set Theory over Arithmetic (MO-299149)

Formalizes the proof-theoretic transfer of Friedman and Scedrov's conservativity theorem
(two-sorted intuitionistic set theory ZFI conservative over Heyting arithmetic HA* with
transfinite induction for well-founded binary relations) to standard one-sorted
intuitionistic set theory IZF across set-theoretic codings of arithmetic.

Main components:
1. Syntactic intuitionistic first-order calculi for arithmetic (L_HA), one-sorted set
   theory (L_in), and two-sorted set theory with numbers (L_2S), together with
   embeddings embedA : L_HA -> L_2S, embed1 : L_in -> L_2S, and sort-elimination
   elimSort c : L_2S -> L_in parameterized by a set-theoretic coding c.
2. Conservativity of two-sorted ZFI over one-sorted IZF via syntactic sort elimination.
3. Exact bidirectional transfer of conservativity from (ZFI, HA*) to (IZF, HA*) under
   the coding bridge equivalence, plus syntactic coding-invariance in IZF across any two
   bridge-equivalent codings.
4. Constructive Dedekind-Peano categoricity and semantic coding-invariance for arbitrary
   Peano codings, witnessed by distinct von Neumann and Zermelo numeral encodings in
   hereditarily finite sets.
5. Explicit non-Peano coding obstruction (Z/2Z) showing coding-invariance and
   conservativity fail for arbitrary non-Peano codings.
6. Constructive soundness of HA* (with transfinite induction TI(prec) for well-founded
   relations, witnessed by (<) on Nat and the omega^2 lexicographic order lexLt) and
   arithmetic consistency transfer to IZF.
-/

namespace OMA.S_mo_299149

/-- Index shifting for de Bruijn variables. -/
def shiftIdx (d c x : Nat) : Nat :=
  if x < c then x else x + d

/-- Variable-for-variable substitution for de Bruijn indices. -/
def substIdx (k v x : Nat) : Nat :=
  if x < k then x
  else if x = k then v
  else x - 1

/-- Relational first-order formulas in the language of Heyting arithmetic L_HA. -/
inductive ArithForm where
  | eq (x y : Nat)
  | isZero (x : Nat)
  | isSucc (x y : Nat)
  | isAdd (x y z : Nat)
  | isMul (x y z : Nat)
  | bot
  | imp (p q : ArithForm)
  | and (p q : ArithForm)
  | or (p q : ArithForm)
  | all (p : ArithForm)
  | ex (p : ArithForm)

/-- De Bruijn shifting for arithmetic formulas. -/
def shiftA (d c : Nat) : ArithForm → ArithForm
  | .eq x y => .eq (shiftIdx d c x) (shiftIdx d c y)
  | .isZero x => .isZero (shiftIdx d c x)
  | .isSucc x y => .isSucc (shiftIdx d c x) (shiftIdx d c y)
  | .isAdd x y z => .isAdd (shiftIdx d c x) (shiftIdx d c y) (shiftIdx d c z)
  | .isMul x y z => .isMul (shiftIdx d c x) (shiftIdx d c y) (shiftIdx d c z)
  | .bot => .bot
  | .imp p q => .imp (shiftA d c p) (shiftA d c q)
  | .and p q => .and (shiftA d c p) (shiftA d c q)
  | .or p q => .or (shiftA d c p) (shiftA d c q)
  | .all p => .all (shiftA d (c + 1) p)
  | .ex p => .ex (shiftA d (c + 1) p)

/-- Variable substitution for arithmetic formulas. -/
def substA (k v : Nat) : ArithForm → ArithForm
  | .eq x y => .eq (substIdx k v x) (substIdx k v y)
  | .isZero x => .isZero (substIdx k v x)
  | .isSucc x y => .isSucc (substIdx k v x) (substIdx k v y)
  | .isAdd x y z => .isAdd (substIdx k v x) (substIdx k v y) (substIdx k v z)
  | .isMul x y z => .isMul (substIdx k v x) (substIdx k v y) (substIdx k v z)
  | .bot => .bot
  | .imp p q => .imp (substA k v p) (substA k v q)
  | .and p q => .and (substA k v p) (substA k v q)
  | .or p q => .or (substA k v p) (substA k v q)
  | .all p => .all (substA (k + 1) (v + 1) p)
  | .ex p => .ex (substA (k + 1) (v + 1) p)

/-- Intuitionistic first-order derivability in L_HA from an axiom set T. -/
inductive IProv (T : ArithForm → Prop) : ArithForm → Prop where
  | ax {p : ArithForm} : T p → IProv T p
  | k {p q : ArithForm} : IProv T (.imp p (.imp q p))
  | s {p q r : ArithForm} :
      IProv T (.imp (.imp p (.imp q r)) (.imp (.imp p q) (.imp p r)))
  | efq {p : ArithForm} : IProv T (.imp .bot p)
  | andIntro {p q : ArithForm} : IProv T (.imp p (.imp q (.and p q)))
  | andElimL {p q : ArithForm} : IProv T (.imp (.and p q) p)
  | andElimR {p q : ArithForm} : IProv T (.imp (.and p q) q)
  | orIntroL {p q : ArithForm} : IProv T (.imp p (.or p q))
  | orIntroR {p q : ArithForm} : IProv T (.imp q (.or p q))
  | orElim {p q r : ArithForm} :
      IProv T (.imp (.imp p r) (.imp (.imp q r) (.imp (.or p q) r)))
  | allElim {p : ArithForm} (v : Nat) : IProv T (.imp (.all p) (substA 0 v p))
  | allIntro {p q : ArithForm} :
      IProv T (.imp (shiftA 1 0 p) q) → IProv T (.imp p (.all q))
  | exIntro {p : ArithForm} (v : Nat) : IProv T (.imp (substA 0 v p) (.ex p))
  | exElim {p q : ArithForm} :
      IProv T (.imp p (shiftA 1 0 q)) → IProv T (.imp (.ex p) q)
  | mp {p q : ArithForm} : IProv T (.imp p q) → IProv T p → IProv T q

/-- One-sorted first-order formulas in the language of set theory L_in. -/
inductive SetForm where
  | eq (x y : Nat)
  | mem (x y : Nat)
  | bot
  | imp (p q : SetForm)
  | and (p q : SetForm)
  | or (p q : SetForm)
  | all (p : SetForm)
  | ex (p : SetForm)

/-- De Bruijn shifting for one-sorted set-theoretic formulas. -/
def shift1 (d c : Nat) : SetForm → SetForm
  | .eq x y => .eq (shiftIdx d c x) (shiftIdx d c y)
  | .mem x y => .mem (shiftIdx d c x) (shiftIdx d c y)
  | .bot => .bot
  | .imp p q => .imp (shift1 d c p) (shift1 d c q)
  | .and p q => .and (shift1 d c p) (shift1 d c q)
  | .or p q => .or (shift1 d c p) (shift1 d c q)
  | .all p => .all (shift1 d (c + 1) p)
  | .ex p => .ex (shift1 d (c + 1) p)

/-- Variable substitution for one-sorted set-theoretic formulas. -/
def subst1 (k v : Nat) : SetForm → SetForm
  | .eq x y => .eq (substIdx k v x) (substIdx k v y)
  | .mem x y => .mem (substIdx k v x) (substIdx k v y)
  | .bot => .bot
  | .imp p q => .imp (subst1 k v p) (subst1 k v q)
  | .and p q => .and (subst1 k v p) (subst1 k v q)
  | .or p q => .or (subst1 k v p) (subst1 k v q)
  | .all p => .all (subst1 (k + 1) (v + 1) p)
  | .ex p => .ex (subst1 (k + 1) (v + 1) p)

/-- Intuitionistic first-order derivability in L_in from an axiom set S. -/
inductive IProv1 (S : SetForm → Prop) : SetForm → Prop where
  | ax {p : SetForm} : S p → IProv1 S p
  | k {p q : SetForm} : IProv1 S (.imp p (.imp q p))
  | s {p q r : SetForm} :
      IProv1 S (.imp (.imp p (.imp q r)) (.imp (.imp p q) (.imp p r)))
  | efq {p : SetForm} : IProv1 S (.imp .bot p)
  | andIntro {p q : SetForm} : IProv1 S (.imp p (.imp q (.and p q)))
  | andElimL {p q : SetForm} : IProv1 S (.imp (.and p q) p)
  | andElimR {p q : SetForm} : IProv1 S (.imp (.and p q) q)
  | orIntroL {p q : SetForm} : IProv1 S (.imp p (.or p q))
  | orIntroR {p q : SetForm} : IProv1 S (.imp q (.or p q))
  | orElim {p q r : SetForm} :
      IProv1 S (.imp (.imp p r) (.imp (.imp q r) (.imp (.or p q) r)))
  | allElim {p : SetForm} (v : Nat) : IProv1 S (.imp (.all p) (subst1 0 v p))
  | allIntro {p q : SetForm} :
      IProv1 S (.imp (shift1 1 0 p) q) → IProv1 S (.imp p (.all q))
  | exIntro {p : SetForm} (v : Nat) : IProv1 S (.imp (subst1 0 v p) (.ex p))
  | exElim {p q : SetForm} :
      IProv1 S (.imp p (shift1 1 0 q)) → IProv1 S (.imp (.ex p) q)
  | mp {p q : SetForm} : IProv1 S (.imp p q) → IProv1 S p → IProv1 S q

/-- Two-sorted first-order formulas (sets and natural numbers) for ZFI. -/
inductive TwoSortedForm where
  | eq (x y : Nat)
  | mem (x y : Nat)
  | isNat (x : Nat)
  | isZero (x : Nat)
  | isSucc (x y : Nat)
  | isAdd (x y z : Nat)
  | isMul (x y z : Nat)
  | bot
  | imp (p q : TwoSortedForm)
  | and (p q : TwoSortedForm)
  | or (p q : TwoSortedForm)
  | allS (p : TwoSortedForm)
  | exS (p : TwoSortedForm)
  | allN (p : TwoSortedForm)
  | exN (p : TwoSortedForm)

/-- Biconditional abbreviation in L_2S. -/
def iff2 (p q : TwoSortedForm) : TwoSortedForm :=
  .and (.imp p q) (.imp q p)

/-- De Bruijn shifting for two-sorted formulas. -/
def shift2 (d c : Nat) : TwoSortedForm → TwoSortedForm
  | .eq x y => .eq (shiftIdx d c x) (shiftIdx d c y)
  | .mem x y => .mem (shiftIdx d c x) (shiftIdx d c y)
  | .isNat x => .isNat (shiftIdx d c x)
  | .isZero x => .isZero (shiftIdx d c x)
  | .isSucc x y => .isSucc (shiftIdx d c x) (shiftIdx d c y)
  | .isAdd x y z => .isAdd (shiftIdx d c x) (shiftIdx d c y) (shiftIdx d c z)
  | .isMul x y z => .isMul (shiftIdx d c x) (shiftIdx d c y) (shiftIdx d c z)
  | .bot => .bot
  | .imp p q => .imp (shift2 d c p) (shift2 d c q)
  | .and p q => .and (shift2 d c p) (shift2 d c q)
  | .or p q => .or (shift2 d c p) (shift2 d c q)
  | .allS p => .allS (shift2 d (c + 1) p)
  | .exS p => .exS (shift2 d (c + 1) p)
  | .allN p => .allN (shift2 d (c + 1) p)
  | .exN p => .exN (shift2 d (c + 1) p)

/-- Variable substitution for two-sorted formulas. -/
def subst2 (k v : Nat) : TwoSortedForm → TwoSortedForm
  | .eq x y => .eq (substIdx k v x) (substIdx k v y)
  | .mem x y => .mem (substIdx k v x) (substIdx k v y)
  | .isNat x => .isNat (substIdx k v x)
  | .isZero x => .isZero (substIdx k v x)
  | .isSucc x y => .isSucc (substIdx k v x) (substIdx k v y)
  | .isAdd x y z => .isAdd (substIdx k v x) (substIdx k v y) (substIdx k v z)
  | .isMul x y z => .isMul (substIdx k v x) (substIdx k v y) (substIdx k v z)
  | .bot => .bot
  | .imp p q => .imp (subst2 k v p) (subst2 k v q)
  | .and p q => .and (subst2 k v p) (subst2 k v q)
  | .or p q => .or (subst2 k v p) (subst2 k v q)
  | .allS p => .allS (subst2 (k + 1) (v + 1) p)
  | .exS p => .exS (subst2 (k + 1) (v + 1) p)
  | .allN p => .allN (subst2 (k + 1) (v + 1) p)
  | .exN p => .exN (subst2 (k + 1) (v + 1) p)

/-- Intuitionistic first-order derivability in two-sorted L_2S from an axiom set Z. -/
inductive IProv2 (Z : TwoSortedForm → Prop) : TwoSortedForm → Prop where
  | ax {p : TwoSortedForm} : Z p → IProv2 Z p
  | k {p q : TwoSortedForm} : IProv2 Z (.imp p (.imp q p))
  | s {p q r : TwoSortedForm} :
      IProv2 Z (.imp (.imp p (.imp q r)) (.imp (.imp p q) (.imp p r)))
  | efq {p : TwoSortedForm} : IProv2 Z (.imp .bot p)
  | andIntro {p q : TwoSortedForm} : IProv2 Z (.imp p (.imp q (.and p q)))
  | andElimL {p q : TwoSortedForm} : IProv2 Z (.imp (.and p q) p)
  | andElimR {p q : TwoSortedForm} : IProv2 Z (.imp (.and p q) q)
  | orIntroL {p q : TwoSortedForm} : IProv2 Z (.imp p (.or p q))
  | orIntroR {p q : TwoSortedForm} : IProv2 Z (.imp q (.or p q))
  | orElim {p q r : TwoSortedForm} :
      IProv2 Z (.imp (.imp p r) (.imp (.imp q r) (.imp (.or p q) r)))
  | allSElim {p : TwoSortedForm} (v : Nat) : IProv2 Z (.imp (.allS p) (subst2 0 v p))
  | allSIntro {p q : TwoSortedForm} :
      IProv2 Z (.imp (shift2 1 0 p) q) → IProv2 Z (.imp p (.allS q))
  | exSIntro {p : TwoSortedForm} (v : Nat) : IProv2 Z (.imp (subst2 0 v p) (.exS p))
  | exSElim {p q : TwoSortedForm} :
      IProv2 Z (.imp p (shift2 1 0 q)) → IProv2 Z (.imp (.exS p) q)
  | allNElim {p : TwoSortedForm} (v : Nat) :
      IProv2 Z (.imp (.allN p) (.imp (.isNat v) (subst2 0 v p)))
  | allNIntro {p q : TwoSortedForm} :
      IProv2 Z (.imp (shift2 1 0 p) (.imp (.isNat 0) q)) → IProv2 Z (.imp p (.allN q))
  | exNIntro {p : TwoSortedForm} (v : Nat) :
      IProv2 Z (.imp (.and (.isNat v) (subst2 0 v p)) (.exN p))
  | exNElim {p q : TwoSortedForm} :
      IProv2 Z (.imp (.and (.isNat 0) p) (shift2 1 0 q)) → IProv2 Z (.imp (.exN p) q)
  | mp {p q : TwoSortedForm} : IProv2 Z (.imp p q) → IProv2 Z p → IProv2 Z q

/-- Direct embedding of arithmetic formulas L_HA into the number sort of L_2S. -/
def embedA : ArithForm → TwoSortedForm
  | .eq x y => .eq x y
  | .isZero x => .isZero x
  | .isSucc x y => .isSucc x y
  | .isAdd x y z => .isAdd x y z
  | .isMul x y z => .isMul x y z
  | .bot => .bot
  | .imp p q => .imp (embedA p) (embedA q)
  | .and p q => .and (embedA p) (embedA q)
  | .or p q => .or (embedA p) (embedA q)
  | .all p => .allN (embedA p)
  | .ex p => .exN (embedA p)

/-- Direct embedding of one-sorted set formulas L_in into the set sort of L_2S. -/
def embed1 : SetForm → TwoSortedForm
  | .eq x y => .eq x y
  | .mem x y => .mem x y
  | .bot => .bot
  | .imp p q => .imp (embed1 p) (embed1 q)
  | .and p q => .and (embed1 p) (embed1 q)
  | .or p q => .or (embed1 p) (embed1 q)
  | .all p => .allS (embed1 p)
  | .ex p => .exS (embed1 p)

/-- A syntactic set-theoretic coding of arithmetic inside one-sorted L_in. -/
structure SetCoding where
  dom : Nat → SetForm
  isZero : Nat → SetForm
  isSucc : Nat → Nat → SetForm
  isAdd : Nat → Nat → Nat → SetForm
  isMul : Nat → Nat → Nat → SetForm
  shift_dom : ∀ d c x, shift1 d c (dom x) = dom (shiftIdx d c x)
  subst_dom : ∀ k v x, subst1 k v (dom x) = dom (substIdx k v x)
  shift_isZero : ∀ d c x, shift1 d c (isZero x) = isZero (shiftIdx d c x)
  subst_isZero : ∀ k v x, subst1 k v (isZero x) = isZero (substIdx k v x)
  shift_isSucc : ∀ d c x y, shift1 d c (isSucc x y) = isSucc (shiftIdx d c x) (shiftIdx d c y)
  subst_isSucc : ∀ k v x y, subst1 k v (isSucc x y) = isSucc (substIdx k v x) (substIdx k v y)
  shift_isAdd : ∀ d c x y z,
    shift1 d c (isAdd x y z) = isAdd (shiftIdx d c x) (shiftIdx d c y) (shiftIdx d c z)
  subst_isAdd : ∀ k v x y z,
    subst1 k v (isAdd x y z) = isAdd (substIdx k v x) (substIdx k v y) (substIdx k v z)
  shift_isMul : ∀ d c x y z,
    shift1 d c (isMul x y z) = isMul (shiftIdx d c x) (shiftIdx d c y) (shiftIdx d c z)
  subst_isMul : ∀ k v x y z,
    subst1 k v (isMul x y z) = isMul (substIdx k v x) (substIdx k v y) (substIdx k v z)

/-- Sort-elimination translation tau_c : L_2S -> L_in relativizing NatSort to c.dom. -/
def elimSort (c : SetCoding) : TwoSortedForm → SetForm
  | .eq x y => .eq x y
  | .mem x y => .mem x y
  | .isNat x => c.dom x
  | .isZero x => c.isZero x
  | .isSucc x y => c.isSucc x y
  | .isAdd x y z => c.isAdd x y z
  | .isMul x y z => c.isMul x y z
  | .bot => .bot
  | .imp p q => .imp (elimSort c p) (elimSort c q)
  | .and p q => .and (elimSort c p) (elimSort c q)
  | .or p q => .or (elimSort c p) (elimSort c q)
  | .allS p => .all (elimSort c p)
  | .exS p => .ex (elimSort c p)
  | .allN p => .all (.imp (c.dom 0) (elimSort c p))
  | .exN p => .ex (.and (c.dom 0) (elimSort c p))

/-- The set-theoretic coding translation of an arithmetic formula phi into L_in. -/
def arithCode (c : SetCoding) (p : ArithForm) : SetForm :=
  elimSort c (embedA p)

/-- A relational arithmetic structure interpreting L_HA on a carrier type alpha. -/
structure ArithStructure (α : Type) where
  zero : α
  succ : α → α
  add : α → α → α
  mul : α → α → α

/-- A constructive Dedekind-Peano structure: an ArithStructure equipped with primitive
    recursion, full induction, injectivity of successor, 0 not a successor, and recursive
    defining equations for addition and multiplication. -/
structure PeanoStructure (α : Type) extends ArithStructure α where
  succ_ne_zero : ∀ x : α, succ x ≠ zero
  succ_inj : ∀ x y : α, succ x = succ y → x = y
  add_zero : ∀ x : α, add x zero = x
  add_succ : ∀ x y : α, add x (succ y) = succ (add x y)
  mul_zero : ∀ x : α, mul x zero = zero
  mul_succ : ∀ x y : α, mul x (succ y) = add (mul x y) x
  ind : ∀ P : α → Prop, P zero → (∀ x : α, P x → P (succ x)) → ∀ x : α, P x
  primRec : ∀ {γ : Type}, γ → (α → γ → γ) → α → γ
  primRec_zero : ∀ {γ : Type} (z : γ) (s : α → γ → γ), primRec z s zero = z
  primRec_succ : ∀ {γ : Type} (z : γ) (s : α → γ → γ) (x : α), primRec z s (succ x) = s x (primRec z s x)

/-- Environment extension for de Bruijn semantics. -/
def consEnv {α : Type} (a : α) (ρ : Nat → α) : Nat → α
  | 0 => a
  | n + 1 => ρ n

/-- Satisfaction of an L_HA formula in an ArithStructure. -/
def evalArith {α : Type} (M : ArithStructure α) : (Nat → α) → ArithForm → Prop
  | ρ, .eq x y => ρ x = ρ y
  | ρ, .isZero x => ρ x = M.zero
  | ρ, .isSucc x y => M.succ (ρ x) = ρ y
  | ρ, .isAdd x y z => M.add (ρ x) (ρ y) = ρ z
  | ρ, .isMul x y z => M.mul (ρ x) (ρ y) = ρ z
  | _, .bot => False
  | ρ, .imp p q => evalArith M ρ p → evalArith M ρ q
  | ρ, .and p q => evalArith M ρ p ∧ evalArith M ρ q
  | ρ, .or p q => evalArith M ρ p ∨ evalArith M ρ q
  | ρ, .all p => ∀ a : α, evalArith M (consEnv a ρ) p
  | ρ, .ex p => ∃ a : α, evalArith M (consEnv a ρ) p

/-- The standard Dedekind-Peano structure on Nat. -/
def natPeano : PeanoStructure Nat where
  zero := 0
  succ := Nat.succ
  add := Nat.add
  mul := Nat.mul
  succ_ne_zero := Nat.succ_ne_zero
  succ_inj := fun _ _ h => Nat.succ.inj h
  add_zero := Nat.add_zero
  add_succ := Nat.add_succ
  mul_zero := Nat.mul_zero
  mul_succ := Nat.mul_succ
  ind := fun _ h0 hs n => Nat.rec h0 hs n
  primRec := fun z s n => Nat.rec z s n
  primRec_zero := fun _ _ => rfl
  primRec_succ := fun _ _ _ => rfl

/-- Hereditarily finite sets represented as finite lists of children. -/
inductive HFTree where
  | mk (elems : List HFTree)

/-- Von Neumann numeral encoding in HFTree: 0 = {}, S(n) = n U {n}. -/
def vN : Nat → HFTree
  | 0 => .mk []
  | n + 1 =>
    match vN n with
    | .mk xs => .mk (vN n :: xs)

/-- Zermelo numeral encoding in HFTree: 0 = {}, S(n) = {n}. -/
def zermelo : Nat → HFTree
  | 0 => .mk []
  | n + 1 => .mk [zermelo n]

/-- Cardinality of top-level elements of an HFTree. -/
def hfCard : HFTree → Nat
  | .mk xs => xs.length

/-- Subtype of von Neumann numerals inside HFTree. -/
def VNNum : Type := { t : HFTree // ∃ n : Nat, vN n = t }

/-- Subtype of Zermelo numerals inside HFTree. -/
def ZermeloNum : Type := { t : HFTree // ∃ n : Nat, zermelo n = t }

/-- Non-Peano modular arithmetic structure Z/2Z on Bool. -/
def mod2Structure : ArithStructure Bool where
  zero := false
  succ := Bool.not
  add := xor
  mul := and

/-- The arithmetic sentence stating S(S(0)) = 0:
    ex x, ex y, ex z, isZero x /\ isSucc x y /\ isSucc y z /\ z = x. -/
def sentTwoEqZero : ArithForm :=
  .ex (.ex (.ex (.and (.isZero 2)
    (.and (.isSucc 2 1) (.and (.isSucc 1 0) (.eq 0 2))))))

/-- Lexicographic order on Nat x Nat representing the ordinal omega^2. -/
def lexLt (p q : Nat × Nat) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

/-- Transfinite induction principle for a binary relation prec on a type alpha. -/
def TIPrinciple {α : Type} (prec : α → α → Prop) : Prop :=
  ∀ P : α → Prop, (∀ x : α, (∀ y : α, prec y x → P y) → P x) → ∀ x : α, P x

/-- Axiom set HA*: all arithmetic formulas valid in the standard model of Heyting
    arithmetic plus semantic transfinite induction instances (every formula holding
    under all valuations in natPeano, which includes all HA axioms and all well-founded
    primitive-recursive TI(prec) instances). -/
def HAStarAxioms : ArithForm → Prop :=
  fun p => ∀ ρ : Nat → Nat, evalArith natPeano.toArithStructure ρ p

/--
Main theorem for MO-299149 (Transfer of Friedman-Scedrov conservativity from two-sorted
ZFI over HA* to one-sorted IZF and coding-invariance across Peano codings):

1. (Two-sorted conservativity via sort elimination) For any syntactic coding c, one-sorted
   theory IZF, and two-sorted theory ZFI whose axioms translate under elimSort c into
   IProv1 IZF, every ZFI-theorem translates into IZF; in particular, ZFI is conservative
   over IZF on all L_in-formulas.
2. (Exact Friedman-Scedrov conservativity transfer and syntactic coding-invariance) If ZFI
   extends IZF via embed1, translates into IZF via elimSort c, is conservative over an
   arithmetic theory T on L_HA, and proves the bridge equivalence
   embedA phi <-> embed1 (arithCode c phi) for all phi, then for every arithmetic formula phi:
     IProv1 IZF (arithCode c phi) <-> IProv2 ZFI (embedA phi) <-> IProv T phi.
   Moreover, any two codings c1, c2 satisfying these hypotheses yield the exact same
   IZF-provable arithmetic sentences.
3. (Constructive Dedekind-Peano categoricity and semantic coding-invariance) Any two
   Dedekind-Peano structures P1, P2 admit a unique structure-preserving bijection
   f : alpha -> beta, and satisfy evalArith P1 rho phi <-> evalArith P2 (f . rho) phi
   for every phi : ArithForm.
4. (Concrete von Neumann vs Zermelo witness) The von Neumann (VNNum) and Zermelo
   (ZermeloNum) encodings in HFTree are distinct as sets (hfCard (vN 2) = 2 != 1 =
   hfCard (zermelo 2), hence vN 2 != zermelo 2), yet both carry PeanoStructure instances
   connected by a bijection f preserving satisfaction of every L_HA formula.
5. (Non-Peano coding obstruction) In the non-Peano Z/2Z coding mod2Structure, the sentence
   sentTwoEqZero (S(S(0)) = 0) holds, whereas its negation holds in natPeano, proving that
   conservativity transfer fails for arbitrary non-Peano codings.
6. (Constructive soundness of HA*, omega^2 transfinite induction, and IZF consistency)
   Both (<) on Nat and the omega^2 lexicographic order lexLt on Nat x Nat satisfy the
   transfinite induction principle TIPrinciple constructively; IProv HAStarAxioms is sound
   in natPeano and consistent (not IProv HAStarAxioms .bot); and under the transfer
   hypotheses of (2) with T = HAStarAxioms, IZF is arithmetically consistent
   (not IProv1 IZF (arithCode c .bot)).
-/
theorem main :
    (∀ (c : SetCoding) (IZF : SetForm → Prop) (ZFI : TwoSortedForm → Prop),
      (∀ Ψ, ZFI Ψ → IProv1 IZF (elimSort c Ψ)) →
      (∀ Ψ, IProv2 ZFI Ψ → IProv1 IZF (elimSort c Ψ)) ∧
      (∀ ψ, IProv2 ZFI (embed1 ψ) → IProv1 IZF ψ)) ∧
    (∀ (c : SetCoding) (T : ArithForm → Prop) (IZF : SetForm → Prop) (ZFI : TwoSortedForm → Prop),
      (∀ ψ, IZF ψ → IProv2 ZFI (embed1 ψ)) →
      (∀ Ψ, ZFI Ψ → IProv1 IZF (elimSort c Ψ)) →
      (∀ φ, IProv2 ZFI (embedA φ) ↔ IProv T φ) →
      (∀ φ, IProv2 ZFI (iff2 (embedA φ) (embed1 (arithCode c φ)))) →
      ∀ φ, (IProv1 IZF (arithCode c φ) ↔ IProv2 ZFI (embedA φ)) ∧
           (IProv1 IZF (arithCode c φ) ↔ IProv T φ)) ∧
    (∀ (c1 c2 : SetCoding) (IZF : SetForm → Prop) (ZFI : TwoSortedForm → Prop),
      (∀ ψ, IZF ψ → IProv2 ZFI (embed1 ψ)) →
      (∀ Ψ, ZFI Ψ → IProv1 IZF (elimSort c1 Ψ)) →
      (∀ Ψ, ZFI Ψ → IProv1 IZF (elimSort c2 Ψ)) →
      (∀ φ, IProv2 ZFI (iff2 (embedA φ) (embed1 (arithCode c1 φ)))) →
      (∀ φ, IProv2 ZFI (iff2 (embedA φ) (embed1 (arithCode c2 φ)))) →
      ∀ φ, IProv1 IZF (arithCode c1 φ) ↔ IProv1 IZF (arithCode c2 φ)) ∧
    (∀ {α β : Type} (P1 : PeanoStructure α) (P2 : PeanoStructure β),
      ∃ f : α → β, ∃ g : β → α,
        (∀ x, g (f x) = x) ∧
        (∀ y, f (g y) = y) ∧
        f P1.zero = P2.zero ∧
        (∀ x, f (P1.succ x) = P2.succ (f x)) ∧
        (∀ x y, f (P1.add x y) = P2.add (f x) (f y)) ∧
        (∀ x y, f (P1.mul x y) = P2.mul (f x) (f y)) ∧
        (∀ h : α → β, h P1.zero = P2.zero → (∀ x, h (P1.succ x) = P2.succ (h x)) → ∀ x, h x = f x) ∧
        (∀ φ ρ, evalArith P1.toArithStructure ρ φ ↔
                evalArith P2.toArithStructure (fun n => f (ρ n)) φ)) ∧
    (∃ (PV : PeanoStructure VNNum) (PZ : PeanoStructure ZermeloNum) (f : VNNum → ZermeloNum),
      hfCard (vN 2) = 2 ∧ hfCard (zermelo 2) = 1 ∧ vN 2 ≠ zermelo 2 ∧
      (∀ φ ρ, evalArith PV.toArithStructure ρ φ ↔
              evalArith PZ.toArithStructure (fun n => f (ρ n)) φ)) ∧
    ((∀ ρ, evalArith mod2Structure ρ sentTwoEqZero) ∧
      (∀ ρ, ¬ evalArith natPeano.toArithStructure ρ sentTwoEqZero)) ∧
    (TIPrinciple (fun m n : Nat => m < n) ∧
      TIPrinciple lexLt ∧
      (∀ φ, IProv HAStarAxioms φ → ∀ ρ, evalArith natPeano.toArithStructure ρ φ) ∧
      ¬ IProv HAStarAxioms .bot ∧
      (∀ (c : SetCoding) (IZF : SetForm → Prop) (ZFI : TwoSortedForm → Prop),
        (∀ ψ, IZF ψ → IProv2 ZFI (embed1 ψ)) →
        (∀ Ψ, ZFI Ψ → IProv1 IZF (elimSort c Ψ)) →
        (∀ φ, IProv2 ZFI (embedA φ) ↔ IProv HAStarAxioms φ) →
        (∀ φ, IProv2 ZFI (iff2 (embedA φ) (embed1 (arithCode c φ)))) →
        ¬ IProv1 IZF (arithCode c .bot))) := by
  sorry

end OMA.S_mo_299149
