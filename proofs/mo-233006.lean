import OMAStatements.S_mo_233006
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

import Mathlib.Data.Matrix.Basis

open OMA.S_mo_233006
namespace DGProof

abbrev cr {R : Type} {z o : R} {a m : R → R → R} {n : R → R}
    (h : IsCommRing R z o a n m) : CommRing R := by
  letI : Add R := ⟨a⟩
  letI : Mul R := ⟨m⟩
  letI : Zero R := ⟨z⟩
  letI : One R := ⟨o⟩
  letI : Neg R := ⟨n⟩
  exact CommRing.ofMinimalAxioms h.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
    h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2

abbrev ar {R A : Type} {o : R} {a m : R → R → R} {z e : A}
    {b p : A → A → A} {n : A → A} {s : R → A → A}
    (h : IsRAlgebra R o a m A z e b n s p) : Ring A := by
  letI : Add A := ⟨b⟩
  letI : Mul A := ⟨p⟩
  letI : Zero A := ⟨z⟩
  letI : One A := ⟨e⟩
  letI : Neg A := ⟨n⟩
  exact Ring.ofMinimalAxioms h.1.1 h.1.2.2.1 h.1.2.2.2.1 h.2.2.1 h.2.2.2.1
    h.2.2.2.2 (fun x => (h.2.1.1 x).1) (fun x y w => (h.2.1.2 w).1 x y)

abbrev ag {R M : Type} {o : R} {a m : R → R → R} {z : M}
    {b : M → M → M} {n : M → M} {s : R → M → M}
    (h : IsRModule R o a m M z b n s) : AddCommGroup M := by
  letI : Add M := ⟨b⟩
  letI : Zero M := ⟨z⟩
  letI : Neg M := ⟨n⟩
  exact {
  add := b
  zero := z
  neg := n
  add_assoc := h.1
  add_comm := h.2.1
  zero_add := h.2.2.1
  add_zero := fun x => (h.2.1 x z).trans (h.2.2.1 x)
  neg_add_cancel := h.2.2.2.1
  nsmul := nsmulRec
  zsmul := zsmulRec }

variable {R A M : Type} [CommRing R] [Ring A] [AddCommGroup M]

abbrev modOf {s : R → M → M}
    (h : IsRModule R 1 Add.add Mul.mul M 0 Add.add Neg.neg s) : Module R M where
  smul := s
  one_smul := h.2.2.2.2.2.2.2
  mul_smul := h.2.2.2.2.2.2.1
  add_smul := h.2.2.2.2.2.1
  smul_add := h.2.2.2.2.1
  zero_smul x := by
    have e := h.2.2.2.2.2.1 0 0 x
    change s ((0 : R) + 0) x = s 0 x + s 0 x at e
    rw [zero_add] at e
    exact (add_left_cancel (show s 0 x + s 0 x = s 0 x + 0 by rw [← e, add_zero]))
  smul_zero r := by
    have e := h.2.2.2.2.1 r 0 0
    change s r (0 + 0) = s r 0 + s r 0 at e
    rw [zero_add] at e
    exact (add_left_cancel (show s r 0 + s r 0 = s r 0 + 0 by rw [← e, add_zero]))


abbrev RM (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] :=
  IsRModule R 1 (· + ·) (· * ·) M 0 (· + ·) Neg.neg (· • ·)
abbrev RA (R A : Type) [CommRing R] [Ring A] [Module R A] :=
  IsRAlgebra R 1 (· + ·) (· * ·) A 0 1 (· + ·) Neg.neg (· • ·) (· * ·)
abbrev Lin (R : Type) [CommRing R] {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Module R X] [Module R Y] (f : X → Y) :=
  IsRLinear (· + ·) ((· • ·) : R → X → X) (· + ·) (· • ·) f
abbrev Bil (R : Type) [CommRing R] {X Y Z : Type}
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module R X] [Module R Y] [Module R Z] (f : X → Y → Z) :=
  IsRBilinear (· + ·) ((· • ·) : R → X → X) (· + ·) (· • ·) (· + ·) (· • ·) f

theorem rm (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : RM R M :=
  ⟨add_assoc, add_comm, zero_add, neg_add_cancel, smul_add, add_smul, mul_smul, one_smul R⟩

variable [Module R A] [Module R M]

abbrev DG (R : Type) [CommRing R] [Module R A] (p : A → A → A)
    (d : A → A) (H : Int → A → Prop) (E O : A → A) :=
  IsDGAlgebra R 1 (· + ·) Neg.neg (· * ·) A 0 1 (· + ·) Neg.neg (· • ·) p d H E O

def op (E O : A → A) (x y : A) :=
  E y * E x + O y * E x + (E y * O x + -(O y * O x))

theorem linNeg {f : A → A} (h : Lin R f) (x : A) : f (-x) = -f x := by
  simpa using h.2 (-1 : R) x

theorem linZero {f : A → A} (h : Lin R f) : f 0 = 0 := by
  simpa using h.2 (0 : R) 0

set_option maxHeartbeats 2000000 in
theorem opposite {d : A → A} {H : Int → A → Prop} {E O : A → A}
    (h : DG R (· * ·) d H E O) :
    DG R (op E O) d H E O ∧
    (∀ x y, dgOpMul (· + ·) Neg.neg (op E O) E O x y = x * y) ∧
    (∀ m n x y, H m x → H n y →
      op E O x y = koszulSign (1 : R) Neg.neg m n • (y * x)) ∧
    (∀ q p b a x, H q b → H p a →
      op E O b (a * x) = koszulSign (1 : R) Neg.neg q p • (a * op E O b x)) := by
  rcases h with ⟨ha, ld, dd, hz, had, hs, hu, hd, hp, hl, le, lo, split,
    proj, he, ho, pm, pd, der⟩
  have ee (x) := (proj x).1
  have eo (x) := (proj x).2
  have oe (x) : O (E x) = 0 := by simpa [ee] using split (E x)
  have oo (x) : O (O x) = O x := by simpa [eo] using split (O x)
  have eu : E 1 = 1 := (he 0 1 hu rfl).1
  have ou : O 1 = 0 := (he 0 1 hu rfl).2
  have em (x y) := (pm x y).1
  have om (x y) := (pm x y).2
  have emul (a : R) (x y : A) : (a • x) * y = a • (x * y) := (ha.2.1.2 y).2 a x
  have omul (a : R) (x y : A) : x * (a • y) = a • (x * y) := (ha.2.1.1 x).2 a y
  have bil : Bil R (op E O) := by
    constructor <;> intro x <;> constructor <;> intro u v <;>
      simp only [op, le.1, lo.1, le.2, lo.2, add_mul, mul_add, emul, omul, smul_add, smul_neg] <;> abel
  have assoc (x y z : A) : op E O (op E O x y) z = op E O x (op E O y z) := by
    simp [op, le.1, lo.1, linNeg le, linNeg lo, em, om, ee, eo, oe, oo,
      add_mul, mul_add, mul_assoc]
    abel
  have left (x : A) : op E O 1 x = x := by simp [op, eu, ou, split]
  have right (x : A) : op E O x 1 = x := by simp [op, eu, ou, split]
  have po (x y : A) :
      E (op E O x y) = op E O (E x) (E y) + op E O (O x) (O y) ∧
      O (op E O x y) = op E O (E x) (O y) + op E O (O x) (E y) := by
    simp [op, le.1, lo.1, linNeg le, linNeg lo, em, om, ee, eo, oe, oo]
  have dop (x y : A) : d (op E O x y) =
      op E O (d x) y + (op E O (E x) (d y) + -op E O (O x) (d y)) := by
    simp [op, ld.1, linNeg ld, der, ee, eo, oe, oo, (fun t => (pd t).1),
      (fun t => (pd t).2)]
    abel
  have parity (m : Int) : m.natAbs % 2 = 0 ∨ m.natAbs % 2 = 1 := by omega
  have homog (m n x y) (hx : H m x) (hy : H n y) :
      op E O x y = koszulSign (1 : R) Neg.neg m n • (y * x) := by
    rcases parity m with hm | hm <;> rcases parity n with hn | hn <;>
      simp [op, koszulSign, hm, hn, he m x hx, ho m x hx, he n y hy, ho n y hy]
  refine ⟨⟨⟨ha.1, bil, assoc, left, right⟩, ld, dd, hz, had, hs, hu, hd, ?_, ?_,
    le, lo, split, proj, he, ho, po, pd, dop⟩, ?_, homog, ?_⟩
  · intro m n x y hx hy
    rw [homog m n x y hx hy, add_comm m n]
    exact hs _ _ _ (hp n m y x hy hx)
  · intro m x y hx
    rw [dop]
    rcases parity m with hm | hm <;>
      simp [koszulSign, hm, he m x hx, ho m x hx, op, linZero le, linZero lo, add_comm]
  · intro x y
    have e := congrArg₂ (· * ·) (split x) (split y)
    simp [dgOpMul, op, ee, eo, oe, oo]
    simp only [← e, add_mul, mul_add]
    abel
  · intro q p b a x hb ha'
    rcases parity q with hq | hq <;> rcases parity p with hpp | hpp <;>
      simp [koszulSign, hq, hpp, op, em, om, he q b hb, ho q b hb,
        he p a ha', ho p a ha', mul_add, mul_assoc, add_comm]

def act (E O : A → A) (a b x : A) := a * op E O b x

theorem signAdd (p q : Int) :
    koszulSign (1 : R) Neg.neg (p + q) 1 =
    koszulSign (1 : R) Neg.neg p 1 * koszulSign (1 : R) Neg.neg q 1 := by
  simp [koszulSign]
  split_ifs <;> (try simp) <;> omega

theorem env {d : A → A} {H : Int → A → Prop} {E O : A → A}
    (h : DG R (· * ·) d H E O) :
    (∀ x, act E O 1 1 x = x) ∧
    (∀ q p a b c f x, H q b → H p c →
      act E O a b (act E O c f x) =
        koszulSign (1 : R) Neg.neg q p • act E O (a * c) (op E O b f) x) ∧
    (∀ p q a b x, H p a → H q b →
      d (act E O a b x) =
        act E O (d a) b x + koszulSign (1 : R) Neg.neg p 1 • act E O a (d b) x +
        koszulSign (1 : R) Neg.neg (p + q) 1 • act E O a b (d x)) := by
  obtain ⟨hop, _, _, cross⟩ := opposite h
  have sm (r : R) (u v : A) : u * (r • v) = r • (u * v) := (h.1.2.1.1 u).2 r v
  have dl := h.2.2.2.2.2.2.2.2.2.1
  have dr := hop.2.2.2.2.2.2.2.2.2.1
  refine ⟨fun x => ?_, fun q p a b c f x hb hc => ?_, fun p q a b x ha hb => ?_⟩
  · simp [act, hop.1.2.2.2.1]
  · unfold act
    rw [cross q p b c _ hb hc, sm, mul_assoc a c, hop.1.2.2.1]
  · simp only [act, dl p a _ ha, dr q b _ hb, mul_add, sm, smul_add, signAdd,
      mul_smul, add_assoc]

theorem act_eq (E O : A → A) :
    dgEnvAct (· + ·) Neg.neg (· * ·) E O = act E O := by
  funext a b x
  unfold dgEnvAct act op
  dsimp only
  congr 1
  abel

def total {X Y : Type} [AddCommGroup Y] (l : List X) (f : X → Y) :=
  listSum 0 (· + ·) (l.map f)

theorem through {X Y Z : Type} [AddCommGroup Y] [AddCommGroup Z]
    (l : List X) (f : X → Y) (g : Y → Z) (hg : ∀ a b, g (a + b) = g a + g b) :
    total l (fun x => g (f x)) = g (total l f) := by
  have gz : g 0 = 0 := by
    have e := hg 0 0
    rw [zero_add] at e
    exact add_left_cancel (show g 0 + g 0 = g 0 + 0 by rw [← e, add_zero])
  induction l with
  | nil => exact gz.symm
  | cons a l ih => simp only [total, List.map, listSum, hg] at *; rw [ih]

theorem total_add {X Y : Type} [AddCommGroup Y] (l : List X) (f g : X → Y) :
    total l (fun x => f x + g x) = total l f + total l g := by
  induction l with
  | nil => simp [total, listSum]
  | cons a l ih =>
    simp only [total, List.map, listSum] at *
    rw [ih]
    abel

theorem snake {basis : List (A × (A → R))}
    (h : HasFiniteDualBasis (0 : A) (· + ·) (· • ·) (· + ·) (· * ·) basis)
    {f : A → M} (hf : Lin R f) (x : A) :
    total basis (fun p => p.2 x • f p.1) = f x := by
  have t := through basis (fun p => p.2 x • p.1) f hf.1
  rw [show total basis (fun p => p.2 x • p.1) = x from h.2 x] at t
  simpa only [hf.2] using t

abbrev Sep (R : Type) [CommRing R] [Module R A] (l : List (A × A)) :=
  HasSeparabilityIdempotent (1 : R) (· + ·) (· * ·) 0 1 (· + ·) (· • ·) (· * ·) l

theorem inner {l : List (A × A)} (hl : Sep R l)
    {L : A → M → M} {B : M → A → M} {D : A → M}
    (bim : IsABimodule (1 : R) (· + ·) (· * ·) 1 (· + ·) (· • ·) (· * ·)
      0 (· + ·) Neg.neg (· • ·) L B)
    (der : IsDerivation (R := R) (· + ·) (· • ·) (· * ·) (· + ·) (· • ·) L B D) :
    ∃ m, ∀ a, D a = L a m + -B m a := by
  obtain ⟨hm, bl, br, al, ul, _, _, comm⟩ := bim
  have bil : Bil R (fun x y => L x (D y)) := by
    refine ⟨fun x => ⟨?_, ?_⟩, fun y => bl.2 (D y)⟩
    · intro u v
      simp only [der.1.1, (bl.1 x).1]
    · intro r u
      simp only [der.1.2, (bl.1 x).2]
  let f : A × A → M := fun p => L p.1 (D p.2)
  refine ⟨total l f, fun a => ?_⟩
  have t := hl.2 M 0 (· + ·) Neg.neg (· • ·) _ hm bil a
  change total l (fun p => L (a * p.1) (D p.2)) =
    total l (fun p => L p.1 (D (p.2 * a))) at t
  simp only [al, der.2, (fun x => (bl.1 x).1), comm] at t
  rw [total_add, through l f (L a) (bl.1 a).1,
    through l f (fun m => B m a) (br.2 a).1] at t
  have e := through l (fun p => p.1 * p.2) (fun u => L u (D a)) (bl.2 (D a)).1
  rw [show total l (fun p => p.1 * p.2) = 1 from hl.1, ul] at e
  simp only [al] at e
  rw [t, e]
  abel

theorem trivDG (h : RA R A) :
    DG R (· * ·) (fun _ => 0) (fun k x => k = 0 ∨ x = (0 : A)) id (fun _ => 0) := by
  have zl : Lin R (fun _ : A => (0 : A)) := by constructor <;> intros <;> simp
  refine ⟨h, zl, fun _ => rfl, fun _ => Or.inr rfl, ?_, ?_, Or.inl rfl,
    fun _ _ _ => Or.inr rfl, ?_, ?_, ⟨fun _ _ => rfl, fun _ _ => rfl⟩,
    zl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro k x y (rfl | rfl) (hy | rfl) <;> simp_all
  · rintro k a x (rfl | rfl) <;> simp
  · rintro i j x y (rfl | rfl) (rfl | rfl) <;> simp
  · intros; simp
  · simp
  · simp
  · simp
  · rintro k x (rfl | rfl) <;> simp
  · simp
  · simp
  · simp

theorem trivialRaw {X : Type} {z u : X} {b p : X → X → X} {n : X → X} {s : R → X → X}
    (h : IsRAlgebra R 1 (· + ·) (· * ·) X z u b n s p) :
    IsDGAlgebra R 1 (· + ·) Neg.neg (· * ·) X z u b n s p (fun _ => z)
      (fun k x => k = 0 ∨ x = z) id (fun _ => z) := by
  let instX := ar h
  let instMod := modOf (R := R) (M := X) (s := s) h.1
  exact trivDG (R := R) (A := X) h

abbrev Sq (R : Type) (n : ℕ) := Matrix (Fin n) (Fin n) R

theorem finite {n : ℕ} (f : Fin n → R) :
    finSum 0 (· + ·) f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    rw [Fin.sum_univ_succ, finSum]
    exact congrArg (f 0 + ·) (ih (fun i => f i.succ))

theorem eqMul (R : Type) [CommRing R] (n : ℕ) :
    (matMul (0 : R) (· + ·) (· * ·) (n := n)) =
      ((· * ·) : Sq R n → Sq R n → Sq R n) := by
  funext x y i j
  exact finite (fun k => x i k * y k j)

theorem eqOne (R : Type) [CommRing R] (n : ℕ) :
    matOne 0 1 n = (1 : Sq R n) := by
  funext i j
  simp [matOne, Matrix.one_apply, Fin.ext_iff]

theorem matrixRA (R : Type) [CommRing R] (n : ℕ) : RA R (Sq R n) := by
  refine ⟨rm _ _, ⟨fun x => ⟨mul_add x, ?_⟩, fun y => ⟨fun x z => add_mul x z y, ?_⟩⟩,
    mul_assoc, one_mul, mul_one⟩
  · intro r y; exact mul_smul_comm _ _ _
  · intro r x; exact smul_mul_assoc _ _ _

theorem toSum {I X : Type} [Fintype I] (f : I → X) (g : X → M) :
    total (Finset.univ.toList.map f) g = ∑ i, g (f i) := by
  have t (l : List M) : listSum 0 (· + ·) l = l.sum := by
    induction l <;> simp_all [listSum]
  rw [total, t, List.map_map, Finset.sum_map_toList]
  rfl

open Matrix

theorem matrixBasis (R : Type) [CommRing R] (n : ℕ) :
    ∃ l : List (Sq R n × (Sq R n → R)),
      HasFiniteDualBasis 0 (· + ·) (· • ·) (· + ·) (· * ·) l := by
  let f (i : Fin n × Fin n) : Sq R n × (Sq R n → R) :=
    (single i.1 i.2 1, fun x => x i.1 i.2)
  refine ⟨Finset.univ.toList.map f, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  · intro x
    refine (toSum f (fun p => p.2 x • p.1)).trans ?_
    rw [Fintype.sum_prod_type]
    simpa [f] using (matrix_eq_sum_single x).symm

theorem sumThru {I X : Type} [Fintype I] [AddCommGroup X] (g : X → M)
    (hg : ∀ x y, g (x + y) = g x + g y) (f : I → X) :
    g (∑ i, f i) = ∑ i, g (f i) := by
  have e := through (Finset.univ.toList.map f) id g hg
  rw [toSum, toSum] at e
  exact e.symm

theorem matrixSep (R : Type) [CommRing R] {n : ℕ} (k : Fin n) :
    ∃ l : List (Sq R n × Sq R n), Sep R l := by
  let e (i j : Fin n) : Sq R n := single i j 1
  let f (i : Fin n) := (e i k, e k i)
  refine ⟨Finset.univ.toList.map f, ?_, ?_⟩
  · refine (toSum f (fun p => p.1 * p.2)).trans ?_
    simp [f, e, sum_single_one]
  · intro X z b neg s B h hb a
    let instX := ag h
    let instMod := modOf (R := R) (M := X) (s := s) h
    refine (toSum f (fun p => B (a * p.1) p.2)).trans (Eq.trans ?_
      (toSum f (fun p => B p.1 (p.2 * a))).symm)
    have col (i) : a * e i k = ∑ j, a j i • e j k := by
      ext u v
      simp [e, Matrix.mul_apply, single_apply, Matrix.sum_apply, ite_and]
    have row (i) : e k i * a = ∑ j, a i j • e k j := by
      ext u v
      simp [e, Matrix.mul_apply, single_apply, Matrix.sum_apply, ite_and]
    dsimp only [f]
    simp only [col, row, (fun t => sumThru (fun x => B x t) (hb.2 t).1 (I := Fin n)),
      (fun t => sumThru (B t) (hb.1 t).1 (I := Fin n)), (fun t => (hb.2 t).2), (fun t => (hb.1 t).2)]
    rw [Finset.sum_comm]

theorem dualRA (R : Type) [CommRing R] :
    IsRAlgebra R 1 (· + ·) (· * ·) (R × R) 0 (1, 0) (· + ·) Neg.neg
      (· • ·) (dnMul (· + ·) (· * ·)) := by
  refine ⟨rm _ _, ⟨fun x => ⟨?_, ?_⟩, fun y => ⟨?_, ?_⟩⟩, ?_, ?_, ?_⟩ <;>
    intros <;> apply Prod.ext <;> simp [dnMul] <;> ring

theorem dualBasis (R : Type) [CommRing R] :
    ∃ l : List ((R × R) × (R × R → R)),
      HasFiniteDualBasis 0 (· + ·) (· • ·) (· + ·) (· * ·) l := by
  refine ⟨[((1,0), Prod.fst), ((0,1), Prod.snd)], ?_, ?_⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  · intro x
    apply Prod.ext <;> simp [listSum]

theorem dualNo (hne : (1 : R) ≠ 0) (l : List ((R × R) × (R × R))) :
    ¬ HasSeparabilityIdempotent (1 : R) (· + ·) (· * ·) 0 (1, 0)
      (· + ·) (· • ·) (dnMul (· + ·) (· * ·)) l := by
  intro h
  let B (x y : R × R) := x.2 * y.1
  have bil : Bil R B := by
    constructor <;> intro t <;> constructor <;> intros <;> simp [B] <;> ring
  have u := h.2 R 0 (· + ·) Neg.neg (· * ·) B (rm R R) bil (0,1)
  have v := through (Y := R × R) l (fun p => (dnMul (· + ·) (· * ·) p.1 p.2 : R × R)) (Prod.fst : R × R → R)
    (fun _ _ => rfl)
  change total l _ = (listSum (0 : R × R) (· + ·) _).1 at v
  rw [h.1] at v
  have zz : listSum 0 (· + ·) (l.map (fun _ => (0 : R))) = 0 := by
    clear h u v
    induction l <;> simp_all [listSum]
  simp only [B, dnMul, zero_mul, one_mul, mul_zero, zero_add, zz] at u
  exact hne (v.symm.trans u)

def acc (Q : ℕ → ℕ → R) : ℕ → ℕ → R
  | 0, j => Q 0 j
  | i+1, j => acc Q i (j+1) + Q (i+1) j

theorem diag (Q : ℕ → ℕ → R) (k : ℕ) :
    biDiagCoeff 0 (· + ·) Q k = acc Q k 0 := by
  have t (i : ℕ) (h : i ≤ k) :
      natSum 0 (· + ·) (fun r => Q r (k-r)) i = acc Q i (k-i) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [natSum, acc, ih (by omega), show k-i = k-(i+1)+1 by omega]
  simpa [biDiagCoeff] using t k le_rfl

abbrev diff (P : ℕ → ℕ → R) := biMulXSubYFn 0 (· + ·) Neg.neg P

theorem recover (P : ℕ → ℕ → R) (i j : ℕ) :
    acc (diff P) i (j+1) = -P i j := by
  induction i generalizing j with
  | zero => rfl
  | succ i ih =>
    rw [acc, ih]
    simp [diff, biMulXSubYFn]

theorem injective (P : BiPoly R 0)
    (h : ∀ i j, diff P.val i j = 0) (i j : ℕ) : P.val i j = 0 := by
  induction j generalizing i with
  | zero => exact h (i+1) 0
  | succ j ih =>
    simpa [diff, biMulXSubYFn, ih] using h (i+1) (j+1)

theorem vanishes (P : BiPoly R 0) (k : ℕ) :
    biDiagCoeff 0 (· + ·) (diff P.val) k = 0 := by
  rw [diag]
  cases k with
  | zero => rfl
  | succ k =>
    rw [acc, recover]
    exact neg_add_cancel _

theorem preimage (Q : BiPoly R 0) (h : ∀ k, biDiagCoeff 0 (· + ·) Q.val k = 0) :
    ∃ P : BiPoly R 0, ∀ i j, diff P.val i j = Q.val i j := by
  obtain ⟨D, bd⟩ := Q.property
  have bound (i j : ℕ) (hij : D < i + j) : acc Q.val i j = 0 := by
    induction i generalizing j with
    | zero => exact bd 0 j hij
    | succ i ih => rw [acc, ih _ (by omega), bd _ _ hij, add_zero]
  have hz (k) : acc Q.val k 0 = 0 := (diag Q.val k).symm.trans (h k)
  refine ⟨⟨fun i j => -acc Q.val i (j+1), D, fun i j hij => ?_⟩, ?_⟩
  · exact (congrArg Neg.neg (bound i (j+1) (by omega))).trans neg_zero
  · intro i j
    cases i <;> cases j
    · exact (hz 0).symm
    · simp [diff, biMulXSubYFn, acc]
    · rename_i i
      have t := hz (i+1)
      rw [acc] at t
      exact neg_eq_of_add_eq_zero_right t
    · simp [diff, biMulXSubYFn, acc]

def coeff (p : Poly R 0) (k : ℕ) : R :=
  Quot.lift (fun l => polyCoeff 0 l k) (fun _ _ h => h k) p

theorem bounded (p : Poly R 0) : ∃ d : ℕ, ∀ k ≥ d, coeff p k = 0 := by
  refine Quot.inductionOn p (fun l => ⟨l.length, ?_⟩)
  change ∀ k ≥ l.length, polyCoeff (0 : R) l k = 0
  induction l with
  | nil => intro k _; rfl
  | cons x l ih =>
    rintro (_|k) hk
    · simp at hk
    · exact ih k (Nat.le_of_succ_le_succ hk)

theorem coeffAdd (p q : List R) (k : ℕ) :
    polyCoeff 0 (polyAddList (· + ·) p q) k = polyCoeff 0 p k + polyCoeff 0 q k := by
  induction p generalizing q k with
  | nil => simp [polyAddList, polyCoeff]
  | cons a p ih => cases q <;> cases k <;> simp [polyAddList, polyCoeff, ih]

theorem coeffMul (a : R) (p : List R) (k : ℕ) :
    polyCoeff 0 (polySmulList (· * ·) a p) k = a * polyCoeff 0 p k := by
  induction p generalizing k with
  | nil => simp [polySmulList, polyCoeff]
  | cons b p ih => cases k <;> simp [polySmulList, polyCoeff, ih]

theorem infinitePoly (hne : (1 : R) ≠ 0)
    (b : Poly R 0 → Poly R 0 → Poly R 0) (s : R → Poly R 0 → Poly R 0)
    (hb : ∀ p q, b (Quot.mk (PolyRel 0) p) (Quot.mk (PolyRel 0) q) =
      Quot.mk (PolyRel 0) (polyAddList (· + ·) p q))
    (hs : ∀ a p, s a (Quot.mk (PolyRel 0) p) = Quot.mk (PolyRel 0) (polySmulList (· * ·) a p))
    (l : List (Poly R 0 × (Poly R 0 → R))) :
    ¬ HasFiniteDualBasis (Quot.mk (PolyRel 0) []) b s (· + ·) (· * ·) l := by
  intro h
  have add (p q : Poly R 0) (k) : coeff (b p q) k = coeff p k + coeff q k := by
    refine Quot.inductionOn p (fun u => Quot.inductionOn q (fun v => ?_))
    rw [hb]
    exact coeffAdd u v k
  have mul (a : R) (p : Poly R 0) (k) : coeff (s a p) k = a * coeff p k := by
    refine Quot.inductionOn p (fun u => ?_)
    rw [hs]
    exact coeffMul a u k
  have bound : ∃ d : ℕ, ∀ k ≥ d, ∀ x : Poly R 0,
      coeff (listSum (Quot.mk (PolyRel 0) []) b (l.map (fun p => s (p.2 x) p.1))) k = 0 := by
    clear h
    induction l with
    | nil => exact ⟨0, fun _ _ _ => rfl⟩
    | cons p l ih =>
      obtain ⟨a, ha⟩ := bounded p.1
      obtain ⟨d, hd⟩ := ih
      refine ⟨a+d, fun k hk x => ?_⟩
      change coeff (b (s (p.2 x) p.1) (listSum (M := Poly R 0) (Quot.mk (PolyRel 0) []) b
        (l.map (fun p => s (p.2 x) p.1)))) k = 0
      erw [add, mul, ha k (by omega), hd k (by omega), mul_zero, add_zero]
  obtain ⟨d, hd⟩ := bound
  have one (k : ℕ) : polyCoeff (0 : R) (List.replicate k 0 ++ [1]) k = 1 := by
    induction k <;> simp [List.replicate_succ, polyCoeff, *]
  have t := hd d le_rfl (Quot.mk (PolyRel 0) (List.replicate d 0 ++ [1]))
  erw [h.2] at t
  exact hne ((one d).symm.trans t)

end DGProof

open DGProof

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_mo_233006.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R z o a n m A u v b t s p d H E O hr h
    let instR := cr hr
    let instA := ar h.1
    let instM := modOf (R := R) (M := A) (s := s) h.1.1
    have hd : DG R (· * ·) d H E O := h
    obtain ⟨ho, inv, hom, _⟩ := opposite hd
    obtain ⟨one, assoc, deriv⟩ := env hd
    have eq : dgEnvAct b t p E O = act E O := act_eq E O
    dsimp only
    rw [eq]
    exact ⟨ho, inv, hom, one, fun _ q r _ _ w x y f c _ hx hy _ _ => assoc q r w x y f c hx hy,
      fun i j _ w x y hw hx _ => deriv i j w x y hw hx⟩
  · intro R z o a n m A u v b t s p hr h
    let instR := cr hr
    let instA := ar h
    let instM := modOf (R := R) (M := A) (s := s) h.1
    constructor
    · intro l hl
      constructor
      · intro f hf x
        have e := snake (A := A) (M := R) (R := R) (basis := l) hl (f := f) hf x
        simp only [smul_eq_mul, mul_comm _ (f _)] at e
        exact e
      · intro X zx bx nx sx hx f hf x
        let instX := ag hx
        let instS := modOf (R := R) (M := X) (s := sx) hx
        exact snake (R := R) (A := A) (M := X) (basis := l) hl (f := f) hf x
    · intro l hl X zx bx nx sx L B D hb hd
      let instX := ag hb.1
      let instS := modOf (R := R) (M := X) (s := sx) hb.1
      exact inner (R := R) (A := A) (M := X) (l := l) hl (L := L) (B := B) (D := D) hb hd
  · intro R z o a n m hr hn
    let instR := cr hr
    refine ⟨?_, ⟨trivialRaw (dualRA R), dualBasis R, dualNo (R := R) hn⟩,
      injective, vanishes, preimage, infinitePoly (R := R) hn⟩
    intro k hk
    have e : matOne z o k = (1 : Sq R k) := eqOne R k
    have f : @matMul R z a m k = ((· * ·) : Sq R k → Sq R k → Sq R k) := eqMul R k
    rw [e, f]
    exact ⟨trivDG (matrixRA R k), matrixBasis R k, matrixSep R (⟨0,hk⟩ : Fin k)⟩
