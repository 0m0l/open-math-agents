import OMAStatements.S_mo_233860
import Mathlib

namespace OMA.S_mo_233860.Sol

local instance baseRing (k : CommRing) : _root_.CommRing k.carrier :=
  letI : Add k.carrier := ⟨k.add⟩
  letI : Mul k.carrier := ⟨k.mul⟩
  letI : Neg k.carrier := ⟨k.neg⟩
  letI : Zero k.carrier := ⟨k.zero⟩
  letI : One k.carrier := ⟨k.one⟩
  _root_.CommRing.ofMinimalAxioms k.add_assoc k.zero_add k.add_left_neg
    k.mul_assoc k.mul_comm k.one_mul k.left_distrib

variable {k : CommRing}

local instance algRing (A : AssocAlg k) : Ring A.carrier :=
  letI : Add A.carrier := ⟨A.add⟩
  letI : Mul A.carrier := ⟨A.mul⟩
  letI : Neg A.carrier := ⟨A.neg⟩
  letI : Zero A.carrier := ⟨A.zero⟩
  letI : One A.carrier := ⟨A.one⟩
  Ring.ofMinimalAxioms A.add_assoc A.zero_add A.add_left_neg A.mul_assoc
    A.one_mul A.mul_one A.left_distrib A.right_distrib

local instance lieGroup (g : LieAlg k) : AddCommGroup g.carrier :=
  letI : Add g.carrier := ⟨g.add⟩
  letI : Zero g.carrier := ⟨g.zero⟩
  letI : Neg g.carrier := ⟨g.neg⟩
  { add_assoc := g.add_assoc
    zero_add := g.zero_add
    add_zero := fun a => (g.add_comm a g.zero).trans (g.zero_add a)
    add_comm := g.add_comm
    neg_add_cancel := g.add_left_neg
    nsmul := nsmulRec
    zsmul := zsmulRec }

private def form {g : LieAlg k} (f : LieLinearForm g) : g.carrier →+ k.carrier :=
  AddMonoidHom.mk' f.toFun f.map_add

private theorem trace_iff (k : CommRing) (A : AssocAlg k) (f : LieLinearForm (commutatorLie A)) :
    IsCE1Cocycle (commutatorLie A) f ↔ ∀ a b : A.carrier, f.toFun (A.mul a b) = f.toFun (A.mul b a) := by
  unfold IsCE1Cocycle
  apply forall_congr'
  intro a
  apply forall_congr'
  intro b
  change form f (A.mul a b - A.mul b a) = 0 ↔ form f (A.mul a b) = form f (A.mul b a)
  erw [map_sub (form f) (A.mul a b) (A.mul b a), sub_eq_zero]
  exact Iff.rfl

private theorem boundary (k : CommRing) (g : LieAlg k) (f : LieLinearForm g) :
    ∃ ω : CE2Cocycle g, (∀ x y, ω.toFun x y = f.toFun (g.bracket x y)) ∧ IsCE2Coboundary g ω := by
  have skew (x y : g.carrier) : g.bracket x y = -g.bracket y x := by
    have h := g.bracket_self (g.add x y)
    rw [g.bracket_add_left, g.bracket_add_right, g.bracket_add_right, g.bracket_self,
      g.bracket_self, g.zero_add, g.add_comm _ g.zero, g.zero_add] at h
    exact eq_neg_of_add_eq_zero_left h
  refine ⟨{
    toFun := fun x y => f.toFun (g.bracket x y)
    map_add_left := fun x y z => by rw [g.bracket_add_left, f.map_add]
    map_add_right := fun x y z => by rw [g.bracket_add_right, f.map_add]
    map_smul_left := fun r x y => by rw [g.bracket_smul_left, f.map_smul]
    map_smul_right := fun r x y => by rw [g.bracket_smul_right, f.map_smul]
    alt := fun x => by rw [g.bracket_self]; exact map_zero (form f)
    cocycle := fun x y z => by
      rw [← f.map_add, ← f.map_add, skew (g.bracket x y) z, skew (g.bracket y z) x,
        skew (g.bracket z x) y]
      have h : g.bracket z (g.bracket x y) + g.bracket x (g.bracket y z) +
          g.bracket y (g.bracket z x) = 0 := g.jacobi z x y
      change form f (-_ + -_ + -_) = 0
      rw [← neg_add, ← neg_add, h, neg_zero, map_zero]
  }, fun _ _ => rfl, f, fun _ _ => rfl⟩

private theorem central (k : CommRing) (g : LieAlg k) (ω : CE2Cocycle g) :
    ∃ (ext : LieAlg k) (h : ext.carrier = (g.carrier × k.carrier)),
      ∀ (x y : g.carrier) (c d : k.carrier),
        Eq.mp h (ext.bracket (Eq.mpr h (x, c)) (Eq.mpr h (y, d))) = (g.bracket x y, ω.toFun x y) := by
  have skew (x y : g.carrier) : ω.toFun x y = -ω.toFun y x := by
    have h := ω.alt (g.add x y)
    rw [ω.map_add_left, ω.map_add_right, ω.map_add_right, ω.alt, ω.alt,
      k.zero_add, k.add_comm _ k.zero, k.zero_add] at h
    exact eq_neg_of_add_eq_zero_left h
  let E : LieAlg k := {
    carrier := g.carrier × k.carrier
    zero := (0, 0)
    add := fun p q => (p.1 + q.1, p.2 + q.2)
    neg := fun p => (-p.1, -p.2)
    smul := fun r p => (g.smul r p.1, r * p.2)
    bracket := fun p q => (g.bracket p.1 q.1, ω.toFun p.1 q.1)
    add_assoc := fun _ _ _ => Prod.ext (add_assoc ..) (add_assoc ..)
    zero_add := fun _ => Prod.ext (zero_add _) (zero_add _)
    add_comm := fun _ _ => Prod.ext (add_comm ..) (add_comm ..)
    add_left_neg := fun _ => Prod.ext (neg_add_cancel _) (neg_add_cancel _)
    one_smul := fun _ => Prod.ext (g.one_smul _) (k.one_mul _)
    mul_smul := fun _ _ _ => Prod.ext (g.mul_smul ..) (k.mul_assoc ..)
    smul_add := fun _ _ _ => Prod.ext (g.smul_add ..) (mul_add ..)
    add_smul := fun _ _ _ => Prod.ext (g.add_smul ..) (add_mul ..)
    bracket_add_left := fun _ _ _ => Prod.ext (g.bracket_add_left ..) (ω.map_add_left ..)
    bracket_add_right := fun _ _ _ => Prod.ext (g.bracket_add_right ..) (ω.map_add_right ..)
    bracket_smul_left := fun _ _ _ => Prod.ext (g.bracket_smul_left ..) (ω.map_smul_left ..)
    bracket_smul_right := fun _ _ _ => Prod.ext (g.bracket_smul_right ..) (ω.map_smul_right ..)
    bracket_self := fun _ => Prod.ext (g.bracket_self _) (ω.alt _)
    jacobi := fun p q r => Prod.ext (g.jacobi ..) (by
      change ω.toFun p.1 (g.bracket q.1 r.1) + ω.toFun q.1 (g.bracket r.1 p.1) +
        ω.toFun r.1 (g.bracket p.1 q.1) = 0
      rw [skew p.1, skew q.1, skew r.1, ← neg_add, ← neg_add, neg_eq_zero]
      exact ω.cocycle q.1 r.1 p.1)
  }
  exact ⟨E, rfl, fun _ _ _ _ => rfl⟩

private theorem weyl (A : AssocAlg k) (x d : A.carrier) (h : d * x - x * d = 1) (m n : ℕ) :
    d * (algPow A x (m + 1) * algPow A d n) - (algPow A x (m + 1) * algPow A d n) * d =
      A.smul (natCast k (m + 1)) (algPow A x m * algPow A d n) := by
  have step (a b : A.carrier) :
      d * (a * b) - a * b * d = (d * a - a * d) * b + a * (d * b - b * d) := by
    simp only [sub_mul, mul_sub, mul_assoc]
    abel
  have pow (a : A.carrier) (i : ℕ) : algPow A a (i + 1) = algPow A a i * a := rfl
  have sm (r : k.carrier) (a b : A.carrier) : A.smul r a * b = A.smul r (a * b) :=
    A.smul_mul r a b
  have hx : d * algPow A x (m + 1) - algPow A x (m + 1) * d =
      A.smul (natCast k (m + 1)) (algPow A x m) := by
    induction m with
    | zero =>
      rw [pow, algPow, natCast, natCast, k.zero_add, A.one_smul]
      change d * (1 * x) - 1 * x * d = 1
      rw [one_mul, h]
    | succ i ih =>
      rw [pow x (i + 1), step, ih, h, mul_one, sm, ← pow, show natCast k (i + 1 + 1) =
        k.add (natCast k (i + 1)) k.one from rfl,
        A.add_smul, A.one_smul]
      rfl
  have hd : d * algPow A d n - algPow A d n * d = 0 := by
    induction n with
    | zero => change d * 1 - 1 * d = 0; simp
    | succ i ih => rw [pow, step, ih, sub_self, zero_mul, mul_zero, add_zero]
  rw [step, hx, hd, mul_zero, add_zero, sm]

private theorem vanish (K : CharZeroBase) (A : AssocAlg K.toCommRing) (x d : A.carrier)
    (h : d * x - x * d = 1) (f : LieLinearForm (commutatorLie A))
    (hf : IsCE1Cocycle (commutatorLie A) f) (a : A.carrier) (ha : WeylSubalg A x d a) :
    f.toFun a = K.zero := by
  induction ha with
  | mono m n =>
    let v := A.mul (algPow A x m) (algPow A d n)
    let r := natCast K.toCommRing (m + 1)
    have hz : r * f.toFun v = 0 := by
      rw [show r * f.toFun v = f.toFun (A.smul r v) from (f.map_smul r v).symm]
      rw [show A.smul r v = _ from (weyl A x d h m n).symm]
      exact hf d (A.mul (algPow A x (m + 1)) (algPow A d n))
    obtain ⟨u, hu⟩ := K.invNat (m + 1) (by omega)
    have hu' : r * u = 1 := hu
    change f.toFun v = 0
    rw [← one_mul (f.toFun v), ← hu', mul_comm r u, mul_assoc, hz, mul_zero]
  | add ha hb ia ib =>
    exact (f.map_add _ _).trans (by rw [ia, ib, K.zero_add])
  | smul r ha ia =>
    exact (f.map_smul r _).trans (by rw [ia]; exact mul_zero r)

open Finset

private theorem sum_eq (l : ℤ) (n : ℕ) (f : ℤ → k.carrier) :
    intSum k l n f = ∑ i ∈ Ico l (l + n), f i := by
  induction n with
  | zero => simp [intSum]; rfl
  | succ n ih =>
    have e : Ico l (l + ↑(n + 1 : ℕ)) = insert (l + n) (Ico l (l + n)) := by
      ext i
      simp only [mem_insert, mem_Ico]
      omega
    rw [intSum, ih, e, sum_insert right_notMem_Ico]
    exact add_comm _ _

private theorem prod_entry (X Y : BandOp k) (r c : ℤ) :
    (bandMul X Y).val r c =
      ∑ i ∈ Ico (c - Y.width) (c + Y.width + 1), X.val r i * Y.val i c := by
  unfold bandMul
  dsimp only
  rw [sum_eq, show c - (Y.width : ℤ) + ↑(2 * Y.width + 1 : ℕ) = c + Y.width + 1 by omega]
  rfl

private theorem shift_right (A : BandOp k) (m r c : ℤ) :
    (bandMul A (shiftOp k m)).val r c = A.val r (c + m) := by
  rw [prod_entry]
  simp only [shiftOp]
  rw [sum_eq_single_of_mem (c + m) (mem_Ico.mpr (by omega))]
  · rw [if_pos rfl]
    exact mul_one _
  · intro i _ h
    rw [if_neg h]
    exact mul_zero _

private theorem shift_left (A : BandOp k) (m r c : ℤ) :
    (bandMul (shiftOp k m) A).val r c = A.val (r - m) c := by
  rw [prod_entry]
  simp only [shiftOp]
  rw [sum_eq_single (r - m)]
  · rw [if_pos (by omega)]
    exact one_mul _
  · intro i _ h
    rw [if_neg (by omega)]
    exact zero_mul _
  · intro h
    rw [mem_Ico] at h
    rw [A.vanish (r - m) c (by omega)]
    exact mul_zero _

private theorem shift_bracket (A : BandOp k) (m r c : ℤ) :
    (bandBracket A (shiftOp k m)).val r c = A.val r (c + m) - A.val (r - m) c := by
  change (bandMul A (shiftOp k m)).val r c - (bandMul (shiftOp k m) A).val r c = _
  rw [shift_right, shift_left]

private theorem cast_eq (k : CommRing) (i : ℤ) : intCast k i = (i : k.carrier) := by
  have hn (n : ℕ) : natCast k n = (n : k.carrier) := by
    induction n with
    | zero => rw [Nat.cast_zero]; rfl
    | succ n ih => rw [natCast, ih, Nat.cast_succ]; rfl
  cases i with
  | ofNat n => change natCast k n = ((n : ℤ) : k.carrier); rw [hn, Int.cast_natCast]
  | negSucc n => rw [intCast, hn, Int.cast_negSucc, Nat.cast_succ]; rfl

section Finite

variable {R : Type} [_root_.CommRing R]

private def mm (S : Finset ℤ) (X Y : ℤ → ℤ → R) (i j : ℤ) :=
  ∑ t ∈ S, X i t * Y t j

private def comm (S : Finset ℤ) (X Y : ℤ → ℤ → R) :=
  mm S X Y - mm S Y X

private def cross (P N : Finset ℤ) (X Y : ℤ → ℤ → R) :=
  ∑ i ∈ P, ∑ j ∈ N, (X i j * Y j i - Y i j * X j i)

private theorem comm_jacobi (S : Finset ℤ) (X Y Z : ℤ → ℤ → R) :
    comm S (comm S X Y) Z + comm S (comm S Y Z) X + comm S (comm S Z X) Y = 0 := by
  have assoc (A B C : ℤ → ℤ → R) : mm S (mm S A B) C = mm S A (mm S B C) := by
    funext i j
    simp only [mm, sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]
  have subL (A B C : ℤ → ℤ → R) : mm S (A - B) C = mm S A C - mm S B C := by
    funext i j
    simp only [mm, Pi.sub_apply, sub_mul, sum_sub_distrib]
  have subR (A B C : ℤ → ℤ → R) : mm S A (B - C) = mm S A B - mm S A C := by
    funext i j
    simp only [mm, Pi.sub_apply, mul_sub, sum_sub_distrib]
  simp only [comm, subL, subR, assoc]
  abel

private theorem partial_trace (P N : Finset ℤ) (h : Disjoint P N) (X Y : ℤ → ℤ → R) :
    cross P N X Y = ∑ i ∈ P, comm (P ∪ N) X Y i i := by
  have e : (∑ i ∈ P, ∑ j ∈ P, X i j * Y j i) = ∑ i ∈ P, ∑ j ∈ P, Y i j * X j i := by
    rw [sum_comm]
    simp only [mul_comm]
  simp only [comm, Pi.sub_apply, mm, sum_union h, cross, sum_sub_distrib, sum_add_distrib, e]
  abel

end Finite

private noncomputable def posBox (m : ℕ) := Ico (0 : ℤ) m
private noncomputable def negBox (m : ℕ) := Ico (-(m : ℤ)) 0

private theorem kp_box (A B : BandOp k) (m : ℕ) (hm : A.width + B.width ≤ m) :
    kacPetersonCocycle A B = cross (posBox m) (negBox m) A.val B.val := by
  let w := A.width + B.width
  have small : kacPetersonCocycle A B = cross (posBox w) (negBox w) A.val B.val := by
    unfold kacPetersonCocycle
    simp only [sum_eq, zero_add, neg_add_cancel]
    rfl
  have hz (i j : ℤ) (h : (A.width : ℤ) < i - j) :
      A.val i j * B.val j i - B.val i j * A.val j i = 0 := by
    rw [A.vanish i j (.inl h), A.vanish j i (.inr h)]
    change 0 * _ - _ * 0 = (0 : k.carrier)
    simp
  rw [small]
  unfold cross posBox negBox
  have hw : w ≤ m := hm
  have ha : A.width ≤ w := Nat.le_add_right _ _
  refine Eq.trans (sum_subset (Ico_subset_Ico (le_refl (0 : ℤ)) (show (w : ℤ) ≤ m by omega)) ?_) ?_
  · intro i hi hout
    rw [mem_Ico] at hi hout
    apply sum_eq_zero
    intro j hj
    rw [mem_Ico] at hj
    exact hz i j (by omega)
  · apply sum_congr rfl
    intro i hi
    rw [mem_Ico] at hi
    apply sum_subset (Ico_subset_Ico (by omega) le_rfl)
    intro j hj hout
    rw [mem_Ico] at hj hout
    exact hz i j (by omega)

private theorem mul_cross (A B : BandOp k) (m : ℕ) (hm : A.width + B.width ≤ m)
    (i j : ℤ) (h : (0 ≤ i ∧ j < 0) ∨ (i < 0 ∧ 0 ≤ j)) :
    (bandMul A B).val i j = mm (posBox m ∪ negBox m) A.val B.val i j := by
  rw [prod_entry]
  let T := Ico (j - B.width) (j + B.width + 1)
  let S := posBox m ∪ negBox m
  let f := fun t => A.val i t * B.val t j
  change ∑ t ∈ T, f t = ∑ t ∈ S, f t
  trans ∑ t ∈ T ∪ S, f t
  · apply sum_subset subset_union_left
    intro t _ ht
    simp only [T, mem_Ico] at ht
    unfold f
    rw [B.vanish t j (by omega)]
    exact mul_zero _
  · symm
    apply sum_subset subset_union_right
    intro t _ ht
    simp only [S, posBox, negBox, mem_union, mem_Ico] at ht
    unfold f
    by_cases ha : (A.width : ℤ) < i - t ∨ (A.width : ℤ) < t - i
    · rw [A.vanish i t ha]
      exact zero_mul _
    · rw [B.vanish t j (by omega)]
      exact mul_zero _

private theorem kp_comm (A B C : BandOp k) (m : ℕ)
    (hm : (bandBracket A B).width + C.width ≤ m) :
    kacPetersonCocycle (bandBracket A B) C =
      ∑ i ∈ posBox m, comm (posBox m ∪ negBox m)
        (comm (posBox m ∪ negBox m) A.val B.val) C.val i i := by
  have hd : Disjoint (posBox m) (negBox m) := by
    apply disjoint_left.mpr
    simp only [posBox, negBox, mem_Ico]
    intros
    omega
  rw [kp_box _ _ m hm, ← partial_trace _ _ hd]
  change A.width + B.width + (B.width + A.width) + C.width ≤ m at hm
  have eq (i j : ℤ) (h : (0 ≤ i ∧ j < 0) ∨ (i < 0 ∧ 0 ≤ j)) :
      (bandBracket A B).val i j = comm (posBox m ∪ negBox m) A.val B.val i j := by
    change (bandMul A B).val i j - (bandMul B A).val i j = _
    rw [mul_cross A B m (by omega) i j h, mul_cross B A m (by omega) i j h]
    rfl
  unfold cross
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  simp only [posBox, negBox, mem_Ico] at hi hj
  rw [eq i j (by omega), eq j i (by omega)]

private theorem kp_jacobi (A B C : BandOp k) :
    kacPetersonCocycle (bandBracket A B) C + kacPetersonCocycle (bandBracket B C) A +
      kacPetersonCocycle (bandBracket C A) B = 0 := by
  let m := 2 * (A.width + B.width + C.width)
  rw [kp_comm A B C m (by simp only [bandBracket, bandAdd, bandMul, bandNeg, m]; omega),
      kp_comm B C A m (by simp only [bandBracket, bandAdd, bandMul, bandNeg, m]; omega),
      kp_comm C A B m (by simp only [bandBracket, bandAdd, bandMul, bandNeg, m]; omega),
      ← sum_add_distrib, ← sum_add_distrib]
  apply sum_eq_zero
  intro i _
  exact congrArg (fun F : ℤ → ℤ → k.carrier => F i i)
    (comm_jacobi (posBox m ∪ negBox m) A.val B.val C.val)

private theorem kp_skew (A B : BandOp k) :
    kacPetersonCocycle A A = k.zero ∧
    kacPetersonCocycle A B = k.neg (kacPetersonCocycle B A) := by
  constructor
  · rw [kp_box A A _ le_rfl]
    change cross _ _ _ _ = 0
    simp [cross]
  · change kacPetersonCocycle A B = -kacPetersonCocycle B A
    rw [kp_box A B _ le_rfl, kp_box B A (A.width + B.width) (by omega)]
    simp only [cross, ← sum_neg_distrib, neg_sub]

private theorem kp_unit (k : CommRing) :
    kacPetersonCocycle (shiftOp k 1) (shiftOp k (-1)) = k.one := by
  have z : k.mul k.zero k.zero = k.zero := zero_mul (0 : k.carrier)
  have n : k.neg k.zero = k.zero := neg_zero (G := k.carrier)
  have a (b : k.carrier) : k.add b k.zero = b := add_zero b
  norm_num [kacPetersonCocycle, intSum, shiftOp, z, n, a, k.zero_add, k.one_mul]

private theorem shifts (k : CommRing) (m : ℤ) :
    BandOpEq (bandMul (shiftOp k m) (shiftOp k (-m))) (shiftOp k 0) := by
  intro r c
  rw [shift_right]
  simp [shiftOp]

private theorem derivative (k : CommRing) :
    BandOpEq (bandBracket (derivOp k) (shiftOp k 1)) (shiftOp k 0) := by
  intro r c
  rw [shift_bracket]
  change ((if r = c + 1 - 1 then intCast k (c + 1) else 0) -
    (if r - 1 = c - 1 then intCast k c else 0)) = if r = c + 0 then 1 else 0
  by_cases h : r = c
  · subst r
    simp [cast_eq]
  · simp [h]

private theorem euler (k : CommRing) (m r c : ℤ) :
    (bandBracket (eulerOp k) (shiftOp k m)).val r c =
      (m : k.carrier) * (shiftOp k m).val r c := by
  rw [shift_bracket]
  change ((if r = c + m then intCast k (c + m) else 0) -
    (if r - m = c then intCast k c else 0)) = (m : k.carrier) * (if r = c + m then 1 else 0)
  simp only [show r - m = c ↔ r = c + m from sub_eq_iff_eq_add]
  by_cases h : r = c + m <;> simp [h, cast_eq]

private theorem shift_zero (k : CommRing) :
    BandOpEq (bandBracket (shiftOp k 1) (shiftOp k (-1))) (bandSmul k.zero (shiftOp k 0)) := by
  intro r c
  change (bandMul (shiftOp k 1) (shiftOp k (-1))).val r c -
    (bandMul (shiftOp k (-1)) (shiftOp k 1)).val r c = 0 * (shiftOp k 0).val r c
  rw [shifts k 1 r c, show (bandMul (shiftOp k (-1)) (shiftOp k 1)).val r c =
    (shiftOp k 0).val r c from shifts k (-1) r c, sub_self, zero_mul]

private theorem nontrivial_kp (K : CharZeroBase) (lam : BandOp K.toCommRing → K.carrier)
    (he : ∀ X Y, BandOpEq X Y → lam X = lam Y)
    (ha : ∀ X Y, lam (bandAdd X Y) = K.add (lam X) (lam Y))
    (hc : ∀ X Y, kacPetersonCocycle X Y = lam (bandBracket X Y)) : False := by
  let Z := bandSmul K.zero (shiftOp K.toCommRing 0)
  have hz : BandOpEq (bandAdd Z Z) Z := by
    intro i j
    change 0 * (shiftOp K.toCommRing 0).val i j + 0 * (shiftOp K.toCommRing 0).val i j =
      0 * (shiftOp K.toCommRing 0).val i j
    simp
  have h : lam Z + lam Z = lam Z := (ha Z Z).symm.trans (he _ _ hz)
  have h0 : lam Z = 0 := add_left_cancel (h.trans (add_zero _).symm)
  apply K.one_ne_zero
  exact (kp_unit K.toCommRing).symm.trans ((hc _ _).trans ((he _ Z (shift_zero _)).trans h0))

end OMA.S_mo_233860.Sol

open OMA.S_mo_233860 OMA.S_mo_233860.Sol

theorem OMA.solution : type_of% @OMA.S_mo_233860.main := by
  refine ⟨trace_iff, boundary, central, ?_, ?_⟩
  · intro K A x d h
    exact ⟨weyl A x d h, vanish K A x d h⟩
  · intro K
    let k := K.toCommRing
    letI := baseRing k
    refine ⟨shifts k 1, shifts k (-1), derivative k, ?_, ?_, kp_skew, kp_jacobi,
      shift_zero k, kp_unit k, nontrivial_kp K⟩
    · intro r c
      rw [euler k 1 r c, Int.cast_one, one_mul]
    · intro r c
      rw [euler k (-1) r c, Int.cast_neg, Int.cast_one, neg_one_mul]
      rfl
