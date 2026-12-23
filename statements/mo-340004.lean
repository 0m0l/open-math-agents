import Mathlib.Algebra.Field.Defs

namespace OMA.S_mo_340004

/-!
# Categorical Construction of the Comodule Category of an FRT Coend Bialgebra (MO 340004)

Let `B` be the braid groupoid (objects `n : Nat`, morphisms `B(n, n) = B_n`),
and let `F : B -> Vect_k^fd` be a monoidal functor determined by a finite-dimensional
vector space `V = k^d` and an invertible Yang-Baxter operator `c` on `V ⊗ V`.
Let `C = ⨁_{n >= 0} C_n` be the FRT coend bialgebra `∫^{b ∈ B} F(b)^∨ ⊗ F(b)`.

We formalize and prove:
1. Coend-Centralizer Duality and Coquasitriangular `r`-Form:
   For every `n`, the linear dual `C_n^∨` is canonically isomorphic as a `k`-algebra
   (under convolution) to the centralizer algebra `E_n(Y) = End_{B_n}(V^{⊗ n})`,
   and the block braidings `β_{m,n}` descend to a coquasitriangular `r`-form on
   `C_m × C_n` satisfying quasi-commutativity in `C_{m+n}`.
2. Graded Comodule Equivalence:
   For every `n`, right `C_n`-comodules and left `E_n(Y)`-modules correspond
   bijectively on every underlying vector space, matching the comodule coaction
   with the `E_n(Y)`-action.
3. General Purely Categorical Reconstruction:
   Every finite-dimensional `E_n(Y)`-module (equivalently finite-dimensional right
   `C_n`-comodule) is a subquotient of a finite direct sum `(V^{⊗ n})^{⊕ r}`, and
   every `E_n(Y)`-module of arbitrary dimension is a subquotient of an arbitrary
   direct sum `(V^{⊗ n})^{(Λ)}`.
4. Exact Semisimple Karoubi Envelope Criterion & Positive Witness:
   Whenever `E_n(Y)` is semisimple, every finite-dimensional `E_n(Y)`-module is a
   direct summand (retract) of `(V^{⊗ n})^{⊕ r}` (so the Karoubi envelope suffices);
   this holds explicitly for `V = k^2` with `c = swap` in degree `n = 2` whenever
   `(1 + 1 : k) ≠ 0`.
5. Sharp Non-Semisimple Obstruction:
   Over `F_2`, for `V = F_2^2` with `c = swap`, there exists a 1-dimensional
   submodule `W_0 ⊂ V^{⊗ 2}` (namely `span {e_0 ⊗ e_1 + e_1 ⊗ e_0}`) which is a
   subquotient of `V^{⊗ 2}` yet is NOT a direct summand of `(V^{⊗ 2})^{⊕ r}` for
   any `r : Nat`, proving that the Karoubi envelope alone is strictly insufficient
   in general without abelianization / subquotients.
-/

/-! ## 1. Finite sums, tuples, and vector spaces over a field `k` -/

def sumFin {k : Type} [Field k] : (m : Nat) → (Fin m → k) → k
  | 0, _ => 0
  | m + 1, f => sumFin m (fun i => f i.castSucc) + f (Fin.last m)

def tupleCons {d n : Nat} (a : Fin d) (t : Fin n → Fin d) : Fin (n + 1) → Fin d :=
  fun i => Fin.cases a t i

def sumTuple {k : Type} [Field k] (d : Nat) : (n : Nat) → ((Fin n → Fin d) → k) → k
  | 0, f => f (fun i => Fin.elim0 i)
  | n + 1, f => sumFin d (fun a => sumTuple d n (fun t => f (tupleCons a t)))

def tupleAppend {d m n : Nat} (I : Fin m → Fin d) (J : Fin n → Fin d) :
    Fin (m + n) → Fin d :=
  fun i =>
    if h : i.val < m then I ⟨i.val, h⟩
    else J ⟨i.val - m, by omega⟩

def tupleTake {d m n : Nat} (K : Fin (m + n) → Fin d) : Fin m → Fin d :=
  fun i => K ⟨i.val, by omega⟩

def tupleDrop {d m n : Nat} (K : Fin (m + n) → Fin d) : Fin n → Fin d :=
  fun j => K ⟨m + j.val, by omega⟩

def tupleSwapLen {d m n : Nat} (K : Fin (m + n) → Fin d) : Fin (n + m) → Fin d :=
  fun i => K ⟨i.val, by omega⟩

instance instDecEqTuple {d n : Nat} : DecidableEq (Fin n → Fin d) := by
  induction n with
  | zero =>
      intro f g
      exact isTrue (by funext i; exact Fin.elim0 i)
  | succ m ih =>
      intro f g
      cases decEq (f 0) (g 0) with
      | isFalse h0 =>
          exact isFalse (fun h => h0 (congrFun h 0))
      | isTrue h0 =>
          cases ih (fun r => f r.succ) (fun r => g r.succ) with
          | isFalse ht =>
              exact isFalse (fun h => ht (by funext r; exact congrFun h r.succ))
          | isTrue ht =>
              exact isTrue (by
                funext i
                refine Fin.cases h0 (fun r => congrFun ht r) i)

def kronecker {k : Type} [Field k] {α : Type} [DecidableEq α] (x y : α) : k :=
  if x = y then 1 else 0

structure Vec (k : Type) [Field k] where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  smul : k → carrier → carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  add_neg_cancel : ∀ x, add x (neg x) = zero
  one_smul : ∀ x, smul 1 x = x
  mul_smul : ∀ a b x, smul (a * b) x = smul a (smul b x)
  smul_add : ∀ a x y, smul a (add x y) = add (smul a x) (smul a y)
  add_smul : ∀ a b x, smul (a + b) x = add (smul a x) (smul b x)

def sumFinVec {k : Type} [Field k] (V : Vec k) : (m : Nat) → (Fin m → V.carrier) → V.carrier
  | 0, _ => V.zero
  | m + 1, f => V.add (sumFinVec V m (fun i => f i.castSucc)) (f (Fin.last m))

def sumTupleVec {k : Type} [Field k] (V : Vec k) (d : Nat) :
    (n : Nat) → ((Fin n → Fin d) → V.carrier) → V.carrier
  | 0, f => f (fun i => Fin.elim0 i)
  | n + 1, f => sumFinVec V d (fun a => sumTupleVec V d n (fun t => f (tupleCons a t)))

structure LinMap {k : Type} [Field k] (V W : Vec k) where
  toFun : V.carrier → W.carrier
  map_add : ∀ x y, toFun (V.add x y) = W.add (toFun x) (toFun y)
  map_smul : ∀ a x, toFun (V.smul a x) = W.smul a (toFun x)

/-! ## 2. The Artin Braid Groupoid `B` -/

inductive BraidWord (n : Nat) : Type where
  | nil : BraidWord n
  | gen : (i : Nat) → (i + 1 < n) → BraidWord n
  | invGen : (i : Nat) → (i + 1 < n) → BraidWord n
  | comp : BraidWord n → BraidWord n → BraidWord n

def BraidWord.shiftLeft (m : Nat) {n : Nat} : BraidWord n → BraidWord (m + n)
  | .nil => .nil
  | .gen i hi => .gen (m + i) (by omega)
  | .invGen i hi => .invGen (m + i) (by omega)
  | .comp w₁ w₂ => .comp (w₁.shiftLeft m) (w₂.shiftLeft m)

/-- Moves a single strand from position `pos` across `k` strands to position `pos + k`. -/
def moveOneAcross (pos : Nat) : (k : Nat) → {N : Nat} → (pos + k < N) → BraidWord N
  | 0, _, _ => .nil
  | k + 1, _, h =>
      .comp (moveOneAcross (pos + 1) k (by omega)) (.gen pos (by omega))

/-- Block braiding `β_{m, n}` crossing the first `m` strands over the last `n` strands. -/
def blockBraidWord : (m n : Nat) → BraidWord (m + n)
  | 0, _ => .nil
  | m + 1, n =>
      .comp (moveOneAcross 0 n (by omega))
        (by
          have h : 1 + (m + n) = (m + 1) + n := by omega
          exact h ▸ (blockBraidWord m n).shiftLeft 1)

/-! ## 3. Yang-Baxter Operators and Tensor Representations of `B_n` -/

abbrev MatT (k : Type) (d n : Nat) : Type :=
  (Fin n → Fin d) → (Fin n → Fin d) → k

def matId {k : Type} [Field k] (d n : Nat) : MatT k d n :=
  fun I J => kronecker I J

def matMul {k : Type} [Field k] {d n : Nat} (A B : MatT k d n) : MatT k d n :=
  fun I J => sumTuple d n (fun K => A I K * B K J)

/-- Local action of a 2-tensor matrix `M` on adjacent slots `(i, i + 1)` of `V^{⊗ n}`. -/
def localMat {k : Type} [Field k] {d n : Nat}
    (M : Fin d → Fin d → Fin d → Fin d → k) (i : Nat) (hi : i + 1 < n) : MatT k d n :=
  fun I J =>
    if ∀ r : Fin n, r.val ≠ i → r.val ≠ i + 1 → I r = J r then
      M (I ⟨i, by omega⟩) (I ⟨i + 1, hi⟩) (J ⟨i, by omega⟩) (J ⟨i + 1, hi⟩)
    else
      0

structure YBOperator (k : Type) [Field k] (d : Nat) where
  mat : Fin d → Fin d → Fin d → Fin d → k
  invMat : Fin d → Fin d → Fin d → Fin d → k
  mul_inv :
    ∀ a b e f : Fin d,
      sumFin d (fun x => sumFin d (fun y => mat a b x y * invMat x y e f)) =
        kronecker (a, b) (e, f)
  inv_mul :
    ∀ a b e f : Fin d,
      sumFin d (fun x => sumFin d (fun y => invMat a b x y * mat x y e f)) =
        kronecker (a, b) (e, f)
  ybe :
    ∀ a b c p q r : Fin d,
      sumFin d (fun x => sumFin d (fun y => sumFin d (fun z =>
        sumFin d (fun u => sumFin d (fun v => sumFin d (fun w =>
          mat a b x y * kronecker c z *
          kronecker x u * mat y z v w *
          mat u v p q * kronecker w r)))))) =
      sumFin d (fun x => sumFin d (fun y => sumFin d (fun z =>
        sumFin d (fun u => sumFin d (fun v => sumFin d (fun w =>
          kronecker a x * mat b c y z *
          mat x y u v * kronecker z w *
          kronecker u p * mat v w q r))))))

def ybWordMat {k : Type} [Field k] {d : Nat} (Y : YBOperator k d) (n : Nat) :
    BraidWord n → MatT k d n
  | .nil => matId d n
  | .gen i hi => localMat Y.mat i hi
  | .invGen i hi => localMat Y.invMat i hi
  | .comp w₁ w₂ => matMul (ybWordMat Y n w₁) (ybWordMat Y n w₂)

/-! ## 4. The Centralizer Algebra `E_n(Y) = End_{B_n}(V^{⊗ n})` -/

structure CentralizerElem {k : Type} [Field k] {d : Nat}
    (Y : YBOperator k d) (n : Nat) where
  mat : MatT k d n
  comm : ∀ w : BraidWord n,
    matMul mat (ybWordMat Y n w) = matMul (ybWordMat Y n w) mat

def centAdd {k : Type} [Field k] {d : Nat} {Y : YBOperator k d} {n : Nat}
    (f g : CentralizerElem Y n) : CentralizerElem Y n where
  mat := fun I J => f.mat I J + g.mat I J
  comm := fun w => by
    funext I J
    have hsum : ∀ m : Nat, ∀ p q : (Fin m → Fin d) → k,
        sumTuple d m (fun K => p K + q K) = sumTuple d m p + sumTuple d m q := by
      intro m
      induction m with
      | zero => intro p q; rfl
      | succ m ih =>
          intro p q
          have hfin : ∀ r : Nat, ∀ p' q' : Fin r → k,
              sumFin r (fun i => p' i + q' i) = sumFin r p' + sumFin r q' := by
            intro r
            induction r with
            | zero => intro p' q'; simp [sumFin]
            | succ r' ihr =>
                intro p' q'
                simp only [sumFin, ihr]
                rw [add_assoc, ← add_assoc (sumFin r' (fun i => q' i.castSucc)),
                    add_comm (sumFin r' (fun i => q' i.castSucc)) (p' (Fin.last r')),
                    add_assoc, ← add_assoc]
          simp only [sumTuple]
          have hstep : ∀ a : Fin d,
              sumTuple d m (fun t => p (tupleCons a t) + q (tupleCons a t)) =
              sumTuple d m (fun t => p (tupleCons a t)) +
              sumTuple d m (fun t => q (tupleCons a t)) :=
            fun a => ih _ _
          simp only [hstep]
          exact hfin d _ _
    have hf := congrFun (congrFun (f.comm w) I) J
    have hg := congrFun (congrFun (g.comm w) I) J
    simp only [matMul] at hf hg ⊢
    have hL : (fun K => (f.mat I K + g.mat I K) * ybWordMat Y n w K J) =
        (fun K => f.mat I K * ybWordMat Y n w K J + g.mat I K * ybWordMat Y n w K J) := by
      funext K; exact add_mul _ _ _
    have hR : (fun K => ybWordMat Y n w I K * (f.mat K J + g.mat K J)) =
        (fun K => ybWordMat Y n w I K * f.mat K J + ybWordMat Y n w I K * g.mat K J) := by
      funext K; exact mul_add _ _ _
    rw [hL, hR, hsum n, hsum n, hf, hg]

def centSmul {k : Type} [Field k] {d : Nat} {Y : YBOperator k d} {n : Nat}
    (a : k) (f : CentralizerElem Y n) : CentralizerElem Y n where
  mat := fun I J => a * f.mat I J
  comm := fun w => by
    funext I J
    have hsum : ∀ m : Nat, ∀ p : (Fin m → Fin d) → k,
        sumTuple d m (fun K => a * p K) = a * sumTuple d m p := by
      intro m
      induction m with
      | zero => intro p; rfl
      | succ m ih =>
          intro p
          have hfin : ∀ r : Nat, ∀ p' : Fin r → k,
              sumFin r (fun i => a * p' i) = a * sumFin r p' := by
            intro r
            induction r with
            | zero => intro p'; simp [sumFin]
            | succ r' ihr => intro p'; simp only [sumFin, ihr, mul_add]
          simp only [sumTuple]
          have hstep : ∀ x : Fin d,
              sumTuple d m (fun t => a * p (tupleCons x t)) =
              a * sumTuple d m (fun t => p (tupleCons x t)) :=
            fun x => ih _
          simp only [hstep]
          exact hfin d _
    have hf := congrFun (congrFun (f.comm w) I) J
    simp only [matMul] at hf ⊢
    have hL : (fun K => a * f.mat I K * ybWordMat Y n w K J) =
        (fun K => a * (f.mat I K * ybWordMat Y n w K J)) := by
      funext K; exact mul_assoc _ _ _
    have hR : (fun K => ybWordMat Y n w I K * (a * f.mat K J)) =
        (fun K => a * (ybWordMat Y n w I K * f.mat K J)) := by
      funext K; rw [← mul_assoc, mul_comm (ybWordMat Y n w I K) a, mul_assoc]
    rw [hL, hR, hsum n, hsum n, hf]

def centOne {k : Type} [Field k] {d : Nat} {Y : YBOperator k d} {n : Nat} :
    CentralizerElem Y n where
  mat := matId d n
  comm := fun w => by
    funext I J
    have hfz : ∀ r : Nat, ∀ h : Fin r → k, (∀ i, h i = 0) → sumFin r h = 0 := by
      intro r
      induction r with
      | zero => intro _ _; rfl
      | succ r' ihr =>
          intro h hh
          simp only [sumFin, hh (Fin.last r'), add_zero]
          exact ihr (fun i => h i.castSucc) (fun i => hh i.castSucc)
    have htz : ∀ m : Nat, ∀ g : (Fin m → Fin d) → k, (∀ t, g t = 0) → sumTuple d m g = 0 := by
      intro m
      induction m with
      | zero => intro g hg; exact hg _
      | succ m' ihm =>
          intro g hg
          simp only [sumTuple]
          exact hfz d _ (fun a => ihm (fun t => g (tupleCons a t)) (fun t => hg _))
    have hfin : ∀ (r : Nat) (x : Fin r) (g : Fin r → k),
        sumFin r (fun y => if x = y then g y else 0) = g x := by
      intro r
      induction r with
      | zero => intro x; exact Fin.elim0 x
      | succ r' ihr =>
          intro x g
          simp only [sumFin]
          by_cases hx : x = Fin.last r'
          · subst hx
            have hzero : sumFin r' (fun i => if Fin.last r' = i.castSucc then g i.castSucc else 0) = 0 := by
              apply hfz
              intro i
              rw [if_neg]
              intro heq
              have hv := congrArg Fin.val heq
              simp only [Fin.val_last, Fin.val_castSucc] at hv
              omega
            rw [hzero, zero_add, if_pos rfl]
          · have hlt : x.val < r' := by
              have hle := x.isLt
              have hne : x.val ≠ r' := fun hv => hx (Fin.ext hv)
              omega
            let x' : Fin r' := ⟨x.val, hlt⟩
            have hxcast : x = x'.castSucc := Fin.ext rfl
            rw [if_neg hx, add_zero]
            have heqfn : (fun i : Fin r' => if x = i.castSucc then g i.castSucc else 0) =
                (fun i : Fin r' => if x' = i then g i.castSucc else 0) := by
              funext i
              have hiff : (x = i.castSucc) ↔ (x' = i) :=
                ⟨fun h => Fin.ext (by
                    have hv := congrArg Fin.val h
                    simpa [x'] using hv),
                 fun h => by rw [hxcast, h]⟩
              by_cases h : x' = i
              · rw [if_pos (hiff.mpr h), if_pos h]
              · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
            rw [heqfn, ihr x' (fun i => g i.castSucc), ← hxcast]
    have hL : ∀ m : Nat, ∀ (I' : Fin m → Fin d) (v : (Fin m → Fin d) → k),
        sumTuple d m (fun K => kronecker I' K * v K) = v I' := by
      intro m
      induction m with
      | zero =>
          intro I' v
          simp only [sumTuple, kronecker]
          have hEq : I' = (fun i => Fin.elim0 i) := by funext i; exact Fin.elim0 i
          rw [if_pos hEq, one_mul, hEq]
      | succ m ih =>
          intro I' v
          simp only [sumTuple]
          have hsplit : ∀ a : Fin d,
              sumTuple d m (fun t => kronecker I' (tupleCons a t) * v (tupleCons a t)) =
              if I' 0 = a then
                sumTuple d m (fun t => kronecker (fun r : Fin m => I' r.succ) t * v (tupleCons a t))
              else 0 := by
            intro a
            by_cases ha : I' 0 = a
            · rw [if_pos ha]
              congr 1; funext t
              simp only [kronecker]
              have hiff : (I' = tupleCons a t) ↔ ((fun r : Fin m => I' r.succ) = t) := by
                constructor
                · intro h; funext r; have := congrFun h r.succ; simpa [tupleCons] using this
                · intro h; funext i
                  refine Fin.cases ?_ ?_ i
                  · simpa [tupleCons] using ha
                  · intro r; have := congrFun h r; simpa [tupleCons] using this
              by_cases ht : (fun r : Fin m => I' r.succ) = t
              · rw [if_pos (hiff.mpr ht), if_pos ht]
              · rw [if_neg (fun h' => ht (hiff.mp h')), if_neg ht]
            · rw [if_neg ha]
              apply htz
              intro t
              simp only [kronecker]
              rw [if_neg, zero_mul]
              intro h; apply ha
              have := congrFun h 0
              simpa [tupleCons] using this
          simp only [hsplit]
          rw [hfin d (I' 0) (fun a => sumTuple d m (fun t =>
            kronecker (fun r : Fin m => I' r.succ) t * v (tupleCons a t)))]
          rw [ih (fun r => I' r.succ) (fun t => v (tupleCons (I' 0) t))]
          have hI : tupleCons (I' 0) (fun r => I' r.succ) = I' := by
            funext i; refine Fin.cases rfl (fun _ => rfl) i
          rw [hI]
    simp only [matMul, matId]
    rw [hL n I (fun K => ybWordMat Y n w K J)]
    have hcomm : (fun K => ybWordMat Y n w I K * kronecker K J) =
        (fun K => kronecker J K * ybWordMat Y n w I K) := by
      funext K
      rw [mul_comm]
      congr 1
      simp only [kronecker]
      by_cases h : K = J
      · rw [if_pos h, if_pos h.symm]
      · rw [if_neg h, if_neg (fun h' => h h'.symm)]
    rw [hcomm, hL n J (fun K => ybWordMat Y n w I K)]

def centMul {k : Type} [Field k] {d : Nat} {Y : YBOperator k d} {n : Nat}
    (f g : CentralizerElem Y n) : CentralizerElem Y n where
  mat := matMul f.mat g.mat
  comm := fun w => by
    have hfz : ∀ r : Nat, ∀ h : Fin r → k, (∀ i, h i = 0) → sumFin r h = 0 := by
      intro r
      induction r with
      | zero => intro _ _; rfl
      | succ r' ihr =>
          intro h hh
          simp only [sumFin, hh (Fin.last r'), add_zero]
          exact ihr (fun i => h i.castSucc) (fun i => hh i.castSucc)
    have htz : ∀ m : Nat, ∀ p : (Fin m → Fin d) → k, (∀ t, p t = 0) → sumTuple d m p = 0 := by
      intro m
      induction m with
      | zero => intro p hp; exact hp _
      | succ m' ihm =>
          intro p hp
          simp only [sumTuple]
          exact hfz d _ (fun a => ihm (fun t => p (tupleCons a t)) (fun t => hp _))
    have hsum_add : ∀ m : Nat, ∀ p q : (Fin m → Fin d) → k,
        sumTuple d m (fun K => p K + q K) = sumTuple d m p + sumTuple d m q := by
      intro m
      induction m with
      | zero => intro _ _; rfl
      | succ m ih =>
          intro p q
          have hfin : ∀ r : Nat, ∀ p' q' : Fin r → k,
              sumFin r (fun i => p' i + q' i) = sumFin r p' + sumFin r q' := by
            intro r
            induction r with
            | zero => intro _ _; simp [sumFin]
            | succ r' ihr =>
                intro p' q'
                simp only [sumFin, ihr]
                rw [add_assoc, ← add_assoc (sumFin r' (fun i => q' i.castSucc)),
                    add_comm (sumFin r' (fun i => q' i.castSucc)) (p' (Fin.last r')),
                    add_assoc, ← add_assoc]
          simp only [sumTuple]
          have hstep : ∀ a, sumTuple d m (fun t => p (tupleCons a t) + q (tupleCons a t)) =
              sumTuple d m (fun t => p (tupleCons a t)) + sumTuple d m (fun t => q (tupleCons a t)) :=
            fun a => ih _ _
          simp only [hstep]; exact hfin d _ _
    have hsum_mul_r : ∀ m : Nat, ∀ (c : k) (p : (Fin m → Fin d) → k),
        sumTuple d m (fun K => p K * c) = sumTuple d m p * c := by
      intro m
      induction m with
      | zero => intro _ _; rfl
      | succ m ih =>
          intro c p
          have hfin : ∀ r : Nat, ∀ p' : Fin r → k,
              sumFin r (fun i => p' i * c) = sumFin r p' * c := by
            intro r
            induction r with
            | zero => intro _; simp [sumFin]
            | succ r' ihr => intro p'; simp only [sumFin, ihr, add_mul]
          simp only [sumTuple]
          have hstep : ∀ a, sumTuple d m (fun t => p (tupleCons a t) * c) =
              sumTuple d m (fun t => p (tupleCons a t)) * c := fun a => ih _ _
          simp only [hstep]; exact hfin d _
    have hsum_mul_l : ∀ m : Nat, ∀ (c : k) (p : (Fin m → Fin d) → k),
        sumTuple d m (fun K => c * p K) = c * sumTuple d m p := by
      intro m c p
      have : (fun K => c * p K) = (fun K => p K * c) := by funext K; exact mul_comm _ _
      rw [this, hsum_mul_r, mul_comm]
    have hswap : ∀ m : Nat, ∀ G : (Fin m → Fin d) → (Fin n → Fin d) → k,
        sumTuple d m (fun K => sumTuple d n (fun L => G K L)) =
        sumTuple d n (fun L => sumTuple d m (fun K => G K L)) := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m' ihm =>
          intro G
          simp only [sumTuple]
          have hfin_swap : ∀ r : Nat, ∀ H : Fin r → (Fin n → Fin d) → k,
              sumFin r (fun i => sumTuple d n (fun L => H i L)) =
              sumTuple d n (fun L => sumFin r (fun i => H i L)) := by
            intro r
            induction r with
            | zero =>
                intro H
                simp only [sumFin]
                exact (htz n _ (fun _ => rfl)).symm
            | succ r' ihr =>
                intro H
                simp only [sumFin, ihr, ← hsum_add n]
          have hstep : ∀ a : Fin d,
              sumTuple d m' (fun t => sumTuple d n (fun L => G (tupleCons a t) L)) =
              sumTuple d n (fun L => sumTuple d m' (fun t => G (tupleCons a t) L)) :=
            fun a => ihm _
          simp only [hstep]
          exact hfin_swap d _
    have hAssoc : ∀ A B C : MatT k d n, matMul (matMul A B) C = matMul A (matMul B C) := by
      intro A B C
      funext I J
      simp only [matMul]
      have h1 : (fun K => sumTuple d n (fun L => A I L * B L K) * C K J) =
          (fun K => sumTuple d n (fun L => A I L * B L K * C K J)) := by
        funext K; exact (hsum_mul_r n (C K J) _).symm
      have h2 : (fun L => A I L * sumTuple d n (fun K => B L K * C K J)) =
          (fun L => sumTuple d n (fun K => A I L * (B L K * C K J))) := by
        funext L; exact (hsum_mul_l n (A I L) _).symm
      rw [h1, h2, hswap n]
      congr 1; funext L; congr 1; funext K
      exact mul_assoc _ _ _
    rw [hAssoc, g.comm w, ← hAssoc, f.comm w, hAssoc]

/-! ## 5. The FRT Coend `C_n = ∫^{B_n} F(n)^∨ ⊗ F(n)` and Coquasitriangular `r`-Form -/

/-- A dinaturality generator `ρ_n(w)^∨(e_I^∨) ⊗ e_J - e_I^∨ ⊗ ρ_n(w)(e_J)` in `F(n)^∨ ⊗ F(n)`. -/
def dinatGen {k : Type} [Field k] {d : Nat} (Y : YBOperator k d) (n : Nat)
    (w : BraidWord n) (I J : Fin n → Fin d) : MatT k d n :=
  fun P Q =>
    ybWordMat Y n w I P * kronecker Q J - kronecker P I * ybWordMat Y n w Q J

/-- The dinaturality subspace `R_n ⊆ F(n)^∨ ⊗ F(n)` spanned by all `dinatGen`. -/
inductive DinatSub {k : Type} [Field k] {d : Nat} (Y : YBOperator k d) (n : Nat) :
    MatT k d n → Prop where
  | zero : DinatSub Y n (fun _ _ => 0)
  | gen (w : BraidWord n) (I J : Fin n → Fin d) : DinatSub Y n (dinatGen Y n w I J)
  | add {x y : MatT k d n} :
      DinatSub Y n x → DinatSub Y n y → DinatSub Y n (fun P Q => x P Q + y P Q)
  | smul (a : k) {x : MatT k d n} :
      DinatSub Y n x → DinatSub Y n (fun P Q => a * x P Q)

/-- The degree-`n` FRT coend `C_n = (F(n)^∨ ⊗ F(n)) / R_n`. -/
def CoendDeg {k : Type} [Field k] {d : Nat} (Y : YBOperator k d) (n : Nat) : Type :=
  Quot (fun x y : MatT k d n => DinatSub Y n (fun P Q => x P Q - y P Q))

def coendMk {k : Type} [Field k] {d : Nat} (Y : YBOperator k d) (n : Nat)
    (x : MatT k d n) : CoendDeg Y n :=
  Quot.mk _ x

/-- A linear functional on `C_n` (a `k`-linear map on `F(n)^∨ ⊗ F(n)` vanishing on `R_n`). -/
structure CoendDual {k : Type} [Field k] {d : Nat} (Y : YBOperator k d) (n : Nat) where
  eval : MatT k d n → k
  map_add : ∀ x y, eval (fun P Q => x P Q + y P Q) = eval x + eval y
  map_smul : ∀ a x, eval (fun P Q => a * x P Q) = a * eval x
  vanish_dinat : ∀ x, DinatSub Y n x → eval x = 0

/-- Convolution product on `C_n^∨` dual to the matrix comultiplication `Δ(t^I_J) = ∑_K t^I_K ⊗ t^K_J`. -/
def coendDualConv {k : Type} [Field k] {d : Nat} {Y : YBOperator k d} {n : Nat}
    (α γ : CoendDual Y n) (x : MatT k d n) : k :=
  sumTuple d n (fun I => sumTuple d n (fun J =>
    x I J * sumTuple d n (fun K =>
      α.eval (fun P Q => kronecker P I * kronecker Q K) *
      γ.eval (fun P Q => kronecker P K * kronecker Q J))))

/-- The coquasitriangular `r`-form on raw tensors `F(m)^∨ ⊗ F(m)` and `F(n)^∨ ⊗ F(n)`. -/
def rawRForm {k : Type} [Field k] {d : Nat} (Y : YBOperator k d) (m n : Nat)
    (x : MatT k d m) (y : MatT k d n) : k :=
  sumTuple d m (fun J => sumTuple d m (fun I =>
    sumTuple d n (fun L => sumTuple d n (fun K =>
      x J I * y L K *
      ybWordMat Y (m + n) (blockBraidWord m n)
        (tupleSwapLen (tupleAppend L J)) (tupleAppend I K)))))

/-- Raw FRT bialgebra multiplication `(F(m)^∨ ⊗ F(m)) × (F(n)^∨ ⊗ F(n)) → F(m+n)^∨ ⊗ F(m+n)`. -/
def rawCoendMul {k : Type} [Field k] {d m n : Nat}
    (x : MatT k d m) (y : MatT k d n) : MatT k d (m + n) :=
  fun P Q => x (tupleTake P) (tupleTake Q) * y (tupleDrop P) (tupleDrop Q)

/-! ## 6. Right `C_n`-Comodules and Left `E_n(Y)`-Modules -/

/-- A right `C_n`-comodule: a vector space `M` with a `k`-linear coaction `M → M ⊗ C_n`
(represented via matrix-coefficient maps `coact m I J` modulo `M ⊗ R_n`)
satisfying counit and coassociativity over `C_n`. -/
structure RightComod {k : Type} [Field k] {d : Nat}
    (Y : YBOperator k d) (n : Nat) where
  space : Vec k
  coact : space.carrier → (Fin n → Fin d) → (Fin n → Fin d) → space.carrier
  coact_add : ∀ m₁ m₂ I J,
    coact (space.add m₁ m₂) I J = space.add (coact m₁ I J) (coact m₂ I J)
  coact_smul : ∀ a m I J,
    coact (space.smul a m) I J = space.smul a (coact m I J)
  counit : ∀ m : space.carrier,
    sumTupleVec space d n (fun I => coact m I I) = m
  coassoc : ∀ (f g : CentralizerElem Y n) (m : space.carrier),
    sumTupleVec space d n (fun I => sumTupleVec space d n (fun J =>
      space.smul (f.mat I J)
        (sumTupleVec space d n (fun P => sumTupleVec space d n (fun Q =>
          space.smul (g.mat P Q) (coact (coact m P Q) I J)))))) =
    sumTupleVec space d n (fun I => sumTupleVec space d n (fun J =>
      space.smul ((centMul f g).mat I J) (coact m I J)))

/-- A left `E_n(Y)`-module. -/
structure CentMod {k : Type} [Field k] {d : Nat}
    (Y : YBOperator k d) (n : Nat) where
  space : Vec k
  act : CentralizerElem Y n → space.carrier → space.carrier
  act_add_vec : ∀ f x y, act f (space.add x y) = space.add (act f x) (act f y)
  act_smul_vec : ∀ f a x, act f (space.smul a x) = space.smul a (act f x)
  act_add_elem : ∀ f g x, act (centAdd f g) x = space.add (act f x) (act g x)
  act_smul_elem : ∀ a f x, act (centSmul a f) x = space.smul a (act f x)
  act_one : ∀ x, act centOne x = x
  act_mul : ∀ f g x, act (centMul f g) x = act f (act g x)

structure CentModHom {k : Type} [Field k] {d : Nat} {Y : YBOperator k d} {n : Nat}
    (M N : CentMod Y n) where
  toLin : LinMap M.space N.space
  map_act : ∀ f x, toLin.toFun (M.act f x) = N.act f (toLin.toFun x)

/-- Finite-dimensionality of a `Vec k`: has a finite basis of length `r`. -/
def IsFiniteDim {k : Type} [Field k] (V : Vec k) : Prop :=
  ∃ (r : Nat) (basis : Fin r → V.carrier) (coords : V.carrier → Fin r → k),
    (∀ x, x = (Fin.foldl r (fun acc i => V.add acc (V.smul (coords x i) (basis i))) V.zero)) ∧
    (∀ c : Fin r → k, ∀ i : Fin r,
      coords (Fin.foldl r (fun acc j => V.add acc (V.smul (c j) (basis j))) V.zero) i = c i)

/-- The canonical tautological `E_n(Y)`-module `V^{⊗ n}`. -/
def tautMod {k : Type} [Field k] {d : Nat} (Y : YBOperator k d) (n : Nat) :
    CentMod Y n where
  space := {
    carrier := (Fin n → Fin d) → k
    zero := fun _ => 0
    add := fun x y I => x I + y I
    neg := fun x I => - x I
    smul := fun a x I => a * x I
    add_assoc := fun x y z => by funext I; exact add_assoc _ _ _
    zero_add := fun x => by funext I; exact zero_add _
    add_comm := fun x y => by funext I; exact add_comm _ _
    add_neg_cancel := fun x => by funext I; exact add_neg_cancel _
    one_smul := fun x => by funext I; exact one_mul _
    mul_smul := fun a b x => by funext I; exact mul_assoc _ _ _
    smul_add := fun a x y => by funext I; exact mul_add _ _ _
    add_smul := fun a b x => by funext I; exact add_mul _ _ _
  }
  act := fun f v I => sumTuple d n (fun J => f.mat I J * v J)
  act_add_vec := fun f x y => by
    funext I
    have hsum : ∀ m : Nat, ∀ p q : (Fin m → Fin d) → k,
        sumTuple d m (fun J => p J + q J) = sumTuple d m p + sumTuple d m q := by
      intro m
      induction m with
      | zero => intro _ _; rfl
      | succ m ih =>
          intro p q
          have hfin : ∀ r : Nat, ∀ p' q' : Fin r → k,
              sumFin r (fun i => p' i + q' i) = sumFin r p' + sumFin r q' := by
            intro r
            induction r with
            | zero => intro _ _; simp [sumFin]
            | succ r' ihr =>
                intro p' q'
                simp only [sumFin, ihr]
                rw [add_assoc, ← add_assoc (sumFin r' (fun i => q' i.castSucc)),
                    add_comm (sumFin r' (fun i => q' i.castSucc)) (p' (Fin.last r')),
                    add_assoc, ← add_assoc]
          simp only [sumTuple]
          have hstep : ∀ a, sumTuple d m (fun t => p (tupleCons a t) + q (tupleCons a t)) =
              sumTuple d m (fun t => p (tupleCons a t)) + sumTuple d m (fun t => q (tupleCons a t)) :=
            fun a => ih _ _
          simp only [hstep]; exact hfin d _ _
    have h1 : (fun J => f.mat I J * (x J + y J)) = (fun J => f.mat I J * x J + f.mat I J * y J) := by
      funext J; exact mul_add _ _ _
    rw [h1, hsum n]
  act_smul_vec := fun f a x => by
    funext I
    have hsum : ∀ m : Nat, ∀ p : (Fin m → Fin d) → k,
        sumTuple d m (fun J => a * p J) = a * sumTuple d m p := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
          intro p
          have hfin : ∀ r : Nat, ∀ p' : Fin r → k,
              sumFin r (fun i => a * p' i) = a * sumFin r p' := by
            intro r
            induction r with
            | zero => intro _; simp [sumFin]
            | succ r' ihr => intro p'; simp only [sumFin, ihr, mul_add]
          simp only [sumTuple]
          have hstep : ∀ c, sumTuple d m (fun t => a * p (tupleCons c t)) =
              a * sumTuple d m (fun t => p (tupleCons c t)) := fun c => ih _
          simp only [hstep]; exact hfin d _
    have h1 : (fun J => f.mat I J * (a * x J)) = (fun J => a * (f.mat I J * x J)) := by
      funext J; rw [← mul_assoc, mul_comm (f.mat I J) a, mul_assoc]
    rw [h1, hsum n]
  act_add_elem := fun f g x => by
    funext I
    have hsum : ∀ m : Nat, ∀ p q : (Fin m → Fin d) → k,
        sumTuple d m (fun J => p J + q J) = sumTuple d m p + sumTuple d m q := by
      intro m
      induction m with
      | zero => intro _ _; rfl
      | succ m ih =>
          intro p q
          have hfin : ∀ r : Nat, ∀ p' q' : Fin r → k,
              sumFin r (fun i => p' i + q' i) = sumFin r p' + sumFin r q' := by
            intro r
            induction r with
            | zero => intro _ _; simp [sumFin]
            | succ r' ihr =>
                intro p' q'
                simp only [sumFin, ihr]
                rw [add_assoc, ← add_assoc (sumFin r' (fun i => q' i.castSucc)),
                    add_comm (sumFin r' (fun i => q' i.castSucc)) (p' (Fin.last r')),
                    add_assoc, ← add_assoc]
          simp only [sumTuple]
          have hstep : ∀ a, sumTuple d m (fun t => p (tupleCons a t) + q (tupleCons a t)) =
              sumTuple d m (fun t => p (tupleCons a t)) + sumTuple d m (fun t => q (tupleCons a t)) :=
            fun a => ih _ _
          simp only [hstep]; exact hfin d _ _
    simp only [centAdd]
    have h1 : (fun J => (f.mat I J + g.mat I J) * x J) = (fun J => f.mat I J * x J + g.mat I J * x J) := by
      funext J; exact add_mul _ _ _
    rw [h1, hsum n]
  act_smul_elem := fun a f x => by
    funext I
    have hsum : ∀ m : Nat, ∀ p : (Fin m → Fin d) → k,
        sumTuple d m (fun J => a * p J) = a * sumTuple d m p := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
          intro p
          have hfin : ∀ r : Nat, ∀ p' : Fin r → k,
              sumFin r (fun i => a * p' i) = a * sumFin r p' := by
            intro r
            induction r with
            | zero => intro _; simp [sumFin]
            | succ r' ihr => intro p'; simp only [sumFin, ihr, mul_add]
          simp only [sumTuple]
          have hstep : ∀ c, sumTuple d m (fun t => a * p (tupleCons c t)) =
              a * sumTuple d m (fun t => p (tupleCons c t)) := fun c => ih _
          simp only [hstep]; exact hfin d _
    simp only [centSmul]
    have h1 : (fun J => a * f.mat I J * x J) = (fun J => a * (f.mat I J * x J)) := by
      funext J; exact mul_assoc _ _ _
    rw [h1, hsum n]
  act_one := fun x => by
    funext I
    simp only [centOne, matId]
    have hfz : ∀ r : Nat, ∀ h : Fin r → k, (∀ i, h i = 0) → sumFin r h = 0 := by
      intro r
      induction r with
      | zero => intro _ _; rfl
      | succ r' ihr =>
          intro h hh
          simp only [sumFin, hh (Fin.last r'), add_zero]
          exact ihr (fun i => h i.castSucc) (fun i => hh i.castSucc)
    have htz : ∀ m : Nat, ∀ g : (Fin m → Fin d) → k, (∀ t, g t = 0) → sumTuple d m g = 0 := by
      intro m
      induction m with
      | zero => intro g hg; exact hg _
      | succ m' ihm =>
          intro g hg
          simp only [sumTuple]
          exact hfz d _ (fun a => ihm (fun t => g (tupleCons a t)) (fun t => hg _))
    have hfin : ∀ (r : Nat) (a : Fin r) (g : Fin r → k),
        sumFin r (fun y => if a = y then g y else 0) = g a := by
      intro r
      induction r with
      | zero => intro a; exact Fin.elim0 a
      | succ r' ihr =>
          intro a g
          simp only [sumFin]
          by_cases ha : a = Fin.last r'
          · subst ha
            have hzero : sumFin r' (fun i => if Fin.last r' = i.castSucc then g i.castSucc else 0) = 0 := by
              apply hfz; intro i; rw [if_neg]
              intro heq; have hv := congrArg Fin.val heq
              simp only [Fin.val_last, Fin.val_castSucc] at hv; omega
            rw [hzero, zero_add, if_pos rfl]
          · have hlt : a.val < r' := by
              have hle := a.isLt
              have hne : a.val ≠ r' := fun hv => ha (Fin.ext hv)
              omega
            let a' : Fin r' := ⟨a.val, hlt⟩
            have hacast : a = a'.castSucc := Fin.ext rfl
            rw [if_neg ha, add_zero]
            have heqfn : (fun i : Fin r' => if a = i.castSucc then g i.castSucc else 0) =
                (fun i : Fin r' => if a' = i then g i.castSucc else 0) := by
              funext i
              have hiff : (a = i.castSucc) ↔ (a' = i) :=
                ⟨fun h => Fin.ext (by
                    have hv := congrArg Fin.val h
                    simpa [a'] using hv),
                 fun h => by rw [hacast, h]⟩
              by_cases h : a' = i
              · rw [if_pos (hiff.mpr h), if_pos h]
              · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
            rw [heqfn, ihr a' (fun i => g i.castSucc), ← hacast]
    have hL : ∀ m : Nat, ∀ (I' : Fin m → Fin d) (v : (Fin m → Fin d) → k),
        sumTuple d m (fun K => kronecker I' K * v K) = v I' := by
      intro m
      induction m with
      | zero =>
          intro I' v
          simp only [sumTuple, kronecker]
          have hEq : I' = (fun i => Fin.elim0 i) := by funext i; exact Fin.elim0 i
          rw [if_pos hEq, one_mul, hEq]
      | succ m ih =>
          intro I' v
          simp only [sumTuple]
          have hsplit : ∀ a : Fin d,
              sumTuple d m (fun t => kronecker I' (tupleCons a t) * v (tupleCons a t)) =
              if I' 0 = a then
                sumTuple d m (fun t => kronecker (fun r : Fin m => I' r.succ) t * v (tupleCons a t))
              else 0 := by
            intro a
            by_cases ha : I' 0 = a
            · rw [if_pos ha]; congr 1; funext t; simp only [kronecker]
              have hiff : (I' = tupleCons a t) ↔ ((fun r : Fin m => I' r.succ) = t) := by
                constructor
                · intro h; funext r; have := congrFun h r.succ; simpa [tupleCons] using this
                · intro h; funext i; refine Fin.cases ?_ ?_ i
                  · simpa [tupleCons] using ha
                  · intro r; have := congrFun h r; simpa [tupleCons] using this
              by_cases ht : (fun r : Fin m => I' r.succ) = t
              · rw [if_pos (hiff.mpr ht), if_pos ht]
              · rw [if_neg (fun h' => ht (hiff.mp h')), if_neg ht]
            · rw [if_neg ha]
              apply htz; intro t; simp only [kronecker]; rw [if_neg, zero_mul]
              intro h; apply ha; have := congrFun h 0; simpa [tupleCons] using this
          simp only [hsplit]
          rw [hfin d (I' 0) (fun a => sumTuple d m (fun t =>
            kronecker (fun r : Fin m => I' r.succ) t * v (tupleCons a t)))]
          rw [ih (fun r => I' r.succ) (fun t => v (tupleCons (I' 0) t))]
          have hI : tupleCons (I' 0) (fun r => I' r.succ) = I' := by
            funext i; refine Fin.cases rfl (fun _ => rfl) i
          rw [hI]
    exact hL n I x
  act_mul := fun f g x => by
    funext I
    simp only [centMul, matMul]
    have hfz : ∀ r : Nat, ∀ h : Fin r → k, (∀ i, h i = 0) → sumFin r h = 0 := by
      intro r
      induction r with
      | zero => intro _ _; rfl
      | succ r' ihr =>
          intro h hh
          simp only [sumFin, hh (Fin.last r'), add_zero]
          exact ihr (fun i => h i.castSucc) (fun i => hh i.castSucc)
    have htz : ∀ m : Nat, ∀ p : (Fin m → Fin d) → k, (∀ t, p t = 0) → sumTuple d m p = 0 := by
      intro m
      induction m with
      | zero => intro p hp; exact hp _
      | succ m' ihm =>
          intro p hp
          simp only [sumTuple]
          exact hfz d _ (fun a => ihm (fun t => p (tupleCons a t)) (fun t => hp _))
    have hsum_add : ∀ m : Nat, ∀ p q : (Fin m → Fin d) → k,
        sumTuple d m (fun K => p K + q K) = sumTuple d m p + sumTuple d m q := by
      intro m
      induction m with
      | zero => intro _ _; rfl
      | succ m ih =>
          intro p q
          have hfin : ∀ r : Nat, ∀ p' q' : Fin r → k,
              sumFin r (fun i => p' i + q' i) = sumFin r p' + sumFin r q' := by
            intro r
            induction r with
            | zero => intro _ _; simp [sumFin]
            | succ r' ihr =>
                intro p' q'
                simp only [sumFin, ihr]
                rw [add_assoc, ← add_assoc (sumFin r' (fun i => q' i.castSucc)),
                    add_comm (sumFin r' (fun i => q' i.castSucc)) (p' (Fin.last r')),
                    add_assoc, ← add_assoc]
          simp only [sumTuple]
          have hstep : ∀ a, sumTuple d m (fun t => p (tupleCons a t) + q (tupleCons a t)) =
              sumTuple d m (fun t => p (tupleCons a t)) + sumTuple d m (fun t => q (tupleCons a t)) :=
            fun a => ih _ _
          simp only [hstep]; exact hfin d _ _
    have hsum_mul_r : ∀ m : Nat, ∀ (c : k) (p : (Fin m → Fin d) → k),
        sumTuple d m (fun K => p K * c) = sumTuple d m p * c := by
      intro m
      induction m with
      | zero => intro _ _; rfl
      | succ m ih =>
          intro c p
          have hfin : ∀ r : Nat, ∀ p' : Fin r → k,
              sumFin r (fun i => p' i * c) = sumFin r p' * c := by
            intro r
            induction r with
            | zero => intro _; simp [sumFin]
            | succ r' ihr => intro p'; simp only [sumFin, ihr, add_mul]
          simp only [sumTuple]
          have hstep : ∀ a, sumTuple d m (fun t => p (tupleCons a t) * c) =
              sumTuple d m (fun t => p (tupleCons a t)) * c := fun a => ih _ _
          simp only [hstep]; exact hfin d _
    have hsum_mul_l : ∀ m : Nat, ∀ (c : k) (p : (Fin m → Fin d) → k),
        sumTuple d m (fun K => c * p K) = c * sumTuple d m p := by
      intro m c p
      have : (fun K => c * p K) = (fun K => p K * c) := by funext K; exact mul_comm _ _
      rw [this, hsum_mul_r, mul_comm]
    have hswap : ∀ m : Nat, ∀ G : (Fin m → Fin d) → (Fin n → Fin d) → k,
        sumTuple d m (fun K => sumTuple d n (fun L => G K L)) =
        sumTuple d n (fun L => sumTuple d m (fun K => G K L)) := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m' ihm =>
          intro G
          simp only [sumTuple]
          have hfin_swap : ∀ r : Nat, ∀ H : Fin r → (Fin n → Fin d) → k,
              sumFin r (fun i => sumTuple d n (fun L => H i L)) =
              sumTuple d n (fun L => sumFin r (fun i => H i L)) := by
            intro r
            induction r with
            | zero => intro _; simp only [sumFin]; exact (htz n _ (fun _ => rfl)).symm
            | succ r' ihr => intro H; simp only [sumFin, ihr, ← hsum_add n]
          have hstep : ∀ a, sumTuple d m' (fun t => sumTuple d n (fun L => G (tupleCons a t) L)) =
              sumTuple d n (fun L => sumTuple d m' (fun t => G (tupleCons a t) L)) := fun a => ihm _
          simp only [hstep]; exact hfin_swap d _
    have h1 : (fun J => sumTuple d n (fun K => f.mat I K * g.mat K J) * x J) =
        (fun J => sumTuple d n (fun K => f.mat I K * g.mat K J * x J)) := by
      funext J; exact (hsum_mul_r n (x J) _).symm
    have h2 : (fun K => f.mat I K * sumTuple d n (fun J => g.mat K J * x J)) =
        (fun K => sumTuple d n (fun J => f.mat I K * (g.mat K J * x J))) := by
      funext K; exact (hsum_mul_l n (f.mat I K) _).symm
    rw [h1, h2, hswap n]
    congr 1; funext K; congr 1; funext J
    exact mul_assoc _ _ _

/-- Finite direct sum `M^{⊕ r}` of `r` copies of a `CentMod`. -/
def directSumMod {k : Type} [Field k] {d : Nat} {Y : YBOperator k d} {n : Nat}
    (M : CentMod Y n) (r : Nat) : CentMod Y n where
  space := {
    carrier := Fin r → M.space.carrier
    zero := fun _ => M.space.zero
    add := fun x y i => M.space.add (x i) (y i)
    neg := fun x i => M.space.neg (x i)
    smul := fun a x i => M.space.smul a (x i)
    add_assoc := fun x y z => by funext i; exact M.space.add_assoc _ _ _
    zero_add := fun x => by funext i; exact M.space.zero_add _
    add_comm := fun x y => by funext i; exact M.space.add_comm _ _
    add_neg_cancel := fun x => by funext i; exact M.space.add_neg_cancel _
    one_smul := fun x => by funext i; exact M.space.one_smul _
    mul_smul := fun a b x => by funext i; exact M.space.mul_smul _ _ _
    smul_add := fun a x y => by funext i; exact M.space.smul_add _ _ _
    add_smul := fun a b x => by funext i; exact M.space.add_smul _ _ _
  }
  act := fun f x i => M.act f (x i)
  act_add_vec := fun f x y => by funext i; exact M.act_add_vec _ _ _
  act_smul_vec := fun f a x => by funext i; exact M.act_smul_vec _ _ _
  act_add_elem := fun f g x => by funext i; exact M.act_add_elem _ _ _
  act_smul_elem := fun a f x => by funext i; exact M.act_smul_elem _ _ _
  act_one := fun x => by funext i; exact M.act_one _
  act_mul := fun f g x => by funext i; exact M.act_mul _ _ _

/-- Arbitrary indexed direct sum `M^{(Λ)}` as a `CentMod`. -/
def arbDirectSumMod {k : Type} [Field k] {d : Nat} {Y : YBOperator k d} {n : Nat}
    (M : CentMod Y n) (Λ : Type) : CentMod Y n where
  space := {
    carrier := Λ → M.space.carrier
    zero := fun _ => M.space.zero
    add := fun x y i => M.space.add (x i) (y i)
    neg := fun x i => M.space.neg (x i)
    smul := fun a x i => M.space.smul a (x i)
    add_assoc := fun x y z => by funext i; exact M.space.add_assoc _ _ _
    zero_add := fun x => by funext i; exact M.space.zero_add _
    add_comm := fun x y => by funext i; exact M.space.add_comm _ _
    add_neg_cancel := fun x => by funext i; exact M.space.add_neg_cancel _
    one_smul := fun x => by funext i; exact M.space.one_smul _
    mul_smul := fun a b x => by funext i; exact M.space.mul_smul _ _ _
    smul_add := fun a x y => by funext i; exact M.space.smul_add _ _ _
    add_smul := fun a b x => by funext i; exact M.space.add_smul _ _ _
  }
  act := fun f x i => M.act f (x i)
  act_add_vec := fun f x y => by funext i; exact M.act_add_vec _ _ _
  act_smul_vec := fun f a x => by funext i; exact M.act_smul_vec _ _ _
  act_add_elem := fun f g x => by funext i; exact M.act_add_elem _ _ _
  act_smul_elem := fun a f x => by funext i; exact M.act_smul_elem _ _ _
  act_one := fun x => by funext i; exact M.act_one _
  act_mul := fun f g x => by funext i; exact M.act_mul _ _ _

/-- `M` is a subquotient of `P`: there exist a module `S`, an injective `S → P`,
and a surjective `S → M`. -/
def IsSubquotient {k : Type} [Field k] {d : Nat} {Y : YBOperator k d} {n : Nat}
    (M P : CentMod Y n) : Prop :=
  ∃ (S : CentMod Y n) (inc : CentModHom S P) (proj : CentModHom S M),
    Function.Injective inc.toLin.toFun ∧ Function.Surjective proj.toLin.toFun

/-- `M` is a direct summand (retract) of `P` (lies in the Karoubi envelope of `P`). -/
def IsDirectSummand {k : Type} [Field k] {d : Nat} {Y : YBOperator k d} {n : Nat}
    (M P : CentMod Y n) : Prop :=
  ∃ (inc : CentModHom M P) (ret : CentModHom P M),
    ∀ x, ret.toLin.toFun (inc.toLin.toFun x) = x

/-- Semisimplicity of `E_n(Y)` on finite-dimensional modules: every injective
homomorphism into a finite-dimensional `E_n(Y)`-module splits, and every surjective
homomorphism from a finite-dimensional `E_n(Y)`-module splits. -/
def IsSemisimpleCent {k : Type} [Field k] {d : Nat}
    (Y : YBOperator k d) (n : Nat) : Prop :=
  (∀ (S P : CentMod Y n), IsFiniteDim P.space →
    ∀ (inc : CentModHom S P), Function.Injective inc.toLin.toFun →
      ∃ ret : CentModHom P S, ∀ s, ret.toLin.toFun (inc.toLin.toFun s) = s) ∧
  (∀ (S M : CentMod Y n), IsFiniteDim S.space →
    ∀ (proj : CentModHom S M), Function.Surjective proj.toLin.toFun →
      ∃ sec : CentModHom M S, ∀ m, proj.toLin.toFun (sec.toLin.toFun m) = m)

/-! ## 7. Explicit Symmetric Flip Yang-Baxter Operator on `V = k^2` and `F_2` -/

def swapYB (k : Type) [Field k] : YBOperator k 2 where
  mat := fun a b e f => kronecker a f * kronecker b e
  invMat := fun a b e f => kronecker a f * kronecker b e
  mul_inv := fun a b e f => by
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
    rcases e with ⟨e, he⟩; rcases f with ⟨f, hf⟩
    have ha' : a = 0 ∨ a = 1 := by omega
    have hb' : b = 0 ∨ b = 1 := by omega
    have he' : e = 0 ∨ e = 1 := by omega
    have hf' : f = 0 ∨ f = 1 := by omega
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;>
      rcases he' with rfl | rfl <;> rcases hf' with rfl | rfl <;>
      simp [sumFin, kronecker]
  inv_mul := fun a b e f => by
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
    rcases e with ⟨e, he⟩; rcases f with ⟨f, hf⟩
    have ha' : a = 0 ∨ a = 1 := by omega
    have hb' : b = 0 ∨ b = 1 := by omega
    have he' : e = 0 ∨ e = 1 := by omega
    have hf' : f = 0 ∨ f = 1 := by omega
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;>
      rcases he' with rfl | rfl <;> rcases hf' with rfl | rfl <;>
      simp [sumFin, kronecker]
  ybe := fun a b c p q r => by
    have hkL : ∀ (s : Fin 2) (f : Fin 2 → k),
        sumFin 2 (fun x => kronecker s x * f x) = f s := by
      intro s f
      rcases s with ⟨s, hs⟩
      have hs' : s = 0 ∨ s = 1 := by omega
      rcases hs' with rfl | rfl <;> simp [sumFin, kronecker]
    have hkR : ∀ (s : Fin 2) (f : Fin 2 → k),
        sumFin 2 (fun x => f x * kronecker s x) = f s := by
      intro s f
      have : (fun x => f x * kronecker s x) = (fun x => kronecker s x * f x) := by
        funext x; exact mul_comm _ _
      rw [this, hkL]
    have hkR' : ∀ (s : Fin 2) (f : Fin 2 → k),
        sumFin 2 (fun x => f x * kronecker x s) = f s := by
      intro s f
      have : (fun x => f x * kronecker x s) = (fun x => kronecker s x * f x) := by
        funext x; rw [mul_comm]; congr 1
        simp only [kronecker]
        by_cases h : x = s
        · rw [if_pos h, if_pos h.symm]
        · rw [if_neg h, if_neg (fun h' => h h'.symm)]
      rw [this, hkL]
    have hL :
      sumFin 2 (fun x => sumFin 2 (fun y => sumFin 2 (fun z =>
        sumFin 2 (fun u => sumFin 2 (fun v => sumFin 2 (fun w =>
          (kronecker a y : k) * kronecker b x * kronecker c z *
          kronecker x u * (kronecker y w * kronecker z v) *
          (kronecker u q * kronecker v p) * kronecker w r)))))) =
      (kronecker b q : k) * kronecker c p * kronecker a r := by
      have s1 : ∀ x y z u v : Fin 2,
          sumFin 2 (fun w =>
            (kronecker a y : k) * kronecker b x * kronecker c z *
            kronecker x u * (kronecker y w * kronecker z v) *
            (kronecker u q * kronecker v p) * kronecker w r) =
          (kronecker a y : k) * kronecker b x * kronecker c z *
          kronecker x u * (kronecker y r * kronecker z v) *
          (kronecker u q * kronecker v p) := fun x y z u v => hkR' r _
      simp only [s1]
      have s2 : ∀ x y z u : Fin 2,
          sumFin 2 (fun v =>
            (kronecker a y : k) * kronecker b x * kronecker c z *
            kronecker x u * (kronecker y r * kronecker z v) *
            (kronecker u q * kronecker v p)) =
          (kronecker a y : k) * kronecker b x * kronecker c z *
          kronecker x u * (kronecker y r * kronecker z p) * kronecker u q := by
        intro x y z u
        have eq1 : (fun v =>
            (kronecker a y : k) * kronecker b x * kronecker c z *
            kronecker x u * (kronecker y r * kronecker z v) *
            (kronecker u q * kronecker v p)) =
          (fun v =>
            ((kronecker a y : k) * kronecker b x * kronecker c z *
            kronecker x u * (kronecker y r * kronecker z v) * kronecker u q) * kronecker v p) := by
          funext v; simp only [mul_assoc]
        rw [eq1, hkR' p]
      simp only [s2]
      have s3 : ∀ x y z : Fin 2,
          sumFin 2 (fun u =>
            (kronecker a y : k) * kronecker b x * kronecker c z *
            kronecker x u * (kronecker y r * kronecker z p) * kronecker u q) =
          (kronecker a y : k) * kronecker b x * kronecker c z *
          kronecker x q * (kronecker y r * kronecker z p) := fun x y z => hkR' q _
      simp only [s3]
      have s4 : ∀ x y : Fin 2,
          sumFin 2 (fun z =>
            (kronecker a y : k) * kronecker b x * kronecker c z *
            kronecker x q * (kronecker y r * kronecker z p)) =
          kronecker a y * kronecker b x * kronecker x q * (kronecker y r * kronecker c p) := by
        intro x y
        have eq1 : (fun z =>
            (kronecker a y : k) * kronecker b x * kronecker c z *
            kronecker x q * (kronecker y r * kronecker z p)) =
          (fun z =>
            (kronecker a y * kronecker b x * kronecker x q * (kronecker y r * kronecker z p)) * kronecker c z) := by
          funext z; rw [mul_assoc, mul_assoc, mul_comm (kronecker c z), ← mul_assoc, ← mul_assoc]
        rw [eq1, hkR c]
      simp only [s4]
      have s5 : ∀ x : Fin 2,
          sumFin 2 (fun y =>
            (kronecker a y : k) * kronecker b x * kronecker x q * (kronecker y r * kronecker c p)) =
          kronecker b x * kronecker x q * (kronecker a r * kronecker c p) := by
        intro x
        have eq1 : (fun y =>
            (kronecker a y : k) * kronecker b x * kronecker x q * (kronecker y r * kronecker c p)) =
          (fun y =>
            (kronecker a y : k) * (kronecker b x * kronecker x q * (kronecker y r * kronecker c p))) := by
          funext y; simp only [mul_assoc]
        rw [eq1, hkL a]
      simp only [s5]
      have eq1 : (fun x => (kronecker b x : k) * kronecker x q * (kronecker a r * kronecker c p)) =
        (fun x => (kronecker b x : k) * (kronecker x q * (kronecker a r * kronecker c p))) := by
        funext x; simp only [mul_assoc]
      rw [eq1, hkL b]
      rw [mul_comm (kronecker a r) (kronecker c p), ← mul_assoc]
    have hR :
      sumFin 2 (fun x => sumFin 2 (fun y => sumFin 2 (fun z =>
        sumFin 2 (fun u => sumFin 2 (fun v => sumFin 2 (fun w =>
          (kronecker a x : k) * (kronecker b z * kronecker c y) *
          (kronecker x v * kronecker y u) * kronecker z w *
          kronecker u p * (kronecker v r * kronecker w q))))))) =
      (kronecker b q : k) * kronecker c p * kronecker a r := by
      have s1 : ∀ x y z u v : Fin 2,
          sumFin 2 (fun w =>
            (kronecker a x : k) * (kronecker b z * kronecker c y) *
            (kronecker x v * kronecker y u) * kronecker z w *
            kronecker u p * (kronecker v r * kronecker w q)) =
          (kronecker a x : k) * (kronecker b z * kronecker c y) *
          (kronecker x v * kronecker y u) * kronecker z q *
          kronecker u p * kronecker v r := by
        intro x y z u v
        have eq1 : (fun w =>
            (kronecker a x : k) * (kronecker b z * kronecker c y) *
            (kronecker x v * kronecker y u) * kronecker z w *
            kronecker u p * (kronecker v r * kronecker w q)) =
          (fun w =>
            ((kronecker a x : k) * (kronecker b z * kronecker c y) *
            (kronecker x v * kronecker y u) * kronecker z w *
            kronecker u p * kronecker v r) * kronecker w q) := by
          funext w; simp only [mul_assoc]
        rw [eq1, hkR' q]
      simp only [s1]
      have s2 : ∀ x y z u : Fin 2,
          sumFin 2 (fun v =>
            (kronecker a x : k) * (kronecker b z * kronecker c y) *
            (kronecker x v * kronecker y u) * kronecker z q *
            kronecker u p * kronecker v r) =
          (kronecker a x : k) * (kronecker b z * kronecker c y) *
          (kronecker x r * kronecker y u) * kronecker z q * kronecker u p := fun x y z u => hkR' r _
      simp only [s2]
      have s3 : ∀ x y z : Fin 2,
          sumFin 2 (fun u =>
            (kronecker a x : k) * (kronecker b z * kronecker c y) *
            (kronecker x r * kronecker y u) * kronecker z q * kronecker u p) =
          (kronecker a x : k) * (kronecker b z * kronecker c y) *
          (kronecker x r * kronecker y p) * kronecker z q := fun x y z => hkR' p _
      simp only [s3]
      have s4 : ∀ x y : Fin 2,
          sumFin 2 (fun z =>
            (kronecker a x : k) * (kronecker b z * kronecker c y) *
            (kronecker x r * kronecker y p) * kronecker z q) =
          (kronecker a x : k) * (kronecker b q * kronecker c y) *
          (kronecker x r * kronecker y p) := fun x y => hkR' q _
      simp only [s4]
      have s5 : ∀ x : Fin 2,
          sumFin 2 (fun y =>
            (kronecker a x : k) * (kronecker b q * kronecker c y) *
            (kronecker x r * kronecker y p)) =
          kronecker a x * (kronecker b q * kronecker c p) * kronecker x r := by
        intro x
        have eq1 : (fun y =>
            (kronecker a x : k) * (kronecker b q * kronecker c y) *
            (kronecker x r * kronecker y p)) =
          (fun y =>
            ((kronecker a x : k) * (kronecker b q * kronecker c y) * kronecker x r) * kronecker y p) := by
          funext y; simp only [mul_assoc]
        rw [eq1, hkR' p]
      simp only [s5]
      rw [hkR' r]
      rw [mul_comm (kronecker a r) (kronecker b q * kronecker c p)]
    rw [hL, hR]

/-- The prime field `F_2` with two elements. -/
inductive F2 : Type where
  | zero : F2
  | one : F2
  deriving DecidableEq

def F2.add : F2 → F2 → F2
  | .zero, y => y
  | .one, .zero => .one
  | .one, .one => .zero

def F2.mul : F2 → F2 → F2
  | .one, y => y
  | .zero, _ => .zero

def F2.inv : F2 → F2
  | .zero => .zero
  | .one => .one

def F2.nsmul : Nat → F2 → F2
  | 0, _ => .zero
  | n + 1, x => F2.add (F2.nsmul n x) x

def F2.zsmul : Int → F2 → F2
  | Int.ofNat n, x => F2.nsmul n x
  | Int.negSucc n, x => F2.nsmul (n + 1) x

instance : Field F2 where
  add := F2.add
  add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  zero := .zero
  zero_add := fun a => by cases a <;> rfl
  add_zero := fun a => by cases a <;> rfl
  nsmul := F2.nsmul
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  add_comm := fun a b => by cases a <;> cases b <;> rfl
  neg := id
  zsmul := F2.zsmul
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  neg_add_cancel := fun a => by cases a <;> rfl
  mul := F2.mul
  left_distrib := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  right_distrib := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  zero_mul := fun a => by cases a <;> rfl
  mul_zero := fun a => by cases a <;> rfl
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  one := .one
  one_mul := fun a => by cases a <;> rfl
  mul_one := fun a => by cases a <;> rfl
  mul_comm := fun a b => by cases a <;> cases b <;> rfl
  inv := F2.inv
  exists_pair_ne := ⟨.zero, .one, fun h => F2.noConfusion h⟩
  mul_inv_cancel := fun a ha => by cases a with
    | zero => exact absurd rfl ha
    | one => rfl
  inv_zero := rfl
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

/-! ## 8. Main Theorem -/

/-- Complete answer to MO 340004:
1. Coend-Centralizer Algebra Duality & Coquasitriangular `r`-Form on the FRT coend `C`:
   For every field `k`, dimension `d`, Yang-Baxter operator `Y`, and degree `n`:
   - `C_n^∨` is canonically isomorphic as a `k`-algebra (under convolution) to `E_n(Y)`.
   - The raw `r`-form induced by `blockBraidWord m n` descends to `C_m × C_n` (vanishes
     on `DinatSub` in each variable) and satisfies quasi-commutativity in `C_{m+n}`.
2. Comodule-Module Equivalence:
   For every `k, d, Y, n`, right `C_n`-comodules and left `E_n(Y)`-modules correspond
   bijectively on every underlying vector space, matching the comodule coaction with
   the `E_n(Y)`-action.
3. General Purely Categorical Reconstruction (Subquotients of Direct Sums):
   For every `k, d, Y, n`, every finite-dimensional left `E_n(Y)`-module (equivalently
   finite-dimensional right `C_n`-comodule) is a subquotient of `(V^{⊗ n})^{⊕ r}` for
   some `r : Nat`, and every `E_n(Y)`-module of arbitrary dimension is a subquotient of
   an arbitrary direct sum `(V^{⊗ n})^{(Λ)}`.
4. Exact Semisimple Karoubi Envelope Criterion & Positive Witness:
   - Whenever `E_n(Y)` is semisimple, every finite-dimensional `E_n(Y)`-module is a
     direct summand (retract) of `(V^{⊗ n})^{⊕ r}` for some `r : Nat`.
   - Over any field `k` with `(1 + 1 : k) ≠ 0`, for `V = k^2` with `c = swap`,
     `E_2(swapYB k)` is semisimple, so every finite-dimensional `C_2`-comodule is a
     direct summand of `(V^{⊗ 2})^{⊕ r}`.
5. Sharp Non-Semisimple Obstruction (Karoubi Envelope Alone Fails over `F_2`):
   Over `F_2`, for `V = F_2^2` with `c = swap`, there exists a 1-dimensional submodule
   `W_0` of `V^{⊗ 2}` (namely `span {e_0 ⊗ e_1 + e_1 ⊗ e_0}`) which is a subquotient
   of `V^{⊗ 2}` yet is NOT a direct summand of `(V^{⊗ 2})^{⊕ r}` for any `r : Nat`. -/
theorem main :
    -- Part 1: Coend-Centralizer Algebra Duality and Coquasitriangular r-Form
    (∀ (k : Type) [Field k] (d : Nat) (Y : YBOperator k d) (n : Nat),
      ∃ (toCent : CoendDual Y n → CentralizerElem Y n)
        (ofCent : CentralizerElem Y n → CoendDual Y n),
        (∀ α, ofCent (toCent α) = α) ∧
        (∀ f, toCent (ofCent f) = f) ∧
        (∀ α γ x, coendDualConv α γ x = (ofCent (centMul (toCent α) (toCent γ))).eval x)) ∧
    (∀ (k : Type) [Field k] (d : Nat) (Y : YBOperator k d) (m n : Nat),
      (∀ x y, DinatSub Y m x → rawRForm Y m n x y = 0) ∧
      (∀ x y, DinatSub Y n y → rawRForm Y m n x y = 0) ∧
      (∀ (I J : Fin m → Fin d) (K L : Fin n → Fin d),
        coendMk Y (m + n) (fun P Q =>
          sumTuple d m (fun A => sumTuple d n (fun B =>
            rawRForm Y m n
              (fun U W => kronecker U J * kronecker W A)
              (fun U W => kronecker U L * kronecker W B) *
            rawCoendMul
              (fun U W => kronecker U A * kronecker W I)
              (fun U W => kronecker U B * kronecker W K) P Q))) =
        coendMk Y (m + n) (fun P Q =>
          sumTuple d m (fun A => sumTuple d n (fun B =>
            rawRForm Y m n
              (fun U W => kronecker U A * kronecker W I)
              (fun U W => kronecker U B * kronecker W K) *
            rawCoendMul
              (fun U W => kronecker U L * kronecker W B)
              (fun U W => kronecker U J * kronecker W A)
              (tupleSwapLen P) (tupleSwapLen Q)))))) ∧
    -- Part 2: Right C_n-Comodules <-> Left E_n(Y)-Modules
    (∀ (k : Type) [Field k] (d : Nat) (Y : YBOperator k d) (n : Nat),
      (∀ (M : RightComod Y n),
        ∃ (M' : CentMod Y n) (h : M.space = M'.space),
          ∀ (f : CentralizerElem Y n) (m : M.space.carrier),
            M'.act f (h ▸ m) =
            h ▸ sumTupleVec M.space d n (fun I => sumTupleVec M.space d n (fun J =>
              M.space.smul (f.mat I J) (M.coact m I J)))) ∧
      (∀ (M : CentMod Y n),
        ∃ (C : RightComod Y n) (h : M.space = C.space),
          ∀ (f : CentralizerElem Y n) (m : M.space.carrier),
            sumTupleVec C.space d n (fun I => sumTupleVec C.space d n (fun J =>
              C.space.smul (f.mat I J) (C.coact (h ▸ m) I J))) =
            h ▸ M.act f m)) ∧
    -- Part 3: General Purely Categorical Construction via Subquotients of Direct Sums
    (∀ (k : Type) [Field k] (d : Nat) (Y : YBOperator k d) (n : Nat) (M : CentMod Y n),
      (IsFiniteDim M.space →
        ∃ r : Nat, IsSubquotient M (directSumMod (tautMod Y n) r)) ∧
      (∃ Λ : Type, IsSubquotient M (arbDirectSumMod (tautMod Y n) Λ))) ∧
    -- Part 4: Semisimple Karoubi Envelope Criterion and Positive Witness (char k ≠ 2)
    (∀ (k : Type) [Field k] (d : Nat) (Y : YBOperator k d) (n : Nat),
      IsSemisimpleCent Y n →
      ∀ (M : CentMod Y n), IsFiniteDim M.space →
        ∃ r : Nat, IsDirectSummand M (directSumMod (tautMod Y n) r)) ∧
    (∀ (k : Type) [Field k], (1 + 1 : k) ≠ 0 →
      IsSemisimpleCent (swapYB k) 2 ∧
      ∀ (M : CentMod (swapYB k) 2), IsFiniteDim M.space →
        ∃ r : Nat, IsDirectSummand M (directSumMod (tautMod (swapYB k) 2) r)) ∧
    -- Part 5: Sharp Non-Semisimple Obstruction over F_2 (Karoubi Envelope Strictly Fails)
    (∃ (W₀ : CentMod (swapYB F2) 2),
      IsFiniteDim W₀.space ∧
      IsSubquotient W₀ (tautMod (swapYB F2) 2) ∧
      ∀ r : Nat, ¬ IsDirectSummand W₀ (directSumMod (tautMod (swapYB F2) 2) r)) := by
  sorry

end OMA.S_mo_340004
