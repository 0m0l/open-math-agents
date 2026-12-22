import Mathlib.Algebra.Field.Defs

/-!
# MathOverflow 279537: Equivalent Nakayama Algebras under Tilting

Let $X_n$ be the set of connected linear Nakayama algebras over a field $k$ with $n$
simple modules, i.e., path algebras $k A_n / I$ of the linearly oriented quiver
$0 \to 1 \to \cdots \to n - 1$ modulo an admissible monomial ideal $I \subseteq \mathrm{rad}^2$.
Each such algebra is uniquely determined by its Kupisch series
$c = (c_0, c_1, \dots, c_{n-1})$, where $c_i = \dim_k P_i$ satisfies
$i + c_i \le n$, $c_i \ge 2$ for $i < n - 1$, $c_{n-1} = 1$, and
$c_i \le c_{i+1} + 1$.

We formalize from first principles over an arbitrary field $k$:
1. The finite-dimensional $k$-algebra `NakElem k κ` of a connected linear Nakayama
   algebra with Kupisch series `κ`, together with genuine $k$-algebra isomorphisms.
2. Indecomposable interval modules `Interval κ`, genuine quiver-representation
   homomorphisms `IntervalHom k I J`, and the exact endomorphism $k$-algebra
   `EndAlg k κ T` of a basic module $T = \bigoplus_{i=0}^{n-1} T_i$.
3. Minimal projective resolutions `projRes κ I`, the $\operatorname{Hom}(P_\bullet(I), J)$
   cochain complex with precomposition coboundary `coboundary`, and genuine
   $\operatorname{Ext}^d$ vanishing `ExtVanishes k κ I J d`.
4. Basic tilting modules `IsBasicTilting`, the single-tilting relation `SingleTilted`,
   its symmetrization `SymSingleTilted`, and the iterated-tilting relation
   `IteratedTilted`.

The main theorem establishes Jeremy Rickard's negative answer to Question 1 (and
its positive resolution for iterated tilting), together with the sharp threshold
$n = 3$ vs. $n = 4$:
- Every `NakElem k κ` is an associative unital $k$-algebra and is single-tilted to
  itself via its regular projective module.
- For $n = 3$, both connected linear Nakayama algebras `(3, 2, 1)` and `(2, 2, 1)`
  are mutually single-tilted, so `SingleTilted` is transitive on $X_3$.
- For $n = 4$, let $A = k A_4$ (`κ4Hereditary = (4, 3, 2, 1)`),
  $C = k A_4 / \langle \alpha_2 \alpha_1 \rangle$ (`κ4Mid = (3, 2, 2, 1)`), and
  $B = k A_4 / \mathrm{rad}^2$ (`κ4RadSqZero = (2, 2, 2, 1)`). Then:
  - $A \leadsto_1 C \leadsto_1 B$ and $B \leadsto_1 C \leadsto_1 A$ are valid
    2-step tilting sequences (hence $A$ and $B$ are iterated tilted / derived equivalent),
  - yet neither $B \cong \operatorname{End}_A(T)$ nor $A \cong \operatorname{End}_B(T)$
    holds for any basic tilting module $T$ (`¬ SingleTilted k κ4Hereditary κ4RadSqZero`
    and `¬ SingleTilted k κ4RadSqZero κ4Hereditary`),
  - consequently neither `SingleTilted` nor `SymSingleTilted` is transitive (hence
    not an equivalence relation) on $X_4$, while `IteratedTilted` holds in both directions.
  - Moreover, the homological invariant $\operatorname{gldim}$ separates them:
    $\operatorname{Ext}^d_A(I, J) = 0$ for all $d \ge 2$, whereas
    $\operatorname{Ext}^3_B(S_0, S_3) \neq 0$.
-/

namespace OMA.S_mo_279537

/-- A Kupisch series for a connected linear Nakayama algebra with `n` simple modules
(path algebra of `0 → 1 → ... → n - 1` modulo an admissible monomial ideal). -/
structure Kupisch (n : Nat) where
  c : Fin n → Nat
  admissible : ∀ i : Fin n, (if i.val + 1 < n then 2 else 1) ≤ c i
  bound : ∀ i : Fin n, i.val + c i ≤ n
  step : ∀ (i : Fin n) (h : i.val + 1 < n), c i ≤ c ⟨i.val + 1, h⟩ + 1

/-- Whether the path from vertex `i` to vertex `j` is nonzero in the linear Nakayama
algebra with Kupisch series `κ`. -/
def IsPath {n : Nat} (κ : Kupisch n) (i j : Fin n) : Prop :=
  i.val ≤ j.val ∧ j.val < i.val + κ.c i

instance instDecidableIsPath {n : Nat} (κ : Kupisch n) (i j : Fin n) :
    Decidable (IsPath κ i j) := by
  unfold IsPath
  infer_instance

/-- Recursive finite sum over `Fin m`. -/
def finSum {α : Type} [Add α] [Zero α] : ∀ {m : Nat}, (Fin m → α) → α
  | 0, _ => 0
  | _ + 1, f => f 0 + finSum (fun i => f i.succ)

/-- Elements of the linear Nakayama `k`-algebra with Kupisch series `κ`, represented
by their coefficients on the basis of nonzero paths `(i, j)`. -/
def NakElem (k : Type) {n : Nat} (κ : Kupisch n) : Type :=
  (i j : Fin n) → IsPath κ i j → k

/-- Zero element of `NakElem k κ`. -/
def nakZero {k : Type} [Zero k] {n : Nat} {κ : Kupisch n} : NakElem k κ :=
  fun _ _ _ => 0

/-- Addition in `NakElem k κ`. -/
def nakAdd {k : Type} [Add k] {n : Nat} {κ : Kupisch n}
    (x y : NakElem k κ) : NakElem k κ :=
  fun i j h => x i j h + y i j h

/-- Scalar multiplication in `NakElem k κ`. -/
def nakSmul {k : Type} [Mul k] {n : Nat} {κ : Kupisch n}
    (r : k) (x : NakElem k κ) : NakElem k κ :=
  fun i j h => r * x i j h

/-- Multiplicative identity of `NakElem k κ` (sum of vertex idempotents `e_i`). -/
def nakOne {k : Type} [Zero k] [One k] {n : Nat} {κ : Kupisch n} : NakElem k κ :=
  fun i j _ => if i = j then 1 else 0

/-- Path-algebra multiplication in `NakElem k κ`. -/
def nakMul {k : Type} [Add k] [Mul k] [Zero k] {n : Nat} {κ : Kupisch n}
    (x y : NakElem k κ) : NakElem k κ :=
  fun i l _ =>
    finSum (fun j : Fin n =>
      if h1 : IsPath κ i j then
        if h2 : IsPath κ j l then x i j h1 * y j l h2 else 0
      else 0)

/-- An indecomposable (interval) module `I[a, b]` over the linear Nakayama algebra `κ`,
with top `a`, socle `b`, and `a ≤ b < a + κ.c a`. -/
structure Interval {n : Nat} (κ : Kupisch n) where
  a : Fin n
  b : Fin n
  valid : IsPath κ a b

/-- The indecomposable projective module `P_p = I[p, p + κ.c p - 1]` at vertex `p`. -/
def projInterval {n : Nat} (κ : Kupisch n) (p : Fin n) : Interval κ :=
  { a := p
    b := ⟨p.val + κ.c p - 1, by
      have hb := κ.bound p
      have ha := κ.admissible p
      by_cases h : p.val + 1 < n
      · rw [if_pos h] at ha; omega
      · rw [if_neg h] at ha; omega⟩
    valid := by
      have ha := κ.admissible p
      refine ⟨?_, ?_⟩
      · dsimp only
        by_cases h : p.val + 1 < n
        · rw [if_pos h] at ha; omega
        · rw [if_neg h] at ha; omega
      · dsimp only
        by_cases h : p.val + 1 < n
        · rw [if_pos h] at ha; omega
        · rw [if_neg h] at ha; omega }

/-- The simple module `S_p = I[p, p]` at vertex `p`. -/
def simpleInterval {n : Nat} (κ : Kupisch n) (p : Fin n) : Interval κ :=
  { a := p
    b := p
    valid := by
      have ha := κ.admissible p
      by_cases h : p.val + 1 < n
      · rw [if_pos h] at ha; exact ⟨Nat.le_refl _, by omega⟩
      · rw [if_neg h] at ha; exact ⟨Nat.le_refl _, by omega⟩ }

/-- The scalar `1` or `0` representing the action of the arrow `v → v + 1` on the
interval module `I`. -/
def arrowScalar (k : Type) [Zero k] [One k] {n : Nat} {κ : Kupisch n}
    (I : Interval κ) (v : Fin n) (_ : v.val + 1 < n) : k :=
  if I.a.val ≤ v.val ∧ v.val + 1 ≤ I.b.val then 1 else 0

/-- A genuine quiver-representation homomorphism `f : I → J` between interval modules
over the linear Nakayama algebra `κ`. -/
structure IntervalHom (k : Type) [Zero k] [One k] [Mul k] {n : Nat} {κ : Kupisch n}
    (I J : Interval κ) where
  val : Fin n → k
  zero_outside_src : ∀ v : Fin n, ¬(I.a.val ≤ v.val ∧ v.val ≤ I.b.val) → val v = 0
  zero_outside_dst : ∀ v : Fin n, ¬(J.a.val ≤ v.val ∧ v.val ≤ J.b.val) → val v = 0
  comm_arrow : ∀ (v : Fin n) (hv : v.val + 1 < n),
    val ⟨v.val + 1, hv⟩ * arrowScalar k I v hv = arrowScalar k J v hv * val v

/-- Zero homomorphism between interval modules. -/
def homZero {k : Type} [Field k] {n : Nat} {κ : Kupisch n}
    (I J : Interval κ) : IntervalHom k I J :=
  { val := fun _ => 0
    zero_outside_src := fun _ _ => rfl
    zero_outside_dst := fun _ _ => rfl
    comm_arrow := fun _ _ => by simp only [zero_mul, mul_zero] }

/-- Identity homomorphism on an interval module `I`. -/
def homId {k : Type} [Field k] {n : Nat} {κ : Kupisch n}
    (I : Interval κ) : IntervalHom k I I :=
  { val := fun v => if I.a.val ≤ v.val ∧ v.val ≤ I.b.val then 1 else 0
    zero_outside_src := fun _ h => if_neg h
    zero_outside_dst := fun _ h => if_neg h
    comm_arrow := fun v hv => by
      unfold arrowScalar
      dsimp only
      by_cases h1 : I.a.val ≤ v.val ∧ v.val + 1 ≤ I.b.val
      · rw [if_pos h1, if_pos ⟨by omega, h1.2⟩, if_pos ⟨h1.1, by omega⟩]
      · rw [if_neg h1, mul_zero, zero_mul] }

/-- Addition of interval module homomorphisms. -/
def homAdd {k : Type} [Field k] {n : Nat} {κ : Kupisch n}
    {I J : Interval κ} (f g : IntervalHom k I J) : IntervalHom k I J :=
  { val := fun v => f.val v + g.val v
    zero_outside_src := fun v h => by rw [f.zero_outside_src v h, g.zero_outside_src v h, add_zero]
    zero_outside_dst := fun v h => by rw [f.zero_outside_dst v h, g.zero_outside_dst v h, add_zero]
    comm_arrow := fun v hv => by
      rw [add_mul, mul_add, f.comm_arrow v hv, g.comm_arrow v hv] }

/-- Scalar multiplication of an interval module homomorphism. -/
def homSmul {k : Type} [Field k] {n : Nat} {κ : Kupisch n}
    {I J : Interval κ} (r : k) (f : IntervalHom k I J) : IntervalHom k I J :=
  { val := fun v => r * f.val v
    zero_outside_src := fun v h => by rw [f.zero_outside_src v h, mul_zero]
    zero_outside_dst := fun v h => by rw [f.zero_outside_dst v h, mul_zero]
    comm_arrow := fun v hv => by
      rw [mul_assoc, f.comm_arrow v hv, ← mul_assoc, mul_comm r, mul_assoc] }

/-- Composition `g ∘ f : I → K` of interval module homomorphisms `f : I → J` and `g : J → K`. -/
def homComp {k : Type} [Field k] {n : Nat} {κ : Kupisch n}
    {I J K : Interval κ} (g : IntervalHom k J K) (f : IntervalHom k I J) :
    IntervalHom k I K :=
  { val := fun v => g.val v * f.val v
    zero_outside_src := fun v h => by rw [f.zero_outside_src v h, mul_zero]
    zero_outside_dst := fun v h => by rw [g.zero_outside_dst v h, zero_mul]
    comm_arrow := fun v hv => by
      rw [mul_assoc, f.comm_arrow v hv, ← mul_assoc, g.comm_arrow v hv, mul_assoc] }

/-- The endomorphism `k`-algebra `End_A(⨁_{i : Fin n} T i)` of a basic module
`T : Fin n → Interval κ`, represented as `n × n` matrices of interval homomorphisms
where entry `(i, j)` is a homomorphism `T j → T i`. -/
def EndAlg (k : Type) [Zero k] [One k] [Mul k] {n : Nat} (κ : Kupisch n)
    (T : Fin n → Interval κ) : Type :=
  (i j : Fin n) → IntervalHom k (T j) (T i)

/-- Addition in `EndAlg k κ T`. -/
def endAdd {k : Type} [Field k] {n : Nat} {κ : Kupisch n} {T : Fin n → Interval κ}
    (Φ Ψ : EndAlg k κ T) : EndAlg k κ T :=
  fun i j => homAdd (Φ i j) (Ψ i j)

/-- Scalar multiplication in `EndAlg k κ T`. -/
def endSmul {k : Type} [Field k] {n : Nat} {κ : Kupisch n} {T : Fin n → Interval κ}
    (r : k) (Φ : EndAlg k κ T) : EndAlg k κ T :=
  fun i j => homSmul r (Φ i j)

/-- Identity endomorphism in `EndAlg k κ T`. -/
def endOne {k : Type} [Field k] {n : Nat} {κ : Kupisch n} {T : Fin n → Interval κ} :
    EndAlg k κ T :=
  fun i j => if h : i = j then h ▸ homId (T i) else homZero (T j) (T i)

/-- Finite sum of interval module homomorphisms `I → J`. -/
def homFinSum {k : Type} [Field k] {n : Nat} {κ : Kupisch n}
    {I J : Interval κ} : ∀ {m : Nat}, (Fin m → IntervalHom k I J) → IntervalHom k I J
  | 0, _ => homZero I J
  | _ + 1, f => homAdd (f 0) (homFinSum (fun i => f i.succ))

/-- Multiplication (composition of endomorphisms) in `EndAlg k κ T`. -/
def endMul {k : Type} [Field k] {n : Nat} {κ : Kupisch n} {T : Fin n → Interval κ}
    (Φ Ψ : EndAlg k κ T) : EndAlg k κ T :=
  fun i l => homFinSum (fun j : Fin n => homComp (Φ i j) (Ψ j l))

/-- A `k`-algebra isomorphism `EndAlg k κ₁ T ≃ₐ[k] NakElem k κ₂`. -/
structure EndAlgIso (k : Type) [Field k] {n : Nat}
    (κ₁ : Kupisch n) (T : Fin n → Interval κ₁) (κ₂ : Kupisch n) where
  toFun : EndAlg k κ₁ T → NakElem k κ₂
  invFun : NakElem k κ₂ → EndAlg k κ₁ T
  left_inv : ∀ Φ, invFun (toFun Φ) = Φ
  right_inv : ∀ x, toFun (invFun x) = x
  map_add : ∀ Φ Ψ, toFun (endAdd Φ Ψ) = nakAdd (toFun Φ) (toFun Ψ)
  map_smul : ∀ r Φ, toFun (endSmul r Φ) = nakSmul r (toFun Φ)
  map_mul : ∀ Φ Ψ, toFun (endMul Φ Ψ) = nakMul (toFun Φ) (toFun Ψ)
  map_one : toFun endOne = nakOne

/-- First syzygy `Ω¹(I)` of an interval module `I`: the kernel of its projective cover
`P_{I.a} → I`. Returns `none` iff `I` is projective (`I.b + 1 = I.a + κ.c I.a`). -/
def syzygy {n : Nat} (κ : Kupisch n) (I : Interval κ) : Option (Interval κ) :=
  if h : I.b.val + 1 < I.a.val + κ.c I.a then
    let b1 : Fin n := ⟨I.b.val + 1, Nat.lt_of_lt_of_le h (κ.bound I.a)⟩
    let topEnd : Fin n := ⟨I.a.val + κ.c I.a - 1, by
      have hb := κ.bound I.a; omega⟩
    some
      { a := b1
        b := topEnd
        valid := by
          have hmono : ∀ (p q : Fin n), p.val ≤ q.val → p.val + κ.c p ≤ q.val + κ.c q := by
            intro p q hpq
            have hstep : ∀ (d : Nat) (h : p.val + d < n),
                p.val + κ.c p ≤ (p.val + d) + κ.c ⟨p.val + d, h⟩ := by
              intro d
              induction d with
              | zero =>
                  intro h
                  have hf : (⟨p.val + 0, h⟩ : Fin n) = p := Fin.ext (Nat.add_zero p.val)
                  rw [hf, Nat.add_zero]; exact Nat.le_refl _
              | succ d ih =>
                  intro h
                  have h0 : p.val + d < n := by omega
                  have hst := κ.step ⟨p.val + d, h0⟩ h
                  have hprev := ih h0
                  have hf : (⟨(⟨p.val + d, h0⟩ : Fin n).val + 1, h⟩ : Fin n) = ⟨p.val + (d + 1), h⟩ :=
                    Fin.ext (by dsimp only; omega)
                  rw [hf] at hst; omega
            have hlt : p.val + (q.val - p.val) < n := by omega
            have hle := hstep (q.val - p.val) hlt
            have hfin : (⟨p.val + (q.val - p.val), hlt⟩ : Fin n) = q :=
              Fin.ext (by dsimp only; omega)
            rw [hfin] at hle; omega
          have hle := hmono I.a b1 (by dsimp only [b1]; have := I.valid.1; omega)
          dsimp only [b1, topEnd] at hle ⊢
          exact ⟨by dsimp only; omega, by dsimp only; omega⟩ }
  else none

/-- Iterated syzygy `Ω^d(I)` of an interval module `I`. -/
def syzygyIter {n : Nat} (κ : Kupisch n) (I : Interval κ) : Nat → Option (Interval κ)
  | 0 => some I
  | d + 1 => match syzygyIter κ I d with
      | none => none
      | some K => syzygy κ K

/-- The `d`-th term `P_{p_d}` of the minimal projective resolution of `I`. -/
def projRes {n : Nat} (κ : Kupisch n) (I : Interval κ) (d : Nat) : Option (Fin n) :=
  (syzygyIter κ I d).map Interval.a

/-- Canonical path homomorphism `P_q → P_p` whenever `IsPath κ p q` (representing the
inclusion of the syzygy's projective cover into the previous projective in a minimal
projective resolution). -/
def projDiffHom (k : Type) [Field k] {n : Nat} (κ : Kupisch n) (p q : Fin n)
    (hpq : IsPath κ p q) : IntervalHom k (projInterval κ q) (projInterval κ p) :=
  { val := fun v => if q.val ≤ v.val ∧ v.val < p.val + κ.c p then 1 else 0
    zero_outside_src := fun v h => by
      have hmono : ∀ (p q : Fin n), p.val ≤ q.val → p.val + κ.c p ≤ q.val + κ.c q := by
        intro p q hpq
        have hstep : ∀ (d : Nat) (h : p.val + d < n),
            p.val + κ.c p ≤ (p.val + d) + κ.c ⟨p.val + d, h⟩ := by
          intro d
          induction d with
          | zero =>
              intro h
              have hf : (⟨p.val + 0, h⟩ : Fin n) = p := Fin.ext (Nat.add_zero p.val)
              rw [hf, Nat.add_zero]; exact Nat.le_refl _
          | succ d ih =>
              intro h
              have h0 : p.val + d < n := by omega
              have hst := κ.step ⟨p.val + d, h0⟩ h
              have hprev := ih h0
              have hf : (⟨(⟨p.val + d, h0⟩ : Fin n).val + 1, h⟩ : Fin n) = ⟨p.val + (d + 1), h⟩ :=
                Fin.ext (by dsimp only; omega)
              rw [hf] at hst; omega
        have hlt : p.val + (q.val - p.val) < n := by omega
        have hle := hstep (q.val - p.val) hlt
        have hfin : (⟨p.val + (q.val - p.val), hlt⟩ : Fin n) = q :=
          Fin.ext (by dsimp only; omega)
        rw [hfin] at hle; omega
      have hle := hmono p q hpq.1
      dsimp only [projInterval] at h
      split
      · rename_i h1; exfalso; exact h ⟨h1.1, by omega⟩
      · rfl
    zero_outside_dst := fun v h => by
      dsimp only [projInterval] at h
      split
      · rename_i h1; exfalso; exact h ⟨by have := hpq.1; omega, by omega⟩
      · rfl
    comm_arrow := fun v hv => by
      have hmono : ∀ (p q : Fin n), p.val ≤ q.val → p.val + κ.c p ≤ q.val + κ.c q := by
        intro p q hpq
        have hstep : ∀ (d : Nat) (h : p.val + d < n),
            p.val + κ.c p ≤ (p.val + d) + κ.c ⟨p.val + d, h⟩ := by
          intro d
          induction d with
          | zero =>
              intro h
              have hf : (⟨p.val + 0, h⟩ : Fin n) = p := Fin.ext (Nat.add_zero p.val)
              rw [hf, Nat.add_zero]; exact Nat.le_refl _
          | succ d ih =>
              intro h
              have h0 : p.val + d < n := by omega
              have hst := κ.step ⟨p.val + d, h0⟩ h
              have hprev := ih h0
              have hf : (⟨(⟨p.val + d, h0⟩ : Fin n).val + 1, h⟩ : Fin n) = ⟨p.val + (d + 1), h⟩ :=
                Fin.ext (by dsimp only; omega)
              rw [hf] at hst; omega
        have hlt : p.val + (q.val - p.val) < n := by omega
        have hle := hstep (q.val - p.val) hlt
        have hfin : (⟨p.val + (q.val - p.val), hlt⟩ : Fin n) = q :=
          Fin.ext (by dsimp only; omega)
        rw [hfin] at hle; omega
      have hle := hmono p q hpq.1
      have hp1 := hpq.1
      unfold arrowScalar
      split
      · rename_i hL1
        dsimp only at hL1
        split
        · rename_i hL2
          dsimp only [projInterval] at hL2
          split
          · split
            · rfl
            · rename_i hR2; exfalso; exact hR2 ⟨hL2.1, by omega⟩
          · rename_i hR1; dsimp only [projInterval] at hR1; exfalso; exact hR1 ⟨by omega, by omega⟩
        · rename_i hL2
          dsimp only [projInterval] at hL2
          rw [mul_zero]
          split
          · split
            · rename_i hR2; exfalso; exact hL2 ⟨hR2.1, by omega⟩
            · rw [mul_zero]
          · rw [zero_mul]
      · rename_i hL1
        dsimp only at hL1
        rw [zero_mul]
        split
        · rename_i hR1
          dsimp only [projInterval] at hR1
          split
          · rename_i hR2; exfalso; exact hL1 ⟨by omega, by omega⟩
          · rw [mul_zero]
        · rw [zero_mul] }

/-- The `d`-th cochain space `Hom_A(P_d(I), J)` of the minimal projective resolution
of `I` applied to `J`. -/
def Cochain (k : Type) [Field k] {n : Nat} (κ : Kupisch n)
    (I J : Interval κ) (d : Nat) : Type :=
  match projRes κ I d with
  | none => PUnit
  | some p => IntervalHom k (projInterval κ p) J

/-- Helper defining the zero cochain directly by matching on the option `o`. -/
def cochainZeroAux (k : Type) [Field k] {n : Nat} (κ : Kupisch n) (J : Interval κ) :
    (o : Option (Fin n)) →
      match o with
      | none => PUnit
      | some p => IntervalHom k (projInterval κ p) J
  | none => PUnit.unit
  | some p => homZero (projInterval κ p) J

/-- Zero element of the `d`-th cochain space `Cochain k κ I J d`. -/
def cochainZero (k : Type) [Field k] {n : Nat} (κ : Kupisch n)
    (I J : Interval κ) (d : Nat) : Cochain k κ I J d :=
  cochainZeroAux k κ J (projRes κ I d)

/-- Helper defining the coboundary map directly by matching on the `d`-th syzygy `s`. -/
def coboundaryAux (k : Type) [Field k] {n : Nat} (κ : Kupisch n) (J : Interval κ) :
    (s : Option (Interval κ)) →
      (match s.map Interval.a with
       | none => PUnit
       | some p => IntervalHom k (projInterval κ p) J) →
      (match (match s with | none => none | some K => syzygy κ K).map Interval.a with
       | none => PUnit
       | some p => IntervalHom k (projInterval κ p) J)
  | none, _ => PUnit.unit
  | some K, f =>
      if hlt : K.b.val + 1 < K.a.val + κ.c K.a then
        cast (by dsimp only; unfold syzygy; rw [dif_pos hlt]; rfl)
          (homComp f (projDiffHom k κ K.a
            ⟨K.b.val + 1, Nat.lt_of_lt_of_le hlt (κ.bound K.a)⟩
            ⟨by dsimp only; have := K.valid.1; omega, by dsimp only; exact hlt⟩))
      else
        cast (by dsimp only; unfold syzygy; rw [dif_neg hlt]; rfl) PUnit.unit

/-- The coboundary map `δ^d : Hom_A(P_d(I), J) → Hom_A(P_{d+1}(I), J)` induced by
precomposition with the projective resolution differential `P_{d+1}(I) → P_d(I)`. -/
def coboundary (k : Type) [Field k] {n : Nat} (κ : Kupisch n)
    (I J : Interval κ) (d : Nat) :
    Cochain k κ I J d → Cochain k κ I J (d + 1) :=
  coboundaryAux k κ J (syzygyIter κ I d)

/-- Genuine cohomology vanishing `Ext^d_A(I, J) = 0` (`d ≥ 1`): every `d`-cocycle
in `Hom_A(P_•(I), J)` is a `d`-coboundary. -/
def ExtVanishes (k : Type) [Field k] {n : Nat} (κ : Kupisch n)
    (I J : Interval κ) : Nat → Prop
  | 0 => True
  | d + 1 =>
      ∀ x : Cochain k κ I J (d + 1),
        coboundary k κ I J (d + 1) x = cochainZero k κ I J (d + 2) →
        ∃ y : Cochain k κ I J d, coboundary k κ I J d y = x

/-- A basic tilting module `T = ⨁_{r : Fin n} T r` over a linear Nakayama algebra `κ`:
`n` pairwise non-isomorphic indecomposable summands with `Ext^d(T, T) = 0` for all `d ≥ 1`. -/
def IsBasicTilting (k : Type) [Field k] {n : Nat} (κ : Kupisch n)
    (T : Fin n → Interval κ) : Prop :=
  (∀ r s : Fin n, T r = T s → r = s) ∧
  (∀ (r s : Fin n) (d : Nat), 1 ≤ d → ExtVanishes k κ (T r) (T s) d)

/-- The single-tilting relation on connected linear Nakayama algebras with `n` simples:
`κ₂` is isomorphic as a `k`-algebra to `End_{κ₁}(T)` for some basic tilting `κ₁`-module `T`. -/
def SingleTilted (k : Type) [Field k] {n : Nat} (κ₁ κ₂ : Kupisch n) : Prop :=
  ∃ T : Fin n → Interval κ₁,
    IsBasicTilting k κ₁ T ∧ Nonempty (EndAlgIso k κ₁ T κ₂)

/-- Symmetrized single-tilting relation: one algebra is isomorphic to the endomorphism
ring of a basic tilting module over the other. -/
def SymSingleTilted (k : Type) [Field k] {n : Nat} (κ₁ κ₂ : Kupisch n) : Prop :=
  SingleTilted k κ₁ κ₂ ∨ SingleTilted k κ₂ κ₁

/-- Iterated tilting relation: the reflexive-transitive closure of `SingleTilted`. -/
inductive IteratedTilted (k : Type) [Field k] {n : Nat} : Kupisch n → Kupisch n → Prop
  | refl (κ : Kupisch n) : IteratedTilted k κ κ
  | step {κ₁ κ₂ κ₃ : Kupisch n} :
      SingleTilted k κ₁ κ₂ → IteratedTilted k κ₂ κ₃ → IteratedTilted k κ₁ κ₃

/-- The hereditary linear Nakayama algebra `k A_3`, Kupisch series `(3, 2, 1)`. -/
def κ3Hereditary : Kupisch 3 :=
  { c := fun i => 3 - i.val
    admissible := fun i => by rcases i with ⟨v, hv⟩; dsimp only; split <;> omega
    bound := fun i => by rcases i with ⟨v, hv⟩; dsimp only; omega
    step := fun i h => by rcases i with ⟨v, hv⟩; dsimp only at h ⊢; omega }

/-- The radical-square-zero linear Nakayama algebra `k A_3 / rad^2`, Kupisch series `(2, 2, 1)`. -/
def κ3RadSqZero : Kupisch 3 :=
  { c := fun i => if i.val < 2 then 2 else 1
    admissible := fun i => by rcases i with ⟨v, hv⟩; dsimp only; split <;> split <;> omega
    bound := fun i => by rcases i with ⟨v, hv⟩; dsimp only; split <;> omega
    step := fun i h => by rcases i with ⟨v, hv⟩; dsimp only at h ⊢; split <;> split <;> omega }

/-- The hereditary linear Nakayama algebra `A = k A_4`, Kupisch series `(4, 3, 2, 1)`. -/
def κ4Hereditary : Kupisch 4 :=
  { c := fun i => 4 - i.val
    admissible := fun i => by rcases i with ⟨v, hv⟩; dsimp only; split <;> omega
    bound := fun i => by rcases i with ⟨v, hv⟩; dsimp only; omega
    step := fun i h => by rcases i with ⟨v, hv⟩; dsimp only at h ⊢; omega }

/-- The intermediate linear Nakayama algebra `C = k A_4 / ⟨α₂α₁⟩`, Kupisch series `(3, 2, 2, 1)`. -/
def κ4Mid : Kupisch 4 :=
  { c := fun i => match i.val with | 0 => 3 | 1 => 2 | 2 => 2 | _ => 1
    admissible := fun i => by
      rcases i with ⟨v, hv⟩; dsimp only
      match v with
      | 0 | 1 | 2 => simp
      | 3 => simp
      | _ + 4 => omega
    bound := fun i => by
      rcases i with ⟨v, hv⟩; dsimp only
      match v with
      | 0 | 1 | 2 | 3 => decide
      | _ + 4 => omega
    step := fun i h => by
      rcases i with ⟨v, hv⟩; dsimp only at h ⊢
      match v with
      | 0 | 1 | 2 => decide
      | _ + 3 => omega }

/-- The radical-square-zero linear Nakayama algebra `B = k A_4 / rad^2`, Kupisch series `(2, 2, 2, 1)`. -/
def κ4RadSqZero : Kupisch 4 :=
  { c := fun i => if i.val < 3 then 2 else 1
    admissible := fun i => by rcases i with ⟨v, hv⟩; dsimp only; split <;> split <;> omega
    bound := fun i => by rcases i with ⟨v, hv⟩; dsimp only; split <;> omega
    step := fun i h => by rcases i with ⟨v, hv⟩; dsimp only at h ⊢; split <;> split <;> omega }

/-- Main theorem for MO 279537:
1. Every connected linear Nakayama algebra `NakElem k κ` is an associative unital
   `k`-algebra and is single-tilted to itself.
2. For `n = 3`, `SingleTilted` is transitive (both algebras in `X_3` are mutually
   single-tilted).
3. For `n = 4` (Jeremy Rickard's counterexample), `A = κ4Hereditary` and
   `B = κ4RadSqZero` are connected in both directions by 2-step tilting sequences
   through `C = κ4Mid` (hence `IteratedTilted`), yet neither `SingleTilted k A B`
   nor `SingleTilted k B A` holds; thus neither `SingleTilted` nor `SymSingleTilted`
   is transitive (or an equivalence relation) on `X_4`.
4. Homological separation: `A` has global dimension `≤ 1` (`Ext^d_A = 0` for all `d ≥ 2`),
   whereas `B` has `Ext^3_B(S_0, S_3) ≠ 0`. -/
theorem main :
    ∀ (k : Type) [Field k],
      (∀ {n : Nat} (κ : Kupisch n) (x y z : NakElem k κ),
        nakMul (nakMul x y) z = nakMul x (nakMul y z) ∧
        nakMul nakOne x = x ∧ nakMul x nakOne = x ∧
        nakAdd x nakZero = x) ∧
      (∀ {n : Nat} (κ : Kupisch n), SingleTilted k κ κ) ∧
      (SingleTilted k κ3Hereditary κ3RadSqZero ∧
        SingleTilted k κ3RadSqZero κ3Hereditary) ∧
      (SingleTilted k κ4Hereditary κ4Mid ∧
        SingleTilted k κ4Mid κ4RadSqZero ∧
        SingleTilted k κ4RadSqZero κ4Mid ∧
        SingleTilted k κ4Mid κ4Hereditary) ∧
      (IteratedTilted k κ4Hereditary κ4RadSqZero ∧
        IteratedTilted k κ4RadSqZero κ4Hereditary) ∧
      (¬ SingleTilted k κ4Hereditary κ4RadSqZero ∧
        ¬ SingleTilted k κ4RadSqZero κ4Hereditary ∧
        ¬ SymSingleTilted k κ4Hereditary κ4RadSqZero) ∧
      (¬ (∀ κ₁ κ₂ κ₃ : Kupisch 4,
        SingleTilted k κ₁ κ₂ → SingleTilted k κ₂ κ₃ → SingleTilted k κ₁ κ₃) ∧
       ¬ (∀ κ₁ κ₂ κ₃ : Kupisch 4,
        SymSingleTilted k κ₁ κ₂ → SymSingleTilted k κ₂ κ₃ → SymSingleTilted k κ₁ κ₃)) ∧
      ((∀ (I J : Interval κ4Hereditary) (d : Nat), 2 ≤ d → ExtVanishes k κ4Hereditary I J d) ∧
        ¬ ExtVanishes k κ4RadSqZero (simpleInterval κ4RadSqZero ⟨0, by decide⟩)
            (simpleInterval κ4RadSqZero ⟨3, by decide⟩) 3) := by
  sorry

end OMA.S_mo_279537
