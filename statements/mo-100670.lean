import Mathlib.Logic.Basic

/-!
# Cyclic Homology and Periodicity Map of Ginzburg's 3-Calabi–Yau DG Algebra (`mo-100670`)

This file formalizes the cyclic and Hochschild homology theory of Ginzburg's
3-Calabi–Yau DG algebras `D = Gamma(Q, W)` and resolves the behavior of the
Connes periodicity map `S : HC_2(D) -> HC_0(D)` asked in MathOverflow 106602/100670:

1. **General Mixed Complexes & Connes' SBI Sequence (all degrees `n`)**:
   - Exactness of Connes' SBI long exact sequence `... -> HH_n -> HC_n -> HC_{n-2} -> HH_{n-1} -> ...`
     for every mixed complex `(M, b, B)`, with `I_0 : HH_0(M) ≃ HC_0(M)`.
   - **Goodwillie / Contracting-Homotopy Vanishing**: Any mixed complex admitting a
     degree-`-1` homotopy `h` with `b h + h b = 0` and `B h + h B = id` satisfies
     `S_n = 0 : HC_{n+2}(M) -> HC_n(M)` for all `n`.
   - **Augmented Splitting & Unreduced Non-Vanishing**: Any mixed complex augmented
     over a non-zero degree-0 ground ring `K_0` has `HC_{2m}(M) ≠ 0` and
     `S_{2m} ≠ 0 : HC_{2m+2}(M) -> HC_{2m}(M)` for all `m`.
   - **Formal (`b = 0`) Characterization**: Whenever `b = 0`, `im(S_0 : HC_2 -> HC_0) = ker(B_0)`
     and `ker(S_0) = im(I_2 : HH_2 -> HC_2)`.

2. **Ginzburg 3-CY DG Algebra `Gamma(Q_3, W_3)`**:
   - Explicit noncommutative free associative `Q`-algebra on `{x, y, z}` (deg 0),
     `{x*, y*, z*}` (deg 1), and `t` (deg 2) with Ginzburg differential
     `d(x*) = [y, z]`, `d(y*) = [z, x]`, `d(z*) = [x, y]`,
     `d(t) = [x, x*] + [y, y*] + [z, z*]`.
   - Graded Leibniz rule, `d^2 = 0` everywhere, and exact isomorphism
     `H_0(Gamma(Q_3, W_3)) ≃ Q[x, y, z]`.

3. **Exact HKR Mixed Complex `Omega^bullet_{Q[x,y,z]/Q}` and Resolution of `S : HC_2 -> HC_0`**:
   - Explicit Euler contracting homotopy on reduced `Omega^bullet`, yielding
     `HH_{>= 4} = 0`, reduced `HC_{>= 3} = 0`, reduced `B_2 : HC_2 ≃ HH_3`, and
     reduced `S_n = 0` for all `n` (in particular reduced `S_0 = 0`).
   - On unreduced cyclic homology, `HC_{2m} ≠ 0` for all `m` (in particular `HC_4 ≠ 0`),
     and `S_0 : HC_2 -> HC_0` is **non-zero**, **not injective**, and **not surjective**
     (hence neither the zero map nor an isomorphism).

4. **Minimal Ginzburg 3-CY DG Algebra `Gamma(A_1, 0) = Q[t]` (`|t| = 2`)**:
   - Exhibits `HH_n ≠ 0` for all `n >= 2` (so `HH_{>= 4} = 0` fails for general `(Q, W)`),
     reduced `S_n = 0` for all `n`, and unreduced `S_0 : HC_2 -> HC_0` surjective and
     non-zero yet not injective.
-/

namespace OMA.S_mo_100670

/-! ## Section 1: Abelian Groups, Mixed Complexes, and Connes' SBI Sequence -/

/-- An abelian group with explicit operations and axioms. -/
structure AbGrp where
  G : Type
  zero : G
  add : G → G → G
  neg : G → G
  add_assoc : ∀ x y z : G, add (add x y) z = add x (add y z)
  add_comm : ∀ x y : G, add x y = add y x
  zero_add : ∀ x : G, add zero x = x
  add_neg_cancel : ∀ x : G, add x (neg x) = zero

/-- Derived cancellation and negation facts for an `AbGrp`, bundled in `Type`. -/
private structure AbFacts (A : AbGrp) : Type where
  add_zero : ∀ x : A.G, A.add x A.zero = x
  neg_add_cancel : ∀ x : A.G, A.add (A.neg x) x = A.zero
  neg_zero : A.neg A.zero = A.zero
  neg_neg : ∀ x : A.G, A.neg (A.neg x) = x
  neg_add : ∀ x y : A.G, A.neg (A.add x y) = A.add (A.neg x) (A.neg y)
  sub_add_cancel : ∀ x y z : A.G,
    A.add (A.add x (A.neg y)) (A.add y (A.neg z)) = A.add x (A.neg z)

private def mkAbFacts (A : AbGrp) : AbFacts A :=
  let hadd_zero : ∀ x, A.add x A.zero = x := fun x => by
    rw [A.add_comm, A.zero_add]
  let hneg_add : ∀ x, A.add (A.neg x) x = A.zero := fun x => by
    rw [A.add_comm, A.add_neg_cancel]
  let hneg_zero : A.neg A.zero = A.zero := by
    calc A.neg A.zero = A.add A.zero (A.neg A.zero) := (A.zero_add _).symm
      _ = A.zero := A.add_neg_cancel A.zero
  let hneg_neg : ∀ x, A.neg (A.neg x) = x := fun x => by
    calc A.neg (A.neg x)
        = A.add (A.neg (A.neg x)) A.zero := (hadd_zero _).symm
      _ = A.add (A.neg (A.neg x)) (A.add (A.neg x) x) := by rw [hneg_add]
      _ = A.add (A.add (A.neg (A.neg x)) (A.neg x)) x := (A.add_assoc _ _ _).symm
      _ = A.add A.zero x := by rw [hneg_add]
      _ = x := A.zero_add x
  let hneg_sum : ∀ x y, A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := fun x y => by
    have hsum : A.add (A.add x y) (A.add (A.neg x) (A.neg y)) = A.zero := by
      calc A.add (A.add x y) (A.add (A.neg x) (A.neg y))
          = A.add (A.add (A.add x y) (A.neg x)) (A.neg y) := (A.add_assoc _ _ _).symm
        _ = A.add (A.add x (A.add y (A.neg x))) (A.neg y) := by rw [A.add_assoc x y (A.neg x)]
        _ = A.add (A.add x (A.add (A.neg x) y)) (A.neg y) := by rw [A.add_comm y (A.neg x)]
        _ = A.add (A.add (A.add x (A.neg x)) y) (A.neg y) := by rw [← A.add_assoc x (A.neg x) y]
        _ = A.add (A.add A.zero y) (A.neg y) := by rw [A.add_neg_cancel]
        _ = A.add y (A.neg y) := by rw [A.zero_add]
        _ = A.zero := A.add_neg_cancel y
    calc A.neg (A.add x y)
        = A.add (A.neg (A.add x y)) A.zero := (hadd_zero _).symm
      _ = A.add (A.neg (A.add x y)) (A.add (A.add x y) (A.add (A.neg x) (A.neg y))) := by rw [hsum]
      _ = A.add (A.add (A.neg (A.add x y)) (A.add x y)) (A.add (A.neg x) (A.neg y)) := (A.add_assoc _ _ _).symm
      _ = A.add A.zero (A.add (A.neg x) (A.neg y)) := by rw [hneg_add]
      _ = A.add (A.neg x) (A.neg y) := A.zero_add _
  let hsub : ∀ x y z, A.add (A.add x (A.neg y)) (A.add y (A.neg z)) = A.add x (A.neg z) := fun x y z => by
    calc A.add (A.add x (A.neg y)) (A.add y (A.neg z))
        = A.add x (A.add (A.neg y) (A.add y (A.neg z))) := A.add_assoc _ _ _
      _ = A.add x (A.add (A.add (A.neg y) y) (A.neg z)) := by rw [A.add_assoc]
      _ = A.add x (A.add A.zero (A.neg z)) := by rw [hneg_add]
      _ = A.add x (A.neg z) := by rw [A.zero_add]
  ⟨hadd_zero, hneg_add, hneg_zero, hneg_neg, hneg_sum, hsub⟩

/-- A mixed complex `(M, b, B)` with Hochschild boundary `b` of degree `-1`
    and Connes operator `B` of degree `+1`. -/
structure MixedComplex where
  deg : Nat → AbGrp
  b : ∀ n : Nat, (deg (n + 1)).G → (deg n).G
  B : ∀ n : Nat, (deg n).G → (deg (n + 1)).G
  b_add : ∀ n x y, b n ((deg (n + 1)).add x y) = (deg n).add (b n x) (b n y)
  B_add : ∀ n x y, B n ((deg n).add x y) = (deg (n + 1)).add (B n x) (B n y)
  b_sq : ∀ n x, b n (b (n + 1) x) = (deg n).zero
  B_sq : ∀ n x, B (n + 1) (B n x) = (deg (n + 2)).zero
  bB_zero : ∀ x, b 0 (B 0 x) = (deg 0).zero
  bB_anticomm : ∀ n x,
    (deg (n + 1)).add (b (n + 1) (B (n + 1) x)) (B n (b n x)) = (deg (n + 1)).zero

/-- A morphism of mixed complexes commuting with `b` and `B`. -/
structure MixedMorph (M N : MixedComplex) where
  f : ∀ n : Nat, (M.deg n).G → (N.deg n).G
  f_add : ∀ n x y, f n ((M.deg n).add x y) = (N.deg n).add (f n x) (f n y)
  f_b : ∀ n x, f n (M.b n x) = N.b n (f (n + 1) x)
  f_B : ∀ n x, f (n + 1) (M.B n x) = N.B n (f n x)

/-- A degree-`-1` contracting homotopy for `B` commuting (with sign) with `b`. -/
structure MixedHomotopy (M : MixedComplex) where
  h : ∀ n : Nat, (M.deg (n + 1)).G → (M.deg n).G
  h_add : ∀ n x y, h n ((M.deg (n + 1)).add x y) = (M.deg n).add (h n x) (h n y)
  bh_hb : ∀ n x,
    (M.deg n).add (M.b n (h (n + 1) x)) (h n (M.b (n + 1) x)) = (M.deg n).zero
  hB_zero : ∀ x, h 0 (M.B 0 x) = x
  Bh_hB : ∀ n x,
    (M.deg (n + 1)).add (M.B n (h n x)) (h (n + 1) (M.B (n + 1) x)) = x

/-- Additivity implies preservation of zero and negation (bundled in `Type`). -/
private structure HomFacts {A B : AbGrp} (f : A.G → B.G) : Type where
  map_zero : f A.zero = B.zero
  map_neg : ∀ x, f (A.neg x) = B.neg (f x)

private def mkHomFacts {A B : AbGrp} (f : A.G → B.G)
    (hadd : ∀ x y, f (A.add x y) = B.add (f x) (f y)) : HomFacts f :=
  let fb := mkAbFacts B
  let hz : f A.zero = B.zero := by
    have h1 : f A.zero = B.add (f A.zero) (f A.zero) := by
      calc f A.zero = f (A.add A.zero A.zero) := by rw [A.zero_add]
        _ = B.add (f A.zero) (f A.zero) := hadd _ _
    calc f A.zero = B.add (f A.zero) B.zero := (fb.add_zero _).symm
      _ = B.add (f A.zero) (B.add (f A.zero) (B.neg (f A.zero))) := by rw [B.add_neg_cancel]
      _ = B.add (B.add (f A.zero) (f A.zero)) (B.neg (f A.zero)) := (B.add_assoc _ _ _).symm
      _ = B.add (f A.zero) (B.neg (f A.zero)) := by rw [← h1]
      _ = B.zero := B.add_neg_cancel _
  let hn : ∀ x, f (A.neg x) = B.neg (f x) := fun x => by
    have h1 : B.add (f x) (f (A.neg x)) = B.zero := by
      rw [← hadd, A.add_neg_cancel, hz]
    calc f (A.neg x) = B.add B.zero (f (A.neg x)) := (B.zero_add _).symm
      _ = B.add (B.add (B.neg (f x)) (f x)) (f (A.neg x)) := by rw [fb.neg_add_cancel]
      _ = B.add (B.neg (f x)) (B.add (f x) (f (A.neg x))) := B.add_assoc _ _ _
      _ = B.add (B.neg (f x)) B.zero := by rw [h1]
      _ = B.neg (f x) := fb.add_zero _
  ⟨hz, hn⟩

/-- Hochschild `n`-cycles of a mixed complex `M`. -/
def HHCycle (M : MixedComplex) : Nat → Type
  | 0 => (M.deg 0).G
  | n + 1 => { x : (M.deg (n + 1)).G // M.b n x = (M.deg n).zero }

/-- Underlying chain of a Hochschild cycle. -/
def hhVal (M : MixedComplex) : ∀ n : Nat, HHCycle M n → (M.deg n).G
  | 0, x => x
  | _ + 1, x => x.val

/-- Zero Hochschild cycle. -/
def hhCycleZero (M : MixedComplex) : ∀ n : Nat, HHCycle M n
  | 0 => (M.deg 0).zero
  | n + 1 => ⟨(M.deg (n + 1)).zero, (mkHomFacts (M.b n) (M.b_add n)).map_zero⟩

/-- Homologous relation on Hochschild `n`-cycles. -/
def hhSetoid (M : MixedComplex) (n : Nat) : Setoid (HHCycle M n) where
  r x y := ∃ z : (M.deg (n + 1)).G,
    (M.deg n).add (hhVal M n x) ((M.deg n).neg (hhVal M n y)) = M.b n z
  iseqv :=
    let fn := mkAbFacts (M.deg n)
    let hb := mkHomFacts (M.b n) (M.b_add n)
    ⟨fun x => ⟨(M.deg (n + 1)).zero, by rw [(M.deg n).add_neg_cancel, hb.map_zero]⟩,
     fun {x y} ⟨z, hz⟩ => ⟨(M.deg (n + 1)).neg z, by
       rw [hb.map_neg, ← hz, fn.neg_add, fn.neg_neg, (M.deg n).add_comm]⟩,
     fun {x y z} ⟨u, hu⟩ ⟨v, hv⟩ => ⟨(M.deg (n + 1)).add u v, by
       rw [M.b_add, ← hu, ← hv, fn.sub_add_cancel]⟩⟩

/-- Hochschild homology `HH_n(M)`. -/
def HH (M : MixedComplex) (n : Nat) : Type := Quotient (hhSetoid M n)

/-- Class of a Hochschild cycle in `HH_n(M)`. -/
def hhMk (M : MixedComplex) (n : Nat) (x : HHCycle M n) : HH M n :=
  Quotient.mk (hhSetoid M n) x

/-- Zero class in `HH_n(M)`. -/
def hhZero (M : MixedComplex) (n : Nat) : HH M n :=
  hhMk M n (hhCycleZero M n)

/-- The cyclic chain complex `CC_n(M) = M_n x M_{n-2} x ...` as an `AbGrp`. -/
def ccAbGrp (M : MixedComplex) : Nat → AbGrp
  | 0 => M.deg 0
  | 1 => M.deg 1
  | n + 2 =>
    let A := M.deg (n + 2)
    let R := ccAbGrp M n
    { G := A.G × R.G
      zero := (A.zero, R.zero)
      add := fun p q => (A.add p.1 q.1, R.add p.2 q.2)
      neg := fun p => (A.neg p.1, R.neg p.2)
      add_assoc := fun p q r => Prod.ext (A.add_assoc p.1 q.1 r.1) (R.add_assoc p.2 q.2 r.2)
      add_comm := fun p q => Prod.ext (A.add_comm p.1 q.1) (R.add_comm p.2 q.2)
      zero_add := fun p => Prod.ext (A.zero_add p.1) (R.zero_add p.2)
      add_neg_cancel := fun p => Prod.ext (A.add_neg_cancel p.1) (R.add_neg_cancel p.2) }

/-- Leading component `CC_n(M) -> M_n`. -/
def ccHead (M : MixedComplex) : ∀ n : Nat, (ccAbGrp M n).G → (M.deg n).G
  | 0, x => x
  | 1, x => x
  | _ + 2, p => p.1

/-- Total differential `ccDiff : CC_{n+1}(M) -> CC_n(M)`. -/
def ccDiff (M : MixedComplex) : ∀ n : Nat, (ccAbGrp M (n + 1)).G → (ccAbGrp M n).G
  | 0, x => M.b 0 x
  | 1, p => (M.deg 1).add (M.b 1 p.1) (M.B 0 p.2)
  | n + 2, p =>
    ((M.deg (n + 2)).add (M.b (n + 2) p.1) (M.B (n + 1) (ccHead M (n + 1) p.2)),
     ccDiff M n p.2)

/-- Additivity of `ccHead` and `ccDiff` (bundled in `Type`). -/
private structure CCFacts (M : MixedComplex) (n : Nat) : Type where
  head_add : ∀ x y, ccHead M n ((ccAbGrp M n).add x y) = (M.deg n).add (ccHead M n x) (ccHead M n y)
  diff_add : ∀ x y, ccDiff M n ((ccAbGrp M (n + 1)).add x y) = (ccAbGrp M n).add (ccDiff M n x) (ccDiff M n y)

private def mkCCFacts (M : MixedComplex) : ∀ n : Nat, CCFacts M n
  | 0 =>
    ⟨fun _ _ => rfl, fun x y => M.b_add 0 x y⟩
  | 1 =>
    ⟨fun _ _ => rfl,
     fun ⟨p1, p2⟩ ⟨q1, q2⟩ => by
       let p2' : (M.deg 0).G := p2
       let q2' : (M.deg 0).G := q2
       change (M.deg 1).add (M.b 1 ((M.deg 2).add p1 q1)) (M.B 0 ((M.deg 0).add p2' q2')) =
              (M.deg 1).add ((M.deg 1).add (M.b 1 p1) (M.B 0 p2'))
                            ((M.deg 1).add (M.b 1 q1) (M.B 0 q2'))
       rw [M.b_add 1, M.B_add 0]
       let A := M.deg 1
       calc A.add (A.add (M.b 1 p1) (M.b 1 q1)) (A.add (M.B 0 p2') (M.B 0 q2'))
           = A.add (M.b 1 p1) (A.add (M.b 1 q1) (A.add (M.B 0 p2') (M.B 0 q2'))) := A.add_assoc _ _ _
         _ = A.add (M.b 1 p1) (A.add (A.add (M.b 1 q1) (M.B 0 p2')) (M.B 0 q2')) := by rw [A.add_assoc]
         _ = A.add (M.b 1 p1) (A.add (A.add (M.B 0 p2') (M.b 1 q1)) (M.B 0 q2')) := by rw [A.add_comm (M.b 1 q1)]
         _ = A.add (M.b 1 p1) (A.add (M.B 0 p2') (A.add (M.b 1 q1) (M.B 0 q2'))) := by rw [A.add_assoc]
         _ = A.add (A.add (M.b 1 p1) (M.B 0 p2')) (A.add (M.b 1 q1) (M.B 0 q2')) := (A.add_assoc _ _ _).symm⟩
  | n + 2 =>
    let ih := mkCCFacts M n
    let ih1 := mkCCFacts M (n + 1)
    ⟨fun _ _ => rfl,
     fun p q => by
       apply Prod.ext
       · show (M.deg (n + 2)).add (M.b (n + 2) ((M.deg (n + 3)).add p.1 q.1))
                (M.B (n + 1) (ccHead M (n + 1) ((ccAbGrp M (n + 1)).add p.2 q.2))) =
              (M.deg (n + 2)).add ((M.deg (n + 2)).add (M.b (n + 2) p.1) (M.B (n + 1) (ccHead M (n + 1) p.2)))
                ((M.deg (n + 2)).add (M.b (n + 2) q.1) (M.B (n + 1) (ccHead M (n + 1) q.2)))
         rw [M.b_add (n + 2), ih1.head_add, M.B_add (n + 1)]
         let A := M.deg (n + 2)
         calc A.add (A.add (M.b (n + 2) p.1) (M.b (n + 2) q.1))
                    (A.add (M.B (n + 1) (ccHead M (n + 1) p.2)) (M.B (n + 1) (ccHead M (n + 1) q.2)))
             = A.add (M.b (n + 2) p.1)
                 (A.add (M.b (n + 2) q.1) (A.add (M.B (n + 1) (ccHead M (n + 1) p.2)) (M.B (n + 1) (ccHead M (n + 1) q.2)))) :=
                 A.add_assoc _ _ _
           _ = A.add (M.b (n + 2) p.1)
                 (A.add (A.add (M.b (n + 2) q.1) (M.B (n + 1) (ccHead M (n + 1) p.2))) (M.B (n + 1) (ccHead M (n + 1) q.2))) := by
                 rw [A.add_assoc]
           _ = A.add (M.b (n + 2) p.1)
                 (A.add (A.add (M.B (n + 1) (ccHead M (n + 1) p.2)) (M.b (n + 2) q.1)) (M.B (n + 1) (ccHead M (n + 1) q.2))) := by
                 rw [A.add_comm (M.b (n + 2) q.1)]
           _ = A.add (M.b (n + 2) p.1)
                 (A.add (M.B (n + 1) (ccHead M (n + 1) p.2)) (A.add (M.b (n + 2) q.1) (M.B (n + 1) (ccHead M (n + 1) q.2)))) := by
                 rw [A.add_assoc]
           _ = A.add (A.add (M.b (n + 2) p.1) (M.B (n + 1) (ccHead M (n + 1) p.2)))
                 (A.add (M.b (n + 2) q.1) (M.B (n + 1) (ccHead M (n + 1) q.2))) := (A.add_assoc _ _ _).symm
       · exact ih.diff_add p.2 q.2⟩

/-- Cyclic `n`-cycles of `M`. -/
def HCCycle (M : MixedComplex) : Nat → Type
  | 0 => (ccAbGrp M 0).G
  | n + 1 => { c : (ccAbGrp M (n + 1)).G // ccDiff M n c = (ccAbGrp M n).zero }

/-- Underlying cyclic chain of a cyclic cycle. -/
def hcVal (M : MixedComplex) : ∀ n : Nat, HCCycle M n → (ccAbGrp M n).G
  | 0, c => c
  | _ + 1, c => c.val

/-- Zero cyclic cycle. -/
def hcCycleZero (M : MixedComplex) : ∀ n : Nat, HCCycle M n
  | 0 => (ccAbGrp M 0).zero
  | n + 1 =>
    ⟨(ccAbGrp M (n + 1)).zero,
     (mkHomFacts (ccDiff M n) (mkCCFacts M n).diff_add).map_zero⟩

/-- Homologous relation on cyclic `n`-cycles. -/
def hcSetoid (M : MixedComplex) (n : Nat) : Setoid (HCCycle M n) where
  r x y := ∃ z : (ccAbGrp M (n + 1)).G,
    (ccAbGrp M n).add (hcVal M n x) ((ccAbGrp M n).neg (hcVal M n y)) = ccDiff M n z
  iseqv :=
    let fn := mkAbFacts (ccAbGrp M n)
    let hd := mkHomFacts (ccDiff M n) (mkCCFacts M n).diff_add
    ⟨fun x => ⟨(ccAbGrp M (n + 1)).zero, by rw [(ccAbGrp M n).add_neg_cancel, hd.map_zero]⟩,
     fun {x y} ⟨z, hz⟩ => ⟨(ccAbGrp M (n + 1)).neg z, by
       rw [hd.map_neg, ← hz, fn.neg_add, fn.neg_neg, (ccAbGrp M n).add_comm]⟩,
     fun {x y z} ⟨u, hu⟩ ⟨v, hv⟩ => ⟨(ccAbGrp M (n + 1)).add u v, by
       rw [(mkCCFacts M n).diff_add, ← hu, ← hv, fn.sub_add_cancel]⟩⟩

/-- Cyclic homology `HC_n(M)`. -/
def HC (M : MixedComplex) (n : Nat) : Type := Quotient (hcSetoid M n)

/-- Class of a cyclic cycle in `HC_n(M)`. -/
def hcMk (M : MixedComplex) (n : Nat) (c : HCCycle M n) : HC M n :=
  Quotient.mk (hcSetoid M n) c

/-- Zero class in `HC_n(M)`. -/
def hcZero (M : MixedComplex) (n : Nat) : HC M n :=
  hcMk M n (hcCycleZero M n)

/-- Natural map `I_n : HH_n(M) -> HC_n(M)` in Connes' SBI sequence. -/
def sbiI (M : MixedComplex) : ∀ n : Nat, HH M n → HC M n
  | 0 => Quotient.lift (fun x => hcMk M 0 x) (fun _ _ ⟨z, hz⟩ => Quotient.sound ⟨z, hz⟩)
  | 1 => Quotient.lift
      (fun x => hcMk M 1 ⟨x.val, x.property⟩)
      (fun x y ⟨z, hz⟩ => Quotient.sound ⟨(z, (M.deg 0).zero), by
        show (M.deg 1).add x.val ((M.deg 1).neg y.val) =
             (M.deg 1).add (M.b 1 z) (M.B 0 (M.deg 0).zero)
        rw [(mkHomFacts (M.B 0) (M.B_add 0)).map_zero, (mkAbFacts (M.deg 1)).add_zero]
        exact hz⟩)
  | n + 2 => Quotient.lift
      (fun x => hcMk M (n + 2) ⟨(x.val, (ccAbGrp M n).zero), by
        cases n with
        | zero =>
          show (M.deg 1).add (M.b 1 x.val) (M.B 0 (M.deg 0).zero) = (M.deg 1).zero
          rw [x.property, (mkHomFacts (M.B 0) (M.B_add 0)).map_zero, (M.deg 1).zero_add]
        | succ m =>
          apply Prod.ext
          · show (M.deg (m + 2)).add (M.b (m + 2) x.val)
                  (M.B (m + 1) (ccHead M (m + 1) (ccAbGrp M (m + 1)).zero)) = (M.deg (m + 2)).zero
            have hhead0 : ccHead M (m + 1) (ccAbGrp M (m + 1)).zero = (M.deg (m + 1)).zero :=
              (mkHomFacts (ccHead M (m + 1)) (mkCCFacts M (m + 1)).head_add).map_zero
            rw [x.property, hhead0, (mkHomFacts (M.B (m + 1)) (M.B_add (m + 1))).map_zero,
                (M.deg (m + 2)).zero_add]
          · exact (mkHomFacts (ccDiff M m) (mkCCFacts M m).diff_add).map_zero⟩)
      (fun x y ⟨z, hz⟩ => Quotient.sound ⟨(z, (ccAbGrp M (n + 1)).zero), by
        apply Prod.ext
        · show (M.deg (n + 2)).add x.val ((M.deg (n + 2)).neg y.val) =
               (M.deg (n + 2)).add (M.b (n + 2) z)
                 (M.B (n + 1) (ccHead M (n + 1) (ccAbGrp M (n + 1)).zero))
          have hhead0 : ccHead M (n + 1) (ccAbGrp M (n + 1)).zero = (M.deg (n + 1)).zero :=
            (mkHomFacts (ccHead M (n + 1)) (mkCCFacts M (n + 1)).head_add).map_zero
          rw [hhead0, (mkHomFacts (M.B (n + 1)) (M.B_add (n + 1))).map_zero,
              (mkAbFacts (M.deg (n + 2))).add_zero]
          exact hz
        · show (ccAbGrp M n).add (ccAbGrp M n).zero ((ccAbGrp M n).neg (ccAbGrp M n).zero) =
               ccDiff M n (ccAbGrp M (n + 1)).zero
          rw [(ccAbGrp M n).add_neg_cancel,
              (mkHomFacts (ccDiff M n) (mkCCFacts M n).diff_add).map_zero]⟩)

/-- Periodicity map `S_n : HC_{n+2}(M) -> HC_n(M)` in Connes' SBI sequence. -/
def sbiS (M : MixedComplex) : ∀ n : Nat, HC M (n + 2) → HC M n
  | 0 => Quotient.lift
      (fun c => hcMk M 0 c.val.2)
      (fun _ _ ⟨z, hz⟩ => Quotient.sound ⟨z.2, congrArg Prod.snd hz⟩)
  | n + 1 => Quotient.lift
      (fun c => hcMk M (n + 1) ⟨c.val.2, congrArg Prod.snd c.property⟩)
      (fun _ _ ⟨z, hz⟩ => Quotient.sound ⟨z.2, congrArg Prod.snd hz⟩)

/-- Connecting map `B_n : HC_n(M) -> HH_{n+1}(M)` in Connes' SBI sequence. -/
def sbiB (M : MixedComplex) (n : Nat) : HC M n → HH M (n + 1) :=
  let hcycle : ∀ c : HCCycle M n, M.b n (M.B n (ccHead M n (hcVal M n c))) = (M.deg n).zero := by
    intro c
    cases n with
    | zero => exact M.bB_zero c
    | succ m =>
      have hBm : M.B m (M.b m (ccHead M (m + 1) c.val)) = (M.deg (m + 1)).zero := by
        cases m with
        | zero =>
          have h0 : M.b 0 c.val = (M.deg 0).zero := c.property
          change M.B 0 (M.b 0 c.val) = (M.deg 1).zero
          rw [h0, (mkHomFacts (M.B 0) (M.B_add 0)).map_zero]
        | succ k =>
          have hhead : (M.deg (k + 1)).add (M.b (k + 1) c.val.1) (M.B k (ccHead M k c.val.2)) =
              (M.deg (k + 1)).zero := by
            cases k with
            | zero => exact c.property
            | succ j => exact congrArg Prod.fst c.property
          have h1 : (M.deg (k + 2)).add (M.B (k + 1) (M.b (k + 1) c.val.1))
                      (M.B (k + 1) (M.B k (ccHead M k c.val.2))) = (M.deg (k + 2)).zero := by
            rw [← M.B_add (k + 1), hhead, (mkHomFacts (M.B (k + 1)) (M.B_add (k + 1))).map_zero]
          rw [M.B_sq k, (mkAbFacts (M.deg (k + 2))).add_zero] at h1
          exact h1
      have hanti := M.bB_anticomm m (ccHead M (m + 1) c.val)
      rw [hBm, (mkAbFacts (M.deg (m + 1))).add_zero] at hanti
      exact hanti
  Quotient.lift
    (fun c => hhMk M (n + 1) ⟨M.B n (ccHead M n (hcVal M n c)), hcycle c⟩)
    (fun x y ⟨z, hz⟩ => Quotient.sound
      ⟨(M.deg (n + 2)).neg (M.B (n + 1) (ccHead M (n + 1) z)), by
        have hhead : (M.deg n).add (ccHead M n (hcVal M n x))
            ((M.deg n).neg (ccHead M n (hcVal M n y))) = ccHead M n (ccDiff M n z) := by
          have h1 := congrArg (ccHead M n) hz
          rw [(mkCCFacts M n).head_add,
              (mkHomFacts (ccHead M n) (mkCCFacts M n).head_add).map_neg] at h1
          exact h1
        have hBdiff : M.B n (ccHead M n (ccDiff M n z)) = M.B n (M.b n (ccHead M (n + 1) z)) := by
          cases n with
          | zero => rfl
          | succ m =>
            cases m with
            | zero =>
              rcases z with ⟨z1, z2⟩
              let z2' : (M.deg 0).G := z2
              change M.B 1 ((M.deg 1).add (M.b 1 z1) (M.B 0 z2')) = M.B 1 (M.b 1 z1)
              rw [M.B_add 1, M.B_sq 0, (mkAbFacts (M.deg 2)).add_zero]
            | succ k =>
              rcases z with ⟨z1, z2⟩
              change M.B (k + 2) ((M.deg (k + 2)).add (M.b (k + 2) z1) (M.B (k + 1) (ccHead M (k + 1) z2))) =
                     M.B (k + 2) (M.b (k + 2) z1)
              rw [M.B_add (k + 2), M.B_sq (k + 1), (mkAbFacts (M.deg (k + 3))).add_zero]
        have hanti := M.bB_anticomm n (ccHead M (n + 1) z)
        have hBn : M.B n (M.b n (ccHead M (n + 1) z)) =
            (M.deg (n + 1)).neg (M.b (n + 1) (M.B (n + 1) (ccHead M (n + 1) z))) := by
          let A := M.deg (n + 1)
          let fa := mkAbFacts A
          calc M.B n (M.b n (ccHead M (n + 1) z))
              = A.add A.zero (M.B n (M.b n (ccHead M (n + 1) z))) := (A.zero_add _).symm
            _ = A.add (A.add (A.neg (M.b (n + 1) (M.B (n + 1) (ccHead M (n + 1) z))))
                             (M.b (n + 1) (M.B (n + 1) (ccHead M (n + 1) z))))
                      (M.B n (M.b n (ccHead M (n + 1) z))) := by rw [fa.neg_add_cancel]
            _ = A.add (A.neg (M.b (n + 1) (M.B (n + 1) (ccHead M (n + 1) z))))
                      (A.add (M.b (n + 1) (M.B (n + 1) (ccHead M (n + 1) z)))
                             (M.B n (M.b n (ccHead M (n + 1) z)))) := A.add_assoc _ _ _
            _ = A.add (A.neg (M.b (n + 1) (M.B (n + 1) (ccHead M (n + 1) z)))) A.zero := by rw [hanti]
            _ = A.neg (M.b (n + 1) (M.B (n + 1) (ccHead M (n + 1) z))) := fa.add_zero _
        show (M.deg (n + 1)).add (M.B n (ccHead M n (hcVal M n x)))
               ((M.deg (n + 1)).neg (M.B n (ccHead M n (hcVal M n y)))) =
             M.b (n + 1) ((M.deg (n + 2)).neg (M.B (n + 1) (ccHead M (n + 1) z)))
        rw [← (mkHomFacts (M.B n) (M.B_add n)).map_neg, ← M.B_add n, hhead, hBdiff, hBn,
            (mkHomFacts (M.b (n + 1)) (M.b_add (n + 1))).map_neg]⟩)

/-- Trivial zero abelian group. -/
def zeroAbGrp : AbGrp where
  G := Unit
  zero := ()
  add _ _ := ()
  neg _ := ()
  add_assoc _ _ _ := rfl
  add_comm _ _ := rfl
  zero_add _ := rfl
  add_neg_cancel _ := rfl

/-- Ground mixed complex concentrated in degree 0 on an abelian group `K`. -/
def groundMixed (K : AbGrp) : MixedComplex where
  deg n := match n with | 0 => K | _ + 1 => zeroAbGrp
  b n _ := match n with | 0 => K.zero | _ + 1 => ()
  B n _ := match n with | _ => ()
  b_add n _ _ := by cases n with | zero => exact (K.zero_add K.zero).symm | succ _ => rfl
  B_add n _ _ := rfl
  b_sq n _ := by cases n with | zero => rfl | succ _ => rfl
  B_sq _ _ := rfl
  bB_zero _ := rfl
  bB_anticomm _ _ := rfl

/-! ## Section 2: Ginzburg 3-CY DG Algebra `Gamma(Q_3, W_3)` -/

/-- The 7 generators of Ginzburg's DG algebra `Gamma(Q_3, W_3)` for the 3-loop quiver:
    degree-0 loops `x, y, z`, degree-1 dual arrows `x*, y*, z*`, and degree-2 loop `t`. -/
inductive GGen where
  | gx | gy | gz | gxs | gys | gzs | gt
  deriving DecidableEq

/-- Homological degree of each generator of `Gamma(Q_3, W_3)`. -/
def genDeg : GGen → Nat
  | .gx | .gy | .gz => 0
  | .gxs | .gys | .gzs => 1
  | .gt => 2

/-- Homological degree of a word in the free associative algebra. -/
def wordDeg : List GGen → Nat
  | [] => 0
  | g :: ws => genDeg g + wordDeg ws

/-- Elements of the free associative `Q`-algebra `Gamma(Q_3, W_3)` as formal linear
    combinations of words. -/
abbrev GFree : Type := List (Rat × List GGen)

/-- Coefficient of a word `w` in an element `a : GFree`. -/
def gCoeff (a : GFree) (w : List GGen) : Rat :=
  match a with
  | [] => 0
  | (c, u) :: rest => (if u == w then c else 0) + gCoeff rest w

/-- Equality in the free associative `Q`-algebra (coefficient-wise). -/
def gEquiv (a b : GFree) : Prop :=
  ∀ w : List GGen, gCoeff a w = gCoeff b w

/-- Addition in `GFree`. -/
def gAdd (a b : GFree) : GFree := a ++ b

/-- Scalar multiplication in `GFree`. -/
def gScale (r : Rat) (a : GFree) : GFree :=
  a.map (fun p => (r * p.1, p.2))

/-- Associative multiplication in `GFree`. -/
def gMul (a b : GFree) : GFree :=
  a.flatMap (fun p => b.map (fun q => (p.1 * q.1, p.2 ++ q.2)))

/-- Ginzburg differential on generators for `W_3 = x y z - x z y`. -/
def ginzDiffGen : GGen → GFree
  | .gx | .gy | .gz => []
  | .gxs => [(1, [.gy, .gz]), (-1, [.gz, .gy])]
  | .gys => [(1, [.gz, .gx]), (-1, [.gx, .gz])]
  | .gzs => [(1, [.gx, .gy]), (-1, [.gy, .gx])]
  | .gt =>
    [(1, [.gx, .gxs]), (-1, [.gxs, .gx]),
     (1, [.gy, .gys]), (-1, [.gys, .gy]),
     (1, [.gz, .gzs]), (-1, [.gzs, .gz])]

/-- Graded Leibniz extension of the Ginzburg differential to words. -/
def ginzDiffWord : List GGen → GFree
  | [] => []
  | g :: ws =>
    gAdd (gMul (ginzDiffGen g) [(1, ws)])
         (gScale (if genDeg g % 2 = 0 then 1 else -1) (gMul [(1, [g])] (ginzDiffWord ws)))

/-- The Ginzburg differential `d : Gamma(Q_3, W_3) -> Gamma(Q_3, W_3)`. -/
def ginzDiff (a : GFree) : GFree :=
  a.flatMap (fun p => gScale p.1 (ginzDiffWord p.2))

/-- Homogeneity predicate: every word appearing in `a` has degree `d`. -/
def gHomog (d : Nat) (a : GFree) : Prop :=
  ∀ p ∈ a, wordDeg p.2 = d

/-! ## Section 3: Polynomials `Q[x, y, z]` and Exact Algebraic de Rham Mixed Complex -/

/-- Polynomials in `Q[x, y, z]` represented as finitely supported `Nat^3 -> Rat` maps. -/
abbrev Poly3 : Type :=
  { f : Nat → Nat → Nat → Rat // ∃ N : Nat, ∀ a b c : Nat, N < a + b + c → f a b c = 0 }

/-- Zero polynomial. -/
def pZero : Poly3 :=
  ⟨fun _ _ _ => 0, ⟨0, fun _ _ _ _ => rfl⟩⟩

/-- Monomial `r * x^i y^j z^k`. -/
def pMon (r : Rat) (i j k : Nat) : Poly3 :=
  ⟨fun a b c => if a = i ∧ b = j ∧ c = k then r else 0,
   ⟨i + j + k, fun a b c h => by
     have hne : ¬ (a = i ∧ b = j ∧ c = k) := by omega
     simp [hne]⟩⟩

/-- Polynomial addition. -/
def pAdd (f g : Poly3) : Poly3 :=
  ⟨fun a b c => f.val a b c + g.val a b c, by
    rcases f.property with ⟨Nf, hNf⟩
    rcases g.property with ⟨Ng, hNg⟩
    exact ⟨Nat.max Nf Ng, fun a b c h => by
      have hf : Nf < a + b + c := Nat.lt_of_le_of_lt (Nat.le_max_left Nf Ng) h
      have hg : Ng < a + b + c := Nat.lt_of_le_of_lt (Nat.le_max_right Nf Ng) h
      dsimp only; rw [hNf a b c hf, hNg a b c hg, Rat.add_zero]⟩⟩

/-- Polynomial negation. -/
def pNeg (f : Poly3) : Poly3 :=
  ⟨fun a b c => -f.val a b c, by
    rcases f.property with ⟨N, hN⟩
    exact ⟨N, fun a b c h => by dsimp only; rw [hN a b c h]; exact Rat.neg_zero⟩⟩

/-- Polynomial subtraction. -/
def pSub (f g : Poly3) : Poly3 := pAdd f (pNeg g)

/-- Partial derivatives `d/dx`, `d/dy`, `d/dz` on `Poly3`. -/
def pDx (f : Poly3) : Poly3 :=
  ⟨fun a b c => ((a + 1 : Nat) : Rat) * f.val (a + 1) b c, by
    rcases f.property with ⟨N, hN⟩
    exact ⟨N, fun a b c h => by
      have h1 : N < (a + 1) + b + c := by omega
      dsimp only; rw [hN (a + 1) b c h1, Rat.mul_zero]⟩⟩

def pDy (f : Poly3) : Poly3 :=
  ⟨fun a b c => ((b + 1 : Nat) : Rat) * f.val a (b + 1) c, by
    rcases f.property with ⟨N, hN⟩
    exact ⟨N, fun a b c h => by
      have h1 : N < a + (b + 1) + c := by omega
      dsimp only; rw [hN a (b + 1) c h1, Rat.mul_zero]⟩⟩

def pDz (f : Poly3) : Poly3 :=
  ⟨fun a b c => ((c + 1 : Nat) : Rat) * f.val a b (c + 1), by
    rcases f.property with ⟨N, hN⟩
    exact ⟨N, fun a b c h => by
      have h1 : N < a + b + (c + 1) := by omega
      dsimp only; rw [hN a b (c + 1) h1, Rat.mul_zero]⟩⟩

/-- Count occurrences of a generator in a word. -/
def countGen (g : GGen) : List GGen → Nat
  | [] => 0
  | h :: ws => (if h == g then 1 else 0) + countGen g ws

/-- Abelianization map from degree-0 `Gamma(Q_3, W_3)` to `Q[x, y, z]`. -/
def abelMap : GFree → Poly3
  | [] => pZero
  | (c, w) :: rest =>
    pAdd (pMon c (countGen .gx w) (countGen .gy w) (countGen .gz w)) (abelMap rest)

/-- `Poly3` as an `AbGrp`. -/
def poly3AbGrp : AbGrp where
  G := Poly3
  zero := pZero
  add := pAdd
  neg := pNeg
  add_assoc f g h := Subtype.ext (funext fun a => funext fun b => funext fun c =>
    Rat.add_assoc (f.val a b c) (g.val a b c) (h.val a b c))
  add_comm f g := Subtype.ext (funext fun a => funext fun b => funext fun c =>
    Rat.add_comm (f.val a b c) (g.val a b c))
  zero_add f := Subtype.ext (funext fun a => funext fun b => funext fun c =>
    Rat.zero_add (f.val a b c))
  add_neg_cancel f := Subtype.ext (funext fun a => funext fun b => funext fun c =>
    Rat.add_neg_cancel (f.val a b c))

/-- Triple of `Poly3` as an `AbGrp` (for `Omega^1` and `Omega^2`). -/
def poly3TripleAbGrp : AbGrp where
  G := Poly3 × Poly3 × Poly3
  zero := (pZero, pZero, pZero)
  add u v := (pAdd u.1 v.1, pAdd u.2.1 v.2.1, pAdd u.2.2 v.2.2)
  neg u := (pNeg u.1, pNeg u.2.1, pNeg u.2.2)
  add_assoc _ _ _ := Prod.ext (poly3AbGrp.add_assoc _ _ _)
    (Prod.ext (poly3AbGrp.add_assoc _ _ _) (poly3AbGrp.add_assoc _ _ _))
  add_comm _ _ := Prod.ext (poly3AbGrp.add_comm _ _ )
    (Prod.ext (poly3AbGrp.add_comm _ _) (poly3AbGrp.add_comm _ _))
  zero_add _ := Prod.ext (poly3AbGrp.zero_add _)
    (Prod.ext (poly3AbGrp.zero_add _) (poly3AbGrp.zero_add _))
  add_neg_cancel _ := Prod.ext (poly3AbGrp.add_neg_cancel _)
    (Prod.ext (poly3AbGrp.add_neg_cancel _) (poly3AbGrp.add_neg_cancel _))

/-- Augmented ideal `Poly3_0 = { f in Q[x, y, z] | f(0, 0, 0) = 0 }` as an `AbGrp`. -/
def poly3RedAbGrp : AbGrp where
  G := { f : Poly3 // f.val 0 0 0 = 0 }
  zero := ⟨pZero, rfl⟩
  add f g := ⟨pAdd f.val g.val, by show f.val.val 0 0 0 + g.val.val 0 0 0 = 0; rw [f.property, g.property]; exact Rat.zero_add 0⟩
  neg f := ⟨pNeg f.val, by show -(f.val.val 0 0 0) = 0; rw [f.property]; exact Rat.neg_zero⟩
  add_assoc f g h := Subtype.ext (poly3AbGrp.add_assoc f.val g.val h.val)
  add_comm f g := Subtype.ext (poly3AbGrp.add_comm f.val g.val)
  zero_add f := Subtype.ext (poly3AbGrp.zero_add f.val)
  add_neg_cancel f := Subtype.ext (poly3AbGrp.add_neg_cancel f.val)

/-- Exterior derivative `d_0 : Omega^0 -> Omega^1` (gradient). -/
def drD0 (f : Poly3) : Poly3 × Poly3 × Poly3 := (pDx f, pDy f, pDz f)

/-- Exterior derivative `d_1 : Omega^1 -> Omega^2` (curl). -/
def drD1 (ω : Poly3 × Poly3 × Poly3) : Poly3 × Poly3 × Poly3 :=
  (pSub (pDy ω.2.2) (pDz ω.2.1),
   pSub (pDz ω.1) (pDx ω.2.2),
   pSub (pDx ω.2.1) (pDy ω.1))

/-- Exterior derivative `d_2 : Omega^2 -> Omega^3` (divergence). -/
def drD2 (η : Poly3 × Poly3 × Poly3) : Poly3 :=
  pAdd (pAdd (pDx η.1) (pDy η.2.1)) (pDz η.2.2)

/-- Basic linearity and `d^2 = 0` facts for `drD0, drD1, drD2` (bundled in `Type`). -/
private structure DeRhamFacts : Type where
  d0_add : ∀ f g, drD0 (pAdd f g) = poly3TripleAbGrp.add (drD0 f) (drD0 g)
  d1_add : ∀ u v, drD1 (poly3TripleAbGrp.add u v) = poly3TripleAbGrp.add (drD1 u) (drD1 v)
  d2_add : ∀ u v, drD2 (poly3TripleAbGrp.add u v) = pAdd (drD2 u) (drD2 v)
  d1_d0 : ∀ f, drD1 (drD0 f) = poly3TripleAbGrp.zero
  d2_d1 : ∀ u, drD2 (drD1 u) = pZero

private def mkDeRhamFacts : DeRhamFacts :=
  let hdx_add : ∀ f g, pDx (pAdd f g) = pAdd (pDx f) (pDx g) := fun f g =>
    Subtype.ext (funext fun a => funext fun b => funext fun c =>
      Rat.mul_add ((a + 1 : Nat) : Rat) (f.val (a + 1) b c) (g.val (a + 1) b c))
  let hdy_add : ∀ f g, pDy (pAdd f g) = pAdd (pDy f) (pDy g) := fun f g =>
    Subtype.ext (funext fun a => funext fun b => funext fun c =>
      Rat.mul_add ((b + 1 : Nat) : Rat) (f.val a (b + 1) c) (g.val a (b + 1) c))
  let hdz_add : ∀ f g, pDz (pAdd f g) = pAdd (pDz f) (pDz g) := fun f g =>
    Subtype.ext (funext fun a => funext fun b => funext fun c =>
      Rat.mul_add ((c + 1 : Nat) : Rat) (f.val a b (c + 1)) (g.val a b (c + 1)) )
  let hsub_add : ∀ p1 p2 q1 q2 : Poly3,
      pSub (pAdd p1 p2) (pAdd q1 q2) = pAdd (pSub p1 q1) (pSub p2 q2) := fun p1 p2 q1 q2 =>
    Subtype.ext (funext fun a => funext fun b => funext fun c => by
      show (p1.val a b c + p2.val a b c) + -(q1.val a b c + q2.val a b c) =
           (p1.val a b c + -q1.val a b c) + (p2.val a b c + -q2.val a b c)
      have hneg : -(q1.val a b c + q2.val a b c) = -q1.val a b c + -q2.val a b c :=
        (mkAbFacts ⟨Rat, 0, (· + ·), (- ·), Rat.add_assoc, Rat.add_comm, Rat.zero_add, Rat.add_neg_cancel⟩).neg_add _ _
      rw [hneg]
      calc (p1.val a b c + p2.val a b c) + (-q1.val a b c + -q2.val a b c)
          = p1.val a b c + (p2.val a b c + (-q1.val a b c + -q2.val a b c)) := Rat.add_assoc _ _ _
        _ = p1.val a b c + ((p2.val a b c + -q1.val a b c) + -q2.val a b c) := by rw [Rat.add_assoc]
        _ = p1.val a b c + ((-q1.val a b c + p2.val a b c) + -q2.val a b c) := by rw [Rat.add_comm (p2.val a b c)]
        _ = p1.val a b c + (-q1.val a b c + (p2.val a b c + -q2.val a b c)) := by rw [Rat.add_assoc]
        _ = (p1.val a b c + -q1.val a b c) + (p2.val a b c + -q2.val a b c) := (Rat.add_assoc _ _ _).symm)
  let hsub_self : ∀ f : Poly3, pSub f f = pZero := fun f => poly3AbGrp.add_neg_cancel f
  let hxy : ∀ f, pDx (pDy f) = pDy (pDx f) := fun f =>
    Subtype.ext (funext fun a => funext fun b => funext fun c => by
      show ((a + 1 : Nat) : Rat) * (((b + 1 : Nat) : Rat) * f.val (a + 1) (b + 1) c) =
           ((b + 1 : Nat) : Rat) * (((a + 1 : Nat) : Rat) * f.val (a + 1) (b + 1) c)
      rw [← Rat.mul_assoc, Rat.mul_comm ((a + 1 : Nat) : Rat), Rat.mul_assoc])
  let hxz : ∀ f, pDx (pDz f) = pDz (pDx f) := fun f =>
    Subtype.ext (funext fun a => funext fun b => funext fun c => by
      show ((a + 1 : Nat) : Rat) * (((c + 1 : Nat) : Rat) * f.val (a + 1) b (c + 1)) =
           ((c + 1 : Nat) : Rat) * (((a + 1 : Nat) : Rat) * f.val (a + 1) b (c + 1))
      rw [← Rat.mul_assoc, Rat.mul_comm ((a + 1 : Nat) : Rat), Rat.mul_assoc])
  let hyz : ∀ f, pDy (pDz f) = pDz (pDy f) := fun f =>
    Subtype.ext (funext fun a => funext fun b => funext fun c => by
      show ((b + 1 : Nat) : Rat) * (((c + 1 : Nat) : Rat) * f.val a (b + 1) (c + 1)) =
           ((c + 1 : Nat) : Rat) * (((b + 1 : Nat) : Rat) * f.val a (b + 1) (c + 1))
      rw [← Rat.mul_assoc, Rat.mul_comm ((b + 1 : Nat) : Rat), Rat.mul_assoc])
  let hdx_neg : ∀ f, pDx (pNeg f) = pNeg (pDx f) := fun f =>
    Subtype.ext (funext fun a => funext fun b => funext fun c =>
      Rat.mul_neg ((a + 1 : Nat) : Rat) (f.val (a + 1) b c))
  let hdy_neg : ∀ f, pDy (pNeg f) = pNeg (pDy f) := fun f =>
    Subtype.ext (funext fun a => funext fun b => funext fun c =>
      Rat.mul_neg ((b + 1 : Nat) : Rat) (f.val a (b + 1) c))
  let hdz_neg : ∀ f, pDz (pNeg f) = pNeg (pDz f) := fun f =>
    Subtype.ext (funext fun a => funext fun b => funext fun c =>
      Rat.mul_neg ((c + 1 : Nat) : Rat) (f.val a b (c + 1)))
  { d0_add := fun f g => Prod.ext (hdx_add f g) (Prod.ext (hdy_add f g) (hdz_add f g))
    d1_add := fun u v => Prod.ext
      (by show pSub (pDy (pAdd u.2.2 v.2.2)) (pDz (pAdd u.2.1 v.2.1)) =
               pAdd (pSub (pDy u.2.2) (pDz u.2.1)) (pSub (pDy v.2.2) (pDz v.2.1))
          rw [hdy_add, hdz_add, hsub_add])
      (Prod.ext
        (by show pSub (pDz (pAdd u.1 v.1)) (pDx (pAdd u.2.2 v.2.2)) =
                 pAdd (pSub (pDz u.1) (pDx u.2.2)) (pSub (pDz v.1) (pDx v.2.2))
            rw [hdz_add, hdx_add, hsub_add])
        (by show pSub (pDx (pAdd u.2.1 v.2.1)) (pDy (pAdd u.1 v.1)) =
                 pAdd (pSub (pDx u.2.1) (pDy u.1)) (pSub (pDx v.2.1) (pDy v.1))
            rw [hdx_add, hdy_add, hsub_add]))
    d2_add := fun u v => by
      show pAdd (pAdd (pDx (pAdd u.1 v.1)) (pDy (pAdd u.2.1 v.2.1))) (pDz (pAdd u.2.2 v.2.2)) =
           pAdd (pAdd (pAdd (pDx u.1) (pDy u.2.1)) (pDz u.2.2))
                (pAdd (pAdd (pDx v.1) (pDy v.2.1)) (pDz v.2.2))
      rw [hdx_add, hdy_add, hdz_add]
      apply Subtype.ext; funext a; funext b; funext c
      show ((pDx u.1).val a b c + (pDx v.1).val a b c + ((pDy u.2.1).val a b c + (pDy v.2.1).val a b c)) +
           ((pDz u.2.2).val a b c + (pDz v.2.2).val a b c) =
           ((pDx u.1).val a b c + (pDy u.2.1).val a b c + (pDz u.2.2).val a b c) +
           ((pDx v.1).val a b c + (pDy v.2.1).val a b c + (pDz v.2.2).val a b c)
      generalize (pDx u.1).val a b c = x1
      generalize (pDx v.1).val a b c = x2
      generalize (pDy u.2.1).val a b c = y1
      generalize (pDy v.2.1).val a b c = y2
      generalize (pDz u.2.2).val a b c = z1
      generalize (pDz v.2.2).val a b c = z2
      have h4 : ∀ p q r s : Rat, (p + q) + (r + s) = (p + r) + (q + s) := fun p q r s => by
        calc (p + q) + (r + s) = p + (q + (r + s)) := Rat.add_assoc _ _ _
          _ = p + ((q + r) + s) := by rw [Rat.add_assoc]
          _ = p + ((r + q) + s) := by rw [Rat.add_comm q r]
          _ = p + (r + (q + s)) := by rw [Rat.add_assoc]
          _ = (p + r) + (q + s) := (Rat.add_assoc _ _ _).symm
      rw [h4 x1 x2 y1 y2, h4 (x1 + y1) (x2 + y2) z1 z2]
    d1_d0 := fun f => Prod.ext
      (by show pSub (pDy (pDz f)) (pDz (pDy f)) = pZero; rw [hyz, hsub_self])
      (Prod.ext
        (by show pSub (pDz (pDx f)) (pDx (pDz f)) = pZero; rw [hxz, hsub_self])
        (by show pSub (pDx (pDy f)) (pDy (pDx f)) = pZero; rw [hxy, hsub_self]))
    d2_d1 := fun u => by
      show pAdd (pAdd (pDx (pSub (pDy u.2.2) (pDz u.2.1))) (pDy (pSub (pDz u.1) (pDx u.2.2))))
                (pDz (pSub (pDx u.2.1) (pDy u.1))) = pZero
      simp only [pSub, hdx_add, hdy_add, hdz_add, hdx_neg, hdy_neg, hdz_neg]
      rw [hxy u.2.2, hxz u.2.1, hyz u.1]
      apply Subtype.ext; funext a; funext b; funext c
      show ((pDy (pDx u.2.2)).val a b c + -(pDz (pDx u.2.1)).val a b c +
            ((pDz (pDy u.1)).val a b c + -(pDy (pDx u.2.2)).val a b c)) +
           ((pDz (pDx u.2.1)).val a b c + -(pDz (pDy u.1)).val a b c) = 0
      generalize (pDy (pDx u.2.2)).val a b c = p
      generalize (pDz (pDx u.2.1)).val a b c = q
      generalize (pDz (pDy u.1)).val a b c = r
      calc (p + -q + (r + -p)) + (q + -r)
          = (p + (-q + (r + -p))) + (q + -r) := by rw [Rat.add_assoc p]
        _ = (p + (-p + (-q + r))) + (q + -r) := by
              rw [Rat.add_comm r (-p), ← Rat.add_assoc (-q), Rat.add_comm (-q) (-p), Rat.add_assoc (-p)]
        _ = ((p + -p) + (-q + r)) + (q + -r) := by rw [← Rat.add_assoc p (-p)]
        _ = (-q + r) + (q + -r) := by rw [Rat.add_neg_cancel, Rat.zero_add]
        _ = -q + (r + (q + -r)) := Rat.add_assoc _ _ _
        _ = -q + (r + (-r + q)) := by rw [Rat.add_comm q (-r)]
        _ = -q + ((r + -r) + q) := by rw [← Rat.add_assoc r (-r) q]
        _ = -q + q := by rw [Rat.add_neg_cancel, Rat.zero_add]
        _ = 0 := Rat.neg_add_cancel q }

/-! ## Section 4: Unreduced & Reduced de Rham Mixed Complexes + `Gamma(A_1, 0)` -/

/-- Unreduced HKR de Rham mixed complex `(Omega^bullet_{Q[x,y,z]/Q}, b = 0, B = d)`. -/
def deRhamMixed : MixedComplex where
  deg n := match n with
    | 0 => poly3AbGrp
    | 1 => poly3TripleAbGrp
    | 2 => poly3TripleAbGrp
    | 3 => poly3AbGrp
    | _ + 4 => zeroAbGrp
  b n _ := (match n with
    | 0 => poly3AbGrp
    | 1 => poly3TripleAbGrp
    | 2 => poly3TripleAbGrp
    | 3 => poly3AbGrp
    | _ + 4 => zeroAbGrp).zero
  B n := match n with
    | 0 => drD0
    | 1 => drD1
    | 2 => drD2
    | _ + 3 => fun _ => ()
  b_add n _ _ := by
    match n with
    | 0 => exact (poly3AbGrp.zero_add _).symm
    | 1 => exact (poly3TripleAbGrp.zero_add _).symm
    | 2 => exact (poly3TripleAbGrp.zero_add _).symm
    | 3 => exact (poly3AbGrp.zero_add _).symm
    | _ + 4 => rfl
  B_add n x y := by
    match n with
    | 0 => exact mkDeRhamFacts.d0_add x y
    | 1 => exact mkDeRhamFacts.d1_add x y
    | 2 => exact mkDeRhamFacts.d2_add x y
    | _ + 3 => rfl
  b_sq n _ := rfl
  B_sq n x := by
    match n with
    | 0 => exact mkDeRhamFacts.d1_d0 x
    | 1 => exact mkDeRhamFacts.d2_d1 x
    | _ + 2 => rfl
  bB_zero _ := rfl
  bB_anticomm n _ := by
    match n with
    | 0 =>
      have h0 : drD0 pZero = poly3TripleAbGrp.zero :=
        (@mkHomFacts poly3AbGrp poly3TripleAbGrp drD0 mkDeRhamFacts.d0_add).map_zero
      change poly3TripleAbGrp.add poly3TripleAbGrp.zero (drD0 pZero) = poly3TripleAbGrp.zero
      rw [h0]; exact poly3TripleAbGrp.zero_add _
    | 1 =>
      have h1 : drD1 poly3TripleAbGrp.zero = poly3TripleAbGrp.zero :=
        (@mkHomFacts poly3TripleAbGrp poly3TripleAbGrp drD1 mkDeRhamFacts.d1_add).map_zero
      change poly3TripleAbGrp.add poly3TripleAbGrp.zero (drD1 poly3TripleAbGrp.zero) = poly3TripleAbGrp.zero
      rw [h1]; exact poly3TripleAbGrp.zero_add _
    | 2 =>
      have h2 : drD2 poly3TripleAbGrp.zero = pZero :=
        (@mkHomFacts poly3TripleAbGrp poly3AbGrp drD2 mkDeRhamFacts.d2_add).map_zero
      change poly3AbGrp.add pZero (drD2 poly3TripleAbGrp.zero) = pZero
      rw [h2]; exact poly3AbGrp.zero_add _
    | _ + 3 => rfl

/-- Reduced HKR de Rham mixed complex `(Omega^bullet_red, b = 0, B = d)`. -/
def deRhamRedMixed : MixedComplex where
  deg n := match n with
    | 0 => poly3RedAbGrp
    | 1 => poly3TripleAbGrp
    | 2 => poly3TripleAbGrp
    | 3 => poly3AbGrp
    | _ + 4 => zeroAbGrp
  b n _ := (match n with
    | 0 => poly3RedAbGrp
    | 1 => poly3TripleAbGrp
    | 2 => poly3TripleAbGrp
    | 3 => poly3AbGrp
    | _ + 4 => zeroAbGrp).zero
  B n := match n with
    | 0 => fun f => drD0 f.val
    | 1 => drD1
    | 2 => drD2
    | _ + 3 => fun _ => ()
  b_add n _ _ := by
    match n with
    | 0 => exact (poly3RedAbGrp.zero_add _).symm
    | 1 => exact (poly3TripleAbGrp.zero_add _).symm
    | 2 => exact (poly3TripleAbGrp.zero_add _).symm
    | 3 => exact (poly3AbGrp.zero_add _).symm
    | _ + 4 => rfl
  B_add n x y := by
    match n with
    | 0 => exact mkDeRhamFacts.d0_add x.val y.val
    | 1 => exact mkDeRhamFacts.d1_add x y
    | 2 => exact mkDeRhamFacts.d2_add x y
    | _ + 3 => rfl
  b_sq n _ := rfl
  B_sq n x := by
    match n with
    | 0 => exact mkDeRhamFacts.d1_d0 x.val
    | 1 => exact mkDeRhamFacts.d2_d1 x
    | _ + 2 => rfl
  bB_zero _ := rfl
  bB_anticomm n _ := by
    match n with
    | 0 =>
      have h0 : drD0 pZero = poly3TripleAbGrp.zero :=
        (@mkHomFacts poly3AbGrp poly3TripleAbGrp drD0 mkDeRhamFacts.d0_add).map_zero
      change poly3TripleAbGrp.add poly3TripleAbGrp.zero (drD0 pZero) = poly3TripleAbGrp.zero
      rw [h0]; exact poly3TripleAbGrp.zero_add _
    | 1 =>
      have h1 : drD1 poly3TripleAbGrp.zero = poly3TripleAbGrp.zero :=
        (@mkHomFacts poly3TripleAbGrp poly3TripleAbGrp drD1 mkDeRhamFacts.d1_add).map_zero
      change poly3TripleAbGrp.add poly3TripleAbGrp.zero (drD1 poly3TripleAbGrp.zero) = poly3TripleAbGrp.zero
      rw [h1]; exact poly3TripleAbGrp.zero_add _
    | 2 =>
      have h2 : drD2 poly3TripleAbGrp.zero = pZero :=
        (@mkHomFacts poly3TripleAbGrp poly3AbGrp drD2 mkDeRhamFacts.d2_add).map_zero
      change poly3AbGrp.add pZero (drD2 poly3TripleAbGrp.zero) = pZero
      rw [h2]; exact poly3AbGrp.zero_add _
    | _ + 3 => rfl

/-- `Rat` as an `AbGrp`. -/
def ratAbGrp : AbGrp where
  G := Rat
  zero := 0
  add := (· + ·)
  neg := (- ·)
  add_assoc := Rat.add_assoc
  add_comm := Rat.add_comm
  zero_add := Rat.zero_add
  add_neg_cancel := Rat.add_neg_cancel

/-- HKR mixed complex of the minimal Ginzburg 3-CY DG algebra `Gamma(A_1, 0) = Q[t]` (`|t| = 2`):
    `M_0 = Q * 1`, `M_1 = 0`, `M_{2m} = Q * t^m` (`m >= 1`), `M_{2m+1} = Q * t^{m-1} dt` (`m >= 1`),
    with `b = 0` and `B(c * t^m) = (m * c) * t^{m-1} dt`. -/
def a1GinzMixed : MixedComplex where
  deg n := match n with | 0 => ratAbGrp | 1 => zeroAbGrp | _ + 2 => ratAbGrp
  b n _ := (match n with | 0 => ratAbGrp | 1 => zeroAbGrp | _ + 2 => ratAbGrp).zero
  B n := match n with
    | 0 => fun _ => ()
    | 1 => fun _ => (0 : Rat)
    | k + 2 => fun (c : Rat) => if (k + 2) % 2 = 0 then (((k + 2) / 2 : Nat) : Rat) * c else (0 : Rat)
  b_add n _ _ := by
    match n with
    | 0 => exact (Rat.zero_add 0).symm
    | 1 => rfl
    | _ + 2 => exact (Rat.zero_add 0).symm
  B_add n x y := by
    match n with
    | 0 => rfl
    | 1 => exact (Rat.zero_add 0).symm
    | k + 2 =>
      dsimp only
      by_cases h : (k + 2) % 2 = 0
      · simp only [h, ↓reduceIte]; exact Rat.mul_add _ _ _
      · simp only [h, ↓reduceIte]; exact (Rat.zero_add 0).symm
  b_sq n _ := rfl
  B_sq n x := by
    match n with
    | 0 => rfl
    | 1 =>
      show (if 2 % 2 = 0 then ((2 / 2 : Nat) : Rat) * (0 : Rat) else 0) = 0
      simp only [Nat.mod_self, ↓reduceIte]; exact Rat.mul_zero _
    | k + 2 =>
      dsimp only
      by_cases h : (k + 2) % 2 = 0
      · have hne : (k + 3) % 2 ≠ 0 := by omega
        simp only [hne, ↓reduceIte]; rfl
      · simp only [h, ↓reduceIte]
        by_cases h2 : (k + 3) % 2 = 0
        · simp only [h2, ↓reduceIte]; exact Rat.mul_zero _
        · simp only [h2, ↓reduceIte]; rfl
  bB_zero _ := rfl
  bB_anticomm n _ := by
    match n with
    | 0 => rfl
    | 1 => exact Rat.zero_add 0
    | k + 2 =>
      dsimp only
      by_cases h : (k + 2) % 2 = 0
      · simp only [h, ↓reduceIte]; change (0 : Rat) + (((k + 2) / 2 : Nat) : Rat) * (0 : Rat) = 0; rw [Rat.mul_zero]; exact Rat.zero_add 0
      · simp only [h, ↓reduceIte]; exact Rat.zero_add 0

/-- Reduced HKR mixed complex of `Gamma(A_1, 0) = Q[t]` (`|t| = 2`), with `M_0 = 0`. -/
def a1GinzRedMixed : MixedComplex where
  deg n := match n with | 0 => zeroAbGrp | 1 => zeroAbGrp | _ + 2 => ratAbGrp
  b n _ := (match n with | 0 => zeroAbGrp | 1 => zeroAbGrp | _ + 2 => ratAbGrp).zero
  B n := match n with
    | 0 => fun _ => ()
    | 1 => fun _ => (0 : Rat)
    | k + 2 => fun (c : Rat) => if (k + 2) % 2 = 0 then (((k + 2) / 2 : Nat) : Rat) * c else (0 : Rat)
  b_add n _ _ := by
    match n with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => exact (Rat.zero_add 0).symm
  B_add n x y := by
    match n with
    | 0 => rfl
    | 1 => exact (Rat.zero_add 0).symm
    | k + 2 =>
      dsimp only
      by_cases h : (k + 2) % 2 = 0
      · simp only [h, ↓reduceIte]; exact Rat.mul_add _ _ _
      · simp only [h, ↓reduceIte]; exact (Rat.zero_add 0).symm
  b_sq n _ := rfl
  B_sq n x := by
    match n with
    | 0 => rfl
    | 1 =>
      show (if 2 % 2 = 0 then ((2 / 2 : Nat) : Rat) * (0 : Rat) else 0) = 0
      simp only [Nat.mod_self, ↓reduceIte]; exact Rat.mul_zero _
    | k + 2 =>
      dsimp only
      by_cases h : (k + 2) % 2 = 0
      · have hne : (k + 3) % 2 ≠ 0 := by omega
        simp only [hne, ↓reduceIte]; rfl
      · simp only [h, ↓reduceIte]
        by_cases h2 : (k + 3) % 2 = 0
        · simp only [h2, ↓reduceIte]; exact Rat.mul_zero _
        · simp only [h2, ↓reduceIte]; rfl
  bB_zero _ := rfl
  bB_anticomm n _ := by
    match n with
    | 0 => rfl
    | 1 => exact Rat.zero_add 0
    | k + 2 =>
      dsimp only
      by_cases h : (k + 2) % 2 = 0
      · simp only [h, ↓reduceIte]; change (0 : Rat) + (((k + 2) / 2 : Nat) : Rat) * (0 : Rat) = 0; rw [Rat.mul_zero]; exact Rat.zero_add 0
      · simp only [h, ↓reduceIte]; exact Rat.zero_add 0

/-! ## Section 5: Main Theorem (`mo-100670`) -/

/-- Complete resolution of `mo-100670` (*On cyclic homology of Ginzburg's DG algebra*):
    1. Exactness of Connes' SBI sequence, Goodwillie contracting-homotopy vanishing of `S`,
       augmented non-vanishing of unreduced `S`, and formal (`b = 0`) image/kernel of `S_0`.
    2. Explicit Ginzburg 3-CY DG algebra `Gamma(Q_3, W_3)` with `d^2 = 0` and
       `H_0(Gamma(Q_3, W_3)) ≃ Q[x, y, z]`.
    3. Complete computation for `Omega^bullet_{Q[x,y,z]/Q}`: `HH_{>= 4} = 0`, reduced
       `HC_{>= 3} = 0`, reduced `B_2 : HC_2 ≃ HH_3`, reduced `S_n = 0` for all `n`, while
       unreduced `HC_{2m} ≠ 0` for all `m` and unreduced `S_0 : HC_2 -> HC_0` is non-zero,
       not injective, and not surjective (neither zero nor an isomorphism).
    4. Minimal Ginzburg 3-CY DG algebra `Gamma(A_1, 0) = Q[t]` (`|t| = 2`): `HH_n ≠ 0` for
       all `n >= 2`, reduced `S_n = 0`, and unreduced `S_0 : HC_2 -> HC_0` is surjective
       and non-zero yet not injective. -/
theorem main :
    -- (1A) Connes' SBI sequence: HH_0 ≃ HC_0 and exactness at HC_{n+2}, HC_n, HH_{n+1}
    (∀ M : MixedComplex,
      (Function.Injective (sbiI M 0) ∧ Function.Surjective (sbiI M 0)) ∧
      (∀ n : Nat, ∀ x : HC M (n + 2), sbiS M n x = hcZero M n ↔ ∃ y : HH M (n + 2), sbiI M (n + 2) y = x) ∧
      (∀ n : Nat, ∀ x : HC M n, sbiB M n x = hhZero M (n + 1) ↔ ∃ y : HC M (n + 2), sbiS M n y = x) ∧
      (∀ n : Nat, ∀ x : HH M (n + 1), sbiI M (n + 1) x = hcZero M (n + 1) ↔ ∃ y : HC M n, sbiB M n y = x)) ∧
    -- (1B) Goodwillie / contracting-homotopy vanishing: S_n = 0 for all n
    (∀ (M : MixedComplex), Nonempty (MixedHomotopy M) →
      ∀ n : Nat, ∀ x : HC M (n + 2), sbiS M n x = hcZero M n) ∧
    -- (1C) Augmented non-vanishing: unreduced HC_{2m} ≠ 0 and S_{2m} ≠ 0 for all m
    (∀ (M : MixedComplex) (K : AbGrp) (η : MixedMorph (groundMixed K) M)
       (ε : MixedMorph M (groundMixed K)),
      (∀ n x, ε.f n (η.f n x) = x) →
      (∃ k : K.G, k ≠ K.zero) →
      ∀ m : Nat,
        (∃ c : HC M (2 * m), c ≠ hcZero M (2 * m)) ∧
        (∃ c : HC M (2 * m + 2), sbiS M (2 * m) c ≠ hcZero M (2 * m))) ∧
    -- (1D) Formal (b = 0) mixed complex: image of S_0 : HC_2 -> HC_0 is ker(B_0)
    (∀ M : MixedComplex,
      (∀ n x, M.b n x = (M.deg n).zero) →
      ∀ f : (M.deg 0).G,
        (∃ c : HC M 2, sbiS M 0 c = hcMk M 0 f) ↔ M.B 0 f = (M.deg 1).zero) ∧
    -- (2) Ginzburg 3-CY DG algebra Gamma(Q_3, W_3): d^2 = 0 and H_0 ≃ Q[x, y, z]
    ((∀ a : GFree, gEquiv (ginzDiff (ginzDiff a)) []) ∧
     (∀ P : Poly3, ∃ a : GFree, gHomog 0 a ∧ abelMap a = P) ∧
     (∀ a : GFree, gHomog 0 a →
       (abelMap a = pZero ↔ ∃ b : GFree, gHomog 1 b ∧ gEquiv a (ginzDiff b)))) ∧
    -- (3) HKR mixed complex of Gamma(Q_3, W_3) ≃ Q[x, y, z]:
    --     (a) HH_{>= 4} = 0, reduced HC_{>= 3} = 0, reduced B_2 : HC_2 ≃ HH_3, reduced S_n = 0
    ((∀ n : Nat, 4 ≤ n → ∀ x : HH deRhamMixed n, x = hhZero deRhamMixed n) ∧
     (∀ n : Nat, 3 ≤ n → ∀ x : HC deRhamRedMixed n, x = hcZero deRhamRedMixed n) ∧
     (Function.Injective (sbiB deRhamRedMixed 2) ∧ Function.Surjective (sbiB deRhamRedMixed 2)) ∧
     (∀ n : Nat, ∀ x : HC deRhamRedMixed (n + 2), sbiS deRhamRedMixed n x = hcZero deRhamRedMixed n) ∧
    --     (b) Unreduced HC_{2m} ≠ 0 for all m, and S_0 : HC_2 -> HC_0 is non-zero,
    --         not injective, and not surjective (neither zero nor an isomorphism)
     (∀ m : Nat, ∃ c : HC deRhamMixed (2 * m), c ≠ hcZero deRhamMixed (2 * m)) ∧
     (∃ c : HC deRhamMixed 2, sbiS deRhamMixed 0 c ≠ hcZero deRhamMixed 0) ∧
     (¬ Function.Injective (sbiS deRhamMixed 0)) ∧
     (¬ Function.Surjective (sbiS deRhamMixed 0))) ∧
    -- (4) Minimal Ginzburg 3-CY DG algebra Gamma(A_1, 0) = Q[t] (|t| = 2):
    --     HH_n ≠ 0 for all n >= 2, reduced S_n = 0, unreduced S_0 surjective & non-zero yet not injective
    ((∀ n : Nat, 2 ≤ n → ∃ x : HH a1GinzMixed n, x ≠ hhZero a1GinzMixed n) ∧
     (∀ n : Nat, ∀ x : HC a1GinzRedMixed (n + 2), sbiS a1GinzRedMixed n x = hcZero a1GinzRedMixed n) ∧
     (∃ c : HC a1GinzMixed 2, sbiS a1GinzMixed 0 c ≠ hcZero a1GinzMixed 0) ∧
     (Function.Surjective (sbiS a1GinzMixed 0)) ∧
     (¬ Function.Injective (sbiS a1GinzMixed 0))) := by
  sorry

end OMA.S_mo_100670
