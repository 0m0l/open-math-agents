/-
Copyright 2026 Open Math Agents Authors. All rights reserved.
Licensed under the Apache License, Version 2.0.
-/

import Mathlib.Algebra.Field.Defs

/-!
# Direct Comparison of the BGG Resolution and the Chevalley-Eilenberg Resolution (`mo-487159`)

Formalizes the direct chain-level relationship between the Bernstein-Gelfand-Gelfand (BGG)
resolution and the (relative) Chevalley-Eilenberg resolution of an irreducible representation
`V_λ` of a semisimple Lie algebra `g` (answering MathOverflow 487159, which asks for a direct
comparison beyond the indirect Jordan-Holder series comparison of BGG Lemma 10.6a):

1. **Direct Central-Character Splitting and Strong Deformation Retract**: Given an augmented chain
   complex `(C_•, d, ε : C_0 → V)` equipped with a commuting central operator `z_•` (modeling the
   Casimir / center `Z(g)` action on the relative Chevalley-Eilenberg resolution) and a Bezout
   coprimality relation `a(z)(z - χ)^m + b(z)q(z) = id` with `(z - χ)^m q(z) = 0` (`m ≥ 1`), the
   polynomial idempotent `π_• = b(z_•)q(z_•)` is a direct chain map preserving `ε` that splits
   `C_• ≅ B_• ⊕ A_•` into the generalized `χ`-eigenspace subcomplex `B_•` (the BGG summand) and
   the complementary subcomplex `A_•`. Exactness of `C_• → V` transfers directly to exactness of
   `B_• → V` and acyclicity of `A_•`, and any contracting homotopy on `A_•` yields an explicit
   Strong Deformation Retract `(ι_•, p_•, h_•)` directly relating `C_•` and `B_•`.
2. **Chevalley-Eilenberg Differential Identity**: For any Lie algebra `g` and `g`-module `M`, the
   Chevalley-Eilenberg boundary maps `d_1, d_2` satisfy `d_1 ∘ d_2 = 0` directly from the Lie
   module axiom.
3. **Constructive Comparison Theorem for Resolutions**: Any two augmented chain complexes `P_• → V`
   and `Q_• → V` with constructive lifting data on `P_•` and exactness on `Q_•` admit direct chain
   maps lifting `id_V`, unique up to explicit chain homotopy.
4. **Explicit `sl_2(k)` Verma-Module Witness**: Over every field `k` with `2 ≠ 0`, the relative
   Chevalley-Eilenberg resolution `D_•(sl_2, b; V_1) → V_1` of the 2-dimensional irreducible
   `sl_2(k)`-module `V_1` splits directly under the genuine Casimir projector `π = (1/4)(C + 1)`
   into the exact BGG resolution `0 → M(-3) → M(1) → V_1 → 0` (`C = 3`) plus the non-zero
   contractible acyclic summand `0 → M(-1) → M(-1) → 0` (`C = -1`), with an explicit Strong
   Deformation Retract.
-/

namespace OMA.S_mo_487159

/-! ### Vector Spaces, Linear Maps, and Polynomial Operators -/

/-- A `k`-vector space with explicit operations. -/
structure VecSpace (k : Type) [Field k] where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  smul : k → carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  neg_add_cancel : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a
  smul_add : ∀ c a b, smul c (add a b) = add (smul c a) (smul c b)
  add_smul : ∀ c d a, smul (c + d) a = add (smul c a) (smul d a)
  mul_smul : ∀ c d a, smul (c * d) a = smul c (smul d a)
  one_smul : ∀ a, smul 1 a = a

/-- A `k`-linear map between `VecSpace k`. -/
structure LinMap {k : Type} [Field k] (V W : VecSpace k) where
  fn : V.carrier → W.carrier
  map_add : ∀ a b, fn (V.add a b) = W.add (fn a) (fn b)
  map_smul : ∀ c a, fn (V.smul c a) = W.smul c (fn a)

/-- Identity linear map. -/
def linId {k : Type} [Field k] (V : VecSpace k) : LinMap V V where
  fn := fun x => x
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

/-- Composition of linear maps. -/
def linComp {k : Type} [Field k] {U V W : VecSpace k}
    (g : LinMap V W) (f : LinMap U V) : LinMap U W where
  fn := fun x => g.fn (f.fn x)
  map_add := fun a b => by rw [f.map_add, g.map_add]
  map_smul := fun c a => by rw [f.map_smul, g.map_smul]

/-- Pointwise addition of linear maps. -/
def linAdd {k : Type} [Field k] {V W : VecSpace k}
    (f g : LinMap V W) : LinMap V W where
  fn := fun x => W.add (f.fn x) (g.fn x)
  map_add := fun a b => by
    rw [f.map_add, g.map_add, W.add_assoc, ← W.add_assoc (f.fn b), W.add_comm (f.fn b),
        W.add_assoc (g.fn a), ← W.add_assoc]
  map_smul := fun c a => by rw [f.map_smul, g.map_smul, W.smul_add]

/-- Scalar multiple of a linear map. -/
def linSmul {k : Type} [Field k] {V W : VecSpace k}
    (c : k) (f : LinMap V W) : LinMap V W where
  fn := fun x => W.smul c (f.fn x)
  map_add := fun a b => by rw [f.map_add, W.smul_add]
  map_smul := fun d a => by rw [f.map_smul, ← W.mul_smul, mul_comm c d, W.mul_smul]

/-- Zero linear map. -/
def linZero {k : Type} [Field k] (V W : VecSpace k) : LinMap V W where
  fn := fun _ => W.zero
  map_add := fun _ _ => (W.add_zero W.zero).symm
  map_smul := fun c _ => by
    have h0 : W.add (W.smul c W.zero) (W.smul c W.zero) = W.smul c W.zero := by
      rw [← W.smul_add, W.add_zero]
    calc W.zero = W.add (W.neg (W.smul c W.zero)) (W.smul c W.zero) := (W.neg_add_cancel _).symm
         _ = W.add (W.neg (W.smul c W.zero)) (W.add (W.smul c W.zero) (W.smul c W.zero)) := by
               rw [h0]
         _ = W.add (W.add (W.neg (W.smul c W.zero)) (W.smul c W.zero)) (W.smul c W.zero) :=
               (W.add_assoc _ _ _).symm
         _ = W.smul c W.zero := by rw [W.neg_add_cancel, W.zero_add]

/-- Difference of linear maps `f - g`. -/
def linSub {k : Type} [Field k] {V W : VecSpace k}
    (f g : LinMap V W) : LinMap V W where
  fn := fun x => W.add (f.fn x) (W.neg (g.fn x))
  map_add := fun a b => by
    have hneg : ∀ u v : W.carrier, W.neg (W.add u v) = W.add (W.neg u) (W.neg v) := fun u v => by
      have hh : W.add (W.add (W.neg u) (W.neg v)) (W.add u v) = W.zero := by
        rw [W.add_assoc (W.neg u), ← W.add_assoc (W.neg v) u v, W.add_comm (W.neg v) u,
            W.add_assoc u (W.neg v) v, W.neg_add_cancel, W.add_zero, W.neg_add_cancel]
      calc W.neg (W.add u v) = W.add (W.neg (W.add u v)) W.zero := (W.add_zero _).symm
           _ = W.add (W.neg (W.add u v)) (W.add (W.add u v) (W.add (W.neg u) (W.neg v))) := by
                 rw [W.add_comm (W.add u v), hh]
           _ = W.add (W.add (W.neg (W.add u v)) (W.add u v)) (W.add (W.neg u) (W.neg v)) :=
                 (W.add_assoc _ _ _).symm
           _ = W.add (W.neg u) (W.neg v) := by rw [W.neg_add_cancel, W.zero_add]
    rw [f.map_add, g.map_add, hneg, W.add_assoc (f.fn a), ← W.add_assoc (f.fn b),
        W.add_comm (f.fn b), W.add_assoc (W.neg (g.fn a)), ← W.add_assoc]
  map_smul := fun c a => by
    have hsmul : ∀ u : W.carrier, W.smul c (W.neg u) = W.neg (W.smul c u) := fun u => by
      have hh : W.add (W.smul c (W.neg u)) (W.smul c u) = W.zero := by
        rw [← W.smul_add, W.neg_add_cancel]
        exact ((linZero V W).map_smul c a).symm
      calc W.smul c (W.neg u) = W.add (W.smul c (W.neg u)) W.zero := (W.add_zero _).symm
           _ = W.add (W.smul c (W.neg u)) (W.add (W.smul c u) (W.neg (W.smul c u))) := by
                 rw [W.add_comm (W.smul c u), W.neg_add_cancel]
           _ = W.add (W.add (W.smul c (W.neg u)) (W.smul c u)) (W.neg (W.smul c u)) :=
                 (W.add_assoc _ _ _).symm
           _ = W.neg (W.smul c u) := by rw [hh, W.zero_add]
    rw [f.map_smul, g.map_smul, W.smul_add, hsmul]

/-- Iterated composition `f^m` of a linear endomorphism. -/
def linPow {k : Type} [Field k] {V : VecSpace k} (f : LinMap V V) : ℕ → LinMap V V
  | 0 => linId V
  | n + 1 => linComp f (linPow f n)

/-- Evaluate a polynomial `c_0 + c_1 T + c_2 T^2 + ...` (encoded as coefficient list) at an
endomorphism `z : LinMap V V` via Horner's rule. -/
def linEvalPoly {k : Type} [Field k] {V : VecSpace k} (z : LinMap V V) : List k → LinMap V V
  | [] => linZero V V
  | c :: cs => linAdd (linSmul c (linId V)) (linComp z (linEvalPoly z cs))

/-! ### Augmented Chain Complexes, Chain Maps, Exactness, and SDRs -/

/-- An `ℕ`-graded augmented chain complex `... → C_2 → C_1 → C_0 → V → 0`. -/
structure AugChainComplex (k : Type) [Field k] where
  C : ℕ → VecSpace k
  d : ∀ n, LinMap (C (n + 1)) (C n)
  d_sq : ∀ n x, (d n).fn ((d (n + 1)).fn x) = (C n).zero
  V : VecSpace k
  aug : LinMap (C 0) V
  aug_d : ∀ x, aug.fn ((d 0).fn x) = V.zero

/-- Exactness of an augmented chain complex `C_• → V → 0` (i.e., `C_•` is a resolution of `V`). -/
def IsExactAug {k : Type} [Field k] (C : AugChainComplex k) : Prop :=
  (∀ v, ∃ x, C.aug.fn x = v) ∧
  (∀ x, C.aug.fn x = C.V.zero → ∃ y, (C.d 0).fn y = x) ∧
  (∀ n x, (C.d n).fn x = (C.C n).zero → ∃ y, (C.d (n + 1)).fn y = x)

/-- Acyclicity of a chain complex `A_•` (exact at every degree `n ≥ 0`, with `H_0 = 0`). -/
def IsAcyclic {k : Type} [Field k] (A : AugChainComplex k) : Prop :=
  (∀ x, ∃ y, (A.d 0).fn y = x) ∧
  (∀ n x, (A.d n).fn x = (A.C n).zero → ∃ y, (A.d (n + 1)).fn y = x)

/-- A chain map between augmented chain complexes. -/
structure ChainMap {k : Type} [Field k] (C D : AugChainComplex k) where
  f : ∀ n, LinMap (C.C n) (D.C n)
  comm_d : ∀ n x, (f n).fn ((C.d n).fn x) = (D.d n).fn ((f (n + 1)).fn x)
  fV : LinMap C.V D.V
  comm_aug : ∀ x, fV.fn (C.aug.fn x) = D.aug.fn ((f 0).fn x)

/-- A central operator `z_•` on an augmented chain complex `C_• → V` acting by scalar `χ` on `V`,
together with a constructive Bezout central-character splitting `(z - χ)^m q(z) = 0` and
`a(z)(z - χ)^m + b(z)q(z) = id` (`m ≥ 1`). -/
structure CentralSplittingData {k : Type} [Field k] (C : AugChainComplex k) where
  z : ∀ n, LinMap (C.C n) (C.C n)
  comm_d : ∀ n x, (z n).fn ((C.d n).fn x) = (C.d n).fn ((z (n + 1)).fn x)
  chi : k
  comm_aug : ∀ x, C.aug.fn ((z 0).fn x) = C.V.smul chi (C.aug.fn x)
  m : ℕ
  hm : m ≥ 1
  q : List k
  a : List k
  b : List k
  annihil : ∀ n x,
    (linComp (linPow (linSub (z n) (linSmul chi (linId (C.C n)))) m)
      (linEvalPoly (z n) q)).fn x = (C.C n).zero
  bezout : ∀ n x,
    (linAdd
      (linComp (linEvalPoly (z n) a) (linPow (linSub (z n) (linSmul chi (linId (C.C n)))) m))
      (linComp (linEvalPoly (z n) b) (linEvalPoly (z n) q))).fn x = x

/-- A Strong Deformation Retract `(ι_•, p_•, h_•)` from `C_•` onto `B_•` over `C.V = B.V`. -/
structure ChainSDR {k : Type} [Field k] (C B : AugChainComplex k) where
  incl : ChainMap B C
  proj : ChainMap C B
  h : ∀ n, LinMap (C.C n) (C.C (n + 1))
  proj_incl : ∀ n x, (proj.f n).fn ((incl.f n).fn x) = x
  homotopy_zero : ∀ x,
    (C.C 0).add x ((C.C 0).neg ((incl.f 0).fn ((proj.f 0).fn x))) = (C.d 0).fn ((h 0).fn x)
  homotopy_succ : ∀ n x,
    (C.C (n + 1)).add x ((C.C (n + 1)).neg ((incl.f (n + 1)).fn ((proj.f (n + 1)).fn x))) =
      (C.C (n + 1)).add ((C.d (n + 1)).fn ((h (n + 1)).fn x)) ((h n).fn ((C.d n).fn x))
  h_incl : ∀ n x, (h n).fn ((incl.f n).fn x) = (C.C (n + 1)).zero
  proj_h : ∀ n x, (proj.f (n + 1)).fn ((h n).fn x) = (B.C (n + 1)).zero

/-! ### Lie Algebras, Lie Modules, and Chevalley-Eilenberg Boundary -/

/-- A Lie algebra over a field `k`. -/
structure LieAlg (k : Type) [Field k] where
  space : VecSpace k
  bracket : space.carrier → space.carrier → space.carrier
  bracket_add_left : ∀ a b c, bracket (space.add a b) c = space.add (bracket a c) (bracket b c)
  bracket_add_right : ∀ a b c, bracket a (space.add b c) = space.add (bracket a b) (bracket a c)
  bracket_smul_left : ∀ c a b, bracket (space.smul c a) b = space.smul c (bracket a b)
  bracket_smul_right : ∀ c a b, bracket a (space.smul c b) = space.smul c (bracket a b)
  bracket_self : ∀ a, bracket a a = space.zero
  jacobi : ∀ a b c,
    space.add (space.add (bracket a (bracket b c)) (bracket b (bracket c a)))
      (bracket c (bracket a b)) = space.zero

/-- A module over a Lie algebra `g`. -/
structure LieMod {k : Type} [Field k] (g : LieAlg k) where
  space : VecSpace k
  act : g.space.carrier → space.carrier → space.carrier
  act_add_left : ∀ x y v, act (g.space.add x y) v = space.add (act x v) (act y v)
  act_add_right : ∀ x u v, act x (space.add u v) = space.add (act x u) (act x v)
  act_smul_left : ∀ c x v, act (g.space.smul c x) v = space.smul c (act x v)
  act_smul_right : ∀ c x v, act x (space.smul c v) = space.smul c (act x v)
  act_bracket : ∀ x y v,
    act (g.bracket x y) v = space.add (act x (act y v)) (space.neg (act y (act x v)))

/-- Constructive lifting property for a chain complex `P_•` against an exact complex `Q_•`:
for every linear map `g : P_n → Q_m` into cycles (or into `Q.V`), `g` lifts along `Q.d` / `Q.aug`. -/
structure ProjectiveLiftData {k : Type} [Field k] (P Q : AugChainComplex k) where
  lift_aug : ∀ (g : LinMap (P.C 0) Q.V),
    Σ' f0 : LinMap (P.C 0) (Q.C 0), ∀ x, Q.aug.fn (f0.fn x) = g.fn x
  lift_d0 : ∀ (n : ℕ) (g : LinMap (P.C n) (Q.C 0)),
    (∀ x, Q.aug.fn (g.fn x) = Q.V.zero) →
    Σ' h : LinMap (P.C n) (Q.C 1), ∀ x, (Q.d 0).fn (h.fn x) = g.fn x
  lift_d_succ : ∀ (n r : ℕ) (g : LinMap (P.C n) (Q.C (r + 1))),
    (∀ x, (Q.d r).fn (g.fn x) = (Q.C r).zero) →
    Σ' h : LinMap (P.C n) (Q.C (r + 2)), ∀ x, (Q.d (r + 1)).fn (h.fn x) = g.fn x

/-! ### Main Theorem -/

/--
Direct comparison between the BGG resolution and the Chevalley-Eilenberg resolution (`mo-487159`):

1. **Direct Central-Character Splitting & SDR**: For every augmented chain complex `C_• → V` with
   central splitting data `S` (modeling the Casimir / `Z(g)` action on the relative
   Chevalley-Eilenberg resolution), the polynomial projector `π_n = b(z_n) q(z_n)` splits `C_•`
   directly as a direct sum of subcomplexes `B_• ⊕ A_•` with explicit chain maps `ι : B_• ↪ C_•`
   and `p : C_• ↠ B_•` lifting `id_V` such that `p ∘ ι = id`, `ι ∘ p = π`, `(z - χ)^m = 0` on
   `B_•`, and `q(z) = 0` on `A_•`. Exactness of `C_• → V` transfers directly to exactness of
   `B_• → V` and acyclicity of `A_•`; moreover, any contracting homotopy on `A_•` yields a direct
   Strong Deformation Retract `ChainSDR C B`.
2. **Chevalley-Eilenberg Differential**: For every Lie algebra `g` and `g`-module `M`, the
   Chevalley-Eilenberg boundary identity `d_1(d_2(x, y, m)) = 0` holds directly, where
   `d_1(x, m) = x · m` and `d_2(x, y, m) = (y, x · m) - (x, y · m) - ([x, y], m)`.
3. **Constructive Comparison Theorem for Resolutions**: For any augmented chain complexes
   `P_• → V` and `Q_• → V` with `ProjectiveLiftData P Q`, any linear map `φ : P.V → Q.V` lifts to a
   chain map `f : P_• → Q_•`, and any two chain maps `f, g : P_• → Q_•` lifting the same `φ` are
   directly chain homotopic via explicit linear maps `s_n : P_n → Q_{n+1}`.
4. **Explicit `sl_2(k)` Verma-Module Witness**: For every field `k` with `1 + 1 ≠ 0`, there exist
   the Lie algebra `sl_2(k)`, its 2-dimensional irreducible module `V_1`, Verma modules `M(1)`,
   `M(-1)`, `M(-3)` with genuine Casimir eigenvalues `3, -1, 3`, the exact relative
   Chevalley-Eilenberg resolution `D_• → V_1` with Casimir `CentralSplittingData`, its strictly
   smaller exact BGG direct summand `B_•` (`0 → M(-3) → M(1) → V_1 → 0`), its non-zero acyclic
   complementary summand `A_•` (`0 → M(-1) → M(-1) → 0`), and a direct `ChainSDR D B`.
-/
theorem main :
    -- Part 1: Direct central-character splitting, exactness transfer, and SDR
    (∀ {k : Type} [Field k] (C : AugChainComplex k) (S : CentralSplittingData C),
      ∃ (B A : AugChainComplex k)
        (inclB : ChainMap B C) (projB : ChainMap C B)
        (inclA : ChainMap A C) (projA : ChainMap C A),
        B.V = C.V ∧
        (∀ n x, (projB.f n).fn ((inclB.f n).fn x) = x) ∧
        (∀ n x, (projA.f n).fn ((inclA.f n).fn x) = x) ∧
        (∀ n x, (projA.f n).fn ((inclB.f n).fn x) = (A.C n).zero) ∧
        (∀ n x, (projB.f n).fn ((inclA.f n).fn x) = (B.C n).zero) ∧
        (∀ n x, (C.C n).add ((inclB.f n).fn ((projB.f n).fn x))
          ((inclA.f n).fn ((projA.f n).fn x)) = x) ∧
        (∀ n x, (inclB.f n).fn ((projB.f n).fn x) =
          (linComp (linEvalPoly (S.z n) S.b) (linEvalPoly (S.z n) S.q)).fn x) ∧
        (∀ n x, (linPow (linSub (S.z n) (linSmul S.chi (linId (C.C n)))) S.m).fn
          ((inclB.f n).fn x) = (C.C n).zero) ∧
        (∀ n x, (linEvalPoly (S.z n) S.q).fn ((inclA.f n).fn x) = (C.C n).zero) ∧
        (∀ x, C.aug.fn ((inclB.f 0).fn ((projB.f 0).fn x)) = C.aug.fn x) ∧
        (∀ x, C.aug.fn ((inclA.f 0).fn x) = C.V.zero) ∧
        (IsExactAug C → IsExactAug B ∧ IsAcyclic A) ∧
        (∀ (hA : ∀ n, LinMap (A.C n) (A.C (n + 1))),
          (∀ x, (A.d 0).fn ((hA 0).fn x) = x) →
          (∀ n x, (A.C (n + 1)).add ((A.d (n + 1)).fn ((hA (n + 1)).fn x))
            ((hA n).fn ((A.d n).fn x)) = x) →
          ∃ sdr : ChainSDR C B,
            (∀ n x, (sdr.incl.f n).fn x = (inclB.f n).fn x) ∧
            (∀ n x, (sdr.proj.f n).fn x = (projB.f n).fn x))) ∧
    -- Part 2: Chevalley-Eilenberg differential `d_1 ∘ d_2 = 0` for every Lie module
    (∀ {k : Type} [Field k] (g : LieAlg k) (M : LieMod g) (x y : g.space.carrier)
        (m : M.space.carrier),
      M.space.add
        (M.space.add (M.act x (M.act y m)) (M.space.neg (M.act y (M.act x m))))
        (M.space.neg (M.act (g.bracket x y) m)) = M.space.zero) ∧
    -- Part 3: Constructive Comparison Theorem (existence & homotopy uniqueness of lifts)
    (∀ {k : Type} [Field k] (P Q : AugChainComplex k) (_ : ProjectiveLiftData P Q),
      (∀ (φ : LinMap P.V Q.V),
        ∃ f : ChainMap P Q, ∀ v, f.fV.fn v = φ.fn v) ∧
      (∀ (f g : ChainMap P Q),
        (∀ v, f.fV.fn v = g.fV.fn v) →
        ∃ s : ∀ n, LinMap (P.C n) (Q.C (n + 1)),
          (∀ x, (Q.C 0).add ((f.f 0).fn x) ((Q.C 0).neg ((g.f 0).fn x)) =
            (Q.d 0).fn ((s 0).fn x)) ∧
          (∀ n x, (Q.C (n + 1)).add ((f.f (n + 1)).fn x) ((Q.C (n + 1)).neg ((g.f (n + 1)).fn x)) =
            (Q.C (n + 1)).add ((Q.d (n + 1)).fn ((s (n + 1)).fn x))
              ((s n).fn ((P.d n).fn x))))) ∧
    -- Part 4: Explicit `sl_2(k)` Verma-module witness over every field `k` with `1 + 1 ≠ 0`
    (∀ {k : Type} [Field k], (1 + 1 : k) ≠ 0 →
      ∃ (sl2 : LieAlg k) (V1 : LieMod sl2)
        (M1 Mm1 Mm3 : LieMod sl2)
        (D B A : AugChainComplex k) (S : CentralSplittingData D) (sdr : ChainSDR D B),
        D.V = V1.space ∧ B.V = V1.space ∧
        B.C 0 = M1.space ∧ B.C 1 = Mm3.space ∧
        A.C 0 = Mm1.space ∧ A.C 1 = Mm1.space ∧
        S.chi = 1 + 1 + 1 ∧
        IsExactAug D ∧ IsExactAug B ∧ IsAcyclic A ∧
        (∃ a0 : (A.C 0).carrier, a0 ≠ (A.C 0).zero) ∧
        (∃ b0 : (B.C 0).carrier, B.aug.fn b0 ≠ B.V.zero) ∧
        (∃ b1 : (B.C 1).carrier, (B.d 0).fn b1 ≠ (B.C 0).zero) ∧
        (∀ n x, (sdr.incl.f n).fn ((sdr.proj.f n).fn x) =
          (linComp (linEvalPoly (S.z n) S.b) (linEvalPoly (S.z n) S.q)).fn x) ∧
        -- Genuine Casimir eigenvalues `3`, `-1`, `3` on `M(1)`, `M(-1)`, `M(-3)`
        (∃ e h f : sl2.space.carrier,
          sl2.bracket h e = sl2.space.smul (1 + 1) e ∧
          sl2.bracket h f = sl2.space.neg (sl2.space.smul (1 + 1) f) ∧
          sl2.bracket e f = h ∧
          (∀ v : M1.space.carrier,
            M1.space.add (M1.space.add (M1.act h (M1.act h v))
              (M1.space.smul (1 + 1) (M1.act h v)))
              (M1.space.smul ((1 + 1) * (1 + 1)) (M1.act f (M1.act e v))) =
              M1.space.smul (1 + 1 + 1) v) ∧
          (∀ v : Mm1.space.carrier,
            Mm1.space.add (Mm1.space.add (Mm1.act h (Mm1.act h v))
              (Mm1.space.smul (1 + 1) (Mm1.act h v)))
              (Mm1.space.smul ((1 + 1) * (1 + 1)) (Mm1.act f (Mm1.act e v))) =
              Mm1.space.neg v) ∧
          (∀ v : Mm3.space.carrier,
            Mm3.space.add (Mm3.space.add (Mm3.act h (Mm3.act h v))
              (Mm3.space.smul (1 + 1) (Mm3.act h v)))
              (Mm3.space.smul ((1 + 1) * (1 + 1)) (Mm3.act f (Mm3.act e v))) =
              Mm3.space.smul (1 + 1 + 1) v))) := by
  sorry

end OMA.S_mo_487159
