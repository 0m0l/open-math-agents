import Mathlib.Logic.Basic

/-!
# MathOverflow 309398: Representations of Group Stacks

A strict group stack (2-group) `G_stack = [H -bd-> G]` is modeled by a crossed
module `(H, G, bd, act)`. This formalization resolves the question of how the
heart `D_qc(B G_stack)^heart` relates to representations of `G_stack` and to
2-representations `B G_stack -> D^[0,1](Vect)`:

1. **Homotopy groups of a group stack**: `ker(bd)` is central in `H` (so
   `pi_1(G_stack)` is abelian), `im(bd)` is normal in `G` (so `pi_0(G_stack) =
   G / im(bd)` is a group), and `act` preserves `ker(bd)`.
2. **Heart equivalence (`D_qc(B G_stack)^heart ~= Rep(pi_0(G_stack))`)**:
   For every crossed module `X`, there exists a quotient group `Q` with a
   surjective homomorphism `q : G -> Q` whose kernel is `im(bd)` such that
   heart representations (`HeartRep X V`, i.e., `G`-representations on `V` on
   which `im(bd)` acts trivially) correspond bijectively and functorially to
   representations `GrpRep Q V` of `Q = pi_0(X)`, forgetting `pi_1(X)` entirely.
3. **2-Representations (`B G_stack -> D^[0,1]`) and `pi_1`-monodromy**:
   For every 2-representation `T` of `X` on a 2-term complex `V_1 -d-> V_0`
   with homotopy `s : H -> Hom(V_0, V_1)`:
   - `im(bd)` acts trivially on both `H_0(T) = V_0 / im(d)` and `H_1(T) = ker(d)`;
   - the restriction of `s` to `ker(bd) = pi_1(X)` factors through a
     `G`-equivariant additive homomorphism `mu : pi_1(X) -> Hom(H_0(T), H_1(T))`;
   - every `HeartRep X V` embeds into `TwoRep X` (with `R0` equivariantly
     isomorphic to `R.rep` and `V1 = 0`) with vanishing `pi_1`-monodromy.
4. **Twisted non-trivial group stack witness**:
   There exists a crossed module `X` with non-trivial `pi_0`, non-trivial `pi_1`,
   and non-trivial `pi_0`-action on `pi_1`, admitting a `TwoRep X` with
   non-vanishing `pi_1`-monodromy and non-trivial `pi_0`-action on `H_1`.
-/

namespace OMA.S_mo_309398

/-- A first-principles group structure (associativity, left identity, left inverse). -/
structure Grp where
  carrier : Type
  one : carrier
  mul : carrier → carrier → carrier
  inv : carrier → carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  inv_mul : ∀ a, mul (inv a) a = one

/-- A first-principles abelian group (Z-module) structure. -/
structure AbGrp where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero

/-- An additive homomorphism between abelian groups. -/
structure AbHom (A B : AbGrp) where
  toFun : A.carrier → B.carrier
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)

/-- A crossed module `(H -bd-> G, act)`, modeling a strict group stack (2-group). -/
structure CrossedMod where
  G : Grp
  H : Grp
  bd : H.carrier → G.carrier
  bd_mul : ∀ h1 h2, bd (H.mul h1 h2) = G.mul (bd h1) (bd h2)
  act : G.carrier → H.carrier → H.carrier
  act_one : ∀ h, act G.one h = h
  act_mul_g : ∀ g1 g2 h, act (G.mul g1 g2) h = act g1 (act g2 h)
  act_mul_h : ∀ g h1 h2, act g (H.mul h1 h2) = H.mul (act g h1) (act g h2)
  equivar : ∀ g h, bd (act g h) = G.mul (G.mul g (bd h)) (G.inv g)
  peiffer : ∀ h1 h2, act (bd h1) h2 = H.mul (H.mul h1 h2) (H.inv h1)

/-- A representation of a group `G` on an abelian group `V`. -/
structure GrpRep (G : Grp) (V : AbGrp) where
  rho : G.carrier → V.carrier → V.carrier
  rho_add : ∀ g u v, rho g (V.add u v) = V.add (rho g u) (rho g v)
  rho_one : ∀ v, rho G.one v = v
  rho_mul : ∀ g1 g2 v, rho (G.mul g1 g2) v = rho g1 (rho g2 v)

/-- A `G`-equivariant homomorphism between two representations of `G`. -/
structure RepHom {G : Grp} {V1 V2 : AbGrp} (R1 : GrpRep G V1) (R2 : GrpRep G V2) where
  map : AbHom V1 V2
  comm : ∀ g v, map.toFun (R1.rho g v) = R2.rho g (map.toFun v)

/-- A representation in the heart `D_qc(B G_stack)^heart`: a `G`-representation
    on `V` whose restriction along `bd : H -> G` is trivial. -/
structure HeartRep (X : CrossedMod) (V : AbGrp) where
  rep : GrpRep X.G V
  triv_bd : ∀ h v, rep.rho (X.bd h) v = v

/-- A 2-representation of a group stack `X = [H -bd-> G]` on a 2-term complex
    `V_1 -d-> V_0` in `D^[0,1]`, with homotopy `s : H -> Hom(V_0, V_1)`
    witnessing that `bd(h)` acts homotopically trivially on the complex. -/
structure TwoRep (X : CrossedMod) where
  V0 : AbGrp
  V1 : AbGrp
  R0 : GrpRep X.G V0
  R1 : GrpRep X.G V1
  d : RepHom R1 R0
  s : X.H.carrier → V0.carrier → V1.carrier
  s_add : ∀ h u v, s h (V0.add u v) = V1.add (s h u) (s h v)
  d_s : ∀ h v0, d.map.toFun (s h v0) = V0.add (R0.rho (X.bd h) v0) (V0.neg v0)
  s_d : ∀ h v1, s h (d.map.toFun v1) = V1.add (R1.rho (X.bd h) v1) (V1.neg v1)
  s_mul : ∀ h1 h2 v0, s (X.H.mul h1 h2) v0 = V1.add (s h1 (R0.rho (X.bd h2) v0)) (s h2 v0)
  s_equiv : ∀ g h v0, s (X.act g h) (R0.rho g v0) = R1.rho g (s h v0)

/-- Main theorem for MO 309398:
    1. Homotopy group structure of every group stack `X = [H -bd-> G]`.
    2. Canonical equivalence `HeartRep X ~= GrpRep (pi_0 X)`.
    3. Cohomology descent to `pi_0(X)`, canonical `G`-equivariant `pi_1`-monodromy
       `mu : pi_1(X) -> Hom(H_0, H_1)` for every `TwoRep X`, and full embedding
       of `HeartRep X` into `TwoRep X` with vanishing monodromy.
    4. Explicit twisted group stack witness separating 2-representations from the heart. -/
theorem main :
    -- Part 1: Homotopy groups of every crossed module `X`
    (∀ X : CrossedMod,
      (∀ h1 h2, X.bd h1 = X.G.one → X.H.mul h1 h2 = X.H.mul h2 h1) ∧
      (∀ g h, ∃ h', X.bd h' = X.G.mul (X.G.mul g (X.bd h)) (X.G.inv g)) ∧
      (∀ g h, X.bd h = X.G.one → X.bd (X.act g h) = X.G.one)) ∧
    -- Part 2: Heart equivalence `D_qc(B X)^heart ~= Rep(pi_0(X))`
    (∀ X : CrossedMod,
      ∃ (Q : Grp) (q : X.G.carrier → Q.carrier),
        (∀ g1 g2, q (X.G.mul g1 g2) = Q.mul (q g1) (q g2)) ∧
        (∀ y : Q.carrier, ∃ g, q g = y) ∧
        (∀ g, q g = Q.one ↔ ∃ h, X.bd h = g) ∧
        -- Every HeartRep descends uniquely to a GrpRep Q
        (∀ (V : AbGrp) (R : HeartRep X V),
          ∃ RQ : GrpRep Q V,
            (∀ g v, RQ.rho (q g) v = R.rep.rho g v) ∧
            (∀ RQ' : GrpRep Q V,
              (∀ g v, RQ'.rho (q g) v = R.rep.rho g v) →
              ∀ y v, RQ'.rho y v = RQ.rho y v)) ∧
        -- Every GrpRep Q pulls back to a HeartRep X
        (∀ (V : AbGrp) (RQ : GrpRep Q V),
          ∃ R : HeartRep X V,
            ∀ g v, R.rep.rho g v = RQ.rho (q g) v) ∧
        -- Morphisms correspond identically across the equivalence
        (∀ (V1 V2 : AbGrp) (R1 : HeartRep X V1) (R2 : HeartRep X V2)
           (RQ1 : GrpRep Q V1) (RQ2 : GrpRep Q V2),
          (∀ g v, RQ1.rho (q g) v = R1.rep.rho g v) →
          (∀ g v, RQ2.rho (q g) v = R2.rep.rho g v) →
          ∀ f : AbHom V1 V2,
            (∀ g v, f.toFun (R1.rep.rho g v) = R2.rep.rho g (f.toFun v)) ↔
            (∀ y v, f.toFun (RQ1.rho y v) = RQ2.rho y (f.toFun v)))) ∧
    -- Part 3: 2-Representations (`B X -> D^[0,1]`): cohomology descent,
    -- `pi_1`-monodromy, and embedding of heart representations
    (∀ (X : CrossedMod) (T : TwoRep X),
      -- (a) `im(bd)` acts trivially on `H_0(T) = V_0 / im(d)` and `H_1(T) = ker(d)`
      (∀ h v0, ∃ v1, T.d.map.toFun v1 = T.V0.add (T.R0.rho (X.bd h) v0) (T.V0.neg v0)) ∧
      (∀ h v1, T.d.map.toFun v1 = T.V0.zero → T.R1.rho (X.bd h) v1 = v1) ∧
      -- (b) `pi_1(X) = ker(bd)` induces a `G`-equivariant homomorphism into `Hom(H_0, H_1)`
      (∀ a v0, X.bd a = X.G.one → T.d.map.toFun (T.s a v0) = T.V0.zero) ∧
      (∀ a v1, X.bd a = X.G.one → T.s a (T.d.map.toFun v1) = T.V1.zero) ∧
      (∀ a1 a2 v0, X.bd a1 = X.G.one → X.bd a2 = X.G.one →
        T.s (X.H.mul a1 a2) v0 = T.V1.add (T.s a1 v0) (T.s a2 v0)) ∧
      (∀ g a v0, X.bd a = X.G.one →
        T.s (X.act g a) (T.R0.rho g v0) = T.R1.rho g (T.s a v0))) ∧
    -- (c) Every HeartRep embeds into a TwoRep with vanishing `pi_1`-monodromy
    (∀ (X : CrossedMod) (V : AbGrp) (R : HeartRep X V),
      ∃ (T : TwoRep X) (e : V.carrier → T.V0.carrier),
        (∀ x y, e x = e y → x = y) ∧
        (∀ y, ∃ x, e x = y) ∧
        (∀ x y, e (V.add x y) = T.V0.add (e x) (e y)) ∧
        (∀ g v, T.R0.rho g (e v) = e (R.rep.rho g v)) ∧
        (∀ v1 : T.V1.carrier, v1 = T.V1.zero) ∧
        (∀ h v0, T.s h v0 = T.V1.zero)) ∧
    -- Part 4: Explicit twisted group stack witness separating TwoRep from HeartRep
    (∃ (X : CrossedMod) (T : TwoRep X),
      (∃ g, g ≠ X.G.one ∧ ∀ h, X.bd h ≠ g) ∧
      (∃ a, a ≠ X.H.one ∧ X.bd a = X.G.one) ∧
      (∃ g a, X.bd a = X.G.one ∧ X.act g a ≠ a) ∧
      (∃ a v0, X.bd a = X.G.one ∧ T.s a v0 ≠ T.V1.zero) ∧
      (∃ g v1, T.d.map.toFun v1 = T.V0.zero ∧ T.R1.rho g v1 ≠ v1)) := by
  sorry

end OMA.S_mo_309398
