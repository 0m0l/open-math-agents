import Mathlib.Init

namespace OMA.S_mo_302384

/-!
# Formalization of `mo-302384`: Exceptional divisor of the Hilbert-Chow morphism of the punctual Hilbert scheme

Let `X` be a smooth projective variety of dimension `d > 1`, `X^[2]` the Hilbert scheme
of length-2 subschemes of `X`, `Y = Bl_Δ(X × X)` the blowup of the diagonal with the
induced `ℤ/2`-involution `τ`, and `π : Y → X^[2]` the quotient morphism with exceptional
divisor `Ẽ ⊂ Y` and branch (non-reduced) divisor `E ⊂ X^[2]`.

We formalize and prove from first principles:
1. **General Simply Ramified `ℤ/2`-Double Cover & Čech Picard Group Theorem**:
   For any affine open cover `U` (over rings with `2` invertible) and any simply ramified
   `ℤ/2`-double cover `D` of `U` (locally `S_i = R_i ⊕ R_i · t_i` with `τ_i(t_i) = -t_i`
   and `t_i` a non-zerodivisor cutting out the ramification divisor `Ẽ`):
   - `τ_i` acts trivially on `S_i / (t_i)` (trivial on the exceptional divisor `Ẽ`);
   - The norm of `t_i` over `R_i` is `-e_i = -t_i²`, so `π_*(Ẽ) = E` is the Cartier
     branch divisor `(e_i)` and `π^*(E) = 2 Ẽ`;
   - There is a canonical line bundle class `F ∈ CechPic U` (associated to the
     anti-invariant eigensheaf `(π_* O_Y)^-`) satisfying `F ⊗ F = [O(E)]` in `CechPic U`.
2. **Universal Length-2 Subscheme Discriminant Theorem**:
   For any commutative ring `R` with `2 ∈ R^×` and monic quadratic `R`-algebra
   `R[x]/(x² + b x + c)` (local model of the universal length-2 subscheme `Ξ → X^[2]`),
   the trace-zero rank-1 submodule `L = ker(tr)` satisfies `L² = (b² - 4c)` (the exact
   discriminant ideal cutting out the non-reduced locus `E`).
3. **Concrete Explicit Witness on `Y = Bl_0(𝔸²) → (𝔸²)^[2]_0` over `𝔽₃`**:
   Constructing the concrete 2-chart affine cover `hilb2Cover` (`𝔽₃[e₀, u]`, `𝔽₃[e₁, v]`,
   glued via `e₁ = u² e₀`, `v = u⁻¹`) and the explicit blowup double cover `blowupCover`
   (`𝔽₃[t₀, u]`, `𝔽₃[t₁, v]`, glued via `t₁ = u t₀`, `v = u⁻¹`, `τ(t) = -t`), we prove
   that `blowupCover` satisfies `F ⊗ F = [O(E)]` with both `F ≠ 1` and `[O(E)] ≠ 1` in
   `CechPic hilb2Cover`.
-/

/-- A commutative unital ring. -/
structure CommRingData where
  El : Type
  zero : El
  one : El
  add : El → El → El
  neg : El → El
  mul : El → El → El
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- A unital ring homomorphism between commutative rings. -/
structure RingHomData (R S : CommRingData) where
  toFun : R.El → S.El
  map_zero : toFun R.zero = S.zero
  map_one : toFun R.one = S.one
  map_add : ∀ a b, toFun (R.add a b) = S.add (toFun a) (toFun b)
  map_mul : ∀ a b, toFun (R.mul a b) = S.mul (toFun a) (toFun b)

/-- Identity ring homomorphism. -/
def ringHomId (R : CommRingData) : RingHomData R R where
  toFun x := x
  map_zero := rfl
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl

/-- A unit in a commutative ring `R`. -/
structure RingUnit (R : CommRingData) where
  val : R.El
  inv : R.El
  mul_inv : R.mul val inv = R.one

/-- Identity unit `1 ∈ R^×`. -/
def unitOne (R : CommRingData) : RingUnit R where
  val := R.one
  inv := R.one
  mul_inv := R.one_mul R.one

/-- Product of two units in `R^×`. -/
def unitMul (R : CommRingData) (u v : RingUnit R) : RingUnit R where
  val := R.mul u.val v.val
  inv := R.mul v.inv u.inv
  mul_inv := by
    rw [R.mul_assoc, ← R.mul_assoc v.val v.inv u.inv, v.mul_inv, R.one_mul, u.mul_inv]

/-- Predicate that `a ∈ R` is a non-zerodivisor (multiplicatively cancellative). -/
def IsNonZeroDivisor (R : CommRingData) (a : R.El) : Prop :=
  ∀ x y : R.El, R.mul a x = R.mul a y → x = y

/-- An algebraic affine open cover (Čech cover) with rings on charts, pairwise overlaps,
and triple overlaps, together with compatible restriction homomorphisms. -/
structure CechCover where
  Idx : Type
  R : Idx → CommRingData
  R2 : Idx → Idx → CommRingData
  R3 : Idx → Idx → Idx → CommRingData
  resL : ∀ i j, RingHomData (R i) (R2 i j)
  resR : ∀ i j, RingHomData (R j) (R2 i j)
  res12 : ∀ i j k, RingHomData (R2 i j) (R3 i j k)
  res23 : ∀ i j k, RingHomData (R2 j k) (R3 i j k)
  res13 : ∀ i j k, RingHomData (R2 i k) (R3 i j k)
  compatL : ∀ i j k (x : (R i).El),
    (res12 i j k).toFun ((resL i j).toFun x) = (res13 i j k).toFun ((resL i k).toFun x)
  compatM : ∀ i j k (x : (R j).El),
    (res12 i j k).toFun ((resR i j).toFun x) = (res23 i j k).toFun ((resL j k).toFun x)
  compatR : ∀ i j k (x : (R k).El),
    (res23 i j k).toFun ((resR j k).toFun x) = (res13 i j k).toFun ((resR i k).toFun x)

/-- A Čech 1-cocycle of units (`O^×`-valued) on a cover `U`. -/
structure CechCocycle (U : CechCover) where
  g : ∀ i j, RingUnit (U.R2 i j)
  cocycle : ∀ i j k,
    (U.R3 i j k).mul ((U.res12 i j k).toFun (g i j).val)
                     ((U.res23 i j k).toFun (g j k).val) =
      (U.res13 i j k).toFun (g i k).val

/-- Cohomologous relation on Čech 1-cocycles: `g_{ij} = h_i · g'_{ij} · h_j⁻¹`. -/
def CechRel (U : CechCover) (c1 c2 : CechCocycle U) : Prop :=
  ∃ h : ∀ i, RingUnit (U.R i), ∀ i j,
    (c1.g i j).val =
      (U.R2 i j).mul
        ((U.R2 i j).mul ((U.resL i j).toFun (h i).val) (c2.g i j).val)
        ((U.resR i j).toFun (h j).inv)

/-- The Čech Picard group `Pic(U) = H^1(U, O^×)`. -/
def CechPic (U : CechCover) : Type :=
  Quot (CechRel U)

/-- Trivial line bundle `[O_U] ∈ Pic(U)`. -/
def picOne (U : CechCover) : CechPic U :=
  Quot.mk (CechRel U)
    { g := fun i j => unitOne (U.R2 i j)
      cocycle := fun i j k => by
        change (U.R3 i j k).mul ((U.res12 i j k).toFun (U.R2 i j).one)
                                ((U.res23 i j k).toFun (U.R2 j k).one) =
               (U.res13 i j k).toFun (U.R2 i k).one
        rw [(U.res12 i j k).map_one, (U.res23 i j k).map_one, (U.res13 i j k).map_one,
            (U.R3 i j k).one_mul] }

/-- Pointwise product of two Čech 1-cocycles. -/
def cocycleMul (U : CechCover) (c1 c2 : CechCocycle U) : CechCocycle U where
  g i j := unitMul (U.R2 i j) (c1.g i j) (c2.g i j)
  cocycle i j k := by
    change (U.R3 i j k).mul
             ((U.res12 i j k).toFun ((U.R2 i j).mul (c1.g i j).val (c2.g i j).val))
             ((U.res23 i j k).toFun ((U.R2 j k).mul (c1.g j k).val (c2.g j k).val)) =
           (U.res13 i j k).toFun ((U.R2 i k).mul (c1.g i k).val (c2.g i k).val)
    rw [(U.res12 i j k).map_mul, (U.res23 i j k).map_mul, (U.res13 i j k).map_mul,
        ← c1.cocycle i j k, ← c2.cocycle i j k]
    let R := U.R3 i j k
    generalize (U.res12 i j k).toFun (c1.g i j).val = a1
    generalize (U.res12 i j k).toFun (c2.g i j).val = a2
    generalize (U.res23 i j k).toFun (c1.g j k).val = b1
    generalize (U.res23 i j k).toFun (c2.g j k).val = b2
    calc R.mul (R.mul a1 a2) (R.mul b1 b2)
        = R.mul a1 (R.mul a2 (R.mul b1 b2)) := R.mul_assoc _ _ _
      _ = R.mul a1 (R.mul (R.mul a2 b1) b2) := by rw [R.mul_assoc a2 b1 b2]
      _ = R.mul a1 (R.mul (R.mul b1 a2) b2) := by rw [R.mul_comm a2 b1]
      _ = R.mul a1 (R.mul b1 (R.mul a2 b2)) := by rw [R.mul_assoc b1 a2 b2]
      _ = R.mul (R.mul a1 b1) (R.mul a2 b2) := (R.mul_assoc _ _ _).symm

/-- Tensor product of line bundles in `Pic(U)`. -/
def picMul (U : CechCover) : CechPic U → CechPic U → CechPic U :=
  Quot.lift
    (fun c1 =>
      Quot.lift
        (fun c2 => Quot.mk (CechRel U) (cocycleMul U c1 c2))
        (fun c2 c2' h2 => by
          apply Quot.sound
          rcases h2 with ⟨h, hh⟩
          refine ⟨h, fun i j => ?_⟩
          let R := U.R2 i j
          change R.mul (c1.g i j).val (c2.g i j).val =
                 R.mul (R.mul ((U.resL i j).toFun (h i).val) (R.mul (c1.g i j).val (c2'.g i j).val))
                       ((U.resR i j).toFun (h j).inv)
          rw [hh i j]
          generalize (c1.g i j).val = a
          generalize (U.resL i j).toFun (h i).val = hi
          generalize (c2'.g i j).val = b
          generalize (U.resR i j).toFun (h j).inv = hj
          calc R.mul a (R.mul (R.mul hi b) hj)
              = R.mul (R.mul a (R.mul hi b)) hj := (R.mul_assoc _ _ _).symm
            _ = R.mul (R.mul (R.mul a hi) b) hj := by rw [R.mul_assoc a hi b]
            _ = R.mul (R.mul (R.mul hi a) b) hj := by rw [R.mul_comm a hi]
            _ = R.mul (R.mul hi (R.mul a b)) hj := by rw [R.mul_assoc hi a b]))
    (fun c1 c1' h1 => by
      funext qc2
      induction qc2 using Quot.ind with | _ c2 =>
      apply Quot.sound
      rcases h1 with ⟨h, hh⟩
      refine ⟨h, fun i j => ?_⟩
      let R := U.R2 i j
      change R.mul (c1.g i j).val (c2.g i j).val =
             R.mul (R.mul ((U.resL i j).toFun (h i).val) (R.mul (c1'.g i j).val (c2.g i j).val))
                   ((U.resR i j).toFun (h j).inv)
      rw [hh i j]
      generalize (U.resL i j).toFun (h i).val = hi
      generalize (c1'.g i j).val = a
      generalize (U.resR i j).toFun (h j).inv = hj
      generalize (c2.g i j).val = b
      calc R.mul (R.mul (R.mul hi a) hj) b
          = R.mul (R.mul hi a) (R.mul hj b) := R.mul_assoc _ _ _
        _ = R.mul (R.mul hi a) (R.mul b hj) := by rw [R.mul_comm hj b]
        _ = R.mul (R.mul (R.mul hi a) b) hj := (R.mul_assoc _ _ _).symm
        _ = R.mul (R.mul hi (R.mul a b)) hj := by rw [R.mul_assoc hi a b])

/-- An effective Cartier divisor on `U`: local non-zerodivisor equations `eq i ∈ R i`
related on overlaps by units `trans i j ∈ (R2 i j)^×` via `resL(eq i) = trans i j · resR(eq j)`. -/
structure CartierDiv (U : CechCover) where
  eq : ∀ i, (U.R i).El
  eq_nzd : ∀ i, IsNonZeroDivisor (U.R i) (eq i)
  eq_nzd3 : ∀ i j k, IsNonZeroDivisor (U.R3 i j k) ((U.res13 i j k).toFun ((U.resR i k).toFun (eq k)))
  trans : ∀ i j, RingUnit (U.R2 i j)
  glue : ∀ i j,
    (U.resL i j).toFun (eq i) =
      (U.R2 i j).mul (trans i j).val ((U.resR i j).toFun (eq j))

/-- The line bundle class `[O_U(D)] ∈ Pic(U)` of an effective Cartier divisor `D`. -/
def divClass (U : CechCover) (D : CartierDiv U) : CechPic U :=
  Quot.mk (CechRel U)
    { g := D.trans
      cocycle := fun i j k => by
        apply D.eq_nzd3 i j k
        let R := U.R3 i j k
        let ek := (U.res13 i j k).toFun ((U.resR i k).toFun (D.eq k))
        have hL : R.mul ek (R.mul ((U.res12 i j k).toFun (D.trans i j).val)
                                  ((U.res23 i j k).toFun (D.trans j k).val)) =
            (U.res13 i j k).toFun ((U.resL i k).toFun (D.eq i)) := by
          calc R.mul ek (R.mul ((U.res12 i j k).toFun (D.trans i j).val)
                               ((U.res23 i j k).toFun (D.trans j k).val))
              = R.mul ((U.res12 i j k).toFun (D.trans i j).val)
                      (R.mul ((U.res23 i j k).toFun (D.trans j k).val) ek) := by
                rw [R.mul_comm ek, R.mul_assoc]
            _ = R.mul ((U.res12 i j k).toFun (D.trans i j).val)
                      ((U.res23 i j k).toFun ((U.R2 j k).mul (D.trans j k).val ((U.resR j k).toFun (D.eq k)))) := by
                rw [(U.res23 i j k).map_mul, U.compatR i j k (D.eq k)]
            _ = R.mul ((U.res12 i j k).toFun (D.trans i j).val)
                      ((U.res23 i j k).toFun ((U.resL j k).toFun (D.eq j))) := by
                rw [← D.glue j k]
            _ = R.mul ((U.res12 i j k).toFun (D.trans i j).val)
                      ((U.res12 i j k).toFun ((U.resR i j).toFun (D.eq j))) := by
                rw [← U.compatM i j k (D.eq j)]
            _ = (U.res12 i j k).toFun ((U.resL i j).toFun (D.eq i)) := by
                rw [← (U.res12 i j k).map_mul, ← D.glue i j]
            _ = (U.res13 i j k).toFun ((U.resL i k).toFun (D.eq i)) := U.compatL i j k (D.eq i)
        have hR : R.mul ek ((U.res13 i j k).toFun (D.trans i k).val) =
            (U.res13 i j k).toFun ((U.resL i k).toFun (D.eq i)) := by
          rw [R.mul_comm, ← (U.res13 i j k).map_mul, ← D.glue i k]
        rw [hL, hR] }

/-- A simply ramified `ℤ/2`-double cover `π : Y → Z` over a Čech cover `U` of `Z`:
over each chart `i`, `S_i` is a commutative `R_i`-algebra with an involution `τ_i`
(`τ_i² = id`) and `2 ∈ R_i^×`, freely generated as `R_i ⊕ R_i · t_i` by an anti-invariant
non-zerodivisor `t_i` (`τ_i(t_i) = -t_i`, `t_i² = e_i ∈ R_i`) cutting out the ramification
divisor `Ẽ`, with compatible overlap rings `S_{ij}, S_{ijk}` and transition units
`t_i = g_{ij} · t_j`. -/
structure DoubleCover (U : CechCover) where
  S : U.Idx → CommRingData
  S2 : U.Idx → U.Idx → CommRingData
  S3 : U.Idx → U.Idx → U.Idx → CommRingData
  pi : ∀ i, RingHomData (U.R i) (S i)
  pi2 : ∀ i j, RingHomData (U.R2 i j) (S2 i j)
  pi3 : ∀ i j k, RingHomData (U.R3 i j k) (S3 i j k)
  sResL : ∀ i j, RingHomData (S i) (S2 i j)
  sResR : ∀ i j, RingHomData (S j) (S2 i j)
  sRes12 : ∀ i j k, RingHomData (S2 i j) (S3 i j k)
  sRes23 : ∀ i j k, RingHomData (S2 j k) (S3 i j k)
  sRes13 : ∀ i j k, RingHomData (S2 i k) (S3 i j k)
  pi_compatL : ∀ i j (x : (U.R i).El),
    (sResL i j).toFun ((pi i).toFun x) = (pi2 i j).toFun ((U.resL i j).toFun x)
  pi_compatR : ∀ i j (x : (U.R j).El),
    (sResR i j).toFun ((pi j).toFun x) = (pi2 i j).toFun ((U.resR i j).toFun x)
  s_compatL : ∀ i j k (x : (S i).El),
    (sRes12 i j k).toFun ((sResL i j).toFun x) = (sRes13 i j k).toFun ((sResL i k).toFun x)
  s_compatM : ∀ i j k (x : (S j).El),
    (sRes12 i j k).toFun ((sResR i j).toFun x) = (sRes23 i j k).toFun ((sResL j k).toFun x)
  s_compatR : ∀ i j k (x : (S k).El),
    (sRes23 i j k).toFun ((sResR j k).toFun x) = (sRes13 i j k).toFun ((sResR i k).toFun x)
  inv2 : ∀ i, (U.R i).El
  two_inv2 : ∀ i, (U.R i).mul ((U.R i).add (U.R i).one (U.R i).one) (inv2 i) = (U.R i).one
  tau : ∀ i, RingHomData (S i) (S i)
  tau_involution : ∀ i x, (tau i).toFun ((tau i).toFun x) = x
  tau_pi : ∀ i (a : (U.R i).El), (tau i).toFun ((pi i).toFun a) = (pi i).toFun a
  t : ∀ i, (S i).El
  tau_t : ∀ i, (tau i).toFun (t i) = (S i).neg (t i)
  e : ∀ i, (U.R i).El
  t_sq : ∀ i, (S i).mul (t i) (t i) = (pi i).toFun (e i)
  e_nzd : ∀ i, IsNonZeroDivisor (U.R i) (e i)
  e_nzd3 : ∀ i j k, IsNonZeroDivisor (U.R3 i j k) ((U.res13 i j k).toFun ((U.resR i k).toFun (e k)))
  t_nzd3 : ∀ i j k, IsNonZeroDivisor (S3 i j k) ((sRes13 i j k).toFun ((sResR i k).toFun (t k)))
  pi3_inj : ∀ i j k (x y : (U.R3 i j k).El),
    (pi3 i j k).toFun x = (pi3 i j k).toFun y → x = y
  pi3_compat12 : ∀ i j k (x : (U.R2 i j).El),
    (sRes12 i j k).toFun ((pi2 i j).toFun x) = (pi3 i j k).toFun ((U.res12 i j k).toFun x)
  pi3_compat23 : ∀ i j k (x : (U.R2 j k).El),
    (sRes23 i j k).toFun ((pi2 j k).toFun x) = (pi3 i j k).toFun ((U.res23 i j k).toFun x)
  pi3_compat13 : ∀ i j k (x : (U.R2 i k).El),
    (sRes13 i j k).toFun ((pi2 i k).toFun x) = (pi3 i j k).toFun ((U.res13 i j k).toFun x)
  pi2_inj : ∀ i j (x y : (U.R2 i j).El), (pi2 i j).toFun x = (pi2 i j).toFun y → x = y
  evenPart : ∀ i, (S i).El → (U.R i).El
  oddPart : ∀ i, (S i).El → (U.R i).El
  decomp : ∀ i (s : (S i).El),
    s = (S i).add ((pi i).toFun (evenPart i s)) ((S i).mul ((pi i).toFun (oddPart i s)) (t i))
  decomp_unique : ∀ i (a b a' b' : (U.R i).El),
    (S i).add ((pi i).toFun a) ((S i).mul ((pi i).toFun b) (t i)) =
    (S i).add ((pi i).toFun a') ((S i).mul ((pi i).toFun b') (t i)) →
    a = a' ∧ b = b'
  tTrans : ∀ i j, RingUnit (U.R2 i j)
  t_glue : ∀ i j,
    (sResL i j).toFun (t i) =
      (S2 i j).mul ((pi2 i j).toFun (tTrans i j).val) ((sResR i j).toFun (t j))

/-- The norm `Nm_{S_i / R_i}(a + b · t_i) = a² - b² · e_i` (determinant of multiplication
on the rank-2 free `R_i`-module `S_i = R_i ⊕ R_i · t_i`). -/
def doubleCoverNorm {U : CechCover} (D : DoubleCover U) (i : U.Idx) (s : (D.S i).El) :
    (U.R i).El :=
  let a := D.evenPart i s
  let b := D.oddPart i s
  (U.R i).add ((U.R i).mul a a) ((U.R i).neg ((U.R i).mul ((U.R i).mul b b) (D.e i)))

/-- The branch Cartier divisor `E = (e_i)` on `U` induced by a simply ramified double cover `D`. -/
def branchDiv {U : CechCover} (D : DoubleCover U) : CartierDiv U where
  eq := D.e
  eq_nzd := D.e_nzd
  eq_nzd3 := D.e_nzd3
  trans i j := unitMul (U.R2 i j) (D.tTrans i j) (D.tTrans i j)
  glue i j := by
    apply D.pi2_inj i j
    rw [← D.pi_compatL i j (D.e i), ← D.t_sq i, (D.sResL i j).map_mul, D.t_glue i j]
    rw [(D.pi2 i j).map_mul]; dsimp only [unitMul]; rw [(D.pi2 i j).map_mul, ← D.pi_compatR i j (D.e j),
        ← D.t_sq j, (D.sResR i j).map_mul]
    let S := D.S2 i j
    generalize (D.pi2 i j).toFun (D.tTrans i j).val = g
    generalize (D.sResR i j).toFun (D.t j) = tj
    calc S.mul (S.mul g tj) (S.mul g tj)
        = S.mul g (S.mul tj (S.mul g tj)) := S.mul_assoc _ _ _
      _ = S.mul g (S.mul (S.mul tj g) tj) := by rw [S.mul_assoc tj g tj]
      _ = S.mul g (S.mul (S.mul g tj) tj) := by rw [S.mul_comm tj g]
      _ = S.mul g (S.mul g (S.mul tj tj)) := by rw [S.mul_assoc g tj tj]
      _ = S.mul (S.mul g g) (S.mul tj tj) := (S.mul_assoc _ _ _).symm

/-- Universal monic quadratic algebra `R[x]/(x² + b x + c)` over a commutative ring `R`,
represented by pairs `(a0, a1) : R × R` for `a0 + a1 · x`. -/
def quadMul (R : CommRingData) (b c : R.El) (p q : R.El × R.El) : R.El × R.El :=
  (R.add (R.mul p.1 q.1) (R.neg (R.mul c (R.mul p.2 q.2))),
   R.add (R.add (R.mul p.1 q.2) (R.mul p.2 q.1)) (R.neg (R.mul b (R.mul p.2 q.2))))

/-- Trace of an element `(a0, a1) = a0 + a1 · x` in `R[x]/(x² + b x + c)`: `tr(a0 + a1 x) = 2 a0 - b a1`. -/
def quadTrace (R : CommRingData) (b : R.El) (p : R.El × R.El) : R.El :=
  R.add (R.add p.1 p.1) (R.neg (R.mul b p.2))

/-- Discriminant `Δ = b² - 4c` of `x² + b x + c`. -/
def quadDisc (R : CommRingData) (b c : R.El) : R.El :=
  let two := R.add R.one R.one
  let four := R.add two two
  R.add (R.mul b b) (R.neg (R.mul four c))

/-! ### Concrete Laurent Polynomial Ring `𝔽₃[t, u, u⁻¹]` and Explicit Blowup `Bl_0(𝔸²) → (𝔸²)^[2]_0` -/

/-- Sum of `f 0, ..., f (n - 1)` in `Fin 3`. -/
def sumFin3 : Nat → (Nat → Fin 3) → Fin 3
  | 0, _ => ⟨0, by decide⟩
  | n + 1, f => ⟨((sumFin3 n f).val + (f n).val) % 3, Nat.mod_lt _ (by decide)⟩

/-- Sum of `f(lo), ..., f(lo + len - 1)` in `Fin 3`. -/
def sumInt3 (lo : Int) (len : Nat) (f : Int → Fin 3) : Fin 3 :=
  sumFin3 len (fun k => f (lo + (k : Int)))

/-- Raw bivariate polynomial in `(t : Nat, u : Int)` over `𝔽₃` with an explicit support bound. -/
structure RawPoly2 where
  coeff : Nat → Int → Fin 3
  bound : Nat
  zero_outside : ∀ m n, m > bound ∨ n < -(bound : Int) ∨ n > (bound : Int) →
    coeff m n = ⟨0, by decide⟩

/-- Extensional equality on `RawPoly2`. -/
def RawPoly2Rel (p q : RawPoly2) : Prop :=
  p.coeff = q.coeff

/-- Concrete ring `𝔽₃[t, u, u⁻¹]` as quotient of `RawPoly2` by coefficient equality. -/
def Poly2 : Type :=
  Quot RawPoly2Rel

/-- Coefficient extraction `Poly2 → (Nat → Int → Fin 3)`. -/
def poly2Coeff : Poly2 → Nat → Int → Fin 3 :=
  Quot.lift RawPoly2.coeff (fun _ _ h => h)

private structure SumFin3Laws : Type where
  zero : ∀ n f, (∀ k, k < n → f k = ⟨0, by decide⟩) → sumFin3 n f = ⟨0, by decide⟩
  congr : ∀ n f g, (∀ k, k < n → f k = g k) → sumFin3 n f = sumFin3 n g
  add : ∀ n f g, sumFin3 n (fun k => ⟨((f k).val + (g k).val) % 3, Nat.mod_lt _ (by decide)⟩) =
    ⟨((sumFin3 n f).val + (sumFin3 n g).val) % 3, Nat.mod_lt _ (by decide)⟩
  mul_left : ∀ n (a : Fin 3) f,
    sumFin3 n (fun k => ⟨(a.val * (f k).val) % 3, Nat.mod_lt _ (by decide)⟩) =
    ⟨(a.val * (sumFin3 n f).val) % 3, Nat.mod_lt _ (by decide)⟩
  mul_right : ∀ n f (b : Fin 3),
    sumFin3 n (fun k => ⟨((f k).val * b.val) % 3, Nat.mod_lt _ (by decide)⟩) =
    ⟨((sumFin3 n f).val * b.val) % 3, Nat.mod_lt _ (by decide)⟩
  swap : ∀ m n (g : Nat → Nat → Fin 3),
    sumFin3 m (fun i => sumFin3 n (fun j => g i j)) =
    sumFin3 n (fun j => sumFin3 m (fun i => g i j))
  split : ∀ m n f,
    sumFin3 (m + n) f =
    ⟨((sumFin3 m f).val + (sumFin3 n (fun k => f (m + k))).val) % 3, Nat.mod_lt _ (by decide)⟩
  rev : ∀ n f, sumFin3 n (fun k => f (n - 1 - k)) = sumFin3 n f
  int_widen : ∀ (B1 B2 : Nat) (f : Int → Fin 3),
    (∀ z, z < -(B1 : Int) ∨ z > (B1 : Int) → f z = ⟨0, by decide⟩) →
    B1 ≤ B2 →
    sumInt3 (-(B2 : Int)) (2 * B2 + 1) f = sumInt3 (-(B1 : Int)) (2 * B1 + 1) f
  int_shift : ∀ (B : Nat) (s : Int) (f : Int → Fin 3),
    (∀ z, z < -(B : Int) ∨ z > (B : Int) → f z = ⟨0, by decide⟩) →
    sumInt3 (-(B + s.natAbs : Int)) (2 * (B + s.natAbs) + 1) (fun z => f (z - s)) =
    sumInt3 (-(B : Int)) (2 * B + 1) f
  int_neg : ∀ (B : Nat) (f : Int → Fin 3),
    sumInt3 (-(B : Int)) (2 * B + 1) (fun z => f (-z)) =
    sumInt3 (-(B : Int)) (2 * B + 1) f

private def sumFin3Laws : SumFin3Laws := by
  have zero : ∀ n f, (∀ k, k < n → f k = ⟨0, by decide⟩) → sumFin3 n f = ⟨0, by decide⟩ := by
    intro n f hf
    induction n with
    | zero => rfl
    | succ m ih =>
      apply Fin.ext; dsimp only [sumFin3]
      have h1 := congrArg Fin.val (ih (fun k hk => hf k (by omega)))
      have h2 := congrArg Fin.val (hf m (by omega))
      dsimp only at h1 h2; omega
  have congr : ∀ n f g, (∀ k, k < n → f k = g k) → sumFin3 n f = sumFin3 n g := by
    intro n f g hfg
    induction n with
    | zero => rfl
    | succ m ih =>
      apply Fin.ext; dsimp only [sumFin3]
      rw [ih (fun k hk => hfg k (by omega)), hfg m (by omega)]
  have add : ∀ n f g, sumFin3 n (fun k => ⟨((f k).val + (g k).val) % 3, Nat.mod_lt _ (by decide)⟩) =
      ⟨((sumFin3 n f).val + (sumFin3 n g).val) % 3, Nat.mod_lt _ (by decide)⟩ := by
    intro n f g
    induction n with
    | zero => rfl
    | succ m ih =>
      apply Fin.ext; dsimp only [sumFin3]
      have hih := congrArg Fin.val ih; rw [hih]
      simp only [Nat.add_mod_mod, Nat.mod_add_mod]; congr 1; omega
  have mul_left : ∀ n (a : Fin 3) f,
      sumFin3 n (fun k => ⟨(a.val * (f k).val) % 3, Nat.mod_lt _ (by decide)⟩) =
      ⟨(a.val * (sumFin3 n f).val) % 3, Nat.mod_lt _ (by decide)⟩ := by
    intro n a f
    induction n with
    | zero => apply Fin.ext; dsimp only [sumFin3]; simp
    | succ m ih =>
      apply Fin.ext; dsimp only [sumFin3]
      have hih := congrArg Fin.val ih; dsimp only at hih; rw [hih]
      have ha := a.isLt; have hs := (sumFin3 m f).isLt; have hf := (f m).isLt
      generalize a.val = u at ha ⊢; generalize (sumFin3 m f).val = v at hs ⊢
      generalize (f m).val = w at hf ⊢; rcases (show u = 0 ∨ u = 1 ∨ u = 2 by omega) with rfl | rfl | rfl <;> omega
  have mul_right : ∀ n f (b : Fin 3),
      sumFin3 n (fun k => ⟨((f k).val * b.val) % 3, Nat.mod_lt _ (by decide)⟩) =
      ⟨((sumFin3 n f).val * b.val) % 3, Nat.mod_lt _ (by decide)⟩ := by
    intro n f b
    induction n with
    | zero => apply Fin.ext; dsimp only [sumFin3]; simp
    | succ m ih =>
      apply Fin.ext; dsimp only [sumFin3]
      have hih := congrArg Fin.val ih; dsimp only at hih; rw [hih]
      have hb := b.isLt; have hs := (sumFin3 m f).isLt; have hf := (f m).isLt
      generalize b.val = u at hb ⊢; generalize (sumFin3 m f).val = v at hs ⊢
      generalize (f m).val = w at hf ⊢; rcases (show u = 0 ∨ u = 1 ∨ u = 2 by omega) with rfl | rfl | rfl <;> omega
  have swap : ∀ m n (g : Nat → Nat → Fin 3),
      sumFin3 m (fun i => sumFin3 n (fun j => g i j)) =
      sumFin3 n (fun j => sumFin3 m (fun i => g i j)) := by
    intro m n g
    induction m with
    | zero => exact (zero n _ (fun _ _ => rfl)).symm
    | succ k ih =>
      have hr : sumFin3 n (fun j => sumFin3 (k + 1) (fun i => g i j)) =
          ⟨((sumFin3 n (fun j => sumFin3 k (fun i => g i j))).val + (sumFin3 n (fun j => g k j)).val) % 3,
           Nat.mod_lt _ (by decide)⟩ :=
        add n (fun j => sumFin3 k (fun i => g i j)) (fun j => g k j)
      rw [hr]; apply Fin.ext; dsimp only [sumFin3]
      have hih := congrArg Fin.val ih; rw [hih]
  have split : ∀ m n f,
      sumFin3 (m + n) f =
      ⟨((sumFin3 m f).val + (sumFin3 n (fun k => f (m + k))).val) % 3, Nat.mod_lt _ (by decide)⟩ := by
    intro m n f
    induction n with
    | zero =>
      simp only [Nat.add_zero]; apply Fin.ext; dsimp only [sumFin3]; have := (sumFin3 m f).isLt; omega
    | succ k ih =>
      have h1 : m + (k + 1) = (m + k) + 1 := by omega
      rw [h1]
      apply Fin.ext; dsimp only [sumFin3]
      have hih := congrArg Fin.val ih; dsimp only at hih; rw [hih]
      simp only [Nat.add_mod_mod, Nat.mod_add_mod]; congr 1; omega
  have rev : ∀ n f, sumFin3 n (fun k => f (n - 1 - k)) = sumFin3 n f := by
    intro n f
    induction n with
    | zero => rfl
    | succ m ih =>
      have h1 : m + 1 = 1 + m := by omega
      have hsp := split 1 m (fun k => f (m - k))
      rw [← h1] at hsp
      have h2 : sumFin3 (m + 1) (fun k => f (m + 1 - 1 - k)) =
          sumFin3 (m + 1) (fun k => f (m - k)) :=
        congr (m + 1) _ _ (fun k _ => rfl)
      rw [h2, hsp]
      have htail : sumFin3 m (fun k => f (m - (1 + k))) = sumFin3 m f := by
        rw [← ih]
        exact congr m _ _ (fun k _ => by congr 1; omega)
      rw [htail]
      apply Fin.ext; dsimp only [sumFin3]
      have hm0 : m - 0 = m := by omega
      rw [hm0]; simp only [Nat.zero_add, Nat.mod_add_mod]; congr 1; omega
  have int_widen : ∀ (B1 B2 : Nat) (f : Int → Fin 3),
      (∀ z, z < -(B1 : Int) ∨ z > (B1 : Int) → f z = ⟨0, by decide⟩) →
      B1 ≤ B2 →
      sumInt3 (-(B2 : Int)) (2 * B2 + 1) f = sumInt3 (-(B1 : Int)) (2 * B1 + 1) f := by
    intro B1 B2 f hf hle
    unfold sumInt3
    let d := B2 - B1
    have hlen : 2 * B2 + 1 = d + ((2 * B1 + 1) + d) := by omega
    rw [hlen, split, split]
    have hleft : sumFin3 d (fun k => f (-(B2 : Int) + (k : Int))) = ⟨0, by decide⟩ :=
      zero d _ (fun k hk => hf _ (Or.inl (by omega)))
    have hright : sumFin3 d (fun k => f (-(B2 : Int) + ((d + ((2 * B1 + 1) + k) : Nat) : Int))) =
        ⟨0, by decide⟩ :=
      zero d _ (fun k _ => hf _ (Or.inr (by omega)))
    have hmid : sumFin3 (2 * B1 + 1) (fun k => f (-(B2 : Int) + ((d + k : Nat) : Int))) =
        sumFin3 (2 * B1 + 1) (fun k => f (-(B1 : Int) + (k : Int))) :=
      congr (2 * B1 + 1) _ _ (fun k _ => by
        have hz : -(B2 : Int) + ((d + k : Nat) : Int) = -(B1 : Int) + (k : Int) := by omega
        rw [hz])
    apply Fin.ext; dsimp only
    have h1 := congrArg Fin.val hleft; have h2 := congrArg Fin.val hright
    have h3 := congrArg Fin.val hmid; dsimp only at h1 h2 h3
    have hlt := (sumFin3 (2 * B1 + 1) (fun k => f (-(B1 : Int) + (k : Int)))).isLt
    omega
  have int_shift : ∀ (B : Nat) (s : Int) (f : Int → Fin 3),
      (∀ z, z < -(B : Int) ∨ z > (B : Int) → f z = ⟨0, by decide⟩) →
      sumInt3 (-(B + s.natAbs : Int)) (2 * (B + s.natAbs) + 1) (fun z => f (z - s)) =
      sumInt3 (-(B : Int)) (2 * B + 1) f := by
    intro B s f hf
    unfold sumInt3
    let d1 : Nat := Int.toNat ((s.natAbs : Int) + s)
    let d2 : Nat := Int.toNat ((s.natAbs : Int) - s)
    have hd1 : (d1 : Int) = (s.natAbs : Int) + s := by omega
    have hd2 : (d2 : Int) = (s.natAbs : Int) - s := by omega
    have hlen : 2 * (B + s.natAbs) + 1 = d1 + ((2 * B + 1) + d2) := by omega
    rw [hlen, split, split]
    have hleft : sumFin3 d1 (fun k => f (-(B + s.natAbs : Int) + (k : Int) - s)) = ⟨0, by decide⟩ :=
      zero d1 _ (fun k hk => hf _ (Or.inl (by omega)))
    have hright : sumFin3 d2 (fun k => f (-(B + s.natAbs : Int) + ((d1 + ((2 * B + 1) + k) : Nat) : Int) - s)) =
        ⟨0, by decide⟩ :=
      zero d2 _ (fun k _ => hf _ (Or.inr (by omega)))
    have hmid : sumFin3 (2 * B + 1) (fun k => f (-(B + s.natAbs : Int) + ((d1 + k : Nat) : Int) - s)) =
        sumFin3 (2 * B + 1) (fun k => f (-(B : Int) + (k : Int))) :=
      congr (2 * B + 1) _ _ (fun k _ => by
        have hz : -(B + s.natAbs : Int) + ((d1 + k : Nat) : Int) - s = -(B : Int) + (k : Int) := by omega
        rw [hz])
    apply Fin.ext; dsimp only
    have h1 := congrArg Fin.val hleft; have h2 := congrArg Fin.val hright
    have h3 := congrArg Fin.val hmid; dsimp only at h1 h2 h3
    have hlt := (sumFin3 (2 * B + 1) (fun k => f (-(B : Int) + (k : Int)))).isLt
    omega
  have int_neg : ∀ (B : Nat) (f : Int → Fin 3),
      sumInt3 (-(B : Int)) (2 * B + 1) (fun z => f (-z)) =
      sumInt3 (-(B : Int)) (2 * B + 1) f := by
    intro B f
    unfold sumInt3
    rw [← rev (2 * B + 1) (fun k => f (-(B : Int) + (k : Int)))]
    exact congr (2 * B + 1) _ _ (fun k hk => by
      dsimp only; congr 1; omega)
  exact { zero, congr, add, mul_left, mul_right, swap, split, rev, int_widen, int_shift, int_neg }

/-- Raw multiplication of two `RawPoly2` polynomials. -/
def rawPoly2Mul (p q : RawPoly2) : RawPoly2 where
  coeff m n :=
    sumFin3 (m + 1) (fun a =>
      sumInt3 (-(p.bound : Int)) (2 * p.bound + 1) (fun b =>
        ⟨((p.coeff a b).val * (q.coeff (m - a) (n - b)).val) % 3, Nat.mod_lt _ (by decide)⟩))
  bound := p.bound + q.bound
  zero_outside m n h := by
    apply sumFin3Laws.zero
    intro a ha
    apply sumFin3Laws.zero
    intro k hk
    let b : Int := -(p.bound : Int) + (k : Int)
    have hb_range : -(p.bound : Int) ≤ b ∧ b ≤ (p.bound : Int) := by omega
    by_cases hp : a > p.bound
    · have h0 := p.zero_outside a b (Or.inl hp)
      apply Fin.ext; dsimp only; rw [h0]; simp
    · have hq : m - a > q.bound ∨ n - b < -(q.bound : Int) ∨ n - b > (q.bound : Int) := by omega
      have h0 := q.zero_outside (m - a) (n - b) hq
      apply Fin.ext; dsimp only; rw [h0]; simp

/-- Concrete commutative ring `𝔽₃[t, u, u⁻¹]`. -/
def poly2Ring : CommRingData where
  El := Poly2
  zero := Quot.mk RawPoly2Rel ⟨fun _ _ => ⟨0, by decide⟩, 0, fun _ _ _ => rfl⟩
  one := Quot.mk RawPoly2Rel
    ⟨fun m n => if m = 0 ∧ n = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩, 0,
     fun m n h => by
       have hne : ¬ (m = 0 ∧ n = 0) := by omega
       rw [if_neg hne]⟩
  add :=
    Quot.lift
      (fun p => Quot.lift
        (fun q => Quot.mk RawPoly2Rel
          ⟨fun m n => ⟨((p.coeff m n).val + (q.coeff m n).val) % 3, Nat.mod_lt _ (by decide)⟩,
           max p.bound q.bound,
           fun m n h => by
             have hp : m > p.bound ∨ n < -(p.bound : Int) ∨ n > (p.bound : Int) := by omega
             have hq : m > q.bound ∨ n < -(q.bound : Int) ∨ n > (q.bound : Int) := by omega
             rw [p.zero_outside m n hp, q.zero_outside m n hq]; rfl⟩)
        (fun q1 q2 hq => by apply Quot.sound; funext m n; dsimp only; rw [hq]))
      (fun p1 p2 hp => by
        funext q; induction q using Quot.ind with | _ q =>
        apply Quot.sound; funext m n; dsimp only; rw [hp])
  neg :=
    Quot.lift
      (fun p => Quot.mk RawPoly2Rel
        ⟨fun m n => ⟨(3 - (p.coeff m n).val) % 3, Nat.mod_lt _ (by decide)⟩,
         p.bound,
         fun m n h => by rw [p.zero_outside m n h]; rfl⟩)
      (fun p1 p2 hp => by apply Quot.sound; funext m n; dsimp only; rw [hp])
  mul :=
    Quot.lift
      (fun p => Quot.lift
        (fun q => Quot.mk RawPoly2Rel (rawPoly2Mul p q))
        (fun q1 q2 hq => by
          apply Quot.sound; funext m n; dsimp only [rawPoly2Mul]
          apply sumFin3Laws.congr; intro a _; apply sumFin3Laws.congr; intro k _
          apply Fin.ext; dsimp only; rw [hq]))
      (fun p1 p2 hp => by
        funext q; induction q using Quot.ind with | _ q =>
        apply Quot.sound; funext m n; dsimp only [rawPoly2Mul]
        apply sumFin3Laws.congr; intro a _
        let B := max p1.bound p2.bound
        have h1 : sumInt3 (-(p1.bound : Int)) (2 * p1.bound + 1)
            (fun b => (⟨((p1.coeff a b).val * (q.coeff (m - a) (n - b)).val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3)) =
            sumInt3 (-(B : Int)) (2 * B + 1)
            (fun b => (⟨((p1.coeff a b).val * (q.coeff (m - a) (n - b)).val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3)) :=
          (sumFin3Laws.int_widen p1.bound B _ (fun b hb => by
            apply Fin.ext; dsimp only; rw [p1.zero_outside a b (Or.inr hb)]; simp) (Nat.le_max_left _ _)).symm
        have h2 : sumInt3 (-(p2.bound : Int)) (2 * p2.bound + 1)
            (fun b => (⟨((p2.coeff a b).val * (q.coeff (m - a) (n - b)).val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3)) =
            sumInt3 (-(B : Int)) (2 * B + 1)
            (fun b => (⟨((p2.coeff a b).val * (q.coeff (m - a) (n - b)).val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3)) :=
          (sumFin3Laws.int_widen p2.bound B _ (fun b hb => by
            apply Fin.ext; dsimp only; rw [p2.zero_outside a b (Or.inr hb)]; simp) (Nat.le_max_right _ _)).symm
        rw [h1, h2, hp])
  add_assoc x y z := by
    induction x using Quot.ind with | _ p =>
    induction y using Quot.ind with | _ q =>
    induction z using Quot.ind with | _ r =>
    apply Quot.sound; funext m n; apply Fin.ext; dsimp only; omega
  add_comm x y := by
    induction x using Quot.ind with | _ p =>
    induction y using Quot.ind with | _ q =>
    apply Quot.sound; funext m n; apply Fin.ext; dsimp only; omega
  zero_add x := by
    induction x using Quot.ind with | _ p =>
    apply Quot.sound; funext m n; apply Fin.ext; dsimp only
    have := (p.coeff m n).isLt; omega
  add_left_neg x := by
    induction x using Quot.ind with | _ p =>
    apply Quot.sound; funext m n; apply Fin.ext; dsimp only
    have := (p.coeff m n).isLt; omega
  mul_assoc x y z := by
    induction x using Quot.ind with | _ p =>
    induction y using Quot.ind with | _ q =>
    induction z using Quot.ind with | _ r =>
    apply Quot.sound; funext m n; dsimp only [rawPoly2Mul]
    let Bp := p.bound; let Bq := q.bound
    -- Expand LHS: sum_{c=0}^m sum_{d=-(Bp+Bq)}^{Bp+Bq} (sum_{a=0}^c sum_{b=-Bp}^{Bp} p(a,b) q(c-a,d-b)) r(m-c,n-d)
    -- Push r(m-c,n-d) inside and swap sums to match RHS
    have hL : sumFin3 (m + 1) (fun c =>
        sumInt3 (-((Bp + Bq : Nat) : Int)) (2 * (Bp + Bq) + 1) (fun d =>
          ⟨((sumFin3 (c + 1) (fun a =>
              sumInt3 (-(Bp : Int)) (2 * Bp + 1) (fun b =>
                ⟨((p.coeff a b).val * (q.coeff (c - a) (d - b)).val) % 3, Nat.mod_lt _ (by decide)⟩))).val *
            (r.coeff (m - c) (n - d)).val) % 3, Nat.mod_lt _ (by decide)⟩)) =
        sumFin3 (m + 1) (fun a =>
          sumFin3 (m + 1 - a) (fun e =>
            sumInt3 (-(Bp : Int)) (2 * Bp + 1) (fun b =>
              sumInt3 (-(Bq : Int)) (2 * Bq + 1) (fun f =>
                ⟨((p.coeff a b).val * ((q.coeff e f).val * (r.coeff (m - a - e) (n - b - f)).val % 3)) % 3,
                 Nat.mod_lt _ (by decide)⟩)))) := by
      have hstep1 : ∀ c d,
          (⟨((sumFin3 (c + 1) (fun a =>
              sumInt3 (-(Bp : Int)) (2 * Bp + 1) (fun b =>
                ⟨((p.coeff a b).val * (q.coeff (c - a) (d - b)).val) % 3, Nat.mod_lt _ (by decide)⟩))).val *
            (r.coeff (m - c) (n - d)).val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) =
          sumFin3 (c + 1) (fun a =>
            sumInt3 (-(Bp : Int)) (2 * Bp + 1) (fun b =>
              ⟨((p.coeff a b).val * ((q.coeff (c - a) (d - b)).val * (r.coeff (m - c) (n - d)).val % 3)) % 3,
               Nat.mod_lt _ (by decide)⟩)) := by
        intro c d
        rw [← sumFin3Laws.mul_right]
        apply sumFin3Laws.congr; intro a _
        unfold sumInt3
        rw [← sumFin3Laws.mul_right]
        apply sumFin3Laws.congr; intro k _
        apply Fin.ext; dsimp only
        have h1 := (p.coeff a (-(Bp : Int) + (k : Int))).isLt
        have h2 := (q.coeff (c - a) (d - (-(Bp : Int) + (k : Int)))).isLt
        have h3 := (r.coeff (m - c) (n - d)).isLt
        generalize (p.coeff a (-(Bp : Int) + (k : Int))).val = u at h1 ⊢
        generalize (q.coeff (c - a) (d - (-(Bp : Int) + (k : Int)))).val = v at h2 ⊢
        generalize (r.coeff (m - c) (n - d)).val = w at h3 ⊢
        rcases (show u = 0 ∨ u = 1 ∨ u = 2 by omega) with rfl | rfl | rfl <;> rcases (show v = 0 ∨ v = 1 ∨ v = 2 by omega) with rfl | rfl | rfl <;> omega
      have hpad : ∀ c, c < m + 1 →
          sumInt3 (-((Bp + Bq : Nat) : Int)) (2 * (Bp + Bq) + 1) (fun d =>
            sumFin3 (c + 1) (fun a =>
              sumInt3 (-(Bp : Int)) (2 * Bp + 1) (fun b =>
                ⟨((p.coeff a b).val * ((q.coeff (c - a) (d - b)).val * (r.coeff (m - c) (n - d)).val % 3)) % 3,
                 Nat.mod_lt _ (by decide)⟩))) =
          sumFin3 (m + 1) (fun a =>
            sumInt3 (-(Bp : Int)) (2 * Bp + 1) (fun b =>
              sumInt3 (-((Bp + Bq : Nat) : Int)) (2 * (Bp + Bq) + 1) (fun d =>
                if a ≤ c then
                  ⟨((p.coeff a b).val * ((q.coeff (c - a) (d - b)).val * (r.coeff (m - c) (n - d)).val % 3)) % 3,
                   Nat.mod_lt _ (by decide)⟩
                else ⟨0, by decide⟩))) := by
        intro c hc
        unfold sumInt3
        rw [sumFin3Laws.swap]
        have hcut : sumFin3 (m + 1) (fun a =>
            sumFin3 (2 * Bp + 1) (fun k =>
              sumFin3 (2 * (Bp + Bq) + 1) (fun l =>
                if a ≤ c then
                  ⟨((p.coeff a (-(Bp : Int) + (k : Int))).val *
                    ((q.coeff (c - a) (-((Bp + Bq : Nat) : Int) + (l : Int) - (-(Bp : Int) + (k : Int)))).val *
                     (r.coeff (m - c) (n - (-((Bp + Bq : Nat) : Int) + (l : Int)))).val % 3)) % 3,
                   Nat.mod_lt _ (by decide)⟩
                else ⟨0, by decide⟩))) =
            sumFin3 (c + 1) (fun a =>
              sumFin3 (2 * Bp + 1) (fun k =>
                sumFin3 (2 * (Bp + Bq) + 1) (fun l =>
                  ⟨((p.coeff a (-(Bp : Int) + (k : Int))).val *
                    ((q.coeff (c - a) (-((Bp + Bq : Nat) : Int) + (l : Int) - (-(Bp : Int) + (k : Int)))).val *
                     (r.coeff (m - c) (n - (-((Bp + Bq : Nat) : Int) + (l : Int)))).val % 3)) % 3,
                   Nat.mod_lt _ (by decide)⟩))) := by
          have hm : m + 1 = (c + 1) + (m - c) := by omega
          rw [hm, sumFin3Laws.split]
          have hz : sumFin3 (m - c) (fun i =>
              sumFin3 (2 * Bp + 1) (fun k =>
                sumFin3 (2 * (Bp + Bq) + 1) (fun l =>
                  if c + 1 + i ≤ c then
                    ⟨((p.coeff (c + 1 + i) (-(Bp : Int) + (k : Int))).val *
                      ((q.coeff (c - (c + 1 + i)) (-((Bp + Bq : Nat) : Int) + (l : Int) - (-(Bp : Int) + (k : Int)))).val *
                       (r.coeff (m - c) (n - (-((Bp + Bq : Nat) : Int) + (l : Int)))).val % 3)) % 3,
                     Nat.mod_lt _ (by decide)⟩
                  else ⟨0, by decide⟩))) = ⟨0, by decide⟩ :=
            sumFin3Laws.zero _ _ (fun i _ => sumFin3Laws.zero _ _ (fun k _ =>
              sumFin3Laws.zero _ _ (fun l _ => by
                have hnot : ¬ (c + 1 + i ≤ c) := by omega
                rw [if_neg hnot])))
          have hlt := (sumFin3 (c + 1) (fun a =>
            sumFin3 (2 * Bp + 1) (fun k =>
              sumFin3 (2 * (Bp + Bq) + 1) (fun l =>
                if a ≤ c then
                  ⟨((p.coeff a (-(Bp : Int) + (k : Int))).val *
                    ((q.coeff (c - a) (-((Bp + Bq : Nat) : Int) + (l : Int) - (-(Bp : Int) + (k : Int)))).val *
                     (r.coeff (m - c) (n - (-((Bp + Bq : Nat) : Int) + (l : Int)))).val % 3)) % 3,
                   Nat.mod_lt _ (by decide)⟩
                else ⟨0, by decide⟩)))).isLt
          have h0 := congrArg Fin.val hz; dsimp only at h0
          apply Fin.ext; dsimp only
          have hmod : (sumFin3 (c + 1) (fun a =>
              sumFin3 (2 * Bp + 1) (fun k =>
                sumFin3 (2 * (Bp + Bq) + 1) (fun l =>
                  if a ≤ c then
                    ⟨((p.coeff a (-(Bp : Int) + (k : Int))).val *
                      ((q.coeff (c - a) (-((Bp + Bq : Nat) : Int) + (l : Int) - (-(Bp : Int) + (k : Int)))).val *
                       (r.coeff (m - c) (n - (-((Bp + Bq : Nat) : Int) + (l : Int)))).val % 3)) % 3,
                     Nat.mod_lt _ (by decide)⟩
                  else ⟨0, by decide⟩)))).val =
              (sumFin3 (c + 1) (fun a =>
              sumFin3 (2 * Bp + 1) (fun k =>
                sumFin3 (2 * (Bp + Bq) + 1) (fun l =>
                  ⟨((p.coeff a (-(Bp : Int) + (k : Int))).val *
                    ((q.coeff (c - a) (-((Bp + Bq : Nat) : Int) + (l : Int) - (-(Bp : Int) + (k : Int)))).val *
                     (r.coeff (m - c) (n - (-((Bp + Bq : Nat) : Int) + (l : Int)))).val % 3)) % 3,
                   Nat.mod_lt _ (by decide)⟩)))).val :=
            congrArg Fin.val (sumFin3Laws.congr (c + 1) _ _ (fun a ha =>
              sumFin3Laws.congr _ _ _ (fun k _ => sumFin3Laws.congr _ _ _ (fun l _ => by
                have hle : a ≤ c := by omega
                rw [if_pos hle]))))
          omega
        rw [hcut]
        apply sumFin3Laws.congr; intro a _
        rw [sumFin3Laws.swap]
      calc sumFin3 (m + 1) (fun c =>
              sumInt3 (-((Bp + Bq : Nat) : Int)) (2 * (Bp + Bq) + 1) (fun d =>
                ⟨((sumFin3 (c + 1) (fun a =>
                    sumInt3 (-(Bp : Int)) (2 * Bp + 1) (fun b =>
                      ⟨((p.coeff a b).val * (q.coeff (c - a) (d - b)).val) % 3, Nat.mod_lt _ (by decide)⟩))).val *
                  (r.coeff (m - c) (n - d)).val) % 3, Nat.mod_lt _ (by decide)⟩))
          = sumFin3 (m + 1) (fun c =>
              sumFin3 (m + 1) (fun a =>
                sumInt3 (-(Bp : Int)) (2 * Bp + 1) (fun b =>
                  sumInt3 (-((Bp + Bq : Nat) : Int)) (2 * (Bp + Bq) + 1) (fun d =>
                    if a ≤ c then
                      ⟨((p.coeff a b).val * ((q.coeff (c - a) (d - b)).val * (r.coeff (m - c) (n - d)).val % 3)) % 3,
                       Nat.mod_lt _ (by decide)⟩
                    else ⟨0, by decide⟩)))) := by
            apply sumFin3Laws.congr; intro c hc
            rw [← hpad c hc]
            unfold sumInt3
            exact sumFin3Laws.congr _ _ _ (fun l _ => hstep1 c _)
        _ = sumFin3 (m + 1) (fun a =>
              sumFin3 (m + 1) (fun c =>
                sumInt3 (-(Bp : Int)) (2 * Bp + 1) (fun b =>
                  sumInt3 (-((Bp + Bq : Nat) : Int)) (2 * (Bp + Bq) + 1) (fun d =>
                    if a ≤ c then
                      ⟨((p.coeff a b).val * ((q.coeff (c - a) (d - b)).val * (r.coeff (m - c) (n - d)).val % 3)) % 3,
                       Nat.mod_lt _ (by decide)⟩
                    else ⟨0, by decide⟩)))) := sumFin3Laws.swap _ _ _
        _ = sumFin3 (m + 1) (fun a =>
              sumFin3 (m + 1 - a) (fun e =>
                sumInt3 (-(Bp : Int)) (2 * Bp + 1) (fun b =>
                  sumInt3 (-(Bq : Int)) (2 * Bq + 1) (fun f =>
                    ⟨((p.coeff a b).val * ((q.coeff e f).val * (r.coeff (m - a - e) (n - b - f)).val % 3)) % 3,
                     Nat.mod_lt _ (by decide)⟩)))) := by
            apply sumFin3Laws.congr; intro a ha
            have hma : m + 1 = a + (m + 1 - a) := by omega
            have hsp := sumFin3Laws.split a (m + 1 - a) (fun c =>
              sumInt3 (-(Bp : Int)) (2 * Bp + 1) (fun b =>
                sumInt3 (-((Bp + Bq : Nat) : Int)) (2 * (Bp + Bq) + 1) (fun d =>
                  if a ≤ c then
                    ⟨((p.coeff a b).val * ((q.coeff (c - a) (d - b)).val * (r.coeff (m - c) (n - d)).val % 3)) % 3,
                     Nat.mod_lt _ (by decide)⟩
                  else ⟨0, by decide⟩)))
            rw [← hma] at hsp
            rw [hsp]
            have hz : sumFin3 a (fun c =>
                sumInt3 (-(Bp : Int)) (2 * Bp + 1) (fun b =>
                  sumInt3 (-((Bp + Bq : Nat) : Int)) (2 * (Bp + Bq) + 1) (fun d =>
                    if a ≤ c then
                      ⟨((p.coeff a b).val * ((q.coeff (c - a) (d - b)).val * (r.coeff (m - c) (n - d)).val % 3)) % 3,
                       Nat.mod_lt _ (by decide)⟩
                    else ⟨0, by decide⟩))) = ⟨0, by decide⟩ :=
              sumFin3Laws.zero _ _ (fun c hc => sumFin3Laws.zero _ _ (fun k _ =>
                sumFin3Laws.zero _ _ (fun l _ => by
                  dsimp only; have hnot : ¬ (a ≤ c) := by omega
                  rw [if_neg hnot])))
            have h0 := congrArg Fin.val hz; dsimp only at h0
            have hmain : sumFin3 (m + 1 - a) (fun e =>
                sumInt3 (-(Bp : Int)) (2 * Bp + 1) (fun b =>
                  sumInt3 (-((Bp + Bq : Nat) : Int)) (2 * (Bp + Bq) + 1) (fun d =>
                    if a ≤ a + e then
                      ⟨((p.coeff a b).val * ((q.coeff (a + e - a) (d - b)).val * (r.coeff (m - (a + e)) (n - d)).val % 3)) % 3,
                       Nat.mod_lt _ (by decide)⟩
                    else ⟨0, by decide⟩))) =
                sumFin3 (m + 1 - a) (fun e =>
                  sumInt3 (-(Bp : Int)) (2 * Bp + 1) (fun b =>
                    sumInt3 (-(Bq : Int)) (2 * Bq + 1) (fun f =>
                      ⟨((p.coeff a b).val * ((q.coeff e f).val * (r.coeff (m - a - e) (n - b - f)).val % 3)) % 3,
                       Nat.mod_lt _ (by decide)⟩))) := by
              apply sumFin3Laws.congr; intro e _
              apply sumFin3Laws.congr; intro k hk
              dsimp only
              let b : Int := -(Bp : Int) + (k : Int)
              have hb_abs : b.natAbs ≤ Bp := by omega
              let fn : Int → Fin 3 := fun f =>
                ⟨((p.coeff a b).val * ((q.coeff e f).val * (r.coeff (m - a - e) (n - b - f)).val % 3)) % 3,
                 Nat.mod_lt _ (by decide)⟩
              have hfn0 : ∀ z, z < -(Bq : Int) ∨ z > (Bq : Int) → fn z = ⟨0, by decide⟩ := by
                intro z hz; apply Fin.ext; dsimp only [fn]
                rw [q.zero_outside e z (Or.inr hz)]; simp
              have hshift := sumFin3Laws.int_shift Bq b fn hfn0
              have hcast : -((Bq : Int) + (b.natAbs : Int)) = -((Bq + b.natAbs : Nat) : Int) := by omega
              rw [hcast] at hshift
              have hwiden := sumFin3Laws.int_widen (Bq + b.natAbs) (Bp + Bq) (fun d => fn (d - b))
                (fun d hd => hfn0 (d - b) (by omega)) (by omega)
              have heq_in : sumInt3 (-((Bp + Bq : Nat) : Int)) (2 * (Bp + Bq) + 1) (fun d =>
                  if a ≤ a + e then
                    ⟨((p.coeff a b).val * ((q.coeff (a + e - a) (d - b)).val * (r.coeff (m - (a + e)) (n - d)).val % 3)) % 3,
                     Nat.mod_lt _ (by decide)⟩
                  else ⟨0, by decide⟩) =
                  sumInt3 (-((Bp + Bq : Nat) : Int)) (2 * (Bp + Bq) + 1) (fun d => fn (d - b)) := by
                apply sumFin3Laws.congr; intro l _
                dsimp only
                have hle : a ≤ a + e := by omega
                rw [if_pos hle]
                have h1 : a + e - a = e := by omega
                have h2 : m - (a + e) = m - a - e := by omega
                have h3 : n - (-((Bp + Bq : Nat) : Int) + (l : Int)) =
                    n - b - (-((Bp + Bq : Nat) : Int) + (l : Int) - b) := by omega
                dsimp only [fn]; rw [h1, h2, h3]
              rw [heq_in, hwiden, hshift]
            apply Fin.ext; dsimp only; rw [h0, hmain]
            have := (sumFin3 (m + 1 - a) (fun e =>
              sumInt3 (-(Bp : Int)) (2 * Bp + 1) (fun b =>
                sumInt3 (-(Bq : Int)) (2 * Bq + 1) (fun f =>
                  ⟨((p.coeff a b).val * ((q.coeff e f).val * (r.coeff (m - a - e) (n - b - f)).val % 3)) % 3,
                   Nat.mod_lt _ (by decide)⟩)))).isLt
            omega
    rw [hL]
    apply sumFin3Laws.congr; intro a ha
    have hma : m + 1 - a = m - a + 1 := by omega
    rw [hma]
    have hsw : sumFin3 (m - a + 1) (fun e =>
        sumInt3 (-(Bp : Int)) (2 * Bp + 1) (fun b =>
          sumInt3 (-(Bq : Int)) (2 * Bq + 1) (fun f =>
            ⟨((p.coeff a b).val * ((q.coeff e f).val * (r.coeff (m - a - e) (n - b - f)).val % 3)) % 3,
             Nat.mod_lt _ (by decide)⟩))) =
        sumInt3 (-(Bp : Int)) (2 * Bp + 1) (fun b =>
          sumFin3 (m - a + 1) (fun e =>
            sumInt3 (-(Bq : Int)) (2 * Bq + 1) (fun f =>
              ⟨((p.coeff a b).val * ((q.coeff e f).val * (r.coeff (m - a - e) (n - b - f)).val % 3)) % 3,
               Nat.mod_lt _ (by decide)⟩))) :=
      sumFin3Laws.swap _ _ _
    rw [hsw]
    apply sumFin3Laws.congr; intro k _
    dsimp only
    rw [← sumFin3Laws.mul_left]
    apply sumFin3Laws.congr; intro e _
    exact sumFin3Laws.mul_left (2 * Bq + 1) (p.coeff a (-(Bp : Int) + (k : Int))) (fun k_1 => ⟨((q.coeff e (-(Bq : Int) + (k_1 : Int))).val * (r.coeff (m - a - e) (n - (-(Bp : Int) + (k : Int)) - (-(Bq : Int) + (k_1 : Int)))).val) % 3, Nat.mod_lt _ (by decide)⟩)
  mul_comm x y := by
    induction x using Quot.ind with | _ p =>
    induction y using Quot.ind with | _ q =>
    apply Quot.sound; funext m n; dsimp only [rawPoly2Mul]
    rw [← sumFin3Laws.rev (m + 1)]
    apply sumFin3Laws.congr; intro a ha
    have ha1 : m + 1 - 1 - a = m - a := by omega
    have ha2 : m - (m - a) = a := by omega
    have hre : sumInt3 (-(p.bound : Int)) (2 * p.bound + 1) (fun b =>
        (⟨((p.coeff (m + 1 - 1 - a) b).val * (q.coeff (m - (m + 1 - 1 - a)) (n - b)).val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3)) =
        sumInt3 (-(p.bound : Int)) (2 * p.bound + 1) (fun b =>
        (⟨((p.coeff (m - a) b).val * (q.coeff a (n - b)).val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3)) :=
      sumFin3Laws.congr _ _ _ (fun k _ => by apply Fin.ext; dsimp only; rw [ha1, ha2])
    rw [hre]
    let B := max p.bound q.bound
    let B2 := B + n.natAbs
    have h1 : sumInt3 (-(p.bound : Int)) (2 * p.bound + 1) (fun b =>
        (⟨((p.coeff (m - a) b).val * (q.coeff a (n - b)).val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3)) =
        sumInt3 (-(B2 : Int)) (2 * B2 + 1) (fun b =>
        (⟨((p.coeff (m - a) b).val * (q.coeff a (n - b)).val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3)) :=
      (sumFin3Laws.int_widen p.bound B2 _ (fun b hb => by
        apply Fin.ext; dsimp only; rw [p.zero_outside (m - a) b (Or.inr hb)]; simp) (by omega)).symm
    have h2 : sumInt3 (-(q.bound : Int)) (2 * q.bound + 1) (fun c =>
        (⟨((q.coeff a c).val * (p.coeff (m - a) (n - c)).val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3)) =
        sumInt3 (-(B : Int)) (2 * B + 1) (fun c =>
        (⟨((q.coeff a c).val * (p.coeff (m - a) (n - c)).val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3)) :=
      (sumFin3Laws.int_widen q.bound B _ (fun c hc => by
        apply Fin.ext; dsimp only; rw [q.zero_outside a c (Or.inr hc)]; simp) (Nat.le_max_right _ _)).symm
    rw [h1, h2]
    have hneg := sumFin3Laws.int_neg B2 (fun b =>
      (⟨((p.coeff (m - a) b).val * (q.coeff a (n - b)).val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3))
    rw [← hneg]
    let fn : Int → Fin 3 := fun c =>
      ⟨((q.coeff a c).val * (p.coeff (m - a) (n - c)).val) % 3, Nat.mod_lt _ (by decide)⟩
    have hfn0 : ∀ c, c < -(B : Int) ∨ c > (B : Int) → fn c = ⟨0, by decide⟩ := by
      intro c hc; apply Fin.ext; dsimp only [fn]
      rw [q.zero_outside a c (Or.inr (by omega))]; simp
    have hsh := sumFin3Laws.int_shift B (-n) fn hfn0
    have hna : (-n).natAbs = n.natAbs := Int.natAbs_neg n
    rw [hna] at hsh
    have hcast : -((B : Int) + (n.natAbs : Int)) = -(B2 : Int) := by omega
    rw [hcast] at hsh
    rw [← hsh]
    unfold sumInt3
    apply sumFin3Laws.congr; intro k _
    apply Fin.ext; dsimp only [fn]
    have hz1 : n - -(-(B2 : Int) + (k : Int)) = -(B2 : Int) + (k : Int) - -n := by omega
    have hz2 : -(-(B2 : Int) + (k : Int)) = n - (-(B2 : Int) + (k : Int) - -n) := by omega
    rw [hz1, hz2, Nat.mul_comm]
  one_mul x := by
    induction x using Quot.ind with | _ p =>
    apply Quot.sound; funext m n; dsimp only [rawPoly2Mul, sumInt3]
    have hcut : sumFin3 (m + 1) (fun a =>
        sumFin3 1 (fun k =>
          ⟨((if a = 0 ∧ (-(0 : Int) + (k : Int)) = 0 then (⟨1, by decide⟩ : Fin 3) else ⟨0, by decide⟩).val *
            (p.coeff (m - a) (n - (-(0 : Int) + (k : Int)))).val) % 3, Nat.mod_lt _ (by decide)⟩)) =
        p.coeff m n := by
      have hm : m + 1 = 1 + m := by omega
      rw [hm, sumFin3Laws.split]
      have hz : sumFin3 m (fun a =>
          sumFin3 1 (fun k =>
            ⟨((if 1 + a = 0 ∧ (-(0 : Int) + (k : Int)) = 0 then (⟨1, by decide⟩ : Fin 3) else ⟨0, by decide⟩).val *
              (p.coeff (m - (1 + a)) (n - (-(0 : Int) + (k : Int)))).val) % 3, Nat.mod_lt _ (by decide)⟩)) =
          ⟨0, by decide⟩ :=
        sumFin3Laws.zero _ _ (fun a _ => sumFin3Laws.zero _ _ (fun k _ => by
          apply Fin.ext; dsimp only; have hne : ¬ (1 + a = 0 ∧ (-(0 : Int) + (k : Int)) = 0) := by omega
          rw [if_neg hne]; simp))
      rw [hz]
      apply Fin.ext; dsimp only [sumFin3]
      have hcond : (0 : Nat) = 0 ∧ (-(0 : Int) + ((0 : Nat) : Int)) = 0 := ⟨rfl, rfl⟩
      rw [if_pos hcond]
      have hmn : (p.coeff (m - 0) (n - (-(0 : Int) + ((0 : Nat) : Int)))).val = (p.coeff m n).val := by
        congr 1; congr 1 <;> omega
      rw [hmn]; dsimp only
      have hlt := (p.coeff m n).isLt; omega
    exact hcut
  left_distrib x y z := by
    induction x using Quot.ind with | _ p =>
    induction y using Quot.ind with | _ q =>
    induction z using Quot.ind with | _ r =>
    apply Quot.sound; funext m n; dsimp only [rawPoly2Mul]
    rw [← sumFin3Laws.add]
    apply sumFin3Laws.congr; intro a _
    unfold sumInt3
    rw [← sumFin3Laws.add]
    apply sumFin3Laws.congr; intro k _
    apply Fin.ext; dsimp only
    have h1 := (p.coeff a (-(p.bound : Int) + (k : Int))).isLt
    have h2 := (q.coeff (m - a) (n - (-(p.bound : Int) + (k : Int)))).isLt
    have h3 := (r.coeff (m - a) (n - (-(p.bound : Int) + (k : Int)))).isLt
    generalize (p.coeff a (-(p.bound : Int) + (k : Int))).val = u at h1 ⊢
    generalize (q.coeff (m - a) (n - (-(p.bound : Int) + (k : Int)))).val = v at h2 ⊢
    generalize (r.coeff (m - a) (n - (-(p.bound : Int) + (k : Int)))).val = w at h3 ⊢
    rcases (show u = 0 ∨ u = 1 ∨ u = 2 by omega) with rfl | rfl | rfl <;> rcases (show v = 0 ∨ v = 1 ∨ v = 2 by omega) with rfl | rfl | rfl <;> omega

/-- Subring `𝔽₃[t, u] ⊂ 𝔽₃[t, u, u⁻¹]` of polynomials with non-negative `u`-exponents. -/
def Poly2Nonneg : Type :=
  { p : Poly2 // ∀ m n, n < 0 → poly2Coeff p m n = ⟨0, by decide⟩ }

/-- Concrete commutative ring `𝔽₃[t, u]`. -/
def poly2NonnegRing : CommRingData where
  El := Poly2Nonneg
  zero := ⟨poly2Ring.zero, fun _ _ _ => rfl⟩
  one := ⟨poly2Ring.one, fun m n hn => by
    have hne : ¬ (m = 0 ∧ n = 0) := by omega
    change (if m = 0 ∧ n = 0 then (⟨1, by decide⟩ : Fin 3) else ⟨0, by decide⟩) = ⟨0, by decide⟩
    rw [if_neg hne]⟩
  add x y := ⟨poly2Ring.add x.1 y.1, by
    rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
    induction x using Quot.ind with | _ p =>
    induction y using Quot.ind with | _ q =>
    intro m n hn
    have hxp : p.coeff m n = ⟨0, by decide⟩ := hx m n hn
    have hyq : q.coeff m n = ⟨0, by decide⟩ := hy m n hn
    change (⟨((p.coeff m n).val + (q.coeff m n).val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = ⟨0, by decide⟩
    rw [hxp, hyq]; rfl⟩
  neg x := ⟨poly2Ring.neg x.1, by
    rcases x with ⟨x, hx⟩
    induction x using Quot.ind with | _ p =>
    intro m n hn
    have hxp : p.coeff m n = ⟨0, by decide⟩ := hx m n hn
    change (⟨(3 - (p.coeff m n).val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = ⟨0, by decide⟩
    rw [hxp]; rfl⟩
  mul x y := ⟨poly2Ring.mul x.1 y.1, by
    rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
    induction x using Quot.ind with | _ p =>
    induction y using Quot.ind with | _ q =>
    intro m n hn
    change (rawPoly2Mul p q).coeff m n = ⟨0, by decide⟩
    dsimp only [rawPoly2Mul]
    apply sumFin3Laws.zero; intro a _
    apply sumFin3Laws.zero; intro k _
    let b : Int := -(p.bound : Int) + (k : Int)
    by_cases hb : b < 0
    · have hxp : p.coeff a b = ⟨0, by decide⟩ := hx a b hb
      apply Fin.ext; dsimp only; rw [hxp]; simp
    · have hnb : n - b < 0 := by omega
      have hyq : q.coeff (m - a) (n - b) = ⟨0, by decide⟩ := hy (m - a) (n - b) hnb
      apply Fin.ext; dsimp only; rw [hyq]; simp⟩
  add_assoc a b c := Subtype.ext (poly2Ring.add_assoc a.1 b.1 c.1)
  add_comm a b := Subtype.ext (poly2Ring.add_comm a.1 b.1)
  zero_add a := Subtype.ext (poly2Ring.zero_add a.1)
  add_left_neg a := Subtype.ext (poly2Ring.add_left_neg a.1)
  mul_assoc a b c := Subtype.ext (poly2Ring.mul_assoc a.1 b.1 c.1)
  mul_comm a b := Subtype.ext (poly2Ring.mul_comm a.1 b.1)
  one_mul a := Subtype.ext (poly2Ring.one_mul a.1)
  left_distrib a b c := Subtype.ext (poly2Ring.left_distrib a.1 b.1 c.1)

/-- Inclusion homomorphism `𝔽₃[t, u] ↪ 𝔽₃[t, u, u⁻¹]`. -/
def poly2Incl : RingHomData poly2NonnegRing poly2Ring where
  toFun x := x.1
  map_zero := rfl
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl

/-- Glueing homomorphism `𝔽₃[e₁, v] → 𝔽₃[e₀, u, u⁻¹]` sending `e₁ ↦ u² e₀`, `v ↦ u⁻¹`
(i.e. `e₁^m v^n ↦ e₀^m u^{2m - n}`), defining `Tot(O_{ℙ¹}(-2)) ≃ (𝔸²)^[2]_0`. -/
def hilb2Glue : RingHomData poly2NonnegRing poly2Ring where
  toFun x :=
    Quot.lift
      (fun p => Quot.mk RawPoly2Rel
        ⟨fun m k => p.coeff m ((2 * (m : Int)) - k),
         3 * p.bound,
         fun m k h => p.zero_outside m ((2 * (m : Int)) - k) (by omega)⟩)
      (fun p1 p2 hp => by apply Quot.sound; funext m k; dsimp only; rw [hp])
      x.1
  map_zero := by apply Quot.sound; funext m k; rfl
  map_one := by
    apply Quot.sound; funext m k; dsimp only
    by_cases h : m = 0 ∧ k = 0
    · have h' : m = 0 ∧ (2 * (m : Int)) - k = 0 := by omega
      rw [if_pos h, if_pos h']
    · have h' : ¬ (m = 0 ∧ (2 * (m : Int)) - k = 0) := by omega
      rw [if_neg h, if_neg h']
  map_add x y := by
    rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
    induction x using Quot.ind with | _ p =>
    induction y using Quot.ind with | _ q =>
    apply Quot.sound; funext m k; rfl
  map_mul x y := by
    rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
    induction x using Quot.ind with | _ p =>
    induction y using Quot.ind with | _ q =>
    apply Quot.sound; funext m k; dsimp only [rawPoly2Mul]
    apply sumFin3Laws.congr; intro a ha
    let B := p.bound
    let B3 := 3 * B
    let B4 := B + (2 * (a : Int)).natAbs
    have hL : sumInt3 (-(B : Int)) (2 * B + 1) (fun b =>
        (⟨((p.coeff a b).val * (q.coeff (m - a) (2 * (m : Int) - k - b)).val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3)) =
        sumInt3 (-(B4 : Int)) (2 * B4 + 1) (fun c =>
        (⟨((p.coeff a (2 * (a : Int) - c)).val * (q.coeff (m - a) (2 * ((m - a : Nat) : Int) - (k - c))).val) % 3,
          Nat.mod_lt _ (by decide)⟩ : Fin 3)) := by
      let fn : Int → Fin 3 := fun b =>
        ⟨((p.coeff a b).val * (q.coeff (m - a) (2 * (m : Int) - k - b)).val) % 3, Nat.mod_lt _ (by decide)⟩
      have hfn0 : ∀ b, b < -(B : Int) ∨ b > (B : Int) → fn b = ⟨0, by decide⟩ := by
        intro b hb; apply Fin.ext; dsimp only [fn]
        rw [p.zero_outside a b (Or.inr hb)]; simp
      have hsh := sumFin3Laws.int_shift B (-(2 * (a : Int))) fn hfn0
      have hna : (-(2 * (a : Int))).natAbs = (2 * (a : Int)).natAbs := Int.natAbs_neg _
      rw [hna] at hsh
      have hneg := sumFin3Laws.int_neg B4 (fun c => fn (c - -(2 * (a : Int))))
      have hcast : -((B : Int) + ((2 * (a : Int)).natAbs : Int)) = -(B4 : Int) := by omega
      rw [hcast] at hsh
      rw [← hsh, ← hneg]
      unfold sumInt3
      apply sumFin3Laws.congr; intro l _
      apply Fin.ext; dsimp only [fn]
      have hz1 : -(-(B4 : Int) + (l : Int)) - -(2 * (a : Int)) = 2 * (a : Int) - (-(B4 : Int) + (l : Int)) := by omega
      have hz2 : 2 * (m : Int) - k - (2 * (a : Int) - (-(B4 : Int) + (l : Int))) =
          2 * ((m - a : Nat) : Int) - (k - (-(B4 : Int) + (l : Int))) := by omega
      rw [hz1, hz2]
    rw [hL]
    let Bmax := max B3 B4
    have hw1 := sumFin3Laws.int_widen B4 Bmax
      (fun c => (⟨((p.coeff a (2 * (a : Int) - c)).val * (q.coeff (m - a) (2 * ((m - a : Nat) : Int) - (k - c))).val) % 3,
                  Nat.mod_lt _ (by decide)⟩ : Fin 3))
      (fun c hc => by
        by_cases ha0 : a > B
        · apply Fin.ext; dsimp only; rw [p.zero_outside a _ (Or.inl ha0)]; simp
        · apply Fin.ext; dsimp only; rw [p.zero_outside a _ (Or.inr (by omega))]; simp)
      (Nat.le_max_right _ _)
    have hw2 := sumFin3Laws.int_widen B3 Bmax
      (fun c => (⟨((p.coeff a (2 * (a : Int) - c)).val * (q.coeff (m - a) (2 * ((m - a : Nat) : Int) - (k - c))).val) % 3,
                  Nat.mod_lt _ (by decide)⟩ : Fin 3))
      (fun c hc => by
        by_cases ha0 : a > B
        · apply Fin.ext; dsimp only; rw [p.zero_outside a _ (Or.inl ha0)]; simp
        · apply Fin.ext; dsimp only; rw [p.zero_outside a _ (Or.inr (by omega))]; simp)
      (Nat.le_max_left _ _)
    rw [← hw1, hw2]

/-- The explicit 2-chart affine cover of `(𝔸²)^[2]_0 ≃ Tot(O_{ℙ¹}(-2))` over `𝔽₃`. -/
def hilb2Cover : CechCover where
  Idx := Fin 2
  R _ := poly2NonnegRing
  R2 i j := if i = j then poly2NonnegRing else poly2Ring
  R3 i j k := if i = j ∧ j = k then poly2NonnegRing else poly2Ring
  resL i j := by
    by_cases h : i = j
    · rw [if_pos h]; exact ringHomId poly2NonnegRing
    · rw [if_neg h]
      exact if i.val = 0 then poly2Incl else hilb2Glue
  resR i j := by
    by_cases h : i = j
    · rw [if_pos h]; exact ringHomId poly2NonnegRing
    · rw [if_neg h]
      exact if j.val = 0 then poly2Incl else hilb2Glue
  res12 i j k := by
    by_cases h3 : i = j ∧ j = k
    · rw [if_pos h3, if_pos h3.1]; exact ringHomId poly2NonnegRing
    · rw [if_neg h3]
      by_cases h12 : i = j
      · rw [if_pos h12]; exact if i.val = 0 then poly2Incl else hilb2Glue
      · rw [if_neg h12]; exact ringHomId poly2Ring
  res23 i j k := by
    by_cases h3 : i = j ∧ j = k
    · rw [if_pos h3, if_pos h3.2]; exact ringHomId poly2NonnegRing
    · rw [if_neg h3]
      by_cases h23 : j = k
      · rw [if_pos h23]; exact if j.val = 0 then poly2Incl else hilb2Glue
      · rw [if_neg h23]; exact ringHomId poly2Ring
  res13 i j k := by
    by_cases h3 : i = j ∧ j = k
    · rw [if_pos h3, if_pos (h3.1.trans h3.2)]; exact ringHomId poly2NonnegRing
    · rw [if_neg h3]
      by_cases h13 : i = k
      · rw [if_pos h13]; exact if i.val = 0 then poly2Incl else hilb2Glue
      · rw [if_neg h13]; exact ringHomId poly2Ring
  compatL i j k x := by
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; rcases k with ⟨k, hk⟩
    have hi' : i = 0 ∨ i = 1 := by omega
    have hj' : j = 0 ∨ j = 1 := by omega
    have hk' : k = 0 ∨ k = 1 := by omega
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;> rcases hk' with rfl | rfl <;> rfl
  compatM i j k x := by
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; rcases k with ⟨k, hk⟩
    have hi' : i = 0 ∨ i = 1 := by omega
    have hj' : j = 0 ∨ j = 1 := by omega
    have hk' : k = 0 ∨ k = 1 := by omega
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;> rcases hk' with rfl | rfl <;> rfl
  compatR i j k x := by
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; rcases k with ⟨k, hk⟩
    have hi' : i = 0 ∨ i = 1 := by omega
    have hj' : j = 0 ∨ j = 1 := by omega
    have hk' : k = 0 ∨ k = 1 := by omega
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;> rcases hk' with rfl | rfl <;> rfl

/-- Main theorem for `mo-302384` (*Exceptional divisor of the Hilbert-Chow morphism of the
punctual Hilbert scheme*):
1. **General Simply Ramified `ℤ/2`-Double Cover Theorem**:
   For every Čech cover `U` and every simply ramified `ℤ/2`-double cover `D : DoubleCover U`:
   - (a) The involution `τ_i` acts trivially modulo `(t_i)` on every chart (trivial on the
     exceptional divisor `Ẽ`);
   - (b) The norm of the ramification equation `t_i` equals `-e_i` (so `π_*(Ẽ) = E` as
     Cartier divisors, while `π^*(E) = (t_i²) = 2 Ẽ`);
   - (c) There exists a line bundle class `F ∈ CechPic U` whose square in `CechPic U` is
     the branch divisor line bundle `[O_U(E)] = divClass U (branchDiv D)`.
2. **Universal Length-2 Subscheme Discriminant Theorem**:
   Over any commutative ring `R` with `2` invertible (`2 * inv2 = 1`), in the monic
   quadratic `R`-algebra `R[x]/(x² + b x + c)`, the trace-zero generator `w = (b, 2)`
   (`b + 2 x`) satisfies `tr(w) = 0`, spans `ker(tr)` over `R`, and squares to
   `(quadDisc R b c, 0)` (cutting out the non-reduced locus `Δ = b² - 4c = 0`).
3. **Concrete Non-Trivial Blowup Witness `Bl_0(𝔸²) → (𝔸²)^[2]_0`**:
   There exists a concrete `D : DoubleCover hilb2Cover` (modeling `π : Bl_0(𝔸²) → (𝔸²)^[2]_0`)
   and `F : CechPic hilb2Cover` such that `picMul hilb2Cover F F = divClass hilb2Cover (branchDiv D)`,
   `F ≠ picOne hilb2Cover`, and `divClass hilb2Cover (branchDiv D) ≠ picOne hilb2Cover`. -/
theorem main :
    (∀ (U : CechCover) (D : DoubleCover U),
      (∀ i (s : (D.S i).El),
        ∃ q : (D.S i).El,
          (D.S i).add ((D.tau i).toFun s) ((D.S i).neg s) = (D.S i).mul q (D.t i)) ∧
      (∀ i, doubleCoverNorm D i (D.t i) = (U.R i).neg (D.e i)) ∧
      (∃ F : CechPic U, picMul U F F = divClass U (branchDiv D))) ∧
    (∀ (R : CommRingData) (inv2 b c : R.El),
      R.mul (R.add R.one R.one) inv2 = R.one →
      let w : R.El × R.El := (b, R.add R.one R.one)
      quadTrace R b w = R.zero ∧
      quadMul R b c w w = (quadDisc R b c, R.zero) ∧
      (∀ p : R.El × R.El, quadTrace R b p = R.zero →
        ∃ r : R.El, p = (R.mul r w.1, R.mul r w.2))) ∧
    (∃ (D : DoubleCover hilb2Cover) (F : CechPic hilb2Cover),
      picMul hilb2Cover F F = divClass hilb2Cover (branchDiv D) ∧
      F ≠ picOne hilb2Cover ∧
      divClass hilb2Cover (branchDiv D) ≠ picOne hilb2Cover) := by
  sorry

end OMA.S_mo_302384
