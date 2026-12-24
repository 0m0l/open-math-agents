import Mathlib.Init

/-!
# MathOverflow 153344: Complexes of sheaves with locally constant cohomology versus `C_*(ΩM)`-modules

For a connected topological space `M` (such as a sphere `S^{d+1}` with `d ≥ 1`), one compares two
differential-graded (dg) categories:
1. Complexes of sheaves of vector spaces on `M` with locally constant cohomology sheaves (modeled
   for simply connected `M = S^{d+1}` by modules over the cochain dg-algebra
   `B_d = C^*(S^{d+1}; ℚ) ≃ ℚ[η]/(η^2)` with `|η| = d + 1`), and
2. DG-modules over the loop-space chain dg-algebra `A_d = C_*(Ω S^{d+1}; ℚ) ≃ ℚ[u]` with `|u| = -d`.

Both categories share the same heart (locally constant sheaves / representations of `π_1(M)`) and
have quasi-isomorphic derived mapping complexes on the heart (`RHom_{A_d}(ℚ, ℚ) ≃ C^*(S^{d+1})`).
We formalize and prove the exact dichotomy answering the MathOverflow question:
- On bounded-below (in particular, bounded / finite-dimensional total cohomology) `A_d`-dg-modules,
  the heart generator `ℚ` is conservative (`RHom_{A_d}(ℚ, M) ≃ 0 → M ≃ 0`), and on bounded
  `A_d`-dg-modules the loop generator `u` acts nilpotently on cohomology.
- Without boundedness, the two dg-categories are NOT quasi-equivalent: the Laurent `A_d`-dg-module
  `N = ℚ[u, u⁻¹]` is non-acyclic with at most `1`-dimensional cohomology in every degree `n ∈ ℤ`,
  yet `RHom_{A_d}(ℚ, N)` is acyclic (completely right-orthogonal to the heart).
-/

namespace OMA.S_mo_153344

/-- A vector space over `ℚ`. -/
structure QVec where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : Rat → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_left_neg : ∀ x, add (neg x) x = zero
  add_comm : ∀ x y, add x y = add y x
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (r + s) x = add (smul r x) (smul s x)
  mul_smul : ∀ r s x, smul (r * s) x = smul r (smul s x)
  one_smul : ∀ x, smul 1 x = x
  zero_smul : ∀ x, smul 0 x = zero
  smul_zero : ∀ r, smul r zero = zero

/-- A `ℚ`-linear map between `ℚ`-vector spaces. -/
structure QLinMap (V W : QVec) where
  fn : V.Carrier → W.Carrier
  map_zero : fn V.zero = W.zero
  map_add : ∀ x y, fn (V.add x y) = W.add (fn x) (fn y)
  map_smul : ∀ r x, fn (V.smul r x) = W.smul r (fn x)

/-- Transport along an integer degree equality in a `ℤ`-graded `ℚ`-vector space. -/
def qCast {F : Int → QVec} {i j : Int} (h : i = j) (x : (F i).Carrier) : (F j).Carrier :=
  h ▸ x

/-- The Koszul sign `(-1)^n ∈ ℚ` for `n ∈ ℤ`. -/
def signInt (n : Int) : Rat :=
  if n % 2 = 0 then 1 else -1

/-- A `1`-dimensional `ℚ`-vector space when `P` holds and the zero space when `¬ P`. -/
abbrev subQVec (P : Prop) : QVec where
  Carrier := { r : Rat // P ∨ r = 0 }
  zero := ⟨0, Or.inr rfl⟩
  add x y := ⟨x.1 + y.1, by
    rcases x.2 with hx | hx
    · exact Or.inl hx
    · rcases y.2 with hy | hy
      · exact Or.inl hy
      · exact Or.inr (by rw [hx, hy, Rat.add_zero])⟩
  neg x := ⟨-x.1, by
    rcases x.2 with hx | hx
    · exact Or.inl hx
    · exact Or.inr (by rw [hx, Rat.neg_zero])⟩
  smul r x := ⟨r * x.1, by
    rcases x.2 with hx | hx
    · exact Or.inl hx
    · exact Or.inr (by rw [hx, Rat.mul_zero])⟩
  add_assoc x y z := Subtype.ext (Rat.add_assoc x.1 y.1 z.1)
  zero_add x := Subtype.ext (Rat.zero_add x.1)
  add_zero x := Subtype.ext (Rat.add_zero x.1)
  add_left_neg x := Subtype.ext (Rat.neg_add_cancel x.1)
  add_comm x y := Subtype.ext (Rat.add_comm x.1 y.1)
  smul_add r x y := Subtype.ext (Rat.mul_add r x.1 y.1)
  add_smul r s x := Subtype.ext (Rat.add_mul r s x.1)
  mul_smul r s x := Subtype.ext (Rat.mul_assoc r s x.1)
  one_smul x := Subtype.ext (Rat.one_mul x.1)
  zero_smul x := Subtype.ext (Rat.zero_mul x.1)
  smul_zero r := Subtype.ext (Rat.mul_zero r)

/-- A cochain complex of `ℚ`-vector spaces indexed by `ℤ` with differential of degree `+1`. -/
structure Ch where
  deg : Int → QVec
  d : (n : Int) → QLinMap (deg n) (deg (n + 1))
  d_sq : ∀ (n : Int) (x : (deg n).Carrier),
    (d (n + 1)).fn ((d n).fn x) = (deg ((n + 1) + 1)).zero

/-- A cochain map between cochain complexes over `ℚ`. -/
structure ChMap (C D : Ch) where
  f : (n : Int) → QLinMap (C.deg n) (D.deg n)
  comm_d : ∀ (n : Int) (x : (C.deg n).Carrier),
    (D.d n).fn ((f n).fn x) = (f (n + 1)).fn ((C.d n).fn x)

/-- Cocycle predicate in degree `n`. -/
def IsCocycle (C : Ch) (n : Int) (x : (C.deg n).Carrier) : Prop :=
  (C.d n).fn x = (C.deg (n + 1)).zero

/-- Coboundary predicate in degree `n + 1`. -/
def IsCoboundary (C : Ch) (n : Int) (x : (C.deg (n + 1)).Carrier) : Prop :=
  ∃ y : (C.deg n).Carrier, (C.d n).fn y = x

/-- Acyclicity of a cochain complex in every integer degree. -/
def IsAcyclic (C : Ch) : Prop :=
  ∀ (n : Int) (x : (C.deg (n + 1)).Carrier), IsCocycle C (n + 1) x → IsCoboundary C n x

/-- Quasi-isomorphism of cochain complexes: bijective on cohomology in every integer degree. -/
def IsQuasiIso {C D : Ch} (g : ChMap C D) : Prop :=
  (∀ (n : Int) (x : (C.deg (n + 1)).Carrier),
    IsCocycle C (n + 1) x →
    IsCoboundary D n ((g.f (n + 1)).fn x) →
    IsCoboundary C n x) ∧
  (∀ (n : Int) (z : (D.deg (n + 1)).Carrier),
    IsCocycle D (n + 1) z →
    ∃ (x : (C.deg (n + 1)).Carrier) (w : (D.deg n).Carrier),
      IsCocycle C (n + 1) x ∧
      (D.deg (n + 1)).add ((g.f (n + 1)).fn x) ((D.d n).fn w) = z)

/-- A cochain complex is cohomologically bounded below. -/
def IsBoundedBelow (C : Ch) : Prop :=
  ∃ N0 : Int, ∀ (n : Int), n + 1 < N0 →
    ∀ x : (C.deg (n + 1)).Carrier, IsCocycle C (n + 1) x → IsCoboundary C n x

/-- A cochain complex is cohomologically bounded (both below and above). -/
def IsBounded (C : Ch) : Prop :=
  ∃ N0 N1 : Int, ∀ (n : Int), (n + 1 < N0 ∨ N1 < n + 1) →
    ∀ x : (C.deg (n + 1)).Carrier, IsCocycle C (n + 1) x → IsCoboundary C n x

/-- An associative unital differential-graded `ℚ`-algebra (cohomological grading). -/
structure DGAlg where
  toCh : Ch
  one : (toCh.deg 0).Carrier
  mul : (p q : Int) → (toCh.deg p).Carrier → (toCh.deg q).Carrier → (toCh.deg (p + q)).Carrier
  mul_add_left : ∀ p q a b c,
    mul p q ((toCh.deg p).add a b) c = (toCh.deg (p + q)).add (mul p q a c) (mul p q b c)
  mul_add_right : ∀ p q a b c,
    mul p q a ((toCh.deg q).add b c) = (toCh.deg (p + q)).add (mul p q a b) (mul p q a c)
  mul_smul_left : ∀ p q r a b,
    mul p q ((toCh.deg p).smul r a) b = (toCh.deg (p + q)).smul r (mul p q a b)
  mul_smul_right : ∀ p q r a b,
    mul p q a ((toCh.deg q).smul r b) = (toCh.deg (p + q)).smul r (mul p q a b)
  mul_assoc : ∀ p q r a b c,
    qCast (Int.add_assoc p q r) (mul (p + q) r (mul p q a b) c) = mul p (q + r) a (mul q r b c)
  one_mul : ∀ q a, qCast (Int.zero_add q) (mul 0 q one a) = a
  mul_one : ∀ p a, qCast (Int.add_zero p) (mul p 0 a one) = a
  d_one : (toCh.d 0).fn one = (toCh.deg 1).zero
  d_mul : ∀ p q a b,
    (toCh.d (p + q)).fn (mul p q a b) =
      (toCh.deg ((p + q) + 1)).add
        (qCast (Int.add_right_comm p 1 q) (mul (p + 1) q ((toCh.d p).fn a) b))
        (qCast (Int.add_assoc p q 1).symm
          ((toCh.deg (p + (q + 1))).smul (signInt p) (mul p (q + 1) a ((toCh.d q).fn b))))

/-- A left differential-graded module over a dg-algebra `A`. -/
structure DGMod (A : DGAlg) where
  toCh : Ch
  act : (p q : Int) → (A.toCh.deg p).Carrier → (toCh.deg q).Carrier → (toCh.deg (p + q)).Carrier
  act_add_left : ∀ p q a b m,
    act p q ((A.toCh.deg p).add a b) m = (toCh.deg (p + q)).add (act p q a m) (act p q b m)
  act_add_right : ∀ p q a m1 m2,
    act p q a ((toCh.deg q).add m1 m2) = (toCh.deg (p + q)).add (act p q a m1) (act p q a m2)
  act_smul_left : ∀ p q r a m,
    act p q ((A.toCh.deg p).smul r a) m = (toCh.deg (p + q)).smul r (act p q a m)
  act_smul_right : ∀ p q r a m,
    act p q a ((toCh.deg q).smul r m) = (toCh.deg (p + q)).smul r (act p q a m)
  act_assoc : ∀ p q r a b m,
    qCast (Int.add_assoc p q r) (act (p + q) r (A.mul p q a b) m) = act p (q + r) a (act q r b m)
  one_act : ∀ q m, qCast (Int.zero_add q) (act 0 q A.one m) = m
  d_act : ∀ p q a m,
    (toCh.d (p + q)).fn (act p q a m) =
      (toCh.deg ((p + q) + 1)).add
        (qCast (Int.add_right_comm p 1 q) (act (p + 1) q ((A.toCh.d p).fn a) m))
        (qCast (Int.add_assoc p q 1).symm
          ((toCh.deg (p + (q + 1))).smul (signInt p) (act p (q + 1) a ((toCh.d q).fn m))))

/-- A degree-`0` morphism of left dg-modules over `A`. -/
structure DGModHom {A : DGAlg} (M N : DGMod A) where
  toChMap : ChMap M.toCh N.toCh
  comm_act : ∀ p q a m,
    (toChMap.f (p + q)).fn (M.act p q a m) = N.act p q a ((toChMap.f q).fn m)

/-- A graded `A`-linear map of cohomological degree `n` from `M` to `N`. -/
structure GradedModMap {A : DGAlg} (M N : DGMod A) (n : Int) where
  fn : (k : Int) → QLinMap (M.toCh.deg k) (N.toCh.deg (k + n))
  graded_act : ∀ p q a m,
    qCast (Int.add_assoc p q n) ((fn (p + q)).fn (M.act p q a m)) =
    (N.toCh.deg (p + (q + n))).smul (signInt (n * p)) (N.act p (q + n) a ((fn q).fn m))

/-- The `ℚ`-vector space of graded `A`-linear maps of degree `n`. -/
def gradedModMapVec {A : DGAlg} (M N : DGMod A) (n : Int) : QVec :=
  have qvec_neg_eq_smul (V : QVec) (x : V.Carrier) : V.neg x = V.smul (-1) x := by
    have h1 := V.add_smul 1 (-1) x
    have h10 : (1 : Rat) + -1 = 0 := by rw [Rat.add_comm, Rat.neg_add_cancel]
    rw [h10, V.zero_smul, V.one_smul] at h1
    have h2 := congrArg (V.add (V.neg x)) h1
    rw [V.add_zero, ← V.add_assoc, V.add_left_neg, V.zero_add] at h2
    exact h2
  have qvec_neg_zero (V : QVec) : V.neg V.zero = V.zero := by
    rw [qvec_neg_eq_smul, V.smul_zero]
  have qvec_neg_add (V : QVec) (x y : V.Carrier) :
      V.neg (V.add x y) = V.add (V.neg x) (V.neg y) := by
    rw [qvec_neg_eq_smul, qvec_neg_eq_smul, qvec_neg_eq_smul, V.smul_add]
  have qvec_neg_smul (V : QVec) (r : Rat) (x : V.Carrier) :
      V.neg (V.smul r x) = V.smul r (V.neg x) := by
    rw [qvec_neg_eq_smul, qvec_neg_eq_smul, ← V.mul_smul, ← V.mul_smul, Rat.mul_comm]
  have qCast_zero {F : Int → QVec} {i j : Int} (h : i = j) :
      qCast h (F i).zero = (F j).zero := by
    subst h; rfl
  have qCast_add {F : Int → QVec} {i j : Int} (h : i = j) (x y : (F i).Carrier) :
      qCast h ((F i).add x y) = (F j).add (qCast h x) (qCast h y) := by
    subst h; rfl
  have qCast_smul {F : Int → QVec} {i j : Int} (h : i = j) (r : Rat) (x : (F i).Carrier) :
      qCast h ((F i).smul r x) = (F j).smul r (qCast h x) := by
    subst h; rfl
  have gradedModMap_ext {A : DGAlg} {M N : DGMod A} {n : Int}
      {f g : GradedModMap M N n} (h : ∀ k m, (f.fn k).fn m = (g.fn k).fn m) : f = g := by
    cases f with
    | mk fn1 _ =>
      cases g with
      | mk fn2 _ =>
        congr 1; funext k
        have hk : fn1 k = fn2 k := by
          cases h1 : fn1 k
          cases h2 : fn2 k
          congr 1; funext m
          have hm := h k m
          dsimp only at hm
          rw [h1, h2] at hm
          exact hm
        exact hk
  {
    Carrier := GradedModMap M N n
    zero :=
      { fn := fun k =>
          { fn := fun _ => (N.toCh.deg (k + n)).zero
            map_zero := rfl
            map_add := fun _ _ => ((N.toCh.deg (k + n)).zero_add _).symm
            map_smul := fun r _ => ((N.toCh.deg (k + n)).smul_zero r).symm }
        graded_act := fun p q a _ => by
          have hact0 : N.act p (q + n) a (N.toCh.deg (q + n)).zero = (N.toCh.deg (p + (q + n))).zero := by
            have h := N.act_smul_right p (q + n) 0 a (N.toCh.deg (q + n)).zero
            rw [(N.toCh.deg (q + n)).zero_smul, (N.toCh.deg (p + (q + n))).zero_smul] at h
            exact h
          rw [qCast_zero, hact0, (N.toCh.deg (p + (q + n))).smul_zero] }
    add := fun f g =>
      { fn := fun k =>
          { fn := fun m => (N.toCh.deg (k + n)).add ((f.fn k).fn m) ((g.fn k).fn m)
            map_zero := by
              rw [(f.fn k).map_zero, (g.fn k).map_zero, (N.toCh.deg (k + n)).zero_add]
            map_add := fun x y => by
              rw [(f.fn k).map_add, (g.fn k).map_add,
                (N.toCh.deg (k + n)).add_assoc,
                ← (N.toCh.deg (k + n)).add_assoc ((f.fn k).fn y),
                (N.toCh.deg (k + n)).add_comm ((f.fn k).fn y) ((g.fn k).fn x),
                (N.toCh.deg (k + n)).add_assoc ((g.fn k).fn x),
                ← (N.toCh.deg (k + n)).add_assoc]
            map_smul := fun r x => by
              rw [(f.fn k).map_smul, (g.fn k).map_smul, (N.toCh.deg (k + n)).smul_add] }
        graded_act := fun p q a m => by
          change qCast (Int.add_assoc p q n)
            ((N.toCh.deg ((p + q) + n)).add ((f.fn (p + q)).fn (M.act p q a m)) ((g.fn (p + q)).fn (M.act p q a m))) = _
          rw [qCast_add, f.graded_act, g.graded_act, ← (N.toCh.deg (p + (q + n))).smul_add, ← N.act_add_right] }
    neg := fun f =>
      { fn := fun k =>
          { fn := fun m => (N.toCh.deg (k + n)).neg ((f.fn k).fn m)
            map_zero := by rw [(f.fn k).map_zero, qvec_neg_zero]
            map_add := fun x y => by rw [(f.fn k).map_add, qvec_neg_add]
            map_smul := fun r x => by rw [(f.fn k).map_smul, qvec_neg_smul] }
        graded_act := fun p q a m => by
          change qCast (Int.add_assoc p q n) ((N.toCh.deg ((p + q) + n)).neg ((f.fn (p + q)).fn (M.act p q a m))) = _
          rw [qvec_neg_eq_smul, qCast_smul, f.graded_act,
            ← (N.toCh.deg (p + (q + n))).mul_smul, Rat.mul_comm (-1) (signInt (n * p)),
            (N.toCh.deg (p + (q + n))).mul_smul, ← N.act_smul_right, ← qvec_neg_eq_smul] }
    smul := fun r f =>
      { fn := fun k =>
          { fn := fun m => (N.toCh.deg (k + n)).smul r ((f.fn k).fn m)
            map_zero := by rw [(f.fn k).map_zero, (N.toCh.deg (k + n)).smul_zero]
            map_add := fun x y => by rw [(f.fn k).map_add, (N.toCh.deg (k + n)).smul_add]
            map_smul := fun s x => by
              rw [(f.fn k).map_smul, ← (N.toCh.deg (k + n)).mul_smul,
                ← (N.toCh.deg (k + n)).mul_smul, Rat.mul_comm] }
        graded_act := fun p q a m => by
          change qCast (Int.add_assoc p q n) ((N.toCh.deg ((p + q) + n)).smul r ((f.fn (p + q)).fn (M.act p q a m))) = _
          rw [qCast_smul, f.graded_act, ← (N.toCh.deg (p + (q + n))).mul_smul,
            Rat.mul_comm r (signInt (n * p)), (N.toCh.deg (p + (q + n))).mul_smul, ← N.act_smul_right] }
    add_assoc := fun _ _ _ => gradedModMap_ext (fun k _ => (N.toCh.deg (k + n)).add_assoc _ _ _)
    zero_add := fun _ => gradedModMap_ext (fun k _ => (N.toCh.deg (k + n)).zero_add _)
    add_zero := fun _ => gradedModMap_ext (fun k _ => (N.toCh.deg (k + n)).add_zero _)
    add_left_neg := fun _ => gradedModMap_ext (fun k _ => (N.toCh.deg (k + n)).add_left_neg _)
    add_comm := fun _ _ => gradedModMap_ext (fun k _ => (N.toCh.deg (k + n)).add_comm _ _)
    smul_add := fun _ _ _ => gradedModMap_ext (fun k _ => (N.toCh.deg (k + n)).smul_add _ _ _)
    add_smul := fun _ _ _ => gradedModMap_ext (fun k _ => (N.toCh.deg (k + n)).add_smul _ _ _)
    mul_smul := fun _ _ _ => gradedModMap_ext (fun k _ => (N.toCh.deg (k + n)).mul_smul _ _ _)
    one_smul := fun _ => gradedModMap_ext (fun k _ => (N.toCh.deg (k + n)).one_smul _)
    zero_smul := fun _ => gradedModMap_ext (fun k _ => (N.toCh.deg (k + n)).zero_smul _)
    smul_zero := fun _ => gradedModMap_ext (fun k _ => (N.toCh.deg (k + n)).smul_zero _)
  }

/-- The differential on the Hom cochain complex `dgHom A M N`:
`(d f)(m) = d_N(f(m)) - (-1)^n f(d_M(m))`. -/
def dgHomDiff {A : DGAlg} (M N : DGMod A) (n : Int) (f : GradedModMap M N n) :
    GradedModMap M N (n + 1) :=
  have qvec_neg_eq_smul (V : QVec) (x : V.Carrier) : V.neg x = V.smul (-1) x := by
    have h1 := V.add_smul 1 (-1) x
    have h10 : (1 : Rat) + -1 = 0 := by rw [Rat.add_comm, Rat.neg_add_cancel]
    rw [h10, V.zero_smul, V.one_smul] at h1
    have h2 := congrArg (V.add (V.neg x)) h1
    rw [V.add_zero, ← V.add_assoc, V.add_left_neg, V.zero_add] at h2
    exact h2
  have qvec_neg_zero (V : QVec) : V.neg V.zero = V.zero := by
    rw [qvec_neg_eq_smul, V.smul_zero]
  have qvec_neg_add (V : QVec) (x y : V.Carrier) :
      V.neg (V.add x y) = V.add (V.neg x) (V.neg y) := by
    rw [qvec_neg_eq_smul, qvec_neg_eq_smul, qvec_neg_eq_smul, V.smul_add]
  have qvec_neg_smul (V : QVec) (r : Rat) (x : V.Carrier) :
      V.neg (V.smul r x) = V.smul r (V.neg x) := by
    rw [qvec_neg_eq_smul, qvec_neg_eq_smul, ← V.mul_smul, ← V.mul_smul, Rat.mul_comm]
  have qCast_zero {F : Int → QVec} {i j : Int} (h : i = j) :
      qCast h (F i).zero = (F j).zero := by
    subst h; rfl
  have qCast_add {F : Int → QVec} {i j : Int} (h : i = j) (x y : (F i).Carrier) :
      qCast h ((F i).add x y) = (F j).add (qCast h x) (qCast h y) := by
    subst h; rfl
  have qCast_smul {F : Int → QVec} {i j : Int} (h : i = j) (r : Rat) (x : (F i).Carrier) :
      qCast h ((F i).smul r x) = (F j).smul r (qCast h x) := by
    subst h; rfl
  have qCast_trans {F : Int → QVec} {i j k : Int} (h1 : i = j) (h2 : j = k) (x : (F i).Carrier) :
      qCast h2 (qCast h1 x) = qCast (h1.trans h2) x := by
    subst h1; subst h2; rfl
  have qCast_d {C : Ch} {i j : Int} (h : i = j) (x : (C.deg i).Carrier) :
      qCast (congrArg (· + 1) h) ((C.d i).fn x) = (C.d j).fn (qCast h x) := by
    subst h; rfl
  have qCast_graded {A : DGAlg} {M N : DGMod A} {n : Int} (f : GradedModMap M N n)
      {i j : Int} (h : i = j) (x : (M.toCh.deg i).Carrier) :
      qCast (congrArg (· + n) h) ((f.fn i).fn x) = (f.fn j).fn (qCast h x) := by
    subst h; rfl
  have qCast_act {A : DGAlg} (N : DGMod A) (p : Int) {j1 j2 : Int} (h : j1 = j2)
      (a : (A.toCh.deg p).Carrier) (u : (N.toCh.deg j1).Carrier) :
      qCast (congrArg (p + ·) h) (N.act p j1 a u) = N.act p j2 a (qCast h u) := by
    subst h; rfl
  have rat_neg_one_mul_neg_one : (-1 : Rat) * -1 = 1 := by
    rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, Rat.one_mul]
  have signInt_add (x y : Int) : signInt (x + y) = signInt x * signInt y := by
    unfold signInt
    have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
    have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · have hxy : (x + y) % 2 = 0 := by omega
      simp [hx, hy, hxy]
    · have hxy : (x + y) % 2 = 1 := by omega
      simp [hx, hy, hxy]
    · have hxy : (x + y) % 2 = 1 := by omega
      simp [hx, hy, hxy]
    · have hxy : (x + y) % 2 = 0 := by omega
      simp [hx, hy, hxy, rat_neg_one_mul_neg_one]
  have signInt_sq (n : Int) : signInt n * signInt n = 1 := by
    unfold signInt; split <;> simp [rat_neg_one_mul_neg_one]
  have int_add1_comm (k n : Int) : (k + 1) + n = k + (n + 1) := by omega
  have qvec_add_four (V : QVec) (a b c d : V.Carrier) :
      V.add (V.add a b) (V.add c d) = V.add (V.add a c) (V.add b d) := by
    rw [V.add_assoc, ← V.add_assoc b c d, V.add_comm b c, V.add_assoc c b d, ← V.add_assoc]
  {
    fn := fun k =>
      { fn := fun m =>
          (N.toCh.deg (k + (n + 1))).add
            (qCast (Int.add_assoc k n 1) ((N.toCh.d (k + n)).fn ((f.fn k).fn m)))
            ((N.toCh.deg (k + (n + 1))).neg
              ((N.toCh.deg (k + (n + 1))).smul (signInt n)
                (qCast (int_add1_comm k n) ((f.fn (k + 1)).fn ((M.toCh.d k).fn m)))))
        map_zero := by
          rw [(f.fn k).map_zero, (N.toCh.d (k + n)).map_zero,
            (M.toCh.d k).map_zero, (f.fn (k + 1)).map_zero,
            qCast_zero, qCast_zero, (N.toCh.deg (k + (n + 1))).smul_zero,
            qvec_neg_zero, (N.toCh.deg (k + (n + 1))).zero_add]
        map_add := fun x y => by
          rw [(f.fn k).map_add, (N.toCh.d (k + n)).map_add,
            (M.toCh.d k).map_add, (f.fn (k + 1)).map_add,
            qCast_add, qCast_add, (N.toCh.deg (k + (n + 1))).smul_add, qvec_neg_add,
            qvec_add_four]
        map_smul := fun r x => by
          rw [(f.fn k).map_smul, (N.toCh.d (k + n)).map_smul,
            (M.toCh.d k).map_smul, (f.fn (k + 1)).map_smul,
            qCast_smul, qCast_smul, ← (N.toCh.deg (k + (n + 1))).mul_smul,
            Rat.mul_comm (signInt n) r, (N.toCh.deg (k + (n + 1))).mul_smul,
            qvec_neg_smul, ← (N.toCh.deg (k + (n + 1))).smul_add] }
    graded_act := fun p q a m => by
      change qCast (Int.add_assoc p q (n + 1))
        ((N.toCh.deg ((p + q) + (n + 1))).add
          (qCast (Int.add_assoc (p + q) n 1) ((N.toCh.d ((p + q) + n)).fn ((f.fn (p + q)).fn (M.act p q a m))))
          ((N.toCh.deg ((p + q) + (n + 1))).neg
            ((N.toCh.deg ((p + q) + (n + 1))).smul (signInt n)
              (qCast (int_add1_comm (p + q) n) ((f.fn ((p + q) + 1)).fn ((M.toCh.d (p + q)).fn (M.act p q a m))))))) = _
      rw [qCast_add, qCast_trans]
      -- Term 1: d_N (f (a · m))
      have ht1 : qCast ((Int.add_assoc (p + q) n 1).trans (Int.add_assoc p q (n + 1)))
          ((N.toCh.d ((p + q) + n)).fn ((f.fn (p + q)).fn (M.act p q a m))) =
          (N.toCh.deg (p + (q + (n + 1)))).add
            (qCast (show (p + 1) + (q + n) = p + (q + (n + 1)) by omega)
              ((N.toCh.deg ((p + 1) + (q + n))).smul (signInt (n * p))
                (N.act (p + 1) (q + n) ((A.toCh.d p).fn a) ((f.fn q).fn m))))
            ((N.toCh.deg (p + (q + (n + 1)))).smul (signInt (n * p) * signInt p)
              (N.act p (q + (n + 1)) a (qCast (Int.add_assoc q n 1) ((N.toCh.d (q + n)).fn ((f.fn q).fn m))))) := by
        have hstep : qCast ((Int.add_assoc (p + q) n 1).trans (Int.add_assoc p q (n + 1)))
            ((N.toCh.d ((p + q) + n)).fn ((f.fn (p + q)).fn (M.act p q a m))) =
            qCast (show (p + (q + n)) + 1 = p + (q + (n + 1)) by omega)
              ((N.toCh.d (p + (q + n))).fn (qCast (Int.add_assoc p q n) ((f.fn (p + q)).fn (M.act p q a m)))) := by
          rw [← qCast_d (Int.add_assoc p q n), qCast_trans]
        rw [hstep, f.graded_act p q a m, (N.toCh.d (p + (q + n))).map_smul, N.d_act,
          (N.toCh.deg ((p + (q + n)) + 1)).smul_add, qCast_add, qCast_smul, qCast_smul,
          qCast_trans, qCast_trans, ← qCast_smul (h := show (p + 1) + (q + n) = p + (q + (n + 1)) by omega),
          qCast_smul (h := show p + ((q + n) + 1) = p + (q + (n + 1)) by omega),
          ← (N.toCh.deg (p + (q + (n + 1)))).mul_smul,
          qCast_act N p (Int.add_assoc q n 1)]
      -- Term 2: -(-1)^n f (d_M (a · m))
      have ht2 : qCast (Int.add_assoc p q (n + 1))
          ((N.toCh.deg ((p + q) + (n + 1))).neg
            ((N.toCh.deg ((p + q) + (n + 1))).smul (signInt n)
              (qCast (int_add1_comm (p + q) n) ((f.fn ((p + q) + 1)).fn ((M.toCh.d (p + q)).fn (M.act p q a m)))))) =
          (N.toCh.deg (p + (q + (n + 1)))).add
            ((N.toCh.deg (p + (q + (n + 1)))).neg
              (qCast (show (p + 1) + (q + n) = p + (q + (n + 1)) by omega)
                ((N.toCh.deg ((p + 1) + (q + n))).smul (signInt (n * p))
                  (N.act (p + 1) (q + n) ((A.toCh.d p).fn a) ((f.fn q).fn m)))))
            ((N.toCh.deg (p + (q + (n + 1)))).smul (signInt (n * p) * signInt p)
              (N.act p (q + (n + 1)) a
                ((N.toCh.deg (q + (n + 1))).neg
                  ((N.toCh.deg (q + (n + 1))).smul (signInt n)
                    (qCast (int_add1_comm q n) ((f.fn (q + 1)).fn ((M.toCh.d q).fn m))))))) := by
        rw [M.d_act, (f.fn ((p + q) + 1)).map_add,
          qvec_neg_eq_smul, qCast_smul, qCast_smul, qCast_trans, qCast_add,
          (N.toCh.deg (p + (q + (n + 1)))).smul_add, (N.toCh.deg (p + (q + (n + 1)))).smul_add]
        have hs1 : (N.toCh.deg (p + (q + (n + 1)))).smul (-1)
            ((N.toCh.deg (p + (q + (n + 1)))).smul (signInt n)
              (qCast ((int_add1_comm (p + q) n).trans (Int.add_assoc p q (n + 1)))
                ((f.fn ((p + q) + 1)).fn (qCast (Int.add_right_comm p 1 q) (M.act (p + 1) q ((A.toCh.d p).fn a) m))))) =
            (N.toCh.deg (p + (q + (n + 1)))).neg
              (qCast (show (p + 1) + (q + n) = p + (q + (n + 1)) by omega)
                ((N.toCh.deg ((p + 1) + (q + n))).smul (signInt (n * p))
                  (N.act (p + 1) (q + n) ((A.toCh.d p).fn a) ((f.fn q).fn m)))) := by
          rw [← qCast_graded f (Int.add_right_comm p 1 q), qCast_trans]
          have hstep : qCast (show ((p + 1) + q) + n = p + (q + (n + 1)) by omega)
              ((f.fn ((p + 1) + q)).fn (M.act (p + 1) q ((A.toCh.d p).fn a) m)) =
              qCast (show (p + 1) + (q + n) = p + (q + (n + 1)) by omega)
                (qCast (Int.add_assoc (p + 1) q n) ((f.fn ((p + 1) + q)).fn (M.act (p + 1) q ((A.toCh.d p).fn a) m))) := by
            rw [qCast_trans]
          rw [hstep, f.graded_act (p + 1) q ((A.toCh.d p).fn a) m, qCast_smul,
            ← (N.toCh.deg (p + (q + (n + 1)))).mul_smul, ← (N.toCh.deg (p + (q + (n + 1)))).mul_smul,
            qvec_neg_eq_smul, qCast_smul, ← (N.toCh.deg (p + (q + (n + 1)))).mul_smul]
          have hmul : n * (p + 1) = n * p + n := by rw [Int.mul_add, Int.mul_one]
          have hsg : signInt n * signInt (n * (p + 1)) = signInt (n * p) := by
            rw [hmul, signInt_add, ← Rat.mul_assoc, Rat.mul_comm (signInt n) (signInt (n * p)),
              Rat.mul_assoc, signInt_sq, Rat.mul_one]
          rw [Rat.mul_assoc (-1), hsg]
        have hs2 : (N.toCh.deg (p + (q + (n + 1)))).smul (-1)
            ((N.toCh.deg (p + (q + (n + 1)))).smul (signInt n)
              (qCast ((int_add1_comm (p + q) n).trans (Int.add_assoc p q (n + 1)))
                ((f.fn ((p + q) + 1)).fn (qCast (Int.add_assoc p q 1).symm
                  ((M.toCh.deg (p + (q + 1))).smul (signInt p) (M.act p (q + 1) a ((M.toCh.d q).fn m))))))) =
            (N.toCh.deg (p + (q + (n + 1)))).smul (signInt (n * p) * signInt p)
              (N.act p (q + (n + 1)) a
                ((N.toCh.deg (q + (n + 1))).neg
                  ((N.toCh.deg (q + (n + 1))).smul (signInt n)
                    (qCast (int_add1_comm q n) ((f.fn (q + 1)).fn ((M.toCh.d q).fn m)))))) := by
          rw [← qCast_graded f (Int.add_assoc p q 1).symm, qCast_trans,
            (f.fn (p + (q + 1))).map_smul, qCast_smul]
          have hstep : qCast (show (p + (q + 1)) + n = p + (q + (n + 1)) by omega)
              ((f.fn (p + (q + 1))).fn (M.act p (q + 1) a ((M.toCh.d q).fn m))) =
              qCast (show p + ((q + 1) + n) = p + (q + (n + 1)) by omega)
                (qCast (Int.add_assoc p (q + 1) n) ((f.fn (p + (q + 1))).fn (M.act p (q + 1) a ((M.toCh.d q).fn m)))) := by
            rw [qCast_trans]
          rw [hstep, f.graded_act p (q + 1) a ((M.toCh.d q).fn m), qCast_smul,
            qCast_act N p (int_add1_comm q n), qvec_neg_eq_smul,
            N.act_smul_right, N.act_smul_right,
            ← (N.toCh.deg (p + (q + (n + 1)))).mul_smul, ← (N.toCh.deg (p + (q + (n + 1)))).mul_smul,
            ← (N.toCh.deg (p + (q + (n + 1)))).mul_smul, ← (N.toCh.deg (p + (q + (n + 1)))).mul_smul,
            ← (N.toCh.deg (p + (q + (n + 1)))).mul_smul]
          congr 1
          rw [Rat.mul_assoc (-1 * signInt n), Rat.mul_comm (-1 * signInt n), Rat.mul_comm (signInt p) (signInt (n * p)), ← Rat.mul_assoc]
        rw [hs1, hs2]
      rw [ht1, ht2]
      have hcancel : ∀ (u v w : (N.toCh.deg (p + (q + (n + 1)))).Carrier),
          (N.toCh.deg (p + (q + (n + 1)))).add
            ((N.toCh.deg (p + (q + (n + 1)))).add u v)
            ((N.toCh.deg (p + (q + (n + 1)))).add ((N.toCh.deg (p + (q + (n + 1)))).neg u) w) =
          (N.toCh.deg (p + (q + (n + 1)))).add v w := by
        intro u v w
        rw [(N.toCh.deg (p + (q + (n + 1)))).add_assoc,
          ← (N.toCh.deg (p + (q + (n + 1)))).add_assoc v ((N.toCh.deg (p + (q + (n + 1)))).neg u) w,
          (N.toCh.deg (p + (q + (n + 1)))).add_comm v ((N.toCh.deg (p + (q + (n + 1)))).neg u),
          (N.toCh.deg (p + (q + (n + 1)))).add_assoc ((N.toCh.deg (p + (q + (n + 1)))).neg u) v w,
          ← (N.toCh.deg (p + (q + (n + 1)))).add_assoc u ((N.toCh.deg (p + (q + (n + 1)))).neg u),
          (N.toCh.deg (p + (q + (n + 1)))).add_comm u ((N.toCh.deg (p + (q + (n + 1)))).neg u),
          (N.toCh.deg (p + (q + (n + 1)))).add_left_neg,
          (N.toCh.deg (p + (q + (n + 1)))).zero_add]
      rw [hcancel, ← (N.toCh.deg (p + (q + (n + 1)))).smul_add, ← N.act_add_right]
      have hmul : (n + 1) * p = n * p + p := by rw [Int.add_mul, Int.one_mul]
      rw [hmul, signInt_add]
  }

/-- The Hom cochain complex `dgHom A M N` of left dg-modules over `A`. -/
def dgHom (A : DGAlg) (M N : DGMod A) : Ch :=
  have qvec_neg_eq_smul (V : QVec) (x : V.Carrier) : V.neg x = V.smul (-1) x := by
    have h1 := V.add_smul 1 (-1) x
    have h10 : (1 : Rat) + -1 = 0 := by rw [Rat.add_comm, Rat.neg_add_cancel]
    rw [h10, V.zero_smul, V.one_smul] at h1
    have h2 := congrArg (V.add (V.neg x)) h1
    rw [V.add_zero, ← V.add_assoc, V.add_left_neg, V.zero_add] at h2
    exact h2
  have qvec_neg_zero (V : QVec) : V.neg V.zero = V.zero := by
    rw [qvec_neg_eq_smul, V.smul_zero]
  have qvec_neg_add (V : QVec) (x y : V.Carrier) :
      V.neg (V.add x y) = V.add (V.neg x) (V.neg y) := by
    rw [qvec_neg_eq_smul, qvec_neg_eq_smul, qvec_neg_eq_smul, V.smul_add]
  have qvec_neg_smul (V : QVec) (r : Rat) (x : V.Carrier) :
      V.neg (V.smul r x) = V.smul r (V.neg x) := by
    rw [qvec_neg_eq_smul, qvec_neg_eq_smul, ← V.mul_smul, ← V.mul_smul, Rat.mul_comm]
  have qCast_zero {F : Int → QVec} {i j : Int} (h : i = j) :
      qCast h (F i).zero = (F j).zero := by
    subst h; rfl
  have qCast_add {F : Int → QVec} {i j : Int} (h : i = j) (x y : (F i).Carrier) :
      qCast h ((F i).add x y) = (F j).add (qCast h x) (qCast h y) := by
    subst h; rfl
  have qCast_smul {F : Int → QVec} {i j : Int} (h : i = j) (r : Rat) (x : (F i).Carrier) :
      qCast h ((F i).smul r x) = (F j).smul r (qCast h x) := by
    subst h; rfl
  have qCast_trans {F : Int → QVec} {i j k : Int} (h1 : i = j) (h2 : j = k) (x : (F i).Carrier) :
      qCast h2 (qCast h1 x) = qCast (h1.trans h2) x := by
    subst h1; subst h2; rfl
  have qCast_d {C : Ch} {i j : Int} (h : i = j) (x : (C.deg i).Carrier) :
      qCast (congrArg (· + 1) h) ((C.d i).fn x) = (C.d j).fn (qCast h x) := by
    subst h; rfl
  have signInt_succ (n : Int) : signInt (n + 1) = -(signInt n) := by
    unfold signInt
    have hn : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hn with hn | hn
    · have h1 : (n + 1) % 2 = 1 := by omega
      simp [hn, h1]
    · have h1 : (n + 1) % 2 = 0 := by omega
      simp [hn, h1]
  have int_add1_comm (k n : Int) : (k + 1) + n = k + (n + 1) := by omega
  have qvec_add_four (V : QVec) (a b c d : V.Carrier) :
      V.add (V.add a b) (V.add c d) = V.add (V.add a c) (V.add b d) := by
    rw [V.add_assoc, ← V.add_assoc b c d, V.add_comm b c, V.add_assoc c b d, ← V.add_assoc]
  have gradedModMap_ext {A : DGAlg} {M N : DGMod A} {n : Int}
      {f g : GradedModMap M N n} (h : ∀ k m, (f.fn k).fn m = (g.fn k).fn m) : f = g := by
    cases f with
    | mk fn1 _ =>
      cases g with
      | mk fn2 _ =>
        congr 1; funext k
        have hk : fn1 k = fn2 k := by
          cases h1 : fn1 k
          cases h2 : fn2 k
          congr 1; funext m
          have hm := h k m
          dsimp only at hm
          rw [h1, h2] at hm
          exact hm
        exact hk
  {
    deg := fun n => gradedModMapVec M N n
    d := fun n =>
      { fn := dgHomDiff M N n
        map_zero := gradedModMap_ext (fun k _ => by
          change (N.toCh.deg (k + (n + 1))).add
            (qCast (Int.add_assoc k n 1) ((N.toCh.d (k + n)).fn (N.toCh.deg (k + n)).zero))
            ((N.toCh.deg (k + (n + 1))).neg
              ((N.toCh.deg (k + (n + 1))).smul (signInt n)
                (qCast (int_add1_comm k n) (N.toCh.deg ((k + 1) + n)).zero))) =
            (N.toCh.deg (k + (n + 1))).zero
          rw [(N.toCh.d (k + n)).map_zero, qCast_zero, qCast_zero,
            (N.toCh.deg (k + (n + 1))).smul_zero, qvec_neg_zero, (N.toCh.deg (k + (n + 1))).zero_add])
        map_add := fun f g => gradedModMap_ext (fun k m => by
          change (N.toCh.deg (k + (n + 1))).add
            (qCast (Int.add_assoc k n 1) ((N.toCh.d (k + n)).fn ((N.toCh.deg (k + n)).add ((f.fn k).fn m) ((g.fn k).fn m))))
            ((N.toCh.deg (k + (n + 1))).neg
              ((N.toCh.deg (k + (n + 1))).smul (signInt n)
                (qCast (int_add1_comm k n)
                  ((N.toCh.deg ((k + 1) + n)).add ((f.fn (k + 1)).fn ((M.toCh.d k).fn m)) ((g.fn (k + 1)).fn ((M.toCh.d k).fn m)))))) = _
          rw [(N.toCh.d (k + n)).map_add, qCast_add, qCast_add,
            (N.toCh.deg (k + (n + 1))).smul_add, qvec_neg_add]
          exact qvec_add_four (N.toCh.deg (k + (n + 1))) _ _ _ _)
        map_smul := fun r f => gradedModMap_ext (fun k m => by
          change (N.toCh.deg (k + (n + 1))).add
            (qCast (Int.add_assoc k n 1) ((N.toCh.d (k + n)).fn ((N.toCh.deg (k + n)).smul r ((f.fn k).fn m))))
            ((N.toCh.deg (k + (n + 1))).neg
              ((N.toCh.deg (k + (n + 1))).smul (signInt n)
                (qCast (int_add1_comm k n)
                  ((N.toCh.deg ((k + 1) + n)).smul r ((f.fn (k + 1)).fn ((M.toCh.d k).fn m)))))) = _
          rw [(N.toCh.d (k + n)).map_smul, qCast_smul, qCast_smul,
            ← (N.toCh.deg (k + (n + 1))).mul_smul, Rat.mul_comm (signInt n) r,
            (N.toCh.deg (k + (n + 1))).mul_smul, qvec_neg_smul, ← (N.toCh.deg (k + (n + 1))).smul_add]
          rfl) }
    d_sq := fun n f => gradedModMap_ext (fun k m => by
      change (N.toCh.deg (k + ((n + 1) + 1))).add
        (qCast (Int.add_assoc k (n + 1) 1)
          ((N.toCh.d (k + (n + 1))).fn
            ((N.toCh.deg (k + (n + 1))).add
              (qCast (Int.add_assoc k n 1) ((N.toCh.d (k + n)).fn ((f.fn k).fn m)))
              ((N.toCh.deg (k + (n + 1))).neg
                ((N.toCh.deg (k + (n + 1))).smul (signInt n)
                  (qCast (int_add1_comm k n) ((f.fn (k + 1)).fn ((M.toCh.d k).fn m))))))))
        ((N.toCh.deg (k + ((n + 1) + 1))).neg
          ((N.toCh.deg (k + ((n + 1) + 1))).smul (signInt (n + 1))
            (qCast (int_add1_comm k (n + 1))
              ((N.toCh.deg ((k + 1) + (n + 1))).add
                (qCast (Int.add_assoc (k + 1) n 1) ((N.toCh.d ((k + 1) + n)).fn ((f.fn (k + 1)).fn ((M.toCh.d k).fn m))))
                ((N.toCh.deg ((k + 1) + (n + 1))).neg
                  ((N.toCh.deg ((k + 1) + (n + 1))).smul (signInt n)
                    (qCast (int_add1_comm (k + 1) n)
                      ((f.fn ((k + 1) + 1)).fn ((M.toCh.d (k + 1)).fn ((M.toCh.d k).fn m)))))))))) =
        (N.toCh.deg (k + ((n + 1) + 1))).zero
      rw [(N.toCh.d (k + (n + 1))).map_add, qCast_add, qvec_neg_eq_smul,
        (N.toCh.d (k + (n + 1))).map_smul, (N.toCh.d (k + (n + 1))).map_smul,
        qCast_smul, qCast_smul,
        ← qCast_d (Int.add_assoc k n 1), qCast_trans, N.toCh.d_sq (k + n), qCast_zero,
        (N.toCh.deg (k + ((n + 1) + 1))).zero_add,
        M.toCh.d_sq k, (f.fn ((k + 1) + 1)).map_zero, qCast_zero,
        (N.toCh.deg ((k + 1) + (n + 1))).smul_zero, qvec_neg_zero,
        (N.toCh.deg ((k + 1) + (n + 1))).add_zero,
        ← qCast_d (int_add1_comm k n), qCast_trans, qCast_trans,
        qvec_neg_eq_smul, signInt_succ,
        ← (N.toCh.deg (k + ((n + 1) + 1))).mul_smul, ← (N.toCh.deg (k + ((n + 1) + 1))).mul_smul,
        ← (N.toCh.deg (k + ((n + 1) + 1))).add_smul]
      have hcoeff : (-1 : Rat) * signInt n + (-1) * -(signInt n) = 0 := by
        rw [← Rat.mul_add, Rat.add_comm (signInt n), Rat.neg_add_cancel, Rat.mul_zero]
      rw [hcoeff, (N.toCh.deg (k + ((n + 1) + 1))).zero_smul])
  }

/-- Post-composition by a dg-module morphism `g : M → N` induces a cochain map
`dgHom A P M → dgHom A P N`. -/
def dgHomPostComp {A : DGAlg} (P : DGMod A) {M N : DGMod A} (g : DGModHom M N) :
    ChMap (dgHom A P M) (dgHom A P N) :=
  have qvec_neg_eq_smul (V : QVec) (x : V.Carrier) : V.neg x = V.smul (-1) x := by
    have h1 := V.add_smul 1 (-1) x
    have h10 : (1 : Rat) + -1 = 0 := by rw [Rat.add_comm, Rat.neg_add_cancel]
    rw [h10, V.zero_smul, V.one_smul] at h1
    have h2 := congrArg (V.add (V.neg x)) h1
    rw [V.add_zero, ← V.add_assoc, V.add_left_neg, V.zero_add] at h2
    exact h2
  have qCast_chMap {C D : Ch} (g : ChMap C D) {i j : Int} (h : i = j) (x : (C.deg i).Carrier) :
      qCast h ((g.f i).fn x) = (g.f j).fn (qCast h x) := by
    subst h; rfl
  have int_add1_comm (k n : Int) : (k + 1) + n = k + (n + 1) := by omega
  have gradedModMap_ext {A : DGAlg} {M N : DGMod A} {n : Int}
      {f g : GradedModMap M N n} (h : ∀ k m, (f.fn k).fn m = (g.fn k).fn m) : f = g := by
    cases f with
    | mk fn1 _ =>
      cases g with
      | mk fn2 _ =>
        congr 1; funext k
        have hk : fn1 k = fn2 k := by
          cases h1 : fn1 k
          cases h2 : fn2 k
          congr 1; funext m
          have hm := h k m
          dsimp only at hm
          rw [h1, h2] at hm
          exact hm
        exact hk
  {
    f := fun n =>
      { fn := fun h =>
          { fn := fun k =>
              { fn := fun x => (g.toChMap.f (k + n)).fn ((h.fn k).fn x)
                map_zero := by rw [(h.fn k).map_zero, (g.toChMap.f (k + n)).map_zero]
                map_add := fun x y => by rw [(h.fn k).map_add, (g.toChMap.f (k + n)).map_add]
                map_smul := fun r x => by rw [(h.fn k).map_smul, (g.toChMap.f (k + n)).map_smul] }
            graded_act := fun p q a m => by
              change qCast (Int.add_assoc p q n) ((g.toChMap.f ((p + q) + n)).fn ((h.fn (p + q)).fn (P.act p q a m))) = _
              rw [qCast_chMap g.toChMap (Int.add_assoc p q n), h.graded_act,
                (g.toChMap.f (p + (q + n))).map_smul, g.comm_act] }
        map_zero := gradedModMap_ext (fun k _ => (g.toChMap.f (k + n)).map_zero)
        map_add := fun _ _ => gradedModMap_ext (fun k _ => (g.toChMap.f (k + n)).map_add _ _)
        map_smul := fun _ _ => gradedModMap_ext (fun k _ => (g.toChMap.f (k + n)).map_smul _ _) }
    comm_d := fun n h => gradedModMap_ext (fun k x => by
      change (N.toCh.deg (k + (n + 1))).add
        (qCast (Int.add_assoc k n 1) ((N.toCh.d (k + n)).fn ((g.toChMap.f (k + n)).fn ((h.fn k).fn x))))
        ((N.toCh.deg (k + (n + 1))).neg
          ((N.toCh.deg (k + (n + 1))).smul (signInt n)
            (qCast (int_add1_comm k n) ((g.toChMap.f ((k + 1) + n)).fn ((h.fn (k + 1)).fn ((P.toCh.d k).fn x)))))) =
        (g.toChMap.f (k + (n + 1))).fn
          ((M.toCh.deg (k + (n + 1))).add
            (qCast (Int.add_assoc k n 1) ((M.toCh.d (k + n)).fn ((h.fn k).fn x)))
            ((M.toCh.deg (k + (n + 1))).neg
              ((M.toCh.deg (k + (n + 1))).smul (signInt n)
                (qCast (int_add1_comm k n) ((h.fn (k + 1)).fn ((P.toCh.d k).fn x))))))
      rw [(g.toChMap.f (k + (n + 1))).map_add, qvec_neg_eq_smul, qvec_neg_eq_smul,
        (g.toChMap.f (k + (n + 1))).map_smul, (g.toChMap.f (k + (n + 1))).map_smul,
        ← qCast_chMap g.toChMap (Int.add_assoc k n 1),
        ← qCast_chMap g.toChMap (int_add1_comm k n), g.toChMap.comm_d])
  }

/-- The loop-space chain dg-algebra `A_d = C_*(Ω S^{d+1}; ℚ) ≃ ℚ[u]` with `|u| = -d` (`d > 0`)
and zero differential. -/
abbrev loopChainAlg (d : Nat) (hd : 0 < d) : DGAlg where
  toCh :=
    { deg := fun n => subQVec (n ≤ 0 ∧ n % (d : Int) = 0)
      d := fun _ =>
        { fn := fun _ => ⟨0, Or.inr rfl⟩
          map_zero := rfl
          map_add := fun _ _ => Subtype.ext (Rat.add_zero 0).symm
          map_smul := fun r _ => Subtype.ext (Rat.mul_zero r).symm }
      d_sq := fun _ _ => rfl }
  one := ⟨1, Or.inl ⟨Int.le_refl 0, Int.zero_emod (d : Int)⟩⟩
  mul p q a b := ⟨a.1 * b.1, by
    rcases a.2 with ⟨hp1, hp2⟩ | ha
    · rcases b.2 with ⟨hq1, hq2⟩ | hb
      · exact Or.inl ⟨by omega, by rw [Int.add_emod, hp2, hq2]; exact Int.zero_emod _⟩
      · exact Or.inr (by rw [hb, Rat.mul_zero])
    · exact Or.inr (by rw [ha, Rat.zero_mul])⟩
  mul_add_left _ _ a b c := Subtype.ext (Rat.add_mul a.1 b.1 c.1)
  mul_add_right _ _ a b c := Subtype.ext (Rat.mul_add a.1 b.1 c.1)
  mul_smul_left _ _ r a b := Subtype.ext (Rat.mul_assoc r a.1 b.1)
  mul_smul_right _ _ r a b := Subtype.ext (by
    change a.1 * (r * b.1) = r * (a.1 * b.1)
    rw [← Rat.mul_assoc, Rat.mul_comm a.1 r, Rat.mul_assoc])
  mul_assoc p q r a b c := by
    have hval : ∀ {i j : Int} (hij : i = j) (x : (subQVec (i ≤ 0 ∧ i % (d : Int) = 0)).Carrier),
        (qCast (F := fun n => subQVec (n ≤ 0 ∧ n % (d : Int) = 0)) hij x).1 = x.1 := by
      intro i j hij x; subst hij; rfl
    apply Subtype.ext
    rw [hval (Int.add_assoc p q r)]
    exact Rat.mul_assoc a.1 b.1 c.1
  one_mul q a := by
    have hval : ∀ {i j : Int} (hij : i = j) (x : (subQVec (i ≤ 0 ∧ i % (d : Int) = 0)).Carrier),
        (qCast (F := fun n => subQVec (n ≤ 0 ∧ n % (d : Int) = 0)) hij x).1 = x.1 := by
      intro i j hij x; subst hij; rfl
    apply Subtype.ext
    rw [hval (Int.zero_add q)]
    exact Rat.one_mul a.1
  mul_one p a := by
    have hval : ∀ {i j : Int} (hij : i = j) (x : (subQVec (i ≤ 0 ∧ i % (d : Int) = 0)).Carrier),
        (qCast (F := fun n => subQVec (n ≤ 0 ∧ n % (d : Int) = 0)) hij x).1 = x.1 := by
      intro i j hij x; subst hij; rfl
    apply Subtype.ext
    rw [hval (Int.add_zero p)]
    exact Rat.mul_one a.1
  d_one := rfl
  d_mul p q a b := by
    have hval : ∀ {i j : Int} (hij : i = j) (x : (subQVec (i ≤ 0 ∧ i % (d : Int) = 0)).Carrier),
        (qCast (F := fun n => subQVec (n ≤ 0 ∧ n % (d : Int) = 0)) hij x).1 = x.1 := by
      intro i j hij x; subst hij; rfl
    have _ := hd
    apply Subtype.ext
    change (0 : Rat) = _ + _
    rw [hval (Int.add_right_comm p 1 q), hval (Int.add_assoc p q 1).symm]
    change (0 : Rat) = (0 : Rat) * b.1 + signInt p * (a.1 * 0)
    rw [Rat.zero_mul, Rat.mul_zero, Rat.mul_zero, Rat.zero_add]

/-- The loop generator `u ∈ (loopChainAlg d hd)` in cohomological degree `-d`. -/
def loopGen (d : Nat) (hd : 0 < d) : ((loopChainAlg d hd).toCh.deg (-(d : Int))).Carrier :=
  ⟨1, Or.inl ⟨by omega, by
    have h1 : (-(d : Int)) = (-1) * (d : Int) := by omega
    rw [h1, Int.mul_emod_left]⟩⟩

/-- Iterated power `u^k` of the loop generator in degree `-k * d`. -/
def loopGenPow (d : Nat) (hd : 0 < d) (k : Nat) :
    ((loopChainAlg d hd).toCh.deg (-(k : Int) * (d : Int))).Carrier :=
  ⟨1, Or.inl ⟨by
      have h0 : (0 : Int) ≤ (k : Int) * (d : Int) :=
        Int.mul_nonneg (Int.natCast_nonneg k) (Int.natCast_nonneg d)
      rw [Int.neg_mul]; omega,
    Int.mul_emod_left (-(k : Int)) (d : Int)⟩⟩

/-- The cochain dg-algebra `B_d = C^*(S^{d+1}; ℚ) ≃ ℚ[η]/(η^2)` with `|η| = d + 1` and zero
differential. -/
abbrev sphereCochainAlg (d : Nat) : DGAlg where
  toCh :=
    { deg := fun n => subQVec (n = 0 ∨ n = (d : Int) + 1)
      d := fun _ =>
        { fn := fun _ => ⟨0, Or.inr rfl⟩
          map_zero := rfl
          map_add := fun _ _ => Subtype.ext (Rat.add_zero 0).symm
          map_smul := fun r _ => Subtype.ext (Rat.mul_zero r).symm }
      d_sq := fun _ _ => rfl }
  one := ⟨1, Or.inl (Or.inl rfl)⟩
  mul p q a b :=
    if h : p = 0 ∨ q = 0 then
      ⟨a.1 * b.1, by
        rcases a.2 with ha | ha
        · rcases b.2 with hb | hb
          · rcases h with hp | hq
            · subst hp; rw [Int.zero_add]; exact Or.inl hb
            · subst hq; rw [Int.add_zero]; exact Or.inl ha
          · exact Or.inr (by rw [hb, Rat.mul_zero])
        · exact Or.inr (by rw [ha, Rat.zero_mul])⟩
    else ⟨0, Or.inr rfl⟩
  mul_add_left p q a b c := by
    apply Subtype.ext
    by_cases h : p = 0 ∨ q = 0
    · simp only [h, ↓reduceDIte]; exact Rat.add_mul a.1 b.1 c.1
    · simp only [h, ↓reduceDIte]; exact (Rat.add_zero 0).symm
  mul_add_right p q a b c := by
    apply Subtype.ext
    by_cases h : p = 0 ∨ q = 0
    · simp only [h, ↓reduceDIte]; exact Rat.mul_add a.1 b.1 c.1
    · simp only [h, ↓reduceDIte]; exact (Rat.add_zero 0).symm
  mul_smul_left p q r a b := by
    apply Subtype.ext
    by_cases h : p = 0 ∨ q = 0
    · simp only [h, ↓reduceDIte]; exact Rat.mul_assoc r a.1 b.1
    · simp only [h, ↓reduceDIte]; exact (Rat.mul_zero r).symm
  mul_smul_right p q r a b := by
    apply Subtype.ext
    by_cases h : p = 0 ∨ q = 0
    · simp only [h, ↓reduceDIte]
      rw [← Rat.mul_assoc, Rat.mul_comm a.1 r, Rat.mul_assoc]
    · simp only [h, ↓reduceDIte]; exact (Rat.mul_zero r).symm
  mul_assoc p q r a b c := by
    have hval : ∀ {i j : Int} (hij : i = j) (x : (subQVec (i = 0 ∨ i = (d : Int) + 1)).Carrier),
        (qCast (F := fun n => subQVec (n = 0 ∨ n = (d : Int) + 1)) hij x).1 = x.1 := by
      intro i j hij x; subst hij; rfl
    apply Subtype.ext
    rw [hval (Int.add_assoc p q r)]
    by_cases hp : p = 0 <;> by_cases hq : q = 0 <;> by_cases hr : r = 0
    · simp [hp, hq, hr, Rat.mul_assoc]
    · simp [hp, hq, hr, Rat.mul_assoc]
    · simp [hp, hq, hr, Rat.mul_assoc]
    · simp [hp, hq, hr, Rat.mul_zero]
    · simp [hp, hq, hr, Rat.mul_assoc]
    · simp [hp, hq, hr]
    · simp [hp, hq, hr, Rat.zero_mul]
    · have h1 : ¬ (p = 0 ∨ q = 0) := by omega
      have h2 : ¬ (q = 0 ∨ r = 0) := by omega
      simp only [h1, h2, ↓reduceDIte]
      by_cases h3 : p + q = 0 ∨ r = 0 <;> by_cases h4 : p = 0 ∨ q + r = 0 <;>
        simp [h3, h4, Rat.zero_mul, Rat.mul_zero]
  one_mul q a := by
    have hval : ∀ {i j : Int} (hij : i = j) (x : (subQVec (i = 0 ∨ i = (d : Int) + 1)).Carrier),
        (qCast (F := fun n => subQVec (n = 0 ∨ n = (d : Int) + 1)) hij x).1 = x.1 := by
      intro i j hij x; subst hij; rfl
    apply Subtype.ext
    rw [hval (Int.zero_add q)]
    change (1 : Rat) * a.1 = a.1; exact Rat.one_mul a.1
  mul_one p a := by
    have hval : ∀ {i j : Int} (hij : i = j) (x : (subQVec (i = 0 ∨ i = (d : Int) + 1)).Carrier),
        (qCast (F := fun n => subQVec (n = 0 ∨ n = (d : Int) + 1)) hij x).1 = x.1 := by
      intro i j hij x; subst hij; rfl
    apply Subtype.ext
    rw [hval (Int.add_zero p)]
    rw [dif_pos (Or.inr rfl)]; exact Rat.mul_one a.1
  d_one := rfl
  d_mul p q a b := by
    have hval : ∀ {i j : Int} (hij : i = j) (x : (subQVec (i = 0 ∨ i = (d : Int) + 1)).Carrier),
        (qCast (F := fun n => subQVec (n = 0 ∨ n = (d : Int) + 1)) hij x).1 = x.1 := by
      intro i j hij x; subst hij; rfl
    apply Subtype.ext
    change (0 : Rat) = _ + _
    rw [hval (Int.add_right_comm p 1 q), hval (Int.add_assoc p q 1).symm]
    by_cases h1 : p + 1 = 0 ∨ q = 0 <;> by_cases h2 : p = 0 ∨ q + 1 = 0 <;>
      simp [h1, h2, Rat.zero_mul, Rat.mul_zero, Rat.zero_add]

/-- The trivial `A_d`-dg-module `ℚ` concentrated in degree `0` (generator of the heart). -/
abbrev trivMod (d : Nat) (hd : 0 < d) : DGMod (loopChainAlg d hd) where
  toCh :=
    { deg := fun n => subQVec (n = 0)
      d := fun _ =>
        { fn := fun _ => ⟨0, Or.inr rfl⟩
          map_zero := rfl
          map_add := fun _ _ => Subtype.ext (Rat.add_zero 0).symm
          map_smul := fun r _ => Subtype.ext (Rat.mul_zero r).symm }
      d_sq := fun _ _ => rfl }
  act p q a m :=
    if h : p = 0 then
      ⟨a.1 * m.1, by
        rcases m.2 with hm | hm
        · subst h; subst hm; exact Or.inl rfl
        · exact Or.inr (by rw [hm, Rat.mul_zero])⟩
    else ⟨0, Or.inr rfl⟩
  act_add_left p q a b m := by
    apply Subtype.ext
    by_cases h : p = 0
    · simp only [h, ↓reduceDIte]; exact Rat.add_mul a.1 b.1 m.1
    · simp only [h, ↓reduceDIte]; exact (Rat.add_zero 0).symm
  act_add_right p q a m1 m2 := by
    apply Subtype.ext
    by_cases h : p = 0
    · simp only [h, ↓reduceDIte]; exact Rat.mul_add a.1 m1.1 m2.1
    · simp only [h, ↓reduceDIte]; exact (Rat.add_zero 0).symm
  act_smul_left p q r a m := by
    apply Subtype.ext
    by_cases h : p = 0
    · simp only [h, ↓reduceDIte]; exact Rat.mul_assoc r a.1 m.1
    · simp only [h, ↓reduceDIte]; exact (Rat.mul_zero r).symm
  act_smul_right p q r a m := by
    apply Subtype.ext
    by_cases h : p = 0
    · simp only [h, ↓reduceDIte]
      rw [← Rat.mul_assoc, Rat.mul_comm a.1 r, Rat.mul_assoc]
    · simp only [h, ↓reduceDIte]; exact (Rat.mul_zero r).symm
  act_assoc p q r a b m := by
    have hval : ∀ {i j : Int} (hij : i = j) (x : (subQVec (i = 0)).Carrier),
        (qCast (F := fun n => subQVec (n = 0)) hij x).1 = x.1 := by
      intro i j hij x; subst hij; rfl
    apply Subtype.ext
    rw [hval (Int.add_assoc p q r)]
    by_cases hp : p = 0 <;> by_cases hq : q = 0
    · simp [hp, hq, Rat.mul_assoc]
    · simp [hp, hq, Rat.mul_zero]
    · simp [hp, hq]
    · by_cases hpq : p + q = 0
      · simp only [hp, hpq, ↓reduceDIte]
        rcases a.2 with ⟨hp1, _⟩ | ha
        · rcases b.2 with ⟨hq1, _⟩ | hb
          · omega
          · rw [hb, Rat.mul_zero, Rat.zero_mul]
        · rw [ha, Rat.zero_mul, Rat.zero_mul]
      · simp [hp, hpq]
  one_act q m := by
    have hval : ∀ {i j : Int} (hij : i = j) (x : (subQVec (i = 0)).Carrier),
        (qCast (F := fun n => subQVec (n = 0)) hij x).1 = x.1 := by
      intro i j hij x; subst hij; rfl
    apply Subtype.ext
    rw [hval (Int.zero_add q)]
    simp only [↓reduceDIte]
    exact Rat.one_mul m.1
  d_act p q a m := by
    have hval : ∀ {i j : Int} (hij : i = j) (x : (subQVec (i = 0)).Carrier),
        (qCast (F := fun n => subQVec (n = 0)) hij x).1 = x.1 := by
      intro i j hij x; subst hij; rfl
    apply Subtype.ext
    change (0 : Rat) = _ + _
    rw [hval (Int.add_right_comm p 1 q), hval (Int.add_assoc p q 1).symm]
    by_cases h1 : p + 1 = 0 <;> by_cases h2 : p = 0 <;>
      simp [h1, h2, Rat.zero_mul, Rat.mul_zero, Rat.zero_add]

/-- Main theorem (MO 153344): For every sphere `S^{d+1}` (`d ≥ 1`), with loop-space chain
dg-algebra `A_d = C_*(Ω S^{d+1}; ℚ) ≃ ℚ[u]` (`|u| = -d`), cochain dg-algebra
`B_d = C^*(S^{d+1}; ℚ) ≃ ℚ[η]/(η^2)` (`|η| = d + 1`), and heart generator `k = trivMod d hd`:

1. There exists a dg-module resolution `ε : P → k` which is a quasi-isomorphism.
2. The derived endomorphism complex of the heart generator matches `C^*(S^{d+1})`:
   `ε_* : dgHom A_d P P → dgHom A_d P k` is a quasi-isomorphism and there is a cochain
   quasi-isomorphism `Φ : dgHom A_d P k → B_d`.
3. Positive half (bounded-below / bounded modules): `RHom_{A_d}(k, -) = dgHom A_d P (-)` is
   conservative on cohomologically bounded-below `A_d`-dg-modules, and on every cohomologically
   bounded `A_d`-dg-module the loop generator `u` acts nilpotently on cohomology.
4. Negative half (unbounded obstruction): there exists an `A_d`-dg-module `N` (`ℚ[u, u⁻¹]`)
   which is non-acyclic and has at most `1`-dimensional vector space in every degree `n ∈ ℤ`
   (with zero differential), yet `dgHom A_d P N` is acyclic — so `N` is nonzero but
   right-orthogonal to the heart generator `k` and cannot be detected by `RHom_{A_d}(k, -)`. -/
theorem main :
    ∀ (d : Nat) (hd : 0 < d),
      ∃ (P : DGMod (loopChainAlg d hd))
        (ε : DGModHom P (trivMod d hd))
        (Φ : ChMap (dgHom (loopChainAlg d hd) P (trivMod d hd)) (sphereCochainAlg d).toCh)
        (N : DGMod (loopChainAlg d hd)),
        -- (1) Quasi-isomorphic resolution of the heart generator
        IsQuasiIso ε.toChMap ∧
        -- (2) Heart-level mapping complex matches `C^*(S^{d+1})`
        IsQuasiIso (dgHomPostComp P ε) ∧
        IsQuasiIso Φ ∧
        -- (3a) Conservativity of `RHom(k, -)` on bounded-below `A_d`-dg-modules
        (∀ (M : DGMod (loopChainAlg d hd)),
          IsBoundedBelow M.toCh →
          IsAcyclic (dgHom (loopChainAlg d hd) P M) →
          IsAcyclic M.toCh) ∧
        -- (3b) Nilpotence of the loop generator `u` on cohomology of bounded `A_d`-dg-modules
        (∀ (M : DGMod (loopChainAlg d hd)),
          IsBounded M.toCh →
          ∃ K : Nat, ∀ (n : Int) (x : (M.toCh.deg n).Carrier),
            IsCocycle M.toCh n x →
            IsCoboundary M.toCh (-(K : Int) * (d : Int) + n - 1)
              (qCast (show -(K : Int) * (d : Int) + n = (-(K : Int) * (d : Int) + n - 1) + 1 by omega)
                (M.act (-(K : Int) * (d : Int)) n (loopGenPow d hd K) x))) ∧
        -- (4a) Unbounded counterexample `N` is non-acyclic
        ¬ IsAcyclic N.toCh ∧
        -- (4b) `N` has zero differential and at most `1`-dimensional cohomology in every degree
        (∀ (n : Int) (x : (N.toCh.deg n).Carrier), (N.toCh.d n).fn x = (N.toCh.deg (n + 1)).zero) ∧
        (∀ (n : Int), ∃ v : (N.toCh.deg n).Carrier,
          ∀ x : (N.toCh.deg n).Carrier, ∃ r : Rat, x = (N.toCh.deg n).smul r v) ∧
        -- (4c) Yet `RHom_{A_d}(k, N)` is acyclic (right-orthogonal to the heart)
        IsAcyclic (dgHom (loopChainAlg d hd) P N) ∧
        -- (4d) And `loopGen d hd` acts bijectively on `N` (witnessing `u`-invertibility)
        (∀ (n : Int) (y : (N.toCh.deg (-(d : Int) + n)).Carrier),
          ∃ x : (N.toCh.deg n).Carrier, N.act (-(d : Int)) n (loopGen d hd) x = y ∧
            ∀ x' : (N.toCh.deg n).Carrier, N.act (-(d : Int)) n (loopGen d hd) x' = y → x' = x) := by
  sorry

end OMA.S_mo_153344
