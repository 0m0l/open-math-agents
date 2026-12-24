import Mathlib.Init

namespace OMA.S_mo_507226

/-- A vector space over the two-element field F_2. -/
structure F2Space where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_self : ∀ a, add a a = zero

/-- An F_2-linear map between F_2-vector spaces. -/
structure F2LinearMap (V W : F2Space) where
  toFun : V.Carrier → W.Carrier
  map_zero : toFun V.zero = W.zero
  map_add : ∀ a b, toFun (V.add a b) = W.add (toFun a) (toFun b)

/-- A 3-step filtered multicomplex (V, d_0, d_1, d_2) over F_2 whose total differential
D = d_0 + d_1 + d_2 satisfies the homogeneous components of D^2 = 0. -/
structure Multicomplex where
  space : F2Space
  d0 : F2LinearMap space space
  d1 : F2LinearMap space space
  d2 : F2LinearMap space space
  d0_sq : ∀ x, d0.toFun (d0.toFun x) = space.zero
  d0_d1 : ∀ x, space.add (d0.toFun (d1.toFun x)) (d1.toFun (d0.toFun x)) = space.zero
  d0_d2_d1_sq : ∀ x,
    space.add (space.add (d0.toFun (d2.toFun x)) (d1.toFun (d1.toFun x)))
      (d2.toFun (d0.toFun x)) = space.zero
  d1_d2 : ∀ x, space.add (d1.toFun (d2.toFun x)) (d2.toFun (d1.toFun x)) = space.zero
  d2_sq : ∀ x, d2.toFun (d2.toFun x) = space.zero

/-- Total differential D = d_0 + d_1 + d_2 of a multicomplex. -/
def totalDiffFun (C : Multicomplex) (x : C.space.Carrier) : C.space.Carrier :=
  C.space.add (C.space.add (C.d0.toFun x) (C.d1.toFun x)) (C.d2.toFun x)

/-- Membership in the kernel of a linear endomorphism. -/
def InKer (V : F2Space) (d : F2LinearMap V V) (x : V.Carrier) : Prop :=
  d.toFun x = V.zero

/-- Membership in the image of a linear endomorphism. -/
def InIm (V : F2Space) (d : F2LinearMap V V) (x : V.Carrier) : Prop :=
  ∃ y, d.toFun y = x

/-- The E_1-page H(C, d_0) = ker(d_0) / im(d_0) of a multicomplex. -/
def E1Page (C : Multicomplex) : Type :=
  Quot (fun (a b : {x // InKer C.space C.d0 x}) =>
    InIm C.space C.d0 (C.space.add a.val b.val))

/-- An E_2-cycle: x ∈ ker(d_0) such that d_1(x) ∈ im(d_0). -/
def IsE2Cycle (C : Multicomplex) (x : C.space.Carrier) : Prop :=
  InKer C.space C.d0 x ∧ InIm C.space C.d0 (C.d1.toFun x)

/-- An E_2-boundary: x = d_0(v) + d_1(u) for some u ∈ ker(d_0) and v ∈ C. -/
def IsE2Boundary (C : Multicomplex) (x : C.space.Carrier) : Prop :=
  ∃ u v, InKer C.space C.d0 u ∧ C.space.add (C.d0.toFun v) (C.d1.toFun u) = x

/-- The E_2-page Z_2(C) / B_2(C) = H(E_1(C), d_1) of a multicomplex. -/
def E2Page (C : Multicomplex) : Type :=
  Quot (fun (a b : {x // IsE2Cycle C x}) =>
    IsE2Boundary C (C.space.add a.val b.val))

/-- The abutment E_∞ = H(C, d_0 + d_1 + d_2) of a multicomplex. -/
def EInfPage (C : Multicomplex) : Type :=
  Quot (fun (a b : {x // totalDiffFun C x = C.space.zero}) =>
    ∃ y, totalDiffFun C y = C.space.add a.val b.val)

/-- A filtered chain map F = f_0 + f_1 + f_2 between 3-step multicomplexes satisfying
the homogeneous components of D_B ∘ F = F ∘ D_A. -/
structure FilteredMap (A B : Multicomplex) where
  f0 : F2LinearMap A.space B.space
  f1 : F2LinearMap A.space B.space
  f2 : F2LinearMap A.space B.space
  comm0 : ∀ x, B.d0.toFun (f0.toFun x) = f0.toFun (A.d0.toFun x)
  comm1 : ∀ x,
    B.space.add (B.d0.toFun (f1.toFun x)) (B.d1.toFun (f0.toFun x)) =
    B.space.add (f0.toFun (A.d1.toFun x)) (f1.toFun (A.d0.toFun x))
  comm_tot : ∀ x,
    totalDiffFun B (B.space.add (B.space.add (f0.toFun x) (f1.toFun x)) (f2.toFun x)) =
    B.space.add (B.space.add (f0.toFun (totalDiffFun A x)) (f1.toFun (totalDiffFun A x)))
      (f2.toFun (totalDiffFun A x))

/-- Total underlying map F_tot = f_0 + f_1 + f_2 of a filtered chain map. -/
def filteredTotal {A B : Multicomplex} (F : FilteredMap A B) (x : A.space.Carrier) : B.space.Carrier :=
  B.space.add (B.space.add (F.f0.toFun x) (F.f1.toFun x)) (F.f2.toFun x)

/-- A filtered isomorphism between two multicomplexes. -/
def FilteredIso (A B : Multicomplex) : Prop :=
  ∃ (F : FilteredMap A B) (G : FilteredMap B A),
    (∀ x, G.f0.toFun (F.f0.toFun x) = x) ∧
    (∀ y, F.f0.toFun (G.f0.toFun y) = y) ∧
    (∀ x, filteredTotal G (filteredTotal F x) = x) ∧
    (∀ y, filteredTotal F (filteredTotal G y) = y)

/-- Existence of a bijection between two types. -/
def TypeBijection (α β : Type) : Prop :=
  ∃ (fwd : α → β) (bwd : β → α), (∀ a, bwd (fwd a) = a) ∧ (∀ b, fwd (bwd b) = b)

/-- Core spectral sequence theorem for filtered F_2-multicomplexes (modeling Beier's lift of
Szabó's Z_2 spectral sequence from odd Khovanov homology):
1. The total differential D = d_0 + d_1 + d_2 squares to zero, and d_1 preserves ker(d_0),
   preserves im(d_0), and maps ker(d_0) into im(d_0) under d_1^2 (inducing a square-zero
   differential on E_1).
2. Any filtered isomorphism induces bijections on E_1, E_2, and the abutment E_∞.
3. The intermediate spectral sequence page E_2 is strictly stronger than E_1 and E_∞ combined:
   there exist multicomplexes X, Y with non-trivial d_0 having bijective E_1-pages and bijective
   abutments E_∞, yet non-bijective E_2-pages (hence not filtered-isomorphic). -/
theorem main :
    (∀ C : Multicomplex,
      (∀ x, totalDiffFun C (totalDiffFun C x) = C.space.zero) ∧
      (∀ x, InKer C.space C.d0 x → InKer C.space C.d0 (C.d1.toFun x)) ∧
      (∀ x, InIm C.space C.d0 x → InIm C.space C.d0 (C.d1.toFun x)) ∧
      (∀ x, InKer C.space C.d0 x → InIm C.space C.d0 (C.d1.toFun (C.d1.toFun x)))) ∧
    (∀ A B : Multicomplex, FilteredIso A B →
      TypeBijection (E1Page A) (E1Page B) ∧
      TypeBijection (E2Page A) (E2Page B) ∧
      TypeBijection (EInfPage A) (EInfPage B)) ∧
    (∃ X Y : Multicomplex,
      (∃ x, X.d0.toFun x ≠ X.space.zero) ∧
      (∃ y, Y.d0.toFun y ≠ Y.space.zero) ∧
      TypeBijection (E1Page X) (E1Page Y) ∧
      TypeBijection (EInfPage X) (EInfPage Y) ∧
      ¬ TypeBijection (E2Page X) (E2Page Y) ∧
      ¬ FilteredIso X Y) := by
  sorry

end OMA.S_mo_507226
