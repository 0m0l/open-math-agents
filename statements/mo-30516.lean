import Mathlib

/-!
# Computing Tor for the two truncations of a graded ring

Source: https://mathoverflow.net/questions/30516

Write I for the ideal of elements supported in degrees strictly greater than n.
The truncations in the question are R/I and I. Resolve the left module I:
at each step take the free module on all homogeneous elements of the current
kernel, placing each generator in its own degree. The differential sends a
generator to that kernel element in the preceding free module.

In internal degree d, a generator of degree k has coefficients in R_(d-k)
when k ≤ d. Tensoring a free shift on the left with the right module R/I
replaces each coefficient by its class modulo I. Thus in degree d one can
delete the entire coordinate when d-k > n, and retain it unchanged otherwise.
The resulting differentials are obtained by applying the original matrix
and deleting the same coordinates in its target. Taking cycles modulo
boundaries of these explicit groups computes every Tor group, including Tor_0.
The ring need not be commutative, and may have nonzero components in
arbitrarily high degrees.

The reference Tor complex is defined separately, using the universal
balanced tensor product with R/I. Its homogeneous pieces and those of
the free resolution are internal direct sums. The comparison sends each
retained coefficient to its tensor class.
-/

noncomputable section

universe u

namespace OMA.S_mo_30516

open scoped BigOperators

variable {R : Type u} [Ring R]

/-- The additive group of coefficients of degree d in a shift by k. -/
def shifted (G : ℕ → AddSubgroup R) (k d : ℕ) : AddSubgroup R :=
  if k ≤ d then G (d - k) else ⊥

/-- The degree d part of the free module on generators of degrees given by deg. -/
def freePiece (G : ℕ → AddSubgroup R) {X : Type u} (deg : X → ℕ) (d : ℕ) :
    AddSubgroup (X →₀ R) where
  carrier := {f | ∀ a, f a ∈ shifted G (deg a) d}
  zero_mem' := fun _ => AddSubgroup.zero_mem _
  add_mem' := fun hf hg a => AddSubgroup.add_mem _ (hf a) (hg a)
  neg_mem' := fun hf a => AddSubgroup.neg_mem _ (hf a)

/-- A module and its prescribed homogeneous subgroups. -/
structure Pieces (R : Type u) [Ring R] where
  carrier : Type u
  [addGroup : AddCommGroup carrier]
  [module : Module R carrier]
  grade : ℕ → AddSubgroup carrier

instance (M : Pieces R) : AddCommGroup M.carrier := M.addGroup

instance (M : Pieces R) : Module R M.carrier := M.module

/-- The generators for one step, tagged by their internal degrees. -/
abbrev Gen (M : Pieces R) := Σ d, M.grade d

/-- The free module at a single step. -/
def free (G : ℕ → AddSubgroup R) (M : Pieces R) : Pieces R where
  carrier := Gen M →₀ R
  grade := freePiece G Sigma.fst

/-- The evaluation map sends the generator for a homogeneous element to that element. -/
def eval (M : Pieces R) : (Gen M →₀ R) →ₗ[R] M.carrier :=
  Finsupp.linearCombination R (fun a => a.2.1)

/-- The graded kernel of evaluation, with the inherited pieces. -/
def next (G : ℕ → AddSubgroup R) (M : Pieces R) : Pieces R where
  carrier := LinearMap.ker (eval M)
  grade d := (freePiece G (fun a : Gen M => a.1) d).comap (LinearMap.ker (eval M)).subtype.toAddMonoidHom

/-- Iterate the kernel construction, beginning with the second truncation. -/
def step (G : ℕ → AddSubgroup R) (M : Pieces R) : ℕ → Pieces R
  | 0 => M
  | i + 1 => next G (step G M i)

/-- The free module in homological degree i. -/
abbrev P (G : ℕ → AddSubgroup R) (M : Pieces R) (i : ℕ) := Gen (step G M i) →₀ R

/-- The differential from the free module in degree i+1 to degree i. -/
def differential (G : ℕ → AddSubgroup R) (M : Pieces R) (i : ℕ) :
    P G M (i + 1) →ₗ[R] P G M i :=
  (LinearMap.ker (eval (step G M i))).subtype.comp (eval (next G (step G M i)))

/-- A finite sum with the specified coordinate window retained. -/
def keep {X : Type u} (deg : X → ℕ) (n d : ℕ) : (X →₀ R) →+ (X →₀ R) where
  toFun f := f.filter (fun a => d - deg a ≤ n)
  map_zero' := by ext a; simp [Finsupp.filter_apply]
  map_add' := by
    intro f g
    ext a
    simp only [Finsupp.filter_apply, Finsupp.add_apply]
    split <;> simp

/-- The ideal of terms of degree greater than n. -/
def tail (G : ℕ → AddSubgroup R) [GradedRing G] (n : ℕ) : Ideal R :=
  Ideal.span {r | ∃ k > n, r ∈ G k}

/-- The pieces of the second truncation. -/
def high (G : ℕ → AddSubgroup R) [GradedRing G] (n : ℕ) : Pieces R where
  carrier := tail G n
  grade d := (G d).comap (tail G n).subtype.toAddMonoidHom

/-- The untruncated term in homological degree i and internal degree d. -/
def term (G : ℕ → AddSubgroup R) (M : Pieces R) (i d : ℕ) :
    AddSubgroup (P G M i) :=
  freePiece G (fun a : Gen (step G M i) => a.1) d

/-- Coefficient reduction in the chosen bidegree. -/
def cut (G : ℕ → AddSubgroup R) (M : Pieces R) (n i d : ℕ) :
    P G M i →+ P G M i :=
  keep (fun a : Gen (step G M i) => a.1) n d

/-- The degree d part after tensoring with the first truncation. -/
def surviving (G : ℕ → AddSubgroup R) (M : Pieces R) (n i d : ℕ) :
    AddSubgroup (P G M i) :=
  term G M i d ⊓ (cut G M n i d).eqLocus (AddMonoidHom.id _)

/-- Apply the differential and remove coefficients that vanish after tensoring. -/
def reducedDiff (G : ℕ → AddSubgroup R) (M : Pieces R) (n i d : ℕ) :
    P G M (i + 1) →+ P G M i :=
  (cut G M n i d).comp (differential G M i).toAddMonoidHom

/-- In a free term, the tensor relations with R/I kill exactly the coefficients in I. -/
def coefficientKernel (G : ℕ → AddSubgroup R) [GradedRing G] (M : Pieces R) (n i d : ℕ) :
    AddSubgroup (term G M i d) where
  carrier := {x | ∀ a, x.1 a ∈ tail G n}
  zero_mem' := fun _ => (tail G n).zero_mem
  add_mem' := fun hx hy a => (tail G n).add_mem (hx a) (hy a)
  neg_mem' := fun hx a => (tail G n).neg_mem (hx a)

/-- Cycles in the reduced complex, including the entire zeroth term. -/
def cycles (G : ℕ → AddSubgroup R) (M : Pieces R) (n d : ℕ) :
    (i : ℕ) → AddSubgroup (P G M i)
  | 0 => surviving G M n 0 d
  | i + 1 => surviving G M n (i + 1) d ⊓ (reducedDiff G M n i d).ker

/-- Boundaries in the reduced complex. -/
def boundaries (G : ℕ → AddSubgroup R) (M : Pieces R) (n i d : ℕ) :
    AddSubgroup (P G M i) :=
  (surviving G M n (i + 1) d).map (reducedDiff G M n i d)

/-- The output group in homological degree i and internal degree d. -/
abbrev computed (G : ℕ → AddSubgroup R) [GradedRing G] (n i d : ℕ) : Type u :=
  let M := high G n
  let Z := cycles G M n d i
  Z ⧸ (boundaries G M n i d).comap Z.subtype

/-- The relations imposed on a left module by tensoring with the right module R/J. -/
def tensorRelations (J : Ideal R) (L : Type u) [AddCommGroup L] [Module R L] :
    AddSubgroup L :=
  AddSubgroup.closure {z | ∃ r ∈ J, ∃ x : L, r • x = z}

/-- A model of the balanced tensor product of the right module R/J with L. -/
abbrev QuotientTensor (J : Ideal R) (L : Type u) [AddCommGroup L] [Module R L] :=
  L ⧸ tensorRelations J L

/-- The map sending x to the pure tensor of 1 modulo J with x. -/
def tensorMk (J : Ideal R) (L : Type u) [AddCommGroup L] [Module R L] :
    L →+ QuotientTensor J L :=
  QuotientAddGroup.mk' _

/-- The right truncation, as an additive quotient. -/
abbrev RightTruncation (J : Ideal R) := R ⧸ J.toAddSubgroup

/-- The quotient map for the right truncation. -/
def rightMk (J : Ideal R) : R →+ RightTruncation J :=
  QuotientAddGroup.mk' _

private def pureFromR (J : Ideal R) (L : Type u) [AddCommGroup L] [Module R L] :
    R →+ L →+ QuotientTensor J L where
  toFun r := (tensorMk J L).comp
    { toFun := fun x => r • x
      map_zero' := smul_zero r
      map_add' := smul_add r }
  map_zero' := by ext x; simp [zero_smul]
  map_add' := by intro r s; ext x; simp [add_smul]

/-- The canonical biadditive map from the truncation and the left module. -/
def tensorPure (J : Ideal R) (L : Type u) [AddCommGroup L] [Module R L] :
    RightTruncation J →+ L →+ QuotientTensor J L :=
  QuotientAddGroup.lift J.toAddSubgroup (pureFromR J L) (by
    intro r hr
    ext x
    change tensorMk J L (r • x) = 0
    exact (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure ⟨r, hr, x, rfl⟩))

/--
The universal property of the balanced tensor product. The right action on
R/J is expressed on representatives: the class of r acted on by s is the
class of r * s.
-/
def IsQuotientTensor (J : Ideal R) (L : Type u) [AddCommGroup L] [Module R L] : Prop :=
  (∀ (r s : R) (x : L),
    tensorPure J L (rightMk J (r * s)) x = tensorPure J L (rightMk J r) (s • x)) ∧
  (∀ (A : Type u) [AddCommGroup A] (b : RightTruncation J →+ L →+ A),
    (∀ (r s : R) (x : L), b (rightMk J (r * s)) x = b (rightMk J r) (s • x)) →
    ∃! f : QuotientTensor J L →+ A, ∀ q x, f (tensorPure J L q x) = b q x)

/-- The map on tensor products induced by an R-linear map on the second argument. -/
def tensorMap (J : Ideal R) {L K : Type u}
    [AddCommGroup L] [Module R L] [AddCommGroup K] [Module R K]
    (f : L →ₗ[R] K) : QuotientTensor J L →+ QuotientTensor J K :=
  QuotientAddGroup.lift _ ((tensorMk J K).comp f.toAddMonoidHom) (by
    rw [tensorRelations, AddSubgroup.closure_le]
    rintro _ ⟨r, hr, x, rfl⟩
    change tensorMk J K (f (r • x)) = 0
    rw [map_smul]
    exact (QuotientAddGroup.eq_zero_iff _).mpr
      (AddSubgroup.subset_closure ⟨r, hr, f x, rfl⟩))

/-- A homogeneous piece of (R/J) tensored with the free resolution of the tail. -/
def tensorTerm (G : ℕ → AddSubgroup R) [GradedRing G] (n i d : ℕ) :
    AddSubgroup (QuotientTensor (tail G n) (P G (high G n) i)) :=
  (term G (high G n) i d).map (tensorMk (tail G n) _)

/-- The subgroup generated by pure tensors of total internal degree d. -/
def homogeneousTensorSpan (G : ℕ → AddSubgroup R) [GradedRing G] (n i d : ℕ) :
    AddSubgroup (QuotientTensor (tail G n) (P G (high G n) i)) :=
  AddSubgroup.closure {z | ∃ a b : ℕ, a + b = d ∧
    ∃ r ∈ G a, ∃ x ∈ term G (high G n) i b,
      tensorPure (tail G n) _ (rightMk (tail G n) r) x = z}

/-- A differential of (R/J) tensored with the free resolution of the tail. -/
def tensorDiff (G : ℕ → AddSubgroup R) [GradedRing G] (n i : ℕ) :
    QuotientTensor (tail G n) (P G (high G n) (i + 1)) →+
      QuotientTensor (tail G n) (P G (high G n) i) :=
  tensorMap (tail G n) (differential G (high G n) i)

/-- Cycles of the tensor complex in the specified bidegree. -/
def tensorCycles (G : ℕ → AddSubgroup R) [GradedRing G] (n d : ℕ) :
    (i : ℕ) → AddSubgroup (QuotientTensor (tail G n) (P G (high G n) i))
  | 0 => tensorTerm G n 0 d
  | i + 1 => tensorTerm G n (i + 1) d ⊓ (tensorDiff G n i).ker

/-- Boundaries of the tensor complex in the specified bidegree. -/
def tensorBoundaries (G : ℕ → AddSubgroup R) [GradedRing G] (n i d : ℕ) :
    AddSubgroup (QuotientTensor (tail G n) (P G (high G n) i)) :=
  (tensorTerm G n (i + 1) d).map (tensorDiff G n i)

/--
The internal degree d part of Tor_i^R(R/J, J), with J the tail above n,
defined by the graded free resolution of J and the balanced tensor product.
-/
abbrev gradedTor (G : ℕ → AddSubgroup R) [GradedRing G] (n i d : ℕ) : Type u :=
  let Z := tensorCycles G n d i
  Z ⧸ (tensorBoundaries G n i d).comap Z.subtype

/-- Coefficient deletion computes all the homogeneous groups of Tor. -/
theorem main :
    ∀ {R : Type u} [Ring R] (G : ℕ → AddSubgroup R) [GradedRing G] (n : ℕ),
    let M := high G n
    let F := term G M
    let J := tail G n
    (∀ r : R, r ∈ J ↔ ∀ d ≤ n, GradedRing.proj G d r = 0) ∧
    J.IsTwoSided ∧
    (∀ i d, Set.SurjOn (eval (step G M i)) (F i d) ((step G M i).grade d)) ∧
    (∀ i d, Set.MapsTo (eval (step G M i)) (F i d) ((step G M i).grade d)) ∧
    (∀ i d x, x ∈ F i d →
      ((eval (step G M i)) x = 0 ↔
        ∃ y ∈ F (i + 1) d, differential G M i y = x)) ∧
    (∀ i d (x : P G M i), x ∈ F i d →
      (cut G M n i d x = 0 ↔ ∀ a, x a ∈ J)) ∧
    (∀ i d (x : P G M (i + 1)), x ∈ F (i + 1) d →
      reducedDiff G M n i d (cut G M n (i + 1) d x) = reducedDiff G M n i d x) ∧
    (∀ i d, Set.SurjOn (cut G M n i d) (F i d) (surviving G M n i d)) ∧
    (∀ i d, Set.MapsTo (cut G M n i d) (F i d) (surviving G M n i d)) ∧
    (∀ i d, boundaries G M n i d ≤ cycles G M n d i) ∧
    (∀ i d, ∃ e : (F i d ⧸ coefficientKernel G M n i d) ≃+ surviving G M n i d,
      ∀ x : F i d, (e (QuotientAddGroup.mk x)).1 = cut G M n i d x.1) ∧
    DirectSum.IsInternal M.grade ∧
    (∀ i, DirectSum.IsInternal (F i)) ∧
    (∀ i d, Set.MapsTo (differential G M i) (F (i + 1) d) (F i d)) ∧
    (∀ (L : Type u) [AddCommGroup L] [Module R L], IsQuotientTensor J L) ∧
    (∀ i, DirectSum.IsInternal (tensorTerm G n i)) ∧
    (∀ i d, tensorTerm G n i d = homogeneousTensorSpan G n i d) ∧
    (∀ i d, Set.MapsTo (tensorDiff G n i) (tensorTerm G n (i + 1) d) (tensorTerm G n i d)) ∧
    (∀ i d, tensorBoundaries G n i d ≤ tensorCycles G n d i) ∧
    (∀ i d, ∃ e : computed G n i d ≃+ gradedTor G n i d,
      ∀ x : cycles G M n d i, ∃ hx : tensorMk J _ x.1 ∈ tensorCycles G n d i,
        e (QuotientAddGroup.mk x) = QuotientAddGroup.mk
          (⟨tensorMk J _ x.1, hx⟩ : tensorCycles G n d i)) := by sorry

end OMA.S_mo_30516
