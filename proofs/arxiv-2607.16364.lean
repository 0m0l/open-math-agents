import OMAStatements.S_arxiv_2607_16364
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# The optimal second Chern class filtration for simple bundles

Source: https://arxiv.org/abs/2607.16364
Credit: @Cameron-Lyons

We prove Conjecture 1.2 of Mongardi, Pacienza and Pertusi (MPP), in the
complex setting of that paper. In fact the effective cycle of degree
2(d(v)−1) can be taken to consist of opposite pairs. The argument does
not require their Conjecture 4.8. The key change to the construction in
MPP §5 is to vary the individual degree-zero line bundles in the source
of evaluation. A triangular isogeny kills the entire quadratic correction
in the integral Chow group. The support of the degeneracy cycle then
remembers the parameters up to finite ambiguity.

Here are the geometric details and the precise dictionary for the
generic-point formulation below. We use additive notation for divisors,
points of the dual and Chow classes. Write σz = z + ιz with ι induced
by inversion. Let F₀ be the given simple bundle on A, of rank r = n+1.

1. Curves and twists. Call a point x good if [x]+[−x] = 2[0] in CH₀(A).
There is a symmetric ample divisor M supported on good curves, and the
union of good curves is dense (compare MPP Remark 2.2 and Lemma 4.3).
For clarity these facts also follow as follows. If A is simple use an
isogeny from a genus-two Jacobian (see e.g. Masser–Zannier, §2,
https://doi.org/10.4171/JEMS/560). One obtains this by passing to a
principal polarization and using the classification of principally
polarized surfaces. Embed the curve using a Weierstrass base point.
Its image consists of good points by the hyperelliptic pencil and
proper pushforward. The image is ample since its stabilizer is finite.
Its multiplication images are still good and infinitely many are
distinct: their degrees against an ample divisor grow quadratically up
to the degree of the restricted multiplication map, bounded by the
size of the finite stabilizer (a general point avoids intersections
with all translates by kernel points not stabilizing the curve).

In the nonsimple case take an isogeny from a product of two elliptic
curves. The images of the axes give an ample sum, and translates of one
axis by torsion points on the other are dense and good. Indeed, for p
on the first factor and t torsion on the second, the external product
([p]−[0]) × ([t]−[0]) vanishes by divisibility of the first factor in
degree-zero Chow and torsion of the second. Expand and use the group
law on the elliptic curves. These arguments use integral coefficients.

Put F = F₀(mM) for m large. Write c = c₂(F₀), z = c₂(F), ℓ = c₁(F).
The twisting formula gives z−c as a sum of divisor products with M.
Each is represented by a cycle supported on M. Consequently σz−σc
is an integer multiple of 2[0]. The determinant is still symmetric,
now ample. By uniform Serre vanishing and generation applied to the
Poincaré family over Pic⁰(A), every F ⊗ P⁻¹ for P in Pic⁰(A) is globally
generated with H¹ and H² zero. Serre duality gives Ext¹(F,P) = 0.
Write s = χ(F) = h+1 > 0 and k = deg z. Riemann–Roch and invariance
of the Mukai square under twisting give
  d(v)−1 = ℓ²/2 − r s = k − n s,      s = ℓ²/2 − k
where ℓ² in this numerical formula denotes the intersection number.
This index is nonnegative. Indeed Ext⁰ and Ext² of F with itself have
dimension one, while Ext¹ contains H¹(O_A) as a summand by trace,
so χ(End F) ≤ 0. Rank one is immediate, with c = 0.

2. A square-zero curve in the dual. Take P = Pic⁰(A), C = CH₀(A),
pt(x) = [x], B(p,q) = p·q and H(p) = ℓ·p. Then ιH(p) = −H(p).
Set φ(a) = t_a^*ℓ − ℓ, an isogeny, and τ(a) = t_a^*(ℓ·ℓ) − ℓ·ℓ.
For the sum of points alb : C → A (origin as base point) we have
  τ(a) = 2H(φ(a)) + B(φ(a),φ(a)),     alb(τ(a)) = −deg(ℓ·ℓ) a.
Subtract the identity at −a to see that alb ∘ H has finite fibers.
For a good a, τ(a)+τ(−a) = 0 by applying the relation for [a]+[−a]
to each point in a representative of ℓ·ℓ via translation. Adding the
identities now gives 2B(φ(a),φ(a)) = 0. Thus q = 2φ(a) satisfies
B(q,q) = 0 without dividing by two. Choose an irreducible good curve.
Its image under 2φ is a curve T of such q.

3. Evaluation. Choose n independent general points q_i of T.
For the moment let p_i be ANY distinct integral linear combinations
of the q_i. Set W = ⊕ P_i where P_i is the line bundle with class p_i,
and put PΣ = ∑ p_i. For a general projective choice of one section of
each F ⊗ P_i⁻¹ we obtain
  0 → W → F → I_Z ⊗ det F ⊗ (det W)⁻¹ → 0,
where Z consists of k distinct points. Indeed evaluation onto matrices
in every fiber is surjective by generation. Rank n−1 has codimension
two and is smooth in the determinantal locus, while rank at most n−2
has codimension six and is avoided. Generic smoothness in characteristic
zero gives the transverse reduced degeneracy locus. Locally at a drop
one splits off n−1 identity blocks, leaving two local parameters as a
column, whose cokernel is their ideal. This also proves the stated
description of the quotient, with its twist fixed by the determinant.
Taking Chern classes gives
  [Z] = z − H(PΣ) + Q(p),
  Q(p) = ∑ p_i² + ∑_{i<j} p_i·p_j.
Indeed c₂(W) is the sum of cross terms and the rank-one quotient has
first class ℓ−PΣ and second class [Z]. All p_i are numerically trivial,
so the length is k as asserted.

4. Orthogonalization and recovery. Recursively transform the n inputs.
Starting with no entries, on adding a first input b to a list of length
m with outputs u_i, use the new list
  (−(m+1)b, u_1+b, ..., u_m+b).
Every step has finite fibers by finiteness of integer multiplication.
The outputs are distinct for independent inputs. When b² = 0, translating
the m entries by b adds (m+1)b·∑u_i to Q. The first new entry cancels
exactly this term. Thus Q(p) = 0 integrally for the chosen outputs and
σ[Z] = σz throughout this family.

For a given reduced Z, the sum of its points determines alb(H(PΣ))
and hence leaves only finitely many choices for PΣ. For fixed PΣ and Z
the quotient target is fixed up to isomorphism. Applying Hom(F,−) to
the sequence, Ext¹(F,W) = 0 shows that any other quotient map to that
target lifts through an endomorphism of F. Simplicity makes it a scalar.
Its kernel therefore recovers the unordered line bundles and their
projective sections: a nonzero map from a degree-zero line B₀ to F
killed by the quotient factors through W. Nonisomorphic degree-zero
lines have zero Hom, and each summand occurs once. This proves the
claimed recovery and accounts for the entire dimension
  n dim T + n (s−1) = n s
of the family, without any subtraction for a positive-dimensional fiber.

5. The formal generic-point argument. Work over Ω = ℂ, choosing a
countable algebraically closed field of definition K for the data above
and G = Aut(Ω/K). Take the q_i jointly generic on T, with t a nonconstant
rational function on T, extended by zero off its domain. They satisfy
IndependentPoints by finiteness of nonzero integer multiplication. Fix
bases for the section spaces on a finite stratification of the dual
defined over K, using cohomology and base change for the Poincaré family.
Normalize the first coefficient of each section to one. Choose the n h
remaining coefficients independently transcendental over K(q_i : all i).
Together with t(q_i) these are the independent coordinates in coords.
These same coefficients are general for every distinct tuple p in the
generated subgroup since it is defined over K(q_i : all i).

In a rational frame over the function field L let col be the vector of
such a section at the generic point, using a rational frame for its
degree-zero line. Order the k points of Z as x. For every conjugate take
the generic quotient row π, using common identifications and frames when
the quotient targets coincide. The three clauses of Evaluation are now
the Chern class identity, the description of maps from degree-zero lines
into the kernel, and lifting through an endomorphism as above. The set E
is the image of the global endomorphisms in rational coordinates. Neither
finite recovery nor a dimension bound is assumed. The proof below gives
finite orbit of all n s scalar parameters under the stabilizer of x.
They are therefore algebraic over K(x): a transcendental element has
infinite orbit, by extending a transcendence basis. The locus of x over
K has dimension at least n s.

6. Why the orbit criterion applies. For any tuple in ConstantClass all
its K-conjugates have the same symmetrized class. This holds on its
entire irreducible locus over K after base change to ℂ. Indeed conjugates
exhaust the K-generic points, whose complement is a countable union of
proper closed sets. Rational equivalence to a fixed effective cycle is a
countable union of closed conditions on a symmetric product (the usual
Chow parameterization of rational equivalences with specialization).
Use uncountability. The finite map to the symmetric product preserves
dimension, so MPP Theorem 4.4 applies to a closed subvariety of dimension
m when the locus has dimension at least m.

Here is also a direct verification of the opposite-pair version used
in InFiltration, following Voisin's orbit method. On an irreducible
m-dimensional subvariety of A^k with constant symmetrized sum, take a
nonconstant coordinate. If its image is a curve, intersect it with the
good ample divisor and fix a good value. The remaining coordinates in
that fiber have dimension at least m−1. If the coordinate dominates A,
forgetting it is generically finite on the subvariety. Indeed Mumford's
theorem on forms for families of rationally equivalent zero-cycles
annihilates the sum of the pulled-back holomorphic two-forms, since
inversion preserves such a form and symmetrization multiplies by two.
At a general smooth point the differential to A is surjective. A vector
killed by all other projections must then be killed by this one too, by
nondegeneracy. Choose a good curve meeting the image of the open set of
quasi-finiteness and smooth projection, using density. Its inverse image
has a component of dimension m−1 meeting this open set. Forgetting the
coordinate preserves that dimension and removes 2[0] from the class.
Images are closed by properness. Induct to m = 0, taking a subvariety of
the required dimension if necessary. This gives k−m opposite pairs plus
m times 2[0]. See also Voisin, Rational equivalence of 0-cycles on K3
surfaces, §2, https://webusers.imj-prg.fr/~claire.voisin/Articlesweb/zerocyclesk3.pdf.

Taking m = n s and removing the twist proves c₂(F₀) ∈ S_{d(v)−1}(A),
as claimed. In particular the formal orbit conclusion is independent
of the use of the earlier geometric orbit theorem.
-/

noncomputable section
namespace KummerOrbit
open OMA.S_arxiv_2607_16364 Finset

variable {P C A : Type} [AddCommGroup P] [AddCommGroup C] [AddCommGroup A]
variable {K Ω L G : Type} [Field K] [Field Ω] [Algebra K Ω] [Field L]
variable [Group G] [MulAction G Ω] [MulAction G A] [DistribMulAction G P]
variable {n k h : ℕ}

/-- The first and second differences of a translated intersection. -/
private lemma polarization {φ : A →+ P} {τ : A → C}
    {B : P →+ P →+ C} {H : P →+ C}
    (trans : ∀ a, τ a = 2 • H (φ a) + B (φ a) (φ a)) (a : A) :
    τ a - τ (-a) = 4 • H (φ a) ∧ τ a + τ (-a) = 2 • B (φ a) (φ a) := by
  rw [trans a, trans (-a), map_neg φ, map_neg H, map_neg B, AddMonoidHom.neg_apply, map_neg]
  constructor <;> abel

private lemma isogeny {φ : A →+ P} {τ : A → C}
    {B : P →+ P →+ C} {H : P →+ C} {alb : C →+ A}
    {d : ℕ} (hd : 0 < d) (onto : Function.Surjective φ)
    (finite : ∀ n : ℕ, 0 < n → ∀ a : A, {b : A | n • b = a}.Finite)
    (ha : ∀ a, alb (τ a) = -(d • a))
    (trans : ∀ a, τ a = 2 • H (φ a) + B (φ a) (φ a))
    (x : A) : {p | alb (H p) = x}.Finite := by
  refine ((finite (d+d) (by omega) (-(4 • x))).image φ).subset ?_
  intro p hp
  obtain ⟨a, rfl⟩ := onto p
  have eq := congrArg alb (polarization trans a).1
  rw [map_sub, ha a, ha (-a), smul_neg, neg_neg, map_nsmul] at eq
  change alb (H (φ a)) = x at hp
  rw [hp] at eq
  refine ⟨a, ?_, rfl⟩
  change (d+d) • a = -(4 • x)
  rw [← eq, add_smul]
  abel

private lemma squareZero {φ : A →+ P} {τ : A → C}
    {B : P →+ P →+ C} {H : P →+ C}
    (trans : ∀ a, τ a = 2 • H (φ a) + B (φ a) (φ a))
    {q : P} (hq : ∃ a, q = 2 • φ a ∧ τ a + τ (-a) = 0) : B q q = 0 := by
  obtain ⟨a, rfl, e⟩ := hq
  rw [(polarization trans a).2] at e
  rw [map_nsmul B, AddMonoidHom.smul_apply, map_nsmul, e, smul_zero]

/-- Integral orthogonalization for the form with Gram matrix I + 11ᵗ.
The first new column has entries −(n+1),1,...,1. -/
private def change : (n : ℕ) → (Fin n → P) → Fin n → P
  | 0, q => q
  | n+1, q => Fin.cons (α := fun _ ↦ P) (-((n+1) • q 0))
      (fun i ↦ change n (fun j ↦ q j.succ) i + q 0)

private lemma change_zero (q : Fin (n+1) → P) :
    change (n+1) q 0 = -((n+1) • q 0) := by
  simp [change]

private lemma change_succ (q : Fin (n+1) → P) (i : Fin n) :
    change (n+1) q i.succ = change n (fun j ↦ q j.succ) i + q 0 := by
  simp [change]

private lemma change_mem (q : Fin n → P) (S : AddSubgroup P) (hs : ∀ i, q i ∈ S) :
    ∀ i, change n q i ∈ S := by
  induction n with
  | zero => exact fun i ↦ Fin.elim0 i
  | succ n ih =>
    intro i
    cases i using Fin.cases with
    | zero => rw [change_zero]; exact S.neg_mem (S.nsmul_mem (hs _) _)
    | succ j =>
      rw [change_succ]
      exact S.add_mem (ih (fun k ↦ q k.succ) (fun k ↦ hs _) j) (hs 0)

private lemma distinct (q : Fin n → P) (free : IndependentPoints q) :
    Function.Injective (change n q) := by
  induction n with
  | zero => exact fun i ↦ Fin.elim0 i
  | succ n ih =>
    let q' (i : Fin n) := q i.succ
    have tail : IndependentPoints q' := by
      intro i a ha hm
      apply free i.succ a ha
      refine AddSubgroup.closure_mono ?_ hm
      rintro _ ⟨j, hj, rfl⟩
      exact ⟨j.succ, Fin.succ_lt_succ_iff.mpr hj, rfl⟩
    have ne (j : Fin n) : change (n+1) q 0 ≠ change (n+1) q j.succ := by
      rw [change_zero, change_succ]
      intro eq
      let S := AddSubgroup.closure (q '' {i | (0 : Fin (n+1)) < i})
      have hs (r : Fin n) : q' r ∈ S :=
        AddSubgroup.subset_closure ⟨r.succ, Fin.succ_pos r, rfl⟩
      have e : (n+2) • q 0 = -(change n q' j) := by
        rw [succ_nsmul]
        change -((n+1) • q 0) = change n q' j + q 0 at eq
        rw [neg_eq_iff_eq_neg.mp eq]
        abel
      exact free 0 (n+2) (by omega) (by rw [e]; exact S.neg_mem (change_mem q' S hs j))
    intro i j eq
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · exact (ne _ eq).elim
    · exact (ne _ eq.symm).elim
    · rw [change_succ, change_succ] at eq
      exact congrArg Fin.succ (ih q' tail (add_right_cancel eq))

private lemma map_change (g : G) (q : Fin n → P) :
    (fun i ↦ g • change n q i) = change n (fun i ↦ g • q i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i
    cases i using Fin.cases with
    | zero =>
      rw [change_zero, change_zero, smul_neg, smul_comm g (n+1)]
    | succ j =>
      rw [change_succ, change_succ, smul_add]
      exact congrArg (· + g • q 0) (congrFun (ih (fun r ↦ q r.succ)) j)

/-- Translating every input by the same square-zero divisor has a
purely linear correction. This identity works in groups with torsion. -/
private lemma translate (B : P →+ P →+ C) (hs : ∀ p r, B p r = B r p)
    (b : P) (hb : B b b = 0) (p : Fin n → P) :
    correction B n (fun i ↦ p i + b) =
      correction B n p + (n+1) • B b (∑ i, p i) := by
  induction n with
  | zero => simp [correction]
  | succ n ih =>
    rw [correction, correction, ih (fun i ↦ p i.succ)]
    rw [Finset.sum_add_distrib, Finset.sum_const, card_univ, Fintype.card_fin]
    rw [map_add B, AddMonoidHom.add_apply, map_add, map_add, map_nsmul, map_nsmul, hb,
        smul_zero, add_zero, hs (p 0) b, Fin.sum_univ_succ p, map_add (B b)]
    simp only [smul_add, succ_nsmul]
    abel

private lemma cancellation (B : P →+ P →+ C) (hs : ∀ p r, B p r = B r p)
    (q : Fin n → P) (sq : ∀ i, B (q i) (q i) = 0) :
    correction B n (change n q) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let u := change n (fun j ↦ q j.succ)
    rw [correction, Fin.sum_univ_succ, change_zero]
    simp only [change_succ]
    rw [translate B hs (q 0) (sq 0) u, ih (fun j ↦ q j.succ) (fun j ↦ sq _)]
    rw [Finset.sum_add_distrib, Finset.sum_const, card_univ, Fintype.card_fin]
    rw [map_neg, map_nsmul, AddMonoidHom.neg_apply, AddMonoidHom.smul_apply]
    simp only [map_add, map_neg, map_nsmul, sq 0, smul_zero, neg_zero, zero_add, add_zero]
    exact neg_add_cancel _

/-- Each output allows only finitely many seed tuples. Proved by
successively recovering coordinates up to finite torsion. -/
private lemma finite_fiber (hp : ∀ d : ℕ, 0 < d → ∀ p : P, {b : P | d • b = p}.Finite)
    (p : Fin n → P) : {q : Fin n → P | change n q = p}.Finite := by
  induction n with
  | zero =>
    exact Set.finite_univ.subset (Set.subset_univ _)
  | succ n ih =>
    apply Set.Finite.of_finite_fibers (fun q ↦ q 0)
    · refine (hp (n+1) (by omega) (-(p 0))).subset ?_
      rintro _ ⟨q, eq, rfl⟩
      change change (n+1) q = p at eq
      exact neg_eq_iff_eq_neg.mp ((change_zero q).symm.trans (congrFun eq 0))
    · intro b _
      refine ((ih (fun j ↦ p j.succ - b)).image (Fin.cons (α := fun _ ↦ P) b)).subset ?_
      rintro q ⟨eq, first⟩
      change change (n+1) q = p at eq
      change q 0 = b at first
      refine ⟨fun i ↦ q i.succ, ?_, ?_⟩
      · change change n (fun i ↦ q i.succ) = _
        funext j
        rw [← first, ← eq, change_succ, add_sub_cancel_right]
      · rw [← first]
        exact Fin.cons_self_tail q


private lemma finite_refine {U V W : Type} (S : Set U) (f : U → V) (h : U → W)
    (hf : (f '' S).Finite)
    (hh : ∀ s ∈ S, (h '' {g ∈ S | f g = f s}).Finite) : (h '' S).Finite := by
  have e : ∀ v ∈ f '' S, (h '' {g ∈ S | f g = v}).Finite := by
    rintro _ ⟨s, hs, rfl⟩
    exact hh s hs
  refine (hf.biUnion e).subset ?_
  rintro _ ⟨s, hs, rfl⟩
  exact Set.mem_biUnion ⟨s, hs, rfl⟩ ⟨s, ⟨hs, rfl⟩, rfl⟩

private def pairs (p : Fin n → P) (a : Fin n → Fin h → Ω) (g : G) :
    Fin n → P × (Fin h → Ω) := fun i ↦ (g • p i, fun j ↦ g • a i j)

omit [Field Ω] in
/-- On fixing the quotient target, the maps lift along each other.
Simplicity then recovers each line and projective section from the row. -/
private lemma recover {p : Fin n → P} {a : Fin n → Fin h → Ω}
    {col : P → (Fin h → Ω) → Fin (n+1) → L}
    {E : Set (Module.End L (Fin (n+1) → L))}
    {π : G → (Fin (n+1) → L) →ₗ[L] L}
    (simple : ∀ e ∈ E, ∃ w : L, ∀ v, e v = w • v)
    (ker : ∀ (g : G) (b : P) (u : Fin h → Ω), π g (col b u) = 0 ↔
      ∃ i, b = g • p i ∧ u = fun j ↦ g • a i j)
    {s g : G} (lift : ∃ e ∈ E, π s = (π g).comp e) :
    ∀ i, pairs p a g i ∈ Set.range (pairs p a s) := by
  obtain ⟨e, he, eq⟩ := lift
  obtain ⟨w, hw⟩ := simple e he
  intro i
  have hg := (ker g _ _).mpr ⟨i, rfl, rfl⟩
  have hs : π s (col (g • p i) (fun j ↦ g • a i j)) = 0 := by
    rw [eq, LinearMap.comp_apply, hw, map_smul, hg, smul_zero]
  obtain ⟨j, hj, hj'⟩ := (ker s _ _).mp hs
  exact ⟨j, Prod.ext hj.symm hj'.symm⟩


omit [AddCommGroup A] in
/-- Once the transformed columns have finite orbit, the independent
scalar parameters also have finite orbit. -/
private lemma count {q : Fin n → P} {a : Fin n → Fin h → Ω} {t : P → Ω}
    (hp : ∀ d : ℕ, 0 < d → ∀ p : P, {b : P | d • b = p}.Finite)
    (ht : ∀ (g : G) i, t (g • q i) = g • t (q i))
    (ha : AlgebraicIndependent K (coords t q a))
    (x : Fin k → A)
    (hf : (pairs (change n q) a '' {g : G | ∀ j, g • x j = x j}).Finite) :
    Moves K Ω G x (n * (h+1)) := by
  classical
  let S : Set G := {g | ∀ j, g • x j = x j}
  let e : Fin (n * (h+1)) ≃ Fin n × Fin (h+1) :=
    Fintype.equivOfCardEq (by simp)
  let u := coords t q a ∘ e
  let act (g : G) := fun i ↦ g • u i
  have finite : (act '' S).Finite := by
    refine finite_refine S (pairs (change n q) a) act hf ?_
    intro s _
    let p (i : Fin n) := s • change n q i
    let f (b : Fin n → P) := coords t b (fun i j ↦ s • a i j) ∘ e
    refine ((finite_fiber hp p).image f).subset ?_
    rintro _ ⟨g, ⟨_, eq⟩, rfl⟩
    refine ⟨fun i ↦ g • q i, ?_, ?_⟩
    · change change n (fun i ↦ g • q i) = p
      rw [← map_change g q]
      exact funext fun i ↦ congrArg Prod.fst (congrFun eq i)
    · have col (i : Fin n) :
          (fun j ↦ g • a i j) = (fun j ↦ s • a i j) :=
        congrArg Prod.snd (congrFun eq i)
      funext l
      change coords t (fun i ↦ g • q i) (fun i j ↦ s • a i j) (e l) =
        g • coords t q a (e l)
      obtain ⟨i, j⟩ := e l
      cases j using Fin.cases with
      | zero => simp [coords, ht]
      | succ j => simpa [coords] using (congrFun (col i) j).symm
  refine ⟨u, ha.comp e e.injective, finite.subset ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨g, hg, rfl⟩


end KummerOrbit

open KummerOrbit OMA.S_arxiv_2607_16364

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_16364.main := by
  classical
  intro A P C K Ω L G _ _ _ _ _ _ _ _ _ _ _ pt ι B H alb φ τ d n h k c z q t a col E
    sym anti hd onto trn albt mult torsion simple twist bound seed equiv free ind eval
  have isog := isogeny hd onto mult albt trn
  have sq (g : G) (i : Fin n) := squareZero trn (seed g i)
  let p := change n q
  obtain ⟨x, π, chern, ker, lift⟩ :=
    eval p (distinct q free) (change_mem q _ fun i ↦ AddSubgroup.subset_closure
      (Set.mem_range_self i))
  let total (g : G) := ∑ i, g • p i
  have ch (g : G) : (∑ j, pt (g • x j)) = z - H (total g) := by
    have van : correction B n (fun i ↦ g • p i) = 0 := by
      dsimp only [p]
      rw [map_change]
      exact cancellation B sym _ (sq g)
    rw [chern g, van, add_zero]
  have constant : ConstantClass G pt ι z x := by
    intro g
    rw [Finset.sum_add_distrib, ← map_sum, ch, map_sub, anti]
    abel
  let S : Set G := {g | ∀ j, g • x j = x j}
  have det : (total '' S).Finite := by
    refine (isog (alb (z - (∑ j, pt (x j))))).subset ?_
    rintro _ ⟨g, hg, rfl⟩
    have eq : (∑ j, pt (x j)) = z - H (total g) := by
      rw [← ch g]
      exact Finset.sum_congr rfl fun j _ ↦ congrArg pt (hg j).symm
    change alb (H (total g)) = _
    rw [eq, sub_sub_cancel]
  have HF : (pairs p a '' S).Finite := by
    refine finite_refine S total _ det ?_
    intro s hs
    refine (Set.Finite.pi (fun _ : Fin n ↦ Set.finite_range (pairs p a s))).subset ?_
    rintro _ ⟨g, ⟨hg, eq⟩, rfl⟩
    have factor := lift s g (fun j ↦ (hs j).trans (hg j).symm) eq.symm
    exact Set.mem_univ_pi.mpr (recover simple ker factor)
  have move := KummerOrbit.count torsion equiv ind x HF
  refine ⟨⟨x, constant, move⟩, fun criterion ↦ ?_⟩
  obtain ⟨v, e, h⟩ := criterion k (n * (h+1)) x z bound constant move
  obtain ⟨b, hb⟩ := twist
  refine ⟨v, e-b, ?_⟩
  rw [sub_smul, ← add_sub_assoc, ← h, hb, add_sub_cancel_right]

