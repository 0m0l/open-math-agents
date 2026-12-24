import OMAStatements.S_arxiv_2610_15161
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Integral descent for projected Richardson varieties

Source: https://arxiv.org/abs/2610.15161
Credit: @Cameron-Lyons

Here is a proof of Conjecture 4 of Anderson and Payne (AP), and thus of
the unconditional degree isomorphism in Corollary 3. In fact restriction
from Pic(Π_ℤ) to Pic(Π_Qbar) is an isomorphism. The new step is extension:
the same normalization on ONE dense open works on ALL the overlaps and
simultaneously at every prime. The formal result below proves the ring
argument, starting with arbitrary invertible fractional ideals. We give
the geometric reduction and the application to the degree pairing here.

1. The cover. Use the integral model X = Π_ℤ of AP §5. It is flat and
projective over ℤ with geometrically integral normal fibers, and is a
closed subscheme of the split flag scheme, stable under the split torus T.
Indeed the Richardson source is T-stable and the projection equivariant.
Its image construction commutes with base change as in AP §5. The total
space is integral by flatness and integrality of the generic fiber.

At the standard fixed section of the flag scheme take the opposite big
cell. More explicitly, write the standard parabolic as P(λ), choosing a
cocharacter zero on the simple roots of the Levi and positive on the
others (clear denominators in the coweight lattice). The opposite radical
U(−λ) maps isomorphically to an affine open of G/P since multiplication
U(−λ) × P(λ) → G is an open immersion. Conjugation by −λ extends to a
contraction at zero, by the definition of U(−λ) on the universal point.
The extension lands in U(−λ) by closedness. This is the left action on
the cell, since the torus lies in P. See Conrad, Reductive group schemes,
Theorem 4.1.7 and §5.2, https://math.stanford.edu/~conrad/papers/luminysga3smf.pdf.
Translate by representatives in the normalizer over ℤ (products of
pinned simple reflections). The centers are all geometric T-fixed
points in each fiber by Bruhat decomposition. The opens cover: any
nonempty geometric complement is T-stable and projective and therefore
has a fixed point. Equivalently, take successive limits at zero for
coordinates of the split torus. Each limit exists by properness and
preserves fixedness for the preceding coordinates since they commute.

Intersect with X and discard empty opens. Each remaining U_i is affine,
and the contraction restricts to it since it does so away from zero and
the coordinate of the affine line is a nonzerodivisor in a polynomial
ring. Each U_i meets the generic fiber, so its center belongs to X over
ℚ. The fixed section therefore belongs to X over ℤ by closedness. Hence
each U_i meets EVERY fiber. All finite intersections are affine by
separatedness and dense in every fiber by integrality. In particular
V = ⋂ U_i has these properties.

2. Ring data. Fix a line bundle L on X_Qbar. It is defined over some
finite Galois k/ℚ by finite presentation. Write F = k(X_k), G = Gal(k/ℚ)
acting on F, R_ij = O((U_i ∩ U_j)_k), A_ij = O(U_i ∩ U_j), D = O(V).
All embed into F by density and flatness. The contraction gives the
polynomial homomorphism in Contracted on R_ii, which is integrally closed
in F by normality. The restrictions, constants and G-actions in Cover
are immediate from the definitions, and G acts faithfully on k. The ring
D/pD is a nonzero domain and A_ij/pA_ij → D/pD is injective since in each
special fiber V is a dense open of an integral scheme. Thus p is prime
in D, and p a ∈ A_ij for a ∈ D implies a ∈ A_ij by reduction followed by
cancellation. Finally R_ij = (A_ij ⊗ ℚ) ⊗_ℚ k. Expanding in a ℚ-basis of
A_ij ⊗ ℚ shows that a fixed element belongs to A_ij ⊗ ℚ, hence has a
positive integer multiple in A_ij. These verify all the ring hypotheses.

3. Invariance. AP Theorem 1 and §5 show that the degrees on the finitely
many invariant curves determine the class over Qbar. Those curves are
defined over ℤ, so every conjugate has the same degrees. The resulting
isomorphisms already exist over k: H⁰ of the Hom line bundle commutes
with field extension, and after extension it is one-dimensional since X
is proper and geometrically integral. Thus a nonzero map over k becomes
an isomorphism and is an isomorphism by faithful flatness.

Fix a rational frame. On each affine chart the sections of L and of
its dual are inverse fractional ideals. Choose finitely many x_ia, y_ia
in them with ∑_a x_ia y_ia = 1, padding by zeros. These necessarily
generate, since multiplying by the displayed identity expands any
section in the chosen generators. On overlaps x_ia y_jb is regular.
Conversely these conditions give invertible modules on the charts
which agree on overlaps: x_ia = ∑_b (x_ia y_jb) x_jb, and likewise
in reverse. An isomorphism at the generic point is multiplication by
one element of F*. Thus equality of the conjugate ideal with z_s times
the original is exactly the two sets of inclusions in InvariantClass.
No cocycle condition on z_s is being used.

4. The argument checked below. On a diagonal chart R apply its contraction
H to the entries x_a y_b. The resulting polynomial matrix P has trace 1
and rank one. Factor it as u_a v_b over the PID F[T] by taking the gcd of
a nonzero column. Whenever a product of two polynomials has coefficients
in R, so does every pairwise product of their coefficients. Indeed, in
each valuation ring containing R take the first coefficient of maximal
absolute value in each factor. Their product dominates the other terms
strictly in its convolution coefficient. Apply the valuation criterion
for integral closure. In particular mixed evaluations at 1 and 0 belong
to R. Pick d with α = P_dd(0) nonzero in k. Then
  U_a = u_a(1) v_d(0),    V_b = v_b(1) u_d(0) / α
belong to R and U_a V_b = x_a y_b. Hence t = x_d / U_d generates the
ideal. Also every unit is constant, since H carries it to a polynomial
unit and evaluation at zero belongs to k.

Take such t_i on each chart. The ratios t_i/t_j are units on overlaps.
For every s the quotient s(t_i)/(t_i z_s) is a unit on chart i, hence
constant. Fix o and put r_i = t_i/t_o. Then s(r_i)/r_i lies in k*.
Some trace h_i = ∑_s s(c r_i) with c in k is nonzero by independence of
the distinct embeddings of k, since all coefficients s(r_i) are nonzero.
It is fixed and h_i/r_i is constant. Clear integer denominators in h_i
and its inverse on their overlap. The two resulting elements in D have
product a positive integer. Since every rational prime is prime in D,
successive cancellation writes each as a positive integer times a unit.
Thus a rational multiple w_i of h_i is a unit on V over ℤ.

Now w_i/w_j is in D, and on the k-overlap it is t_i/t_j times a nonzero
constant. It is fixed, so an integer multiple is in A_ij. Strip one prime
at a time by the injectivity modulo that prime above. Thus w_i/w_j itself
belongs to A_ij. Interchanging i,j supplies its inverse. The ratios satisfy
the cocycle identity by construction, so w_i O on each integral chart
defines a line bundle, and multiplication by t_o identifies its k-fiber
with the given L. This is IntegralModel. Conversely the frames z w_i of
such a model have conjugate multipliers s(z)/z. This proves the formal
equivalence and in particular the required surjectivity.

5. Consequences. For injectivity a bundle trivial over Qbar is already
trivial over ℚ by the H⁰ argument. X is normal: on an affine chart an
integral element of the fraction field belongs to the ring after inverting
integers by generic normality. If n is a least positive denominator and
p divides n, the monic equation shows that the numerator is nilpotent
modulo p. Reducedness allows cancellation of p, a contradiction. Thus
Cartier classes inject into Weil classes. A rational trivialization on
the generic fiber gives a vertical divisor. Each vertical prime divisor
is a whole integral special fiber, the principal divisor of its prime p
with multiplicity one. So the bundle is trivial on X.

Finally AP Corollary 3 applies. Explicitly, record degrees in the lattice
dual to the free group on the invariant curves. All degree vectors in
characteristic zero persist in every characteristic because the bundles
and curves extend over ℤ. Relations among the curves specialize (AP
Lemma 18), so their annihilator can only shrink. In characteristic zero
the degree image equals the annihilator by AP Theorem 1. In every fiber
the image lies in the corresponding annihilator, hence these inclusions
are equalities. Together with injectivity this gives the full integral
isomorphism Pic(Π) ≅ Hom(A₁(Π), ℤ) over every algebraically closed field.
-/

noncomputable section
namespace RichardsonDescent
open OMA.S_arxiv_2610_15161 Polynomial Finset

variable {F I J : Type} [Field F]

/-- First coefficient attaining the largest valuation. -/
private lemma firstMax {Γ : Type} [LinearOrderedCommMonoidWithZero Γ] [Nontrivial Γ]
    (v : Valuation F Γ) (a : F[X]) (ha : a ≠ 0) :
    ∃ i, 0 < v (a.coeff i) ∧ (∀ j, v (a.coeff j) ≤ v (a.coeff i)) ∧
      ∀ j, j < i → v (a.coeff j) < v (a.coeff i) := by
  classical
  obtain ⟨k, hk, mx⟩ := a.support.exists_max_image (fun i ↦ v (a.coeff i))
    (Polynomial.support_nonempty.mpr ha)
  let S := a.support.filter (fun i ↦ v (a.coeff i) = v (a.coeff k))
  have hs : S.Nonempty := ⟨k, mem_filter.mpr ⟨hk, rfl⟩⟩
  let i := S.min' hs
  have hi : i ∈ S := min'_mem _ _
  have eq := (mem_filter.mp hi).2
  have bound (j : ℕ) : v (a.coeff j) ≤ v (a.coeff i) := by
    rw [eq]
    by_cases hj : j ∈ a.support
    · exact mx j hj
    · rw [notMem_support_iff.mp hj, map_zero]
      exact zero_le
  have pos : 0 < v (a.coeff i) := by
    exact pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr (mem_support_iff.mp (mem_filter.mp hi).1))
  refine ⟨i, pos, bound, fun j h ↦ (bound j).lt_of_ne ?_⟩
  intro he
  apply (not_le_of_gt h)
  apply min'_le
  refine mem_filter.mpr ⟨mem_support_iff.mpr ?_, he.trans eq⟩
  exact v.ne_zero_iff.mp (ne_of_gt (he.symm ▸ pos))

/-- Gauss's coefficient estimate over any valuation subring. -/
private lemma coeffPairVal (V : ValuationSubring F) (a b : F[X])
    (hab : ∀ n, (a*b).coeff n ∈ V.toSubring) (m n : ℕ) :
    a.coeff m * b.coeff n ∈ V.toSubring := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  let v := V.valuation
  obtain ⟨i, ai, am, al⟩ := firstMax v a ha
  obtain ⟨j, bj, bm, bl⟩ := firstMax v b hb
  let t (p : ℕ × ℕ) := a.coeff p.1 * b.coeff p.2
  have hv : v ((a*b).coeff (i+j)) = v (t (i,j)) := by
    rw [coeff_mul]
    apply v.map_sum_eq_of_lt (f := t) (j := (i,j)) (mem_antidiagonal.mpr rfl)
    rintro ⟨r,s⟩ h
    have hrs : r + s = i + j := mem_antidiagonal.mp (mem_sdiff.mp h).1
    have hne : (r,s) ≠ (i,j) := by simpa using (mem_sdiff.mp h).2
    change v (a.coeff r * b.coeff s) < v (a.coeff i * b.coeff j)
    rw [map_mul, map_mul]
    by_cases hr : r < i
    · exact (mul_le_mul_right (bm s) _).trans_lt (mul_lt_mul_of_pos_right (al r hr) bj)
    · have hs : s < j := by
        by_contra! h'
        apply hne
        exact Prod.ext (by dsimp; omega) (by dsimp; omega)
      exact (mul_le_mul_left (am r) _).trans_lt (mul_lt_mul_of_pos_left (bl s hs) ai)
  apply (V.valuation_le_one_iff _).mp
  change v _ ≤ _
  calc
    _ ≤ v (t (i,j)) := by
      dsimp only [t]
      rw [map_mul, map_mul]
      exact mul_le_mul' (am m) (bm n)
    _ = v ((a*b).coeff (i+j)) := hv.symm
    _ ≤ 1 := (V.valuation_le_one_iff _).mpr (hab _)

/-- Normality gives the mixed evaluation needed to trivialize the chart. -/
private lemma mixedEval (R : Subring F) [IsIntegrallyClosedIn R F] (a b : F[X])
    (hab : ∀ n, (a*b).coeff n ∈ R) : a.eval 1 * b.eval 0 ∈ R := by
  have each (m n : ℕ) : a.coeff m * b.coeff n ∈ R := by
    rw [Subring.eq_iInf_of_isIntegrallyClosedIn (R := R), Subring.mem_iInf]
    exact fun V ↦ coeffPairVal V.val a b (fun r ↦ V.property (hab r)) m n
  rw [eval_eq_sum_range, eval_eq_sum_range, Finset.sum_mul]
  refine R.sum_mem fun m _ ↦ ?_
  rw [Finset.mul_sum]
  refine R.sum_mem fun n _ ↦ ?_
  rw [one_pow, mul_one, ← mul_assoc]
  exact R.mul_mem (each m n) (R.pow_mem R.zero_mem n)

/-- Factor a nonzero rank-one polynomial matrix. Taking the gcd of one
column avoids choices of roots or a factorization of its determinant. -/
private lemma rankOne (P : J → J → F[X]) (d : J) (hd : P d d ≠ 0)
    (h : ∀ a b, P a d * P d b = P d d * P a b) :
    ∃ u v : J → F[X], ∀ a b, P a b = u a * v b := by
  classical
  let L : Ideal F[X] := Ideal.span (Set.range fun i ↦ P i d)
  let g := Submodule.IsPrincipal.generator L
  have hg : g ∈ L := Submodule.IsPrincipal.generator_mem L
  have hdiv (a : J) : g ∣ P a d := by
    apply Ideal.mem_span_singleton.mp
    change P a d ∈ Submodule.span F[X] {Submodule.IsPrincipal.generator L}
    rw [Submodule.IsPrincipal.span_singleton_generator]
    exact Ideal.subset_span (Set.mem_range_self a)
  choose u hu using hdiv
  have hdv (b : J) : P d d ∣ g * P d b := by
    change g ∈ Submodule.span F[X] (Set.range fun i ↦ P i d) at hg
    refine Submodule.span_induction (p := fun f _ ↦ P d d ∣ f * P d b) ?_ ?_ ?_ ?_ hg
    · intro p hp
      obtain ⟨a, rfl⟩ := hp
      exact ⟨_, h a b⟩
    · simp
    · intro _ _ _ _ h₁ h₂
      rw [add_mul]
      exact dvd_add h₁ h₂
    · intro z q _ ih
      rw [smul_eq_mul, mul_assoc]
      exact dvd_mul_of_dvd_right ih z
  choose v hv using hdv
  refine ⟨u, v, fun a b ↦ mul_left_cancel₀ hd ?_⟩
  calc
    P d d * P a b = P a d * P d b := (h a b).symm
    _ = u a * (g * P d b) := by rw [hu a]; ring
    _ = _ := by rw [hv b]; ring

/-- On a normal contracted chart every invertible fractional ideal is
principal. This proves the local triviality needed by the cover argument. -/
private lemma generator [Fintype J] {k : Subfield F} {R : Subring F}
    (hc : Contracted k R) (x y : J → F) (one : ∑ i, x i * y i = 1)
    (pair : ∀ i j, x i * y j ∈ R) :
    ∃ t : F, t ≠ 0 ∧ ∀ i, x i / t ∈ R ∧ t * y i ∈ R := by
  classical
  obtain ⟨base, normal, H, hH⟩ := hc
  let : IsIntegrallyClosedIn R F := normal
  let r (i j : J) : R := ⟨x i * y j, pair i j⟩
  let P (i j : J) := H (r i j)
  have atOne (i j) : (P i j).eval 1 = x i * y j := (hH _).1
  have diag : ∑ i, r i i = 1 := by
    apply Subtype.ext
    simpa [r] using one
  have nonempty : ∃ d, (P d d).eval 0 ≠ 0 := by
    by_contra! no
    have e := congrArg ((evalRingHom (0 : F)).comp H) diag
    simp [map_sum, show ∀ i, (H (r i i)).eval 0 = 0 from no] at e
  obtain ⟨d, hd⟩ := nonempty
  have hn : P d d ≠ 0 := by
    intro h
    exact hd (by rw [h, eval_zero])
  have hxy : x d * y d ≠ 0 := by
    intro h
    have z : r d d = 0 := Subtype.ext h
    exact hn (by simp [P, z])
  have rk (a b : J) : P a d * P d b = P d d * P a b := by
    dsimp [P]
    rw [← map_mul, ← map_mul]
    congr 1
    apply Subtype.ext
    change x a * y d * (x d * y b) = x d * y d * (x a * y b)
    ring
  obtain ⟨u, v, hv⟩ := rankOne P d hn rk
  let U (i : J) := (u i).eval 1 * (v d).eval 0
  let V (i : J) := ((v i).eval 1 * (u d).eval 0) * ((P d d).eval 0)⁻¹
  have umem (i : J) : U i ∈ R := by
    apply mixedEval
    rw [← hv i d]
    exact (hH _).2.2
  have vmem (i : J) : V i ∈ R := by
    refine R.mul_mem (mixedEval R (v i) (u d) ?_) (base (k.inv_mem (hH _).2.1))
    rw [mul_comm, ← hv d i]
    exact (hH _).2.2
  have uv (i j : J) : U i * V j = x i * y j := by
    calc
      U i * V j = (u i * v j).eval 1 * ((u d * v d).eval 0 * ((P d d).eval 0)⁻¹) := by
        simp only [U, V, eval_mul]
        ring
      _ = _ := by rw [← hv, ← hv, mul_inv_cancel₀ hd, mul_one, atOne]
  have un := left_ne_zero_of_mul (show U d * V d ≠ 0 by rwa [uv])
  have xn := left_ne_zero_of_mul hxy
  have yn := right_ne_zero_of_mul hxy
  refine ⟨x d / U d, div_ne_zero xn un, fun i ↦ ⟨?_, ?_⟩⟩
  · have e : x i / (x d / U d) = U i := by
      field_simp
      apply mul_right_cancel₀ yn
      linear_combination U d * (uv i d).symm - U i * (uv d d).symm
    rw [e]
    exact umem i
  · have e : x d / U d * y i = V i := by
      field_simp
      linear_combination -(uv d i)
    rw [e]
    exact vmem i

private lemma constantUnit {k : Subfield F} {R : Subring F} (hc : Contracted k R)
    {a b : F} (ha : a ∈ R) (hb : b ∈ R) (hab : a * b = 1) : a ∈ k := by
  obtain ⟨_, _, H, hH⟩ := hc
  let r : R := ⟨a, ha⟩
  have e : r * (⟨b, hb⟩ : R) = 1 := Subtype.ext hab
  have unit : IsUnit (H r) := by
    refine isUnit_iff_exists_inv.mpr ⟨H ⟨b, hb⟩, ?_⟩
    rw [← map_mul, e, map_one]
  have eq : (H r).eval 1 = (H r).eval 0 := by
    rw [eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit unit), eval_C, eval_C]
  have eq' : (H r).eval 1 = a := (hH r).1
  rw [← eq', eq]
  exact (hH r).2.1

private lemma traceMem [Fintype J] (R : Subring F) {x y : J → F}
    (h : ∑ a, x a * y a = 1) (v : F) (hm : ∀ a, v * (x a * y a) ∈ R) : v ∈ R := by
  rw [← mul_one v, ← h, Finset.mul_sum]
  exact R.sum_mem fun a _ ↦ hm a

/-- A map on the local fractional ideals is regular in the chosen frames. -/
private lemma changeFrame [Fintype J] (R : Subring F) {x y X Y : J → F}
    (h : ∑ a, x a * y a = 1) (H : ∑ a, X a * Y a = 1)
    {t u : F} (ht : ∀ a, t * y a ∈ R) (hu : ∀ a, X a / u ∈ R)
    {c : F} (hc : ∀ a b, x a * Y b * c ∈ R) : t / u * c ∈ R := by
  refine traceMem R h _ fun a ↦ traceMem R H _ fun b ↦ ?_
  convert R.mul_mem (R.mul_mem (ht a) (hu b)) (hc a b) using 1
  simp only [div_eq_mul_inv]
  ring

private lemma compareFrames [Fintype J] {k : Subfield F} {R : Subring F}
    (hc : Contracted k R) (σ : F ≃+* F) (hσ : ∀ a ∈ R, σ a ∈ R)
    {x y : J → F} (h : ∑ a, x a * y a = 1)
    {t : F} (ht : t ≠ 0) (ht' : ∀ a, x a / t ∈ R ∧ t * y a ∈ R)
    {z : F} (hz : z ≠ 0) (hm : ∀ a b,
      σ (x a) * y b / z ∈ R ∧ x a * σ (y b) * z ∈ R) :
    σ t / t * z⁻¹ ∈ k := by
  have hs : ∑ a, σ (x a) * σ (y a) = 1 := by
    simp only [← map_mul, ← map_sum, h, map_one]
  have hs' : ∀ a, σ t * σ (y a) ∈ R := fun a ↦ by
    rw [← map_mul]
    exact hσ _ (ht' a).2
  have hs'' : ∀ a, σ (x a) / σ t ∈ R := fun a ↦ by
    rw [← map_div₀]
    exact hσ _ (ht' a).1
  apply constantUnit hc (b := t / σ t * z)
  · exact changeFrame R hs h hs' (fun b ↦ (ht' b).1)
      (fun a b ↦ by rw [← div_eq_mul_inv]; exact (hm a b).1)
  · exact changeFrame R h hs (fun a ↦ (ht' a).2) hs'' (fun a b ↦ (hm a b).2)
  · have sn := (_root_.map_ne_zero σ).mpr ht
    field_simp

/-- A fixed representative of a rational function up to constants.
Linear independence of the embeddings supplies a nonzero twisted trace. -/
private lemma fixedRepresentative (k : Subfield F) (G : Subgroup (F ≃+* F)) [Fintype G]
    (hK : ∀ s : G, ∀ a ∈ k, s.val a ∈ k)
    (sep : ∀ s t : G, (∀ a ∈ k, s.val a = t.val a) → s = t)
    (r : F) (hr : r ≠ 0) (hrk : ∀ s : G, s.val r / r ∈ k) :
    ∃ h : F, h ≠ 0 ∧ h / r ∈ k ∧ ∀ s : G, s.val h = h := by
  classical
  let χ : G → (↥k →* F) := fun s ↦ s.val.toMonoidHom.comp k.subtype.toMonoidHom
  have hi : Function.Injective χ := by
    intro s t h
    exact sep s t fun a ha ↦ DFunLike.congr_fun h (⟨a,ha⟩ : k)
  have hn : ∃ c : k, ∑ s : G, s.val (r * c.val) ≠ 0 := by
    by_contra! H
    have li := (linearIndependent_monoidHom (↥k) F).comp χ hi
    have e : ∑ s : G, s.val r • (⇑(χ s) : ↥k → F) = 0 := by
      ext c
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      change ∑ s : G, s.val r * s.val c.val = 0
      simpa only [map_mul] using H c
    exact (_root_.map_ne_zero (1 : G).val).mpr hr
      (Fintype.linearIndependent_iff.mp li (fun s : G ↦ s.val r) e 1)
  obtain ⟨c, hc⟩ := hn
  refine ⟨_, hc, ?_, fun s ↦ ?_⟩
  · rw [div_eq_mul_inv, Finset.sum_mul]
    refine k.sum_mem fun s _ ↦ ?_
    rw [← div_eq_mul_inv, map_mul, mul_comm, mul_div_assoc]
    exact k.mul_mem (hK s _ c.property) (hrk s)
  · rw [map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft s) _ _ fun t ↦ rfl


/-- Separate one prime factor from a positive composite or prime integer. -/
private lemma splitPositive (n : ℕ) (hn : 0 < n) (ne : n ≠ 1) :
    ∃ p r : ℕ, p.Prime ∧ 0 < r ∧ r < n ∧ n = p * r := by
  obtain ⟨p, hp, r, rfl⟩ := Nat.exists_prime_and_dvd ne
  have hr := Nat.pos_of_mul_pos_left hn
  exact ⟨p, r, hp, hr, by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hr, rfl⟩

/-- On the full intersection every divisor of a positive integer is an
integer times a unit. No factoriality of the chart ring is needed. -/
private lemma scalarFactor (D : Subring F) (hp : ∀ p : ℕ, p.Prime → Prime (p : D))
    (n : ℕ) (hn : 0 < n) (a b : D) (h : a * b = n) :
    ∃ t : ℕ, 0 < t ∧ ∃ u : D, IsUnit u ∧ a = (t : D) * u := by
  induction n using Nat.strongRecOn generalizing a b with
  | ind n ih =>
    by_cases one : n = 1
    · have hu : IsUnit a := isUnit_iff_exists_inv.mpr ⟨b, by simpa [one] using h⟩
      exact ⟨1, by decide, a, hu, by simp⟩
    obtain ⟨p, r, hpr, hr, lt, rfl⟩ := splitPositive n hn one
    rw [Nat.cast_mul] at h
    have pr := hp p hpr
    rcases pr.dvd_or_dvd (show (p : D) ∣ a * b from ⟨r, h⟩) with ha | hb
    · obtain ⟨c, rfl⟩ := ha
      rw [mul_assoc] at h
      obtain ⟨t, ht, u, hu, he⟩ := ih r lt hr c b (mul_left_cancel₀ pr.ne_zero h)
      exact ⟨p*t, Nat.mul_pos hpr.pos ht, u, hu, by rw [he, Nat.cast_mul, mul_assoc]⟩
    · obtain ⟨c, rfl⟩ := hb
      rw [mul_left_comm] at h
      exact ih r lt hr a c (mul_left_cancel₀ pr.ne_zero h)

/-- Integrality on the full intersection and rational regularity on a
larger overlap imply integral regularity on that overlap. -/
private lemma saturated {A D : Subring F}
    (hred : ∀ p : ℕ, p.Prime → ∀ a ∈ D, (p : F) * a ∈ A → a ∈ A)
    {a : F} (ha : a ∈ D) (n : ℕ) (hn : 0 < n) (h : (n : F) * a ∈ A) : a ∈ A := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases one : n = 1
    · simpa [one] using h
    obtain ⟨p, r, hpr, hr, lt, rfl⟩ := splitPositive n hn one
    rw [Nat.cast_mul, mul_assoc] at h
    exact ih r lt hr (hred p hpr _ (D.mul_mem (natCast_mem D r) ha) h)


/-- Normalize a fixed unit of a rational overlap by a rational scalar.
The result and its inverse are regular on the integral full intersection. -/
private lemma normalize [CharZero F] {k : Subfield F} {G : Subgroup (F ≃+* F)}
    {D : Subring F} {A R : I → I → Subring F} (cover : Cover k G D A R)
    {i j : I} {h : F} (hn : h ≠ 0) (hf : ∀ s : G, s.val h = h)
    (hR : h ∈ R i j) (hi : h⁻¹ ∈ R j i) :
    ∃ w : F, w ≠ 0 ∧ w ∈ D ∧ w⁻¹ ∈ D ∧ w / h ∈ k := by
  obtain ⟨_, inc, _, _, _, _, hp, _, lift⟩ := cover
  obtain ⟨m, hm, ma⟩ := lift i j h hR hf
  obtain ⟨n, hn', nb⟩ := lift j i h⁻¹ hi (fun s ↦ by rw [map_inv₀, hf s])
  let a : D := ⟨(m : F) * h, (inc i j).2.2.1 ma⟩
  let b : D := ⟨(n : F) * h⁻¹, (inc j i).2.2.1 nb⟩
  have hab : a * b = ((m*n : ℕ) : D) := by
    apply Subtype.ext
    simp only [a, b, Subring.coe_mul, Subring.coe_natCast, Nat.cast_mul]
    field_simp
  obtain ⟨t, ht, u, hu, e⟩ := scalarFactor D hp (m*n) (Nat.mul_pos hm hn') a b hab
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
  have uv : (u : F) * v = 1 := congrArg (fun d : D ↦ (d : F)) hv
  have un := left_ne_zero_of_mul (show (u : F) * v ≠ 0 by rw [uv]; exact one_ne_zero)
  refine ⟨u, un, u.property, ?_, ?_⟩
  · have inv : (u : F)⁻¹ = v := by
      apply mul_left_cancel₀ un
      rw [mul_inv_cancel₀ un, uv]
    rw [inv]
    exact v.property
  · have tn : (t : F) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
    have e' : (m : F) * h = (t : F) * u := by
      simpa [a] using congrArg (fun d : D ↦ (d : F)) e
    have eq : (u : F) / h = (m : F) / t := by
      rw [div_eq_div_iff hn tn, mul_comm]
      exact e'.symm
    rw [eq]
    exact k.div_mem (natCast_mem k m) (natCast_mem k t)

/-- Absorb a nonzero constant in a chart frame. -/
private lemma rescale {k : Subfield F} {R : Subring F} (base : k.toSubring ≤ R)
    {t z x y : F} (ht : t ≠ 0) (hz : z ≠ 0) (h : z / t ∈ k)
    (g : x / t ∈ R ∧ t * y ∈ R) : x / z ∈ R ∧ z * y ∈ R := by
  constructor
  · convert R.mul_mem g.1 (base (k.inv_mem h)) using 1
    field_simp
  · convert R.mul_mem (base h) g.2 using 1
    field_simp


variable {k : Subfield F} {G : Subgroup (F ≃+* F)} {D : Subring F}
    {A R : I → I → Subring F} {x y : I → J → F}

/-- Rescale one ratio to a unit on the full intersection over the integers. -/
private lemma anchored [CharZero F] [Fintype G] (cov : Cover k G D A R)
    {i j : I} {r : F} (rn : r ≠ 0) (hr : r ∈ R i j) (hinv : r⁻¹ ∈ R j i)
    (hσ : ∀ s : G, s.val r / r ∈ k) :
    ∃ w : F, w ≠ 0 ∧ w ∈ D ∧ w⁻¹ ∈ D ∧ w / r ∈ k := by
  obtain ⟨charts, inc, hK, sep, _⟩ := id cov
  obtain ⟨h, hn, hk, hf⟩ := fixedRepresentative k G hK sep r rn hσ
  have base : k.toSubring ≤ R i j := (charts i).1.trans (inc i j).1
  have base' : k.toSubring ≤ R j i := (charts j).1.trans (inc j i).1
  have hR : h ∈ R i j := by
    convert (R i j).mul_mem (base hk) hr using 1
    field_simp
  have hR' : h⁻¹ ∈ R j i := by
    convert (R j i).mul_mem (base' (k.inv_mem hk)) hinv using 1
    field_simp
  obtain ⟨w, wn, hw, hw', wr⟩ := normalize cov hn hf hR hR'
  refine ⟨w, wn, hw, hw', ?_⟩
  convert k.mul_mem wr hk using 1
  field_simp

/-- Descent and extension using a single anchor for all the ratios. -/
private lemma extendClass [CharZero F] [Nonempty I] [Fintype J] [Fintype G]
    (cov : Cover k G D A R) (data : InvertibleData R x y)
    (inv : InvariantClass G R x y) : IntegralModel D A R x y := by
  classical
  obtain ⟨charts, inc, _, _, stable, fixed, _, red, lift⟩ := id cov
  obtain ⟨trace, pair⟩ := data
  choose t tn gen using (fun i ↦ generator (charts i) (x i) (y i) (trace i) (pair i i))
  have ratio (i j : I) : t i / t j ∈ R i j := by
    have h := changeFrame (R i j) (trace i) (trace j) (t := t i) (u := t j) (c := 1)
      (fun a ↦ (inc i j).1 (gen i a).2)
      (fun b ↦ (inc i j).2.1 (gen j b).1) (fun a b ↦ by simpa using pair i j a b)
    simpa using h
  have scalar (i j : I) (s : G) : s.val (t i / t j) / (t i / t j) ∈ k := by
    obtain ⟨z, hz, hm⟩ := inv s
    have factor (l : I) := compareFrames (charts l) s.val (stable s l) (trace l)
      (tn l) (gen l) hz (hm l)
    have sn : s.val (t j) ≠ 0 := (_root_.map_ne_zero _).mpr (tn j)
    convert k.div_mem (factor i) (factor j) using 1
    rw [map_div₀]
    field_simp [tn i, tn j]
  let o := Classical.arbitrary I
  have get (i : I) := anchored cov (div_ne_zero (tn i) (tn o)) (ratio i o)
    (j := o) (i := i) (by rw [inv_div]; exact ratio o i) (scalar i o)
  choose w wn mem invmem scale using get
  refine ⟨t o, w, tn o, fun i ↦ ⟨wn i, mem i, invmem i⟩, fun i j ↦ ?_, fun i a ↦ ?_⟩
  · have hw : w i / w j ∈ D := by
      rw [div_eq_mul_inv]
      exact D.mul_mem (mem i) (invmem j)
    have base : k.toSubring ≤ R i j := (charts i).1.trans (inc i j).1
    have hR : w i / w j ∈ R i j := by
      convert (R i j).mul_mem (base (k.div_mem (scale i) (scale j))) (ratio i j) using 1
      field_simp [tn i, tn j, tn o, wn j]
    obtain ⟨n, hn, h⟩ := lift i j _ hR (fun s ↦ fixed s _ hw)
    exact saturated (red i j) hw n hn h
  · apply rescale (charts i).1 (tn i) (mul_ne_zero (tn o) (wn i)) _ (gen i a)
    convert scale i using 1
    field_simp [tn o, tn i]

/-- The integral frames also give explicit isomorphisms of conjugates. -/
private lemma invariant (cov : Cover k G D A R) (modl : IntegralModel D A R x y) :
    InvariantClass G R x y := by
  obtain ⟨_, _, _, _, stable, fixed, _⟩ := id cov
  obtain ⟨z, w, zn, hw, _, gen⟩ := modl
  intro s
  have sn : s.val z ≠ 0 := (_root_.map_ne_zero _).mpr zn
  refine ⟨s.val z / z, div_ne_zero sn zn, fun i a b ↦ ⟨?_, ?_⟩⟩
  · convert (R i i).mul_mem (stable s i _ (gen i a).1) (gen i b).2 using 1
    rw [map_div₀, map_mul, fixed s _ (hw i).2.1]
    field_simp [(hw i).1]
  · convert (R i i).mul_mem (gen i a).1 (stable s i _ (gen i b).2) using 1
    rw [map_mul, map_mul, fixed s _ (hw i).2.1]
    field_simp [(hw i).1]

end RichardsonDescent

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_15161.main := by
  intro F I J _ _ _ _ _ k G _ D A R x y cov data
  exact ⟨RichardsonDescent.extendClass cov data, RichardsonDescent.invariant cov⟩

