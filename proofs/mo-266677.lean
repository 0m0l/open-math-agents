import OMAStatements.S_mo_266677

/-!
# Cutting the incidence tower down to a generically finite map

Source: https://mathoverflow.net/questions/266677
Credit: @Cameron-Lyons

Here is the geometric proof identifying the degree with mapDegree.
It is given explicitly since ignoring the excess dimension, or applying
Bezout without excluding a rank-drop locus, would give an unjustified
degree. The subsequent Lean argument evaluates the intersection problem.

Use characteristic zero and N ≥ 2. Over the complex field a degree d
hypersurface in P^N contains an l-plane for N ≥ l + binom(l+d-1,d-1).
Indeed given an s-dimensional vector space already on the cone, take
the next vector in a complement. The coefficients with positive degree
in that vector of the restricted form give binom(s+d-1,d-1) homogeneous
equations on P^(N-s), so have a common zero for s = 0,...,l. Take
l = center d. Linear hypersurfaces are rational and a smooth quadric
with a point is rational by projection.

In the induction use a smooth degree e+1 hypersurface containing a
specified l-plane P(V) over the current rational function field K. We
need l ≥ 2c-1, where k = center e and c = binom(k+e,e). Project from
P(V) to the space P(W) of normal directions for a vector complement W.
The fiber in direction y is the residual hypersurface of degree e in
P(V + Ky), defined by dividing the equation at v + sy by s. The generic
fiber is smooth by generic smoothness on the blowup, or by generic
smoothness off the center and Bertini on it. Indeed the restriction at
s = 0 is the polar G_y(v), linear in y, and the system G is base point
free on P(V) by smoothness along P(V). In particular dim W ≥ l+1.
The generic fiber has dimension l ≥ 1 and is geometrically integral,
since components of a reducible hypersurface in P^(l+1) would meet.

Let U have dimension k+1. A frame A : U → V determines the restrictions
y ↦ G_y(Au) in Sym^e U*. The locus of failure of surjectivity in the
entire affine matrix space has codimension at least l+1-(c-1). To see
this fix a projective annihilator λ. Choose a linear form h on U with
λ(h^e) nonzero, possible since powers span in characteristic zero.
The equations λ(G_y ∘ A)=0 for all y are homogeneous in A, and on
A(u)=h(u)v their only common zero is v=0 by base point freeness.
The projective dimension theorem gives codimension at least l+1.
Allowing λ to vary adds at most c-1 dimensions. This works geometrically
over an algebraic closure.

Thus the bad locus has codimension at least c+1. On independent frames
we may divide out the individual scalings of the columns without changing
codimension, since the condition is invariant. In (P(V))^(k+1) take a
general product of projective linear spaces P(V_i) of dimensions a_i
summing to c. Their underlying vector spaces are in direct sum since
c+k+1 ≤ 2c ≤ l+1. The product misses the bad locus. Indeed, for each
point of an abstract product of dimension c, varying the embeddings
by independent general linear groups sweeps the whole ambient product
with constant fiber dimension. Counting the incidence with the bad
locus gives dimension strictly less than the group parameter space.
Such choices exist over the current field because it is infinite.

Consequently the incidence of (points, y) satisfying G_y ∘ A=0 is a
projective bundle over the product, obtained from a kernel of constant
rank dim W-c > 0. It is smooth, integral, rational, and has dimension
dim P(W). If instead we leave the k-plane unrestricted the excess on
the open set of full rank is (k+1)(l-k)-c, positive for k>0 here.
For the product slice, the coefficient classes are exactly the factors
in intersection. Equivalently, the incidence equations on the product
times P(W) have classes H_y + ∑ b_i H_i and cut in the expected
codimension c. Pushing their product to P(W) picks just the coefficient
of ∏ H_i^a_i. A positive coefficient proves dominance and is the generic
degree, since a proper map between integral varieties of equal dimension
pushes forward by this degree, or by zero if nondominant. This also
justifies using coordinate power maps of degree t in each projective
factor before forming the incidence. They preserve the rank condition
and multiply the b_i by t. We use t > 0 in the geometry.

Passing to the function field of this rational incidence now gives the
specified k-plane in the degree e residual hypersurface. The degree
paid for this base change is unchanged on the total space by geometric
integrality of the generic fiber. Continue inductively over this new
rational function field, spreading the rational maps over dense open
sets. All successive degrees multiply by the tower law. The outcome is
a map from a rational variety of the same dimension as the original
hypersurface, hence from projective space after a birational change.
This argument only uses the original dimension bound to start the tower.

An example of dependence even on the linear slices is degree four.
At the cubic residual step the class product is
(3X)(2X+Y)(X+2Y)(3Y) = 18 X³Y + 45 X²Y² + 18 XY³.
Thus choosing dimensions (3,1) or (2,2) and paying the final quadratic
factor 2 gives degrees 36 or 90 on the same smooth quartic.

Additional observation about the choice t=1 (separate from the formal
formula below). Our prescribed coefficient is the smallest positive one
among these linear product slices. A sum of any j exponents of a monomial
in the product cannot exceed the number of factors meeting the j variables.
That number depends only on j and is achieved for every initial segment
by assigning to the first available variable. Thus this exponent vector
majorizes every other one up to permutation. Moving one unit from a larger
coordinate to a smaller one with gap at least two strictly increases a
positive coefficient. Indeed pair the factors exchanged by swapping
these two variables X,Y. A pair contributes
(A+uX+vY)(A+vX+uY)=A²+A(u+v)(X+Y)+uv(X+Y)²+(u-v)²XY.
An invariant factor has form A+u(X+Y). Thus we have a nonnegative
combination of powers of X+Y times powers of XY, and strict increase
follows from the binomial coefficients. To reach any decreasing target
majorized by our vector, move from the first surplus to the first
subsequent deficit. The gap is at least two since the target decreases
weakly. Prefix inequalities persist and the total absolute discrepancy
falls by two, so the process terminates. This does not address minimal
degree among all possible unirational maps.
-/

open OMA.S_mo_266677 Finset MvPolynomial
open scoped Classical
namespace ProjectionTower
noncomputable section

lemma productMonomials {α : Type} (s : Finset α) {k : ℕ}
    (u : α → Exponent k) (v : α → ℕ) :
    (∏ j ∈ s, monomial (u j) (v j) : MvPolynomial (Axis k) ℕ) =
      monomial (∑ j ∈ s, u j) (∏ j ∈ s, v j) := by
  induction s using Finset.induction_on with
  | empty => simp [monomial_zero']
  | @insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, prod_insert ha, ih, monomial_mul]

theorem expand (k e t : ℕ) (a : Exponent k) :
    intersection k e t a =
        ∑ f : Row k e → Axis k,
          if profile f = a then ∏ b : Row k e, t * b.val (f b) else 0 := by
  unfold intersection divisor
  rw [Fintype.prod_sum, coeff_sum]
  apply sum_congr rfl
  intro f _
  rw [productMonomials univ (fun b => Finsupp.single (f b) 1)
    (fun b => t * b.val (f b)), coeff_monomial]
  rfl

lemma size (k e : ℕ) : (rows k e).card = conditions k e := by
  unfold rows conditions
  rw [card_finsuppAntidiag_nat_eq_choose, card_univ, Fintype.card_fin,
    show k+1+e-1=k+e by omega]

lemma sizeBound (k e : ℕ) (he : 1 ≤ e) : k+1 ≤ conditions k e := by
  unfold conditions
  rw [← Nat.choose_symm_add]
  have h := Nat.choose_le_choose k (show k+1 ≤ k+e by omega)
  rw [Nat.choose_symm_add, Nat.choose_one_right] at h
  exact h

lemma excess (k e : ℕ) (he : 2 ≤ e) (hk : 0 < k) :
    conditions k e < (k+1) * (2 * conditions k e - 1 - k) := by
  have h := sizeBound k e (by omega)
  have hh : conditions k e ≤ 2 * conditions k e - 1 - k := by omega
  exact lt_of_lt_of_le (by nlinarith : conditions k e < (k+1) * conditions k e)
    (Nat.mul_le_mul_left _ hh)

lemma mass {k e : ℕ} (f : Row k e → Axis k) (w : Axis k → ℕ) :
    (∑ i, profile f i * w i) = ∑ b, w (f b) := by
  simp only [profile, Finsupp.finsetSum_apply, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  simp [Finsupp.single_apply, ite_mul]

lemma profileSize (k e : ℕ) : (∑ i, extremal k e i) = conditions k e := by
  simpa [extremal, Fintype.card_coe, size] using
    mass (k := k) (e := e) (fun b => first b.val) (fun _ => 1)

lemma inRows {k e : ℕ} {b : Exponent k} : b ∈ rows k e ↔ ∑ i, b i = e := by
  simp [rows, mem_finsuppAntidiag]

lemma support {k e : ℕ} {b : Exponent k} (he : 0 < e) (hb : b ∈ rows k e) :
    b.support.Nonempty := by
  rw [Finsupp.support_nonempty_iff]
  intro h
  have u := inRows.mp hb
  rw [h] at u
  simp at u
  omega

lemma firstMem {k : ℕ} {b : Exponent k} (h : b.support.Nonempty) :
    first b ∈ b.support := by
  rw [first, dif_pos h]
  exact min'_mem _ _

lemma firstLe {k : ℕ} {b : Exponent k} {i : Axis k} (h : b i ≠ 0) :
    first b ≤ i := by
  have hi := Finsupp.mem_support_iff.mpr h
  rw [first, dif_pos (show b.support.Nonempty from ⟨i,hi⟩)]
  exact min'_le _ _ hi

def lead {k : ℕ} (b : Exponent k) := b (first b)

lemma positive {k e : ℕ} {b : Exponent k} (he : 0 < e) (hb : b ∈ rows k e) :
    0 < lead b :=
  Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (firstMem (support he hb)))

lemma bounded {k e : ℕ} {b : Exponent k} (hb : b ∈ rows k e) : lead b ≤ e := by
  rw [← inRows.mp hb]
  exact single_le_sum (fun i _ => Nat.zero_le (b i)) (mem_univ (first b))

/-- The lowest possible sum of position indices occurs for just one assignment
of nonzero weight. This replaces extraction from the large Chow polynomial. -/
lemma extreme (k e t : ℕ) :
    intersection k e t (extremal k e) =
      t^(conditions k e) * ∏ b ∈ rows k e, lead b := by
  rw [expand]
  let f : Row k e → Axis k := fun b => first b.val
  rw [sum_eq_single f]
  · rw [if_pos (show profile f = extremal k e from rfl), prod_mul_distrib,
      prod_const, card_univ, Fintype.card_coe, size]
    congr 1
    exact prod_attach (rows k e) lead
  · intro g _ hgf
    by_cases h : profile g = extremal k e
    · rw [if_pos h]
      by_contra hg
      have hv (b : Row k e) (_ : b ∈ univ) : (f b).val ≤ (g b).val := by
        apply firstLe
        intro h0
        exact hg (prod_eq_zero (mem_univ b) (by rw [h0, mul_zero]))
      have ha : (∑ b, (f b).val) = ∑ b, (g b).val := by
        rw [← mass f Fin.val, ← mass g Fin.val, h]
        rfl
      have hh := (sum_eq_sum_iff_of_le hv).mp ha
      exact hgf (funext fun b => Fin.ext (hh b (mem_univ b)).symm)
    · rw [if_neg h]
  · simp

/-- Adding j units to the first positive coordinate of an exponent
vector preserves that coordinate's position. -/
def raise {k : ℕ} (b : Exponent k) (j : ℕ) : Exponent k :=
  b + Finsupp.single (first b) j

lemma same {k : ℕ} {a b : Exponent k} (h : a.support = b.support) :
    first a = first b := by
  unfold first
  simp only [h]

lemma raisedFirst {k : ℕ} {b : Exponent k} (hb : 0 < lead b) (j : ℕ) :
    first (raise b j) = first b := by
  apply same
  ext i
  simp only [Finsupp.mem_support_iff, raise, Finsupp.add_apply, Finsupp.single_apply]
  by_cases hi : first b = i
  · subst i
    unfold lead at hb
    simp [hb.ne']
  · simp [hi]

lemma raisedMass {k : ℕ} (b : Exponent k) (j : ℕ) :
    (∑ i, raise b j i) = (∑ i, b i) + j := by
  simp [raise, Finsupp.single_apply, sum_add_distrib]

lemma lower {k : ℕ} {b : Exponent k} {j : ℕ} (h : j < lead b) :
    ∃ a : Exponent k, raise a j = b := by
  let a := b - Finsupp.single (first b) j
  have ha : first a = first b := by
    apply same
    ext i
    change i ∈ (b - Finsupp.single (first b) j).support ↔ _
    simp only [Finsupp.mem_support_iff, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases hi : first b = i
    · subst i
      unfold lead at h
      simp only [if_true]
      omega
    · simp [hi]
  have he : Finsupp.single (first b) j ≤ b := Finsupp.single_le_iff.mpr h.le
  exact ⟨a, by rw [raise, ha]; exact tsub_add_cancel_of_le he⟩

theorem above (k e j : ℕ) (hj : j < e) :
    ((rows k e).filter fun b => j < lead b).card = conditions k (e-j) := by
  rw [← size]
  symm
  apply card_bij (fun a _ => raise a j)
  · intro a ha
    have hp := positive (by omega : 0 < e-j) ha
    refine mem_filter.mpr ⟨inRows.mpr ?_, ?_⟩
    · rw [raisedMass, inRows.mp ha]
      omega
    · unfold lead at hp ⊢
      rw [raisedFirst hp, raise, Finsupp.add_apply, Finsupp.single_eq_same]
      omega
  · intro a ha b hb hab
    have hm := congrArg first hab
    rw [raisedFirst (positive (by omega : 0 < e-j) ha),
        raisedFirst (positive (by omega : 0 < e-j) hb)] at hm
    rw [raise, raise, hm] at hab
    exact add_right_cancel hab
  · intro b hb
    obtain ⟨hm,hle⟩ := mem_filter.mp hb
    obtain ⟨a,rfl⟩ := lower hle
    refine ⟨a,inRows.mpr ?_,rfl⟩
    have h := inRows.mp hm
    rw [raisedMass] at h
    omega

lemma leadCard (k e j : ℕ) (h₁ : 1 ≤ j) (h₂ : j ≤ e) :
    ((rows k e).filter fun b => lead b = j).card =
      if j = e then k+1 else (k + (e-j)).choose (e-j+1) := by
  have h : ((rows k e).filter fun b => j-1 < lead b).card =
      ((rows k e).filter fun b => lead b = j).card +
      ((rows k e).filter fun b => j < lead b).card := by
    rw [card_filter, card_filter, card_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro b _
    split_ifs <;> omega
  rw [above k e (j-1) (by omega)] at h
  by_cases hje : j = e
  · subst j
    have h0 : ((rows k e).filter fun b => e < lead b) = ∅ := by
      ext b
      simp only [mem_filter, notMem_empty, iff_false, not_and]
      exact fun hb => not_lt.mpr (bounded hb)
    rw [h0, card_empty, add_zero, show e-(e-1)=1 by omega,
      conditions, Nat.choose_one_right] at h
    simpa only [if_true] using h.symm
  · rw [if_neg hje]
    rw [above k e j (by omega), conditions, conditions, show e-(j-1)=e-j+1 by omega,
      ← Nat.add_assoc, Nat.choose_succ_succ] at h
    rw [add_comm] at h
    exact Nat.add_right_cancel h.symm

theorem leadProduct (k e : ℕ) (he : 2 ≤ e) :
    ∏ b ∈ rows k e, lead b = factor k e := by
  have hpos : 1 ≤ e := by omega
  have hm : ∀ b ∈ rows k e, lead b ∈ Icc 1 e :=
    fun _ hb => mem_Icc.mpr ⟨positive hpos hb, bounded hb⟩
  rw [← prod_fiberwise_of_maps_to hm lead]
  have h (j : ℕ) (hj : j ∈ Icc 1 e) :
      (∏ b ∈ (rows k e).filter (fun b => lead b = j), lead b) =
        j ^ (if j = e then k+1 else (k+(e-j)).choose (e-j+1)) := by
    obtain ⟨h1,h2⟩ := mem_Icc.mp hj
    rw [← leadCard k e j h1 h2, ← prod_const]
    exact prod_congr rfl fun _ hb => (mem_filter.mp hb).2
  rw [prod_congr rfl h, ← Ico_insert_right hpos, prod_insert (by simp), if_pos rfl, factor]
  congr 1
  apply prod_congr rfl
  intro j hj
  rw [if_neg (mem_Ico.mp hj).2.ne]

lemma stepDegree (k e t : ℕ) (he : 2 ≤ e) :
    intersection k e t (extremal k e) = t^conditions k e * factor k e := by
  rw [extreme, leadProduct k e he]

lemma factorPositive (k e : ℕ) (he : 2 ≤ e) : 0 < factor k e := by
  have hp : 0 < e := by omega
  exact Nat.mul_pos (pow_pos hp _) (prod_pos fun j hj => pow_pos (mem_Ico.mp hj).1 _)

lemma atOne (d : ℕ) : mapDegree d 1 = formula d ∧ 0 < formula d := by
  constructor
  · apply prod_congr rfl
    intro e he
    rw [stepDegree _ _ _ (mem_Ico.mp he).1, one_pow, one_mul]
  · exact prod_pos fun e he => factorPositive _ _ (mem_Ico.mp he).1

lemma grows (d t : ℕ) (hd : 3 ≤ d) (ht : 1 < t) : mapDegree d 1 < mapDegree d t := by
  rw [(atOne d).1]
  apply prod_lt_prod_of_nonempty
  · exact fun e he => factorPositive _ _ (mem_Ico.mp he).1
  · intro e he
    have h := (mem_Ico.mp he).1
    rw [stepDegree _ _ _ h]
    have hc := sizeBound (center e) e (by omega)
    exact lt_mul_of_one_lt_left (factorPositive _ _ h) (one_lt_pow₀ ht (by omega))
  · exact ⟨2,mem_Ico.mpr ⟨le_rfl,hd⟩⟩

/-- Both examples here use ordinary linear slices inside the incidence
of lines in a cubic on the high-dimensional quartic's projection center. -/
def two (a b : ℕ) : Exponent 1 := Finsupp.single 0 a + Finsupp.single 1 b

def cubic (j : Fin 4) : Row 1 3 :=
  ⟨two j.val (3-j.val), by
    rw [inRows]
    simp [two, Axis, Fin.sum_univ_two, Finsupp.single_apply]
    omega⟩

lemma cubicBi : Function.Bijective cubic := by
  constructor
  · intro i j h
    have u := congrArg (fun b : Row 1 3 => b.val 0) h
    exact Fin.ext (by simpa [cubic, two, Finsupp.single_apply] using u)
  · intro b
    have h := inRows.mp b.property
    rw [Fin.sum_univ_two] at h
    refine ⟨⟨b.val 0, by omega⟩,Subtype.ext ?_⟩
    ext i
    fin_cases i <;> simp [cubic, two, Axis]
    omega

lemma balanced : intersection 1 3 1 (two 2 2) = 45 := by
  have eq := Fintype.prod_bijective cubic cubicBi (fun j => divisor (cubic j).val 1)
      (fun b => divisor b.val 1) (fun _ => rfl)
  rw [intersection, ← eq, Fin.prod_univ_four]
  simp only [divisor, Axis, Nat.reduceAdd, Fin.sum_univ_two, cubic, two, Finsupp.add_apply,
      Finsupp.single_apply, one_mul]
  simp only [add_mul, mul_add, monomial_mul, coeff_add, coeff_monomial,
    Finsupp.ext_iff, Fin.forall_fin_two, Finsupp.add_apply, Finsupp.single_apply]
  decide

lemma examples : ambient 4 = 127 ∧ mapDegree 4 1 = 36 ∧
    ∃ a : Exponent 1, (∑ i, a i) = 4 ∧ intersection 1 3 1 a * mapDegree 3 1 = 90 := by
  refine ⟨by decide, ?_, two 2 2, ?_, ?_⟩
  · rw [(atOne 4).1]
    decide
  · simp [two, Axis, Fin.sum_univ_two, Finsupp.single_apply]
  · rw [balanced, (atOne 3).1]
    decide

end
end ProjectionTower

open ProjectionTower in
theorem OMA.solution : type_of% @OMA.S_mo_266677.main := by
  refine ⟨expand, ?_, atOne, grows, examples⟩
  intro k e he
  exact ⟨size k e, profileSize k e, sizeBound k e (by omega), excess k e he,
    fun t => stepDegree k e t he⟩
