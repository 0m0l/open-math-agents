import OMAStatements.S_mo_178734
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Lemmas
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.BigOperators.Pi

/-!
# A compact quotient by a contracting unipotent group
Source: https://mathoverflow.net/questions/178734/symmetric-spaces-which-are-compact-modulo-the-unipotent-radical-are-compact
Credit: @Cameron-Lyons

The answer is yes. In fact the open orbit already contains all
rational points and U acts trivially. We interpret X⁰(F) as the
F-points of the Zariski-open orbit, as in the question.

Here are details justifying the coordinates of the statement.

* For an involution θ, the twisted conjugacy orbit of 1 in G is
  closed. Over an algebraic closure consider y θ(y) = 1. In right
  trivialization the tangent vectors at y are killed by 1+τ for
  τ = Ad(y) dθ. Twisted conjugation has differential 1−τ, whose
  image is this entire kernel since τ² = 1. Hence every orbit
  is open in this locus, and therefore also closed. This exhibits
  G/G^θ as affine. Passing to an open subgroup H of G^θ gives
  a finite cover, still affine. Alternatively use Matsushima.
* Place finitely many algebra generators of the coordinate ring
  in a finite-dimensional rational G-submodule. Evaluation into
  its dual embeds X equivariantly. See M. Brion, Introduction to
  actions of algebraic groups, Prop. 1.9,
  https://www.numdam.org/item/10.5802/ccirm.1.pdf .
  Restrict to the linear span of X(F), stable under G by Zariski
  density of G(F). Every nonempty analytic open subset of the
  smooth irreducible X(F) is Zariski dense in X, by étale local
  coordinates. Thus O = X⁰(F) is analytically dense. See Poonen,
  Remark 3.5.76, https://math.mit.edu/~poonen/papers/Qpoints.pdf .
* Write B = P(λ) with λ defined over F. Conjugating u in U by
  λ(t) tends to 1 as t tends to zero. One can take λ in the
  derived group. Lift a positive multiple through the central
  isogeny Z(G)° × G_der → G and discard the central component.
  This preserves the parabolic and the contraction property.
  See B. Conrad, Reductive group schemes, pp. 152–153 and 179,
  https://math.stanford.edu/~conrad/papers/luminysga3smf.pdf .
  Take s = λ(π) for a uniformizer π and use a weight basis for
  λ on the span above. Its determinant is one. Evaluating at
  t = πⁿ gives precisely Contracted. These standard facts about
  the input to the theorem are independent of compactness.

The proof uses just one such s. For a largest diagonal modulus,
the corresponding coordinate is U-invariant, because its row
in each conjugate scales every off-diagonal entry by a factor
of modulus at least one. Its absolute value attains a positive
maximum on the compact quotient. Applying s at that maximum
bounds the modulus by one. The determinant now forces equality
in every coordinate, so the same row argument applies to all
of them. Compactness of O and density then finish the proof.
-/

namespace OMA.S_mo_178734

open Function Filter Set MulAction
open scoped Classical Topology BigOperators

noncomputable section

/-! ## Invariant continuous images are compact -/

section

variable {X U : Type*} [TopologicalSpace X] [Group U] [MulAction U X]
  {O : Set X}

lemma compactImage {Y : Type*} [TopologicalSpace Y]
    (compact : CompactSpace (Quotient (orbitSetoid U O)))
    {g : X → Y} (h : Continuous g) (inv : ∀ (u : U) x, g (u • x) = g x) :
    IsCompact (g '' O) := by
  have well : ∀ x y : O, orbitSetoid U O x y → g x.val = g y.val := by
    intro x y r
    change x.val ∈ orbit U y.val at r
    obtain ⟨u, hu⟩ := mem_orbit_iff.mp r
    rw [← hu,inv]
  let q : Quotient (orbitSetoid U O) → Y :=
    Quotient.lift (fun x : O => g x.val) well
  have cont : Continuous q :=
    isQuotientMap_quotient_mk'.continuous_iff.mpr (h.comp continuous_subtype_val)
  have eq : g '' O = range q := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨Quotient.mk _ ⟨x,hx⟩,rfl⟩
    · rintro ⟨w,rfl⟩
      obtain ⟨x,rfl⟩ := Quotient.exists_rep w
      exact ⟨x,x.property,rfl⟩
  rw [eq]
  exact isCompact_range cont

end

/-! ## An invariant eigenfunction cannot expand -/

section

variable {X U : Type*} [TopologicalSpace X] [Group U] [MulAction U X]
  {O : Set X}

lemma boundedEigen {K : Type*} [NormedField K]
    (compact : CompactSpace (Quotient (orbitSetoid U O)))
    {g : X → K} (h : Continuous g) (inv : ∀ (u : U) x, g (u • x) = g x)
    (active : ∃ x ∈ O, g x ≠ 0) {s : X → X} (hs : MapsTo s O O)
    {b : K} (e : ∀ x, g (s x) = b * g x) : ‖b‖ ≤ 1 := by
  obtain ⟨x,hx,nz⟩ := active
  have hx' : g x ∈ g '' O := ⟨x,hx,rfl⟩
  obtain ⟨_,⟨y,hy,rfl⟩,hm⟩ := (compactImage compact h inv).exists_isMaxOn
    ⟨g x,hx'⟩ continuous_norm.continuousOn
  have pos : 0 < ‖g y‖ := (norm_pos_iff.mpr nz).trans_le (hm hx')
  have le : ‖g (s y)‖ ≤ ‖g y‖ := hm ⟨s y,hs hy,rfl⟩
  rw [e,norm_mul] at le
  exact le_of_mul_le_mul_right (le.trans_eq (one_mul _).symm) pos

end

/-! ## Entries under diagonal conjugation -/

section

variable {K ι : Type*} [NormedField K] {a : ι → K}
  {L : (ι → K) →ₗ[K] (ι → K)}

def coord (K : Type*) [NormedField K] (j : ι) : ι → K := Pi.single j 1

lemma scaleCoord (a : ι → K) (n : ℕ) (j : ι) :
    diag a n (coord K j) = (a j ^ n) • coord K j := by
  funext i
  by_cases h : i = j
  · subst i
    rfl
  · simp [diag,coord,h]

lemma scaleEntry (ha : ∀ i, a i ≠ 0) (i j : ι) (n : ℕ) :
    (a i / a j) ^ n * (L (coord K j) i - coord K j i) =
    diag a n (L (diag (fun i => (a i)⁻¹) n (coord K j))) i - coord K j i := by
  have fix : (a i / a j) ^ n * coord K j i = coord K j i := by
    by_cases h : i = j
    · subst i
      rw [div_self (ha j), one_pow, one_mul]
    · simp [coord,h]
  rw [mul_sub,fix,scaleCoord,map_smul,diag,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_pow]
  rw [mul_assoc]

end

/-! ## Each maximal row agrees with the identity -/

section

variable {K ι : Type*} [NormedField K] {a : ι → K}
  {L : (ι → K) →ₗ[K] (ι → K)}

lemma fixedEntry (ha : ∀ i, a i ≠ 0) (h : Contracted a L)
    {i j : ι} (le : ‖a j‖ ≤ ‖a i‖) :
    L (coord K j) i = coord K j i := by
  have lower : 1 ≤ ‖a i / a j‖ := by
    rw [norm_div]
    exact (one_le_div (norm_pos_iff.mpr (ha j))).mpr le
  have lim := ((tendsto_pi_nhds.mp (h (coord K j)) i).sub_const (coord K j i)).norm
  have bound : ‖L (coord K j) i - coord K j i‖ ≤ ‖coord K j i - coord K j i‖ := by
    apply ge_of_tendsto' lim
    intro n
    rw [← scaleEntry ha,norm_mul,norm_pow]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ lower)
  simpa [sub_eq_zero] using bound

lemma fixedRow [Fintype ι] (ha : ∀ i, a i ≠ 0) (h : Contracted a L)
    {i : ι} (top : ∀ j, ‖a j‖ ≤ ‖a i‖) (x : ι → K) : L x i = x i := by
  have exp : (∑ j, x j • coord K j) = x := by
    funext k
    rw [Finset.sum_apply]
    simp [coord, Pi.single_apply]
  calc
    L x i = L (∑ j, x j • coord K j) i := by rw [exp]
    _ = (∑ j, x j • coord K j) i := by
      rw [map_sum,Finset.sum_apply,Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul,Pi.smul_apply,Pi.smul_apply,fixedEntry ha h (top j)]
    _ = x i := by rw [exp]

end

/-! ## Use the determinant to make every row maximal -/

section

variable {K ι : Type*} [NormedField K] {a : ι → K}
  {L : (ι → K) →ₗ[K] (ι → K)}

lemma allUnit [Fintype ι] (ha : ∀ i, a i ≠ 0)
    (vol : 1 ≤ ∏ i, ‖a i‖)
    (bound : ∀ i, (∀ j, ‖a j‖ ≤ ‖a i‖) → ‖a i‖ ≤ 1) :
    ∀ i, ‖a i‖ = 1 := by
  have le : ∀ i, ‖a i‖ ≤ 1 := by
    intro i
    obtain ⟨k,_,ht⟩ := Finset.exists_max_image Finset.univ (fun j => ‖a j‖)
      ⟨i,Finset.mem_univ _⟩
    exact (ht i (Finset.mem_univ _)).trans (bound k (fun j => ht j (Finset.mem_univ _)))
  intro i
  apply (le i).eq_of_not_lt
  intro hi
  have lt : (∏ j, ‖a j‖) < ∏ _ : ι, (1 : ℝ) :=
    Finset.prod_lt_prod (fun j _ => norm_pos_iff.mpr (ha j)) (fun j _ => le j)
      ⟨i,Finset.mem_univ _,hi⟩
  rw [Finset.prod_const_one] at lt
  exact lt.not_ge vol

end

/-! ## Triviality removes the quotient -/

section

variable {X U : Type*} [TopologicalSpace X] [Group U] [MulAction U X]
  {O : Set X}

lemma denseTrivial [T2Space X] (ho : Dense O)
    (compact : CompactSpace (Quotient (orbitSetoid U O)))
    (triv : ∀ (u : U) (x : X), u • x = x) : CompactSpace X ∧ O = univ := by
  have co : IsCompact O := by
    simpa only [image_id] using compactImage compact (g := id) continuous_id triv
  have full : O = univ := co.isClosed.closure_eq.symm.trans ho.closure_eq
  exact ⟨isCompact_univ_iff.mp (full ▸ co),full⟩

end

end

end OMA.S_mo_178734

open OMA.S_mo_178734

theorem OMA.solution : type_of% @OMA.S_mo_178734.main := by
  intro K ι _ _ X U _ _ _ _ O ho s hs f hf sep active a ha vol eigen L equiv shrinks compact
  have units : ∀ i, ‖a i‖ = 1 := by
    refine allUnit ha vol ?_
    intro i top
    refine boundedEigen compact (g := fun x => f x i)
      ((continuous_apply i).comp hf) ?_ (active i) hs (fun x => eigen x i)
    intro u x
    rw [equiv]
    exact fixedRow ha (shrinks u) top (f x)
  have triv : ∀ u : U, ∀ x : X, u • x = x := by
    intro u x
    apply sep
    rw [equiv]
    funext i
    exact fixedRow ha (shrinks u) (fun j => by rw [units,units]) (f x)
  obtain ⟨cx,full⟩ := denseTrivial ho compact triv
  exact ⟨cx,full,triv⟩
