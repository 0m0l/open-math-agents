import OMAStatements.S_mo_95900

/-!
# The ceiling fails, and a universal correction

Source: https://mathoverflow.net/questions/95900
Credit: @Cameron-Lyons

Geometric identification of the cohomology presentations used below.

1. A counterexample with literal equality of cycles. Over the complex
field take the quotient of the punctured affine plane by the action
λ(X,Y) = (λX, λ^a Y), a a positive integer. It is the root stack of
P¹ along the point P = [0:1] of order a. Indeed the coarse map is
[X:Y] ↦ [X^a:Y]. Where X is invertible we get the ordinary line with
coordinate Y/X^a. On the other chart it is [A¹/μ_a], with coarse
coordinate x^a at x=0. These are smooth toric charts, with finite
stabilizers, projective coarse space and trivial generic stabilizer.
The reduced divisor D at X=0 is Cartier, π*P = aD, and the residual
gerbe over the point has degree 1/a (the atlas of the gerbe has degree
a). Thus π_*(a[D]) = [P] even as cycles.

The invariant section X of the weight-one line bundle cuts out D.
Sections of its m-th tensor power on either chart are the degree-m
part of the corresponding localization. This follows directly from
equivariant descent, f(λX,λ^aY) = λ^m f(X,Y). The two charts and
their overlap are acyclic for these sheaves: localization gives affine
rings and taking a graded piece is exact. In the common Laurent ring
the first chart allows j ≥ 0 for X^i Y^j, the second allows i ≥ 0,
and both require i + a j = m. The kernel of the Čech difference is
their intersection. Its cokernel has the monomials with i,j both
negative as basis, since the image is the span of the remaining
monomials. There are no higher groups. This proves the stated Line
model without using a coarse-space rounding formula.

In particular, take a=2. At m=1 only X survives in degree zero, while
the ceiling gives two sections. At m=-3, X^(-1)Y^(-1) survives in
degree one, while the ceiling gives none. In fact the Euler
characteristic determines the unique coarse twist, including the
acyclic case of twist -1. The proof computes it and also constructs
the isomorphisms on the correct twist by reindexing Laurent monomials.

2. The replacement on a general fan. We work with split toric charts
in characteristic zero. Let the stack ray over the primitive coarse
ray v_r have ramification index e_r, so a torus character χ^u has
valuation e_r v_r(u) there. This can also be read directly from the
local parameter, whose e_r-th power is a coarse parameter up to a
unit. An invariant divisor D with coefficients d_r has local sections
on a cone consisting of finite sums of characters with
    e_r v_r(u) + m d_r ≥ 0
on all its rays. Indeed away from the invariant divisors we have the
torus, and regularity extends across codimension two by normality.
The character condition is termwise by the torus weight decomposition.
A Cartier divisor has a rational trivialization and hence trivial
generic stabilizer character. One may move it to the boundary using
a trivialization over the torus, whose Laurent ring is factorial.
For the quotient and root descriptions of the charts see Fantechi,
Mann and Nironi, https://arxiv.org/abs/0708.1254.

On an intersection of invariant affine charts the rays are exactly
the common rays, and restriction is inclusion in the Laurent ring.
The inverse image charts are acyclic: in Cox coordinates one
localizes the variables outside the cone and takes invariants of a
diagonalizable group, an exact operation by grading. The coarse
charts are affine. Thus the alternating Čech cochains, indexed here
by ordered tuples with repetitions, compute both cohomologies. The
coboundary preserves the support conditions and its square is zero
since each double omission occurs twice with opposite signs.
The quotient by the preimage of boundaries in cycles is ordinary
cohomology. The proof below identifies all allowed sets on the nose,
so it identifies the complexes, in every degree and for every m.

Consequently one uses the coarse divisorial sheaf with coefficients
floor(m d_r/e_r). This is reflexive if the divisor is only Weil.
For the usual single root with π*D' = aD the result is O(floor(m/a)D').
Compare the root-stack formula of Bayer and Cadman, equation (2.1.1),
https://www.maths.ed.ac.uk/~abayer/Bmur-quantum-coh-and-rth-root.pdf.
Pushforward of a cycle class alone does not justify replacing
coefficientwise rounding by rounding a class.

3. General obstruction. The rational pushforward of the ray cycle
has coefficient 1/(g e_r), where g is the generic stabilizer order.
For a[D] pushing to a ray class, clear denominators by b>0 in the
coarse character-divisor sequence. This gives exactly the last
displayed hypothesis of main (t is the character of the principal
difference). On a complete fan a linear function nonnegative on every
ray vanishes: each vector and its negative lie in cones. A weight u
of a section of O(-D) would make b a u - t nonnegative on every ray
and strictly positive at ρ. Hence there is no such weight. If a>1,
the proposed ceiling for m=-1 is zero, and the constant character
gives a coarse section. This argument also works when the stated
equality is interpreted modulo rational linear equivalence.
-/

noncomputable section

namespace ToricComparison
open OMA.S_mo_95900

variable {K M R J : Type} [Field K] [AddCommGroup M]

private theorem roundDown (e d x : ℤ) (he : 0 < e) :
    0 ≤ e * x + d ↔ 0 ≤ x + d / e := by
  have cut := Int.le_ediv_iff_mul_le (a := -x) (b := d) he
  rw [neg_mul, mul_comm x e] at cut
  omega

omit [AddCommGroup M] in
private theorem sameCoh (K : Type) [Field K] (cover : J → Set R) (i : ℕ)
    {A B : R → Set M} (eq : A = B) :
    Nonempty (Coh K cover A i ≃ₗ[K] Coh K cover B i) := by
  subst B
  exact ⟨LinearEquiv.refl _ _⟩

private def columns (q : ℤ) (i : ℕ) : Finset ℤ :=
  if i = 0 then Finset.Icc 0 q else if i = 1 then Finset.Icc (q+1) (-1) else ∅

private theorem monomial_iff {a : ℤ} (ha : 0 < a) (m x y : ℤ) (i : ℕ) :
    (x,y) ∈ monomials a m i ↔ x + a*y = m ∧ y ∈ columns (m / a) i := by
  have cut : y ≤ m / a ↔ a*y ≤ m := by
    rw [Int.le_ediv_iff_mul_le ha, mul_comm y a]
  by_cases hi : i = 0
  · subst i
    simp [monomials, columns]
    omega
  by_cases hj : i = 1
  · subst i
    simp [monomials, columns]
    omega
  · simp [monomials, columns, hi, hj]

private def readColumn {a : ℤ} (ha : 0 < a) (m : ℤ) (i : ℕ) :
    ↥(monomials a m i) ≃ ↥(columns (m / a) i) where
  toFun p := ⟨p.1.2, ((monomial_iff ha m p.1.1 p.1.2 i).mp p.2).2⟩
  invFun j := ⟨(m - a*j.1, j.1), (monomial_iff ha _ _ _ _).mpr ⟨sub_add_cancel _ _, j.2⟩⟩
  left_inv p := by
    have h := ((monomial_iff ha m p.1.1 p.1.2 i).mp p.2).1
    exact Subtype.ext (Prod.ext (show m - a*p.1.2 = p.1.1 by omega) rfl)
  right_inv _ := rfl

private theorem dimension (K : Type) [Field K] {a : ℤ} (ha : 0 < a) (m : ℤ) (i : ℕ) :
    Module.finrank K (Line K a m i) = (columns (m / a) i).card := by
  let e : Line K a m i ≃ₗ[K] (↥(columns (m / a) i) →₀ K) :=
    Finsupp.domLCongr (readColumn ha m i)
  rw [e.finrank_eq, Module.finrank_finsupp_self, Fintype.card_coe]

private theorem euler (K : Type) [Field K] {a : ℤ} (ha : 0 < a) (m : ℤ) :
    (Module.finrank K (Line K a m 0) : ℤ) - Module.finrank K (Line K a m 1) = m / a + 1 := by
  rw [dimension K ha, dimension K ha]
  simp only [columns, if_true, Nat.one_ne_zero, if_false, Int.card_Icc]
  omega

private theorem exactTwist (K : Type) [Field K] (a m q : ℤ) (ha : 0 < a) :
    (∀ i, Nonempty (Line K a m i ≃ₗ[K] Line K 1 q i)) ↔ q = m / a := by
  constructor
  · intro h
    obtain ⟨e⟩ := h 0
    obtain ⟨f⟩ := h 1
    have H := euler K ha m
    rw [e.finrank_eq, f.finrank_eq, euler K (by decide : (0 : ℤ) < 1), Int.ediv_one] at H
    omega
  · rintro rfl i
    have g := readColumn (by decide : (0 : ℤ) < 1) (m / a) i
    rw [Int.ediv_one] at g
    exact ⟨Finsupp.domLCongr ((readColumn ha m i).trans g.symm)⟩

private theorem noMonomial [DecidableEq R]
    (v : R → M →+ ℤ) (e d : R → ℤ) (ρ : R) (a b g : ℤ) (t : M)
    (complete : ∀ u, (∀ r, 0 ≤ v r u) → ∀ r, v r u = 0)
    (he : ∀ r, 0 < e r) (ha : 1 < a) (hb : 0 < b) (hg : 0 < g)
    (hpush : ∀ r, b * a * d r = e r * ((if r = ρ then b * g else 0) + v r t)) :
    IsEmpty ↥(whole (allowed v e (fun r => -d r))) := by
  refine ⟨fun u => ?_⟩
  have hba : 0 < b * a := mul_pos hb (by omega)
  have bound (r) : (if r = ρ then b * g else 0) ≤ v r ((b*a) • u.val - t) := by
    have h : 0 ≤ e r * v r u.val + -d r := u.property r
    have hv := mul_le_mul_of_nonneg_left (show d r ≤ e r * v r u.val by omega) hba.le
    rw [hpush r, ← mul_assoc, mul_comm (b*a) (e r), mul_assoc] at hv
    have hl := le_of_mul_le_mul_left hv (he r)
    rw [map_sub, map_zsmul, zsmul_eq_mul, Int.cast_id]
    omega
  have pos : 0 < b*g := mul_pos hb hg
  have h := complete ((b*a) • u.val - t) (fun r => le_trans (by split <;> omega) (bound r)) ρ
  have s := bound ρ
  rw [if_pos rfl, h] at s
  exact (not_lt_of_ge s) pos

end ToricComparison

open OMA.S_mo_95900 ToricComparison

theorem OMA.solution : type_of% @OMA.S_mo_95900.main := by
  refine ⟨?_, exactTwist, ?_, ?_, ?_⟩
  · intro K inst R M J grp cover v e d he m i
    apply sameCoh
    funext r
    ext u
    simp only [allowed, Set.mem_ofPred_eq, one_mul]
    exact roundDown _ _ _ (he r)
  · intro K inst a m ha
    rw [exactTwist K _ _ _ ha, ceilRatio, Int.neg_ediv, Int.sign_eq_one_of_pos ha]
    split <;> omega
  · intro K inst
    constructor
    · rintro ⟨f⟩
      have h := f.finrank_eq
      rw [dimension K (by decide : (0:ℤ)<2), dimension K (by decide : (0:ℤ)<1)] at h
      exact (by decide : (columns (1 / 2) 0).card ≠ (columns (ceilRatio 1 2 / 1) 0).card) h
    · rintro ⟨f⟩
      have h := f.finrank_eq
      rw [dimension K (by decide : (0:ℤ)<2), dimension K (by decide : (0:ℤ)<1)] at h
      exact (by decide : (columns (-3 / 2) 1).card ≠ (columns (ceilRatio (-3) 2 / 1) 1).card) h
  · intro K inst R M grp dec v e d ρ a b g t complete he ha hb hg hpush
    let _ := noMonomial v e d ρ a b g t complete he ha hb hg hpush
    have hc : ceilRatio (-1) a = 0 := by
      simp [ceilRatio, Int.ediv_eq_zero_of_lt (by decide : (0:ℤ) ≤ 1) ha]
    let z : ↥(whole (allowed v (fun _ => 1) (fun r => if r = ρ then ceilRatio (-1) a else 0))) :=
      ⟨0, by intro r; simp [allowed, hc]⟩
    rintro ⟨iso⟩
    obtain ⟨f, hf⟩ := iso.surjective (Finsupp.single z 1)
    have e0 : f = 0 := by
      ext i
      exact isEmptyElim i
    rw [e0, map_zero] at hf
    have hz := DFunLike.congr_fun hf z
    simp at hz
