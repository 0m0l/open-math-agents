import OMAStatements.S_mo_481553

/-!
# A nonzero deterministic shift of the interacting Φ⁴₃ law is singular
Source: https://mathoverflow.net/questions/481553/quasi-invariance-of-phi-34-under-translation-by-nonsmooth-shifts
Credit: @Cameron-Lyons

Here is the application of the formal argument. Work on the
three-torus in the setting of the question. The only input from
the singular SPDE concerns the unshifted law. See M. Hairer,
(Lack of) quasi-shift invariance of the Φ⁴₃ measure, in First
Proof, Solutions and Comments, §4 (including Proposition 4.1,
Lemmas 4.3 and 4.4, and the unshifted event B_γ):
https://1stproof.org/documents/FirstProofSolutionsComments.pdf
Related earlier argument: https://hairer.org/Phi4.pdf

Write P_N for the Fourier projection to |k| ≤ N, N = n+2,
u_N = P_N u, c_N for the free-field point variance, and take
the mass and coupling normalization of §4. Other fixed allowed
values change constants, with nonzero interaction essential.
For each fixed real trigonometric polynomial f, that argument
gives almost surely

  ⟨u_N³ - 3c_N u_N + 9c_{N,2} u_N, f⟩ = o((log N)^γ)

for 1/2 < γ < 1, with c_{N,2} bounded below by a positive
multiple of log N for large N. Take d_n = 9c_{N,2} and
L(f)(u) = -⟨u,f⟩. This is cubicLaw since the projections
eventually fix f and the Fourier coefficients separate
distributions. For a different normalization absorb any fixed
nonzero factor in L. Only the unshifted assertion is used.

Take P to be these polynomials, I the normalized integral, X
the real distributions with the cylindrical sigma algebra.
For s = 7/8 take pos and neg to be the H^s and H^(-s) norms.
The dual norm is attained for each nonzero polynomial u by
f = (1-Δ)^s u / ‖u‖_{H^s}, and take f = 0 when u = 0.
Multiplication by fixed f is bounded on H^s, H^s embeds into
L⁴ in three dimensions, and L² embeds into H^(-s). This proves
testEstimates, including the cubic estimate by Hölder.

Verification of the two tightness bounds. A random scalar
depending on N and deterministic f will be called controlled
by p(f) if its tails at K p(f) tend to zero uniformly in N,f
as K grows. A constant times an almost surely finite random
variable times p(f), or an L²(Ω) bound by C p(f), suffices.
Finite sums preserve control. No independence is needed.

At a fixed time write u = G - Y + v as in Proposition 4.1,
with G the stationary linear solution, Y the stationary heat
convolution of its space-time Wick cube, and v almost surely
in C^(1-2κ), κ=1/100. Write subscripts for Fourier projections.
In particular sup_N ‖v_N‖_{H^s} is finite almost surely, by
the Sobolev inclusion with a strict loss. We do not assume
uniform Hölder operator bounds for sharp ball projections.

Put λ_k = 1 + |k|² in the corresponding Fourier units.
The Gaussian modes have covariance proportional to
exp(-λ_k |t-t'|)/λ_k and are orthogonal in the complex L²
inner product. For Y, Wick pairing and the heat integrals give

  E |Ŷ(k)|² ≤ C / λ_k ·
    Σ_{p+q+r=k} 1/(λ_p λ_q λ_r (λ_k + λ_p + λ_q + λ_r)).

Indeed the double integral of exp(-a(t+r)-b|t-r|) over the
positive quadrant is 1/(a(a+b)). One can first use finite
Gaussian cutoffs. Bounding the last denominator from below
by λ_k^(3/4) (λ_p λ_q λ_r)^(1/12), the remaining convolution
is bounded by Young's inequality, since λ^(-13/12) belongs
to ℓ^(3/2) in dimension three. Thus E |Ŷ(k)|² ≤ C λ_k^(-7/4),
a summable bound. Translation invariance diagonalizes the
covariance. Combining these estimates with the bound on v_N
shows ⟨u_N,f⟩ is controlled by ‖f‖_{H^(-s)}. This is the
first tightness assertion.

For the square, G_N² - c_N tested against f has variance
bounded by C ‖f‖₂² by Wick pairing and
sup_k Σ_p 1/(λ_p λ_{k-p}) ≤ Σ_p 1/λ_p² < ∞.
The mixed product G_N Y_N is bounded almost surely in
C^(-1/2-κ) by Lemma 4.4 with the identity polynomial, hence
in H^(-s). Also ‖Y_N‖₄ is uniformly tight. Indeed the
point variance is bounded by the summable estimate above
and third-chaos hypercontractivity bounds the fourth moment.
Together with the H^s bound on v_N this handles (v_N-Y_N)²
in L². Finally

  |⟨G_N v_N,f⟩| ≤ ‖v_N‖_{H^s} ‖G_N f‖_{H^(-s)},
  E ‖G_N f‖_{H^(-s)}²
    ≤ C ‖f‖₂² sup_m Σ_k λ_k^(-s) λ_{k-m}^(-1)
    ≤ C' ‖f‖₂².

Both sequences in the convolution are square summable.
Use a union bound on the two factors. This proves control
of ⟨u_N²-c_N,f⟩ by ‖f‖_{H^s}, the second tightness assertion.

The Lean theorem below starts with precisely these unshifted
estimates. A nonzero common submeasure would force a uniform
H^s bound on every P_N h by testing against its norming dual
polynomial. The cubic law forces a growing difference on a
fixed set of positive common mass. Expansion and the two
bounds give a point in that set where the same difference
stays bounded. All tests here can depend on N and h, but
never on the sample. No product with an unregularized shift
is required.
-/

namespace OMA.S_mo_481553

open Filter Set Function MeasureTheory
open scoped Classical Topology ENNReal

noncomputable section

/-! ## Two exceptional sets and uniformity on a positive piece -/

section

variable {X : Type} [MeasurableSpace X] {μ ν : Measure X}

lemma outside {A B S : Set X} (hA : ν A < ν S / 2) (hB : ν B < ν S / 2) :
    ∃ x ∈ S, x ∉ A ∧ x ∉ B := by
  by_contra! hf
  have hsub : S ⊆ A ∪ B := by
    intro x hx
    by_cases ha : x ∈ A
    · exact Or.inl ha
    · exact Or.inr (hf x hx ha)
  have h := (measure_mono hsub).trans (measure_union_le A B (μ := ν))
  exact (not_lt_of_ge h) ((ENNReal.add_lt_add hA hB).trans_eq (ENNReal.add_halves _))

lemma uniformPiece (hn : ν ≠ 0) (q : ℕ → X → Prop)
    (hq : ∀ᵐ x ∂ν, ∀ᶠ n in atTop, q n x) :
    ∃ N : ℕ, 0 < ν {x | ∀ n ≥ N, q n x} := by
  by_contra! hf
  have hzero : ν (⋃ N : ℕ, {x | ∀ n ≥ N, q n x}) = 0 := by
    apply measure_iUnion_null
    exact fun i => nonpos_iff_eq_zero.mp (hf i)
  have hz : ∀ᵐ x ∂ν, x ∉ ⋃ N : ℕ, {x | ∀ n ≥ N, q n x} := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using hzero
  have : NeZero ν := ⟨hn⟩
  obtain ⟨x, hx, hxf⟩ := (hq.and hz).exists
  obtain ⟨N, hN⟩ := eventually_atTop.1 hx
  exact hxf (mem_iUnion.2 ⟨N, hN⟩)

variable [AddCommGroup X] [MeasurableAdd X]

lemma shiftedBound {h : X} (hle : ν ≤ μ.map (fun x => x + h)) (A : Set X) :
    ν {x | x - h ∈ A} ≤ μ A := by
  calc
    _ ≤ (μ.map (fun x => x + h)) {x | x - h ∈ A} := hle _
    _ = _ := by
      change (μ.map (MeasurableEquiv.addRight h)) _ = _
      rw [(MeasurableEquiv.addRight h).measurableEmbedding.map_apply]
      congr 1
      ext x
      change x + h - h ∈ A ↔ _
      rw [add_sub_cancel_right]

end

/-! ## Overlap forces regularity of the deterministic shift -/

section

variable {P X : Type} [CommRing P] [AddCommGroup X] [MeasurableSpace X]
    [MeasurableAdd X] {μ ν : Measure X}
    {I : P →+ ℝ} {pos neg : P → ℝ} {U : ℕ → X →+ P}
    {a : ℕ → P} {d : ℕ → ℝ} {L : P → X →+ ℝ}

lemma overlapBound (he : testEstimates I pos neg)
    (hl : tight μ I (fun n x => U n x) neg) {h : X}
    (hn : ν ≠ 0) (h0 : ν ≤ μ) (h1 : ν ≤ μ.map (fun x => x + h)) :
    ∃ R : ℝ, 0 < R ∧ ∀ n, pos (U n h) ≤ R := by
  obtain ⟨K, hK, htail⟩ := hl _ (ENNReal.half_pos (Measure.measure_univ_ne_zero.2 hn))
  refine ⟨K + K, add_pos hK hK, fun n => ?_⟩
  obtain ⟨f, hf, heq⟩ := he.2.2.1 (U n h)
  let A : Set X := {x | K * neg f < |I (U n x * f)|}
  have ht : μ A < ν univ / 2 := htail n f
  obtain ⟨x, _, hx, hy⟩ :=
    outside ((h0 A).trans_lt ht) ((shiftedBound h1 A).trans_lt ht)
  have hu : K * neg f ≤ K := mul_le_of_le_one_right hK.le hf
  have hleft : |I (U n x * f)| ≤ K := (not_lt.mp hx).trans hu
  have hright : |I (U n (x-h) * f)| ≤ K := (not_lt.mp hy).trans hu
  have he' : I (U n x * f) - I (U n (x-h) * f) = pos (U n h) := by
    rw [← map_sub, ← sub_mul, ← map_sub, sub_sub_cancel, heq]
  rw [← he', sub_eq_add_neg]
  exact add_le_add ((le_abs_self _).trans hleft)
    ((neg_le_abs _).trans hright)

end

/-! ## Expansion in the algebra of test functions -/

section

variable {P : Type} [CommRing P]

lemma diffFormula (I : P →+ ℝ) (a x u f : P) :
    I (cubic a x * f) - I (cubic a (x-u) * f) =
      3 * I ((x^2-a) * (u*f)) - 3 * I (x * (u^2*f)) + I (u^3*f) := by
  let b := (x^2-a) * (u*f)
  let c := x * (u^2*f)
  have hh : cubic a x * f - cubic a (x-u) * f =
      b + b + b - (c + c + c) + u^3*f := by
    dsimp [b, c, cubic]
    ring
  rw [← map_sub, hh, map_add, map_sub, map_add, map_add, map_add, map_add]
  change I b + I b + I b - (I c + I c + I c) + _ = 3 * I b - 3 * I c + _
  ring

lemma numericBound {a b c X Y Z : ℝ} (ha : |a| ≤ X) (hb : |b| ≤ Y) (hc : |c| ≤ Z) :
    |3 * a - 3 * b + c| ≤ 3 * X + 3 * Y + Z := by
  apply (abs_add_le _ _).trans
  refine add_le_add ((abs_sub _ _).trans ?_) hc
  rw [abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 3 by norm_num)]
  exact add_le_add (mul_le_mul_of_nonneg_left ha (by norm_num))
    (mul_le_mul_of_nonneg_left hb (by norm_num))

lemma differenceBound {I : P →+ ℝ} {pos neg : P → ℝ}
    {a x u f : P} {C R K J : ℝ} (hC : 0 < C) (hK : 0 < K) (hJ : 0 < J)
    (hprod : pos (u * f) ≤ C * pos u ∧ neg (u^2 * f) ≤ C * (pos u)^2 ∧
      |I (u^3*f)| ≤ C * (pos u)^3)
    (hmin : 0 ≤ pos u) (hr : pos u ≤ R)
    (hlin : |I (x * (u^2*f))| ≤ K * neg (u^2*f))
    (hsq : |I ((x^2-a) * (u*f))| ≤ J * pos (u*f)) :
    |I (cubic a x * f) - I (cubic a (x-u) * f)| ≤
      3 * (J * (C*R)) + 3 * (K * (C*R^2)) + C*R^3 := by
  rw [diffFormula]
  apply numericBound
  · refine hsq.trans ?_
    exact mul_le_mul_of_nonneg_left (hprod.1.trans (mul_le_mul_of_nonneg_left hr hC.le)) hJ.le
  · refine hlin.trans (mul_le_mul_of_nonneg_left (hprod.2.1.trans ?_) hK.le)
    gcongr
  · refine hprod.2.2.trans ?_
    gcongr

end

/-! ## The unshifted cubic law detects a nonzero translation -/

section

variable {P X : Type} [CommRing P] [AddCommGroup X] [MeasurableSpace X]
    [MeasurableAdd X] {μ ν : Measure X}
    {I : P →+ ℝ} {pos neg : P → ℝ} {U : ℕ → X →+ P}
    {a : ℕ → P} {d : ℕ → ℝ} {L : P → X →+ ℝ}

def delta (I : P →+ ℝ) (U : ℕ → X →+ P) (a : ℕ → P) (f : P) (h : X) (n : ℕ) (x : X) :=
  I (cubic (a n) (U n x) * f) - I (cubic (a n) (U n (x-h)) * f)

lemma detect (hc : cubicLaw μ I U a d L) {h : X} (hne : h ≠ 0)
    (hn : ν ≠ 0) (h0 : ν ≤ μ) (h1 : ν ≤ μ.map (fun x => x + h)) :
    ∃ (f : P) (b : ℝ) (N : ℕ) (S : Set X), 0 < b ∧ 0 < ν S ∧
      ∀ n ≥ N, ∀ x ∈ S, b * d n < |delta I U a f h n x| := by
  obtain ⟨f, hf⟩ := hc.2.1 h hne
  let b := |L f h| / 2
  have hb : 0 < b := half_pos (abs_pos.2 hf)
  have hb' : b < |L f h| := half_lt_self (abs_pos.2 hf)
  let p := fun x : X => Tendsto (fun n => I (cubic (a n) (U n x) * f) / d n)
    atTop (𝓝 (L f x))
  have hx : ∀ᵐ x ∂ν, p x := (hc.2.2 f).filter_mono (ae_mono h0)
  have hy : ∀ᵐ x ∂ν, p (x-h) := by
    apply Eventually.filter_mono (ae_mono h1)
    change ∀ᵐ x ∂(μ.map (MeasurableEquiv.addRight h)), p (x-h)
    rw [(MeasurableEquiv.addRight h).measurableEmbedding.ae_map_iff]
    change ∀ᵐ x ∂μ, p (x + h - h)
    simp only [add_sub_cancel_right]
    exact hc.2.2 f
  let q := fun n x => b * d n < |delta I U a f h n x|
  have hq : ∀ᵐ x ∂ν, ∀ᶠ n in atTop, q n x := by
    filter_upwards [hx, hy] with x hs ht
    have hd : Tendsto (fun n => delta I U a f h n x / d n) atTop (𝓝 (L f h)) := by
      have hsub := Tendsto.sub hs ht
      rw [← map_sub, sub_sub_cancel] at hsub
      simpa only [delta, sub_div] using hsub
    filter_upwards [hd.abs.eventually_const_lt hb', hc.1.eventually_gt_atTop 0] with n hl hp
    rw [abs_div, abs_of_pos hp, lt_div_iff₀ hp] at hl
    exact hl
  obtain ⟨N, hN⟩ := uniformPiece hn q hq
  exact ⟨f, b, N, {x | ∀ n ≥ N, q n x}, hb, hN, fun n hh x hxs => hxs n hh⟩

end

end

end OMA.S_mo_481553

open OMA.S_mo_481553 Filter Set MeasureTheory
open scoped Classical ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_481553.main := by
  intro P X _ _ _ _ μ _ I pos neg U a d L he hl hs hc h hne
  apply Measure.mutuallySingular_of_disjoint
  intro ν h0 h1
  suffices hν : ν = 0 by rw [hν]; exact bot_le
  by_contra hn
  obtain ⟨R, hR, hbound⟩ := overlapBound he hl hn h0 h1
  obtain ⟨f, b, N, S, hb, hS, hlarge⟩ := detect hc hne hn h0 h1
  obtain ⟨C, hC, hprod⟩ := he.2.2.2 f
  obtain ⟨K, hK, hlinear⟩ := hl _ (ENNReal.half_pos hS.ne')
  obtain ⟨J, hJ, hsquare⟩ := hs _ (ENNReal.half_pos hS.ne')
  let M := 3 * (J * (C*R)) + 3 * (K * (C*R^2)) + C*R^3
  obtain ⟨n, hN, hd⟩ := ((eventually_ge_atTop N).and
    (hc.1.eventually_gt_atTop (M / b))).exists
  let u := U n h
  obtain ⟨x, hx, hx₁, hx₂⟩ := outside
    ((h0 _).trans_lt (hlinear n (u^2*f))) ((h0 _).trans_lt (hsquare n (u*f)))
  have hsmall : |delta I U a f h n x| ≤ M := by
    unfold delta
    rw [map_sub]
    exact differenceBound hC hK hJ (hprod u) (he.1 u) (hbound n)
      (not_lt.mp hx₁) (not_lt.mp hx₂)
  exact (not_lt_of_ge hsmall) (((div_lt_iff₀' hb).mp hd).trans (hlarge n hN x hx))
