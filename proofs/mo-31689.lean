import OMAStatements.S_mo_31689

/-!
# Finite equivalence implies weak equivalence of fractional ideals
Credit: @Oceanswave

Choose a denominator d for I and a nonzero t in I, and set c = dt in R.
Lift the image of t under the given equivalence modulo c² to y in J.
For any corresponding x in I and b in J, linearity and c x = (d x)t
give c b ≡ (d x)y modulo c²J. Thus multiplication by d y / c carries
I into J and realizes the given correspondence modulo cJ. Finally cJ
already lies in I(J:I), since dJ lies in (J:I). Interchange I and J.
-/

open nonZeroDivisors
namespace FiniteEquivalence

variable {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
abbrev Carrier (I : FractionalIdeal R⁰ K) := ↥(I : Submodule R K)
abbrev modulus (I : FractionalIdeal R⁰ K) (a : R) : Submodule R (Carrier I) :=
  Ideal.span {a} • ⊤

theorem one_direction (I J : FractionalIdeal R⁰ K) (hI : I ≠ 0)
    (H : ∀ a : R, a ≠ 0 → Nonempty ((Carrier I ⧸ modulus I a) ≃ₗ[R] (Carrier J ⧸ modulus J a))) :
    (J / I) * I = J := by
  classical
  obtain ⟨d,hd,hden⟩ := I.isFractional
  obtain ⟨t,ht,htI⟩ := FractionalIdeal.exists_ne_zero_mem_isInteger hI
  let c := d*t
  have hc : c ≠ 0 := mul_ne_zero (nonZeroDivisors.ne_zero hd) ht
  let A := algebraMap R K
  have hcK : A c ≠ 0 := mt IsFractionRing.to_map_eq_zero_iff.mp hc
  let tI : Carrier I := ⟨A t,htI⟩
  obtain ⟨F⟩ := H (c^2) (pow_ne_zero _ hc)
  let qI := (modulus I (c^2)).mkQ
  let qJ := (modulus J (c^2)).mkQ
  obtain ⟨y,hy⟩ := (modulus J (c^2)).mkQ_surjective (F (qI tI))
  let m : K := A d * (y:K) / A c
  have correspondence (x : Carrier I) (b : Carrier J) (h : F (qI x) = qJ b) :
      ∃ w : Carrier J, (b:K) = m * (x:K) + A c * (w:K) := by
    obtain ⟨s,hs⟩ := hden x x.property
    change A s = d • (x:K) at hs
    rw [Algebra.smul_def] at hs
    have hcx : c • x = s • tI := by
      apply Subtype.ext
      change c • (x:K) = s • A t
      simp only [Algebra.smul_def]
      change A (d*t) * (x:K) = A s * A t
      rw [map_mul,hs]
      ring
    have he : qJ (c • b) = qJ (s • y) := by
      rw [map_smul,map_smul,← h,hy,← F.map_smul,← F.map_smul,← qI.map_smul,← qI.map_smul,hcx]
    have hm := (Submodule.Quotient.eq (modulus J (c^2))).mp he
    change c • b - s • y ∈ (Ideal.span {c^2} : Ideal R) • (⊤ : Submodule R (Carrier J)) at hm
    rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at hm
    obtain ⟨w,_,hw⟩ := hm
    refine ⟨w, ?_⟩
    have hw' := congrArg Subtype.val hw
    change (c^2) • (w:K) = c • (b:K) - s • (y:K) at hw'
    simp only [Algebra.smul_def,map_pow] at hw'
    change A c ^ 2 * (w:K) = A c * (b:K) - A s * (y:K) at hw'
    rw [hs] at hw'
    dsimp only [m]
    field_simp [hcK]
    linear_combination -hw'
  have hm : m ∈ J / I := by
    apply (FractionalIdeal.mem_div_iff_of_ne_zero hI).mpr
    intro x hx
    let xx : Carrier I := ⟨x,hx⟩
    obtain ⟨b,hb⟩ := (modulus J (c^2)).mkQ_surjective (F (qI xx))
    obtain ⟨w,hw⟩ := correspondence xx b hb.symm
    have he : m*x = (b:K) - c • (w:K) := by
      rw [Algebra.smul_def]
      change (b:K) = m*x + A c*(w:K) at hw
      linear_combination -hw
    rw [he]
    exact (J : Submodule R K).sub_mem b.property ((J : Submodule R K).smul_mem c w.property)
  apply le_antisymm ((FractionalIdeal.le_div_iff_mul_le hI).mp le_rfl)
  intro b hb
  let bb : Carrier J := ⟨b,hb⟩
  obtain ⟨u,hu⟩ := F.surjective (qJ bb)
  obtain ⟨x,hx⟩ := (modulus I (c^2)).mkQ_surjective u
  obtain ⟨w,hw⟩ := correspondence x bb (by rw [show qI x = u from hx,hu])
  have hdw : A d * (w:K) ∈ J / I := by
    apply (FractionalIdeal.mem_div_iff_of_ne_zero hI).mpr
    intro z hz
    obtain ⟨s,hs⟩ := hden z hz
    change A s = d • z at hs
    rw [Algebra.smul_def] at hs
    have he : A d * (w:K) * z = s • (w:K) := by
      rw [Algebra.smul_def]
      change _ = A s * _
      rw [hs]
      ring
    rw [he]
    exact (J : Submodule R K).smul_mem s w.property
  have herr : A c * (w:K) ∈ (J/I)*I := by
    have he : A c * (w:K) = (A d * (w:K)) * A t := by dsimp only [c]; rw [map_mul]; ring
    rw [he]
    exact FractionalIdeal.mul_mem_mul hdw htI
  change b = _ at hw
  rw [hw]
  exact ((↑((J/I)*I)) : Submodule R K).add_mem (FractionalIdeal.mul_mem_mul hm x.property) herr

end FiniteEquivalence

theorem OMA.solution : type_of% @OMA.S_mo_31689.main := by
  intro R K _ _ _ _ _ _ _ I J hI hJ H
  refine ⟨J/I,I/J,?_,?_⟩
  · rw [mul_comm]
    exact FiniteEquivalence.one_direction I J hI H
  · rw [mul_comm]
    exact FiniteEquivalence.one_direction J I hJ fun a ha => (H a ha).map LinearEquiv.symm
