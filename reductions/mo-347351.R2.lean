import OMAStatements.S_mo_347351

/-!
# An annulus test for spherical energy minimization

Credit: @Deldor14. Source: Josiah Park, MathOverflow 347351.
An infinite support supplies arbitrarily small closed annuli about ONE
point, each carrying a strictly positive, possibly tiny mass. A cover by
balls transfers these constraints to a finite probability simplex.
The last step asks for a strict quadratic separation on that simplex.
Its variables are finite configurations, real matrices and weights.
Neither a cardinality bound uniform over minimizers nor an assumed
regularity of their mass distribution is required.
-/
namespace OMA.R_mo_347351_R2

open MeasureTheory OMA.S_mo_347351

/-- Detect an accumulation point by mass on annuli. -/
def H1 : Prop :=
  ∀ (μ : Measure Sphere), IsProbabilityMeasure μ → μ.support.Infinite →
    ∃ x : Sphere, ∀ ε : ℝ, 0 < ε →
      ∃ r : ℝ, 0 < r ∧ 0 < μ.real {y | r ≤ dist y x ∧ dist y x ≤ ε}

/-- Lower quadrature with simultaneous control of every radial interval. -/
def H2 : Prop :=
  ∀ (μ : Measure Sphere), IsProbabilityMeasure μ →
    ∀ K : Sphere → Sphere → ℝ, Continuous (Function.uncurry K) →
    ∀ (n : ℕ) (u : Fin n → Sphere) (η : ℝ), (∀ y : Sphere, ∃ i, dist y (u i) < η) →
    ∀ L : Fin n → Fin n → ℝ,
      (∀ i j y z, dist y (u i) < η → dist z (u j) < η → L i j ≤ K y z) →
    ∃ w : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∀ (x : Sphere) (r s : ℝ), μ.real {y | r ≤ dist y x ∧ dist y x ≤ s} ≤
        ∑ i, if r - η ≤ dist (u i) x ∧ dist (u i) x ≤ s + η then w i else 0) ∧
      (∑ i, w i * ∑ j, w j * L i j) ≤ ∫ y, (∫ z, K y z ∂μ) ∂μ

/-- Any finite comparison configuration gives a probability measure. -/
def H3 : Prop :=
  ∀ (K : Sphere → Sphere → ℝ) (k : ℕ) (v : Fin k → Sphere) (b : Fin k → ℝ),
    (∀ i, 0 ≤ b i) → (∑ i, b i) = 1 →
    ∃ ν : Measure Sphere, IsProbabilityMeasure ν ∧
      (∫ y, (∫ z, K y z ∂ν) ∂ν) = ∑ i, b i * ∑ j, b j * K (v i) (v j)

/-- Remaining finite separation problem. Only a finite prefix of the
annular lower bounds is imposed on the covering weights. -/
def H4 : Prop :=
  ∀ (m : ℕ) (f : ℝ → ℝ), ContinuousOn f (Set.Icc (-1) 1) →
    (∀ k ≤ m, DifferentiableOn ℝ (iteratedDeriv k f) (Set.Ioo (-1) 1)) →
    (∀ k ≤ m, ∀ t ∈ Set.Ioo (-1) 1, 0 ≤ iteratedDeriv k f t) →
    (∀ t ∈ Set.Ioo (-1) 1, iteratedDeriv (m + 1) f t < 0) →
    ∀ (x : Sphere) (r a : ℕ → ℝ), (∀ l, 0 < r l) → (∀ l, 0 < a l) →
    ∃ (N n k : ℕ) (u : Fin n → Sphere) (η : ℝ) (L : Fin n → Fin n → ℝ)
      (v : Fin k → Sphere) (b : Fin k → ℝ),
      (∀ y : Sphere, ∃ i, dist y (u i) < η) ∧
      (∀ i j, ∀ t ∈ Set.Icc (-1 : ℝ) 1, |t - inner ℝ (u i).val (u j).val| ≤ 2*η →
        L i j ≤ f t) ∧
      (∀ i, 0 ≤ b i) ∧ (∑ i, b i) = 1 ∧
      ∀ w : Fin n → ℝ, (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
        (∀ l < N, a l ≤ ∑ i, if r l - η ≤ dist (u i) x ∧
          dist (u i) x ≤ 1 / ((l : ℝ) + 1) + η then w i else 0) →
        (∑ i, b i * ∑ j, b j * f (inner ℝ (v i).val (v j).val)) <
          ∑ i, w i * ∑ j, w j * L i j

private theorem unit (y z : Sphere) : inner ℝ y.val z.val ∈ Set.Icc (-1 : ℝ) 1 := by
  apply abs_le.mp
  simpa using abs_real_inner_le_norm y.val z.val

private theorem control (y z u v : Sphere) {η : ℝ}
    (hy : dist y u < η) (hz : dist z v < η) :
    |inner ℝ y.val z.val - inner ℝ u.val v.val| ≤ 2*η := by
  have a : |inner ℝ y.val z.val - inner ℝ u.val z.val| ≤ dist y u := by
    rw [← inner_sub_left]
    simpa [Subtype.dist_eq, dist_eq_norm] using abs_real_inner_le_norm (y.val-u.val) z.val
  have b : |inner ℝ u.val z.val - inner ℝ u.val v.val| ≤ dist z v := by
    rw [← inner_sub_right]
    simpa [Subtype.dist_eq, dist_eq_norm] using abs_real_inner_le_norm u.val (z.val-v.val)
  exact (abs_sub_le _ (inner ℝ u.val z.val) _).trans (by linarith)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_347351.main := by
  intro ann lower atom sep m f hc hd hp hn μ hμ opt
  classical
  by_cases h : μ.support.Finite
  · exact ⟨h.toFinset, by simp⟩
  obtain ⟨x,hx⟩ := ann μ hμ h
  let s (l : ℕ) : ℝ := 1 / ((l : ℝ)+1)
  choose r hr ha using fun l => hx (s l) (by unfold s; positivity)
  let a (l : ℕ) := μ.real {y | r l ≤ dist y x ∧ dist y x ≤ s l}
  obtain ⟨N,n,k,u,η,L,v,b,cover,box,hb,bs,gap⟩ := sep m f hc hd hp hn x r a hr ha
  let K (y z : Sphere) := f (inner ℝ y.val z.val)
  have cont : Continuous (Function.uncurry K) := by
    have hinner : Continuous (fun p : Sphere × Sphere => inner ℝ p.1.val p.2.val) :=
      (continuous_subtype_val.comp continuous_fst).inner
        (continuous_subtype_val.comp continuous_snd)
    exact hc.comp_continuous hinner (fun p => unit p.1 p.2)
  obtain ⟨w,hw,ws,mass,bound⟩ := lower μ hμ K cont n u η cover L
    (fun i j y z hy hz => box i j _ (unit y z) (control y z (u i) (u j) hy hz))
  obtain ⟨ν,hν,value⟩ := atom K k v b hb bs
  have loss : energy f ν < energy f μ := by
    change (∫ y, (∫ z, K y z ∂ν) ∂ν) < _
    rw [value]
    exact (gap w hw ws (fun l _ => mass x (r l) (s l))).trans_le bound
  exact False.elim ((opt ν hν).not_gt loss)

end OMA.R_mo_347351_R2
