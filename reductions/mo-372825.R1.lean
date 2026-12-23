import OMAStatements.S_mo_372825

/- Credit: @bigdegenenergy.
The affine coordinate j identifies the complement of q in the sphere with ℂ.
In this coordinate the nonzero scalars act by w ↦ s * w, fixing q and the
P-coordinate. These formulas give the group action laws on ℂˣ; the extension
a at scalar 0 is immaterial. The derivative condition is joint holomorphicity
in the scalar and the manifold variable, expressed in the given charts. -/

namespace OMA.R_mo_372825_R1

open OMA.S_mo_372825

/-- A Brody hyperbolic atlas precludes a product splitting with holomorphic
standard complex scaling on its sphere factor. -/
def H1 : Prop :=
  ∀ (n : ℕ) (X P : Type) [TopologicalSpace X] [TopologicalSpace P]
    (A : Atlas n X) (e : X ≃ₜ P × SphereTwo),
    Nonempty P → ComplexAtlas A → BrodyHyperbolic A →
    ¬ ∃ (q : SphereTwo) (j : ℂ ≃ₜ ↥({q}ᶜ : Set SphereTwo)) (a : ℂ → X → X),
      ContinuousOn (fun v : ℂ × X => a v.1 v.2) {v | v.1 ≠ 0} ∧
      (∀ s : ℂ, s ≠ 0 → ∀ (p : P) (w : ℂ),
        a s (e.symm (p, (j w).val)) = e.symm (p, (j (s * w)).val)) ∧
      (∀ s : ℂ, s ≠ 0 → ∀ p : P, a s (e.symm (p, q)) = e.symm (p, q)) ∧
      ∀ i k x s, s ≠ 0 → x ∈ (A i).source → a s x ∈ (A k).source →
        DifferentiableAt ℂ (fun v : ℂ × Coord n => A k (a v.1 ((A i).symm v.2)))
          (s, A i x)

/-- The remaining existence case: the product homeomorphism does not admit
compatible holomorphic standard scaling. -/
def H2 : Prop :=
  ∃ (n : ℕ) (X : Type) (_topX : TopologicalSpace X),
    T2Space X ∧ CompactSpace X ∧ SimplyConnectedSpace X ∧
    ∃ A : Atlas n X, ComplexAtlas A ∧ Projective A ∧ BrodyHyperbolic A ∧
      ∃ (d : ℕ) (P : Type) (_topP : TopologicalSpace P),
        T2Space P ∧ Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin d)) P) ∧
        ∃ e : X ≃ₜ P × SphereTwo,
          ¬ ∃ (q : SphereTwo) (j : ℂ ≃ₜ ↥({q}ᶜ : Set SphereTwo)) (a : ℂ → X → X),
            ContinuousOn (fun v : ℂ × X => a v.1 v.2) {v | v.1 ≠ 0} ∧
            (∀ s : ℂ, s ≠ 0 → ∀ (p : P) (w : ℂ),
              a s (e.symm (p, (j w).val)) = e.symm (p, (j (s * w)).val)) ∧
            (∀ s : ℂ, s ≠ 0 → ∀ p : P, a s (e.symm (p, q)) = e.symm (p, q)) ∧
            ∀ i k x s, s ≠ 0 → x ∈ (A i).source → a s x ∈ (A k).source →
              DifferentiableAt ℂ (fun v : ℂ × Coord n => A k (a v.1 ((A i).symm v.2)))
                (s, A i x)

theorem symmetry_obstruction : H1 := by
  intro n X P topX topP A e ⟨p⟩ hA hB hex
  obtain ⟨q, j, a, ha, hscale, _, hdiff⟩ := hex
  let x : X := e.symm (p, (j 1).val)
  let f : ℂ → X := fun z => a (Complex.exp z) x
  have horbit (z : ℂ) : f z = e.symm (p, (j (Complex.exp z)).val) := by
    simpa only [f, x, mul_one] using hscale (Complex.exp z) (Complex.exp_ne_zero z) p 1
  have hf : Continuous f := by
    have h : ContinuousOn f Set.univ :=
      ha.comp' (Complex.continuous_exp.prodMk continuous_const).continuousOn
        (fun z _ => Complex.exp_ne_zero z)
    exact continuousOn_univ.mp h
  have hx : (A x).symm (A x x) = x := (A x).left_inv (hA.1 x)
  have hhol : ∀ k z, f z ∈ (A k).source →
      DifferentiableAt ℂ (fun u => A k (f u)) z := by
    intro k z hz
    have hs : DifferentiableAt ℂ (fun u => (Complex.exp u, A x x)) z :=
      (Complex.differentiable_exp z).prodMk (differentiableAt_const (A x x))
    have ht := hdiff x k x (Complex.exp z) (Complex.exp_ne_zero z) (hA.1 x) hz
    have ht' := ht.comp z hs
    change DifferentiableAt ℂ (fun u => A k (a (Complex.exp u) ((A x).symm (A x x)))) z at ht'
    rwa [hx] at ht'
  have hc := hB f hf hhol ((Real.pi : ℂ) * Complex.I)
  rw [horbit, horbit, Complex.exp_pi_mul_I, Complex.exp_zero] at hc
  have hj : (j (-1)).val = (j 1).val := congrArg Prod.snd (e.symm.injective hc)
  have hne : (-1 : ℂ) ≠ 1 := by norm_num
  exact hne (j.injective (Subtype.ext hj))

/-- Removing the ruled-out symmetry loses no potential witnesses. -/
theorem complement_iff (h : H1) : H2 ↔
    ∃ (n : ℕ) (X : Type) (_topX : TopologicalSpace X),
      T2Space X ∧ CompactSpace X ∧ SimplyConnectedSpace X ∧
      ∃ A : Atlas n X, ComplexAtlas A ∧ Projective A ∧ BrodyHyperbolic A ∧
        ∃ (d : ℕ) (P : Type) (_topP : TopologicalSpace P),
          T2Space P ∧ Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin d)) P) ∧
          Nonempty (X ≃ₜ P × SphereTwo) := by
  constructor
  · rintro ⟨n, X, topX, tX, cX, sX, A, hA, hPr, hB, d, P, topP, tP, hP, e, _⟩
    exact ⟨n, X, topX, tX, cX, sX, A, hA, hPr, hB, d, P, topP, tP, hP, ⟨e⟩⟩
  · rintro ⟨n, X, topX, tX, cX, sX, A, hA, hPr, hB, d, P, topP, tP, hP, ⟨e⟩⟩
    haveI : SimplyConnectedSpace X := sX
    have hn : Nonempty P := by
      obtain ⟨x⟩ : Nonempty X := inferInstance
      exact ⟨(e x).1⟩
    exact ⟨n, X, topX, tX, cX, sX, A, hA, hPr, hB, d, P, topP, tP, hP, e,
      h n X P A e hn hA hB⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_372825.main := by
  intro h1 h2
  exact (complement_iff h1).mp h2

end OMA.R_mo_372825_R1
