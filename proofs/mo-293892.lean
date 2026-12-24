import OMAStatements.S_mo_293892

open OMA.S_mo_293892

/-!
# Closed connected C⁴ surfaces with axially symmetric plane sections

Source: https://mathoverflow.net/questions/293892
Credit: @asieke

The closed connected classification builds on this account's work with Claude Opus 5.6.
Codex extended the theorem to C⁴ and investigated the effects of the two global hypotheses.
The answer uses the merged statement's convention that a quadric is a full connected sheet.
  Standard results used from Mathlib: the inverse function theorem,
the Baire category theorem, Hausdorff dimension bounds for images of smooth maps, symmetry of second
derivatives, and elementary facts on homogeneous polynomials.

Outline.
* A plane is a pair `H = (n, c)`, a mirror line in it a pair `p = (v, h)`; `nu` is a normal field.
* `select`: in every open family of planes there is an open subfamily for which either all sections are
  degenerate (invariant under a further infinitesimal motion of the mirror, `Deg`), or the mirror is a
  smooth function of the plane.
* `Mir.vc_zero`: for a smooth nondegenerate mirror the direction does not change when the plane is
  translated.  Hence either all sections of an open family are conics (`Conic`), or a slab of the
  surface is invariant under a rotation field (`Mir.rot`).
* `conic_Q`: conic sections in an open family of planes come from one quadric on a slab.
* `dichotomy`: planes meeting three given patches link the local results to a global one.
* `planar`, `quad_concl`, `revolution`: the three possible conclusions.
-/

open scoped ContDiff RealInnerProductSpace Topology
open Filter Set
namespace Sol
abbrev E := EuclideanSpace ℝ (Fin 3)

noncomputable def cr (a b : E) : E :=
  !₂[a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

lemma cr0 (a b : E) : cr a b 0 = a 1 * b 2 - a 2 * b 1 := by simp [cr]
lemma cr1 (a b : E) : cr a b 1 = a 2 * b 0 - a 0 * b 2 := by simp [cr]
lemma cr2 (a b : E) : cr a b 2 = a 0 * b 1 - a 1 * b 0 := by simp [cr]

lemma inner3 (a b : E) : ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

lemma ext3 {a b : E} (h0 : a 0 = b 0) (h1 : a 1 = b 1) (h2 : a 2 = b 2) : a = b := by
  ext i; fin_cases i <;> assumption

set_option maxHeartbeats 1000000 in
lemma cr_expand (N n x : E) :
    ⟪cr N n, cr N n⟫ • x = ⟪x, cr N n⟫ • cr N n
      + (⟪x, N⟫ * ⟪n, n⟫ - ⟪x, n⟫ * ⟪N, n⟫) • N + (⟪x, n⟫ * ⟪N, N⟫ - ⟪x, N⟫ * ⟪N, n⟫) • n := by
  apply ext3 <;> simp only [inner3, cr0, cr1, cr2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

lemma cr_perp_left (N n : E) : ⟪N, cr N n⟫ = 0 := by simp [inner3, cr0, cr1, cr2]; ring
lemma cr_perp_right (N n : E) : ⟪n, cr N n⟫ = 0 := by simp [inner3, cr0, cr1, cr2]; ring

lemma zero_of_perp {N n x : E} (h : cr N n ≠ 0) (h1 : ⟪N, x⟫ = 0) (h2 : ⟪x, n⟫ = 0)
    (h3 : ⟪x, cr N n⟫ = 0) : x = 0 := by
  have := cr_expand N n x
  rw [h3, h2, (real_inner_comm N x).trans h1] at this
  simp at this
  rcases this with h' | h'
  · exact absurd h' h
  · exact h'

set_option maxHeartbeats 1000000 in
/-- Implicit function theorem in the form used below. -/
theorem ift {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    (hd : Module.finrank ℝ Y = Module.finrank ℝ Z) (Ψ : X × Y → Z) (x₀ : X) (y₀ : Y)
    (hΨ : ContDiffAt ℝ 4 Ψ (x₀, y₀)) (hinj : ∀ η, fderiv ℝ Ψ (x₀, y₀) (0, η) = 0 → η = 0) :
    ∃ φ : X → Y, ContDiffAt ℝ 4 φ x₀ ∧ φ x₀ = y₀ ∧ (∀ᶠ x in 𝓝 x₀, Ψ (x, φ x) = Ψ (x₀, y₀)) ∧
      ∀ᶠ p in 𝓝 (x₀, y₀), Ψ p = Ψ (x₀, y₀) → p.2 = φ p.1 := by
  have := FiniteDimensional.complete ℝ X
  have := FiniteDimensional.complete ℝ Y
  have := FiniteDimensional.complete ℝ Z
  set G : X × Y → X × Z := fun p => (p.1, Ψ p) with hG
  have hGc : ContDiffAt ℝ 4 G (x₀, y₀) := contDiffAt_fst.prodMk hΨ
  set L : (X × Y) →L[ℝ] (X × Z) :=
    (ContinuousLinearMap.fst ℝ X Y).prod (fderiv ℝ Ψ (x₀, y₀)) with hL
  have hGd : HasFDerivAt G L (x₀, y₀) :=
    hasFDerivAt_fst.prodMk (hΨ.differentiableAt (by norm_num)).hasFDerivAt
  have hLinj : Function.Injective L.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨ξ, η⟩ h
    have h1 : ξ = 0 := congrArg Prod.fst h
    have h2 : fderiv ℝ Ψ (x₀, y₀) (ξ, η) = 0 := congrArg Prod.snd h
    subst h1
    rw [hinj η h2]; rfl
  let e : (X × Y) ≃L[ℝ] (X × Z) :=
    (LinearMap.linearEquivOfInjective L.toLinearMap hLinj
      (by simp [Module.finrank_prod, hd])).toContinuousLinearEquiv
  have hGe : HasFDerivAt G (e : (X × Y) →L[ℝ] (X × Z)) (x₀, y₀) := by
    have he : (e : (X × Y) →L[ℝ] (X × Z)) = L := ContinuousLinearMap.ext fun x => rfl
    rw [he]; exact hGd
  have hstr : HasStrictFDerivAt G (e : (X × Y) →L[ℝ] (X × Z)) (x₀, y₀) :=
    hGc.hasStrictFDerivAt' hGe (by norm_num)
  set g := hstr.localInverse G e (x₀, y₀) with hg
  have hgc : ContDiffAt ℝ 4 g (G (x₀, y₀)) := hGc.to_localInverse hGe (by norm_num)
  have hr : ∀ᶠ q in 𝓝 (G (x₀, y₀)), G (g q) = q := hstr.eventually_right_inverse
  have hl : ∀ᶠ p in 𝓝 (x₀, y₀), g (G p) = p := hstr.eventually_left_inverse
  have hg0 : g (G (x₀, y₀)) = (x₀, y₀) := hstr.localInverse_apply_image
  have hι : ContDiffAt ℝ 4 (fun x : X => (x, Ψ (x₀, y₀))) x₀ := contDiffAt_id.prodMk contDiffAt_const
  refine ⟨fun x => (g (x, Ψ (x₀, y₀))).2, ?_, ?_, ?_, ?_⟩
  · exact contDiffAt_snd.comp x₀ (ContDiffAt.comp x₀ (g := g) hgc hι)
  · exact congrArg Prod.snd hg0
  · have := (hι.continuousAt : Tendsto _ _ _).eventually hr
    filter_upwards [this] with x hx
    have h1 : (g (x, Ψ (x₀, y₀))).1 = x := congrArg Prod.fst hx
    have h2 : Ψ (g (x, Ψ (x₀, y₀))) = Ψ (x₀, y₀) := congrArg Prod.snd hx
    conv_rhs => rw [← h2]
    congr 1
    exact Prod.ext h1.symm rfl
  · filter_upwards [hl] with p hp h
    have : G p = (p.1, Ψ (x₀, y₀)) := by simp only [hG]; rw [h]
    rw [this] at hp
    exact (congrArg Prod.snd hp).symm

/-- gradient -/
noncomputable def gr (F : E → ℝ) (y : E) : E :=
  (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ F y)

lemma inner_gr (F : E → ℝ) (y e : E) : ⟪gr F y, e⟫ = fderiv ℝ F y e := by
  simp [gr, InnerProductSpace.toDual_symm_apply]

lemma contAt_gr {F : E → ℝ} {y : E} (h : ContDiffAt ℝ 4 F y) : ContDiffAt ℝ 3 (gr F) y := by
  have := h.fderiv_right (m := 3) (by norm_num)
  exact (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp y this

structure LocF (S U : Set E) (F : E → ℝ) : Prop where
  op : IsOpen U
  smooth : ∀ y ∈ U, ContDiffAt ℝ 4 F y
  zero : ∀ y ∈ U, y ∈ S ↔ F y = 0
  reg : ∀ y ∈ U, gr F y ≠ 0

set_option maxHeartbeats 1000000 in
lemma chartF {S U : Set E} {F : E → ℝ} (h : LocF S U F) {y₀ : E} (hy : y₀ ∈ S) (hU : y₀ ∈ U)
    {n₀ : E} (hn : cr (gr F y₀) n₀ ≠ 0) :
    ∃ Y : E × ℝ × ℝ → E, ContDiffAt ℝ 4 Y (n₀, ⟪y₀, n₀⟫, ⟪y₀, cr (gr F y₀) n₀⟫) ∧
      Y (n₀, ⟪y₀, n₀⟫, ⟪y₀, cr (gr F y₀) n₀⟫) = y₀ ∧
      (∀ᶠ b : E × ℝ × ℝ in 𝓝 (n₀, ⟪y₀, n₀⟫, ⟪y₀, cr (gr F y₀) n₀⟫),
        Y b ∈ S ∧ ⟪Y b, b.1⟫ = b.2.1 ∧ ⟪Y b, cr (gr F y₀) n₀⟫ = b.2.2) ∧
      ∀ᶠ q : E × E in 𝓝 (n₀, y₀), q.2 ∈ S →
        Y (q.1, ⟪q.2, q.1⟫, ⟪q.2, cr (gr F y₀) n₀⟫) = q.2 := by
  set m := cr (gr F y₀) n₀ with hm
  set b₀ : E × ℝ × ℝ := (n₀, ⟪y₀, n₀⟫, ⟪y₀, m⟫) with hb
  let Ψ : (E × ℝ × ℝ) × E → ℝ × ℝ × ℝ := fun p =>
    (F p.2, ⟪p.2, p.1.1⟫ - p.1.2.1, ⟪p.2, m⟫ - p.1.2.2)
  have hF0 : F y₀ = 0 := (h.zero _ hU).1 hy
  have hΨ0 : Ψ (b₀, y₀) = 0 := by simp [Ψ, hF0, hb]
  have hΨ : ContDiffAt ℝ 4 Ψ (b₀, y₀) := by
    refine ContDiffAt.prodMk ?_ (ContDiffAt.prodMk ?_ ?_)
    · exact ContDiffAt.comp (b₀, y₀) (g := F) (h.smooth _ hU) contDiffAt_snd
    · exact (contDiffAt_snd.inner ℝ (contDiffAt_fst.fst)).sub (contDiffAt_fst.snd.fst)
    · exact (contDiffAt_snd.inner ℝ contDiffAt_const).sub (contDiffAt_fst.snd.snd)
  have hinj : ∀ η, fderiv ℝ Ψ (b₀, y₀) (0, η) = 0 → η = 0 := by
    intro η hη
    have hc : HasDerivAt (fun t : ℝ => y₀ + t • η) η 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const η).const_add y₀
    have hc' : HasDerivAt (fun t : ℝ => (b₀, y₀ + t • η)) ((0 : E × ℝ × ℝ), η) 0 :=
      (hasDerivAt_const _ _).prodMk hc
    have h1 : HasDerivAt (fun t : ℝ => Ψ (b₀, y₀ + t • η)) (fderiv ℝ Ψ (b₀, y₀) (0, η)) 0 := by
      have hx : HasFDerivAt Ψ (fderiv ℝ Ψ (b₀, y₀)) (b₀, y₀ + (0:ℝ) • η) := by
        simpa using (hΨ.differentiableAt (by norm_num)).hasFDerivAt
      exact hx.comp_hasDerivAt (0:ℝ) hc'
    have hFd : HasFDerivAt F (fderiv ℝ F y₀) (y₀ + (0:ℝ) • η) := by
      simpa using ((h.smooth _ hU).differentiableAt (by norm_num)).hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ => Ψ (b₀, y₀ + t • η)) (fderiv ℝ F y₀ η, ⟪η, n₀⟫, ⟪η, m⟫) 0 := by
      refine (hFd.comp_hasDerivAt (0:ℝ) hc).prodMk (HasDerivAt.prodMk ?_ ?_)
      · simpa using (hc.inner ℝ (hasDerivAt_const (0:ℝ) n₀)).sub_const (⟪y₀, n₀⟫)
      · simpa using (hc.inner ℝ (hasDerivAt_const (0:ℝ) m)).sub_const (⟪y₀, m⟫)
    have h3 := h1.unique h2
    rw [hη] at h3
    have e1 : fderiv ℝ F y₀ η = 0 := (congrArg Prod.fst h3).symm
    have e2 : ⟪η, n₀⟫ = 0 := (congrArg (fun z => z.2.1) h3).symm
    have e3 : ⟪η, m⟫ = 0 := (congrArg (fun z => z.2.2) h3).symm
    exact zero_of_perp hn (by rw [inner_gr, e1]) e2 e3
  obtain ⟨Y, hY1, hY2, hY3, hY4⟩ := ift (by simp) Ψ b₀ y₀ hΨ hinj
  rw [hΨ0] at hY3 hY4
  refine ⟨Y, hY1, hY2, ?_, ?_⟩
  · have hUev : ∀ᶠ b in 𝓝 b₀, Y b ∈ U :=
      hY1.continuousAt.eventually (by rw [hY2]; exact h.op.mem_nhds hU)
    filter_upwards [hY3, hUev] with b hb hbU
    have e1 : F (Y b) = 0 := congrArg Prod.fst hb
    have e2 : ⟪Y b, b.1⟫ - b.2.1 = 0 := congrArg (fun z => z.2.1) hb
    have e3 : ⟪Y b, m⟫ - b.2.2 = 0 := congrArg (fun z => z.2.2) hb
    exact ⟨(h.zero _ hbU).2 e1, by linarith, by linarith⟩
  · have hcont : ContinuousAt (fun q : E × E => (((q.1, ⟪q.2, q.1⟫, ⟪q.2, m⟫) : E × ℝ × ℝ), q.2))
        (n₀, y₀) := by fun_prop
    have h5 := hcont.eventually (p := fun p => Ψ p = 0 → p.2 = Y p.1) hY4
    have hUev : ∀ᶠ q : E × E in 𝓝 (n₀, y₀), q.2 ∈ U :=
      continuousAt_snd.eventually (h.op.mem_nhds hU)
    filter_upwards [h5, hUev] with q hq hqU hqS
    refine (hq ?_).symm
    simp [Ψ, (h.zero _ hqU).1 hqS]

set_option maxHeartbeats 1000000 in
lemma curveF {S U : Set E} {F : E → ℝ} (h : LocF S U F) {y₀ : E} (hy : y₀ ∈ S) (hU : y₀ ∈ U)
    {e : E} (he : ⟪gr F y₀, e⟫ = 0) :
    ∃ γ : ℝ → E, HasDerivAt γ e 0 ∧ γ 0 = y₀ ∧ ∀ᶠ t in 𝓝 (0:ℝ), γ t ∈ S := by
  by_cases h0 : e = 0
  · exact ⟨fun _ => y₀, by rw [h0]; exact hasDerivAt_const _ _, rfl, by simp [hy]⟩
  set N := gr F y₀ with hN
  have hNN : ⟪N, N⟫ ≠ 0 := by simpa using h.reg _ hU
  have hee : ⟪e, e⟫ ≠ 0 := by simpa using h0
  set n₀ := cr N e with hn₀
  have hcr : cr N n₀ = (-⟪N, N⟫) • e := by
    have h1 := he
    rw [inner3] at h1
    apply ext3 <;> simp only [hn₀, inner3, cr0, cr1, cr2, PiLp.smul_apply, smul_eq_mul]
    · linear_combination (N 0) * h1
    · linear_combination (N 1) * h1
    · linear_combination (N 2) * h1
  have hcr0 : cr N n₀ ≠ 0 := by rw [hcr]; exact smul_ne_zero (neg_ne_zero.2 hNN) h0
  obtain ⟨Y, hY1, hY2, hY3, -⟩ := chartF h hy hU (n₀ := n₀) hcr0
  set m := cr N n₀ with hm
  set b₀ : E × ℝ × ℝ := (n₀, ⟪y₀, n₀⟫, ⟪y₀, m⟫) with hb
  let β : ℝ → E × ℝ × ℝ := fun t => (n₀, ⟪y₀, n₀⟫, ⟪y₀, m⟫ + t * ⟪e, m⟫)
  have hβ0 : β 0 = b₀ := by simp [β, hb]
  have hβd : HasDerivAt β ((0 : E), (0:ℝ), ⟪e, m⟫) 0 := by
    refine (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk ?_)
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const ⟪e, m⟫).const_add ⟪y₀, m⟫
  have hYd : HasFDerivAt Y (fderiv ℝ Y b₀) (β 0) := by
    rw [hβ0]; exact (hY1.differentiableAt (by norm_num)).hasFDerivAt
  have hγ := hYd.comp_hasDerivAt (0:ℝ) hβd
  have hev : ∀ᶠ t in 𝓝 (0:ℝ), Y (β t) ∈ S ∧ ⟪Y (β t), n₀⟫ = ⟪y₀, n₀⟫ ∧
      ⟪Y (β t), m⟫ = ⟪y₀, m⟫ + t * ⟪e, m⟫ :=
    (hβd.continuousAt : Tendsto _ _ _).eventually (by rw [hβ0]; exact hY3)
  set d := fderiv ℝ Y b₀ ((0 : E), (0:ℝ), ⟪e, m⟫) with hd
  have hγ' : HasDerivAt (fun t => Y (β t)) d 0 := hγ
  have hγ0 : Y (β 0) = y₀ := by rw [hβ0, hY2]
  have d1 : ⟪d, n₀⟫ = 0 := by
    have a := hγ'.inner ℝ (hasDerivAt_const (0:ℝ) n₀)
    have b : HasDerivAt (fun t => ⟪Y (β t), n₀⟫) 0 0 :=
      (hasDerivAt_const (0:ℝ) ⟪y₀, n₀⟫).congr_of_eventuallyEq (hev.mono fun t ht => ht.2.1)
    simpa using a.unique b
  have d2 : ⟪d, m⟫ = ⟪e, m⟫ := by
    have a := hγ'.inner ℝ (hasDerivAt_const (0:ℝ) m)
    have b0 : HasDerivAt (fun t : ℝ => ⟪y₀, m⟫ + t * ⟪e, m⟫) ⟪e, m⟫ 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).mul_const ⟪e, m⟫).const_add ⟪y₀, m⟫
    have b := b0.congr_of_eventuallyEq (hev.mono fun t ht => ht.2.2)
    simpa using a.unique b
  have d3 : ⟪N, d⟫ = 0 := by
    have hFd : HasFDerivAt F (fderiv ℝ F y₀) (Y (β 0)) := by
      rw [hγ0]; exact ((h.smooth _ hU).differentiableAt (by norm_num)).hasFDerivAt
    have a := hFd.comp_hasDerivAt (0:ℝ) hγ'
    have hUe : ∀ᶠ t in 𝓝 (0:ℝ), Y (β t) ∈ U :=
      (hγ'.continuousAt : Tendsto _ _ _).eventually (by simp only [hγ0]; exact h.op.mem_nhds hU)
    have b : HasDerivAt (F ∘ fun t => Y (β t)) 0 0 :=
      (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
        ((hev.and hUe).mono fun t ht => (h.zero _ ht.2).1 ht.1.1)
    rw [hN, inner_gr]; exact a.unique b
  have hde : d = e := by
    have : d - e = 0 := by
      apply zero_of_perp hcr0
      · rw [inner_sub_right, d3, he, sub_zero]
      · rw [inner_sub_left, d1, hn₀, cr_perp_right, sub_zero]
      · rw [inner_sub_left, ← hm, d2, sub_self]
    exact sub_eq_zero.1 this
  exact ⟨fun t => Y (β t), hde ▸ hγ', hγ0, hev.mono fun t ht => ht.1⟩

lemma LocF.tangent {S U : Set E} {F : E → ℝ} (h : LocF S U F) {γ : ℝ → E} {e : E} {t₀ : ℝ}
    (hγ : HasDerivAt γ e t₀) (hU : γ t₀ ∈ U) (hS : ∀ᶠ t in 𝓝 t₀, γ t ∈ S) :
    ⟪gr F (γ t₀), e⟫ = 0 := by
  have a := ((h.smooth _ hU).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t₀ hγ
  have hUe : ∀ᶠ t in 𝓝 t₀, γ t ∈ U := hγ.continuousAt.eventually (h.op.mem_nhds hU)
  have b : HasDerivAt (F ∘ γ) 0 t₀ :=
    (hasDerivAt_const t₀ (0:ℝ)).congr_of_eventuallyEq
      ((hS.and hUe).mono fun t ht => (h.zero _ ht.2).1 ht.1)
  rw [inner_gr]; exact a.unique b

/-- if every vector orthogonal to N is orthogonal to M then M is a multiple of N -/
lemma par_of_perp {N M : E} (hN : N ≠ 0) (h : ∀ e, ⟪N, e⟫ = 0 → ⟪M, e⟫ = 0) : ∃ k : ℝ, M = k • N := by
  have hNN : ⟪N, N⟫ ≠ 0 := by simpa using hN
  refine ⟨⟪N, M⟫ / ⟪N, N⟫, ?_⟩
  set w := M - (⟪N, M⟫ / ⟪N, N⟫) • N with hw
  have h1 : ⟪N, w⟫ = 0 := by
    rw [hw, inner_sub_right, inner_smul_right]; field_simp; ring
  have h2 := h w h1
  have h3 : ⟪w, w⟫ = 0 := by
    conv_lhs => rw [hw, inner_sub_left, inner_smul_left]
    rw [h1, h2]; simp
  have := inner_self_eq_zero.1 h3
  exact sub_eq_zero.1 (hw ▸ this)

structure Surf (S : Set E) (nu : E → E) : Prop where
  closed : IsClosed S
  loc : ∀ x₀ ∈ S, ∃ (U : Set E) (F : E → ℝ), LocF S U F ∧ x₀ ∈ U ∧
    ∀ y ∈ U, y ∈ S → ∃ k : ℝ, k ≠ 0 ∧ nu y = k • gr F y

set_option maxHeartbeats 1000000 in
lemma exists_surf {S : Set E} (hc : IsClosed S)
    (h : ∀ x ∈ S, ∃ (U : Set E) (f : E → ℝ), IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ 4 f U ∧
      fderiv ℝ f x ≠ 0 ∧ ∀ y ∈ U, y ∈ S ↔ f y = 0) : ∃ nu, Surf S nu := by
  classical
  have h' : ∀ x ∈ S, ∃ (U : Set E) (F : E → ℝ), LocF S U F ∧ x ∈ U := by
    intro x hx
    obtain ⟨U, f, hU, hxU, hf, hd, hz⟩ := h x hx
    have hs : ∀ y ∈ U, ContDiffAt ℝ 4 f y := fun y hy =>
      (hf y hy).contDiffAt (hU.mem_nhds hy)
    have hg : gr f x ≠ 0 := by simpa [gr] using hd
    have hev : ∀ᶠ y in 𝓝 x, gr f y ≠ 0 := (contAt_gr (hs x hxU)).continuousAt.eventually_ne hg
    obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1 hev
    exact ⟨U ∩ V, f, ⟨hU.inter hVo, fun y hy => hs y hy.1, fun y hy => hz y hy.1,
      fun y hy => hV y hy.2⟩, hxU, hxV⟩
  choose! U F hF hxU using h'
  refine ⟨fun x => gr (F x) x, hc, fun x₀ hx₀ => ⟨U x₀, F x₀, hF x₀ hx₀, hxU x₀ hx₀, ?_⟩⟩
  intro y hy hyS
  have hne : gr (F y) y ≠ 0 := (hF y hyS).reg y (hxU y hyS)
  obtain ⟨k, hk⟩ := par_of_perp (N := gr (F x₀) y) (M := gr (F y) y) ((hF x₀ hx₀).reg y hy) (by
    intro e he
    obtain ⟨γ, h1, h2, h3⟩ := curveF (hF x₀ hx₀) hyS hy he
    have := (hF y hyS).tangent h1 (by rw [h2]; exact hxU y hyS) h3
    rwa [h2] at this)
  refine ⟨k, ?_, hk⟩
  rintro rfl
  exact hne (by simpa using hk)
end Sol
namespace Sol
variable {S : Set E} {nu : E → E}

lemma cr_smul_left (k : ℝ) (a b : E) : cr (k • a) b = k • cr a b := by
  apply ext3 <;> simp only [cr0, cr1, cr2, PiLp.smul_apply, smul_eq_mul] <;> ring

lemma Surf.nu_ne (h : Surf S nu) {x : E} (hx : x ∈ S) : nu x ≠ 0 := by
  obtain ⟨U, F, hF, hxU, hk⟩ := h.loc x hx
  obtain ⟨k, hk0, hk⟩ := hk x hxU hx
  rw [hk]; exact smul_ne_zero hk0 (hF.reg x hxU)

lemma Surf.tangent (h : Surf S nu) {γ : ℝ → E} {e : E} {t₀ : ℝ}
    (hγ : HasDerivAt γ e t₀) (hS : ∀ᶠ t in 𝓝 t₀, γ t ∈ S) : ⟪nu (γ t₀), e⟫ = 0 := by
  have h0 : γ t₀ ∈ S := hS.self_of_nhds
  obtain ⟨U, F, hF, hxU, hk⟩ := h.loc _ h0
  obtain ⟨k, hk0, hk⟩ := hk _ hxU h0
  rw [hk, inner_smul_left, hF.tangent hγ hxU hS, mul_zero]

lemma Surf.curve (h : Surf S nu) {x e : E} (hx : x ∈ S) (he : ⟪nu x, e⟫ = 0) :
    ∃ γ : ℝ → E, HasDerivAt γ e 0 ∧ γ 0 = x ∧ ∀ᶠ t in 𝓝 (0:ℝ), γ t ∈ S := by
  obtain ⟨U, F, hF, hxU, hk⟩ := h.loc _ hx
  obtain ⟨k, hk0, hk⟩ := hk _ hxU hx
  refine curveF hF hx hxU ?_
  rw [hk, inner_smul_left] at he
  exact (mul_eq_zero.1 he).resolve_left hk0

lemma cr_cont : Continuous fun q : E × E => cr q.1 q.2 := by
  unfold cr
  fun_prop

lemma Surf.trans_open (h : Surf S nu) {y₀ n₀ : E} (hy : y₀ ∈ S) (hn : cr (nu y₀) n₀ ≠ 0) :
    ∀ᶠ q : E × E in 𝓝 (n₀, y₀), q.2 ∈ S → cr (nu q.2) q.1 ≠ 0 := by
  obtain ⟨U, F, hF, hxU, hk⟩ := h.loc _ hy
  obtain ⟨k, hk0, hk'⟩ := hk _ hxU hy
  rw [hk', cr_smul_left] at hn
  have hn' : cr (gr F y₀) n₀ ≠ 0 := (smul_ne_zero_iff.1 hn).2
  have hc : ContinuousAt (fun q : E × E => cr (gr F q.2) q.1) (n₀, y₀) := by
    have h1 : ContinuousAt (fun q : E × E => (gr F q.2, q.1)) (n₀, y₀) :=
      (ContinuousAt.comp (g := gr F) (contAt_gr (hF.smooth _ hxU)).continuousAt
        continuousAt_snd).prodMk continuousAt_fst
    exact (cr_cont.continuousAt).comp h1
  have hU : ∀ᶠ q : E × E in 𝓝 (n₀, y₀), q.2 ∈ U :=
    continuousAt_snd.eventually (hF.op.mem_nhds hxU)
  filter_upwards [hc.eventually_ne hn', hU] with q h1 h2 h3
  obtain ⟨k', hk0', hk''⟩ := hk _ h2 h3
  rw [hk'', cr_smul_left]
  exact smul_ne_zero hk0' h1

lemma Surf.chart (h : Surf S nu) {y₀ n₀ : E} (hy : y₀ ∈ S) (hn : cr (nu y₀) n₀ ≠ 0) :
    ∃ (m : E) (Y : E × ℝ × ℝ → E), (∃ k : ℝ, k ≠ 0 ∧ m = k • cr (nu y₀) n₀) ∧
      ContDiffAt ℝ 4 Y (n₀, ⟪y₀, n₀⟫, ⟪y₀, m⟫) ∧ Y (n₀, ⟪y₀, n₀⟫, ⟪y₀, m⟫) = y₀ ∧
      (∀ᶠ b : E × ℝ × ℝ in 𝓝 (n₀, ⟪y₀, n₀⟫, ⟪y₀, m⟫),
        Y b ∈ S ∧ ⟪Y b, b.1⟫ = b.2.1 ∧ ⟪Y b, m⟫ = b.2.2 ∧ cr (nu (Y b)) b.1 ≠ 0) ∧
      ∀ᶠ q : E × E in 𝓝 (n₀, y₀), q.2 ∈ S → Y (q.1, ⟪q.2, q.1⟫, ⟪q.2, m⟫) = q.2 := by
  obtain ⟨U, F, hF, hxU, hk⟩ := h.loc _ hy
  obtain ⟨k, hk0, hk'⟩ := hk _ hxU hy
  have hn' := hn
  rw [hk', cr_smul_left] at hn'
  obtain ⟨Y, h1, h2, h3, h4⟩ := chartF hF hy hxU (smul_ne_zero_iff.1 hn').2
  refine ⟨_, Y, ⟨k⁻¹, inv_ne_zero hk0, ?_⟩, h1, h2, ?_, h4⟩
  · rw [hk', cr_smul_left, smul_smul, inv_mul_cancel₀ hk0, one_smul]
  · have hc : ContinuousAt (fun b : E × ℝ × ℝ => (b.1, Y b)) (n₀, ⟪y₀, n₀⟫, ⟪y₀, cr (gr F y₀) n₀⟫) :=
      continuousAt_fst.prodMk h1.continuousAt
    have h5 := hc.eventually (p := fun q : E × E => q.2 ∈ S → cr (nu q.2) q.1 ≠ 0)
      (by simp only [h2]; exact h.trans_open hy hn)
    filter_upwards [h3, h5] with b hb hb'
    exact ⟨hb.1, hb.2.1, hb.2.2, hb' hb.1⟩

/-- the reflection in the plane `⟪x, p.1⟫ = p.2` (for a unit vector `p.1`) -/
noncomputable def rf (p : E × ℝ) (y : E) : E := y - (2 * (⟪y, p.1⟫ - p.2)) • p.1

lemma rf_cont : Continuous fun q : (E × ℝ) × E => rf q.1 q.2 := by
  unfold rf; fun_prop

def Sym (S : Set E) (nu : E → E) (H p : E × ℝ) : Prop :=
  ⟪p.1, p.1⟫ = 1 ∧ ⟪p.1, H.1⟫ = 0 ∧
    ∀ y ∈ S, ⟪y, H.1⟫ = H.2 → cr (nu y) H.1 ≠ 0 → rf p y ∈ S

/-- velocity field of a moving mirror -/
noncomputable def K (p k : E × ℝ) (y : E) : E := (⟪y, k.1⟫ - k.2) • p.1 - (⟪y, p.1⟫ - p.2) • k.1

def Deg (S : Set E) (nu : E → E) (H p : E × ℝ) : Prop :=
  ∃ k : E × ℝ, ⟪k.1, k.1⟫ + k.2 ^ 2 = 1 ∧ ⟪k.1, p.1⟫ = 0 ∧ ⟪k.1, H.1⟫ = 0 ∧
    ∀ y ∈ S, ⟪y, H.1⟫ = H.2 → cr (nu y) H.1 ≠ 0 → ⟪nu y, K p k y⟫ = 0

lemma projClosed {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {C : Set (X × Y)}
    {K : Set Y} (hC : IsClosed C) (hK : IsCompact K) : IsClosed {x | ∃ y ∈ K, (x, y) ∈ C} := by
  have := isCompact_iff_compactSpace.1 hK
  have h1 : IsClosed ((fun q : X × K => (q.1, (q.2 : Y))) ⁻¹' C) :=
    hC.preimage (by fun_prop)
  have h2 := isClosedMap_fst_of_compactSpace (X := X) (Y := K) _ h1
  convert h2 using 1
  ext x; constructor
  · rintro ⟨y, hy, h⟩; exact ⟨(x, ⟨y, hy⟩), h, rfl⟩
  · rintro ⟨⟨x', y⟩, h, rfl⟩; exact ⟨y, y.2, h⟩

/-- persistence of transversal points under perturbation of the plane -/
lemma Surf.persist (h : Surf S nu) {y₀ : E} {H₀ : E × ℝ} (hy : y₀ ∈ S) (hH : ⟪y₀, H₀.1⟫ = H₀.2)
    (hn : cr (nu y₀) H₀.1 ≠ 0) :
    ∃ y : E × ℝ → E, ContDiffAt ℝ 4 y H₀ ∧ y H₀ = y₀ ∧
      ∀ᶠ H in 𝓝 H₀, y H ∈ S ∧ ⟪y H, H.1⟫ = H.2 ∧ cr (nu (y H)) H.1 ≠ 0 := by
  obtain ⟨m, Y, -, h1, h2, h3, -⟩ := h.chart hy hn
  rw [hH] at h1 h2 h3
  have hι : ContDiffAt ℝ 4 (fun H : E × ℝ => (H.1, H.2, ⟪y₀, m⟫)) H₀ := by fun_prop
  refine ⟨fun H => Y (H.1, H.2, ⟪y₀, m⟫), ContDiffAt.comp H₀ (g := Y) h1 hι, h2, ?_⟩
  filter_upwards [(hι.continuousAt : Tendsto _ _ _).eventually h3] with H hH
  exact ⟨hH.1, hH.2.1, hH.2.2.2⟩


lemma K_cont : Continuous fun q : (E × ℝ) × (E × ℝ) × E => K q.1 q.2.1 q.2.2 := by
  unfold K; fun_prop
end Sol

namespace Sol
variable {S : Set E} {nu : E → E}

set_option maxHeartbeats 1000000 in
lemma sym_closed (h : Surf S nu) : IsClosed {q : (E × ℝ) × (E × ℝ) | Sym S nu q.1 q.2} := by
  refine isClosed_of_closure_subset fun q hq => ?_
  have hf : ∃ᶠ q' in 𝓝 q, Sym S nu q'.1 q'.2 := mem_closure_iff_frequently.1 hq
  refine ⟨?_, ?_, ?_⟩
  · have hc : IsClosed {q : (E × ℝ) × (E × ℝ) | ⟪q.2.1, q.2.1⟫ = 1} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    exact closure_minimal (fun q hq => hq.1) hc hq
  · have hc : IsClosed {q : (E × ℝ) × (E × ℝ) | ⟪q.2.1, q.1.1⟫ = 0} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    exact closure_minimal (fun q hq => hq.2.1) hc hq
  · intro y hy hyH hyn
    obtain ⟨Y, h1, h2, h3⟩ := h.persist hy hyH hyn
    have hY : ContinuousAt (fun q' : (E × ℝ) × (E × ℝ) => Y q'.1) q :=
      ContinuousAt.comp (f := fun q' : (E × ℝ) × (E × ℝ) => q'.1) (g := Y) (x := q)
        h1.continuousAt continuousAt_fst
    have hc : Tendsto (fun q' : (E × ℝ) × (E × ℝ) => rf q'.2 (Y q'.1)) (𝓝 q) (𝓝 (rf q.2 y)) := by
      have ha : ContinuousAt (fun q' : (E × ℝ) × (E × ℝ) => (q'.2, Y q'.1)) q :=
        continuousAt_snd.prodMk hY
      have hb := ContinuousAt.comp (f := fun q' : (E × ℝ) × (E × ℝ) => (q'.2, Y q'.1))
        (g := fun q : (E × ℝ) × E => rf q.1 q.2) (x := q) rf_cont.continuousAt ha
      have hb' : Tendsto (fun q' : (E × ℝ) × (E × ℝ) => rf q'.2 (Y q'.1)) (𝓝 q)
        (𝓝 (rf q.2 (Y q.1))) := hb
      rwa [h2] at hb'
    refine h.closed.mem_of_frequently_of_tendsto (hf.mp ?_) hc
    have h4 : ∀ᶠ q' : (E × ℝ) × (E × ℝ) in 𝓝 q, _ := continuousAt_fst.eventually h3
    filter_upwards [h4] with q' hq' hs
    exact hs.2.2 _ hq'.1 hq'.2.1 hq'.2.2

lemma unitk_compact : IsCompact {k : E × ℝ | ⟪k.1, k.1⟫ + k.2 ^ 2 = 1} := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  refine (Metric.isBounded_closedBall (x := (0 : E × ℝ)) (r := 1)).subset fun k hk => ?_
  have hk' : ⟪k.1, k.1⟫ + k.2 ^ 2 = 1 := hk
  rw [real_inner_self_eq_norm_sq] at hk'
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
  constructor
  · nlinarith [norm_nonneg k.1, sq_nonneg k.2]
  · rw [Real.norm_eq_abs]
    exact (sq_le_one_iff_abs_le_one _).1 (by nlinarith [sq_nonneg ‖k.1‖])
end Sol
namespace Sol
variable {S : Set E} {nu : E → E}

abbrev TT := ((E × ℝ) × (E × ℝ)) × (E × ℝ)

set_option maxHeartbeats 1000000 in
lemma deg_key (h : Surf S nu) :
    IsClosed {q : TT | ⟪q.2.1, q.1.2.1⟫ = 0 ∧ ⟪q.2.1, q.1.1.1⟫ = 0 ∧
      ∀ y ∈ S, ⟪y, q.1.1.1⟫ = q.1.1.2 → cr (nu y) q.1.1.1 ≠ 0 → ⟪nu y, K q.1.2 q.2 y⟫ = 0} := by
  refine isClosed_of_closure_subset fun q hq => ?_
  have hf := mem_closure_iff_frequently.1 hq
  refine ⟨?_, ?_, ?_⟩
  · have hc : IsClosed {q : TT | ⟪q.2.1, q.1.2.1⟫ = 0} :=
      isClosed_eq (continuous_snd.fst.inner continuous_fst.snd.fst) continuous_const
    exact closure_minimal (fun q hq => hq.1) hc hq
  · have hc : IsClosed {q : TT | ⟪q.2.1, q.1.1.1⟫ = 0} :=
      isClosed_eq (continuous_snd.fst.inner continuous_fst.fst.fst) continuous_const
    exact closure_minimal (fun q hq => hq.2.1) hc hq
  · intro y hy hyH hyn
    obtain ⟨Y, h1, h2, h3⟩ := h.persist hy hyH hyn
    obtain ⟨U, F, hF, hxU, hk⟩ := h.loc _ hy
    have h11 : ContinuousAt (fun q' : TT => q'.1.1) q := continuous_fst.fst.continuousAt
    have hYc : ContinuousAt (fun q' : TT => Y q'.1.1) q :=
      ContinuousAt.comp (f := fun q' : TT => q'.1.1) (g := Y) (x := q) h1.continuousAt h11
    have hG : ContinuousAt (gr F) (Y q.1.1) := by
      rw [h2]; exact (contAt_gr (hF.smooth _ hxU)).continuousAt
    have hgc : ContinuousAt (fun q' : TT => gr F (Y q'.1.1)) q :=
      ContinuousAt.comp (f := fun q' : TT => Y q'.1.1) (g := gr F) (x := q) hG hYc
    have ha : ContinuousAt (fun q' : TT => (q'.1.2, q'.2, Y q'.1.1)) q :=
      (continuous_fst.snd.continuousAt).prodMk (continuousAt_snd.prodMk hYc)
    have hKc : ContinuousAt (fun q' : TT => K q'.1.2 q'.2 (Y q'.1.1)) q :=
      ContinuousAt.comp (f := fun q' : TT => (q'.1.2, q'.2, Y q'.1.1))
        (g := fun q : (E × ℝ) × (E × ℝ) × E => K q.1 q.2.1 q.2.2) (x := q) K_cont.continuousAt ha
    have hc : Tendsto (fun q' : TT => ⟪gr F (Y q'.1.1), K q'.1.2 q'.2 (Y q'.1.1)⟫) (𝓝 q)
        (𝓝 ⟪gr F (Y q.1.1), K q.1.2 q.2 (Y q.1.1)⟫) := hgc.inner (𝕜 := ℝ) hKc
    have h4 := h11.eventually h3
    have hU' : ∀ᶠ q' : TT in 𝓝 q, Y q'.1.1 ∈ U :=
      hYc.eventually (by simp only [h2]; exact hF.op.mem_nhds hxU)
    have hfr : ∃ᶠ q' : TT in 𝓝 q,
        ⟪gr F (Y q'.1.1), K q'.1.2 q'.2 (Y q'.1.1)⟫ ∈ ({0} : Set ℝ) := by
      refine hf.mp ?_
      filter_upwards [h4, hU'] with q' hq' hu hs
      obtain ⟨k, hk0, hk'⟩ := hk _ hu hq'.1
      have := hs.2.2 _ hq'.1 hq'.2.1 hq'.2.2
      rw [hk', inner_smul_left] at this
      exact (mul_eq_zero.1 this).resolve_left hk0
    have h0 := (isClosed_singleton (x := (0:ℝ))).mem_of_frequently_of_tendsto hfr hc
    simp only [h2, mem_singleton_iff] at h0
    obtain ⟨k, hk0, hk'⟩ := hk _ hxU hy
    rw [hk', inner_smul_left, h0, mul_zero]

lemma deg_closed (h : Surf S nu)
    (unitk_compact : IsCompact {k : E × ℝ | ⟪k.1, k.1⟫ + k.2 ^ 2 = 1}) :
    IsClosed {q : (E × ℝ) × (E × ℝ) | Deg S nu q.1 q.2} :=
  projClosed (deg_key h) unitk_compact
end Sol
namespace Sol
variable {S : Set E} {nu : E → E}

set_option maxHeartbeats 1000000 in
lemma cr_sq (a b : E) : ⟪cr a b, cr a b⟫ = ⟪a, a⟫ * ⟪b, b⟫ - ⟪a, b⟫ ^ 2 := by
  simp only [inner3, cr0, cr1, cr2]; ring

lemma rf_smooth : ContDiff ℝ 4 fun q : (E × ℝ) × E => rf q.1 q.2 := by
  unfold rf
  exact contDiff_snd.sub ((contDiff_const.mul
    ((contDiff_snd.inner ℝ contDiff_fst.fst).sub contDiff_fst.snd)).smul contDiff_fst.fst)

lemma rf_rf {p : E × ℝ} (hp : ⟪p.1, p.1⟫ = 1) (y : E) : rf p (rf p y) = y := by
  have : ⟪rf p y, p.1⟫ = 2 * p.2 - ⟪y, p.1⟫ := by
    simp only [rf, inner_sub_left, inner_smul_left, hp]; simp; ring
  rw [rf, this, rf]
  module

lemma rf_height {p : E × ℝ} (hp : ⟪p.1, p.1⟫ = 1) (y : E) :
    ⟪rf p y, p.1⟫ - p.2 = -(⟪y, p.1⟫ - p.2) := by
  simp only [rf, inner_sub_left, inner_smul_left, hp]; simp; ring

lemma rf_inner {p : E × ℝ} (y w : E) :
    ⟪rf p y, w⟫ = ⟪y, w⟫ - 2 * (⟪y, p.1⟫ - p.2) * ⟪p.1, w⟫ := by
  simp only [rf, inner_sub_left, inner_smul_left]; simp

lemma K_smul (c : ℝ) (p k : E × ℝ) (y : E) : K p (c • k) y = c • K p k y := by
  simp only [K, Prod.smul_fst, Prod.smul_snd, inner_smul_right, smul_eq_mul]; module

lemma K_add (p k k' : E × ℝ) (y : E) : K p (k + k') y = K p k y + K p k' y := by
  simp only [K, Prod.fst_add, Prod.snd_add, inner_add_right]; module

lemma rf_deriv {p : ℝ → E × ℝ} {p' : E × ℝ} {t₀ : ℝ} (hp : HasDerivAt p p' t₀) (x : E)
    (h1 : ⟪(p t₀).1, (p t₀).1⟫ = 1) (h2 : ⟪p'.1, (p t₀).1⟫ = 0) :
    HasDerivAt (fun t => rf (p t) x) ((-2 : ℝ) • K (p t₀) p' (rf (p t₀) x)) t₀ := by
  have a1 : HasDerivAt (fun t => (p t).1) p'.1 t₀ := hp.fst
  have a2 : HasDerivAt (fun t => (p t).2) p'.2 t₀ := hp.snd
  have a3 := (((hasDerivAt_const t₀ x).inner ℝ a1).sub a2).const_mul 2
  have a4 := (a3.smul a1).const_sub x
  refine a4.congr_deriv ?_
  simp only [K]
  rw [rf_height h1, rf_inner, real_inner_comm p'.1 (p t₀).1, h2]
  simp only [inner_zero_left, Pi.sub_apply]
  module

lemma deg_not {H₀ p₀ : E × ℝ} (hd : ¬ Deg S nu H₀ p₀) (k : E × ℝ) (hk : k ≠ 0)
    (h1 : ⟪k.1, p₀.1⟫ = 0) (h2 : ⟪k.1, H₀.1⟫ = 0) :
    ∃ y ∈ S, ⟪y, H₀.1⟫ = H₀.2 ∧ cr (nu y) H₀.1 ≠ 0 ∧ ⟪nu y, K p₀ k y⟫ ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hpos : 0 < ⟪k.1, k.1⟫ + k.2 ^ 2 := by
    rcases eq_or_ne k.1 0 with h | h
    · have : k.2 ≠ 0 := fun h' => hk (Prod.ext h h')
      rw [h, inner_zero_left, zero_add]; positivity
    · have : 0 < ⟪k.1, k.1⟫ := real_inner_self_pos.2 h
      positivity
  set c := (√(⟪k.1, k.1⟫ + k.2 ^ 2))⁻¹ with hc
  have hc2 : c ^ 2 * (⟪k.1, k.1⟫ + k.2 ^ 2) = 1 := by
    rw [hc, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  refine hd ⟨c • k, ?_, ?_, ?_, ?_⟩
  · simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_left, inner_smul_right, smul_eq_mul]
    simp only [conj_trivial]
    linear_combination hc2
  · rw [Prod.smul_fst, inner_smul_left, h1, mul_zero]
  · rw [Prod.smul_fst, inner_smul_left, h2, mul_zero]
  · intro y hy hyH hyn
    rw [K_smul, inner_smul_right, hcon y hy hyH hyn, mul_zero]

set_option maxHeartbeats 1000000 in
lemma piece (h : Surf S nu) {H₀ p₀ : E × ℝ} (hH0 : H₀.1 ≠ 0)
    (hclean : ∀ y ∈ S, ⟪y, H₀.1⟫ = H₀.2 → cr (nu y) H₀.1 ≠ 0)
    (hs : Sym S nu H₀ p₀) (hd : ¬ Deg S nu H₀ p₀) :
    ∃ φ : E × ℝ → E × ℝ, ∃ ρ > 0, (∀ H ∈ Metric.closedBall H₀ ρ, ContDiffAt ℝ 4 φ H) ∧
      ∀ H ∈ Metric.ball H₀ ρ, ∀ p ∈ Metric.ball p₀ ρ, Sym S nu H p → p = φ H := by
  obtain ⟨hv, hvn, hsy⟩ := hs
  set t := cr p₀.1 H₀.1 with ht
  have htt : ⟪t, t⟫ ≠ 0 := by
    rw [ht, cr_sq, hv, hvn]
    have : ⟪H₀.1, H₀.1⟫ ≠ 0 := inner_self_ne_zero.2 hH0
    simpa using this
  have ht0 : t ≠ 0 := inner_self_ne_zero.1 htt
  have htv : ⟪t, p₀.1⟫ = 0 := by rw [real_inner_comm]; exact cr_perp_left _ _
  have htn : ⟪t, H₀.1⟫ = 0 := by rw [real_inner_comm]; exact cr_perp_right _ _
  obtain ⟨y₁, hy₁, hy₁H, hy₁n, ha₁⟩ := deg_not hd (t, 0) (fun h0 => ht0 (congrArg Prod.fst h0)) htv htn
  set a₁ := ⟪nu y₁, K p₀ (t, 0) y₁⟫ with ha₁d
  set b₁ := ⟪nu y₁, K p₀ (0, 1) y₁⟫ with hb₁d
  have hdec : ∀ (a b : ℝ) (y : E), ⟪nu y, K p₀ (a • t, b) y⟫ =
      a * ⟪nu y, K p₀ (t, 0) y⟫ + b * ⟪nu y, K p₀ (0, 1) y⟫ := by
    intro a b y
    have : ((a • t, b) : E × ℝ) = a • ((t, 0) : E × ℝ) + b • ((0, 1) : E × ℝ) := by
      ext1 <;> simp
    rw [this, K_add, K_smul, K_smul, inner_add_right, inner_smul_right, inner_smul_right]
  obtain ⟨y₂, hy₂, hy₂H, hy₂n, hdet⟩ := deg_not hd ((-b₁) • t, a₁)
    (fun h0 => ha₁ (congrArg Prod.snd h0))
    (by rw [inner_smul_left, htv, mul_zero]) (by rw [inner_smul_left, htn, mul_zero])
  rw [hdec] at hdet
  set a₂ := ⟪nu y₂, K p₀ (t, 0) y₂⟫ with ha₂d
  set b₂ := ⟪nu y₂, K p₀ (0, 1) y₂⟫ with hb₂d
  have hon : ∀ y, ⟪y, H₀.1⟫ = H₀.2 → ⟪rf p₀ y, H₀.1⟫ = H₀.2 := by
    intro y hy; rw [rf_inner, hvn, hy]; ring
  have hx₁ := hsy y₁ hy₁ hy₁H hy₁n
  have hx₂ := hsy y₂ hy₂ hy₂H hy₂n
  obtain ⟨Y₁, c₁, d₁, e₁⟩ := h.persist hx₁ (hon _ hy₁H) (hclean _ hx₁ (hon _ hy₁H))
  obtain ⟨Y₂, c₂, d₂, e₂⟩ := h.persist hx₂ (hon _ hy₂H) (hclean _ hx₂ (hon _ hy₂H))
  obtain ⟨U₁, F₁, hF₁, hU₁, hk₁⟩ := h.loc _ hy₁
  obtain ⟨U₂, F₂, hF₂, hU₂, hk₂⟩ := h.loc _ hy₂
  let Ψ : (E × ℝ) × (E × ℝ) → ℝ × ℝ × ℝ × ℝ := fun q =>
    (⟪q.2.1, q.1.1⟫, ⟪q.2.1, q.2.1⟫ - 1, F₁ (rf q.2 (Y₁ q.1)), F₂ (rf q.2 (Y₂ q.1)))
  have hr₁ : rf p₀ (Y₁ H₀) = y₁ := by rw [d₁, rf_rf hv]
  have hr₂ : rf p₀ (Y₂ H₀) = y₂ := by rw [d₂, rf_rf hv]
  have hG : ∀ (Y : E × ℝ → E), ContDiffAt ℝ 4 Y H₀ →
      ContDiffAt ℝ 4 (fun q : (E × ℝ) × (E × ℝ) => rf q.2 (Y q.1)) (H₀, p₀) := by
    intro Y hY
    have h1 : ContDiffAt ℝ 4 (fun q : (E × ℝ) × (E × ℝ) => Y q.1) (H₀, p₀) :=
      ContDiffAt.comp (f := fun q : (E × ℝ) × (E × ℝ) => q.1) (g := Y) (H₀, p₀) hY contDiffAt_fst
    have h2 : ContDiffAt ℝ 4 (fun q : (E × ℝ) × (E × ℝ) => (q.2, Y q.1)) (H₀, p₀) :=
      contDiffAt_snd.prodMk h1
    exact ContDiffAt.comp (f := fun q : (E × ℝ) × (E × ℝ) => (q.2, Y q.1))
      (g := fun q : (E × ℝ) × E => rf q.1 q.2) (H₀, p₀) rf_smooth.contDiffAt h2
  have hG₁ := hG Y₁ c₁
  have hG₂ := hG Y₂ c₂
  have hΨ : ContDiffAt ℝ 4 Ψ (H₀, p₀) := by
    refine ContDiffAt.prodMk ?_ (ContDiffAt.prodMk ?_ (ContDiffAt.prodMk ?_ ?_))
    · exact contDiffAt_snd.fst.inner ℝ contDiffAt_fst.fst
    · exact (contDiffAt_snd.fst.inner ℝ contDiffAt_snd.fst).sub contDiffAt_const
    · exact ContDiffAt.comp (f := fun q : (E × ℝ) × (E × ℝ) => rf q.2 (Y₁ q.1)) (g := F₁) (H₀, p₀)
        (by simp only [hr₁]; exact hF₁.smooth _ hU₁) hG₁
    · exact ContDiffAt.comp (f := fun q : (E × ℝ) × (E × ℝ) => rf q.2 (Y₂ q.1)) (g := F₂) (H₀, p₀)
        (by simp only [hr₂]; exact hF₂.smooth _ hU₂) hG₂
  have hΨ0 : Ψ (H₀, p₀) = 0 := by
    simp only [Ψ, hr₁, hr₂, (hF₁.zero _ hU₁).1 hy₁, (hF₂.zero _ hU₂).1 hy₂, hvn, hv, sub_self]
    rfl
  have hinj : ∀ η, fderiv ℝ Ψ (H₀, p₀) (0, η) = 0 → η = 0 := by
    intro η hη
    have hc : HasDerivAt (fun s : ℝ => p₀ + s • η) η 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const η).const_add p₀
    have hc0 : p₀ + (0:ℝ) • η = p₀ := by simp
    have hc' : HasDerivAt (fun s : ℝ => (H₀, p₀ + s • η)) ((0 : E × ℝ), η) 0 :=
      (hasDerivAt_const _ _).prodMk hc
    have h1 : HasDerivAt (fun s : ℝ => Ψ (H₀, p₀ + s • η)) (fderiv ℝ Ψ (H₀, p₀) (0, η)) 0 := by
      have hx : HasFDerivAt Ψ (fderiv ℝ Ψ (H₀, p₀)) (H₀, p₀ + (0:ℝ) • η) := by
        rw [hc0]; exact (hΨ.differentiableAt (by norm_num)).hasFDerivAt
      exact hx.comp_hasDerivAt (0:ℝ) hc'
    rw [hη] at h1
    have g1 : HasDerivAt (fun s : ℝ => ⟪(p₀ + s • η).1, H₀.1⟫) 0 0 := h1.fst
    have g2 : HasDerivAt (fun s : ℝ => ⟪(p₀ + s • η).1, (p₀ + s • η).1⟫ - 1) 0 0 := h1.snd.fst
    have g3 : HasDerivAt (fun s : ℝ => F₁ (rf (p₀ + s • η) (Y₁ H₀))) 0 0 := h1.snd.snd.fst
    have g4 : HasDerivAt (fun s : ℝ => F₂ (rf (p₀ + s • η) (Y₂ H₀))) 0 0 := h1.snd.snd.snd
    have hcf : HasDerivAt (fun s : ℝ => (p₀ + s • η).1) η.1 0 := hc.fst
    have k1 : ⟪η.1, H₀.1⟫ = 0 := by
      have := (hcf.inner ℝ (hasDerivAt_const (0:ℝ) H₀.1)).unique g1
      simpa using this
    have k2 : ⟪η.1, p₀.1⟫ = 0 := by
      have := ((hcf.inner ℝ hcf).sub_const 1).unique g2
      simp only [hc0, real_inner_comm] at this
      rw [real_inner_comm]; linarith
    have hK : ∀ (y : E) (U : Set E) (F : E → ℝ) (Y : E), LocF S U F → y ∈ U → y ∈ S → rf p₀ Y = y →
        (∀ y ∈ U, y ∈ S → ∃ k : ℝ, k ≠ 0 ∧ nu y = k • gr F y) →
        HasDerivAt (fun s : ℝ => F (rf (p₀ + s • η) Y)) 0 0 → ⟪nu y, K p₀ η y⟫ = 0 := by
      intro y U F Y hF hU hyS hrY hk g
      have a := rf_deriv hc Y (by rw [hc0]; exact hv) (by rw [hc0]; exact k2)
      simp only [hc0, hrY] at a
      have hFd : HasFDerivAt F (fderiv ℝ F y) (rf (p₀ + (0:ℝ) • η) Y) := by
        rw [hc0, hrY]; exact ((hF.smooth _ hU).differentiableAt (by norm_num)).hasFDerivAt
      have b := (hFd.comp_hasDerivAt (0:ℝ) a).unique g
      rw [← inner_gr, inner_smul_right] at b
      obtain ⟨k, -, hk⟩ := hk y hU hyS
      have : ⟪gr F y, K p₀ η y⟫ = 0 := by linarith
      rw [hk, inner_smul_left, this, mul_zero]
    have k3 := hK y₁ U₁ F₁ (Y₁ H₀) hF₁ hU₁ hy₁ hr₁ hk₁ g3
    have k4 := hK y₂ U₂ F₂ (Y₂ H₀) hF₂ hU₂ hy₂ hr₂ hk₂ g4
    obtain ⟨o, ho⟩ : ∃ o : ℝ, η.1 = o • t := by
      have := cr_expand p₀.1 H₀.1 η.1
      rw [k1, k2, ← ht] at this
      refine ⟨⟪η.1, t⟫ / ⟪t, t⟫, ?_⟩
      rw [div_eq_inv_mul, mul_smul]
      rw [eq_inv_smul_iff₀ htt, this]; simp
    have hη' : η = (o • t, η.2) := Prod.ext ho rfl
    rw [hη', hdec] at k3 k4
    have w1 : o = 0 := by
      have : o * (-b₁ * a₂ + a₁ * b₂) = 0 := by linear_combination b₂ * k3 - b₁ * k4
      exact (mul_eq_zero.1 this).resolve_right hdet
    have w2 : η.2 = 0 := by
      have : η.2 * (-b₁ * a₂ + a₁ * b₂) = 0 := by linear_combination a₁ * k4 - a₂ * k3
      exact (mul_eq_zero.1 this).resolve_right hdet
    rw [hη', w1, w2, zero_smul]; rfl
  obtain ⟨φ, f1, f2, -, f4⟩ := ift (by simp) Ψ H₀ p₀ hΨ hinj
  rw [hΨ0] at f4
  have f1' : ∀ᶠ H in 𝓝 H₀, ContDiffAt ℝ 4 φ H := f1.eventually (by simp)
  have hfst : Tendsto (fun q : (E × ℝ) × (E × ℝ) => q.1) (𝓝 (H₀, p₀)) (𝓝 H₀) := continuousAt_fst
  have u1 : ∀ᶠ q : (E × ℝ) × (E × ℝ) in 𝓝 (H₀, p₀), rf q.2 (Y₁ q.1) ∈ U₁ :=
    hG₁.continuousAt.eventually (by simp only [hr₁]; exact hF₁.op.mem_nhds hU₁)
  have u2 : ∀ᶠ q : (E × ℝ) × (E × ℝ) in 𝓝 (H₀, p₀), rf q.2 (Y₂ q.1) ∈ U₂ :=
    hG₂.continuousAt.eventually (by simp only [hr₂]; exact hF₂.op.mem_nhds hU₂)
  have f5 : ∀ᶠ q : (E × ℝ) × (E × ℝ) in 𝓝 (H₀, p₀), Sym S nu q.1 q.2 → q.2 = φ q.1 := by
    filter_upwards [f4, u1, u2, hfst.eventually e₁, hfst.eventually e₂] with q q4 q1 q2 q5 q6 hq
    apply q4
    have z1 := (hF₁.zero _ q1).1 (hq.2.2 _ q5.1 q5.2.1 q5.2.2)
    have z2 := (hF₂.zero _ q2).1 (hq.2.2 _ q6.1 q6.2.1 q6.2.2)
    simp only [Ψ, z1, z2, hq.1, hq.2.1, sub_self]; rfl
  obtain ⟨ε₁, he₁, h₁⟩ := Metric.eventually_nhds_iff_ball.1 f1'
  obtain ⟨ε₂, he₂, h₂⟩ := Metric.eventually_nhds_iff_ball.1 f5
  have hm : 0 < min ε₁ ε₂ := lt_min he₁ he₂
  refine ⟨φ, min ε₁ ε₂ / 2, by linarith, ?_, ?_⟩
  · intro H hH
    apply h₁
    rw [Metric.mem_closedBall] at hH
    rw [Metric.mem_ball]; linarith [min_le_left ε₁ ε₂]
  · intro H hH p hp hS
    refine h₂ (H, p) ?_ hS
    rw [← ball_prod_same]
    rw [Metric.mem_ball] at hH hp
    exact ⟨by rw [Metric.mem_ball]; linarith [min_le_right ε₁ ε₂],
      by rw [Metric.mem_ball]; linarith [min_le_right ε₁ ε₂]⟩
end Sol
namespace Sol
variable {S : Set E} {nu : E → E}

lemma exists_trans {N : E} (hN : N ≠ 0) : ∃ n : E, cr N n ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have h0 := hcon (!₂[1, 0, 0])
  have h1 := hcon (!₂[0, 1, 0])
  have a1 : N 1 = 0 := by have := congrArg (fun z : E => z 2) h0; simpa [cr2] using this
  have a2 : N 2 = 0 := by have := congrArg (fun z : E => z 1) h0; simpa [cr1] using this
  have a0 : N 0 = 0 := by have := congrArg (fun z : E => z 2) h1; simpa [cr2] using this
  exact hN (ext3 (by simpa using a0) (by simpa using a1) (by simpa using a2))

lemma par_of_cr {N n : E} (hN : N ≠ 0) (h : cr N n = 0) : ∃ k : ℝ, n = k • N := by
  refine par_of_perp hN fun e he => ?_
  have h0 := congrArg (fun z : E => z 0) h
  have h1 := congrArg (fun z : E => z 1) h
  have h2 := congrArg (fun z : E => z 2) h
  simp only [cr0, cr1, cr2, PiLp.zero_apply] at h0 h1 h2
  rw [inner3] at he ⊢
  by_contra hne
  apply hN
  have hx : ∀ i, N i * (n 0 * e 0 + n 1 * e 1 + n 2 * e 2) = 0 := by
    intro i; fin_cases i
    · show N 0 * _ = 0
      linear_combination n 0 * he + e 1 * h2 - e 2 * h1
    · show N 1 * _ = 0
      linear_combination n 1 * he - e 0 * h2 + e 2 * h0
    · show N 2 * _ = 0
      linear_combination n 2 * he + e 0 * h1 - e 1 * h0
  exact ext3 (by simpa using (mul_eq_zero.1 (hx 0)).resolve_right hne)
    (by simpa using (mul_eq_zero.1 (hx 1)).resolve_right hne)
    (by simpa using (mul_eq_zero.1 (hx 2)).resolve_right hne)

set_option maxHeartbeats 1000000 in
lemma meager_loc (h : Surf S nu) {x₀ : E} (hx : x₀ ∈ S) :
    ∃ ρ > 0, ∃ Z : Set (E × ℝ), IsClosed Z ∧ Dense Zᶜ ∧ ∀ y ∈ Metric.ball x₀ ρ, y ∈ S →
      ∀ H : E × ℝ, ⟪y, H.1⟫ = H.2 → cr (nu y) H.1 = 0 → H ∈ Z := by
  obtain ⟨n₀, hn₀⟩ := exists_trans (h.nu_ne hx)
  obtain ⟨U, F, hF, hxU, hk⟩ := h.loc _ hx
  obtain ⟨m, Y, -, h1, h2, -, h4⟩ := h.chart hx hn₀
  let ι : ℝ × ℝ → E × ℝ × ℝ := fun z => (n₀, z.1, z.2)
  have hι : ContDiff ℝ 4 ι := by fun_prop
  set z₀ : ℝ × ℝ := (⟪x₀, n₀⟫, ⟪x₀, m⟫) with hz₀
  have w1 : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ 4 Y (ι z) ∧ Y (ι z) ∈ U := by
    have hc : Tendsto ι (𝓝 z₀) (𝓝 (ι z₀)) := hι.continuous.continuousAt
    refine hc.eventually ((h1.eventually (by simp)).and
      (h1.continuousAt.eventually ?_))
    show ∀ᶠ y in 𝓝 (Y (n₀, ⟪x₀, n₀⟫, ⟪x₀, m⟫)), y ∈ U
    rw [h2]; exact hF.op.mem_nhds hxU
  obtain ⟨δ, hδ, hB⟩ := Metric.eventually_nhds_iff_ball.1 w1
  have w2 : ∀ᶠ y in 𝓝 x₀, y ∈ U ∧ (y ∈ S → Y (n₀, ⟪y, n₀⟫, ⟪y, m⟫) = y) ∧
      ((⟪y, n₀⟫, ⟪y, m⟫) : ℝ × ℝ) ∈ Metric.ball z₀ δ := by
    refine (hF.op.eventually_mem hxU).and (Filter.Eventually.and ?_ ?_)
    · have hc : Tendsto (fun y : E => (n₀, y)) (𝓝 x₀) (𝓝 (n₀, x₀)) :=
        (continuous_const.prodMk continuous_id).continuousAt
      exact hc.eventually h4
    · have hc : ContinuousAt (fun y : E => ((⟪y, n₀⟫, ⟪y, m⟫) : ℝ × ℝ)) x₀ := by fun_prop
      exact hc.eventually (Metric.ball_mem_nhds _ hδ)
  obtain ⟨ρ', hρ', hB'⟩ := Metric.eventually_nhds_iff_ball.1 w2
  have hsub : ∀ y ∈ Metric.closedBall x₀ (ρ' / 2), y ∈ Metric.ball x₀ ρ' := fun y hy =>
    Metric.closedBall_subset_ball (by linarith) hy
  let g : (E × ℝ) × E → ℝ × E := fun q => (⟪q.2, q.1.1⟫ - q.1.2, cr (gr F q.2) q.1.1)
  have hgc : ContinuousOn g (univ ×ˢ Metric.closedBall x₀ (ρ' / 2)) := by
    intro q hq
    have hu : q.2 ∈ U := (hB' _ (hsub _ hq.2)).1
    have a1 : ContinuousAt (fun q : (E × ℝ) × E => gr F q.2) q :=
      ContinuousAt.comp (f := fun q : (E × ℝ) × E => q.2) (g := gr F) (x := q)
        (contAt_gr (hF.smooth _ hu)).continuousAt continuousAt_snd
    have a2 : ContinuousAt (fun q : (E × ℝ) × E => (gr F q.2, q.1.1)) q :=
      a1.prodMk continuous_fst.fst.continuousAt
    have a3 : ContinuousAt (fun q : (E × ℝ) × E => cr (gr F q.2) q.1.1) q :=
      ContinuousAt.comp (f := fun q : (E × ℝ) × E => (gr F q.2, q.1.1))
        (g := fun q : E × E => cr q.1 q.2) (x := q) cr_cont.continuousAt a2
    have a4 : ContinuousAt (fun q : (E × ℝ) × E => ⟪q.2, q.1.1⟫ - q.1.2) q := by fun_prop
    exact (a4.prodMk a3).continuousWithinAt
  have hC : IsClosed (((univ : Set (E × ℝ)) ×ˢ Metric.closedBall x₀ (ρ' / 2) ∩ g ⁻¹' {0}) ∩
      (Prod.snd ⁻¹' S)) :=
    (hgc.preimage_isClosed_of_isClosed (isClosed_univ.prod Metric.isClosed_closedBall)
      isClosed_singleton).inter (h.closed.preimage continuous_snd)
  refine ⟨ρ' / 2, by linarith, _, projClosed hC (isCompact_closedBall x₀ (ρ' / 2)), ?_, ?_⟩
  · let G : ℝ × ℝ × ℝ → E × ℝ := fun z =>
      (z.1 • gr F (Y (ι z.2)), z.1 * ⟪Y (ι z.2), gr F (Y (ι z.2))⟫)
    have hG : ContDiffOn ℝ 1 G (univ ×ˢ Metric.ball z₀ δ) := by
      intro z hz
      obtain ⟨b1, b2⟩ := hB _ hz.2
      have c1 : ContDiffAt ℝ 4 (fun z : ℝ × ℝ × ℝ => ι z.2) z :=
        (hι.comp contDiff_snd).contDiffAt
      have c2 : ContDiffAt ℝ 4 (fun z : ℝ × ℝ × ℝ => Y (ι z.2)) z :=
        ContDiffAt.comp (f := fun z : ℝ × ℝ × ℝ => ι z.2) (g := Y) z b1 c1
      have c3 : ContDiffAt ℝ 3 (fun z : ℝ × ℝ × ℝ => gr F (Y (ι z.2))) z :=
        ContDiffAt.comp (f := fun z : ℝ × ℝ × ℝ => Y (ι z.2)) (g := gr F) z
          (contAt_gr (hF.smooth _ b2)) (c2.of_le (by norm_num))
      have c4 : ContDiffAt ℝ 3 G z :=
        (contDiffAt_fst.smul c3).prodMk
          (contDiffAt_fst.mul ((c2.of_le (by norm_num)).inner ℝ c3))
      exact (c4.of_le (by norm_num)).contDiffWithinAt
    have hdim : dimH (univ ×ˢ Metric.ball z₀ δ : Set (ℝ × ℝ × ℝ)) < Module.finrank ℝ (E × ℝ) := by
      refine (dimH_mono (subset_univ _)).trans_lt ?_
      rw [Real.dimH_univ_eq_finrank]
      simp only [Module.finrank_prod, finrank_euclideanSpace, Fintype.card_fin, Module.finrank_self]
      norm_num
    have hden := hG.dense_compl_image_of_dimH_lt_finrank
      (convex_univ.prod (convex_ball z₀ δ)) Subset.rfl hdim
    refine hden.mono (compl_subset_compl.2 ?_)
    rintro H ⟨y, hyB, ⟨⟨-, hy0⟩, hyS⟩⟩
    obtain ⟨b1, b2, b3⟩ := hB' _ (hsub _ hyB)
    have e1 : ⟪y, H.1⟫ - H.2 = 0 := congrArg Prod.fst hy0
    have e2 : cr (gr F y) H.1 = 0 := congrArg Prod.snd hy0
    obtain ⟨k, hk⟩ := par_of_cr (hF.reg _ b1) e2
    refine ⟨(k, ⟪y, n₀⟫, ⟪y, m⟫), ⟨mem_univ _, b3⟩, ?_⟩
    have e3 : Y (ι (⟪y, n₀⟫, ⟪y, m⟫)) = y := b2 hyS
    simp only [G, e3]
    refine Prod.ext hk.symm ?_
    have : ⟪y, H.1⟫ = k * ⟪y, gr F y⟫ := by rw [hk, inner_smul_right]
    simp only; linarith
  · intro y hy hyS H hH hcr
    have hy' := Metric.ball_subset_closedBall hy
    refine ⟨y, hy', ⟨⟨mem_univ _, hy'⟩, ?_⟩, hyS⟩
    obtain ⟨k, hk0, hk⟩ := hk _ (hB' _ (hsub _ hy')).1 hyS
    rw [hk, cr_smul_left] at hcr
    have : cr (gr F y) H.1 = 0 := (smul_eq_zero.1 hcr).resolve_left hk0
    simp only [mem_preimage, mem_singleton_iff, g, this, hH, sub_self]; rfl

lemma meager (h : Surf S nu) : ∃ 𝒵 : Set (Set (E × ℝ)), 𝒵.Countable ∧
    (∀ Z ∈ 𝒵, IsClosed Z ∧ Dense Zᶜ) ∧ ∀ H : E × ℝ, (∀ Z ∈ 𝒵, H ∉ Z) →
      ∀ y ∈ S, ⟪y, H.1⟫ = H.2 → cr (nu y) H.1 ≠ 0 := by
  choose! ρ hρ Z hZ1 hZ2 hZ3 using fun x (hx : x ∈ S) => meager_loc h hx
  obtain ⟨T, hT, hTc⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : S => Metric.ball (x : E) (ρ x)) (fun _ => Metric.isOpen_ball)
  refine ⟨(fun x : S => Z x) '' T, hT.image _, ?_, ?_⟩
  · rintro _ ⟨x, -, rfl⟩; exact ⟨hZ1 x x.2, hZ2 x x.2⟩
  · intro H hH y hy hyH hcr
    have : y ∈ ⋃ i ∈ T, Metric.ball (i : E) (ρ i) := by
      rw [hTc]; exact mem_iUnion.2 ⟨⟨y, hy⟩, Metric.mem_ball_self (hρ y hy)⟩
    simp only [mem_iUnion] at this
    obtain ⟨x, hxT, hyx⟩ := this
    exact hH _ ⟨x, hxT, rfl⟩ (hZ3 x x.2 y hyx hy H hyH hcr)
end Sol
namespace Sol
variable {S : Set E} {nu : E → E}

lemma mirror_compact (k : ℝ) : IsCompact {p : E × ℝ | ⟪p.1, p.1⟫ = 1 ∧ |p.2| ≤ k} := by
  have c1 : IsClosed {p : E × ℝ | ⟪p.1, p.1⟫ = 1} := isClosed_eq (by fun_prop) (by fun_prop)
  have c2 : IsClosed {p : E × ℝ | |p.2| ≤ k} := isClosed_le (by fun_prop) (by fun_prop)
  refine Metric.isCompact_of_isClosed_isBounded (c1.inter c2) ?_
  refine (Metric.isBounded_closedBall (x := (0 : E × ℝ)) (r := max 1 k)).subset fun p hp => ?_
  have h1 : ⟪p.1, p.1⟫ = 1 := hp.1
  rw [real_inner_self_eq_norm_sq] at h1
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  refine max_le_max ?_ ?_
  · nlinarith [norm_nonneg p.1]
  · rw [Real.norm_eq_abs]; exact hp.2

set_option maxHeartbeats 1000000 in
/-- Baire category selection of the mirrors -/
theorem select (h : Surf S nu) (hsym : ∀ H : E × ℝ, H.1 ≠ 0 → ∃ p, Sym S nu H p)
    {W : Set (E × ℝ)} (hW : IsOpen W) (hne : W.Nonempty) (hn : ∀ H ∈ W, H.1 ≠ 0) :
    ∃ V ⊆ W, IsOpen V ∧ V.Nonempty ∧
      ((∀ H ∈ V, ∃ p : E × ℝ, ⟪p.1, p.1⟫ = 1 ∧ ⟪p.1, H.1⟫ = 0 ∧ Deg S nu H p) ∨
        ∃ φ : E × ℝ → E × ℝ, (∀ H ∈ V, ContDiffAt ℝ 4 φ H) ∧ (∀ H ∈ V, Sym S nu H (φ H)) ∧
          ∀ H ∈ V, ¬ Deg S nu H (φ H)) := by
  classical
  obtain ⟨𝒵, hZc, hZ, hclean⟩ := meager h
  let D : ℕ → Set (E × ℝ) := fun k => {H | ∃ p ∈ {p : E × ℝ | ⟪p.1, p.1⟫ = 1 ∧ |p.2| ≤ k},
    (H, p) ∈ {q : (E × ℝ) × (E × ℝ) | Sym S nu q.1 q.2} ∩ {q | Deg S nu q.1 q.2}}
  have hD : ∀ k, IsClosed (D k) := fun k =>
    projClosed ((sym_closed h).inter (deg_closed h unitk_compact)) (mirror_compact k)
  let G : Set ((E × ℝ) × (E × ℝ)) := {q | q.1.1 ≠ 0 ∧
    (∀ y ∈ S, ⟪y, q.1.1⟫ = q.1.2 → cr (nu y) q.1.1 ≠ 0) ∧ Sym S nu q.1 q.2 ∧ ¬ Deg S nu q.1 q.2}
  choose! Φ ρ hρ hΦ hΦu using fun q (hq : q ∈ G) => piece h hq.1 hq.2.1 hq.2.2.1 hq.2.2.2
  obtain ⟨T, hT, hTc⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun q : G => Metric.ball (q : (E × ℝ) × (E × ℝ)).1 (ρ q) ×ˢ Metric.ball (q : (E × ℝ) × (E × ℝ)).2 (ρ q))
    (fun _ => Metric.isOpen_ball.prod Metric.isOpen_ball)
  let C : G → Set (E × ℝ) := fun q => Metric.closedBall (q : (E × ℝ) × (E × ℝ)).1 (ρ q) ∩
    (fun H => (H, Φ q H)) ⁻¹' {q | Sym S nu q.1 q.2}
  have hC : ∀ q : G, IsClosed (C q) := by
    intro q
    refine ContinuousOn.preimage_isClosed_of_isClosed ?_ Metric.isClosed_closedBall (sym_closed h)
    intro H hH
    exact (continuousAt_id.prodMk (hΦ q q.2 H hH).continuousAt).continuousWithinAt
  let 𝒯 : Set (Set (E × ℝ)) := (({Wᶜ} ∪ 𝒵) ∪ range D) ∪ C '' T
  have h1 : ∀ s ∈ 𝒯, IsClosed s := by
    rintro s (((hs | hs) | ⟨k, rfl⟩) | ⟨q, -, rfl⟩)
    · rw [mem_singleton_iff.1 hs]; exact hW.isClosed_compl
    · exact (hZ s hs).1
    · exact hD k
    · exact hC q
  have h2 : 𝒯.Countable :=
    (((countable_singleton _).union hZc).union (countable_range D)).union (hT.image C)
  have h3 : ⋃₀ 𝒯 = univ := by
    refine eq_univ_of_forall fun H => ?_
    by_cases hHW : H ∈ W
    · by_cases hHZ : ∃ Z ∈ 𝒵, H ∈ Z
      · obtain ⟨Z, hZ, hHZ⟩ := hHZ
        exact ⟨Z, Or.inl (Or.inl (Or.inr hZ)), hHZ⟩
      · push Not at hHZ
        obtain ⟨p, hp⟩ := hsym H (hn H hHW)
        by_cases hd : Deg S nu H p
        · refine ⟨D ⌈|p.2|⌉₊, Or.inl (Or.inr ⟨_, rfl⟩), p, ⟨hp.1, Nat.le_ceil _⟩, hp, hd⟩
        · have hq : (H, p) ∈ G := ⟨hn H hHW, hclean H hHZ, hp, hd⟩
          have : (H, p) ∈ ⋃ q ∈ T, Metric.ball (q : (E × ℝ) × (E × ℝ)).1 (ρ q) ×ˢ
              Metric.ball (q : (E × ℝ) × (E × ℝ)).2 (ρ q) := by
            rw [hTc]
            exact mem_iUnion.2 ⟨⟨(H, p), hq⟩, Metric.mem_ball_self (hρ _ hq),
              Metric.mem_ball_self (hρ _ hq)⟩
          simp only [mem_iUnion] at this
          obtain ⟨q, hqT, hq1, hq2⟩ := this
          refine ⟨C q, Or.inr ⟨q, hqT, rfl⟩, Metric.ball_subset_closedBall hq1, ?_⟩
          have := hΦu q q.2 H hq1 p hq2 hp
          show Sym S nu H (Φ q H)
          rw [← this]; exact hp
    · exact ⟨Wᶜ, Or.inl (Or.inl (Or.inl rfl)), hHW⟩
  have h4 := dense_sUnion_interior_of_closed h1 h2 h3
  obtain ⟨H, hHW, hH⟩ := h4.inter_open_nonempty W hW hne
  simp only [mem_iUnion] at hH
  obtain ⟨s, hs, hHs⟩ := hH
  rcases hs with ((hs | hs) | ⟨k, rfl⟩) | ⟨q, -, rfl⟩
  · rw [mem_singleton_iff.1 hs] at hHs
    exact absurd hHW (interior_subset hHs)
  · rw [interior_eq_empty_iff_dense_compl.2 (hZ s hs).2] at hHs
    exact absurd hHs (notMem_empty _)
  · refine ⟨W ∩ interior (D k), inter_subset_left, hW.inter isOpen_interior, ⟨H, hHW, hHs⟩,
      Or.inl ?_⟩
    rintro H' ⟨-, hH'⟩
    obtain ⟨p, hp, hs, hd⟩ := interior_subset hH'
    exact ⟨p, hp.1, hs.2.1, hd⟩
  · have hcd : ∀ H ∈ W ∩ interior (C q), ContDiffAt ℝ 4 (Φ q) H := fun H hH =>
      hΦ q q.2 H (interior_subset hH.2).1
    have hsy : ∀ H ∈ W ∩ interior (C q), Sym S nu H (Φ q H) := fun H hH =>
      (interior_subset hH.2).2
    by_cases hall : ∀ H ∈ W ∩ interior (C q), Deg S nu H (Φ q H)
    · refine ⟨W ∩ interior (C q), inter_subset_left, hW.inter isOpen_interior, ⟨H, hHW, hHs⟩,
        Or.inl fun H' hH' => ⟨Φ q H', (hsy H' hH').1, (hsy H' hH').2.1, hall H' hH'⟩⟩
    · push Not at hall
      obtain ⟨H₁, hH₁, hd₁⟩ := hall
      have hop : IsOpen ((W ∩ interior (C q)) ∩ (fun H => (H, Φ q H)) ⁻¹'
          {q | Deg S nu q.1 q.2}ᶜ) := by
        refine ContinuousOn.isOpen_inter_preimage ?_ (hW.inter isOpen_interior)
          (deg_closed h unitk_compact).isOpen_compl
        intro H hH
        exact (continuousAt_id.prodMk (hcd H hH).continuousAt).continuousWithinAt
      exact ⟨_, fun H hH => hH.1.1, hop, ⟨H₁, hH₁, hd₁⟩, Or.inr ⟨Φ q, fun H hH => hcd H hH.1,
        fun H hH => hsy H hH.1, fun H hH => hH.2⟩⟩
end Sol
namespace Sol
variable {S : Set E} {nu : E → E}

/-- smooth choice of mirrors on an open set of planes -/
structure Mir (S : Set E) (nu : E → E) (V : Set (E × ℝ)) (φ : E × ℝ → E × ℝ) : Prop where
  op : IsOpen V
  ne : ∀ H ∈ V, H.1 ≠ 0
  smooth : ∀ H ∈ V, ContDiffAt ℝ 4 φ H
  sym : ∀ H ∈ V, Sym S nu H (φ H)

variable {V : Set (E × ℝ)} {φ : E × ℝ → E × ℝ}

lemma line_deriv (H ξ : E × ℝ) : HasDerivAt (fun t : ℝ => H + t • ξ) ξ 0 := by
  simpa using ((hasDerivAt_id (0:ℝ)).smul_const ξ).const_add H

lemma line_ev {V : Set (E × ℝ)} (hV : IsOpen V) {H : E × ℝ} (hH : H ∈ V) (ξ : E × ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0, H + t • ξ ∈ V :=
  (line_deriv H ξ).continuousAt.eventually (by simpa using hV.mem_nhds hH)

lemma Mir.dline (hM : Mir S nu V φ) {H : E × ℝ} (hH : H ∈ V) (ξ : E × ℝ) :
    HasDerivAt (fun t : ℝ => φ (H + t • ξ)) (fderiv ℝ φ H ξ) 0 := by
  have h1 : HasFDerivAt φ (fderiv ℝ φ H) (H + (0:ℝ) • ξ) := by
    simpa using ((hM.smooth H hH).differentiableAt (by norm_num)).hasFDerivAt
  exact h1.comp_hasDerivAt (0:ℝ) (line_deriv H ξ)

lemma Mir.orth1 (hM : Mir S nu V φ) {H : E × ℝ} (hH : H ∈ V) (ξ : E × ℝ) :
    ⟪(fderiv ℝ φ H ξ).1, (φ H).1⟫ = 0 := by
  have h1 : HasDerivAt (fun t : ℝ => (φ (H + t • ξ)).1) (fderiv ℝ φ H ξ).1 0 := (hM.dline hH ξ).fst
  have h2 := h1.inner ℝ h1
  have h3 : HasDerivAt (fun t : ℝ => ⟪(φ (H + t • ξ)).1, (φ (H + t • ξ)).1⟫) 0 0 :=
    (hasDerivAt_const (0:ℝ) (1:ℝ)).congr_of_eventuallyEq
      ((line_ev hM.op hH ξ).mono fun t ht => (hM.sym _ ht).1)
  have h4 := h2.unique h3
  simp only [zero_smul, add_zero] at h4
  rw [real_inner_comm] at h4 ⊢
  rw [real_inner_comm] at h4
  linarith [real_inner_comm (fderiv ℝ φ H ξ).1 (φ H).1]

lemma Mir.orth2 (hM : Mir S nu V φ) {H : E × ℝ} (hH : H ∈ V) (ξ : E × ℝ) :
    ⟪(fderiv ℝ φ H ξ).1, H.1⟫ = -⟪(φ H).1, ξ.1⟫ := by
  have h1 : HasDerivAt (fun t : ℝ => (φ (H + t • ξ)).1) (fderiv ℝ φ H ξ).1 0 := (hM.dline hH ξ).fst
  have h1' : HasDerivAt (fun t : ℝ => (H + t • ξ).1) ξ.1 0 := (line_deriv H ξ).fst
  have h2 := h1.inner ℝ h1'
  have h3 : HasDerivAt (fun t : ℝ => ⟪(φ (H + t • ξ)).1, (H + t • ξ).1⟫) 0 0 :=
    (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
      ((line_ev hM.op hH ξ).mono fun t ht => (hM.sym _ ht).2.1)
  have h4 := h2.unique h3
  simp only [zero_smul, add_zero] at h4
  linarith

set_option maxHeartbeats 1000000 in
lemma Mir.full (h : Surf S nu) (hM : Mir S nu V φ) {H : E × ℝ} (hH : H ∈ V) {y : E} (hy : y ∈ S)
    (hyH : ⟪y, H.1⟫ = H.2) : rf (φ H) y ∈ S := by
  by_cases hc : cr (nu y) H.1 = 0
  swap
  · exact (hM.sym H hH).2.2 y hy hyH hc
  obtain ⟨w, hw⟩ := exists_trans (h.nu_ne hy)
  set ξ : E × ℝ := (w, ⟪y, w⟫) with hξ
  have hc1 : Tendsto (fun t : ℝ => rf (φ (H + t • ξ)) y) (𝓝[≠] 0) (𝓝 (rf (φ H) y)) := by
    have a : ContinuousAt (fun t : ℝ => (φ (H + t • ξ), y)) 0 :=
      (hM.dline hH ξ).continuousAt.prodMk continuousAt_const
    have b := ContinuousAt.comp (f := fun t : ℝ => (φ (H + t • ξ), y))
      (g := fun q : (E × ℝ) × E => rf q.1 q.2) (x := (0:ℝ)) rf_cont.continuousAt a
    have b' : Tendsto (fun t : ℝ => rf (φ (H + t • ξ)) y) (𝓝 0) (𝓝 (rf (φ (H + (0:ℝ) • ξ)) y)) := b
    rw [zero_smul, add_zero] at b'
    exact b'.mono_left nhdsWithin_le_nhds
  refine h.closed.mem_of_tendsto hc1 ?_
  filter_upwards [(line_ev hM.op hH ξ).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0
  refine (hM.sym _ ht).2.2 y hy ?_ ?_
  · simp only [hξ, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, inner_add_right,
      inner_smul_right, hyH, smul_eq_mul]
  · have : cr (nu y) (H + t • ξ).1 = t • cr (nu y) w := by
      have e0 := congrArg (fun z : E => z 0) hc
      have e1 := congrArg (fun z : E => z 1) hc
      have e2 := congrArg (fun z : E => z 2) hc
      simp only [cr0, cr1, cr2, PiLp.zero_apply] at e0 e1 e2
      apply ext3 <;> simp only [hξ, cr0, cr1, cr2, Prod.fst_add, Prod.smul_fst, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
      · linear_combination e0
      · linear_combination e1
      · linear_combination e2
    rw [this]; exact smul_ne_zero ht0 hw

/-- first variation identity -/
lemma Mir.var (h : Surf S nu) (hM : Mir S nu V φ) {H : E × ℝ} (hH : H ∈ V) {y : E} (hy : y ∈ S)
    (hyH : ⟪y, H.1⟫ = H.2) (w : E) :
    ⟪nu y, K (φ H) (fderiv ℝ φ H (w, ⟪rf (φ H) y, w⟫)) y⟫ = 0 := by
  obtain ⟨hv, hvn, -⟩ := hM.sym H hH
  set x := rf (φ H) y with hx
  have hxS : x ∈ S := hM.full h hH hy hyH
  have hxH : ⟪x, H.1⟫ = H.2 := by rw [hx, rf_inner, hvn, hyH]; ring
  set ξ : E × ℝ := (w, ⟪x, w⟫) with hξ
  have hd := hM.dline hH ξ
  have h0 : φ (H + (0:ℝ) • ξ) = φ H := by rw [zero_smul, add_zero]
  have hg := rf_deriv hd x (by rw [h0]; exact hv) (by rw [h0]; exact hM.orth1 hH ξ)
  have hxy : rf (φ H) x = y := rf_rf hv y
  have hev : ∀ᶠ t : ℝ in 𝓝 0, rf (φ (H + t • ξ)) x ∈ S := by
    filter_upwards [line_ev hM.op hH ξ] with t ht
    refine hM.full h ht hxS ?_
    simp only [hξ, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, inner_add_right,
      inner_smul_right, hxH, smul_eq_mul]
  have := h.tangent hg hev
  simp only [h0, hxy, inner_smul_right] at this
  linarith

set_option maxHeartbeats 1000000 in
/-- an arc of the section through a transversal point -/
lemma Surf.arc (h : Surf S nu) {y₀ : E} {H : E × ℝ} (hy : y₀ ∈ S) (hH : ⟪y₀, H.1⟫ = H.2)
    (hn : cr (nu y₀) H.1 ≠ 0) :
    ∃ (γ : ℝ → E) (d : E), HasDerivAt γ d 0 ∧ γ 0 = y₀ ∧ d ≠ 0 ∧ ⟪nu y₀, d⟫ = 0 ∧ ⟪d, H.1⟫ = 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), γ t ∈ S ∧ ⟪γ t, H.1⟫ = H.2 ∧ cr (nu (γ t)) H.1 ≠ 0 := by
  obtain ⟨m, Y, -, h1, h2, h3, -⟩ := h.chart hy hn
  rw [hH] at h1 h2 h3
  let β : ℝ → E × ℝ × ℝ := fun t => (H.1, H.2, ⟪y₀, m⟫ + t)
  have hβ0 : β 0 = (H.1, H.2, ⟪y₀, m⟫) := by simp [β]
  have hβd : HasDerivAt β ((0 : E), (0:ℝ), (1:ℝ)) 0 := by
    refine (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk ?_)
    simpa using (hasDerivAt_id (0:ℝ)).const_add ⟪y₀, m⟫
  have hYd : HasFDerivAt Y (fderiv ℝ Y (β 0)) (β 0) := by
    rw [hβ0]; exact (h1.differentiableAt (by norm_num)).hasFDerivAt
  have hγ : HasDerivAt (fun t => Y (β t)) (fderiv ℝ Y (β 0) ((0 : E), (0:ℝ), (1:ℝ))) 0 :=
    hYd.comp_hasDerivAt (0:ℝ) hβd
  have hev : ∀ᶠ t in 𝓝 (0:ℝ), Y (β t) ∈ S ∧ ⟪Y (β t), H.1⟫ = H.2 ∧ ⟪Y (β t), m⟫ = ⟪y₀, m⟫ + t ∧
      cr (nu (Y (β t))) H.1 ≠ 0 :=
    (hβd.continuousAt : Tendsto _ _ _).eventually (by rw [hβ0]; exact h3)
  have hγ0 : Y (β 0) = y₀ := by rw [hβ0, h2]
  refine ⟨fun t => Y (β t), _, hγ, hγ0, ?_, ?_, ?_, hev.mono fun t ht => ⟨ht.1, ht.2.1, ht.2.2.2⟩⟩
  · intro hd
    have a := hγ.inner ℝ (hasDerivAt_const (0:ℝ) m)
    have b0 : HasDerivAt (fun t : ℝ => ⟪y₀, m⟫ + t) 1 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).const_add ⟪y₀, m⟫
    have b := b0.congr_of_eventuallyEq (hev.mono fun t ht => ht.2.2.1)
    have := a.unique b
    rw [hd] at this
    simp at this
  · have := h.tangent hγ (hev.mono fun t ht => ht.1)
    simpa only [hγ0] using this
  · have a := hγ.inner ℝ (hasDerivAt_const (0:ℝ) H.1)
    have b : HasDerivAt (fun t => ⟪Y (β t), H.1⟫) 0 0 :=
      (hasDerivAt_const (0:ℝ) H.2).congr_of_eventuallyEq (hev.mono fun t ht => ht.2.1)
    simpa using a.unique b

lemma clean_dense (h : Surf S nu) {W : Set (E × ℝ)} (hW : IsOpen W) (hne : W.Nonempty) :
    ∃ H ∈ W, ∀ y ∈ S, ⟪y, H.1⟫ = H.2 → cr (nu y) H.1 ≠ 0 := by
  obtain ⟨𝒵, hZc, hZ, hclean⟩ := meager h
  have hd : Dense (⋂ Z ∈ 𝒵, Zᶜ) :=
    dense_biInter_of_isOpen (fun Z hZ' => (hZ Z hZ').1.isOpen_compl) hZc (fun Z hZ' => (hZ Z hZ').2)
  obtain ⟨H, hHW, hH⟩ := hd.inter_open_nonempty W hW hne
  simp only [mem_iInter] at hH
  exact ⟨H, hHW, hclean H fun Z hZ' => hH Z hZ'⟩
end Sol
namespace Sol
variable {S : Set E} {nu : E → E} {V : Set (E × ℝ)} {φ : E × ℝ → E × ℝ}

lemma orth3 {a b c x : E} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : ⟪a, b⟫ = 0)
    (hca : ⟪c, a⟫ = 0) (hcb : ⟪c, b⟫ = 0) (h1 : ⟪x, a⟫ = 0) (h2 : ⟪x, b⟫ = 0) (h3 : ⟪x, c⟫ = 0) :
    x = 0 := by
  have haa : ⟪a, a⟫ ≠ 0 := inner_self_ne_zero.2 ha
  have hbb : ⟪b, b⟫ ≠ 0 := inner_self_ne_zero.2 hb
  have hcr : ⟪cr a b, cr a b⟫ ≠ 0 := by
    rw [cr_sq, hab]; simpa using ⟨ha, hb⟩
  have hcr0 : cr a b ≠ 0 := inner_self_ne_zero.1 hcr
  have h4 := cr_expand a b c
  rw [hca, hcb] at h4
  simp only [zero_mul, sub_zero, zero_smul, add_zero] at h4
  have h5 : ⟪c, cr a b⟫ ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at h4
    exact hc ((smul_eq_zero.1 h4).resolve_left hcr)
  refine zero_of_perp hcr0 (by rw [real_inner_comm]; exact h1) h2 ?_
  have h6 : ⟪cr a b, cr a b⟫ * ⟪x, c⟫ = ⟪c, cr a b⟫ * ⟪x, cr a b⟫ := by
    rw [← inner_smul_right, h4, inner_smul_right]
  rw [h3, mul_zero] at h6
  exact (mul_eq_zero.1 h6.symm).resolve_left h5

/-- expansion of a vector orthogonal to `n` in the frame `v, T` -/
lemma frame {v T n x : E} (hv : ⟪v, v⟫ = 1) (hT : T ≠ 0) (hn : n ≠ 0) (hTv : ⟪T, v⟫ = 0)
    (hvn : ⟪v, n⟫ = 0) (hTn : ⟪T, n⟫ = 0) (hx : ⟪x, n⟫ = 0) :
    x = ⟪x, v⟫ • v + (⟪x, T⟫ / ⟪T, T⟫) • T := by
  have hTT : ⟪T, T⟫ ≠ 0 := inner_self_ne_zero.2 hT
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  rw [← sub_eq_zero]
  refine orth3 hv0 hT hn (by rw [real_inner_comm]; exact hTv) (by rw [real_inner_comm]; exact hvn)
    (by rw [real_inner_comm]; exact hTn) ?_ ?_ ?_
  · simp only [inner_sub_left, inner_add_left, inner_smul_left, conj_trivial, hv, hTv]; ring
  · simp only [inner_sub_left, inner_add_left, inner_smul_left, conj_trivial,
      real_inner_comm T v, hTv]
    field_simp; ring
  · simp only [inner_sub_left, inner_add_left, inner_smul_left, conj_trivial, hvn, hTn, hx]; ring

noncomputable def mT (φ : E × ℝ → E × ℝ) (H : E × ℝ) : E := (fderiv ℝ φ H (0, 1)).1
noncomputable def mc (φ : E × ℝ → E × ℝ) (H : E × ℝ) : ℝ := (fderiv ℝ φ H (0, 1)).2
noncomputable def mq (φ : E × ℝ → E × ℝ) (H : E × ℝ) : E × ℝ := fderiv ℝ φ H (mT φ H, 0)
noncomputable def mth (φ : E × ℝ → E × ℝ) (H : E × ℝ) : ℝ :=
  ⟪(mq φ H).1, mT φ H⟫ / ⟪mT φ H, mT φ H⟫

lemma split_d {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E × ℝ →L[ℝ] F) (w : E)
    (s : ℝ) : L (w, s) = L (w, 0) + s • L (0, 1) := by
  rw [← map_smul, ← map_add]; congr 1; ext1 <;> simp

lemma lineD {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E × ℝ → F} {H : E × ℝ}
    (hf : DifferentiableAt ℝ f H) (w : E) (s : ℝ) :
    HasDerivAt (fun t : ℝ => f (H + t • (w, s))) (fderiv ℝ f H (w, 0) + s • fderiv ℝ f H (0, 1)) 0 := by
  have h1 : HasFDerivAt f (fderiv ℝ f H) (H + (0:ℝ) • (w, s)) := by
    simpa using hf.hasFDerivAt
  rw [← split_d]
  exact h1.comp_hasDerivAt (0:ℝ) (line_deriv H (w, s))

lemma Mir.sfd (hM : Mir S nu V φ) {H : E × ℝ} (hH : H ∈ V) : ContDiffAt ℝ 3 (fderiv ℝ φ) H :=
  (hM.smooth H hH).fderiv_right (by norm_num)
lemma Mir.sT (hM : Mir S nu V φ) {H : E × ℝ} (hH : H ∈ V) : ContDiffAt ℝ 3 (mT φ) H :=
  ((hM.sfd hH).clm_apply contDiffAt_const).fst
lemma Mir.sc (hM : Mir S nu V φ) {H : E × ℝ} (hH : H ∈ V) : ContDiffAt ℝ 3 (mc φ) H :=
  ((hM.sfd hH).clm_apply contDiffAt_const).snd
lemma Mir.sq (hM : Mir S nu V φ) {H : E × ℝ} (hH : H ∈ V) : ContDiffAt ℝ 3 (mq φ) H :=
  (hM.sfd hH).clm_apply ((hM.sT hH).prodMk contDiffAt_const)
lemma Mir.sth (hM : Mir S nu V φ) {H : E × ℝ} (hH : H ∈ V) (hT : mT φ H ≠ 0) :
    ContDiffAt ℝ 3 (mth φ) H :=
  ((hM.sq hH).fst.inner ℝ (hM.sT hH)).div ((hM.sT hH).inner ℝ (hM.sT hH)) (inner_self_ne_zero.2 hT)

lemma Mir.Tv (hM : Mir S nu V φ) {H : E × ℝ} (hH : H ∈ V) : ⟪mT φ H, (φ H).1⟫ = 0 :=
  hM.orth1 hH _
lemma Mir.Tn (hM : Mir S nu V φ) {H : E × ℝ} (hH : H ∈ V) : ⟪mT φ H, H.1⟫ = 0 := by
  have := hM.orth2 hH (0, 1); simpa [mT] using this

lemma Mir.q1 (hM : Mir S nu V φ) {H : E × ℝ} (hH : H ∈ V) (hT : mT φ H ≠ 0) :
    (mq φ H).1 = mth φ H • mT φ H := by
  have a1 : ⟪(mq φ H).1, (φ H).1⟫ = 0 := hM.orth1 hH _
  have a2 : ⟪(mq φ H).1, H.1⟫ = 0 := by
    have := hM.orth2 hH (mT φ H, 0)
    rw [mq, this, real_inner_comm, hM.Tv hH, neg_zero]
  have := frame (hM.sym H hH).1 hT (hM.ne H hH) (hM.Tv hH) (hM.sym H hH).2.1 (hM.Tn hH) a2
  rw [a1, zero_smul, zero_add] at this
  exact this

/-- first variation in the direction `T` -/
lemma Mir.R1 (h : Surf S nu) (hM : Mir S nu V φ) {H : E × ℝ} (hH : H ∈ V) (hT : mT φ H ≠ 0)
    {y : E} (hy : y ∈ S) (hyH : ⟪y, H.1⟫ = H.2) :
    ((mth φ H + ⟪y, mT φ H⟫) * ⟪y, mT φ H⟫ - (mq φ H).2 - ⟪y, mT φ H⟫ * mc φ H) * ⟪nu y, (φ H).1⟫
      - (⟪y, (φ H).1⟫ - (φ H).2) * ((mth φ H + ⟪y, mT φ H⟫) * ⟪nu y, mT φ H⟫) = 0 := by
  have h1 := hM.var h hH hy hyH (mT φ H)
  have h2 : ⟪rf (φ H) y, mT φ H⟫ = ⟪y, mT φ H⟫ := by
    rw [rf_inner, real_inner_comm (mT φ H) (φ H).1, hM.Tv hH]; ring
  have h3 : fderiv ℝ φ H (mT φ H, ⟪y, mT φ H⟫) =
      ((mth φ H + ⟪y, mT φ H⟫) • mT φ H, (mq φ H).2 + ⟪y, mT φ H⟫ * mc φ H) := by
    rw [split_d]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_add, Prod.smul_fst, add_smul, ← hM.q1 hH hT]; rfl
    · rw [Prod.snd_add, Prod.smul_snd]; rfl
  rw [h2, h3] at h1
  simp only [K, inner_sub_right, inner_smul_right] at h1
  linear_combination h1

/-- first variation in the direction `v` -/
lemma Mir.R2 (h : Surf S nu) (hM : Mir S nu V φ) {H : E × ℝ} (hH : H ∈ V)
    {y : E} (hy : y ∈ S) (hyH : ⟪y, H.1⟫ = H.2) :
    let P := fderiv ℝ φ H ((φ H).1, 0)
    let s := ⟪y, (φ H).1⟫ - (φ H).2
    (⟪y, P.1⟫ + ((φ H).2 - s) * ⟪y, mT φ H⟫ - P.2 - ((φ H).2 - s) * mc φ H) * ⟪nu y, (φ H).1⟫
      - s * (⟪nu y, P.1⟫ + ((φ H).2 - s) * ⟪nu y, mT φ H⟫) = 0 := by
  intro P s
  have h1 := hM.var h hH hy hyH (φ H).1
  have h2 : ⟪rf (φ H) y, (φ H).1⟫ = (φ H).2 - s := by
    have := rf_height (hM.sym H hH).1 y
    simp only [s]; linarith
  have h3 : fderiv ℝ φ H ((φ H).1, (φ H).2 - s) =
      (P.1 + ((φ H).2 - s) • mT φ H, P.2 + ((φ H).2 - s) * mc φ H) := by
    rw [split_d]; rfl
  rw [h2, h3] at h1
  simp only [K, inner_sub_right, inner_smul_right, inner_add_right] at h1
  linear_combination h1

set_option maxHeartbeats 1000000 in
/-- elimination of the normal in the second variation -/
lemma alg_poly {s t h θ q2 c a r e0 P2 u t' θ' c' q' Nv NT NP : ℝ}
    (R1 : ((θ + t) * t - q2 - t * c) * Nv - s * ((θ + t) * NT) = 0)
    (R2 : (e0 + a * t + (h - s) * t - P2 - (h - s) * c) * Nv - s * (NP + (h - s) * NT) = 0)
    (R3 : ((θ' + t') * t + (θ + t) * t' - q' - (t' * c + t * c')) * Nv
      + ((θ + t) * t - q2 - t * c) * (NP + (s + h) * NT)
      - (e0 + a * t + (s + h) * t - P2 - (s + h) * c) * ((θ + t) * NT)
      - s * ((θ' + t') * NT + (θ + t) * (-(a * r + (s + h) * r) * Nv + u * NT)) = 0)
    (hN : Nv ≠ 0 ∨ NT ≠ 0) (hs : s ≠ 0) :
    ((θ' + t') * t + (θ + t) * t' - q' - (t' * c + t * c')) * (θ + t)
      - 2 * ((θ + t) * t - q2 - t * c) * (t - c) * (θ + t) + 2 * ((θ + t) * t - q2 - t * c) ^ 2
      - (θ' + t') * ((θ + t) * t - q2 - t * c) + s * (θ + t) ^ 2 * (a * r + (s + h) * r)
      - (θ + t) * u * ((θ + t) * t - q2 - t * c) = 0 := by
  set A := (θ + t) * t - q2 - t * c with hA
  set Ad := (θ' + t') * t + (θ + t) * t' - q' - (t' * c + t * c') with hAd
  set E' := e0 + a * t + (h - s) * t - P2 - (h - s) * c with hE'
  set sd := e0 + a * t + (s + h) * t - P2 - (s + h) * c with hsd
  set al := s * Ad + s ^ 2 * (θ + t) * (a * r + (s + h) * r) + A * E' with hal
  set be := s * A * (s + h) - s * sd * (θ + t) - s ^ 2 * (θ' + t') - s ^ 2 * (θ + t) * u
    - A * s * (h - s) with hbe
  set P := Ad * (θ + t) - 2 * A * (t - c) * (θ + t) + 2 * A ^ 2 - (θ' + t') * A
    + s * (θ + t) ^ 2 * (a * r + (s + h) * r) - (θ + t) * u * A with hP
  have key : al * (s * (θ + t)) + be * A = s ^ 2 * P := by
    have : E' - sd = -2 * s * (t - c) := by rw [hE', hsd]; ring
    rw [hal, hbe, hP]
    linear_combination s * A * (θ + t) * this
  have k1 : al * Nv + be * NT = 0 := by rw [hal, hbe]; linear_combination s * R3 + A * R2
  have k2 : s ^ 2 * P * Nv = 0 := by
    rw [← key]; linear_combination s * (θ + t) * k1 + be * R1
  have k3 : s ^ 2 * P * NT = 0 := by
    rw [← key]; linear_combination A * k1 - al * R1
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
  rcases hN with hN | hN
  · exact (mul_eq_zero.1 ((mul_eq_zero.1 k2).resolve_right hN)).resolve_left hs2
  · exact (mul_eq_zero.1 ((mul_eq_zero.1 k3).resolve_right hN)).resolve_left hs2

lemma quad_inf {Z : Set ℝ} (hZ : Z.Infinite) {a b c : ℝ} (h : ∀ t ∈ Z, a * t ^ 2 + b * t + c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h0 : (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c) = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ (hZ.mono fun t ht => ?_)
    simp [Polynomial.IsRoot, h t ht]
  have e0 := congrArg (fun p => Polynomial.eval 0 p) h0
  have e1 := congrArg (fun p => Polynomial.eval 1 p) h0
  have e2 := congrArg (fun p => Polynomial.eval (-1) p) h0
  simp at e0 e1 e2
  refine ⟨by linarith, by linarith, e0⟩
end Sol
namespace Sol
variable {S : Set E} {nu : E → E} {V : Set (E × ℝ)} {φ : E × ℝ → E × ℝ}

lemma frame_ne {v T n x : E} (hv : ⟪v, v⟫ = 1) (hT : T ≠ 0) (hn : n ≠ 0) (hTv : ⟪T, v⟫ = 0)
    (hvn : ⟪v, n⟫ = 0) (hTn : ⟪T, n⟫ = 0) (hx : cr x n ≠ 0) : ⟪x, v⟫ ≠ 0 ∨ ⟪x, T⟫ ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hnn : ⟪n, n⟫ ≠ 0 := inner_self_ne_zero.2 hn
  have h1 : ⟪x - (⟪x, n⟫ / ⟪n, n⟫) • n, n⟫ = 0 := by
    rw [inner_sub_left, inner_smul_left, conj_trivial]; field_simp; ring
  have h2 := frame hv hT hn hTv hvn hTn h1
  have h3 : ⟪x - (⟪x, n⟫ / ⟪n, n⟫) • n, v⟫ = 0 := by
    rw [inner_sub_left, inner_smul_left, hcon.1, real_inner_comm v n, hvn]; simp
  have h4 : ⟪x - (⟪x, n⟫ / ⟪n, n⟫) • n, T⟫ = 0 := by
    rw [inner_sub_left, inner_smul_left, hcon.2, real_inner_comm T n, hTn]; simp
  rw [h3, h4, zero_smul, zero_div, zero_smul, add_zero, sub_eq_zero] at h2
  apply hx
  rw [h2]
  apply ext3 <;> simp only [cr0, cr1, cr2, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] <;> ring

lemma Mir.dT (hM : Mir S nu V φ) {H : E × ℝ} (hH : H ∈ V) (hT : mT φ H ≠ 0) (ξ : E × ℝ)
    (hξ : ⟪mT φ H, ξ.1⟫ = 0) :
    fderiv ℝ (mT φ) H ξ = (-⟪mT φ H, (fderiv ℝ φ H ξ).1⟫) • (φ H).1 +
      (⟪fderiv ℝ (mT φ) H ξ, mT φ H⟫ / ⟪mT φ H, mT φ H⟫) • mT φ H := by
  have h0 : H + (0:ℝ) • ξ = H := by simp
  have a1 : HasDerivAt (fun t : ℝ => mT φ (H + t • ξ)) (fderiv ℝ (mT φ) H ξ) 0 := by
    have : HasFDerivAt (mT φ) (fderiv ℝ (mT φ) H) (H + (0:ℝ) • ξ) := by
      rw [h0]; exact ((hM.sT hH).differentiableAt (by norm_num)).hasFDerivAt
    have c := this.comp_hasDerivAt (0:ℝ) (line_deriv H ξ)
    exact c
  have a2 : HasDerivAt (fun t : ℝ => (φ (H + t • ξ)).1) (fderiv ℝ φ H ξ).1 0 := (hM.dline hH ξ).fst
  have a3 : HasDerivAt (fun t : ℝ => (H + t • ξ).1) ξ.1 0 := (line_deriv H ξ).fst
  have b1 := (a1.inner ℝ a2).unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
      ((line_ev hM.op hH ξ).mono fun t ht => hM.Tv ht))
  have b2 := (a1.inner ℝ a3).unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
      ((line_ev hM.op hH ξ).mono fun t ht => hM.Tn ht))
  simp only [h0] at b1 b2
  rw [hξ, zero_add] at b2
  have := frame (hM.sym H hH).1 hT (hM.ne H hH) (hM.Tv hH) (hM.sym H hH).2.1 (hM.Tn hH) b2
  have e : ⟪fderiv ℝ (mT φ) H ξ, (φ H).1⟫ = -⟪mT φ H, (fderiv ℝ φ H ξ).1⟫ := by linarith
  rw [e] at this
  exact this

lemma deriv_R1 {θ t q c nv s nT : ℝ → ℝ} {θ' t' q' c' nv' s' nT' : ℝ}
    (hθ : HasDerivAt θ θ' 0) (ht : HasDerivAt t t' 0) (hq : HasDerivAt q q' 0)
    (hc : HasDerivAt c c' 0) (hnv : HasDerivAt nv nv' 0) (hs : HasDerivAt s s' 0)
    (hnT : HasDerivAt nT nT' 0) :
    HasDerivAt (fun e => ((θ e + t e) * t e - q e - t e * c e) * nv e - s e * ((θ e + t e) * nT e))
      (((θ' + t') * t 0 + (θ 0 + t 0) * t' - q' - (t' * c 0 + t 0 * c')) * nv 0
        + ((θ 0 + t 0) * t 0 - q 0 - t 0 * c 0) * nv'
        - (s' * ((θ 0 + t 0) * nT 0) + s 0 * ((θ' + t') * nT 0 + (θ 0 + t 0) * nT'))) 0 :=
  (((((hθ.add ht).mul ht).sub hq).sub (ht.mul hc)).mul hnv).sub (hs.mul ((hθ.add ht).mul hnT))

lemma Mir.P1 (hM : Mir S nu V φ) {H : E × ℝ} (hH : H ∈ V) (hT : mT φ H ≠ 0) :
    (fderiv ℝ φ H ((φ H).1, 0)).1 =
      (⟪mT φ H, (fderiv ℝ φ H ((φ H).1, 0)).1⟫ / ⟪mT φ H, mT φ H⟫) • mT φ H
        - (1 / ⟪H.1, H.1⟫) • H.1 := by
  set P := (fderiv ℝ φ H ((φ H).1, 0)).1 with hP
  have hv := (hM.sym H hH).1
  have hvn := (hM.sym H hH).2.1
  have hnn : ⟪H.1, H.1⟫ ≠ 0 := inner_self_ne_zero.2 (hM.ne H hH)
  have e1 : ⟪P, (φ H).1⟫ = 0 := hM.orth1 hH _
  have e2 : ⟪P, H.1⟫ = -1 := by rw [hP, hM.orth2 hH]; simp only [hv]
  have e3 : ⟪P + (1 / ⟪H.1, H.1⟫) • H.1, H.1⟫ = 0 := by
    rw [inner_add_left, inner_smul_left, e2, conj_trivial]; field_simp; ring
  have := frame hv hT (hM.ne H hH) (hM.Tv hH) hvn (hM.Tn hH) e3
  have e4 : ⟪P + (1 / ⟪H.1, H.1⟫) • H.1, (φ H).1⟫ = 0 := by
    rw [inner_add_left, inner_smul_left, e1, real_inner_comm (φ H).1 H.1, hvn]; simp
  have e5 : ⟪P + (1 / ⟪H.1, H.1⟫) • H.1, mT φ H⟫ = ⟪mT φ H, P⟫ := by
    rw [inner_add_left, inner_smul_left, real_inner_comm (mT φ H) H.1, hM.Tn hH,
      real_inner_comm (mT φ H) P]; simp
  rw [e4, e5, zero_smul, zero_add] at this
  rw [← this]; abel

set_option maxHeartbeats 1000000 in
/-- second variation, in polynomial form -/
lemma Mir.poly (h : Surf S nu) (hM : Mir S nu V φ) {H : E × ℝ} (hH : H ∈ V) (hT : mT φ H ≠ 0) :
    ∃ a r u0 u1 θ0 θ1 c0 c1 q0 q1 : ℝ, r = ⟪mT φ H, mT φ H⟫ ∧
      ∀ y ∈ S, ⟪y, H.1⟫ = H.2 → cr (nu y) H.1 ≠ 0 → ∀ s t t' θ' c' q' u θ c q2 hh : ℝ,
        s = ⟪y, (φ H).1⟫ - (φ H).2 → t = ⟪y, mT φ H⟫ → hh = (φ H).2 → θ = mth φ H → c = mc φ H →
        q2 = (mq φ H).2 → u = u0 + (s + hh) * u1 → t' = -(a * r + (s + hh) * r) * (s + hh) + u * t →
        θ' = θ0 + (s + hh) * θ1 → c' = c0 + (s + hh) * c1 → q' = q0 + (s + hh) * q1 → s ≠ 0 →
        ((θ' + t') * t + (θ + t) * t' - q' - (t' * c + t * c')) * (θ + t)
        - 2 * ((θ + t) * t - q2 - t * c) * (t - c) * (θ + t) + 2 * ((θ + t) * t - q2 - t * c) ^ 2
        - (θ' + t') * ((θ + t) * t - q2 - t * c) + s * (θ + t) ^ 2 * (a * r + (s + hh) * r)
        - (θ + t) * u * ((θ + t) * t - q2 - t * c) = 0 := by
  set v := (φ H).1 with hvd
  set T := mT φ H with hTd
  set P := fderiv ℝ φ H (v, 0) with hPd
  have hv : ⟪v, v⟫ = 1 := (hM.sym H hH).1
  have hvn : ⟪v, H.1⟫ = 0 := (hM.sym H hH).2.1
  have hTv : ⟪T, v⟫ = 0 := hM.Tv hH
  have hTn : ⟪T, H.1⟫ = 0 := hM.Tn hH
  have hTT : ⟪T, T⟫ ≠ 0 := inner_self_ne_zero.2 hT
  have hP1 : P.1 = (⟪T, P.1⟫ / ⟪T, T⟫) • T - (1 / ⟪H.1, H.1⟫) • H.1 := hM.P1 hH hT
  have d0 := hM.dT hH hT (v, 0) hTv
  have d1 := hM.dT hH hT (0, 1) (by simp)
  rw [← hTd, ← hvd, ← hPd] at d0
  rw [← hTd, ← hvd, show (fderiv ℝ φ H (0, 1)).1 = T from rfl] at d1
  set D0 := fderiv ℝ (mT φ) H (v, 0) with hD0
  set D1 := fderiv ℝ (mT φ) H (0, 1) with hD1
  refine ⟨⟪T, P.1⟫ / ⟪T, T⟫, ⟪T, T⟫, ⟪D0, T⟫ / ⟪T, T⟫, ⟪D1, T⟫ / ⟪T, T⟫,
    fderiv ℝ (mth φ) H (v, 0), fderiv ℝ (mth φ) H (0, 1), fderiv ℝ (mc φ) H (v, 0),
    fderiv ℝ (mc φ) H (0, 1), fderiv ℝ (fun H => (mq φ H).2) H (v, 0),
    fderiv ℝ (fun H => (mq φ H).2) H (0, 1), rfl, ?_⟩
  intro y hy hyH hyn s t t' θ' c' q' u θ c q2 hh es et ehh eθ ec eq2 eu et' eθ' ec' eq' hs
  have hσ : ⟪y, v⟫ = s + hh := by rw [es, ehh]; ring
  have r1 := hM.R1 h hH hT hy hyH
  have r2 := hM.R2 h hH hy hyH
  simp only [← hTd, ← hvd, ← hPd] at r1 r2
  have eyP : ⟪y, P.1⟫ = -(H.2 / ⟪H.1, H.1⟫) + ⟪T, P.1⟫ / ⟪T, T⟫ * t := by
    conv_lhs => rw [hP1]
    rw [inner_sub_right, inner_smul_right, inner_smul_right, hyH, et]; ring
  have haT : ⟪T, P.1⟫ / ⟪T, T⟫ * ⟪T, T⟫ = ⟪T, P.1⟫ := div_mul_cancel₀ _ hTT
  -- derivative of the identity `R1` along the pencil of planes through `y`
  set σ := s + hh with hσd
  have h0 : H + (0:ℝ) • (v, σ) = H := by simp
  have g1 := lineD ((hM.sth hH hT).differentiableAt (by norm_num)) v σ
  have g2 := lineD ((hM.sT hH).differentiableAt (by norm_num)) v σ
  have g3 := lineD ((hM.sc hH).differentiableAt (by norm_num)) v σ
  have g4 := lineD (f := fun H => (mq φ H).2) ((hM.sq hH).snd.differentiableAt (by norm_num)) v σ
  have g5 := lineD ((hM.smooth H hH).differentiableAt (by norm_num)) v σ
  have g5a : HasDerivAt (fun e : ℝ => (φ (H + e • (v, σ))).1) (P.1 + σ • T) 0 := g5.fst
  have g5b : HasDerivAt (fun e : ℝ => (φ (H + e • (v, σ))).2) (P.2 + σ * mc φ H) 0 := g5.snd
  rw [← hD0, ← hD1] at g2
  have k2 : HasDerivAt (fun e : ℝ => ⟪y, mT φ (H + e • (v, σ))⟫) ⟪y, D0 + σ • D1⟫ 0 := by
    simpa using (hasDerivAt_const (0:ℝ) y).inner ℝ g2
  have k3 : HasDerivAt (fun e : ℝ => ⟪nu y, mT φ (H + e • (v, σ))⟫) ⟪nu y, D0 + σ • D1⟫ 0 := by
    simpa using (hasDerivAt_const (0:ℝ) (nu y)).inner ℝ g2
  have k4 : HasDerivAt (fun e : ℝ => ⟪nu y, (φ (H + e • (v, σ))).1⟫) ⟪nu y, P.1 + σ • T⟫ 0 := by
    simpa using (hasDerivAt_const (0:ℝ) (nu y)).inner ℝ g5a
  have k5 : HasDerivAt (fun e : ℝ => ⟪y, (φ (H + e • (v, σ))).1⟫ - (φ (H + e • (v, σ))).2)
      (⟪y, P.1 + σ • T⟫ - (P.2 + σ * mc φ H)) 0 := by
    refine (((hasDerivAt_const (0:ℝ) y).inner ℝ g5a).sub g5b).congr_deriv ?_
    simp
  have big := deriv_R1 g1 k2 g4 g3 k4 k5 k3
  have hTev : ∀ᶠ e : ℝ in 𝓝 0, mT φ (H + e • (v, σ)) ≠ 0 :=
    g2.continuousAt.eventually_ne (by rw [h0]; exact hT)
  have big0 := big.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
    (((line_ev hM.op hH (v, σ)).and hTev).mono fun e he => hM.R1 h he.1 he.2 hy (by
      simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, inner_add_right,
        inner_smul_right, hyH, smul_eq_mul, hσ])))
  simp only [h0] at big0
  rw [← hTd, ← hvd, ← eθ, ← ec, ← eq2, ← et, ← ehh, hσ] at big0
  rw [← eθ, ← ec, ← eq2, ← et, ← ehh, hσ] at r1
  rw [← ec, ← et, ← ehh, hσ, eyP] at r2
  have eD : ∀ x : E, ⟪x, D0 + σ • D1⟫ =
      -(⟪T, P.1⟫ / ⟪T, T⟫ * ⟪T, T⟫ + σ * ⟪T, T⟫) * ⟪x, v⟫ + u * ⟪x, T⟫ := by
    intro x
    rw [d0, d1, haT, eu]
    simp only [inner_add_right, inner_smul_right]; ring
  have eD' : ⟪y, D0 + σ • D1⟫ = t' := by rw [eD y, hσ, et', ← et]
  rw [eD', eD (nu y)] at big0
  simp only [inner_add_right, inner_smul_right, smul_eq_mul, ← et, eyP] at big0
  refine alg_poly (Nv := ⟪nu y, v⟫) (NT := ⟪nu y, T⟫) (NP := ⟪nu y, P.1⟫)
    (e0 := -(H.2 / ⟪H.1, H.1⟫)) (P2 := P.2) ?_ ?_ ?_
    (frame_ne hv hT (hM.ne H hH) hTv hvn hTn hyn) hs
  · linear_combination r1
  · linear_combination r2
  · rw [eθ', ec', eq', ← hσd]
    linear_combination big0
end Sol
namespace Sol
variable {S : Set E} {nu : E → E} {V : Set (E × ℝ)} {φ : E × ℝ → E × ℝ}

lemma cluster_ne {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' 0) (hf' : f' ≠ 0) {Z : Set ℝ}
    (hZ : ∀ᶠ t in 𝓝 (0:ℝ), f t ∈ Z) : Z.Infinite := by
  intro hfin
  have h1 : ∀ᶠ t in 𝓝 (0:ℝ), f t ∈ (Z \ {f 0})ᶜ :=
    hf.continuousAt.eventually ((hfin.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp))
  have h2 : ∀ᶠ t in 𝓝 (0:ℝ), f t = f 0 := by
    filter_upwards [h1, hZ] with t a b
    by_contra hne
    exact a ⟨b, hne⟩
  exact hf' (hf.unique ((hasDerivAt_const (0:ℝ) (f 0)).congr_of_eventuallyEq h2))

set_option maxHeartbeats 1000000 in
/-- even part of the polynomial relation on a clean plane -/
lemma Mir.even (h : Surf S nu) (hM : Mir S nu V φ) {H : E × ℝ} (hH : H ∈ V) (hT : mT φ H ≠ 0)
    (hcl : ∀ y ∈ S, ⟪y, H.1⟫ = H.2 → cr (nu y) H.1 ≠ 0) :
    ∃ c0 c1 c2 : ℝ, ∀ y ∈ S, ⟪y, H.1⟫ = H.2 → ⟪y, (φ H).1⟫ - (φ H).2 ≠ 0 →
      ⟪mT φ H, mT φ H⟫ * (mth φ H * mc φ H - (mq φ H).2) * (⟪y, (φ H).1⟫ - (φ H).2) ^ 2
        + (c0 + c1 * ⟪y, mT φ H⟫ + c2 * ⟪y, mT φ H⟫ ^ 2) = 0 := by
  obtain ⟨a, r, u0, u1, θ0, θ1, c0', c1', q0, q1, hr, hpoly⟩ := hM.poly h hH hT
  set θ := mth φ H with hθ
  set c := mc φ H with hc
  set q2 := (mq φ H).2 with hq2
  set hh := (φ H).2 with hhh
  set g := θ * c - q2 with hg
  set U := u0 + hh * u1 with hU
  set τ := -(a * r + hh * r) * hh with hτ
  set Θ := θ0 + hh * θ1 with hΘ
  set G0 := 2 * g - Θ - τ - θ * U with hG0
  set B1 := 2 * τ + (θ - c) * U + Θ - (c0' + hh * c1') with hB1
  set B0 := (θ - c) * τ - (q0 + hh * q1) with hB0
  refine ⟨B0 * θ - G0 * q2, B1 * θ + B0 + G0 * (θ - c) + 2 * U * q2,
    2 * U * θ + B1 + G0 - 2 * U * (θ - c), ?_⟩
  intro y hy hyH hs
  have hv := (hM.sym H hH).1
  have hvn := (hM.sym H hH).2.1
  have p1 := hpoly y hy hyH (hcl y hy hyH) _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl hs
  have hy' := hM.full h hH hy hyH
  have hyH' : ⟪rf (φ H) y, H.1⟫ = H.2 := by rw [rf_inner, hvn, hyH]; ring
  have hs' := rf_height hv y
  have ht' : ⟪rf (φ H) y, mT φ H⟫ = ⟪y, mT φ H⟫ := by
    rw [rf_inner, real_inner_comm (mT φ H) (φ H).1, hM.Tv hH]; ring
  have p2 := hpoly _ hy' hyH' (hcl _ hy' hyH') _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl (by rw [hs']; exact neg_ne_zero.2 hs)
  rw [hs', ht'] at p2
  rw [← hr]
  simp only [hB0, hB1, hG0, hΘ, hτ, hU, hg]
  linear_combination (1 / 2) * p1 + (1 / 2) * p2

set_option maxHeartbeats 1000000 in
/-- the obstruction to conic sections vanishes on clean planes -/
lemma Mir.gzero (h : Surf S nu) (hM : Mir S nu V φ) {H : E × ℝ} (hH : H ∈ V) (hT : mT φ H ≠ 0)
    (hcl : ∀ y ∈ S, ⟪y, H.1⟫ = H.2 → cr (nu y) H.1 ≠ 0) (hne : ∃ y ∈ S, ⟪y, H.1⟫ = H.2) :
    mth φ H * mc φ H - (mq φ H).2 = 0 := by
  by_contra hg
  obtain ⟨c0, c1, c2, hev⟩ := hM.even h hH hT hcl
  have hv := (hM.sym H hH).1
  have hvn := (hM.sym H hH).2.1
  have hTv := hM.Tv hH
  have hTn := hM.Tn hH
  have hR := fun y (hy : y ∈ S) (hyH : ⟪y, H.1⟫ = H.2) => hM.R1 h hH hT hy hyH
  set v := (φ H).1 with hvd
  set hh := (φ H).2 with hhh
  set T := mT φ H with hTd
  set θ := mth φ H with hθ
  set c := mc φ H with hc
  set q2 := (mq φ H).2 with hq2
  set g := θ * c - q2 with hgd
  have hTT : ⟪T, T⟫ ≠ 0 := inner_self_ne_zero.2 hT
  -- arcs
  have harc : ∀ y ∈ S, ⟪y, H.1⟫ = H.2 → ∃ (γ : ℝ → E) (δ ε : ℝ), HasDerivAt γ (δ • v + ε • T) 0 ∧
      γ 0 = y ∧ (δ ≠ 0 ∨ ε ≠ 0) ∧ δ * ⟪nu y, v⟫ + ε * ⟪nu y, T⟫ = 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), γ t ∈ S ∧ ⟪γ t, H.1⟫ = H.2 := by
    intro y hy hyH
    obtain ⟨γ, d, h1, h2, h3, h4, h5, h6⟩ := h.arc hy hyH (hcl y hy hyH)
    have hd := frame hv hT (hM.ne H hH) hTv hvn hTn h5
    refine ⟨γ, ⟪d, v⟫, ⟪d, T⟫ / ⟪T, T⟫, hd ▸ h1, h2, ?_, ?_, h6.mono fun t ht => ⟨ht.1, ht.2.1⟩⟩
    · by_contra hcon
      push Not at hcon
      rw [hcon.1, hcon.2, zero_smul, zero_smul, add_zero] at hd
      exact h3 hd
    · rw [hd] at h4
      simpa only [inner_add_right, inner_smul_right] using h4
  have hdv : ∀ {γ : ℝ → E} {δ ε : ℝ}, HasDerivAt γ (δ • v + ε • T) 0 →
      HasDerivAt (fun t => ⟪γ t, v⟫ - hh) δ 0 := by
    intro γ δ ε hγ
    refine ((hγ.inner ℝ (hasDerivAt_const (0:ℝ) v)).sub_const hh).congr_deriv ?_
    simp only [inner_zero_right, zero_add, inner_add_left, inner_smul_left, conj_trivial, hv, hTv]; ring
  have hdT : ∀ {γ : ℝ → E} {δ ε : ℝ}, HasDerivAt γ (δ • v + ε • T) 0 →
      HasDerivAt (fun t => ⟪γ t, T⟫) (ε * ⟪T, T⟫) 0 := by
    intro γ δ ε hγ
    refine (hγ.inner ℝ (hasDerivAt_const (0:ℝ) T)).congr_deriv ?_
    simp only [inner_zero_right, zero_add, inner_add_left, inner_smul_left, conj_trivial,
      real_inner_comm T v, hTv]; ring
  by_cases hall : ∀ y ∈ S, ⟪y, H.1⟫ = H.2 → ⟪y, v⟫ - hh = 0
  · -- the section lies on the axis
    obtain ⟨y, hy, hyH⟩ := hne
    set Z : Set ℝ := {t | ∃ y ∈ S, ⟪y, H.1⟫ = H.2 ∧ ⟪y, T⟫ = t} with hZ
    have hδ : ∀ {y : E} {γ : ℝ → E} {δ ε : ℝ}, HasDerivAt γ (δ • v + ε • T) 0 →
        (∀ᶠ t in 𝓝 (0:ℝ), γ t ∈ S ∧ ⟪γ t, H.1⟫ = H.2) → δ = 0 := by
      intro y γ δ ε h1 h2
      exact (hdv h1).unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
        (h2.mono fun t ht => hall _ ht.1 ht.2))
    have hinf : Z.Infinite := by
      obtain ⟨γ, δ, ε, h1, h2, h3, h4, h5⟩ := harc y hy hyH
      have hε : ε ≠ 0 := h3.resolve_left (not_not.2 (hδ (y := y) h1 h5))
      exact cluster_ne (hdT h1) (mul_ne_zero hε hTT) (h5.mono fun t ht => ⟨_, ht.1, ht.2, rfl⟩)
    have := quad_inf (a := 1) (b := θ - c) (c := -q2) hinf (by
      rintro t ⟨y, hy, hyH, rfl⟩
      obtain ⟨γ, δ, ε, h1, h2, h3, h4, h5⟩ := harc y hy hyH
      have hδ0 := hδ (y := y) h1 h5
      have hε : ε ≠ 0 := h3.resolve_left (not_not.2 hδ0)
      rw [hδ0, zero_mul, zero_add] at h4
      have hNT := (mul_eq_zero.1 h4).resolve_left hε
      have hNv := (frame_ne hv hT (hM.ne H hH) hTv hvn hTn (hcl y hy hyH)).resolve_right
        (not_not.2 hNT)
      have r := hR y hy hyH
      rw [hall y hy hyH, zero_mul, sub_zero] at r
      have := (mul_eq_zero.1 r).resolve_right hNv
      linear_combination this)
    exact one_ne_zero this.1
  · push Not at hall
    obtain ⟨y, hy, hyH, hs⟩ := hall
    set Z : Set ℝ := {t | ∃ y ∈ S, ⟪y, H.1⟫ = H.2 ∧ ⟪y, v⟫ - hh ≠ 0 ∧ ⟪y, T⟫ = t} with hZ
    have hrel : ∀ y ∈ S, ⟪y, H.1⟫ = H.2 → ⟪y, v⟫ - hh ≠ 0 → ∃ (γ : ℝ → E) (δ ε : ℝ),
        HasDerivAt γ (δ • v + ε • T) 0 ∧ (δ ≠ 0 ∨ ε ≠ 0) ∧ δ * ⟪nu y, v⟫ + ε * ⟪nu y, T⟫ = 0 ∧
        (∀ᶠ t in 𝓝 (0:ℝ), γ t ∈ S ∧ ⟪γ t, H.1⟫ = H.2 ∧ ⟪γ t, v⟫ - hh ≠ 0) ∧
        2 * g * (⟪y, v⟫ - hh) * δ + (c1 + 2 * c2 * ⟪y, T⟫) * ε = 0 := by
      intro y hy hyH hs
      obtain ⟨γ, δ, ε, h1, h2, h3, h4, h5⟩ := harc y hy hyH
      have hs1 : ∀ᶠ t in 𝓝 (0:ℝ), ⟪γ t, v⟫ - hh ≠ 0 :=
        (hdv h1).continuousAt.eventually_ne (by simp only [h2]; exact hs)
      have h6 : ∀ᶠ t in 𝓝 (0:ℝ), γ t ∈ S ∧ ⟪γ t, H.1⟫ = H.2 ∧ ⟪γ t, v⟫ - hh ≠ 0 :=
        (h5.and hs1).mono fun t ht => ⟨ht.1.1, ht.1.2, ht.2⟩
      refine ⟨γ, δ, ε, h1, h3, h4, h6, ?_⟩
      have e1 := (((hdv h1).pow 2).const_mul (⟪T, T⟫ * g)).add
        ((((hdT h1).const_mul c1).const_add c0).add (((hdT h1).pow 2).const_mul c2))
      have e2 := e1.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
        (h6.mono fun t ht => hev _ ht.1 ht.2.1 ht.2.2))
      simp only [h2] at e2
      have e3 : ⟪T, T⟫ * (2 * g * (⟪y, v⟫ - hh) * δ + (c1 + 2 * c2 * ⟪y, T⟫) * ε) = 0 := by
        push_cast at e2
        linear_combination e2
      exact (mul_eq_zero.1 e3).resolve_left hTT
    have hinf : Z.Infinite := by
      obtain ⟨γ, δ, ε, h1, h3, h4, h5, h6⟩ := hrel y hy hyH hs
      have hε : ε ≠ 0 := by
        intro hε
        have hδ := h3.resolve_right (not_not.2 hε)
        rw [hε, mul_zero, add_zero] at h6
        have : 2 * g * (⟪y, v⟫ - hh) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hg) hs
        exact (mul_ne_zero this hδ) h6
      exact cluster_ne (hdT h1) (mul_ne_zero hε hTT)
        (h5.mono fun t ht => ⟨_, ht.1, ht.2.1, ht.2.2, rfl⟩)
    have := quad_inf (a := 2 * c2 - 2 * g) (b := c1 + 2 * c2 * θ - 2 * g * (θ - c))
      (c := c1 * θ + 2 * g * q2) hinf (by
      rintro t ⟨y, hy, hyH, hs, rfl⟩
      obtain ⟨γ, δ, ε, h1, h3, h4, h5, h6⟩ := hrel y hy hyH hs
      have r := hR y hy hyH
      set t := ⟪y, T⟫ with ht
      set s := ⟪y, v⟫ - hh with hsd
      have hN := frame_ne hv hT (hM.ne H hH) hTv hvn hTn (hcl y hy hyH)
      -- δ s (θ+t) + ε A = 0
      have k0 : δ * (s * (θ + t)) + ε * ((θ + t) * t - q2 - t * c) = 0 := by
        rcases hN with hN | hN
        · refine (mul_eq_zero.1 (?_ : _ * ⟪nu y, v⟫ = 0)).resolve_right hN
          linear_combination s * (θ + t) * h4 + ε * r
        · refine (mul_eq_zero.1 (?_ : _ * ⟪nu y, T⟫ = 0)).resolve_right hN
          linear_combination ((θ + t) * t - q2 - t * c) * h4 - δ * r
      have k1 : s * ((θ + t) * (c1 + 2 * c2 * t) - 2 * g * ((θ + t) * t - q2 - t * c)) = 0 := by
        rcases h3 with h3 | h3
        · refine (mul_eq_zero.1 (?_ : _ * δ = 0)).resolve_right h3
          linear_combination (c1 + 2 * c2 * t) * k0 - ((θ + t) * t - q2 - t * c) * h6
        · refine (mul_eq_zero.1 (?_ : _ * ε = 0)).resolve_right h3
          linear_combination s * (θ + t) * h6 - 2 * g * s * k0
      have := (mul_eq_zero.1 k1).resolve_left hs
      linear_combination this)
    obtain ⟨i1, i2, i3⟩ := this
    have : 2 * g ^ 2 = 0 := by
      rw [hgd] at i1 i2 i3 ⊢
      linear_combination -θ ^ 2 * i1 + θ * i2 - i3
    exact hg (by nlinarith)
end Sol
namespace Sol
variable {S : Set E} {nu : E → E}

lemma zero_right {f f' : ℝ → ℝ} {C ε : ℝ} (hf : ∀ t, |t| < ε → HasDerivAt f (f' t) t)
    (h0 : f 0 = 0) (hb : ∀ t, |t| < ε → |f' t| ≤ C * |f t|) : ∀ t, 0 ≤ t → t < ε → f t = 0 := by
  intro t ht htε
  have hin : ∀ x ∈ Icc 0 t, |x| < ε := fun x hx => by rw [abs_of_nonneg hx.1]; linarith [hx.2]
  have := norm_le_gronwallBound_of_norm_deriv_right_le (f := f) (f' := f') (δ := 0) (K := C) (ε := 0)
    (a := 0) (b := t) (fun x hx => (hf x (hin x hx)).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (hin x ⟨hx.1, hx.2.le⟩)).hasDerivWithinAt) (by simp [h0])
    (fun x hx => by simpa using hb x (hin x ⟨hx.1, hx.2.le⟩)) t ⟨ht, le_rfl⟩
  rw [gronwallBound_ε0_δ0] at this
  exact norm_le_zero_iff.1 this

lemma zero_of_bound {f f' : ℝ → ℝ} {C ε : ℝ} (hf : ∀ t, |t| < ε → HasDerivAt f (f' t) t)
    (h0 : f 0 = 0) (hb : ∀ t, |t| < ε → |f' t| ≤ C * |f t|) : ∀ t, |t| < ε → f t = 0 := by
  intro t ht
  rcases le_total 0 t with h | h
  · exact zero_right hf h0 hb t h (by rwa [abs_of_nonneg h] at ht)
  · have := zero_right (f := fun t => f (-t)) (f' := fun t => -f' (-t)) (C := C) (ε := ε)
      (fun s hs => by
        exact ((hf (-s) (by rwa [abs_neg])).comp s (hasDerivAt_neg s)).congr_deriv (by ring))
      (by simpa using h0) (fun s hs => by simpa using hb (-s) (by rwa [abs_neg])) (-t) (by linarith)
      (by rwa [abs_of_nonpos h] at ht)
    simpa using this

set_option maxHeartbeats 1000000 in
/-- a surface stays invariant under the flow of a tangent field: local statement -/
lemma Surf.flow (h : Surf S nu) {κ : E → E} (hκ : ContDiff ℝ 4 κ) (ht : ∀ y ∈ S, ⟪nu y, κ y⟫ = 0)
    {γ : ℝ → E} (hγ : ∀ t, HasDerivAt γ (κ (γ t)) t) (h0 : γ 0 ∈ S) :
    ∀ᶠ t in 𝓝 (0:ℝ), γ t ∈ S := by
  obtain ⟨U, F, hF, hxU, hk⟩ := h.loc _ h0
  set x₀ := γ 0 with hx₀
  set N := gr F x₀ with hN
  have hN0 : N ≠ 0 := hF.reg _ hxU
  let Ψ : E × ℝ → ℝ := fun q => F (q.1 + q.2 • N)
  have hq0 : x₀ + (0:ℝ) • N = x₀ := by simp
  have hΨ : ContDiffAt ℝ 4 Ψ (x₀, 0) := by
    refine ContDiffAt.comp (f := fun q : E × ℝ => q.1 + q.2 • N) (g := F) (x₀, (0:ℝ)) ?_ ?_
    · simp only [hq0]; exact hF.smooth _ hxU
    · exact contDiffAt_fst.add (contDiffAt_snd.smul contDiffAt_const)
  have hinj : ∀ η : ℝ, fderiv ℝ Ψ (x₀, 0) (0, η) = 0 → η = 0 := by
    intro η hη
    have c0 : HasDerivAt (fun s : ℝ => s * η) η 0 := by simpa using (hasDerivAt_id (0:ℝ)).mul_const η
    have c1 : HasDerivAt (fun s : ℝ => ((x₀, s * η) : E × ℝ)) ((0 : E), η) 0 :=
      (hasDerivAt_const _ _).prodMk c0
    have hx : HasFDerivAt Ψ (fderiv ℝ Ψ (x₀, 0)) (x₀, (0:ℝ) * η) := by
      rw [zero_mul]; exact (hΨ.differentiableAt (by norm_num)).hasFDerivAt
    have c2 := hx.comp_hasDerivAt (0:ℝ) c1
    have c3 : HasDerivAt (fun s : ℝ => x₀ + (s * η) • N) (η • N) 0 :=
      (c0.smul_const N).const_add x₀
    have hFd : HasFDerivAt F (fderiv ℝ F x₀) (x₀ + ((0:ℝ) * η) • N) := by
      rw [zero_mul, hq0]; exact ((hF.smooth _ hxU).differentiableAt (by norm_num)).hasFDerivAt
    have c4 := (hFd.comp_hasDerivAt (0:ℝ) c3).unique c2
    rw [hη, ← inner_gr, inner_smul_right] at c4
    exact (mul_eq_zero.1 c4).resolve_right (inner_self_ne_zero.2 hN0)
  obtain ⟨τ, a1, a2, a3, a4⟩ := ift (by simp) Ψ x₀ (0:ℝ) hΨ hinj
  have hΨ0 : Ψ (x₀, 0) = 0 := by simp only [Ψ, hq0]; exact (hF.zero _ hxU).1 h0
  rw [hΨ0] at a3 a4
  have hU : ∀ᶠ z in 𝓝 x₀, z ∈ U := hF.op.eventually_mem hxU
  -- `τ` is a defining function of the surface near `x₀`
  have hι : Tendsto (fun z : E => ((z, (0:ℝ)) : E × ℝ)) (𝓝 x₀) (𝓝 (x₀, 0)) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have b1 : ∀ᶠ z in 𝓝 x₀, z ∈ S → τ z = 0 := by
    filter_upwards [hι.eventually a4, hU] with z hz hzU hzS
    refine (hz ?_).symm
    simp only [Ψ, zero_smul, add_zero]; exact (hF.zero _ hzU).1 hzS
  have b2 : ∀ᶠ z in 𝓝 x₀, τ z = 0 → z ∈ S := by
    filter_upwards [a3, hU] with z hz hzU hz0
    simp only [Ψ, hz0, zero_smul, add_zero] at hz
    exact (hF.zero _ hzU).2 hz
  let pr : E → E := fun z => z + τ z • N
  have hpr : ContinuousAt pr x₀ := continuousAt_id.add (a1.continuousAt.smul continuousAt_const)
  have hpr0 : pr x₀ = x₀ := by simp only [pr, a2, zero_smul, add_zero]
  have hpr' : Tendsto pr (𝓝 x₀) (𝓝 x₀) := by have := hpr.tendsto; rwa [hpr0] at this
  have b3 : ∀ᶠ z in 𝓝 x₀, pr z ∈ S := by
    filter_upwards [a3, hpr'.eventually hU] with z hz hzU
    exact (hF.zero _ hzU).2 hz
  let G : E → ℝ := fun z => fderiv ℝ τ z (κ z)
  have hG : ContDiffAt ℝ 1 G x₀ :=
    ((a1.fderiv_right (m := 3) (by norm_num)).clm_apply (hκ.contDiffAt.of_le (by norm_num))).of_le
      (by norm_num)
  obtain ⟨C, W, hW, hLip⟩ := hG.exists_lipschitzOnWith
  have b4 : ∀ᶠ z in 𝓝 x₀, z ∈ S → G z = 0 := by
    have e1 : ∀ᶠ z in 𝓝 x₀, DifferentiableAt ℝ τ z :=
      (a1.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
    filter_upwards [e1, eventually_eventually_nhds.2 b1] with z hz hz1 hzS
    obtain ⟨β, h1, h2, h3⟩ := h.curve hzS (ht z hzS)
    have h4 : HasFDerivAt τ (fderiv ℝ τ z) (β 0) := by rw [h2]; exact hz.hasFDerivAt
    have h5 := h4.comp_hasDerivAt (0:ℝ) h1
    have h6 : ∀ᶠ s in 𝓝 (0:ℝ), (τ ∘ β) s = 0 := by
      have : Tendsto β (𝓝 0) (𝓝 z) := by have := h1.continuousAt.tendsto; rwa [h2] at this
      filter_upwards [this.eventually hz1, h3] with s hs hs' using hs hs'
    exact h5.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq h6)
  have b5 : ∀ᶠ z in 𝓝 x₀, |G z| ≤ (C * ‖N‖) * |τ z| := by
    filter_upwards [hW, hpr'.eventually hW, b3, hpr'.eventually b4] with z z1 z2 z3 z4
    have := hLip.dist_le_mul z z1 (pr z) z2
    rw [z4 z3, Real.dist_eq, sub_zero, dist_eq_norm] at this
    have e : z - pr z = -(τ z • N) := by simp only [pr]; abel
    rw [e, norm_neg, norm_smul, Real.norm_eq_abs] at this
    linarith
  have b6 : ∀ᶠ z in 𝓝 x₀, DifferentiableAt ℝ τ z :=
    (a1.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have hγc : Tendsto γ (𝓝 0) (𝓝 x₀) := (hγ 0).continuousAt
  obtain ⟨ε, hε, hall⟩ := Metric.eventually_nhds_iff.1 (hγc.eventually (b2.and (b5.and b6)))
  have key := zero_of_bound (f := fun t => τ (γ t)) (f' := fun t => G (γ t)) (C := C * ‖N‖) (ε := ε)
    (fun t ht => ((hall (by simpa using ht)).2.2).hasFDerivAt.comp_hasDerivAt t (hγ t))
    a2 (fun t ht => (hall (by simpa using ht)).2.1)
  refine Metric.eventually_nhds_iff.2 ⟨ε, hε, fun t ht => (hall ht).1 (key t (by simpa using ht))⟩

set_option maxHeartbeats 1000000 in
/-- a closed surface with a tangent rotation field is a surface of revolution -/
lemma revolution (h : Surf S nu) {l a : E} (hl : l ≠ 0) (ht : ∀ y ∈ S, ⟪nu y, cr l (y - a)⟫ = 0) :
    ∀ x y : E, ⟪x - a, l⟫ = ⟪y - a, l⟫ → ‖x - a‖ = ‖y - a‖ → x ∈ S → y ∈ S := by
  intro x y h1 h2 hx
  have hll : 0 < ⟪l, l⟫ := real_inner_self_pos.2 hl
  set L := √⟪l, l⟫ with hL
  have hL2 : L ^ 2 = ⟪l, l⟫ := Real.sq_sqrt hll.le
  have hL0 : L ≠ 0 := (Real.sqrt_pos.2 hll).ne'
  set k := ⟪x - a, l⟫ / ⟪l, l⟫ with hk
  set u := (x - a) - k • l with hu
  set w := (y - a) - k • l with hw
  have hul : ⟪u, l⟫ = 0 := by
    rw [hu, inner_sub_left, inner_smul_left, hk, conj_trivial, div_mul_cancel₀ _ hll.ne']; ring
  have hwl : ⟪w, l⟫ = 0 := by
    rw [hw, inner_sub_left, inner_smul_left, hk, h1, conj_trivial, div_mul_cancel₀ _ hll.ne']; ring
  have hn : ⟪x - a, x - a⟫ = ⟪y - a, y - a⟫ := by
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, h2]
  have huw : ⟪u, u⟫ = ⟪w, w⟫ := by
    have e1 : ⟪u, u⟫ = ⟪x - a, x - a⟫ - 2 * k * ⟪x - a, l⟫ + k ^ 2 * ⟪l, l⟫ := by
      simp only [hu, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial,
        real_inner_comm l]; ring
    have e2 : ⟪w, w⟫ = ⟪y - a, y - a⟫ - 2 * k * ⟪y - a, l⟫ + k ^ 2 * ⟪l, l⟫ := by
      simp only [hw, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial,
        real_inner_comm l]; ring
    rw [e1, e2, hn, h1]
  let γ : ℝ → E := fun t => a + k • l + Real.cos (L * t) • u + (Real.sin (L * t) / L) • cr l u
  have hcrl : ∀ t, cr l (γ t - a) = Real.cos (L * t) • cr l u - (Real.sin (L * t) * L) • u := by
    intro t
    have e0 := hul
    rw [inner3] at e0 hL2
    have e3 : Real.sin (L * t) * L = Real.sin (L * t) / L * L ^ 2 := by field_simp
    rw [e3, hL2]
    apply ext3 <;> simp only [γ, cr0, cr1, cr2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul]
    · linear_combination (Real.sin (L * t) / L * l 0) * e0
    · linear_combination (Real.sin (L * t) / L * l 1) * e0
    · linear_combination (Real.sin (L * t) / L * l 2) * e0
  have hγ : ∀ t, HasDerivAt γ (cr l (γ t - a)) t := by
    intro t
    have i1 : HasDerivAt (fun t : ℝ => L * t) L t := by simpa using (hasDerivAt_id t).const_mul L
    have i2 := (i1.cos.smul_const u).const_add (a + k • l)
    have i3 := (i1.sin.div_const L).smul_const (cr l u)
    refine (i2.add i3).congr_deriv ?_
    rw [hcrl t, mul_div_assoc, div_self hL0, mul_one, neg_mul, neg_smul]; abel
  have hκ : ContDiff ℝ 4 (fun y : E => cr l (y - a)) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i <;> simp [cr] <;> fun_prop
  have hop : IsOpen {t | γ t ∈ S} := by
    rw [isOpen_iff_mem_nhds]
    intro t ht'
    have := h.flow hκ ht (γ := fun s => γ (t + s)) (fun s => (hγ (t + s)).comp_const_add t s) (by simpa using ht')
    have h3 : Tendsto (fun s => s - t) (𝓝 t) (𝓝 0) := by
      have : ContinuousAt (fun s : ℝ => s - t) t := by fun_prop
      simpa using this.tendsto
    filter_upwards [h3.eventually this] with s hs
    simpa using hs
  have hcl : IsClosed {t | γ t ∈ S} := by
    have hc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
    exact h.closed.preimage hc
  have h00 : γ 0 = x := by simp [γ, hu]
  have huniv : {t | γ t ∈ S} = univ :=
    IsClopen.eq_univ ⟨hcl, hop⟩ ⟨0, by show γ 0 ∈ S; rw [h00]; exact hx⟩
  by_cases hu0 : u = 0
  · have hw0 : w = 0 := by
      rw [hu0, inner_zero_left] at huw; exact inner_self_eq_zero.1 huw.symm
    have : y = x := by
      have e1 : y - a = k • l := by rw [← sub_eq_zero]; exact hw0
      have e2 : x - a = k • l := by rw [← sub_eq_zero]; exact hu0
      exact sub_left_injective (e1.trans e2.symm)
    rw [this]; exact hx
  have huu : ⟪u, u⟫ ≠ 0 := inner_self_ne_zero.2 hu0
  set m := cr l u with hm
  have hmm : ⟪m, m⟫ = L ^ 2 * ⟪u, u⟫ := by
    rw [hm, cr_sq, hL2, real_inner_comm u l, hul]; ring
  have hm0 : m ≠ 0 := by
    rw [← inner_self_ne_zero (𝕜 := ℝ), hmm]; exact mul_ne_zero (pow_ne_zero 2 hL0) huu
  have hum : ⟪u, m⟫ = 0 := cr_perp_right l u
  have hlm : ⟪l, m⟫ = 0 := cr_perp_left l u
  have hwe : w = (⟪w, u⟫ / ⟪u, u⟫) • u + (⟪w, m⟫ / ⟪m, m⟫) • m := by
    rw [← sub_eq_zero]
    have hmm' : ⟪m, m⟫ ≠ 0 := inner_self_ne_zero.2 hm0
    refine orth3 hu0 hm0 hl hum (by rw [real_inner_comm]; exact hul) hlm ?_ ?_ ?_
    · simp only [inner_sub_left, inner_add_left, inner_smul_left, conj_trivial, real_inner_comm u m, hum]
      field_simp; ring
    · simp only [inner_sub_left, inner_add_left, inner_smul_left, conj_trivial, hum]
      field_simp; ring
    · simp only [inner_sub_left, inner_add_left, inner_smul_left, conj_trivial, hul,
        real_inner_comm l m, hlm, hwl]; ring
  set cc := ⟪w, u⟫ / ⟪u, u⟫ with hcc
  set ss := ⟪w, m⟫ / ⟪m, m⟫ with hss
  have hcs : cc ^ 2 + (ss * L) ^ 2 = 1 := by
    have : ⟪w, w⟫ = cc ^ 2 * ⟪u, u⟫ + ss ^ 2 * ⟪m, m⟫ := by
      conv_lhs => rw [hwe]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
        real_inner_comm u m, hum]; ring
    rw [← huw, hmm] at this
    have h5 : ⟪u, u⟫ * (cc ^ 2 + (ss * L) ^ 2 - 1) = 0 := by linear_combination -this
    linarith [(mul_eq_zero.1 h5).resolve_left huu]
  obtain ⟨θ, h3, h4⟩ : ∃ θ : ℝ, Real.cos θ = cc ∧ Real.sin θ = ss * L := by
    have hc1 : -1 ≤ cc := by nlinarith [sq_nonneg (ss * L)]
    have hc2 : cc ≤ 1 := by nlinarith [sq_nonneg (ss * L)]
    have hs : √(1 - cc ^ 2) = |ss * L| := by
      rw [← Real.sqrt_sq_eq_abs]; congr 1; linarith
    rcases le_total 0 (ss * L) with h | h
    · exact ⟨Real.arccos cc, Real.cos_arccos hc1 hc2, by rw [Real.sin_arccos, hs, abs_of_nonneg h]⟩
    · exact ⟨-Real.arccos cc, by rw [Real.cos_neg, Real.cos_arccos hc1 hc2],
        by rw [Real.sin_neg, Real.sin_arccos, hs, abs_of_nonpos h, neg_neg]⟩
  have hmem : γ (θ / L) ∈ S := by
    have : θ / L ∈ {t | γ t ∈ S} := by rw [huniv]; exact mem_univ _
    exact this
  have : γ (θ / L) = y := by
    simp only [γ]
    rw [mul_div_cancel₀ _ hL0, h3, h4, mul_div_assoc, div_self hL0, mul_one, add_assoc, ← hwe, hw]
    abel
  rwa [this] at hmem
end Sol
namespace Sol
variable {S : Set E} {nu : E → E} {V : Set (E × ℝ)} {φ : E × ℝ → E × ℝ}

lemma Mir.mono (hM : Mir S nu V φ) {W : Set (E × ℝ)} (hW : IsOpen W) (hWV : W ⊆ V) :
    Mir S nu W φ :=
  ⟨hW, fun H hH => hM.ne H (hWV hH), fun H hH => hM.smooth H (hWV hH), fun H hH => hM.sym H (hWV hH)⟩

set_option maxHeartbeats 1000000 in
/-- translating the plane does not turn the mirror -/
theorem Mir.vc_zero (h : Surf S nu) (hM : Mir S nu V φ) (hnd : ∀ H ∈ V, ¬ Deg S nu H (φ H))
    (hmeet : ∀ H ∈ V, ∃ y ∈ S, ⟪y, H.1⟫ = H.2) : ∀ H ∈ V, mT φ H = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨H₁, hH₁, hT₁⟩ := hcon
  have hV' : IsOpen (V ∩ mT φ ⁻¹' {0}ᶜ) :=
    ContinuousOn.isOpen_inter_preimage (fun H hH => (hM.sT hH).continuousAt.continuousWithinAt)
      hM.op isOpen_compl_singleton
  set V' := V ∩ mT φ ⁻¹' {0}ᶜ with hV'd
  have hM' : Mir S nu V' φ := hM.mono hV' inter_subset_left
  have hg : ∀ H ∈ V', mth φ H * mc φ H - (mq φ H).2 = 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨H₂, hH₂, hg₂⟩ := hcon
    have hop : IsOpen (V' ∩ (fun H => mth φ H * mc φ H - (mq φ H).2) ⁻¹' {0}ᶜ) :=
      ContinuousOn.isOpen_inter_preimage (fun H hH =>
        (((hM'.sth hH hH.2).continuousAt.mul (hM'.sc hH).continuousAt).sub
          (hM'.sq hH).snd.continuousAt).continuousWithinAt) hV' isOpen_compl_singleton
    obtain ⟨H, hH, hcl⟩ := clean_dense h hop ⟨H₂, hH₂, hg₂⟩
    exact hH.2 (hM'.gzero h hH.1 hH.1.2 hcl (hmeet H hH.1.1))
  have hH₁' : H₁ ∈ V' := ⟨hH₁, hT₁⟩
  obtain ⟨y₁, hy₁, hy₁H, hy₁n, hK₁⟩ := deg_not (hnd H₁ hH₁) (mT φ H₁, mc φ H₁)
    (fun h0 => hT₁ (congrArg Prod.fst h0)) (hM.Tv hH₁) (hM.Tn hH₁)
  obtain ⟨U, F, hF, hyU, hk⟩ := h.loc _ hy₁
  -- the nonvanishing persists
  have ev1 : ∀ᶠ q : (E × ℝ) × E in 𝓝 (H₁, y₁), q.1 ∈ V' ∧ (q.2 ∈ S → ⟪q.2, q.1.1⟫ = q.1.2 →
      cr (nu q.2) q.1.1 ≠ 0 ∧ ⟪nu q.2, K (φ q.1) (mT φ q.1, mc φ q.1) q.2⟫ ≠ 0) := by
    have c1 : ContinuousAt (fun q : (E × ℝ) × E => q.1) (H₁, y₁) := continuousAt_fst
    have c2 : ContinuousAt (fun q : (E × ℝ) × E => q.2) (H₁, y₁) := continuousAt_snd
    have d1 : ContinuousAt (fun q : (E × ℝ) × E => φ q.1) (H₁, y₁) :=
      ContinuousAt.comp (f := fun q : (E × ℝ) × E => q.1) (g := φ) (x := (H₁, y₁))
        (hM.smooth _ hH₁).continuousAt c1
    have d2 : ContinuousAt (fun q : (E × ℝ) × E => mT φ q.1) (H₁, y₁) :=
      ContinuousAt.comp (f := fun q : (E × ℝ) × E => q.1) (g := mT φ) (x := (H₁, y₁))
        (hM.sT hH₁).continuousAt c1
    have d3 : ContinuousAt (fun q : (E × ℝ) × E => mc φ q.1) (H₁, y₁) :=
      ContinuousAt.comp (f := fun q : (E × ℝ) × E => q.1) (g := mc φ) (x := (H₁, y₁))
        (hM.sc hH₁).continuousAt c1
    have d4 : ContinuousAt (fun q : (E × ℝ) × E => gr F q.2) (H₁, y₁) :=
      ContinuousAt.comp (f := fun q : (E × ℝ) × E => q.2) (g := gr F) (x := (H₁, y₁))
        (contAt_gr (hF.smooth _ hyU)).continuousAt c2
    have d5 : ContinuousAt (fun q : (E × ℝ) × E => K (φ q.1) (mT φ q.1, mc φ q.1) q.2) (H₁, y₁) :=
      ContinuousAt.comp (f := fun q : (E × ℝ) × E => (φ q.1, (mT φ q.1, mc φ q.1), q.2))
        (g := fun q : (E × ℝ) × (E × ℝ) × E => K q.1 q.2.1 q.2.2) (x := (H₁, y₁))
        K_cont.continuousAt (d1.prodMk ((d2.prodMk d3).prodMk c2))
    have d6 : ContinuousAt (fun q : (E × ℝ) × E =>
        ⟪gr F q.2, K (φ q.1) (mT φ q.1, mc φ q.1) q.2⟫) (H₁, y₁) := d4.inner (𝕜 := ℝ) d5
    obtain ⟨k₁, hk₁, hk₁'⟩ := hk _ hyU hy₁
    have d7 : ⟪gr F y₁, K (φ H₁) (mT φ H₁, mc φ H₁) y₁⟫ ≠ 0 := by
      intro h0; apply hK₁; rw [hk₁', inner_smul_left, h0, mul_zero]
    have d8 := d6.eventually_ne d7
    have d9 : Tendsto (fun q : (E × ℝ) × E => (q.1.1, q.2)) (𝓝 (H₁, y₁)) (𝓝 (H₁.1, y₁)) :=
      (continuous_fst.fst.prodMk continuous_snd).continuousAt
    filter_upwards [d8, d9.eventually (h.trans_open hy₁ hy₁n), c1.eventually (hV'.eventually_mem hH₁'),
      c2.eventually (hF.op.eventually_mem hyU)] with q e1 e2 e3 e4
    refine ⟨e3, fun hqS hqH => ⟨e2 hqS, ?_⟩⟩
    obtain ⟨k₂, hk₂, hk₂'⟩ := hk _ e4 hqS
    rw [hk₂', inner_smul_left]
    exact mul_ne_zero hk₂ e1
  -- on nearby planes the coordinate `t` is constant along the section
  have ev2 : ∀ᶠ q : (E × ℝ) × E in 𝓝 (H₁, y₁), q.2 ∈ S → ⟪q.2, q.1.1⟫ = q.1.2 →
      mth φ q.1 + ⟪q.2, mT φ q.1⟫ = 0 := by
    filter_upwards [ev1] with q ⟨hqV, hq⟩ hqS hqH
    obtain ⟨-, hqK⟩ := hq hqS hqH
    have r := hM'.R1 h hqV hqV.2 hqS hqH
    have g0 := hg _ hqV
    simp only [K, inner_sub_right, inner_smul_right] at hqK
    have z : (mth φ q.1 + ⟪q.2, mT φ q.1⟫) *
        ((⟪q.2, mT φ q.1⟫ - mc φ q.1) * ⟪nu q.2, (φ q.1).1⟫
          - (⟪q.2, (φ q.1).1⟫ - (φ q.1).2) * ⟪nu q.2, mT φ q.1⟫) = 0 := by
      linear_combination r - ⟪nu q.2, (φ q.1).1⟫ * g0
    exact (mul_eq_zero.1 z).resolve_right hqK
  have ev3 : ∀ᶠ q : (E × ℝ) × E in 𝓝 (H₁, y₁), q.2 ∈ S → ⟪q.2, q.1.1⟫ = q.1.2 →
      ⟪nu q.2, (φ q.1).1⟫ = 0 := by
    filter_upwards [ev1, eventually_eventually_nhds.2 ev2] with q ⟨hqV, hq⟩ hq2 hqS hqH
    obtain ⟨hqn, -⟩ := hq hqS hqH
    obtain ⟨γ, d, h1, h2, h3, h4, h5, h6⟩ := h.arc hqS hqH hqn
    have t1 : Tendsto (fun t => (q.1, γ t)) (𝓝 (0:ℝ)) (𝓝 q) := by
      have := (continuousAt_const (y := q.1)).prodMk h1.continuousAt
      have h' : (q.1, γ 0) = q := by rw [h2]
      rw [ContinuousAt, h'] at this; exact this
    have t2 : ∀ᶠ t in 𝓝 (0:ℝ), ⟪γ t, mT φ q.1⟫ = -mth φ q.1 := by
      filter_upwards [t1.eventually hq2, h6] with t s1 s2
      linarith [s1 s2.1 s2.2.1]
    have t3 := (h1.inner ℝ (hasDerivAt_const (0:ℝ) (mT φ q.1))).unique
      ((hasDerivAt_const (0:ℝ) (-mth φ q.1)).congr_of_eventuallyEq t2)
    simp only [inner_zero_right, zero_add] at t3
    have hd := frame (hM'.sym _ hqV).1 hqV.2 (hM'.ne _ hqV) (hM'.Tv hqV) (hM'.sym _ hqV).2.1
      (hM'.Tn hqV) h5
    rw [t3, zero_div, zero_smul, add_zero] at hd
    rw [hd, inner_smul_right] at h4
    refine (mul_eq_zero.1 h4).resolve_left fun h0 => h3 ?_
    rw [hd, h0, zero_smul]
  -- rotate the plane about the line through `y₁` parallel to the axis
  set v := (φ H₁).1 with hv
  have hvv : ⟪v, v⟫ = 1 := (hM.sym _ hH₁).1
  set σ := ⟪y₁, v⟫ with hσ
  have h0 : H₁ + (0:ℝ) • (v, σ) = H₁ := by simp
  have s1 : Tendsto (fun e : ℝ => (H₁ + e • (v, σ), y₁)) (𝓝 0) (𝓝 (H₁, y₁)) := by
    have := (line_deriv H₁ (v, σ)).continuousAt.prodMk (continuousAt_const (y := y₁))
    rw [ContinuousAt, h0] at this; exact this
  have s2 : HasDerivAt (fun e : ℝ => (φ (H₁ + e • (v, σ))).1) (fderiv ℝ φ H₁ (v, σ)).1 0 :=
    (hM.dline hH₁ (v, σ)).fst
  have s3 := ((hasDerivAt_const (0:ℝ) (nu y₁)).inner ℝ s2).unique
    ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
      ((s1.eventually ev3).mono fun e he => he hy₁ (by
        simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, inner_add_right,
          inner_smul_right, hy₁H, smul_eq_mul, hσ])))
  have s4 : ⟪nu y₁, v⟫ = 0 := ev3.self_of_nhds hy₁ hy₁H
  have s5 := hM.R2 h hH₁ hy₁ hy₁H
  simp only [K, inner_sub_right, inner_smul_right] at hK₁
  rw [split_d] at s3
  simp only [inner_zero_left, add_zero, Prod.fst_add, Prod.smul_fst, inner_add_right,
    inner_smul_right] at s3
  simp only [← hv, s4, mul_zero, zero_sub, neg_ne_zero] at s5 hK₁
  have e1 : ⟪y₁, v⟫ - (φ H₁).2 ≠ 0 := left_ne_zero_of_mul hK₁
  have e2 : ⟪nu y₁, mT φ H₁⟫ ≠ 0 := right_ne_zero_of_mul hK₁
  have e3 := (mul_eq_zero.1 (neg_eq_zero.1 s5)).resolve_left e1
  have e4 : ⟪nu y₁, (fderiv ℝ φ H₁ (v, 0)).1⟫ + σ * ⟪nu y₁, mT φ H₁⟫ = 0 := s3
  have e5 : (⟪y₁, v⟫ - (φ H₁).2) * ⟪nu y₁, mT φ H₁⟫ = 0 := by
    linear_combination (1 / 2) * e4 - (1 / 2) * e3
  exact hK₁ e5
end Sol
namespace Sol
variable {S : Set E} {nu : E → E} {V : Set (E × ℝ)} {φ : E × ℝ → E × ℝ}

/-- the transversal part of the section is tangent to the level curves of a nonconstant quadratic
polynomial with gradient `M y + b` -/
def Conic (S : Set E) (nu : E → E) (H : E × ℝ) : Prop :=
  ∃ (M : E →L[ℝ] E) (b : E), (∀ x y, ⟪M x, y⟫ = ⟪x, M y⟫) ∧
    (∃ x e : E, ⟪x, H.1⟫ = H.2 ∧ ⟪e, H.1⟫ = 0 ∧ ⟪M x + b, e⟫ ≠ 0) ∧
    ∀ y ∈ S, ⟪y, H.1⟫ = H.2 → cr (nu y) H.1 ≠ 0 → ∀ e, ⟪nu y, e⟫ = 0 → ⟪e, H.1⟫ = 0 →
      ⟪M y + b, e⟫ = 0

set_option maxHeartbeats 1000000 in
lemma conic_mk {H : E × ℝ} (hn : H.1 ≠ 0) {v w : E} (hv : ⟪v, v⟫ = 1) (hw : w ≠ 0)
    (hwv : ⟪w, v⟫ = 0) (hvn : ⟪v, H.1⟫ = 0) (hwn : ⟪w, H.1⟫ = 0) {hh θ B C : ℝ}
    (hne : θ ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0)
    (hyp : ∀ y ∈ S, ⟪y, H.1⟫ = H.2 → cr (nu y) H.1 ≠ 0 →
      (B * ⟪y, w⟫ - C) * ⟪nu y, v⟫ - (⟪y, v⟫ - hh) * (θ * ⟪nu y, w⟫) = 0) : Conic S nu H := by
  have hvw : ⟪v, w⟫ = 0 := by rw [real_inner_comm]; exact hwv
  have hww : ⟪w, w⟫ ≠ 0 := inner_self_ne_zero.2 hw
  have hnn : ⟪H.1, H.1⟫ ≠ 0 := inner_self_ne_zero.2 hn
  set r := ⟪w, w⟫ with hr
  let M : E →L[ℝ] E := (innerSL ℝ v).smulRight ((θ * r) • v) + (innerSL ℝ w).smulRight (B • w)
  have hMx : ∀ x, M x = (⟪v, x⟫ * (θ * r)) • v + (⟪w, x⟫ * B) • w := by
    intro x; simp [M, smul_smul]
  refine ⟨M, -(hh * (θ * r)) • v - C • w, ?_, ?_, ?_⟩
  · intro x y
    rw [hMx, hMx]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
      real_inner_comm x v, real_inner_comm x w]; ring
  · have hform : ∀ (α β : ℝ), let x := α • v + β • w + (H.2 / ⟪H.1, H.1⟫) • H.1
        ⟪x, H.1⟫ = H.2 ∧ ⟪M x + (-(hh * (θ * r)) • v - C • w), v⟫ = (α - hh) * (θ * r) ∧
        ⟪M x + (-(hh * (θ * r)) • v - C • w), w⟫ = (β * r * B - C) * r := by
      intro α β x
      have hnv : ⟪H.1, v⟫ = 0 := by rw [real_inner_comm]; exact hvn
      have hnw : ⟪H.1, w⟫ = 0 := by rw [real_inner_comm]; exact hwn
      refine ⟨?_, ?_, ?_⟩
      · simp only [x, inner_add_left, inner_smul_left, conj_trivial, hvn, hwn]; field_simp; ring
      · rw [hMx]
        simp only [x, inner_add_left, inner_add_right, inner_sub_left, inner_smul_left,
          inner_smul_right, conj_trivial, hvn, hwn, hv, hwv, hvw]; ring
      · rw [hMx]
        simp only [x, inner_add_left, inner_add_right, inner_sub_left, inner_smul_left,
          inner_smul_right, conj_trivial, hvn, hwn, hv, hwv, hvw, ← hr]; ring
    by_cases hθ : θ = 0
    · by_cases hC : C = 0
      · have hB : B ≠ 0 := by tauto
        obtain ⟨h1, -, h3⟩ := hform 0 1
        exact ⟨_, w, h1, hwn, by rw [h3, hC, one_mul, sub_zero]; exact mul_ne_zero (mul_ne_zero hww hB) hww⟩
      · obtain ⟨h1, -, h3⟩ := hform 0 0
        exact ⟨_, w, h1, hwn, by
          rw [h3, zero_mul, zero_mul, zero_sub]; exact mul_ne_zero (neg_ne_zero.2 hC) hww⟩
    · obtain ⟨h1, h2, -⟩ := hform (hh + 1) 0
      exact ⟨_, v, h1, hvn, by
        rw [h2, add_sub_cancel_left, one_mul]; exact mul_ne_zero hθ hww⟩
  · intro y hy hyH hyn e he hen
    have hN := frame_ne hv hw hn hwv hvn hwn hyn
    have h1 := hyp y hy hyH hyn
    have hf := frame hv hw hn hwv hvn hwn hen
    set α := ⟪e, v⟫ with hα
    set β := ⟪e, w⟫ / ⟪w, w⟫ with hβ
    rw [hf, inner_add_right, inner_smul_right, inner_smul_right] at he
    have k0 : (B * ⟪y, w⟫ - C) * β + (⟪y, v⟫ - hh) * θ * α = 0 := by
      rcases hN with hN | hN
      · refine (mul_eq_zero.1 (?_ : _ * ⟪nu y, v⟫ = 0)).resolve_right hN
        linear_combination β * h1 + (⟪y, v⟫ - hh) * θ * he
      · refine (mul_eq_zero.1 (?_ : _ * ⟪nu y, w⟫ = 0)).resolve_right hN
        linear_combination (B * ⟪y, w⟫ - C) * he - α * h1
    rw [hf, hMx]
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_smul_left,
      inner_smul_right, conj_trivial, hv, hwv, hvw, ← hr, real_inner_comm y v, real_inner_comm y w]
    linear_combination r * k0

lemma conic_of_deg {H p : E × ℝ} (hn : H.1 ≠ 0) (h1 : ⟪p.1, p.1⟫ = 1) (h2 : ⟪p.1, H.1⟫ = 0)
    (hd : Deg S nu H p) : Conic S nu H := by
  obtain ⟨k, k1, k2, k3, k4⟩ := hd
  by_cases hk : k.1 = 0
  · have hk2 : k.2 ≠ 0 := by
      intro h0; rw [hk, h0] at k1; simp at k1
    have hc : cr p.1 H.1 ≠ 0 := by
      rw [← inner_self_ne_zero (𝕜 := ℝ), cr_sq, h1, h2]
      have : ⟪H.1, H.1⟫ ≠ 0 := inner_self_ne_zero.2 hn
      simpa using hn
    refine conic_mk hn h1 hc (by rw [real_inner_comm]; exact cr_perp_left _ _) h2
      (by rw [real_inner_comm]; exact cr_perp_right _ _) (hh := 0) (θ := 0) (B := 0) (C := k.2)
      (Or.inr (Or.inr hk2)) ?_
    intro y hy hyH hyn
    have := k4 y hy hyH hyn
    simp only [K, hk, inner_zero_right, smul_zero, sub_zero, inner_smul_right] at this
    linear_combination this
  · refine conic_mk hn h1 hk k2 h2 k3 (hh := p.2) (θ := 1) (B := 1) (C := k.2)
      (Or.inl one_ne_zero) ?_
    intro y hy hyH hyn
    have := k4 y hy hyH hyn
    simp only [K, inner_sub_right, inner_smul_right] at this
    linear_combination this

set_option maxHeartbeats 1000000 in
lemma Mir.conic (h : Surf S nu) (hM : Mir S nu V φ) {H : E × ℝ} (hH : H ∈ V) (hT : mT φ H = 0)
    (hc : mc φ H ≠ 0) : Conic S nu H := by
  have hv := (hM.sym H hH).1
  have hvn := (hM.sym H hH).2.1
  have hn := hM.ne H hH
  set v := (φ H).1 with hvd
  set w := cr v H.1 with hwd
  have hw : w ≠ 0 := by
    rw [← inner_self_ne_zero (𝕜 := ℝ), hwd, cr_sq, hv, hvn]; simpa using hn
  have hwv : ⟪w, v⟫ = 0 := by rw [real_inner_comm]; exact cr_perp_left _ _
  have hwn : ⟪w, H.1⟫ = 0 := by rw [real_inner_comm]; exact cr_perp_right _ _
  have hvw : ⟪v, w⟫ = 0 := cr_perp_left _ _
  set Q := fderiv ℝ φ H (w, 0) with hQ
  have q1 : ⟪Q.1, v⟫ = 0 := hM.orth1 hH _
  have q2 : ⟪Q.1, H.1⟫ = 0 := by rw [hQ, hM.orth2 hH]; simp only [← hvd, hvw, neg_zero]
  have q3 := frame hv hw hn hwv hvn hwn q2
  rw [q1, zero_smul, zero_add] at q3
  set θ := ⟪Q.1, w⟫ / ⟪w, w⟫ with hθ
  refine conic_mk hn hv hw hwv hvn hwn (hh := (φ H).2) (θ := θ) (B := θ - mc φ H) (C := Q.2) ?_ ?_
  · by_cases h0 : θ = 0
    · right; left; rw [h0, zero_sub]; exact neg_ne_zero.2 hc
    · exact Or.inl h0
  · intro y hy hyH _
    have h1 := hM.var h hH hy hyH w
    have h2 : ⟪rf (φ H) y, w⟫ = ⟪y, w⟫ := by rw [rf_inner, ← hvd, hvw]; ring
    have h3 : fderiv ℝ φ H (w, ⟪y, w⟫) = (θ • w, Q.2 + ⟪y, w⟫ * mc φ H) := by
      rw [split_d]
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_add, Prod.smul_fst, show (fderiv ℝ φ H (0, 1)).1 = 0 from hT, smul_zero, add_zero]
        exact q3
      · rw [Prod.snd_add, Prod.smul_snd]; rfl
    rw [h2, h3] at h1
    simp only [K, inner_sub_right, inner_smul_right, ← hvd] at h1
    linear_combination h1

set_option maxHeartbeats 1000000 in
/-- if the mirror does not move under translations of the plane, the surface is rotational -/
lemma Mir.rot (h : Surf S nu) (hM : Mir S nu V φ) (hT : ∀ H ∈ V, mT φ H = 0)
    (hc : ∀ H ∈ V, mc φ H = 0) {H₀ : E × ℝ} (hH : H₀ ∈ V) :
    ∃ (l a : E) (ε : ℝ), l ≠ 0 ∧ 0 < ε ∧ ∀ y ∈ S, |⟪y, H₀.1⟫ - H₀.2| < ε → ⟪nu y, cr l (y - a)⟫ = 0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hM.op H₀ hH
  have hbox : ∀ n c, ‖n - H₀.1‖ < ε → |c - H₀.2| < ε → (n, c) ∈ V := by
    intro n c h1 h2
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def, max_lt_iff]
    exact ⟨h1, h2⟩
  have hD0 : ∀ H ∈ V, fderiv ℝ φ H (0, 1) = 0 := fun H hH => Prod.ext (hT H hH) (hc H hH)
  have hconst : ∀ n c, ‖n - H₀.1‖ < ε → |c - H₀.2| < ε → φ (n, c) = φ (n, H₀.2) := by
    intro n c h1 h2
    have hd : ∀ x ∈ Metric.ball H₀.2 ε, HasDerivWithinAt (fun c : ℝ => φ (n, c)) 0 (Metric.ball H₀.2 ε) x := by
      intro x hx
      have hx' : (n, x) ∈ V := hbox n x h1 (by rwa [Metric.mem_ball, Real.dist_eq] at hx)
      have a1 : HasDerivAt (fun c : ℝ => ((n, c) : E × ℝ)) (0, 1) x :=
        (hasDerivAt_const x n).prodMk (hasDerivAt_id x)
      have a2 := ((hM.smooth _ hx').differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt x a1
      rw [hD0 _ hx'] at a2
      exact a2.hasDerivWithinAt
    have := (convex_ball H₀.2 ε).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd
      (fun x _ => by simp) (Metric.mem_ball_self hε) (by rwa [Metric.mem_ball, Real.dist_eq] : c ∈ _)
    rw [zero_mul] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  have hv := (hM.sym H₀ hH).1
  set v := (φ H₀).1 with hvd
  set P := fderiv ℝ φ H₀ (v, 0) with hP
  have hPv : ⟪P.1, v⟫ = 0 := hM.orth1 hH _
  have hPn : ⟪P.1, H₀.1⟫ = -1 := by rw [hP, hM.orth2 hH]; simp only [← hvd, hv]
  have hP0 : P.1 ≠ 0 := by intro h0; rw [h0, inner_zero_left] at hPn; norm_num at hPn
  have hPP : ⟪P.1, P.1⟫ ≠ 0 := inner_self_ne_zero.2 hP0
  refine ⟨cr P.1 v, (φ H₀).2 • v + (P.2 / ⟪P.1, P.1⟫) • P.1, ε, ?_, hε, ?_⟩
  · rw [← inner_self_ne_zero (𝕜 := ℝ), cr_sq, hv, hPv]; simpa using hP0
  · intro y hy hyc
    set c := ⟪y, H₀.1⟫ with hcd
    have hHc : (H₀.1, c) ∈ V := hbox _ _ (by simpa using hε) hyc
    have hφc : φ (H₀.1, c) = φ H₀ := hconst H₀.1 c (by simpa using hε) hyc
    have h1 := hM.var h hHc hy rfl v
    have hPc : fderiv ℝ φ (H₀.1, c) (v, 0) = P := by
      have b1 := hM.dline hHc (v, 0)
      have b2 := hM.dline hH (v, 0)
      refine b1.unique (b2.congr_of_eventuallyEq ?_)
      have b3 : ∀ᶠ t : ℝ in 𝓝 0, ‖(H₀.1 + t • v) - H₀.1‖ < ε := by
        have : ContinuousAt (fun t : ℝ => ‖(H₀.1 + t • v) - H₀.1‖) 0 := by fun_prop
        exact this.eventually_lt continuousAt_const (by simpa using hε)
      filter_upwards [b3] with t ht
      have e1 : (H₀.1, c) + t • (v, (0:ℝ)) = (H₀.1 + t • v, c) := by ext1 <;> simp
      have e2 : H₀ + t • (v, (0:ℝ)) = (H₀.1 + t • v, H₀.2) := by ext1 <;> simp
      show φ ((H₀.1, c) + t • (v, (0:ℝ))) = φ (H₀ + t • (v, (0:ℝ)))
      rw [e1, e2]; exact hconst _ _ ht hyc
    rw [split_d, hD0 _ hHc, smul_zero, add_zero, hPc, hφc] at h1
    have e3 : K (φ H₀) P y = cr (cr P.1 v) (y - ((φ H₀).2 • v + (P.2 / ⟪P.1, P.1⟫) • P.1)) := by
      set q := y - ((φ H₀).2 • v + (P.2 / ⟪P.1, P.1⟫) • P.1) with hq
      have e4 : cr (cr P.1 v) q = ⟪P.1, q⟫ • v - ⟪v, q⟫ • P.1 := by
        apply ext3 <;> simp only [cr0, cr1, cr2, inner3, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          <;> ring
      have e5 : ⟪P.1, q⟫ = ⟪y, P.1⟫ - P.2 := by
        rw [hq, inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right, hPv,
          real_inner_comm y P.1]; field_simp; ring
      have e6 : ⟪v, q⟫ = ⟪y, v⟫ - (φ H₀).2 := by
        rw [hq, inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right, hv,
          real_inner_comm P.1 v, hPv, real_inner_comm y v]; ring
      rw [e4, e5, e6]; rfl
    rw [← e3]; exact h1
end Sol
namespace Sol

/-- a set which is not contained in a plane -/
def Sp (A : Set E) : Prop := ∀ (N : E) (c : ℝ), (∀ y ∈ A, ⟪N, y⟫ = c) → N = 0

set_option maxHeartbeats 1000000 in
lemma triple_expand (e₁ e₂ e₃ x : E) : ⟪cr e₁ e₂, e₃⟫ • x =
    ⟪x, e₁⟫ • cr e₂ e₃ + ⟪x, e₂⟫ • cr e₃ e₁ + ⟪x, e₃⟫ • cr e₁ e₂ := by
  apply ext3 <;> simp only [inner3, cr0, cr1, cr2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    <;> ring

set_option maxHeartbeats 1000000 in
lemma Sp.frame {A : Set E} (hA : Sp A) : ∃ q₀ ∈ A, ∃ q₁ ∈ A, ∃ q₂ ∈ A, ∃ q₃ ∈ A,
    ⟪cr (q₁ - q₀) (q₂ - q₀), q₃ - q₀⟫ ≠ 0 := by
  have h1 : ∃ N : E, N ≠ 0 := ⟨!₂[1, 0, 0], fun h => by
    have := congrArg (fun z : E => z 0) h; simp at this⟩
  obtain ⟨N, hN⟩ := h1
  have hne : ∃ q, q ∈ A := by
    by_contra hcon
    push Not at hcon
    exact hN (hA N 0 fun y hy => absurd hy (hcon y))
  obtain ⟨q₀, hq₀⟩ := hne
  have key : ∀ N : E, N ≠ 0 → ∃ q ∈ A, ⟪N, q - q₀⟫ ≠ 0 := by
    intro N hN
    by_contra hcon
    push Not at hcon
    refine hN (hA N ⟪N, q₀⟫ fun y hy => ?_)
    have := hcon y hy
    rw [inner_sub_right] at this; linarith
  obtain ⟨q₁, hq₁, h1⟩ := key N hN
  have he1 : q₁ - q₀ ≠ 0 := by rintro h; rw [h, inner_zero_right] at h1; exact h1 rfl
  obtain ⟨n, hn⟩ := exists_trans he1
  obtain ⟨q₂, hq₂, h2⟩ := key _ hn
  have he2 : cr (q₁ - q₀) (q₂ - q₀) ≠ 0 := by
    intro h
    obtain ⟨k, hk⟩ := par_of_cr he1 h
    rw [hk, inner_smul_right, real_inner_comm, cr_perp_left, mul_zero] at h2
    exact h2 rfl
  obtain ⟨q₃, hq₃, h3⟩ := key _ he2
  exact ⟨q₀, hq₀, q₁, hq₁, q₂, hq₂, q₃, hq₃, h3⟩

lemma la_affine {A B : Set E} (hB : Sp B) {a a' : E → E}
    (hR : ∀ y ∈ A, ∀ q ∈ B, ⟪a y + a' q, y - q⟫ = 0) :
    ∃ (M : E →L[ℝ] E) (b : E), ∀ y ∈ A, a y = M y + b := by
  obtain ⟨q₀, h0, q₁, h1, q₂, h2, q₃, h3, hD⟩ := hB.frame
  set D := ⟪cr (q₁ - q₀) (q₂ - q₀), q₃ - q₀⟫ with hDd
  have hd : ∀ q ∈ B, ∀ y ∈ A, ⟪a y, q - q₀⟫ =
      ⟪a' q - a' q₀, y⟫ + (⟪a' q₀, q₀⟫ - ⟪a' q, q⟫) := by
    intro q hq y hy
    have e1 := hR y hy q hq
    have e2 := hR y hy q₀ h0
    simp only [inner_add_left, inner_sub_right, inner_sub_left] at e1 e2 ⊢
    linarith
  let L : E → E → (E →L[ℝ] E) := fun q w => (innerSL ℝ (a' q - a' q₀)).smulRight w
  let k : E → ℝ := fun q => ⟪a' q₀, q₀⟫ - ⟪a' q, q⟫
  refine ⟨D⁻¹ • (L q₁ (cr (q₂ - q₀) (q₃ - q₀)) + L q₂ (cr (q₃ - q₀) (q₁ - q₀))
    + L q₃ (cr (q₁ - q₀) (q₂ - q₀))),
    D⁻¹ • (k q₁ • cr (q₂ - q₀) (q₃ - q₀) + k q₂ • cr (q₃ - q₀) (q₁ - q₀)
      + k q₃ • cr (q₁ - q₀) (q₂ - q₀)), fun y hy => ?_⟩
  have e := triple_expand (q₁ - q₀) (q₂ - q₀) (q₃ - q₀) (a y)
  rw [hd q₁ h1 y hy, hd q₂ h2 y hy, hd q₃ h3 y hy, ← hDd] at e
  have e' : a y = D⁻¹ • (D • a y) := by rw [smul_smul, inv_mul_cancel₀ hD, one_smul]
  rw [e', e]
  simp only [L, k, _root_.smul_apply, _root_.add_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  module

set_option maxHeartbeats 1000000 in
lemma la_adj {A B : Set E} (hA : Sp A) (hB : Sp B) {M M' : E →L[ℝ] E} {b b' : E}
    (hR : ∀ y ∈ A, ∀ q ∈ B, ⟪(M y + b) + (M' q + b'), y - q⟫ = 0) :
    M' = ContinuousLinearMap.adjoint M := by
  obtain ⟨y₀, hy₀, -⟩ := hA.frame
  obtain ⟨q₀, hq₀, -⟩ := hB.frame
  set P := M' - ContinuousLinearMap.adjoint M with hP
  have h1 : ∀ q ∈ B, P (q - q₀) = 0 := by
    intro q hq
    refine hA _ ⟪P (q - q₀), y₀⟫ fun y hy => ?_
    have e1 := hR y hy q hq
    have e2 := hR y hy q₀ hq₀
    have e3 := hR y₀ hy₀ q hq
    have e4 := hR y₀ hy₀ q₀ hq₀
    simp only [hP, _root_.sub_apply, map_sub, inner_sub_left, inner_add_left,
      inner_sub_right, ContinuousLinearMap.adjoint_inner_left] at e1 e2 e3 e4 ⊢
    have c1 := real_inner_comm (M y) q
    have c2 := real_inner_comm (M y) q₀
    have c3 := real_inner_comm (M y₀) q
    have c4 := real_inner_comm (M y₀) q₀
    linarith
  have h2 : ∀ x : E, ContinuousLinearMap.adjoint P x = 0 := by
    intro x
    refine hB _ ⟪ContinuousLinearMap.adjoint P x, q₀⟫ fun q hq => ?_
    have : ⟪ContinuousLinearMap.adjoint P x, q - q₀⟫ = 0 := by
      rw [ContinuousLinearMap.adjoint_inner_left, h1 q hq, inner_zero_right]
    rw [inner_sub_right] at this; linarith
  have h3 : P = 0 := by
    ext1 x
    refine ext_inner_right ℝ fun w => ?_
    have : ⟪P x, w⟫ = ⟪x, ContinuousLinearMap.adjoint P w⟫ := by
      rw [ContinuousLinearMap.adjoint_inner_right]
    rw [this, h2]; simp
  exact sub_eq_zero.1 h3

set_option maxHeartbeats 1000000 in
/-- three mutually compatible normal fields on non-planar sets come from one quadratic polynomial -/
lemma la_main {A B C : Set E} (hA : Sp A) (hB : Sp B) (hC : Sp C) {a₀ a₁ a₂ : E → E}
    (h01 : ∀ y ∈ A, ∀ q ∈ B, ⟪a₀ y + a₁ q, y - q⟫ = 0)
    (h02 : ∀ y ∈ A, ∀ q ∈ C, ⟪a₀ y + a₂ q, y - q⟫ = 0)
    (h12 : ∀ y ∈ B, ∀ q ∈ C, ⟪a₁ y + a₂ q, y - q⟫ = 0) :
    ∃ (M : E →L[ℝ] E) (b : E), (∀ x y, ⟪M x, y⟫ = ⟪x, M y⟫) ∧ (∀ y ∈ A, a₀ y = M y + b) ∧
      (∀ y ∈ B, a₁ y = M y + b) ∧ ∀ y ∈ C, a₂ y = M y + b := by
  have flip : ∀ {A B : Set E} {a a' : E → E}, (∀ y ∈ A, ∀ q ∈ B, ⟪a y + a' q, y - q⟫ = 0) →
      ∀ q ∈ B, ∀ y ∈ A, ⟪a' q + a y, q - y⟫ = 0 := by
    intro A B a a' h q hq y hy
    have := h y hy q hq
    rw [add_comm, ← neg_sub, inner_neg_right, this, neg_zero]
  obtain ⟨M₀, b₀, h0⟩ := la_affine hB h01
  obtain ⟨M₁, b₁, h1⟩ := la_affine hA (flip h01)
  obtain ⟨M₂, b₂, h2⟩ := la_affine hA (flip h02)
  have r01 : ∀ y ∈ A, ∀ q ∈ B, ⟪(M₀ y + b₀) + (M₁ q + b₁), y - q⟫ = 0 := by
    intro y hy q hq; rw [← h0 y hy, ← h1 q hq]; exact h01 y hy q hq
  have r02 : ∀ y ∈ A, ∀ q ∈ C, ⟪(M₀ y + b₀) + (M₂ q + b₂), y - q⟫ = 0 := by
    intro y hy q hq; rw [← h0 y hy, ← h2 q hq]; exact h02 y hy q hq
  have r12 : ∀ y ∈ B, ∀ q ∈ C, ⟪(M₁ y + b₁) + (M₂ q + b₂), y - q⟫ = 0 := by
    intro y hy q hq; rw [← h1 y hy, ← h2 q hq]; exact h12 y hy q hq
  have a1 := la_adj hA hB r01
  have a2 := la_adj hA hC r02
  have a3 := la_adj hB hC r12
  have hsym : ContinuousLinearMap.adjoint M₀ = M₀ := by
    have : M₂ = M₀ := by rw [a3, a1, ContinuousLinearMap.adjoint_adjoint]
    rw [← a2, this]
  rw [hsym] at a1 a2
  rw [a1] at h1 r01 r12
  rw [a2] at h2 r02 r12
  have hs : ∀ x y, ⟪M₀ x, y⟫ = ⟪x, M₀ y⟫ := by
    intro x y
    conv_lhs => rw [← hsym]
    rw [ContinuousLinearMap.adjoint_inner_left]
  obtain ⟨y₀, hy₀, -⟩ := hA.frame
  obtain ⟨q₀, hq₀, -⟩ := hB.frame
  obtain ⟨w₀, hw₀, -⟩ := hC.frame
  have e12 : b₁ - b₂ = 0 := by
    refine hA _ ⟪b₁ - b₂, y₀⟫ fun y hy => ?_
    have i1 := r01 y hy q₀ hq₀
    have i2 := r01 y₀ hy₀ q₀ hq₀
    have i3 := r02 y hy w₀ hw₀
    have i4 := r02 y₀ hy₀ w₀ hw₀
    simp only [inner_sub_left, inner_add_left, inner_sub_right] at i1 i2 i3 i4 ⊢
    have c1 := hs y q₀
    have c2 := hs y₀ q₀
    have c3 := hs y w₀
    have c4 := hs y₀ w₀
    have d1 := real_inner_comm (M₀ q₀) y
    have d2 := real_inner_comm (M₀ q₀) y₀
    have d3 := real_inner_comm (M₀ w₀) y
    have d4 := real_inner_comm (M₀ w₀) y₀
    linarith
  have e02 : b₀ - b₂ = 0 := by
    refine hB _ ⟪b₀ - b₂, q₀⟫ fun y hy => ?_
    have i1 := r01 y₀ hy₀ y hy
    have i2 := r01 y₀ hy₀ q₀ hq₀
    have i3 := r12 y hy w₀ hw₀
    have i4 := r12 q₀ hq₀ w₀ hw₀
    simp only [inner_sub_left, inner_add_left, inner_sub_right] at i1 i2 i3 i4 ⊢
    have c1 := hs y₀ y
    have c2 := hs y₀ q₀
    have c3 := hs y w₀
    have c4 := hs q₀ w₀
    have d1 := real_inner_comm (M₀ y) y₀
    have d2 := real_inner_comm (M₀ q₀) y₀
    have d3 := real_inner_comm (M₀ w₀) y
    have d4 := real_inner_comm (M₀ w₀) q₀
    linarith
  have f1 := sub_eq_zero.1 e12
  have f2 := sub_eq_zero.1 e02
  exact ⟨M₀, b₂, hs, fun y hy => by rw [h0 y hy, f2], fun y hy => by rw [h1 y hy, f1], h2⟩
end Sol
namespace Sol
variable {S : Set E} {nu : E → E}

set_option maxHeartbeats 1000000 in
/-- a function whose gradient is normal to the surface is locally constant on it -/
lemma Surf.loc_const (h : Surf S nu) {U : Set E} (hU : IsOpen U) {f : E → ℝ} {f' : E → E}
    (hf : ∀ y ∈ U, HasFDerivAt f (innerSL ℝ (f' y)) y)
    (hp : ∀ y ∈ S, y ∈ U → ∀ e, ⟪nu y, e⟫ = 0 → ⟪f' y, e⟫ = 0) {y₀ : E} (hy : y₀ ∈ S) (hyU : y₀ ∈ U) :
    ∀ᶠ y in 𝓝 y₀, y ∈ S → f y = f y₀ := by
  obtain ⟨n₀, hn⟩ := exists_trans (h.nu_ne hy)
  obtain ⟨m, Y, -, h1, h2, h3, h4⟩ := h.chart hy hn
  let ι : ℝ × ℝ → E × ℝ × ℝ := fun z => (n₀, z.1, z.2)
  have hι : ContDiff ℝ 4 ι := by fun_prop
  set z₀ : ℝ × ℝ := (⟪y₀, n₀⟫, ⟪y₀, m⟫) with hz₀
  have hYU : ∀ᶠ b in 𝓝 (n₀, ⟪y₀, n₀⟫, ⟪y₀, m⟫), Y b ∈ U :=
    h1.continuousAt.eventually (by rw [h2]; exact hU.mem_nhds hyU)
  have w1 : ∀ᶠ z in 𝓝 z₀, (ContDiffAt ℝ 4 Y (ι z) ∧ Y (ι z) ∈ U) ∧ Y (ι z) ∈ S := by
    have hc : Tendsto ι (𝓝 z₀) (𝓝 (ι z₀)) := hι.continuous.continuousAt
    exact hc.eventually (((h1.eventually (by simp)).and hYU).and (h3.mono fun b hb => hb.1))
  obtain ⟨δ, hδ, hB⟩ := Metric.eventually_nhds_iff_ball.1 w1
  have hd : ∀ z ∈ Metric.ball z₀ δ, HasFDerivWithinAt (fun z => f (Y (ι z))) (0 : ℝ × ℝ →L[ℝ] ℝ)
      (Metric.ball z₀ δ) z := by
    intro z hz
    obtain ⟨⟨a1, a2⟩, a3⟩ := hB z hz
    have b1 : DifferentiableAt ℝ (fun z => Y (ι z)) z :=
      (a1.differentiableAt (by norm_num)).comp z (hι.differentiable (by norm_num) z)
    have b2 := (hf (Y (ι z)) a2).comp z b1.hasFDerivAt
    have b3 : (innerSL ℝ (f' (Y (ι z)))).comp (fderiv ℝ (fun z => Y (ι z)) z) = 0 := by
      refine ContinuousLinearMap.ext fun ξ => ?_
      have c1 : HasDerivAt (fun t : ℝ => z + t • ξ) ξ 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).smul_const ξ).const_add z
      have c0 : z + (0:ℝ) • ξ = z := by simp
      have c2 : HasFDerivAt (fun z => Y (ι z)) (fderiv ℝ (fun z => Y (ι z)) z) (z + (0:ℝ) • ξ) := by
        rw [c0]; exact b1.hasFDerivAt
      have c3 := c2.comp_hasDerivAt (0:ℝ) c1
      have c4 : ∀ᶠ t : ℝ in 𝓝 0, Y (ι (z + t • ξ)) ∈ S := by
        have : ∀ᶠ t : ℝ in 𝓝 0, z + t • ξ ∈ Metric.ball z₀ δ :=
          c1.continuousAt.eventually (by
            show Metric.ball z₀ δ ∈ 𝓝 (z + (0:ℝ) • ξ)
            rw [c0]; exact Metric.isOpen_ball.mem_nhds hz)
        exact this.mono fun t ht => (hB _ ht).2
      have c5 := h.tangent c3 c4
      simp only [Function.comp, c0] at c5
      exact hp _ a3 a2 _ c5
    rw [b3] at b2
    exact b2.hasFDerivWithinAt
  have hconst : ∀ z ∈ Metric.ball z₀ δ, f (Y (ι z)) = f (Y (ι z₀)) := by
    intro z hz
    have := (convex_ball z₀ δ).norm_image_sub_le_of_norm_hasFDerivWithin_le (C := 0) hd
      (fun x _ => by simp) (Metric.mem_ball_self hδ) hz
    rw [zero_mul] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  have hc1 : Tendsto (fun y : E => (n₀, y)) (𝓝 y₀) (𝓝 (n₀, y₀)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hc2 : ContinuousAt (fun y : E => ((⟪y, n₀⟫, ⟪y, m⟫) : ℝ × ℝ)) y₀ := by fun_prop
  filter_upwards [hc1.eventually h4, hc2.eventually (Metric.ball_mem_nhds _ hδ)] with y k1 k2 hyS
  have k3 := hconst _ k2
  have k4 : Y (ι (⟪y, n₀⟫, ⟪y, m⟫)) = y := k1 hyS
  have k5 : Y (ι z₀) = y₀ := h2
  rwa [k4, k5] at k3

lemma quad_fderiv {M : E →L[ℝ] E} (hM : ∀ x y, ⟪M x, y⟫ = ⟪x, M y⟫) (b y : E) :
    HasFDerivAt (fun y => ⟪M y, y⟫ + 2 * ⟪b, y⟫) (innerSL ℝ ((2:ℝ) • (M y + b))) y := by
  have h1 := (M.hasFDerivAt (x := y)).inner ℝ (hasFDerivAt_id y)
  have h2 := ((hasFDerivAt_const b y).inner ℝ (hasFDerivAt_id y)).const_mul 2
  refine (h1.add h2).congr_fderiv ?_
  ext1 e
  simp [real_inner_comm]
  have := hM y e
  have c1 := real_inner_comm (M e) y
  have c2 := real_inner_comm (M y) e
  simp only [real_inner_comm] at *
  linarith

/-- open set in which no piece of the surface is planar -/
def NPl (S O : Set E) : Prop := IsOpen O ∧ ∀ U : Set E, IsOpen U → (S ∩ (O ∩ U)).Nonempty →
  ∀ (N : E) (c : ℝ), (∀ y ∈ S, y ∈ O → y ∈ U → ⟪N, y⟫ = c) → N = 0

lemma par_perp {N W : E} (h : cr N W = 0) (hN : N ≠ 0) {e : E} (he : ⟪N, e⟫ = 0) : ⟪W, e⟫ = 0 := by
  obtain ⟨k, hk⟩ := par_of_cr hN h
  rw [hk, inner_smul_left, he, mul_zero]

set_option maxHeartbeats 1000000 in
lemma quad_vanish (h : Surf S nu) {O : Set E} (hO : NPl S O) {M : E →L[ℝ] E}
    (hM : ∀ x y, ⟪M x, y⟫ = ⟪x, M y⟫) {b y₀ : E}
    (hp : ∀ y ∈ S, y ∈ O → cr (nu y) (M y + b) = 0) (hy : y₀ ∈ S) (hyO : y₀ ∈ O)
    (h0 : M y₀ + b = 0) : M = 0 := by
  have hb : b = -M y₀ := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h0
  have hq : ∀ᶠ y in 𝓝 y₀, y ∈ S → ⟪M (y - y₀), y - y₀⟫ = 0 := by
    filter_upwards [h.loc_const hO.1 (fun y _ => quad_fderiv hM b y) (fun y hy hyO e he => by
      rw [inner_smul_left, par_perp (hp y hy hyO) (h.nu_ne hy) he, mul_zero]) hy hyO] with y k1 hyS
    have k2 := k1 hyS
    simp only [hb, inner_neg_left] at k2
    simp only [map_sub, inner_sub_left, inner_sub_right]
    have c1 := hM y₀ y
    have c2 := real_inner_comm (M y) y₀
    linarith
  set N := nu y₀ with hN
  have hN0 : N ≠ 0 := h.nu_ne hy
  have hNN : ⟪N, N⟫ ≠ 0 := inner_self_ne_zero.2 hN0
  have hT : ∀ e, ⟪N, e⟫ = 0 → ⟪M e, e⟫ = 0 := by
    intro e he
    obtain ⟨γ, g1, g2, g3⟩ := h.curve hy he
    have g4 := hasDerivAt_iff_tendsto_slope.1 g1
    have g5 : Tendsto (fun t => ⟪M (slope γ 0 t), slope γ 0 t⟫) (𝓝[≠] 0) (𝓝 ⟪M e, e⟫) := by
      have hc : Continuous fun x : E => ⟪M x, x⟫ := M.continuous.inner continuous_id
      exact (hc.tendsto e).comp g4
    have g6 : ∀ᶠ t in 𝓝[≠] (0:ℝ), ⟪M (slope γ 0 t), slope γ 0 t⟫ = 0 := by
      have g7 : Tendsto γ (𝓝 0) (𝓝 y₀) := by have := g1.continuousAt.tendsto; rwa [g2] at this
      filter_upwards [((g7.eventually hq).and g3).filter_mono nhdsWithin_le_nhds] with t ht
      have := ht.1 ht.2
      rw [slope_def_module, g2, sub_zero, map_smul, inner_smul_left, inner_smul_right, this]; simp
    exact tendsto_nhds_unique g5 (tendsto_const_nhds.congr' (g6.mono fun t ht => ht.symm))
  set m := (2 * ⟪N, N⟫) • M N - ⟪M N, N⟫ • N with hm
  have hfac : ∀ z, ⟪N, N⟫ ^ 2 * ⟪M z, z⟫ = ⟪N, z⟫ * ⟪m, z⟫ := by
    intro z
    have e1 : ⟪N, ⟪N, N⟫ • z - ⟪N, z⟫ • N⟫ = 0 := by
      rw [inner_sub_right, inner_smul_right, inner_smul_right]; ring
    have e2 := hT _ e1
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, conj_trivial] at e2
    rw [hm, inner_sub_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial]
    have c1 := hM z N
    have c2 := real_inner_comm (M N) z
    linear_combination e2 + ⟪N, N⟫ * ⟪N, z⟫ * (c1 + c2)
  obtain ⟨W, hW, hWo, hWy⟩ := eventually_nhds_iff.1 hq
  have hm0 : m = 0 := by
    refine hO.2 W hWo ⟨y₀, hy, hyO, hWy⟩ m ⟪m, y₀⟫ fun y hyS hyO' hyW => ?_
    by_contra hne
    have hne' : ⟪m, y - y₀⟫ ≠ 0 := by rw [inner_sub_right]; exact sub_ne_zero.2 hne
    have hopen : IsOpen (W ∩ {z | ⟪m, z - y₀⟫ ≠ 0}) := by
      refine hWo.inter ?_
      have hc : Continuous fun z : E => ⟪m, z - y₀⟫ := by fun_prop
      exact isOpen_ne.preimage hc
    refine hN0 (hO.2 _ hopen ⟨y, hyS, hyO', hyW, hne'⟩ N ⟪N, y₀⟫ fun z hzS hzO hzW => ?_)
    have k1 := hfac (z - y₀)
    rw [hW z hzW.1 hzS, mul_zero] at k1
    have k2 := (mul_eq_zero.1 k1.symm).resolve_right hzW.2
    rw [inner_sub_right] at k2; linarith
  have hz : ∀ z, ⟪M z, z⟫ = 0 := by
    intro z
    have := hfac z
    rw [hm0, inner_zero_left, mul_zero] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 hNN)
  ext1 x
  refine ext_inner_right ℝ fun w => ?_
  have a1 := hz (x + w)
  simp only [map_add, inner_add_left, inner_add_right, hz x, hz w] at a1
  have a2 := hM x w
  have a3 := real_inner_comm (M w) x
  simp only [_root_.zero_apply, inner_zero_left]
  linarith

set_option maxHeartbeats 1000000 in
lemma quad_unique (h : Surf S nu) {O : Set E} (hO : NPl S O) (hne : (S ∩ O).Nonempty)
    {M M' : E →L[ℝ] E} (hM : ∀ x y, ⟪M x, y⟫ = ⟪x, M y⟫) (hM' : ∀ x y, ⟪M' x, y⟫ = ⟪x, M' y⟫) {b b' : E}
    (hp : ∀ y ∈ S, y ∈ O → cr (nu y) (M y + b) = 0)
    (hp' : ∀ y ∈ S, y ∈ O → cr (nu y) (M' y + b') = 0) (h0 : ¬ (M' = 0 ∧ b' = 0)) :
    ∃ μ : ℝ, M = μ • M' ∧ b = μ • b' := by
  have h1 : ∃ y₀ ∈ S, y₀ ∈ O ∧ M' y₀ + b' ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨y₁, hy₁, hy₁O⟩ := hne
    have k1 : M' = 0 := by
      ext1 N
      have : M' N = 0 := hO.2 univ isOpen_univ ⟨y₁, hy₁, hy₁O, mem_univ _⟩ (M' N) (-⟪b', N⟫)
        fun y hy hyO _ => by
          have := congrArg (fun z => ⟪z, N⟫) (hcon y hy hyO)
          simp only [inner_add_left, inner_zero_left] at this
          rw [real_inner_comm, ← hM']; linarith
      simpa using this
    refine h0 ⟨k1, ?_⟩
    have := hcon y₁ hy₁ hy₁O
    simpa [k1] using this
  obtain ⟨y₀, hy₀, hy₀O, hne'⟩ := h1
  have hN0 := h.nu_ne hy₀
  obtain ⟨k, hk⟩ := par_of_cr hN0 (hp y₀ hy₀ hy₀O)
  obtain ⟨k', hk'⟩ := par_of_cr hN0 (hp' y₀ hy₀ hy₀O)
  have hk0 : k' ≠ 0 := by rintro rfl; rw [zero_smul] at hk'; exact hne' hk'
  have key : M y₀ + b = (k / k') • (M' y₀ + b') := by
    rw [hk, hk', smul_smul, div_mul_cancel₀ _ hk0]
  have hv := quad_vanish h hO (M := M - (k / k') • M') (b := b - (k / k') • b') (y₀ := y₀) (by
      intro x y
      simp only [_root_.sub_apply, _root_.smul_apply, inner_sub_left,
        inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial, hM x y, hM' x y]) (by
      intro y hy hyO
      have e1 : (M - (k / k') • M') y + (b - (k / k') • b') =
          (M y + b) - (k / k') • (M' y + b') := by
        simp only [_root_.sub_apply, _root_.smul_apply]; module
      obtain ⟨j, hj⟩ := par_of_cr (h.nu_ne hy) (hp y hy hyO)
      obtain ⟨j', hj'⟩ := par_of_cr (h.nu_ne hy) (hp' y hy hyO)
      rw [e1, hj, hj']
      apply ext3 <;> simp only [cr0, cr1, cr2, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
        smul_eq_mul] <;> ring) hy₀ hy₀O (by
      simp only [_root_.sub_apply, _root_.smul_apply]
      rw [show M y₀ - (k / k') • M' y₀ + (b - (k / k') • b') =
        (M y₀ + b) - (k / k') • (M' y₀ + b') by module, key, sub_self])
  have hv' := sub_eq_zero.1 hv
  refine ⟨k / k', hv', ?_⟩
  rw [hv'] at key
  simp only [_root_.smul_apply, smul_add] at key
  exact add_left_cancel key
end Sol
namespace Sol
variable {S : Set E} {nu : E → E}

set_option maxHeartbeats 1000000 in
/-- along an arc of a plane section the quadratic function of the section conic is constant -/
lemma arc_id (h : Surf S nu) {y₀ n₀ : E} (hy : y₀ ∈ S) (hn : cr (nu y₀) n₀ ≠ 0) :
    ∀ᶠ q : E × E × E in 𝓝 (n₀, y₀, y₀), q.2.1 ∈ S → q.2.2 ∈ S → ⟪q.2.1, q.1⟫ = ⟪q.2.2, q.1⟫ →
      ∀ (M : E →L[ℝ] E) (b : E), (∀ x y, ⟪M x, y⟫ = ⟪x, M y⟫) →
        (∀ y ∈ S, ⟪y, q.1⟫ = ⟪q.2.1, q.1⟫ → cr (nu y) q.1 ≠ 0 → ∀ e, ⟪nu y, e⟫ = 0 → ⟪e, q.1⟫ = 0 →
          ⟪M y + b, e⟫ = 0) → ⟪(M q.2.1 + b) + (M q.2.2 + b), q.2.1 - q.2.2⟫ = 0 := by
  obtain ⟨m, Y, -, h1, h2, h3, h4⟩ := h.chart hy hn
  obtain ⟨δ, hδ, hB⟩ := Metric.eventually_nhds_iff_ball.1 ((h1.eventually (by simp)).and h3)
  have p1 : Tendsto (fun q : E × E × E => (q.1, q.2.1)) (𝓝 (n₀, y₀, y₀)) (𝓝 (n₀, y₀)) :=
    Continuous.continuousAt (by fun_prop)
  have p2 : Tendsto (fun q : E × E × E => (q.1, q.2.2)) (𝓝 (n₀, y₀, y₀)) (𝓝 (n₀, y₀)) :=
    Continuous.continuousAt (by fun_prop)
  have p3 : Tendsto (fun q : E × E => ((q.1, ⟪q.2, q.1⟫, ⟪q.2, m⟫) : E × ℝ × ℝ)) (𝓝 (n₀, y₀))
      (𝓝 (n₀, ⟪y₀, n₀⟫, ⟪y₀, m⟫)) := by
    have : Continuous fun q : E × E => ((q.1, ⟪q.2, q.1⟫, ⟪q.2, m⟫) : E × ℝ × ℝ) := by fun_prop
    exact this.continuousAt
  have w := h4.and (p3.eventually (Metric.ball_mem_nhds _ hδ))
  filter_upwards [p1.eventually w, p2.eventually w] with ⟨n, y, z⟩ ⟨a1, a2⟩ ⟨a3, a4⟩ hyS hzS hyz M b hM hc
  simp only at a1 a2 a3 a4 hyS hzS hyz hc ⊢
  have a1 := a1 hyS
  have a3 := a3 hzS
  set by' : E × ℝ × ℝ := (n, ⟪y, n⟫, ⟪y, m⟫) with hby
  set bz : E × ℝ × ℝ := (n, ⟪z, n⟫, ⟪z, m⟫) with hbz
  have hseg : ∀ t ∈ Icc (0:ℝ) 1, by' + t • (bz - by') ∈ Metric.ball (n₀, ⟪y₀, n₀⟫, ⟪y₀, m⟫) δ :=
    fun t ht => (convex_ball _ _).add_smul_sub_mem a2 a4 ht
  have hfst : ∀ t : ℝ, (by' + t • (bz - by')).1 = n := by intro t; simp [hby, hbz]
  have hsnd : ∀ t : ℝ, (by' + t • (bz - by')).2.1 = ⟪y, n⟫ := by
    intro t; simp [hby, hbz, hyz]
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => by' + t • (bz - by')) (bz - by') t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const (bz - by')).const_add by'
  have hder : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt
      (fun t => ⟪M (Y (by' + t • (bz - by'))), Y (by' + t • (bz - by'))⟫
        + 2 * ⟪b, Y (by' + t • (bz - by'))⟫) 0 t := by
    intro t ht
    obtain ⟨c1, c2, c3, c4, c5⟩ := hB _ (hseg t ht)
    have d1 := (c1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hline t)
    have ev : ∀ᶠ s in 𝓝 t, by' + s • (bz - by') ∈ Metric.ball (n₀, ⟪y₀, n₀⟫, ⟪y₀, m⟫) δ :=
      (hline t).continuousAt.eventually (Metric.isOpen_ball.mem_nhds (hseg t ht))
    have t1 := h.tangent d1 (ev.mono fun s hs => (hB _ hs).2.1)
    have t2 : ⟪fderiv ℝ Y (by' + t • (bz - by')) (bz - by'), n⟫ = 0 := by
      have e1 := d1.inner ℝ (hasDerivAt_const t n)
      have e2 := e1.unique ((hasDerivAt_const t ⟪y, n⟫).congr_of_eventuallyEq (by
        filter_upwards [ev] with s hs
        have := (hB _ hs).2.2.1
        rw [hfst, hsnd] at this
        exact this))
      simpa using e2
    rw [hfst] at c3 c5
    rw [hsnd] at c3
    have t3 := hc _ c2 c3 c5 _ t1 t2
    have d2 := (quad_fderiv hM b _).comp_hasDerivAt t d1
    refine d2.congr_deriv ?_
    rw [innerSL_apply_apply, inner_smul_left]
    simp only [Function.comp] at t3 ⊢
    rw [t3, mul_zero]
  have hcon := constant_of_has_deriv_right_zero (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hder t (Ico_subset_Icc_self ht)).hasDerivWithinAt) 1 (right_mem_Icc.2 zero_le_one)
  have x1 : Y (by' + (1:ℝ) • (bz - by')) = z := by rw [one_smul, add_sub_cancel]; exact a3
  have x0 : Y (by' + (0:ℝ) • (bz - by')) = y := by rw [zero_smul, add_zero]; exact a1
  simp only [x1, x0] at hcon
  have s1 := hM y z
  have s2 := real_inner_comm (M z) y
  simp only [inner_add_left, inner_sub_right]
  linarith

set_option maxHeartbeats 1000000 in
/-- three independent points of a plane determine an affine field modulo the normal -/
lemma aff_three {n y z w : E} (hn : n ≠ 0) (hc : cr (z - y) (w - y) ≠ 0) (hz : ⟪z, n⟫ = ⟪y, n⟫)
    (hw : ⟪w, n⟫ = ⟪y, n⟫) {M : E →L[ℝ] E} {b : E} (h1 : ∀ e, ⟪e, n⟫ = 0 → ⟪M y + b, e⟫ = 0)
    (h2 : ∀ e, ⟪e, n⟫ = 0 → ⟪M z + b, e⟫ = 0) (h3 : ∀ e, ⟪e, n⟫ = 0 → ⟪M w + b, e⟫ = 0) :
    ∀ x, ⟪x, n⟫ = ⟪y, n⟫ → ∀ e, ⟪e, n⟫ = 0 → ⟪M x + b, e⟫ = 0 := by
  intro x hx e he
  set u := z - y with hu
  set v := w - y with hv
  have cc : ⟪cr u v, cr u v⟫ ≠ 0 := inner_self_ne_zero.2 hc
  have nu' : ⟪n, u⟫ = 0 := by rw [hu, inner_sub_right, real_inner_comm, real_inner_comm y n]; linarith
  have nv' : ⟪n, v⟫ = 0 := by rw [hv, inner_sub_right, real_inner_comm, real_inner_comm y n]; linarith
  have nx' : ⟪n, x - y⟫ = 0 := by rw [inner_sub_right, real_inner_comm, real_inner_comm y n]; linarith
  have e1 := cr_expand u v n
  rw [nu', nv'] at e1
  simp only [zero_mul, sub_zero, zero_smul, add_zero] at e1
  have e2 : ⟪x - y, cr u v⟫ = 0 := by
    have := congrArg (fun q => ⟪q, x - y⟫) e1
    simp only [inner_smul_left, conj_trivial, nx', mul_zero] at this
    have hnc : ⟪n, cr u v⟫ ≠ 0 := by
      intro h0; rw [h0, zero_smul] at e1
      exact hn ((smul_eq_zero.1 e1).resolve_left cc)
    rw [real_inner_comm]
    exact (mul_eq_zero.1 this.symm).resolve_left hnc
  have e3 := cr_expand u v (x - y)
  rw [e2, zero_smul, zero_add] at e3
  have mu : ⟪M u, e⟫ = 0 := by
    have := h2 e he; have := h1 e he
    simp only [hu, map_sub, inner_sub_left, inner_add_left] at *; linarith
  have mv : ⟪M v, e⟫ = 0 := by
    have := h3 e he; have := h1 e he
    simp only [hv, map_sub, inner_sub_left, inner_add_left] at *; linarith
  have e4 := congrArg (fun q => ⟪M q, e⟫) e3
  simp only [map_smul, map_add, inner_smul_left, inner_add_left, conj_trivial, mu, mv, mul_zero,
    add_zero] at e4
  have e5 := (mul_eq_zero.1 e4).resolve_left cc
  have := h1 e he
  simp only [map_sub, inner_sub_left, inner_add_left] at *; linarith

lemma mu_exists {N n W : E} (hn : cr N n ≠ 0) (h : ∀ e, ⟪N, e⟫ = 0 → ⟪e, n⟫ = 0 → ⟪W, e⟫ = 0) :
    ∃ μ : ℝ, ∀ e, ⟪e, n⟫ = 0 → ⟪W, e⟫ = μ * ⟪N, e⟫ := by
  have h1 := h (cr N n) (cr_perp_left _ _) (by rw [real_inner_comm]; exact cr_perp_right _ _)
  have e := cr_expand N n W
  rw [h1, zero_smul, zero_add] at e
  have cc : ⟪cr N n, cr N n⟫ ≠ 0 := inner_self_ne_zero.2 hn
  refine ⟨(⟪W, N⟫ * ⟪n, n⟫ - ⟪W, n⟫ * ⟪N, n⟫) / ⟪cr N n, cr N n⟫, fun x hx => ?_⟩
  have e2 := congrArg (fun q => ⟪q, x⟫) e
  rw [real_inner_comm] at hx
  simp only [inner_smul_left, inner_add_left, conj_trivial, hx, mul_zero, add_zero] at e2
  field_simp
  linarith

set_option maxHeartbeats 1000000 in
/-- the proportionality factors of a section conic at three points -/
lemma tri {n y z w Ny Nz Nw : E} {M : E →L[ℝ] E} {b : E}
    (hnd : ∃ x e : E, ⟪x, n⟫ = ⟪y, n⟫ ∧ ⟪e, n⟫ = 0 ∧ ⟪M x + b, e⟫ ≠ 0) (hn : n ≠ 0)
    (hc : cr (z - y) (w - y) ≠ 0) (hz : ⟪z, n⟫ = ⟪y, n⟫) (hw : ⟪w, n⟫ = ⟪y, n⟫)
    (ty : cr Ny n ≠ 0) (tz : cr Nz n ≠ 0) (tw : cr Nw n ≠ 0)
    (gy : ∀ e, ⟪Ny, e⟫ = 0 → ⟪e, n⟫ = 0 → ⟪M y + b, e⟫ = 0)
    (gz : ∀ e, ⟪Nz, e⟫ = 0 → ⟪e, n⟫ = 0 → ⟪M z + b, e⟫ = 0)
    (gw : ∀ e, ⟪Nw, e⟫ = 0 → ⟪e, n⟫ = 0 → ⟪M w + b, e⟫ = 0)
    (ayz : ⟪(M y + b) + (M z + b), y - z⟫ = 0) (ayw : ⟪(M y + b) + (M w + b), y - w⟫ = 0)
    (azw : ⟪(M z + b) + (M w + b), z - w⟫ = 0)
    (dyz : ⟪Ny, y - z⟫ ≠ 0) (dzy : ⟪Nz, z - y⟫ ≠ 0) (dyw : ⟪Ny, y - w⟫ ≠ 0) (dwy : ⟪Nw, w - y⟫ ≠ 0)
    (_dzw : ⟪Nz, z - w⟫ ≠ 0) (_dwz : ⟪Nw, w - z⟫ ≠ 0) :
    ∃ a c d : ℝ, a ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧ (∀ e, ⟪e, n⟫ = 0 → ⟪M y + b, e⟫ = a * ⟪Ny, e⟫) ∧
      (∀ e, ⟪e, n⟫ = 0 → ⟪M z + b, e⟫ = c * ⟪Nz, e⟫) ∧
      (∀ e, ⟪e, n⟫ = 0 → ⟪M w + b, e⟫ = d * ⟪Nw, e⟫) ∧
      a * ⟪Ny, y - z⟫ = c * ⟪Nz, z - y⟫ ∧ a * ⟪Ny, y - w⟫ = d * ⟪Nw, w - y⟫ ∧
      c * ⟪Nz, z - w⟫ = d * ⟪Nw, w - z⟫ := by
  obtain ⟨a, ha⟩ := mu_exists ty gy
  obtain ⟨c, hc'⟩ := mu_exists tz gz
  obtain ⟨d, hd⟩ := mu_exists tw gw
  have pyz : ⟪y - z, n⟫ = 0 := by rw [inner_sub_left]; linarith
  have pyw : ⟪y - w, n⟫ = 0 := by rw [inner_sub_left]; linarith
  have pzw : ⟪z - w, n⟫ = 0 := by rw [inner_sub_left]; linarith
  have fl : ∀ N p q : E, ⟪N, p - q⟫ = -⟪N, q - p⟫ := by
    intro N p q; rw [inner_sub_right, inner_sub_right]; ring
  have r1 : a * ⟪Ny, y - z⟫ = c * ⟪Nz, z - y⟫ := by
    rw [inner_add_left, ha _ pyz, hc' _ pyz, fl Nz] at ayz; linarith
  have r2 : a * ⟪Ny, y - w⟫ = d * ⟪Nw, w - y⟫ := by
    rw [inner_add_left, ha _ pyw, hd _ pyw, fl Nw] at ayw; linarith
  have r3 : c * ⟪Nz, z - w⟫ = d * ⟪Nw, w - z⟫ := by
    rw [inner_add_left, hc' _ pzw, hd _ pzw, fl Nw] at azw; linarith
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at r1 r2
    have c0 := (mul_eq_zero.1 r1.symm).resolve_right dzy
    have d0 := (mul_eq_zero.1 r2.symm).resolve_right dwy
    obtain ⟨x, e, hx, he, hne⟩ := hnd
    refine hne (aff_three hn hc hz hw (fun e he => ?_) (fun e he => ?_) (fun e he => ?_) x hx e he)
    · rw [ha e he, h0, zero_mul]
    · rw [hc' e he, c0, zero_mul]
    · rw [hd e he, d0, zero_mul]
  refine ⟨a, c, d, ha0, ?_, ?_, ha, hc', hd, r1, r2, r3⟩
  · rintro rfl; rw [zero_mul] at r1; exact mul_ne_zero ha0 dyz r1
  · rintro rfl; rw [zero_mul] at r2; exact mul_ne_zero ha0 dyw r2

set_option maxHeartbeats 1000000 in
/-- cocycle algebra: ratios on triples split into a potential -/
lemma cocycle {X : Type*} {A B C : Set X} {D : X → X → ℝ} {y₀ z₀ w₀ : X} (hy₀ : y₀ ∈ A) (hz₀ : z₀ ∈ B)
    (hw₀ : w₀ ∈ C) (hD : ∀ y ∈ A, ∀ z ∈ B, ∀ w ∈ C, D y z ≠ 0 ∧ D z y ≠ 0 ∧ D y w ≠ 0 ∧ D w y ≠ 0 ∧
      D z w ≠ 0 ∧ D w z ≠ 0)
    (hT : ∀ y ∈ A, ∀ z ∈ B, ∀ w ∈ C, ∃ a c d : ℝ, a ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧ a * D y z = c * D z y ∧
      a * D y w = d * D w y ∧ c * D z w = d * D w z) :
    ∃ r₀ r₁ r₂ : X → ℝ, (∀ y ∈ A, r₀ y ≠ 0) ∧ (∀ y ∈ B, r₁ y ≠ 0) ∧ (∀ y ∈ C, r₂ y ≠ 0) ∧
      (∀ y ∈ A, ∀ z ∈ B, r₀ y * D y z = r₁ z * D z y) ∧
      (∀ y ∈ A, ∀ w ∈ C, r₀ y * D y w = r₂ w * D w y) ∧
      (∀ z ∈ B, ∀ w ∈ C, r₁ z * D z w = r₂ w * D w z) := by
  let L : X → X → ℝ := fun p q => D q p / D p q
  have hL : ∀ y ∈ A, ∀ z ∈ B, ∀ w ∈ C, L y z ≠ 0 ∧ L z w ≠ 0 ∧ L y w ≠ 0 ∧ L w y ≠ 0 ∧
      L w y * L y w = 1 ∧ L y z * L z w = L y w := by
    intro y hy z hz w hw
    obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hD y hy z hz w hw
    obtain ⟨a, c, d, a0, c0, d0, e1, e2, e3⟩ := hT y hy z hz w hw
    have l1 : L y z = a / c := by simp only [L]; rw [div_eq_div_iff d1 c0]; linarith
    have l2 : L z w = c / d := by simp only [L]; rw [div_eq_div_iff d5 d0]; linarith
    have l3 : L y w = a / d := by simp only [L]; rw [div_eq_div_iff d3 d0]; linarith
    have l4 : L w y = d / a := by simp only [L]; rw [div_eq_div_iff d4 a0]; linarith
    rw [l1, l2, l3, l4]
    refine ⟨div_ne_zero a0 c0, div_ne_zero c0 d0, div_ne_zero a0 d0, div_ne_zero d0 a0, ?_, ?_⟩ <;>
      field_simp
  have hLD : ∀ p q, D p q ≠ 0 → L p q * D p q = D q p := fun p q h => div_mul_cancel₀ _ h
  refine ⟨fun y => L y w₀, fun z => L z w₀, fun w => L w y₀ * L y₀ w₀, fun y hy => (hL y hy z₀ hz₀ w₀ hw₀).2.2.1,
    fun z hz => (hL y₀ hy₀ z hz w₀ hw₀).2.1, fun w hw => mul_ne_zero (hL y₀ hy₀ z₀ hz₀ w hw).2.2.2.1
      (hL y₀ hy₀ z₀ hz₀ w₀ hw₀).2.2.1, ?_, ?_, ?_⟩
  · intro y hy z hz
    obtain ⟨-, -, -, -, -, e⟩ := hL y hy z hz w₀ hw₀
    simp only
    rw [← e, mul_right_comm, hLD _ _ (hD y hy z hz w₀ hw₀).1]; ring
  · intro y hy w hw
    obtain ⟨-, -, -, -, -, e1⟩ := hL y hy z₀ hz₀ w₀ hw₀
    obtain ⟨-, -, -, -, -, e2⟩ := hL y hy z₀ hz₀ w hw
    obtain ⟨-, l0, -, -, f3, e3⟩ := hL y₀ hy₀ z₀ hz₀ w hw
    obtain ⟨-, -, -, -, -, e4⟩ := hL y₀ hy₀ z₀ hz₀ w₀ hw₀
    have key : L y w₀ = L w y₀ * L y₀ w₀ * L y w := by
      rw [← e1, ← e2, ← e4]
      rw [← e3] at f3
      linear_combination (-(L y z₀ * L z₀ w₀)) * f3
    simp only
    rw [key, mul_assoc, hLD _ _ (hD y hy z₀ hz₀ w hw).2.2.1]
  · intro z hz w hw
    obtain ⟨l0, -, -, -, -, e1⟩ := hL y₀ hy₀ z hz w₀ hw₀
    obtain ⟨-, -, -, -, f3, e2⟩ := hL y₀ hy₀ z hz w hw
    have key : L z w₀ = L w y₀ * L y₀ w₀ * L z w := by
      rw [← e1]
      rw [← e2] at f3
      linear_combination (-(L z w₀)) * f3
    simp only
    rw [key, mul_assoc, hLD _ _ (hD y₀ hy₀ z hz w hw).2.2.2.2.1]
end Sol
namespace Sol
variable {S : Set E} {nu : E → E}

/-- the Killing field `l × y + b` is tangent to the part of the surface in `U` -/
def TanK (S : Set E) (nu : E → E) (U : Set E) (l b : E) : Prop :=
  ∀ y ∈ S, y ∈ U → ⟪nu y, cr l y + b⟫ = 0

noncomputable def crL (l : E) : E →L[ℝ] E := LinearMap.toContinuousLinearMap
  { toFun := cr l
    map_add' := fun x y => by
      apply ext3 <;> simp only [cr0, cr1, cr2, PiLp.add_apply] <;> ring
    map_smul' := fun c x => by
      apply ext3 <;> simp only [cr0, cr1, cr2, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring }

lemma crL_apply (l x : E) : crL l x = cr l x := rfl

set_option maxHeartbeats 1000000 in
lemma bracket (h : Surf S nu) {U : Set E} (hU : IsOpen U) {l b l' b' : E} (h1 : TanK S nu U l b)
    (h2 : TanK S nu U l' b') : TanK S nu U (cr l' l) (cr l' b - cr l b') := by
  intro y hy hyU
  obtain ⟨U₁, F, hF, hyU₁, hk⟩ := h.loc y hy
  obtain ⟨k, hk0, hk'⟩ := hk y hyU₁ hy
  have half : ∀ {l b e : E}, TanK S nu U l b → ⟪nu y, e⟫ = 0 →
      fderiv ℝ (fderiv ℝ F) y e (cr l y + b) + fderiv ℝ F y (cr l e) = 0 := by
    intro l b e ht he
    obtain ⟨γ, g1, g2, g3⟩ := h.curve hy he
    have d1 : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) y) (γ 0) := by
      rw [g2]
      exact (((hF.smooth y hyU₁).fderiv_right (m := 3) (by norm_num)).differentiableAt
        (by norm_num)).hasFDerivAt
    have d2 := d1.comp_hasDerivAt (0:ℝ) g1
    have d3 : HasDerivAt (fun t => cr l (γ t) + b) (cr l e) 0 :=
      ((crL l).hasFDerivAt.comp_hasDerivAt (0:ℝ) g1).add_const b
    have d4 := d2.clm_apply d3
    have g4 : Tendsto γ (𝓝 0) (𝓝 y) := by have := g1.continuousAt.tendsto; rwa [g2] at this
    have d5 := d4.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq (by
      filter_upwards [g3, g4.eventually (hU.eventually_mem hyU), g4.eventually
        (hF.op.eventually_mem hyU₁)] with t t1 t2 t3
      obtain ⟨j, hj, hj'⟩ := hk _ t3 t1
      have := ht _ t1 t2
      rw [hj', inner_smul_left, inner_gr] at this
      exact (mul_eq_zero.1 this).resolve_left hj))
    simpa only [Function.comp, g2] using d5
  have e1 := half h1 (h2 y hy hyU)
  have e2 := half h2 (h1 y hy hyU)
  have hs : IsSymmSndFDerivAt ℝ F y := (hF.smooth y hyU₁).isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact_mod_cast (by norm_num : (2:ℕ) ≤ 4))
  have e3 := hs (cr l' y + b') (cr l y + b)
  have e4 : cr (cr l' l) y + (cr l' b - cr l b') = cr l' (cr l y + b) - cr l (cr l' y + b') := by
    apply ext3 <;> simp only [cr0, cr1, cr2, PiLp.add_apply, PiLp.sub_apply] <;> ring
  rw [hk', inner_smul_left, inner_gr, e4, map_sub]
  have : fderiv ℝ F y (cr l' (cr l y + b)) - fderiv ℝ F y (cr l (cr l' y + b')) = 0 := by linarith
  rw [this, mul_zero]

lemma cr_self_zero {l x : E} (k : ℝ) (h : x = k • l) : cr l x = 0 := by
  rw [h]; apply ext3 <;> simp only [cr0, cr1, cr2, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] <;> ring

lemma perp_basis {l l' z N : E} (hm : cr l l' ≠ 0) (h1 : ⟪N, cr l z⟫ = 0) (h2 : ⟪N, cr l' z⟫ = 0)
    (h3 : ⟪N, cr (cr l' l) z⟫ = 0) : cr N z = 0 := by
  have e1 : ⟪l, cr z N⟫ = 0 := by
    rw [← h1]; simp only [inner3, cr0, cr1, cr2]; ring
  have e2 : ⟪cr z N, l'⟫ = 0 := by
    rw [← h2]; simp only [inner3, cr0, cr1, cr2]; ring
  have e3 : ⟪cr z N, cr l l'⟫ = 0 := by
    have : ⟪cr z N, cr l l'⟫ = -⟪N, cr (cr l' l) z⟫ := by
      simp only [inner3, cr0, cr1, cr2]; ring
    rw [this, h3, neg_zero]
  have e4 := zero_of_perp hm e1 e2 e3
  have : cr N z = (-1 : ℝ) • cr z N := by
    apply ext3 <;> simp only [cr0, cr1, cr2, PiLp.smul_apply, smul_eq_mul] <;> ring
  rw [this, e4, smul_zero]

/-- two different axes through a common point: the surface is spherical there -/
lemma axes_meet (h : Surf S nu) {U : Set E} (hU : IsOpen U) {l l' c : E} (hm : cr l l' ≠ 0)
    (h1 : TanK S nu U l (-cr l c)) (h2 : TanK S nu U l' (-cr l' c)) :
    ∀ y ∈ S, y ∈ U → cr (nu y) (y - c) = 0 := by
  intro y hy hyU
  have h3 := bracket h hU h1 h2 y hy hyU
  have f : ∀ u : E, cr u y + -cr u c = cr u (y - c) := by
    intro u; apply ext3 <;> simp only [cr0, cr1, cr2, PiLp.add_apply, PiLp.neg_apply,
      PiLp.sub_apply] <;> ring
  have k1 := h1 y hy hyU
  have k2 := h2 y hy hyU
  rw [f] at k1 k2
  refine perp_basis hm k1 k2 ?_
  rw [← h3]; congr 1
  apply ext3 <;> simp only [cr0, cr1, cr2, PiLp.add_apply, PiLp.neg_apply, PiLp.sub_apply] <;> ring

lemma npl_nonconst (h : Surf S nu) {U : Set E} (hU : NPl S U) (hne : (S ∩ U).Nonempty) {N : E}
    (hN : N ≠ 0) (hp : ∀ y ∈ S, y ∈ U → ∀ e, ⟪nu y, e⟫ = 0 → ⟪N, e⟫ = 0) : False := by
  obtain ⟨y, hy, hyU⟩ := hne
  have hf : ∀ y ∈ U, HasFDerivAt (fun y => ⟪N, y⟫) (innerSL ℝ ((fun _ => N) y)) y := fun y _ =>
    (innerSL ℝ N).hasFDerivAt
  obtain ⟨W, hW, hWo, hyW⟩ := eventually_nhds_iff.1 (h.loc_const hU.1 hf hp hy hyU)
  exact hN (hU.2 W hWo ⟨y, hy, hyU, hyW⟩ N ⟪N, y⟫ fun z hz _ hzW => hW z hzW hz)

lemma npl_mono {O U : Set E} (hO : NPl S O) (hU : IsOpen U) : NPl S (O ∩ U) := by
  refine ⟨hO.1.inter hU, fun W hW hne N c hc => hO.2 (U ∩ W) (hU.inter hW) ?_ N c
    fun y hy hyO hyW => hc y hy ⟨hyO, hyW.1⟩ hyW.2⟩
  obtain ⟨y, hy, ⟨h1, h2⟩, h3⟩ := hne
  exact ⟨y, hy, h1, h2, h3⟩

set_option maxHeartbeats 1000000 in
/-- two axes of rotation of a nowhere planar piece -/
lemma two_axes (h : Surf S nu) {U : Set E} (hU : NPl S U) (hne : (S ∩ U).Nonempty)
    {l l' a a' : E} (hl : l ≠ 0) (hl' : l' ≠ 0) (h1 : TanK S nu U l (-cr l a))
    (h2 : TanK S nu U l' (-cr l' a')) :
    (cr l l' = 0 ∧ cr l (a' - a) = 0) ∨ (cr l l' ≠ 0 ∧ ∃ c, cr l (c - a) = 0 ∧ cr l' (c - a') = 0) := by
  have hll : ⟪l, l⟫ ≠ 0 := inner_self_ne_zero.2 hl
  -- a translation field and a perpendicular one force a plane
  by_cases hm : cr l l' = 0
  · left
    refine ⟨hm, ?_⟩
    by_contra ht
    obtain ⟨k, hk⟩ := par_of_cr hl hm
    have hk0 : k ≠ 0 := by rintro rfl; rw [zero_smul] at hk; exact hl' hk
    have t1 : TanK S nu U 0 (cr l (a' - a)) := by
      intro y hy hyU
      have e1 := h1 y hy hyU
      have e2 := h2 y hy hyU
      have e3 : cr 0 y + cr l (a' - a) = (cr l y + -cr l a) - k⁻¹ • (cr l' y + -cr l' a') := by
        rw [hk]
        apply ext3 <;> simp only [cr0, cr1, cr2, PiLp.add_apply, PiLp.neg_apply, PiLp.sub_apply,
          PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] <;> field_simp <;> ring
      rw [e3, inner_sub_right, inner_smul_right, e1, e2]; simp
    have t2 := bracket h hU.1 h1 t1
    set τ := cr l (a' - a) with hτ
    refine npl_nonconst h hU hne hl fun y hy hyU e he => ?_
    have s1 := t1 y hy hyU
    have s2 := t2 y hy hyU
    have s1' : ⟪nu y, τ⟫ = 0 := by
      rw [← s1]; congr 1; apply ext3 <;> simp only [cr0, cr1, cr2, PiLp.add_apply, PiLp.zero_apply] <;> ring
    have s2' : ⟪nu y, cr l τ⟫ = 0 := by
      have : cr (cr 0 l) y + (cr 0 (-cr l a) - cr l τ) = (-1:ℝ) • cr l τ := by
        apply ext3 <;> simp only [cr0, cr1, cr2, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply,
          PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] <;> ring
      rw [this, inner_smul_right] at s2; linarith
    -- `nu y` is parallel to `l`
    have hlτ : ⟪l, τ⟫ = 0 := cr_perp_left _ _
    have hcr : cr l (nu y) = 0 := by
      have hττ : cr l τ ≠ 0 := by
        rw [← inner_self_ne_zero (𝕜 := ℝ), cr_sq, hlτ]
        simpa using ⟨hl, ht⟩
      refine zero_of_perp hττ (cr_perp_left _ _) ?_ ?_
      · have : ⟪cr l (nu y), τ⟫ = -⟪nu y, cr l τ⟫ := by simp only [inner3, cr0, cr1, cr2]; ring
        rw [this, s2', neg_zero]
      · have : ⟪cr l (nu y), cr l τ⟫ = ⟪l, l⟫ * ⟪nu y, τ⟫ - ⟪l, τ⟫ * ⟪l, nu y⟫ := by
          simp only [inner3, cr0, cr1, cr2]; ring
        rw [this, s1', hlτ]; ring
    have hcr' : cr (nu y) l = 0 := by
      have : cr (nu y) l = (-1:ℝ) • cr l (nu y) := by
        apply ext3 <;> simp only [cr0, cr1, cr2, PiLp.smul_apply, smul_eq_mul] <;> ring
      rw [this, hcr, smul_zero]
    exact par_perp hcr' (h.nu_ne hy) he
  · right
    refine ⟨hm, ?_⟩
    set m := cr l l' with hmd
    have hmm : ⟪m, m⟫ ≠ 0 := inner_self_ne_zero.2 hm
    by_cases hd : ⟪a' - a, m⟫ = 0
    · have e := cr_expand l l' (a' - a)
      rw [← hmd, hd, zero_smul, zero_add] at e
      set α := ⟪a' - a, l⟫ * ⟪l', l'⟫ - ⟪a' - a, l'⟫ * ⟪l, l'⟫ with hα
      set β := ⟪a' - a, l'⟫ * ⟪l, l⟫ - ⟪a' - a, l⟫ * ⟪l, l'⟫ with hβ
      refine ⟨a + (⟪m, m⟫⁻¹ * α) • l, cr_self_zero (⟪m, m⟫⁻¹ * α) (by abel),
        cr_self_zero (-(⟪m, m⟫⁻¹ * β)) ?_⟩
      have e' : a' - a = ⟪m, m⟫⁻¹ • (α • l + β • l') := by
        rw [← e, smul_smul, inv_mul_cancel₀ hmm, one_smul]
      have : a' = a + ⟪m, m⟫⁻¹ • (α • l + β • l') := by rw [← e']; abel
      rw [this]; module
    · exfalso
      -- translations along both axes are tangent
      have tr : ∀ {l l' a a' : E}, TanK S nu U l (-cr l a) → TanK S nu U l' (-cr l' a') →
          ∀ y ∈ S, y ∈ U → ⟪a' - a, cr l l'⟫ * ⟪nu y, l⟫ = 0 := by
        intro l l' a a' h1 h2 y hy hyU
        have h3 := bracket h hU.1 h1 h2
        have h4 := bracket h hU.1 h1 h3
        have k1 := h1 y hy hyU
        have k2 := h2 y hy hyU
        have k4 := h4 y hy hyU
        simp only [inner3, cr0, cr1, cr2, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply] at k1 k2 k4 ⊢
        first
          | linear_combination k4 - (l 0 * l' 0 + l 1 * l' 1 + l 2 * l' 2) * k1
              + (l 0 * l 0 + l 1 * l 1 + l 2 * l 2) * k2
          | linear_combination -k4 + (l 0 * l' 0 + l 1 * l' 1 + l 2 * l' 2) * k1
              - (l 0 * l 0 + l 1 * l 1 + l 2 * l 2) * k2
      refine npl_nonconst h hU hne hm fun y hy hyU e he => ?_
      have s1 := (mul_eq_zero.1 (tr h1 h2 y hy hyU)).resolve_left hd
      have s2 := (mul_eq_zero.1 (tr h2 h1 y hy hyU)).resolve_left (by
        intro h0; apply hd; rw [← h0]
        simp only [hmd, inner3, cr0, cr1, cr2, PiLp.sub_apply]; ring)
      have hcr : cr (nu y) m = 0 := by
        have : cr (nu y) m = ⟪nu y, l'⟫ • l - ⟪nu y, l⟫ • l' := by
          apply ext3 <;> simp only [hmd, inner3, cr0, cr1, cr2, PiLp.sub_apply, PiLp.smul_apply,
            smul_eq_mul] <;> ring
        rw [this, s1, s2]; simp
      exact par_perp hcr (h.nu_ne hy) he
end Sol
namespace Sol
variable {S : Set E} {nu : E → E}

abbrev Pt (S O : Set E) : Type := {x : E // x ∈ S ∧ x ∈ O}

/-- the pairs of points whose chord is transversal at both ends -/
def G2 (S O : Set E) (nu : E → E) : Set ((Pt S O) × (Pt S O)) :=
  {q | ⟪nu q.1.1, q.1.1 - q.2.1⟫ ≠ 0 ∧ ⟪nu q.2.1, q.2.1 - q.1.1⟫ ≠ 0}

lemma d_open (h : Surf S nu) {p q : E} (hp : p ∈ S) (hd : ⟪nu p, p - q⟫ ≠ 0) :
    ∀ᶠ r : E × E in 𝓝 (p, q), r.1 ∈ S → ⟪nu r.1, r.1 - r.2⟫ ≠ 0 := by
  obtain ⟨U, F, hF, hpU, hk⟩ := h.loc p hp
  obtain ⟨k, hk0, hk'⟩ := hk p hpU hp
  have c1 : ContinuousAt (fun r : E × E => gr F r.1) (p, q) :=
    ContinuousAt.comp (f := fun r : E × E => r.1) (g := gr F) (x := (p, q))
      (contAt_gr (hF.smooth p hpU)).continuousAt continuous_fst.continuousAt
  have c2 : ContinuousAt (fun r : E × E => ⟪gr F r.1, r.1 - r.2⟫) (p, q) :=
    c1.inner (𝕜 := ℝ) (by fun_prop)
  have c3 : ⟪gr F p, p - q⟫ ≠ 0 := by
    intro h0; apply hd; rw [hk', inner_smul_left, h0, mul_zero]
  have c4 : ∀ᶠ r : E × E in 𝓝 (p, q), r.1 ∈ U :=
    continuous_fst.continuousAt.eventually (hF.op.mem_nhds hpU)
  filter_upwards [c2.eventually (isOpen_ne.mem_nhds c3), c4] with r h1 h2 hr
  obtain ⟨j, hj0, hj⟩ := hk r.1 h2 hr
  rw [hj, inner_smul_left]
  exact mul_ne_zero (by simpa using hj0) h1

lemma G_open (h : Surf S nu) (O : Set E) :
    IsOpen {q : (Pt S O) × (Pt S O) | ⟪nu q.1.1, q.1.1 - q.2.1⟫ ≠ 0} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨p, q⟩ hq
  have c : Continuous fun r : (Pt S O) × (Pt S O) => ((r.1.1, r.2.1) : E × E) := by
    fun_prop
  exact (c.continuousAt.eventually (d_open h p.2.1 hq)).mono fun r hr => hr r.1.2.1

lemma G_dense (h : Surf S nu) {O : Set E} (hO : NPl S O) :
    Dense {q : (Pt S O) × (Pt S O) | ⟪nu q.1.1, q.1.1 - q.2.1⟫ ≠ 0} := by
  rw [dense_iff_inter_open]
  rintro W hW ⟨⟨p, q⟩, hpq⟩
  have c : Continuous fun r : (Pt S O) => (p, r) := by fun_prop
  obtain ⟨U, hU, hUW⟩ := isOpen_induced_iff.1 (hW.preimage c)
  have hqU : q.1 ∈ U := by
    have : q ∈ (fun r : (Pt S O) => (p, r)) ⁻¹' W := hpq
    rw [← hUW] at this; exact this
  by_contra hcon
  refine h.nu_ne p.2.1 (hO.2 U hU ⟨q.1, q.2.1, q.2.2, hqU⟩ (nu p.1) ⟪nu p.1, p.1⟫ fun y hy hyO hyU => ?_)
  by_contra hne
  refine hcon ⟨(p, ⟨y, hy, hyO⟩), ?_, ?_⟩
  · have : (⟨y, hy, hyO⟩ : (Pt S O)) ∈ Subtype.val ⁻¹' U := hyU
    rw [hUW] at this; exact this
  · show ⟪nu p.1, p.1 - y⟫ ≠ 0
    rw [inner_sub_right]; intro h0; exact hne (by linarith)

lemma G2_open (h : Surf S nu) (O : Set E) : IsOpen (G2 S O nu) :=
  (G_open h O).inter ((G_open h O).preimage continuous_swap)

lemma G2_dense (h : Surf S nu) {O : Set E} (hO : NPl S O) : Dense (G2 S O nu) := by
  have h1 := G_dense h hO
  have h2 := h1.preimage (Homeomorph.prodComm (Pt S O) (Pt S O)).isOpenMap
  exact (h1.inter_of_isOpen_left h2 (G_open h O)).mono fun q hq => ⟨hq.1, hq.2⟩

def G3 (S O : Set E) (nu : E → E) :
    Set ((Pt S O) × (Pt S O) × (Pt S O)) :=
  {q | (q.1, q.2.1) ∈ G2 S O nu ∧ (q.1, q.2.2) ∈ G2 S O nu ∧ q.2 ∈ G2 S O nu}

lemma G3_open (h : Surf S nu) (O : Set E) : IsOpen (G3 S O nu) :=
  ((G2_open h O).preimage (by fun_prop)).inter
    (((G2_open h O).preimage (by fun_prop)).inter ((G2_open h O).preimage (by fun_prop)))

lemma G3_dense (h : Surf S nu) {O : Set E} (hO : NPl S O) : Dense (G3 S O nu) := by
  have o1 : IsOpenMap fun q : (Pt S O) × (Pt S O) × (Pt S O) =>
      (q.1, q.2.1) := IsOpenMap.id.prodMap isOpenMap_fst
  have o2 : IsOpenMap fun q : (Pt S O) × (Pt S O) × (Pt S O) =>
      (q.1, q.2.2) := IsOpenMap.id.prodMap isOpenMap_snd
  have o3 : IsOpenMap fun q : (Pt S O) × (Pt S O) × (Pt S O) =>
      q.2 := isOpenMap_snd
  exact ((G2_dense h hO).preimage o1).inter_of_isOpen_left
    (((G2_dense h hO).preimage o2).inter_of_isOpen_left ((G2_dense h hO).preimage o3)
      ((G2_open h O).preimage (by fun_prop))) ((G2_open h O).preimage (by fun_prop))

set_option maxHeartbeats 1000000 in
/-- three small patches such that all planes through them are good -/
lemma good_patches (h : Surf S nu) {O : Set E} (hO : NPl S O) {y₀ n₀ : E} (hy₀ : y₀ ∈ S)
    (hy₀O : y₀ ∈ O) (hn₀ : cr (nu y₀) n₀ ≠ 0) {Ω B : Set E} (hΩ : IsOpen Ω) (hB : IsOpen B) (hnΩ : n₀ ∈ Ω)
    (hyB : y₀ ∈ B) (htr : ∀ n ∈ Ω, ∀ y ∈ B, y ∈ S → cr (nu y) n ≠ 0) :
    ∃ (κ : ℝ) (U₀ U₁ U₂ : Set E), IsOpen U₀ ∧ IsOpen U₁ ∧ IsOpen U₂ ∧
      (S ∩ (O ∩ U₀)).Nonempty ∧ (S ∩ (O ∩ U₁)).Nonempty ∧ (S ∩ (O ∩ U₂)).Nonempty ∧
      ∀ y ∈ S ∩ (O ∩ U₀), ∀ z ∈ S ∩ (O ∩ U₁), ∀ w ∈ S ∩ (O ∩ U₂), y ∈ B ∧ z ∈ B ∧ w ∈ B ∧
        κ • cr (z - y) (w - y) ∈ Ω ∧ ⟪nu y, y - z⟫ ≠ 0 ∧ ⟪nu z, z - y⟫ ≠ 0 ∧ ⟪nu y, y - w⟫ ≠ 0 ∧
        ⟪nu w, w - y⟫ ≠ 0 ∧ ⟪nu z, z - w⟫ ≠ 0 ∧ ⟪nu w, w - z⟫ ≠ 0 := by
  -- the first pair
  let nn : E × E → E := fun q => n₀ - (⟪n₀, q.1 - q.2⟫ / ⟪q.1 - q.2, q.1 - q.2⟫) • (q.1 - q.2)
  obtain ⟨γ, d, g1, g2, g3, -, -, g6⟩ := h.arc (H := (n₀, ⟪y₀, n₀⟫)) hy₀ rfl hn₀
  have gB : ∀ᶠ t in 𝓝 (0:ℝ), γ t ∈ B ∩ O := g1.continuousAt.eventually (by
    rw [g2]; exact (hB.inter hO.1).mem_nhds ⟨hyB, hy₀O⟩)
  have gne : ∀ᶠ t in 𝓝[≠] (0:ℝ), γ t ≠ y₀ := g2 ▸ g1.eventually_ne g3
  obtain ⟨t, t1, t2, t3⟩ := (gne.and ((gB.and g6).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨t4, t5, -⟩ := t3
  simp only at t5
  set z₁ := γ t with hz₁
  have hyz : ⟪y₀ - z₁, y₀ - z₁⟫ ≠ 0 := inner_self_ne_zero.2 (sub_ne_zero.2 (Ne.symm t1))
  have cnn : ContinuousAt nn (y₀, z₁) := by
    have a1 : ContinuousAt (fun q : E × E => ⟪n₀, q.1 - q.2⟫) (y₀, z₁) := by fun_prop
    have a2 : ContinuousAt (fun q : E × E => ⟪q.1 - q.2, q.1 - q.2⟫) (y₀, z₁) := by fun_prop
    exact continuousAt_const.sub ((a1.div a2 hyz).smul (by fun_prop))
  have nn0 : nn (y₀, z₁) = n₀ := by
    have : ⟪n₀, y₀ - z₁⟫ = 0 := by
      rw [inner_sub_right, real_inner_comm, real_inner_comm z₁ n₀]; linarith
    simp only [nn, this, zero_div, zero_smul, sub_zero]
  have ev1 : ∀ᶠ q : E × E in 𝓝 (y₀, z₁), (nn q ∈ Ω ∧ q.1 ≠ q.2) ∧ q.1 ∈ B ∧ q.2 ∈ B := by
    refine ((cnn.eventually (by rw [nn0]; exact hΩ.mem_nhds hnΩ)).and ?_).and
      ((continuous_fst.continuousAt.eventually (hB.mem_nhds hyB)).and
        (continuous_snd.continuousAt.eventually (hB.mem_nhds t2.1)))
    exact (isOpen_ne_fun continuous_fst continuous_snd).mem_nhds (Ne.symm t1)
  have cpair : Continuous fun q : (Pt S O) × (Pt S O) => ((q.1.1, q.2.1) : E × E) := by fun_prop
  have ev2 : ∀ᶠ q : (Pt S O) × (Pt S O) in 𝓝 ((⟨y₀, hy₀, hy₀O⟩ : (Pt S O)), (⟨z₁, t4, t2.2⟩ : (Pt S O))),
      (nn (q.1.1, q.2.1) ∈ Ω ∧ q.1.1 ≠ q.2.1) ∧ q.1.1 ∈ B ∧ q.2.1 ∈ B :=
    (cpair.tendsto ((⟨y₀, hy₀, hy₀O⟩ : (Pt S O)), (⟨z₁, t4, t2.2⟩ : (Pt S O)))).eventually ev1
  obtain ⟨⟨y, z⟩, hG, ⟨⟨b1, b2⟩, b3, b4⟩⟩ :=(G2_dense h hO).inter_nhds_nonempty ev2
  simp only at b1 b2 b3 b4
  set n₁ := nn (y.1, z.1) with hn₁
  have hn₁z : ⟪n₁, y.1 - z.1⟫ = 0 := by
    have : ⟪y.1 - z.1, y.1 - z.1⟫ ≠ 0 := inner_self_ne_zero.2 (sub_ne_zero.2 b2)
    simp only [hn₁, nn]
    rw [inner_sub_left, inner_smul_left, conj_trivial, div_mul_cancel₀ _ this, sub_self]
  -- the third point
  obtain ⟨γ', d', k1, k2, k3, k4, k5, k6⟩ := h.arc (H := (n₁, ⟪y.1, n₁⟫)) y.2.1 rfl (htr n₁ b1 y.1 b3 y.2.1)
  simp only at k5 k6
  have hcr' : cr (z.1 - y.1) d' ≠ 0 := by
    intro h0
    have hz0 : cr d' (z.1 - y.1) = 0 := by
      have : cr d' (z.1 - y.1) = (-1:ℝ) • cr (z.1 - y.1) d' := by
        apply ext3 <;> simp only [cr0, cr1, cr2, PiLp.smul_apply, smul_eq_mul] <;> ring
      rw [this, h0, smul_zero]
    obtain ⟨j, hj⟩ := par_of_cr k3 hz0
    apply hG.1
    show ⟪nu y.1, y.1 - z.1⟫ = 0
    rw [← neg_sub z.1 y.1, hj, inner_neg_right, inner_smul_right, k4, mul_zero, neg_zero]
  have hcrd : HasDerivAt (fun t => cr (z.1 - y.1) (γ' t - y.1)) (cr (z.1 - y.1) d') 0 :=
    (LinearMap.toContinuousLinearMap (E := E) (F' := E)
      { toFun := cr (z.1 - y.1)
        map_add' := fun x y => by
          apply ext3 <;> simp only [cr0, cr1, cr2, PiLp.add_apply] <;> ring
        map_smul' := fun c x => by
          apply ext3 <;> simp only [cr0, cr1, cr2, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply] <;>
            ring }).hasFDerivAt.comp_hasDerivAt (0:ℝ) (k1.sub_const y.1)
  have e0 : cr (z.1 - y.1) (γ' 0 - y.1) = 0 := by
    rw [k2, sub_self]; apply ext3 <;> simp only [cr0, cr1, cr2, PiLp.zero_apply] <;> ring
  have gne' : ∀ᶠ t in 𝓝[≠] (0:ℝ), cr (z.1 - y.1) (γ' t - y.1) ≠ 0 := hcrd.eventually_ne hcr'
  have gB' : ∀ᶠ t in 𝓝 (0:ℝ), γ' t ∈ B ∩ O := k1.continuousAt.eventually (by
    rw [k2]; exact (hB.inter hO.1).mem_nhds ⟨b3, y.2.2⟩)
  obtain ⟨t', s1, s2, s3, s4, -⟩ := (gne'.and ((gB'.and k6).filter_mono nhdsWithin_le_nhds)).exists
  set w₁ := γ' t' with hw₁
  have hn₁0 : n₁ ≠ 0 := by
    intro h0
    apply htr n₁ b1 y.1 b3 y.2.1
    rw [h0]; apply ext3 <;> simp only [cr0, cr1, cr2, PiLp.zero_apply] <;> ring
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ • cr (z.1 - y.1) (w₁ - y.1) = n₁ := by
    have e1 := cr_expand (z.1 - y.1) (w₁ - y.1) n₁
    have e2 : ⟪n₁, z.1 - y.1⟫ = 0 := by rw [← neg_sub, inner_neg_right, hn₁z, neg_zero]
    have e3 : ⟪n₁, w₁ - y.1⟫ = 0 := by
      rw [inner_sub_right, real_inner_comm, real_inner_comm y.1 n₁]; linarith
    rw [e2, e3] at e1
    simp only [zero_mul, sub_zero, zero_smul, add_zero] at e1
    have cc : ⟪cr (z.1 - y.1) (w₁ - y.1), cr (z.1 - y.1) (w₁ - y.1)⟫ ≠ 0 := inner_self_ne_zero.2 s1
    refine ⟨⟪cr (z.1 - y.1) (w₁ - y.1), cr (z.1 - y.1) (w₁ - y.1)⟫⁻¹ *
      ⟪n₁, cr (z.1 - y.1) (w₁ - y.1)⟫, ?_⟩
    rw [mul_smul, ← e1, smul_smul, inv_mul_cancel₀ cc, one_smul]
  have cT : Continuous fun q : (Pt S O) × (Pt S O) × (Pt S O) => κ • cr (q.2.1.1 - q.1.1) (q.2.2.1 - q.1.1) :=
    (cr_cont.comp (f := fun q : (Pt S O) × (Pt S O) × (Pt S O) => ((q.2.1.1 - q.1.1, q.2.2.1 - q.1.1) : E × E))
      (by fun_prop)).const_smul κ
  have cB : ∀ {f : (Pt S O) × (Pt S O) × (Pt S O) → E}, Continuous f → IsOpen {q | f q ∈ B} := fun hf => hB.preimage hf
  let T : Set ((Pt S O) × (Pt S O) × (Pt S O)) := {q | κ • cr (q.2.1.1 - q.1.1) (q.2.2.1 - q.1.1) ∈ Ω} ∩
    ({q | q.1.1 ∈ B} ∩ ({q | q.2.1.1 ∈ B} ∩ {q | q.2.2.1 ∈ B}))
  have hT : IsOpen T := (hΩ.preimage cT).inter ((cB (by fun_prop)).inter
    ((cB (by fun_prop)).inter (cB (by fun_prop))))
  have hTne : T.Nonempty := ⟨(y, z, ⟨w₁, s3, s2.2⟩), by
    refine ⟨?_, b3, b4, s2.1⟩
    show κ • cr (z.1 - y.1) (w₁ - y.1) ∈ Ω
    rw [hκ]; exact b1⟩
  obtain ⟨q, hqT, hqG⟩ := (G3_dense h hO).inter_open_nonempty T hT hTne
  have hTG : IsOpen (T ∩ G3 S O nu) := hT.inter (G3_open h O)
  obtain ⟨A₀, A₁₂, a1, a2, a3, a4, a5⟩ := isOpen_prod_iff.1 hTG q.1 q.2 ⟨hqT, hqG⟩
  obtain ⟨A₁, A₂, a6, a7, a8, a9, a10⟩ := isOpen_prod_iff.1 a2 q.2.1 q.2.2 a4
  obtain ⟨U₀, hU₀, r0⟩ := isOpen_induced_iff.1 a1
  obtain ⟨U₁, hU₁, r1⟩ := isOpen_induced_iff.1 a6
  obtain ⟨U₂, hU₂, r2⟩ := isOpen_induced_iff.1 a7
  refine ⟨κ, U₀, U₁, U₂, hU₀, hU₁, hU₂, ⟨q.1.1, q.1.2.1, q.1.2.2, ?_⟩, ⟨q.2.1.1, q.2.1.2.1, q.2.1.2.2, ?_⟩,
    ⟨q.2.2.1, q.2.2.2.1, q.2.2.2.2, ?_⟩, ?_⟩
  · rw [← r0] at a3; exact a3
  · rw [← r1] at a8; exact a8
  · rw [← r2] at a9; exact a9
  · rintro y ⟨hy, hyO, hyU⟩ z ⟨hz, hzO, hzU⟩ w ⟨hw, hwO, hwU⟩
    have m0 : (⟨y, hy, hyO⟩ : (Pt S O)) ∈ A₀ := by rw [← r0]; exact hyU
    have m1 : (⟨z, hz, hzO⟩ : (Pt S O)) ∈ A₁ := by rw [← r1]; exact hzU
    have m2 : (⟨w, hw, hwO⟩ : (Pt S O)) ∈ A₂ := by rw [← r2]; exact hwU
    obtain ⟨⟨f1, f2, f3, f4⟩, ⟨f5, f6⟩, ⟨f7, f8⟩, f9, f10⟩ := a5 (Set.mk_mem_prod m0 (a10 (Set.mk_mem_prod m1 m2)))
    exact ⟨f2, f3, f4, f1, f5, f6, f7, f8, f9, f10⟩
end Sol
namespace Sol
variable {S : Set E} {nu : E → E}

lemma persist_ex (h : Surf S nu) {U : Set E} (hU : IsOpen U) {p : E} {H₀ : E × ℝ} (hp : p ∈ S)
    (hpU : p ∈ U) (hH : ⟪p, H₀.1⟫ = H₀.2) (hn : cr (nu p) H₀.1 ≠ 0) :
    ∀ᶠ H in 𝓝 H₀, ∃ y ∈ S, y ∈ U ∧ ⟪y, H.1⟫ = H.2 ∧ cr (nu y) H.1 ≠ 0 := by
  obtain ⟨y, h1, h2, h3⟩ := h.persist hp hH hn
  have h4 : ∀ᶠ H in 𝓝 H₀, y H ∈ U := h1.continuousAt.eventually (by rw [h2]; exact hU.mem_nhds hpU)
  filter_upwards [h3, h4] with H a b
  exact ⟨y H, a.1, b, a.2.1, a.2.2⟩

lemma zero_of_ev {u n₀ : E} (h : ∀ᶠ n in 𝓝 n₀, ⟪u, n⟫ = 0) : u = 0 := by
  have h1 : HasFDerivAt (fun n : E => ⟪u, n⟫) (innerSL ℝ u) n₀ := (innerSL ℝ u).hasFDerivAt
  have h2 := h1.unique ((hasFDerivAt_const (0:ℝ) n₀).congr_of_eventuallyEq h)
  have h3 := congrArg (fun L : E →L[ℝ] ℝ => L u) h2
  simp only [innerSL_apply_apply] at h3
  exact inner_self_eq_zero.1 (h3.trans (by simp))

lemma cr_tri (a b n : E) : ⟪cr a b, n⟫ = -⟪b, cr a n⟫ := by
  simp only [inner3, cr0, cr1, cr2]; ring

set_option maxHeartbeats 1000000 in
/-- conics on an open family of sections come from one quadric -/
theorem conic_Q (h : Surf S nu) {O : Set E} (hO : NPl S O) {V : Set (E × ℝ)} (hV : IsOpen V)
    (hcon : ∀ H ∈ V, Conic S nu H) {H₀ : E × ℝ} (hH₀ : H₀ ∈ V) {y₀ : E} (hy₀ : y₀ ∈ S) (hy₀O : y₀ ∈ O)
    (hyH : ⟪y₀, H₀.1⟫ = H₀.2) (hn₀ : cr (nu y₀) H₀.1 ≠ 0) :
    ∃ H₂ ∈ V, ∃ (ε : ℝ) (M : E →L[ℝ] E) (b : E), 0 < ε ∧ (∀ x y, ⟪M x, y⟫ = ⟪x, M y⟫) ∧
      ¬ (M = 0 ∧ b = 0) ∧ ∀ y ∈ S, |⟪y, H₂.1⟫ - H₂.2| < ε → cr (nu y) (M y + b) = 0 := by
  have ev1 := arc_id h hy₀ hn₀
  have ev2 : ∀ᶠ q : E × E in 𝓝 (H₀.1, y₀), ((q.1, ⟪q.2, q.1⟫) : E × ℝ) ∈ V := by
    have c : Continuous fun q : E × E => ((q.1, ⟪q.2, q.1⟫) : E × ℝ) := by fun_prop
    refine (c.tendsto (H₀.1, y₀)).eventually (hV.mem_nhds ?_)
    show ((H₀.1, ⟪y₀, H₀.1⟫) : E × ℝ) ∈ V
    rw [hyH]; exact hH₀
  obtain ⟨Ω₁, BB, o1, m1, o2, m2, s1⟩ := mem_nhds_prod_iff'.1 ev1
  obtain ⟨B₁, B₂, o3, m3, o4, m4, s2⟩ := mem_nhds_prod_iff'.1 (o2.mem_nhds m2)
  obtain ⟨Ω₂, B₃, o5, m5, o6, m6, s3⟩ := mem_nhds_prod_iff'.1 (ev2.and (h.trans_open hy₀ hn₀))
  have qA : ∀ n ∈ Ω₁ ∩ Ω₂, ∀ y ∈ B₁ ∩ (B₂ ∩ B₃), ∀ z ∈ B₁ ∩ (B₂ ∩ B₃), _ := fun n hn y hy z hz =>
    s1 (Set.mk_mem_prod hn.1 (s2 (Set.mk_mem_prod hy.1 hz.2.1)))
  have qB : ∀ n ∈ Ω₁ ∩ Ω₂, ∀ y ∈ B₁ ∩ (B₂ ∩ B₃), _ := fun n hn y hy =>
    s3 (Set.mk_mem_prod hn.2 hy.2.2)
  set Ω := Ω₁ ∩ Ω₂ with hΩ
  set B := B₁ ∩ (B₂ ∩ B₃) with hB
  have htr : ∀ n ∈ Ω, ∀ y ∈ B, y ∈ S → cr (nu y) n ≠ 0 := fun n hn y hy hyS => (qB n hn y hy).2 hyS
  obtain ⟨κ, U₀, U₁, U₂, u0, u1, u2, ne0, ne1, ne2, hg⟩ := good_patches h hO hy₀ hy₀O hn₀
    (o1.inter o5) (o3.inter (o4.inter o6)) ⟨m1, m5⟩ ⟨m3, m4, m6⟩ htr
  have crz : ∀ n : E, cr n 0 = 0 := fun n => by
    apply ext3 <;> simp only [cr0, cr1, cr2, PiLp.zero_apply] <;> ring
  -- the factors of the section conics
  have key : ∀ n ∈ Ω, ∀ y ∈ S ∩ (O ∩ U₀), ∀ z ∈ S ∩ (O ∩ U₁), ∀ w ∈ S ∩ (O ∩ U₂),
      ⟪z, n⟫ = ⟪y, n⟫ → ⟪w, n⟫ = ⟪y, n⟫ → n ≠ 0 ∧ cr (z - y) (w - y) ≠ 0 ∧
      ∃ (M : E →L[ℝ] E) (b : E), (∀ x ∈ S, ⟪x, n⟫ = ⟪y, n⟫ → cr (nu x) n ≠ 0 → ∀ e, ⟪nu x, e⟫ = 0 →
        ⟪e, n⟫ = 0 → ⟪M x + b, e⟫ = 0) ∧
      ∃ a c d : ℝ, a ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧ (∀ e, ⟪e, n⟫ = 0 → ⟪M y + b, e⟫ = a * ⟪nu y, e⟫) ∧
      (∀ e, ⟪e, n⟫ = 0 → ⟪M z + b, e⟫ = c * ⟪nu z, e⟫) ∧
      (∀ e, ⟪e, n⟫ = 0 → ⟪M w + b, e⟫ = d * ⟪nu w, e⟫) ∧
      a * ⟪nu y, y - z⟫ = c * ⟪nu z, z - y⟫ ∧ a * ⟪nu y, y - w⟫ = d * ⟪nu w, w - y⟫ ∧
      c * ⟪nu z, z - w⟫ = d * ⟪nu w, w - z⟫ := by
    intro n hn y hy z hz w hw e1 e2
    obtain ⟨hyB, hzB, hwB, hκ, d1, d2, d3, d4, d5, d6⟩ := hg y hy z hz w hw
    have hn0 : n ≠ 0 := by
      intro h0; apply htr n hn y hyB hy.1; rw [h0, crz]
    have hc0 : cr (z - y) (w - y) ≠ 0 := by
      intro h0; apply htr _ hκ y hyB hy.1; rw [h0, smul_zero, crz]
    obtain ⟨M, b, hM, hnd, ht⟩ := hcon _ (qB n hn y hyB).1
    simp only at hnd ht
    refine ⟨hn0, hc0, M, b, ht, ?_⟩
    have a1 := qA n hn y hyB z hzB hy.1 hz.1 e1.symm M b hM ht
    have a2 := qA n hn y hyB w hwB hy.1 hw.1 e2.symm M b hM ht
    have a3 := qA n hn z hzB w hwB hz.1 hw.1 (e1.trans e2.symm) M b hM (by
      simp only; rw [e1]; exact ht)
    exact tri hnd hn0 hc0 e1 e2 (htr n hn y hyB hy.1) (htr n hn z hzB hz.1) (htr n hn w hwB hw.1)
      (ht y hy.1 rfl (htr n hn y hyB hy.1)) (ht z hz.1 e1 (htr n hn z hzB hz.1))
      (ht w hw.1 e2 (htr n hn w hwB hw.1)) a1 a2 a3 d1 d2 d3 d4 d5 d6
  have onpl : ∀ y z w : E, ⟪z, κ • cr (z - y) (w - y)⟫ = ⟪y, κ • cr (z - y) (w - y)⟫ ∧
      ⟪w, κ • cr (z - y) (w - y)⟫ = ⟪y, κ • cr (z - y) (w - y)⟫ := by
    intro y z w
    constructor
    · rw [← sub_eq_zero, ← inner_sub_left, inner_smul_right, cr_perp_left, mul_zero]
    · rw [← sub_eq_zero, ← inner_sub_left, inner_smul_right, cr_perp_right, mul_zero]
  obtain ⟨y₂, hy₂⟩ := ne0
  obtain ⟨z₂, hz₂⟩ := ne1
  obtain ⟨w₂, hw₂⟩ := ne2
  obtain ⟨r₀, r₁, r₂, n0, n1, n2, r01, r02, r12⟩ := cocycle (D := fun p q => ⟪nu p, p - q⟫) hy₂ hz₂ hw₂
    (fun y hy z hz w hw => (hg y hy z hz w hw).2.2.2.2) (fun y hy z hz w hw => by
      obtain ⟨-, -, M, b, -, a, c, d, a0, c0, d0, -, -, -, e1, e2, e3⟩ :=
        key _ (hg y hy z hz w hw).2.2.2.1 y hy z hz w hw (onpl y z w).1 (onpl y z w).2
      exact ⟨a, c, d, a0, c0, d0, e1, e2, e3⟩)
  have sp : ∀ U, IsOpen U → (S ∩ (O ∩ U)).Nonempty → Sp (S ∩ (O ∩ U)) := fun U hU hne N c hc =>
    hO.2 U hU hne N c fun y hy hyO hyU => hc y ⟨hy, hyO, hyU⟩
  have comb : ∀ (r r' : ℝ) (y z : E), r * ⟪nu y, y - z⟫ = r' * ⟪nu z, z - y⟫ →
      ⟪r • nu y + r' • nu z, y - z⟫ = 0 := by
    intro r r' y z e
    have : ⟪nu z, y - z⟫ = -⟪nu z, z - y⟫ := by rw [inner_sub_right, inner_sub_right]; ring
    rw [inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial, this]; linarith
  obtain ⟨M, b, hM, f0, f1, f2⟩ := la_main (sp U₀ u0 ⟨_, hy₂⟩) (sp U₁ u1 ⟨_, hz₂⟩) (sp U₂ u2 ⟨_, hw₂⟩)
    (a₀ := fun y => r₀ y • nu y) (a₁ := fun y => r₁ y • nu y) (a₂ := fun y => r₂ y • nu y)
    (fun y hy z hz => comb _ _ y z (r01 y hy z hz)) (fun y hy z hz => comb _ _ y z (r02 y hy z hz))
    (fun y hy z hz => comb _ _ y z (r12 y hy z hz))
  obtain ⟨hyB, hzB, hwB, hκ, -⟩ := hg y₂ hy₂ z₂ hz₂ w₂ hw₂
  obtain ⟨e1, e2⟩ := onpl y₂ z₂ w₂
  set n₂ := κ • cr (z₂ - y₂) (w₂ - y₂) with hn₂
  have p0 := persist_ex h (hO.1.inter u0) (H₀ := (n₂, ⟪y₂, n₂⟫)) hy₂.1 hy₂.2 rfl (htr n₂ hκ y₂ hyB hy₂.1)
  have p1 := persist_ex h (hO.1.inter u1) (H₀ := (n₂, ⟪y₂, n₂⟫)) hz₂.1 hz₂.2 e1 (htr n₂ hκ z₂ hzB hz₂.1)
  have p2 := persist_ex h (hO.1.inter u2) (H₀ := (n₂, ⟪y₂, n₂⟫)) hw₂.1 hw₂.2 e2 (htr n₂ hκ w₂ hwB hw₂.1)
  have p3 : ∀ᶠ H : E × ℝ in 𝓝 (n₂, ⟪y₂, n₂⟫), H.1 ∈ Ω :=
    continuous_fst.continuousAt.eventually ((o1.inter o5).mem_nhds hκ)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (p3.and (p0.and (p1.and p2)))
  refine ⟨(n₂, ⟪y₂, n₂⟫), (qB n₂ hκ y₂ hyB).1, δ, M, b, hδ, hM, ?_, ?_⟩
  · rintro ⟨k1, k2⟩
    have := f0 y₂ hy₂
    simp only [k1, k2, add_zero] at this
    exact (smul_ne_zero (n0 y₂ hy₂) (h.nu_ne hy₂.1)) (this.trans (by simp))
  · intro x hx hxd
    simp only at hxd
    refine zero_of_ev (n₀ := n₂) ?_
    have cx : Continuous fun n : E => ((n, ⟪x, n⟫) : E × ℝ) := by fun_prop
    have ex : ∀ᶠ n in 𝓝 n₂, dist ((n, ⟪x, n⟫) : E × ℝ) (n₂, ⟪y₂, n₂⟫) < δ := by
      refine (cx.tendsto n₂).eventually (Metric.isOpen_ball.mem_nhds ?_)
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq]
      exact max_lt hδ hxd
    filter_upwards [ex] with n hn
    obtain ⟨g1, ⟨y, y1, y2, y3, -⟩, ⟨z, z1, z2, z3, -⟩, ⟨w, w1, w2, w3, -⟩⟩ := hball hn
    simp only at g1 y3 z3 w3
    have hy : y ∈ S ∩ (O ∩ U₀) := ⟨y1, y2⟩
    have hz : z ∈ S ∩ (O ∩ U₁) := ⟨z1, z2⟩
    have hw : w ∈ S ∩ (O ∩ U₂) := ⟨w1, w2⟩
    obtain ⟨hn0, hc0, M', b', ht, a, c, d, a0, c0, d0, t1, t2, t3, l1, l2, l3⟩ :=
      key n g1 y hy z hz w hw (z3.trans y3.symm) (w3.trans y3.symm)
    obtain ⟨-, -, -, -, -, D1, -, D2, -, -⟩ := hg y hy z hz w hw
    rw [cr_tri, neg_eq_zero]
    by_cases hcx : cr (nu x) n = 0
    · rw [hcx, inner_zero_right]
    have q1 : c * r₀ y = a * r₁ z := by
      have := r01 y hy z hz
      apply mul_right_cancel₀ D1
      linear_combination (-(r₀ y)) * l1 + a * this
    have q2 : d * r₀ y = a * r₂ w := by
      have := r02 y hy w hw
      apply mul_right_cancel₀ D2
      linear_combination (-(r₀ y)) * l2 + a * this
    have E1 : ∀ p e, ⟪(r₀ y • M' - a • M) p + (r₀ y • b' - a • b), e⟫ =
        r₀ y * ⟪M' p + b', e⟫ - a * ⟪M p + b, e⟫ := by
      intro p e
      simp only [_root_.sub_apply, _root_.smul_apply, inner_add_left,
        inner_sub_left, inner_smul_left, conj_trivial]
      ring
    have he : ⟪cr (nu x) n, n⟫ = 0 := by rw [real_inner_comm]; exact cr_perp_right _ _
    have fin := aff_three (M := r₀ y • M' - a • M) (b := r₀ y • b' - a • b) hn0 hc0 (z3.trans y3.symm)
      (w3.trans y3.symm)
      (fun e he => by rw [E1, t1 e he, ← f0 y hy, inner_smul_left, conj_trivial]; ring)
      (fun e he => by
        rw [E1, t2 e he, ← f1 z hz, inner_smul_left, conj_trivial]
        linear_combination ⟪nu z, e⟫ * q1)
      (fun e he => by
        rw [E1, t3 e he, ← f2 w hw, inner_smul_left, conj_trivial]
        linear_combination ⟪nu w, e⟫ * q2) x y3.symm _ he
    rw [E1, ht x hx y3.symm hcx _ (cr_perp_left _ _) he, mul_zero, zero_sub, neg_eq_zero] at fin
    exact (mul_eq_zero.1 fin).resolve_left a0
end Sol
namespace Sol
variable {S : Set E} {nu : E → E}

/-- a rotation field is tangent to the part of the surface in `U` -/
def RotOn (S : Set E) (nu : E → E) (U : Set E) (l a : E) : Prop :=
  l ≠ 0 ∧ ∀ y ∈ S, y ∈ U → ⟪nu y, cr l (y - a)⟫ = 0

/-- the part of the surface in `U` lies on level sets of one quadratic function -/
def QOn (S : Set E) (nu : E → E) (U : Set E) (M : E →L[ℝ] E) (b : E) : Prop :=
  (∀ x y, ⟪M x, y⟫ = ⟪x, M y⟫) ∧ ¬ (M = 0 ∧ b = 0) ∧ ∀ y ∈ S, y ∈ U → cr (nu y) (M y + b) = 0

def slab (H : E × ℝ) (ε : ℝ) : Set E := {y | |⟪y, H.1⟫ - H.2| < ε}

lemma slab_open (H : E × ℝ) (ε : ℝ) : IsOpen (slab H ε) :=
  isOpen_lt (by fun_prop) continuous_const

set_option maxHeartbeats 1000000 in
/-- every open family of planes contains a plane with a good slab -/
lemma local_claim (h : Surf S nu) (hsym : ∀ H : E × ℝ, H.1 ≠ 0 → ∃ p, Sym S nu H p) {O : Set E}
    (hO : NPl S O) {W : Set (E × ℝ)} (hW : IsOpen W) (hne : W.Nonempty)
    (hmeet : ∀ H ∈ W, ∃ y ∈ S, y ∈ O ∧ ⟪y, H.1⟫ = H.2 ∧ cr (nu y) H.1 ≠ 0) :
    ∃ H₀ ∈ W, ∃ ε > 0, (∃ l a, RotOn S nu (slab H₀ ε) l a) ∨ ∃ M b, QOn S nu (slab H₀ ε) M b := by
  have hn : ∀ H ∈ W, H.1 ≠ 0 := by
    intro H hH h0
    obtain ⟨y, -, -, -, hc⟩ := hmeet H hH
    apply hc; rw [h0]; apply ext3 <;> simp only [cr0, cr1, cr2, PiLp.zero_apply] <;> ring
  have fromConic : ∀ V ⊆ W, IsOpen V → V.Nonempty → (∀ H ∈ V, Conic S nu H) →
      ∃ H₀ ∈ W, ∃ ε > 0, (∃ l a, RotOn S nu (slab H₀ ε) l a) ∨ ∃ M b, QOn S nu (slab H₀ ε) M b := by
    intro V hVW hV hVne hcon
    obtain ⟨H, hH⟩ := hVne
    obtain ⟨y, y1, y2, y3, y4⟩ := hmeet H (hVW hH)
    obtain ⟨H₂, h2, ε, M, b, e1, e2, e3, e4⟩ := conic_Q h hO hV hcon hH y1 y2 y3 y4
    exact ⟨H₂, hVW h2, ε, e1, Or.inr ⟨M, b, e2, e3, fun y hy hs => e4 y hy hs⟩⟩
  obtain ⟨V, hVW, hV, hVne, hd | ⟨φ, p1, p2, p3⟩⟩ := select h hsym hW hne hn
  · refine fromConic V hVW hV hVne fun H hH => ?_
    obtain ⟨p, q1, q2, q3⟩ := hd H hH
    exact conic_of_deg (hn H (hVW hH)) q1 q2 q3
  · have hM : Mir S nu V φ := ⟨hV, fun H hH => hn H (hVW hH), p1, p2⟩
    have hT := hM.vc_zero h p3 fun H hH => by
      obtain ⟨y, y1, -, y3, -⟩ := hmeet H (hVW hH)
      exact ⟨y, y1, y3⟩
    by_cases hc : ∀ H ∈ V, mc φ H = 0
    · obtain ⟨H, hH⟩ := hVne
      obtain ⟨l, a, ε, e1, e2, e3⟩ := hM.rot h hT hc hH
      exact ⟨H, hVW hH, ε, e2, Or.inl ⟨l, a, e1, fun y hy hs => e3 y hy hs⟩⟩
    · push Not at hc
      obtain ⟨H, hH, hHc⟩ := hc
      have ev : ∀ᶠ G in 𝓝 H, mc φ G ≠ 0 ∧ G ∈ V :=
        ((hM.sc hH).continuousAt.eventually_ne hHc).and (hV.mem_nhds hH)
      obtain ⟨V', v1, v2, v3⟩ := eventually_nhds_iff.1 ev
      exact fromConic V' (fun G hG => hVW (v1 G hG).2) v2 ⟨H, v3⟩ fun G hG =>
        hM.conic h (v1 G hG).2 (hT G (v1 G hG).2) (v1 G hG).1

set_option maxHeartbeats 1000000 in
/-- an open family of planes that all meet three given patches -/
lemma three_patches (h : Surf S nu) {O A₁ A₂ : Set E} (hO : NPl S O) (hne : (S ∩ O).Nonempty)
    (hA₁ : IsOpen A₁) (hA₂ : IsOpen A₂) (n1 : (S ∩ A₁).Nonempty) (n2 : (S ∩ A₂).Nonempty) :
    ∃ W : Set (E × ℝ), IsOpen W ∧ W.Nonempty ∧ ∀ H ∈ W,
      (∃ y ∈ S, y ∈ O ∧ ⟪y, H.1⟫ = H.2 ∧ cr (nu y) H.1 ≠ 0) ∧
      (∃ y ∈ S, y ∈ A₁ ∧ ⟪y, H.1⟫ = H.2 ∧ cr (nu y) H.1 ≠ 0) ∧
      ∃ y ∈ S, y ∈ A₂ ∧ ⟪y, H.1⟫ = H.2 ∧ cr (nu y) H.1 ≠ 0 := by
  obtain ⟨q₁, q1, q1A⟩ := n1
  obtain ⟨q₂, q2, q2A, q12⟩ : ∃ q₂ ∈ S, q₂ ∈ A₂ ∧ q₂ ≠ q₁ := by
    obtain ⟨q, hq, hqA⟩ := n2
    by_cases hqq : q = q₁
    · obtain ⟨u, hu⟩ := exists_trans (h.nu_ne hq)
      obtain ⟨γ, g1, g2, g3⟩ := h.curve hq (cr_perp_left (nu q) u)
      have e1 : ∀ᶠ t in 𝓝[≠] (0:ℝ), γ t ≠ q := g2 ▸ g1.eventually_ne hu
      have e2 : ∀ᶠ t in 𝓝 (0:ℝ), γ t ∈ A₂ := g1.continuousAt.eventually (by
        rw [g2]; exact hA₂.mem_nhds hqA)
      obtain ⟨t, t1, t2, t3⟩ := (e1.and ((e2.and g3).filter_mono nhdsWithin_le_nhds)).exists
      exact ⟨γ t, t3, t2, hqq ▸ t1⟩
    · exact ⟨q, hq, hqA, hqq⟩
  have hd0 : q₂ - q₁ ≠ 0 := sub_ne_zero.2 q12
  obtain ⟨u', hu'⟩ := exists_trans hd0
  set u := cr (q₂ - q₁) u' with hu
  have pert : ∀ (N : E) (c : ℝ) (U : Set E), N ≠ 0 → IsOpen U → (S ∩ (O ∩ U)).Nonempty →
      ∃ U' ⊆ U, IsOpen U' ∧ (S ∩ (O ∩ U')).Nonempty ∧ ∀ y ∈ U', ⟪N, y⟫ ≠ c := by
    intro N c U hN hU hUne
    refine ⟨U ∩ {y | ⟪N, y⟫ ≠ c}, inter_subset_left, hU.inter ?_, ?_, fun y hy => hy.2⟩
    · have : Continuous fun y : E => ⟪N, y⟫ := by fun_prop
      exact isOpen_ne.preimage this
    · by_contra hcon
      refine hN (hO.2 U hU hUne N c fun y hy hyO hyU => ?_)
      by_contra hc
      exact hcon ⟨y, hy, hyO, hyU, hc⟩
  obtain ⟨y', hy', hy'O⟩ := hne
  obtain ⟨U₁, -, o1, e1, f1⟩ := pert (nu q₁) ⟪nu q₁, q₁⟫ univ (h.nu_ne q1) isOpen_univ
    ⟨y', hy', hy'O, mem_univ _⟩
  obtain ⟨U₂, s2, o2, e2, f2⟩ := pert (nu q₂) ⟪nu q₂, q₂⟫ U₁ (h.nu_ne q2) o1 e1
  obtain ⟨U₃, s3, o3, ⟨p₀, hp, hpO, hpU⟩, f3⟩ := pert u ⟪u, q₁⟫ U₂ hu' o2 e2
  have g3 := f3 p₀ hpU
  have g2 := f2 p₀ (s3 hpU)
  have g1 := f1 p₀ (s2 (s3 hpU))
  set n := cr (q₁ - p₀) (q₂ - p₀) with hn
  have crs : ∀ a b : E, cr a b = 0 → cr b a = 0 := by
    intro a b hab
    have : cr b a = (-1:ℝ) • cr a b := by
      apply ext3 <;> simp only [cr0, cr1, cr2, PiLp.smul_apply, smul_eq_mul] <;> ring
    rw [this, hab, smul_zero]
  have hn0 : n ≠ 0 := by
    intro h0
    have : cr (q₂ - q₁) (q₁ - p₀) = 0 := by
      apply crs
      rw [← h0, hn]
      apply ext3 <;> simp only [cr0, cr1, cr2, PiLp.sub_apply] <;> ring
    obtain ⟨k, hk⟩ := par_of_cr hd0 this
    apply g3
    have e : ⟪u, q₁ - p₀⟫ = 0 := by
      rw [hk, inner_smul_right, real_inner_comm, hu, cr_perp_left, mul_zero]
    rw [inner_sub_right] at e; linarith
  have p1 : ⟪n, q₁ - p₀⟫ = 0 := by rw [real_inner_comm]; exact cr_perp_left _ _
  have p2 : ⟪n, q₂ - p₀⟫ = 0 := by rw [real_inner_comm]; exact cr_perp_right _ _
  have tr : ∀ q ∈ S, ⟪n, q - p₀⟫ = 0 → ⟪nu q, p₀⟫ ≠ ⟪nu q, q⟫ → cr (nu q) n ≠ 0 := by
    intro q hq e1 e2 h0
    obtain ⟨k, hk⟩ := par_of_cr hn0 (crs _ _ h0)
    apply e2
    have : ⟪nu q, q - p₀⟫ = 0 := by rw [hk, inner_smul_left, e1, mul_zero]
    rw [inner_sub_right] at this; linarith
  have on : ∀ q, ⟪n, q - p₀⟫ = 0 → ⟪q, n⟫ = ⟪p₀, n⟫ := by
    intro q hq
    rw [real_inner_comm, inner_sub_left] at hq; linarith
  have r1 := persist_ex h hA₁ (H₀ := (n, ⟪p₀, n⟫)) q1 q1A (on _ p1) (tr q₁ q1 p1 g1)
  have r2 := persist_ex h hA₂ (H₀ := (n, ⟪p₀, n⟫)) q2 q2A (on _ p2) (tr q₂ q2 p2 g2)
  obtain ⟨m, hm⟩ := exists_trans (h.nu_ne hp)
  have c1 : Continuous fun t : ℝ => ((n + t • m, ⟪p₀, n + t • m⟫) : E × ℝ) := by fun_prop
  have r3 := (c1.tendsto (0:ℝ)).eventually (by
    simp only [zero_smul, add_zero]
    exact (r1.and r2).eventually_nhds)
  obtain ⟨t, ht1, ht2⟩ : ∃ t : ℝ, cr (nu p₀) (n + t • m) ≠ 0 ∧ ∀ᶠ H : E × ℝ in
      𝓝 (n + t • m, ⟪p₀, n + t • m⟫), (∃ y ∈ S, y ∈ A₁ ∧ ⟪y, H.1⟫ = H.2 ∧ cr (nu y) H.1 ≠ 0) ∧
        ∃ y ∈ S, y ∈ A₂ ∧ ⟪y, H.1⟫ = H.2 ∧ cr (nu y) H.1 ≠ 0 := by
    have lin : ∀ t : ℝ, cr (nu p₀) (n + t • m) = cr (nu p₀) n + t • cr (nu p₀) m := by
      intro t
      apply ext3 <;> simp only [cr0, cr1, cr2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
    by_cases h0 : cr (nu p₀) n = 0
    · have : ∀ᶠ t in 𝓝[≠] (0:ℝ), t ≠ 0 := eventually_mem_nhdsWithin
      obtain ⟨t, t1, t2⟩ := (this.and (r3.filter_mono nhdsWithin_le_nhds)).exists
      exact ⟨t, by rw [lin, h0, zero_add]; exact smul_ne_zero t1 hm, t2⟩
    · exact ⟨0, by rw [lin, zero_smul, add_zero]; exact h0, r3.self_of_nhds⟩
  have r4 := persist_ex h hO.1 (H₀ := (n + t • m, ⟪p₀, n + t • m⟫)) hp hpO rfl ht1
  obtain ⟨W, w1, w2, w3⟩ := eventually_nhds_iff.1 (r4.and ht2)
  exact ⟨W, w2, ⟨_, w3⟩, w1⟩

/-- three patches are linked by one slab with a rotation or a quadric -/
lemma tri_patch (h : Surf S nu) (hsym : ∀ H : E × ℝ, H.1 ≠ 0 → ∃ p, Sym S nu H p) {O A₁ A₂ : Set E}
    (hO : NPl S O) (hne : (S ∩ O).Nonempty)
    (hA₁ : IsOpen A₁) (hA₂ : IsOpen A₂) (n1 : (S ∩ A₁).Nonempty) (n2 : (S ∩ A₂).Nonempty) :
    ∃ T : Set E, IsOpen T ∧ (S ∩ (O ∩ T)).Nonempty ∧ (S ∩ (A₁ ∩ T)).Nonempty ∧
      (S ∩ (A₂ ∩ T)).Nonempty ∧ ((∃ l a, RotOn S nu T l a) ∨ ∃ M b, QOn S nu T M b) := by
  obtain ⟨W, w1, w2, w3⟩ := three_patches h hO hne hA₁ hA₂ n1 n2
  obtain ⟨H, hH, ε, hε, hc⟩ := local_claim h hsym hO w1 w2 fun H hH => (w3 H hH).1
  have sl : ∀ y : E, ⟪y, H.1⟫ = H.2 → y ∈ slab H ε := fun y hy => by
    show |⟪y, H.1⟫ - H.2| < ε
    rw [hy, sub_self, abs_zero]; exact hε
  obtain ⟨⟨y, y1, y2, y3, -⟩, ⟨z, z1, z2, z3, -⟩, ⟨w, w1, w2, w3, -⟩⟩ := w3 H hH
  exact ⟨slab H ε, slab_open H ε, ⟨y, y1, y2, sl y y3⟩, ⟨z, z1, z2, sl z z3⟩, ⟨w, w1, w2, sl w w3⟩, hc⟩

lemma rot_tan {U : Set E} {l a : E} (hr : RotOn S nu U l a) : TanK S nu U l (-cr l a) := by
  intro y hy hyU
  have := hr.2 y hy hyU
  rw [← this]; congr 1
  apply ext3 <;> simp only [cr0, cr1, cr2, PiLp.add_apply, PiLp.neg_apply, PiLp.sub_apply] <;> ring

set_option maxHeartbeats 1000000 in
/-- if no quadric can link the patches `O` and `A`, the whole surface is rotational -/
lemma glob (h : Surf S nu) (hsym : ∀ H : E × ℝ, H.1 ≠ 0 → ∃ p, Sym S nu H p) {O A : Set E}
    (hO : NPl S O) (hne : (S ∩ O).Nonempty) (hA : IsOpen A) (hAne : (S ∩ A).Nonempty)
    (hbad : ∀ U : Set E, IsOpen U → (S ∩ (O ∩ U)).Nonempty → (S ∩ (A ∩ U)).Nonempty →
      ∀ M b, QOn S nu (O ∩ U) M b → QOn S nu (A ∩ U) M b → False) :
    ∃ l a : E, l ≠ 0 ∧ ∀ y ∈ S, ⟪nu y, cr l (y - a)⟫ = 0 := by
  have sub : ∀ {U U' : Set E} {M b}, U' ⊆ U → QOn S nu U M b → QOn S nu U' M b := fun hs hq =>
    ⟨hq.1, hq.2.1, fun y hy hyU => hq.2.2 y hy (hs hyU)⟩
  obtain ⟨T, t1, t2, t3, -, ⟨l₀, a₀, hr⟩ | ⟨M, b, hq⟩⟩ := tri_patch h hsym hO hne hA hA hAne hAne
  swap
  · exact (hbad T t1 t2 t3 M b (sub inter_subset_right hq) (sub inter_subset_right hq)).elim
  refine ⟨l₀, a₀, hr.1, fun x hx => ?_⟩
  by_contra hcon
  -- a patch where the axis field is transversal
  have hB : ∀ᶠ y in 𝓝 x, y ∈ S → ⟪nu y, cr l₀ (y - a₀)⟫ ≠ 0 := by
    obtain ⟨U, F, hF, hxU, hk⟩ := h.loc x hx
    obtain ⟨k, hk0, hk'⟩ := hk x hxU hx
    have c1 : ContinuousAt (fun y : E => cr l₀ (y - a₀)) x :=
      (cr_cont.comp (f := fun y : E => ((l₀, y - a₀) : E × E)) (by fun_prop)).continuousAt
    have c2 : ContinuousAt (fun y : E => ⟪gr F y, cr l₀ (y - a₀)⟫) x :=
      (contAt_gr (hF.smooth x hxU)).continuousAt.inner (𝕜 := ℝ) c1
    have c3 : ⟪gr F x, cr l₀ (x - a₀)⟫ ≠ 0 := by
      intro h0; apply hcon; rw [hk', inner_smul_left, h0, mul_zero]
    filter_upwards [c2.eventually (isOpen_ne.mem_nhds c3), hF.op.mem_nhds hxU] with y y1 y2 hy
    obtain ⟨j, hj0, hj⟩ := hk y y2 hy
    rw [hj, inner_smul_left]
    exact mul_ne_zero (by simpa using hj0) y1
  obtain ⟨B, b1, b2, b3⟩ := eventually_nhds_iff.1 hB
  have hO₂ : NPl S (O ∩ T) := npl_mono hO t1
  obtain ⟨U, u1, u2, u3, ⟨w, w1, w2, w3⟩, ⟨l, a, hr'⟩ | ⟨M, b, hq⟩⟩ :=
    tri_patch h hsym hO₂ t2 (hA.inter t1) b2 t3 ⟨x, hx, b3⟩
  swap
  · refine hbad (T ∩ U) (t1.inter u1) ?_ ?_ M b (sub (fun y hy => hy.2.2) hq) (sub (fun y hy => hy.2.2) hq)
    · rwa [← inter_assoc O T U]
    · rwa [← inter_assoc A T U]
  have hTU : IsOpen (T ∩ U) := t1.inter u1
  have k1 : TanK S nu (T ∩ U) l₀ (-cr l₀ a₀) := fun y hy hyU => rot_tan hr y hy hyU.1
  have k2 : TanK S nu (T ∩ U) l (-cr l a) := fun y hy hyU => rot_tan hr' y hy hyU.2
  have hO₃ : NPl S ((O ∩ T) ∩ U) := npl_mono hO₂ u1
  have cadd : ∀ l c a : E, cr l (c - a) = 0 → -cr l a = -cr l c := by
    intro l c a h0
    have : -cr l a = cr l (c - a) + -cr l c := by
      apply ext3 <;> simp only [cr0, cr1, cr2, PiLp.add_apply, PiLp.neg_apply, PiLp.sub_apply] <;> ring
    rw [this, h0, zero_add]
  rcases two_axes h hO₃ u2 hr.1 hr'.1 (fun y hy hyU => k1 y hy ⟨hyU.1.2, hyU.2⟩)
    (fun y hy hyU => k2 y hy ⟨hyU.1.2, hyU.2⟩) with ⟨m1, m2⟩ | ⟨m1, c, m2, m3⟩
  · -- the same axis: contradiction at `w`
    obtain ⟨j, hj⟩ := par_of_cr hr.1 m1
    have hj0 : j ≠ 0 := by rintro rfl; rw [zero_smul] at hj; exact hr'.1 hj
    have e1 := hr'.2 w w1 w3
    have e2 : cr l (w - a) = j • (cr l₀ (w - a₀) - cr l₀ (a - a₀)) := by
      rw [hj]
      apply ext3 <;> simp only [cr0, cr1, cr2, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] <;> ring
    rw [e2, m2, sub_zero, inner_smul_right] at e1
    exact b1 w w2 w1 ((mul_eq_zero.1 e1).resolve_left hj0)
  · -- two axes meeting in a point: the pieces are spherical
    rw [cadd l₀ c a₀ m2] at k1
    rw [cadd l c a m3] at k2
    have sph := axes_meet h hTU m1 k1 k2
    have hq : QOn S nu (T ∩ U) (ContinuousLinearMap.id ℝ E) (-c) := by
      refine ⟨fun x y => rfl, ?_, fun y hy hyU => ?_⟩
      · rintro ⟨z1, -⟩
        apply hr.1
        have := congrArg (fun L : E →L[ℝ] E => L l₀) z1
        simpa using this
      · have := sph y hy hyU
        rwa [sub_eq_add_neg] at this
    refine hbad (T ∩ U) hTU ?_ ?_ _ _ (sub inter_subset_right hq) (sub inter_subset_right hq)
    · rwa [← inter_assoc O T U]
    · rwa [← inter_assoc A T U]

set_option maxHeartbeats 1000000 in
/-- the dichotomy for surfaces with a nowhere planar piece -/
theorem dichotomy (h : Surf S nu) (hsym : ∀ H : E × ℝ, H.1 ≠ 0 → ∃ p, Sym S nu H p) {O : Set E}
    (hO : NPl S O) (hne : (S ∩ O).Nonempty) :
    (∃ M b, QOn S nu univ M b) ∨ ∃ l a : E, l ≠ 0 ∧ ∀ y ∈ S, ⟪nu y, cr l (y - a)⟫ = 0 := by
  by_cases hq : ∃ U, IsOpen U ∧ (S ∩ (O ∩ U)).Nonempty ∧ ∃ M b, QOn S nu (O ∩ U) M b
  · obtain ⟨U, hU, hUne, M₁, b₁, hq⟩ := hq
    by_cases hall : ∀ y ∈ S, cr (nu y) (M₁ y + b₁) = 0
    · exact Or.inl ⟨M₁, b₁, hq.1, hq.2.1, fun y hy _ => hall y hy⟩
    right
    push Not at hall
    obtain ⟨x, hx, hxne⟩ := hall
    have hB : ∀ᶠ y in 𝓝 x, y ∈ S → cr (nu y) (M₁ y + b₁) ≠ 0 := by
      have c1 : ContinuousAt (fun y : E => ((M₁ y + b₁, y) : E × E)) x := by fun_prop
      exact c1.eventually (h.trans_open hx hxne)
    obtain ⟨A, a1, a2, a3⟩ := eventually_nhds_iff.1 hB
    have hO₁ := npl_mono hO hU
    refine glob h hsym hO₁ hUne a2 ⟨x, hx, a3⟩ fun T hT hT1 ⟨w, w1, w2, w3⟩ M b hM1 hM2 => ?_
    obtain ⟨μ, m1, m2⟩ := quad_unique h (npl_mono hO₁ hT) hT1 hM1.1 hq.1 hM1.2.2
      (fun y hy hyU => hq.2.2 y hy hyU.1) hq.2.1
    have hμ : μ ≠ 0 := by
      rintro rfl; exact hM1.2.1 ⟨ContinuousLinearMap.ext fun z => by rw [m1, _root_.smul_apply, zero_smul]; rfl,
        by simpa using m2⟩
    have e1 := hM2.2.2 w w1 ⟨w2, w3⟩
    apply a1 w w2 w1
    have e2 : cr (nu w) (M w + b) = μ • cr (nu w) (M₁ w + b₁) := by
      rw [m1, m2]
      apply ext3 <;> simp only [cr0, cr1, cr2, _root_.smul_apply, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul] <;> ring
    rw [e2] at e1
    exact (smul_eq_zero.1 e1).resolve_left hμ
  · right
    refine glob h hsym hO hne hO.1 hne fun T hT hT1 _ M b hM _ => hq ⟨T, hT, hT1, M, b, hM⟩
end Sol
namespace Sol
variable {S : Set E} {nu : E → E}

lemma cr_anti (a b : E) : cr b a = (-1:ℝ) • cr a b := by
  apply ext3 <;> simp only [cr0, cr1, cr2, PiLp.smul_apply, smul_eq_mul] <;> ring

lemma cr_symm0 {a b : E} (h : cr a b = 0) : cr b a = 0 := by rw [cr_anti, h, smul_zero]

set_option maxHeartbeats 1000000 in
/-- the normal direction is locally constant if planar pieces are dense -/
lemma planar_loc (h : Surf S nu) (dens : ∀ U : Set E, IsOpen U → (S ∩ U).Nonempty →
      ∃ y ∈ S, y ∈ U ∧ ∃ N : E, N ≠ 0 ∧ ∀ᶠ z in 𝓝 y, z ∈ S → cr (nu z) N = 0) {y₀ : E} (hy₀ : y₀ ∈ S) :
    ∀ᶠ y in 𝓝 y₀, y ∈ S → cr (nu y) (nu y₀) = 0 := by
  obtain ⟨U, F, hF, hyU, hk⟩ := h.loc y₀ hy₀
  set N₀ := gr F y₀ with hN₀
  have hN0 : N₀ ≠ 0 := hF.reg y₀ hyU
  have cg : ∀ y ∈ U, ContDiffAt ℝ 3 (gr F) y := fun y hy => contAt_gr (hF.smooth y hy)
  have ev : ∀ᶠ y in 𝓝 y₀, ⟪gr F y, N₀⟫ ≠ 0 ∧ y ∈ U :=
    (((cg y₀ hyU).continuousAt.inner (𝕜 := ℝ) continuousAt_const).eventually_ne
      (inner_self_ne_zero.2 hN0)).and (hF.op.mem_nhds hyU)
  obtain ⟨V, v1, v2, v3⟩ := eventually_nhds_iff.1 ev
  have main : ∀ e : E, ∀ᶠ y in 𝓝 y₀, y ∈ S →
      ⟪gr F y, e⟫ * (⟪gr F y, N₀⟫)⁻¹ = ⟪N₀, e⟫ * (⟪N₀, N₀⟫)⁻¹ := by
    intro e
    let f : E → ℝ := fun y => ⟪gr F y, e⟫ * (⟪gr F y, N₀⟫)⁻¹
    have sf : ∀ y ∈ V, ContDiffAt ℝ 3 f y := fun y hy =>
      ((cg y (v1 y hy).2).inner ℝ contDiffAt_const).mul
        (((cg y (v1 y hy).2).inner ℝ contDiffAt_const).inv (v1 y hy).1)
    have claim : ∀ y ∈ S, y ∈ V → ∀ u, fderiv ℝ f y (cr (gr F y) u) = 0 := by
      intro y hy hyV u
      by_contra hne
      have c1 : ContinuousAt (fun y => cr (gr F y) u) y :=
        ContinuousAt.comp (f := fun y : E => ((gr F y, u) : E × E)) (g := fun q : E × E => cr q.1 q.2) (x := y)
          cr_cont.continuousAt ((cg y (v1 y hyV).2).continuousAt.prodMk continuousAt_const)
      have c2 : ContinuousAt (fun y => fderiv ℝ f y (cr (gr F y) u)) y :=
        ((sf y hyV).fderiv_right (m := 2) (by norm_num)).continuousAt.clm_apply c1
      obtain ⟨T, t1, t2, t3⟩ := eventually_nhds_iff.1 ((c2.eventually_ne hne).and (v2.mem_nhds hyV))
      obtain ⟨z, z1, z2, N, hN, hz⟩ := dens T t2 ⟨y, hy, t3⟩
      apply (t1 z z2).1
      have hzV := (t1 z z2).2
      obtain ⟨k, hk0, hk'⟩ := hk z (v1 z hzV).2 z1
      have ht : ⟪nu z, cr (gr F z) u⟫ = 0 := by
        rw [hk', inner_smul_left, cr_perp_left, mul_zero]
      obtain ⟨γ, g1, g2, g3⟩ := h.curve z1 ht
      have d1 : HasFDerivAt f (fderiv ℝ f z) (γ 0) := by
        rw [g2]; exact ((sf z hzV).differentiableAt (by norm_num)).hasFDerivAt
      have d2 := d1.comp_hasDerivAt (0:ℝ) g1
      have g4 : Tendsto γ (𝓝 0) (𝓝 z) := by have := g1.continuousAt.tendsto; rwa [g2] at this
      refine d2.unique ((hasDerivAt_const (0:ℝ) (⟪N, e⟫ * (⟪N, N₀⟫)⁻¹)).congr_of_eventuallyEq ?_)
      filter_upwards [g3, g4.eventually hz, g4.eventually (v2.mem_nhds hzV)] with t s1 s2 s3
      have s4 := s2 s1
      obtain ⟨j, hj0, hj⟩ := hk _ (v1 _ s3).2 s1
      rw [hj, cr_smul_left] at s4
      obtain ⟨i, hi⟩ := par_of_cr hN (cr_symm0 ((smul_eq_zero.1 s4).resolve_left hj0))
      have hi0 : i ≠ 0 := by
        rintro rfl; rw [zero_smul] at hi; exact hF.reg _ (v1 _ s3).2 hi
      show ⟪gr F (γ t), e⟫ * (⟪gr F (γ t), N₀⟫)⁻¹ = _
      rw [hi, inner_smul_left, inner_smul_left, conj_trivial, mul_inv, mul_mul_mul_comm,
        mul_inv_cancel₀ hi0, one_mul]
    refine h.loc_const v2 (f := f) (f' := gr f) (fun y hy => ?_) (fun y hy hyV e' he' => ?_) hy₀ v3
    · have : innerSL ℝ (gr f y) = fderiv ℝ f y :=
        ContinuousLinearMap.ext fun x => by rw [innerSL_apply_apply, inner_gr]
      rw [this]
      exact ((sf y hy).differentiableAt (by norm_num)).hasFDerivAt
    · obtain ⟨k, hk0, hk'⟩ := hk y (v1 y hyV).2 hy
      rw [hk', inner_smul_left] at he'
      have he : ⟪gr F y, e'⟫ = 0 := (mul_eq_zero.1 he').resolve_left (by simpa using hk0)
      have e1 := claim y hy hyV (cr e' (gr F y))
      have e2 : cr (gr F y) (cr e' (gr F y)) = ⟪gr F y, gr F y⟫ • e' - ⟪gr F y, e'⟫ • gr F y := by
        apply ext3 <;> simp only [inner3, cr0, cr1, cr2, PiLp.sub_apply, PiLp.smul_apply,
          smul_eq_mul] <;> ring
      rw [e2, he, zero_smul, sub_zero, map_smul, smul_eq_mul] at e1
      rw [inner_gr]
      exact (mul_eq_zero.1 e1).resolve_left (inner_self_ne_zero.2 (hF.reg y (v1 y hyV).2))
  obtain ⟨k₀, -, hk₀⟩ := hk y₀ hyU hy₀
  have b0 : ∀ a : E, ⟪a, (!₂[1, 0, 0] : E)⟫ = a 0 := fun a => by rw [inner3]; simp
  have b1 : ∀ a : E, ⟪a, (!₂[0, 1, 0] : E)⟫ = a 1 := fun a => by rw [inner3]; simp
  have b2 : ∀ a : E, ⟪a, (!₂[0, 0, 1] : E)⟫ = a 2 := fun a => by rw [inner3]; simp
  filter_upwards [main !₂[1, 0, 0], main !₂[0, 1, 0], main !₂[0, 0, 1], v2.mem_nhds v3] with y m0 m1 m2 hyV hy
  obtain ⟨k, -, hk'⟩ := hk y (v1 y hyV).2 hy
  have r0 := (v1 y hyV).1
  have m0 := m0 hy
  have m1 := m1 hy
  have m2 := m2 hy
  rw [b0, b0, mul_inv_eq_iff_eq_mul₀ r0] at m0
  rw [b1, b1, mul_inv_eq_iff_eq_mul₀ r0] at m1
  rw [b2, b2, mul_inv_eq_iff_eq_mul₀ r0] at m2
  have hz : cr (gr F y) N₀ = 0 := by
    apply ext3 <;> simp only [cr0, cr1, cr2, PiLp.zero_apply, m0, m1, m2] <;> ring
  rw [hk', cr_smul_left, hk₀, cr_anti, cr_smul_left, cr_symm0 hz]; simp

set_option maxHeartbeats 1000000 in
/-- a surface without nowhere planar pieces is planar -/
theorem planar (h : Surf S nu) (hconn : IsConnected S)
    (hno : ∀ O : Set E, (S ∩ O).Nonempty → ¬ NPl S O) :
    ∃ l a : E, l ≠ 0 ∧ ∀ y ∈ S, ⟪nu y, cr l (y - a)⟫ = 0 := by
  have dens : ∀ U : Set E, IsOpen U → (S ∩ U).Nonempty →
      ∃ y ∈ S, y ∈ U ∧ ∃ N : E, N ≠ 0 ∧ ∀ᶠ z in 𝓝 y, z ∈ S → cr (nu z) N = 0 := by
    intro U hU hne
    have := hno U hne
    unfold NPl at this
    push Not at this
    obtain ⟨T, hT, ⟨y, y1, y2, y3⟩, N, c, hc, hN⟩ := this hU
    refine ⟨y, y1, y2, N, hN, ?_⟩
    filter_upwards [(hU.inter hT).mem_nhds ⟨y2, y3⟩] with z hz hzS
    obtain ⟨k, hk⟩ := par_of_perp (N := nu z) (M := N) (h.nu_ne hzS) fun e he => by
      obtain ⟨γ, g1, g2, g3⟩ := h.curve hzS he
      have d1 := (hasDerivAt_const (0:ℝ) N).inner ℝ g1
      have ev : ∀ᶠ t in 𝓝 (0:ℝ), γ t ∈ U ∩ T :=
        g1.continuousAt.eventually (by rw [g2]; exact (hU.inter hT).mem_nhds hz)
      have d2 := d1.unique ((hasDerivAt_const (0:ℝ) c).congr_of_eventuallyEq (by
        filter_upwards [ev, g3] with t t1 t2
        exact hc _ t2 t1.1 t1.2))
      simpa using d2
    rw [hk, cr_anti, cr_smul_left]
    have : cr (nu z) (nu z) = 0 := by
      apply ext3 <;> simp only [cr0, cr1, cr2, PiLp.zero_apply] <;> ring
    rw [this]; simp
  obtain ⟨x₀, hx₀⟩ := hconn.nonempty
  have key : ∀ y ∈ S, cr (nu x₀) (nu y) = 0 := by
    intro y hy
    refine hconn.isPreconnected.induction₂' (fun a b => cr (nu a) (nu b) = 0) (fun a ha => ?_)
      (fun a b c ha hb hc h1 h2 => ?_) hx₀ hy
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (planar_loc h dens ha), self_mem_nhdsWithin] with b hb hbS
      exact ⟨cr_symm0 (hb hbS), hb hbS⟩
    · obtain ⟨k, hk⟩ := par_of_cr (h.nu_ne hb) (cr_symm0 h1)
      rw [hk, cr_smul_left, h2, smul_zero]
  refine ⟨nu x₀, 0, h.nu_ne hx₀, fun y hy => ?_⟩
  obtain ⟨k, hk⟩ := par_of_cr (h.nu_ne hx₀) (key y hy)
  rw [hk, inner_smul_left, cr_perp_left, mul_zero]

/-- the symmetry hypothesis in normalized form -/
lemma sym_of (hs : ∀ (p n : E), n ≠ 0 → ∃ a v : E, ⟪a - p, n⟫ = 0 ∧ v ≠ 0 ∧ ⟪v, n⟫ = 0 ∧
      ∀ x : E, ⟪x - p, n⟫ = 0 → (x ∈ S ↔ x - (2 * ⟪x - a, v⟫ / ⟪v, v⟫) • v ∈ S)) (H : E × ℝ) (hH : H.1 ≠ 0) :
    ∃ p, Sym S nu H p := by
  have hnn : ⟪H.1, H.1⟫ ≠ 0 := inner_self_ne_zero.2 hH
  obtain ⟨a, v, -, hv, hvn, hx⟩ := hs ((H.2 / ⟪H.1, H.1⟫) • H.1) H.1 hH
  have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have hvv : ⟪v, v⟫ = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
  refine ⟨(‖v‖⁻¹ • v, ⟪a, ‖v‖⁻¹ • v⟫), ?_, ?_, fun y hy hyH _ => ?_⟩
  · show ⟪‖v‖⁻¹ • v, ‖v‖⁻¹ • v⟫ = 1
    rw [inner_smul_left, inner_smul_right, hvv, conj_trivial]; field_simp
  · show ⟪‖v‖⁻¹ • v, H.1⟫ = 0
    rw [inner_smul_left, hvn, mul_zero]
  · have h1 := (hx y (by
      rw [inner_sub_left, inner_smul_left, conj_trivial, div_mul_cancel₀ _ hnn, hyH, sub_self])).1 hy
    have h2 : rf (‖v‖⁻¹ • v, ⟪a, ‖v‖⁻¹ • v⟫) y = y - (2 * ⟪y - a, v⟫ / ⟪v, v⟫) • v := by
      unfold rf
      simp only
      rw [smul_smul, hvv, inner_smul_right, inner_smul_right, inner_sub_left]
      congr 2
      field_simp
    rw [h2]; exact h1
end Sol
namespace Sol
variable {S : Set E} {nu : E → E}

lemma conn_const (hconn : IsPreconnected S) {f : E → ℝ}
    (hl : ∀ y₀ ∈ S, ∀ᶠ y in 𝓝 y₀, y ∈ S → f y = f y₀) : ∀ x ∈ S, ∀ y ∈ S, f x = f y := by
  intro x hx y hy
  refine hconn.induction₂' (fun a b => f a = f b) (fun a ha => ?_)
    (fun a b c _ _ _ h1 h2 => h1.trans h2) hx hy
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hl a ha), self_mem_nhdsWithin] with b hb hbS
  exact ⟨(hb hbS).symm, hb hbS⟩

lemma polar_zero {M : E →L[ℝ] E} (hM : ∀ x y, ⟪M x, y⟫ = ⟪x, M y⟫) (hz : ∀ z, ⟪M z, z⟫ = 0) : M = 0 := by
  refine ContinuousLinearMap.ext fun x => ?_
  refine ext_inner_right ℝ fun w => ?_
  have a1 := hz (x + w)
  simp only [map_add, inner_add_left, inner_add_right, hz x, hz w] at a1
  have a2 := hM x w
  have a3 := real_inner_comm (M w) x
  have : ⟪(0 : E →L[ℝ] E) x, w⟫ = 0 := by simp
  rw [this]
  linarith

set_option maxHeartbeats 1000000 in
/-- a surface with a nowhere planar piece is not contained in a quadratic cone tangent to it -/
lemma cone_vanish (h : Surf S nu) {O : Set E} (hO : NPl S O) (hne : (S ∩ O).Nonempty) {M : E →L[ℝ] E}
    (hM : ∀ x y, ⟪M x, y⟫ = ⟪x, M y⟫) {y₀ : E} (hy : y₀ ∈ S)
    (hq : ∀ y ∈ S, ⟪M (y - y₀), y - y₀⟫ = 0) : M = 0 := by
  set N := nu y₀ with hN
  have hN0 : N ≠ 0 := h.nu_ne hy
  have hNN : ⟪N, N⟫ ≠ 0 := inner_self_ne_zero.2 hN0
  have hT : ∀ e, ⟪N, e⟫ = 0 → ⟪M e, e⟫ = 0 := by
    intro e he
    obtain ⟨γ, g1, g2, g3⟩ := h.curve hy he
    have g4 := hasDerivAt_iff_tendsto_slope.1 g1
    have g5 : Tendsto (fun t => ⟪M (slope γ 0 t), slope γ 0 t⟫) (𝓝[≠] 0) (𝓝 ⟪M e, e⟫) := by
      have hc : Continuous fun x : E => ⟪M x, x⟫ := M.continuous.inner continuous_id
      exact (hc.tendsto e).comp g4
    have g6 : ∀ᶠ t in 𝓝[≠] (0:ℝ), ⟪M (slope γ 0 t), slope γ 0 t⟫ = 0 := by
      filter_upwards [g3.filter_mono nhdsWithin_le_nhds] with t ht
      have := hq _ ht
      rw [slope_def_module, g2, sub_zero, map_smul, inner_smul_left, inner_smul_right, this]; simp
    exact tendsto_nhds_unique g5 (tendsto_const_nhds.congr' (g6.mono fun t ht => ht.symm))
  set m := (2 * ⟪N, N⟫) • M N - ⟪M N, N⟫ • N with hm
  have hfac : ∀ z, ⟪N, N⟫ ^ 2 * ⟪M z, z⟫ = ⟪N, z⟫ * ⟪m, z⟫ := by
    intro z
    have e1 : ⟪N, ⟪N, N⟫ • z - ⟪N, z⟫ • N⟫ = 0 := by
      rw [inner_sub_right, inner_smul_right, inner_smul_right]; ring
    have e2 := hT _ e1
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, conj_trivial] at e2
    rw [hm, inner_sub_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial]
    have c1 := hM z N
    have c2 := real_inner_comm (M N) z
    linear_combination e2 + ⟪N, N⟫ * ⟪N, z⟫ * (c1 + c2)
  have hm0 : m = 0 := by
    obtain ⟨y₁, y1, y1O⟩ := hne
    refine hO.2 univ isOpen_univ ⟨y₁, y1, y1O, mem_univ _⟩ m ⟪m, y₀⟫ fun y hyS hyO' _ => ?_
    by_contra hne
    have hne' : ⟪m, y - y₀⟫ ≠ 0 := by rw [inner_sub_right]; exact sub_ne_zero.2 hne
    have hopen : IsOpen {z | ⟪m, z - y₀⟫ ≠ 0} := by
      have hc : Continuous fun z : E => ⟪m, z - y₀⟫ := by fun_prop
      exact isOpen_ne.preimage hc
    refine hN0 (hO.2 _ hopen ⟨y, hyS, hyO', hne'⟩ N ⟪N, y₀⟫ fun z hzS hzO hzW => ?_)
    have k1 := hfac (z - y₀)
    rw [hq z hzS, mul_zero] at k1
    have k2 := (mul_eq_zero.1 k1.symm).resolve_right hzW
    rw [inner_sub_right] at k2; linarith
  refine polar_zero hM fun z => ?_
  have := hfac z
  rw [hm0, inner_zero_left, mul_zero] at this
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 hNN)

open MvPolynomial in
set_option maxHeartbeats 1000000 in
lemma quad_poly {M : E →L[ℝ] E} (hM : ∀ x y, ⟪M x, y⟫ = ⟪x, M y⟫) (hM0 : M ≠ 0) (b : E) (d : ℝ) :
    ∃ q : MvPolynomial (Fin 3) ℝ, q.totalDegree = 2 ∧
      ∀ x : E, MvPolynomial.eval (fun i => x i) q = ⟪M x, x⟫ + 2 * ⟪b, x⟫ - d := by
  let e : Fin 3 → E := fun i => EuclideanSpace.single i (1:ℝ)
  let p₂ : MvPolynomial (Fin 3) ℝ := ∑ i, ∑ j, C ((M (e j)) i) * (X i * X j)
  let p₁ : MvPolynomial (Fin 3) ℝ := ∑ i, C (2 * b i) * X i
  have h2 : p₂.IsHomogeneous 2 := IsHomogeneous.sum _ _ _ fun i _ => IsHomogeneous.sum _ _ _ fun j _ => by
    simpa using (isHomogeneous_C (Fin 3) ((M (e j)) i)).mul
      ((isHomogeneous_X ℝ i).mul (isHomogeneous_X ℝ j))
  have h1 : p₁.IsHomogeneous 1 := IsHomogeneous.sum _ _ _ fun i _ => by
    simpa using (isHomogeneous_C (Fin 3) (2 * b i)).mul (isHomogeneous_X ℝ i)
  have h0 : (C (-d) : MvPolynomial (Fin 3) ℝ).IsHomogeneous 0 := isHomogeneous_C _ _
  have ex : ∀ x : E, x = x 0 • e 0 + x 1 • e 1 + x 2 • e 2 := by
    intro x
    apply ext3 <;> simp [e]
  have eM : ∀ x : E, ∀ i, (M x) i = x 0 * (M (e 0)) i + x 1 * (M (e 1)) i + x 2 * (M (e 2)) i := by
    intro x i
    conv_lhs => rw [ex x]
    simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have v2 : ∀ x : E, MvPolynomial.eval (fun i => x i) p₂ = ⟪M x, x⟫ := by
    intro x
    simp only [p₂, map_add, map_mul, eval_C, eval_X, Fin.sum_univ_three]
    rw [inner3, eM x 0, eM x 1, eM x 2]; ring
  have v1 : ∀ x : E, MvPolynomial.eval (fun i => x i) p₁ = 2 * ⟪b, x⟫ := by
    intro x
    simp only [p₁, map_add, map_mul, eval_C, eval_X, Fin.sum_univ_three]
    rw [inner3]; ring
  have hp : p₂ ≠ 0 := by
    intro h0
    refine hM0 (polar_zero hM fun z => ?_)
    rw [← v2 z, h0, map_zero]
  refine ⟨p₂ + p₁ + C (-d), le_antisymm ?_ ?_, fun x => ?_⟩
  · refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le h2.totalDegree_le ?_)) ?_)
    · exact h1.totalDegree_le.trans (by norm_num)
    · exact h0.totalDegree_le.trans (by norm_num)
  · by_contra hlt
    have hz := homogeneousComponent_eq_zero 2 _ (not_le.1 hlt)
    rw [map_add, map_add, homogeneousComponent_of_mem h2, homogeneousComponent_of_mem h1,
      homogeneousComponent_of_mem h0] at hz
    simp at hz
    exact hp hz
  · rw [map_add, map_add, v2, v1, eval_C]; ring

set_option maxHeartbeats 1000000 in
/-- near a regular point the surface is the full level set -/
lemma level_loc (h : Surf S nu) {M : E →L[ℝ] E} (hM : ∀ x y, ⟪M x, y⟫ = ⟪x, M y⟫) {b : E} {d : ℝ}
    (hd : ∀ y ∈ S, ⟪M y, y⟫ + 2 * ⟪b, y⟫ = d) {y₀ : E} (hy : y₀ ∈ S)
    (hp : cr (nu y₀) (M y₀ + b) = 0) (h0 : M y₀ + b ≠ 0) :
    ∀ᶠ y in 𝓝 y₀, ⟪M y, y⟫ + 2 * ⟪b, y⟫ = d → y ∈ S := by
  obtain ⟨n₀, hn⟩ := exists_trans (h.nu_ne hy)
  obtain ⟨m, Y, ⟨k, hk0, hk⟩, h1, h2, h3, -⟩ := h.chart hy hn
  set w := cr n₀ m with hw
  let β : E → E := fun y => Y (n₀, ⟪y, n₀⟫, ⟪y, m⟫)
  have cι : Continuous fun y : E => ((n₀, ⟪y, n₀⟫, ⟪y, m⟫) : E × ℝ × ℝ) := by fun_prop
  have cβ : ContinuousAt β y₀ :=
    ContinuousAt.comp (f := fun y : E => ((n₀, ⟪y, n₀⟫, ⟪y, m⟫) : E × ℝ × ℝ)) (g := Y) (x := y₀)
      h1.continuousAt cι.continuousAt
  have β0 : β y₀ = y₀ := h2
  have ev1 := (cι.tendsto y₀).eventually h3
  have hw0 : ⟪M y₀ + b, w⟫ ≠ 0 := by
    obtain ⟨j, hj⟩ := par_of_cr (h.nu_ne hy) hp
    have hj0 : j ≠ 0 := by rintro rfl; rw [zero_smul] at hj; exact h0 hj
    have e1 : ⟪nu y₀, w⟫ = k * ⟪cr (nu y₀) n₀, cr (nu y₀) n₀⟫ := by
      rw [hw, hk]; simp only [inner3, cr0, cr1, cr2, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hj, inner_smul_left, e1]
    exact mul_ne_zero (by simpa using hj0) (mul_ne_zero hk0 (inner_self_ne_zero.2 hn))
  have cc : ⟪w, w⟫ ≠ 0 := by
    refine inner_self_ne_zero.2 ?_
    intro h; apply hw0; rw [h, inner_zero_right]
  have c3 : ContinuousAt (fun y => ⟪(M y + b) + (M (β y) + b), w⟫) y₀ := by
    have : ContinuousAt (fun y => M (β y)) y₀ :=
      ContinuousAt.comp (f := β) (g := M) (x := y₀) M.continuous.continuousAt cβ
    exact (((M.continuous.continuousAt).add continuousAt_const).add
      (this.add continuousAt_const)).inner (𝕜 := ℝ) continuousAt_const
  have ev2 := c3.eventually_ne (y := 0) (by
    simp only [β0]; rw [inner_add_left]; intro h; apply hw0; linarith)
  filter_upwards [ev1, ev2] with y ⟨a1, a2, a3, _⟩ a4 hyd
  change β y ∈ S at a1
  change ⟪β y, n₀⟫ = ⟪y, n₀⟫ at a2
  change ⟪β y, m⟫ = ⟪y, m⟫ at a3
  have e1 := cr_expand n₀ m (y - β y)
  have e2 : ⟪y - β y, n₀⟫ = 0 := by rw [inner_sub_left, a2, sub_self]
  have e3 : ⟪y - β y, m⟫ = 0 := by rw [inner_sub_left, a3, sub_self]
  rw [e2, e3] at e1
  simp only [zero_mul, sub_zero, zero_smul, add_zero] at e1
  rw [← hw] at e1
  have e4 : ⟪(M y + b) + (M (β y) + b), y - β y⟫ = 0 := by
    have s1 := hM y (β y)
    have s2 := real_inner_comm (M (β y)) y
    have s3 := hd _ a1
    simp only [inner_add_left, inner_sub_right]
    linarith
  have e5 := congrArg (fun z => ⟪(M y + b) + (M (β y) + b), z⟫) e1
  simp only [inner_smul_right] at e5
  rw [e4, mul_zero] at e5
  have e6 := (mul_eq_zero.1 e5.symm).resolve_right a4
  rw [e6, zero_smul] at e1
  have e7 := sub_eq_zero.1 ((smul_eq_zero.1 e1).resolve_left cc)
  rw [e7]; exact a1

set_option maxHeartbeats 1000000 in
/-- a global quadratic normal field makes the surface a component of a quadric -/
theorem quad_concl (h : Surf S nu) (hconn : IsConnected S) {O : Set E} (hO : NPl S O)
    (hne : (S ∩ O).Nonempty) {M : E →L[ℝ] E} {b : E} (hM : ∀ x y, ⟪M x, y⟫ = ⟪x, M y⟫)
    (h0 : ¬ (M = 0 ∧ b = 0)) (hp : ∀ y ∈ S, cr (nu y) (M y + b) = 0) :
    ∃ (q : MvPolynomial (Fin 3) ℝ) (a : E), q.totalDegree = 2 ∧
      a ∈ {x : E | MvPolynomial.eval (fun i => x i) q = 0} ∧
      S = connectedComponentIn {x : E | MvPolynomial.eval (fun i => x i) q = 0} a := by
  have hcon := conn_const hconn.isPreconnected (f := fun y => ⟪M y, y⟫ + 2 * ⟪b, y⟫) fun y₀ hy₀ =>
    h.loc_const isOpen_univ (fun y _ => quad_fderiv hM b y) (fun y hy _ e he => by
      rw [inner_smul_left, par_perp (hp y hy) (h.nu_ne hy) he, mul_zero]) hy₀ (mem_univ _)
  obtain ⟨a, ha⟩ := hconn.nonempty
  set d := ⟪M a, a⟫ + 2 * ⟪b, a⟫ with hd
  have hd' : ∀ y ∈ S, ⟪M y, y⟫ + 2 * ⟪b, y⟫ = d := fun y hy => hcon y hy a ha
  have hM0 : M ≠ 0 := by
    intro hz
    obtain ⟨y₁, y1, y1O⟩ := hne
    refine h0 ⟨hz, hO.2 univ isOpen_univ ⟨y₁, y1, y1O, mem_univ _⟩ b (d / 2) fun y hy _ _ => ?_⟩
    have := hd' y hy
    have e : ⟪M y, y⟫ = 0 := by rw [hz]; simp
    rw [e] at this; linarith
  have hreg : ∀ y ∈ S, M y + b ≠ 0 := by
    intro y₀ hy₀ hz
    refine hM0 (cone_vanish h hO hne hM hy₀ fun y hy => ?_)
    have hb : b = -M y₀ := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact hz
    have k2 := (hd' y hy).trans (hd' y₀ hy₀).symm
    simp only [hb, inner_neg_left] at k2
    simp only [map_sub, inner_sub_left, inner_sub_right]
    have c1 := hM y₀ y
    have c2 := real_inner_comm (M y) y₀
    linarith
  obtain ⟨q, q1, q2⟩ := quad_poly hM hM0 b d
  have hZ : ∀ x : E, x ∈ {x : E | MvPolynomial.eval (fun i => x i) q = 0} ↔ ⟪M x, x⟫ + 2 * ⟪b, x⟫ = d := by
    intro x; rw [mem_ofPred_eq, q2, sub_eq_zero]
  have haZ := (hZ a).2 (hd' a ha)
  refine ⟨q, a, q1, haZ, subset_antisymm ?_ ?_⟩
  · exact hconn.isPreconnected.subset_connectedComponentIn ha fun y hy => (hZ y).2 (hd' y hy)
  · intro y hy
    have hCZ := connectedComponentIn_subset {x : E | MvPolynomial.eval (fun i => x i) q = 0} a
    have := isPreconnected_connectedComponentIn.induction₂' (fun x y => x ∈ S ↔ y ∈ S)
      (fun x hx => ?_) (fun x y z _ _ _ h1 h2 => h1.trans h2) (mem_connectedComponentIn haZ) hy
    · exact this.1 ha
    · by_cases hxS : x ∈ S
      · filter_upwards [mem_nhdsWithin_of_mem_nhds
          (level_loc h hM hd' hxS (hp x hxS) (hreg x hxS)), self_mem_nhdsWithin] with z hz hzC
        have hzS := hz ((hZ z).1 (hCZ hzC))
        exact ⟨⟨fun _ => hzS, fun _ => hxS⟩, ⟨fun _ => hxS, fun _ => hzS⟩⟩
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (h.closed.isOpen_compl.mem_nhds hxS)] with z hz
        exact ⟨⟨fun hh => (hxS hh).elim, fun hh => (hz hh).elim⟩,
          ⟨fun hh => (hz hh).elim, fun hh => (hxS hh).elim⟩⟩
end Sol

/-- Every closed connected C⁴ surface with axially symmetric plane sections is a component of a
quadric or a surface of revolution. -/
theorem Sol.classify_four : ∀ S : Set Space, IsClosed S → IsConnected S →
    (∀ x ∈ S, ∃ (U : Set Space) (f : Space → ℝ), IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ 4 f U ∧
      fderiv ℝ f x ≠ 0 ∧ ∀ y ∈ U, y ∈ S ↔ f y = 0) →
    HasSectionSymmetry S → IsQuadric S ∨ IsSurfaceOfRevolution S := by
  intro S hcl hconn hsm hsy
  obtain ⟨nu, h⟩ := Sol.exists_surf (S := S) hcl hsm
  have hsym : ∀ H : Sol.E × ℝ, H.1 ≠ 0 → ∃ p, Sol.Sym S nu H p := Sol.sym_of hsy
  have rev : (∃ l a : Sol.E, l ≠ 0 ∧ ∀ y ∈ S, ⟪nu y, Sol.cr l (y - a)⟫ = 0) →
      IsSurfaceOfRevolution S := by
    rintro ⟨l, a, hl, ht⟩
    exact ⟨a, l, hl, fun x y h1 h2 => ⟨Sol.revolution h hl ht x y h1 h2,
      Sol.revolution h hl ht y x h1.symm h2.symm⟩⟩
  by_cases hO : ∃ O : Set Sol.E, (S ∩ O).Nonempty ∧ Sol.NPl S O
  · obtain ⟨O, hne, hO⟩ := hO
    rcases Sol.dichotomy h hsym hO hne with ⟨M, b, hM, h0, hp⟩ | hr
    · exact Or.inl (Sol.quad_concl h hconn hO hne hM h0 fun y hy => hp y hy (mem_univ _))
    · exact Or.inr (rev hr)
  · exact Or.inr (rev (Sol.planar h hconn fun O hne hO' => hO ⟨O, hne, hO'⟩))

/-!
## On the scope of the two global hypotheses

Use two elementary observations about rotations. A surface containing an antipodal
pair at its maximum distance from the origin must have any axis through zero.
A rotation orbit with at most two points consists of a single point on the axis.
-/
namespace Sol.Scope
open scoped ContDiff RealInnerProductSpace
open Set OMA.S_mo_293892

def Around (T : Set E) (v : E) : Prop :=
  ∀ x y : E, ⟪x, v⟫ = ⟪y, v⟫ → ⟪x, x⟫ = ⟪y, y⟫ → (x ∈ T ↔ y ∈ T)

lemma norm_iff (x y : E) : ‖x‖ = ‖y‖ ↔ ⟪x, x⟫ = ⟪y, y⟫ := by
  simp only [real_inner_self_eq_norm_sq]
  exact ⟨fun h => by rw [h], fun h => by nlinarith [norm_nonneg x, norm_nonneg y]⟩

lemma through_zero {T : Set E} {p : E} (hp : p ∈ T) (hm : -p ∈ T)
    (hmax : ∀ x ∈ T, ⟪x, x⟫ ≤ ⟪p, p⟫) (h : IsSurfaceOfRevolution T) :
    ∃ v : E, v ≠ 0 ∧ Around T v := by
  obtain ⟨a, v, hv, h⟩ := h
  have hpar : ∀ w : E, ⟪v, w⟫ = 0 → ⟪a, w⟫ = 0 := by
    intro w hw
    by_cases hw0 : w = 0
    · simp [hw0]
    have hw' := real_inner_self_pos.mpr hw0
    have aux (x : E) (hx : x ∈ T) (he : ⟪x, x⟫ = ⟪p, p⟫) :
        0 ≤ (⟪x, w⟫ - ⟪a, w⟫) * ⟪a, w⟫ := by
      let k := 2 * (⟪x, w⟫ - ⟪a, w⟫) / ⟪w, w⟫
      have hk : k * ⟪w, w⟫ = 2 * (⟪x, w⟫ - ⟪a, w⟫) := div_mul_cancel₀ _ hw'.ne'
      have hmem : x - k • w ∈ T := by
        refine (h x _ ?_ ?_).mp hx
        · simp [inner_sub_left, real_inner_smul_left, real_inner_comm v w, hw]
        · rw [norm_iff]
          simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
            real_inner_comm x w, real_inner_comm a w]
          linear_combination -k * hk
      have hh := hmax _ hmem
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm x w, he] at hh
      have hh' : 0 ≤ k * ⟪a, w⟫ := by
        nlinarith [congrArg (k * ·) hk]
      have := mul_nonneg hh' hw'.le
      nlinarith [congrArg (· * ⟪a, w⟫) hk]
    have h1 := aux p hp rfl
    have h2 := aux (-p) hm (by simp)
    rw [inner_neg_left] at h2
    nlinarith
  obtain ⟨k, rfl⟩ := par_of_perp hv hpar
  refine ⟨v, hv, fun x y hxy he => h x y ?_ ?_⟩
  · simp only [inner_sub_left, hxy]
  · rw [norm_iff]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm x v, real_inner_comm y v, hxy, he]

lemma short_orbit {x b v : E} (hv : v ≠ 0)
    (h : ∀ y : E, ⟪x, v⟫ = ⟪y, v⟫ → ⟪x, x⟫ = ⟪y, y⟫ → y = x ∨ y = b) :
    cr v x = 0 := by
  by_contra hw
  let w := cr v x
  let k := ⟪x, v⟫ / ⟪v, v⟫
  let t := (‖v‖)⁻¹
  have hk : k * ⟪v, v⟫ = ⟪x, v⟫ := div_mul_cancel₀ _ (inner_self_ne_zero.mpr hv)
  have ht : t ^ 2 * ⟪v, v⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq]
    unfold t
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv))]
  have hwv : ⟪w, v⟫ = 0 := by rw [real_inner_comm]; exact cr_perp_left _ _
  have hvw : ⟪v, w⟫ = 0 := cr_perp_left _ _
  have hxw : ⟪x, w⟫ = 0 := cr_perp_right _ _
  have hww : ⟪w, w⟫ = ⟪v, v⟫ * ⟪x, x⟫ - ⟪x, v⟫ ^ 2 := by
    unfold w
    rw [cr_sq, real_inner_comm x v]
  have aux (r : ℝ) (hr : r ^ 2 = t ^ 2) : ⟪b, w⟫ = r * ⟪w, w⟫ := by
    have he : ⟪x, x⟫ = ⟪k • v + r • w, k • v + r • w⟫ := by
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hwv, hvw, mul_zero, add_zero, zero_add]
      rw [← hk] at hww
      linear_combination -⟪w, w⟫ * hr + (k ^ 2 * ⟪v, v⟫ - ⟪x, x⟫) * ht +
        -t ^ 2 * hww
    have ha : ⟪x, v⟫ = ⟪k • v + r • w, v⟫ := by
      simp only [inner_add_left, real_inner_smul_left, hwv, mul_zero, add_zero, hk]
    have hb : ⟪k • v + r • w, w⟫ = r * ⟪w, w⟫ := by
      simp [inner_add_left, real_inner_smul_left, hvw]
    rcases h _ ha he with e | e
    · rw [e, hxw] at hb
      have hr0 : r ≠ 0 := by intro hr0; rw [hr0] at hr; nlinarith [show 0 < t from inv_pos.mpr (norm_pos_iff.mpr hv)]
      exact False.elim ((mul_ne_zero hr0 (inner_self_ne_zero.mpr hw)) hb.symm)
    · rwa [e] at hb
  have hpos : 0 < t * ⟪w, w⟫ :=
    mul_pos (inv_pos.mpr (norm_pos_iff.mpr hv)) (real_inner_self_pos.mpr hw)
  linarith [aux t rfl, aux (-t) (by ring)]

lemma quad_closed {T : Set E} (h : IsQuadric T) : IsClosed T := by
  obtain ⟨q, a, -, ha, rfl⟩ := h
  let Z : Set E := {x : E | MvPolynomial.eval (fun i => x i) q = 0}
  have hc : IsClosed Z := isClosed_eq ((q.continuous_eval).comp
    (show Continuous (fun x : E => (fun i => x i)) by fun_prop)) continuous_const
  apply isClosed_of_closure_subset
  exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
    (subset_closure (mem_connectedComponentIn ha))
    (closure_minimal (connectedComponentIn_subset _ _) hc)

noncomputable def a₀ : E := !₂[1, 0, 0]
noncomputable def a₁ : E := !₂[0, 1, 0]
noncomputable def a₂ : E := !₂[0, 0, 1]

lemma perp_two (n w : E) (hn : n ≠ 0) :
    ∃ v : E, v ≠ 0 ∧ ⟪v, n⟫ = 0 ∧ ⟪w, v⟫ = 0 := by
  by_cases h : cr n w = 0
  · obtain ⟨k, rfl⟩ := par_of_cr hn h
    obtain ⟨u, hu⟩ := exists_trans hn
    exact ⟨cr n u, hu, (real_inner_comm _ _).trans (cr_perp_left n u),
      by simp only [real_inner_smul_left, cr_perp_left, mul_zero]⟩
  · exact ⟨cr n w, h, (real_inner_comm _ _).trans (cr_perp_left _ _), cr_perp_right _ _⟩

noncomputable def flipV (v x : E) := x - (2 * ⟪x, v⟫ / ⟪v, v⟫) • v

lemma flip_twice {v : E} (hv : v ≠ 0) (x : E) : flipV v (flipV v x) = x := by
  have hd : ⟪v, v⟫ ≠ 0 := inner_self_ne_zero.mpr hv
  have hf : ⟪flipV v x, v⟫ = -⟪x, v⟫ := by
    rw [flipV, inner_sub_left, real_inner_smul_left, div_mul_cancel₀ _ hd]
    ring
  rw [flipV, hf, flipV, mul_neg, neg_div, neg_smul]
  abel

lemma flip_norm {v : E} (hv : v ≠ 0) (x : E) : ‖flipV v x‖ = ‖x‖ := by
  have hd : ⟪v, v⟫ ≠ 0 := inner_self_ne_zero.mpr hv
  rw [norm_iff, flipV]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm x v, div_mul_cancel₀ _ hd]
  ring

lemma swap_pair {x y : E} (h : ‖x‖ = ‖y‖) (hn : x ≠ y) : flipV (x - y) x = y := by
  have ht : 2 * ⟪x, x - y⟫ = ⟪x - y, x - y⟫ := by
    simp only [inner_sub_left, inner_sub_right, real_inner_comm x y, (norm_iff x y).mp h]
    ring
  rw [flipV, ht, div_self (inner_self_ne_zero.mpr (sub_ne_zero.mpr hn)), one_smul]
  abel

def TwoHoles (x y : E) := {z : E | ‖z‖ = 1 ∧ z ≠ x ∧ z ≠ y}

lemma sections_two {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : x ≠ y) :
    HasSectionSymmetry (TwoHoles x y) := by
  intro p n hn
  let P := fun z : E => ⟪z - p, n⟫ = 0
  have hf : ∃ v : E, v ≠ 0 ∧ ⟪v, n⟫ = 0 ∧
      ∀ z, P z → (z = x ∨ z = y) → flipV v z = x ∨ flipV v z = y := by
    by_cases h : P x
    · by_cases h' : P y
      · have he := swap_pair (hx.trans hy.symm) hxy
        refine ⟨x - y, sub_ne_zero.mpr hxy, ?_, ?_⟩
        · unfold P at h h'
          rw [inner_sub_left] at h h' ⊢
          linarith
        · rintro z _ (rfl | rfl)
          · exact Or.inr he
          · exact Or.inl ((congrArg (flipV (x - z)) he).symm.trans (flip_twice (sub_ne_zero.mpr hxy) x))
      · obtain ⟨v, hv, hvn, hvx⟩ := perp_two n x hn
        refine ⟨v, hv, hvn, ?_⟩
        rintro z hz (rfl | rfl)
        · left; simp [flipV, hvx]
        · exact (h' hz).elim
    · obtain ⟨v, hv, hvn, hvy⟩ := perp_two n y hn
      refine ⟨v, hv, hvn, ?_⟩
      rintro z hz (rfl | rfl)
      · exact (h hz).elim
      · right; simp [flipV, hvy]
  obtain ⟨v, hv, hvn, hg⟩ := hf
  let a := p - (⟪p, v⟫ / ⟪v, v⟫) • v
  have hav : ⟪a, v⟫ = 0 := by
    unfold a
    rw [inner_sub_left, real_inner_smul_left, div_mul_cancel₀ _ (inner_self_ne_zero.mpr hv), sub_self]
  have hp (z) (hz : P z) : P (flipV v z) := by
    unfold P at *
    simpa only [flipV, inner_sub_left, real_inner_smul_left, hvn, mul_zero, sub_zero] using hz
  have hpair (z) (hz : P z) : (flipV v z = x ∨ flipV v z = y) ↔ (z = x ∨ z = y) := by
    refine ⟨fun h => ?_, hg z hz⟩
    simpa only [flip_twice hv] using hg _ (hp z hz) h
  refine ⟨a, v, ?_, hv, hvn, ?_⟩
  · simp [a, real_inner_smul_left, hvn]
  · intro z hz
    have hza : reflect a v z = flipV v z := by
      unfold reflect flipV
      rw [inner_sub_left, hav, sub_zero]
    rw [hza]
    change (‖z‖ = 1 ∧ z ≠ x ∧ z ≠ y) ↔ (‖flipV v z‖ = 1 ∧ flipV v z ≠ x ∧ flipV v z ≠ y)
    rw [flip_norm hv]
    have := hpair z hz
    tauto


lemma smooth_level {Q : E → ℝ} (hd : ContDiff ℝ ∞ Q)
    (hom : ∀ (t : ℝ) (x : E), Q (t • x) = t ^ 2 * Q x)
    {T : Set E} (h : ∀ x ∈ T, Q x ≠ 0 ∧ ∃ U, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, y ∈ T ↔ Q y = Q x) : SmoothSurface T := by
  intro x hx
  obtain ⟨hne, U, ho, hU, hloc⟩ := h x hx
  refine ⟨U, fun y => Q y - Q x, ho, hU, (hd.sub contDiff_const).contDiffOn, ?_,
    fun y hy => (hloc y hy).trans sub_eq_zero.symm⟩
  intro hzero
  have hh := ((hd.sub (contDiff_const (c := Q x))).differentiable (by simp) x).hasFDerivAt
  rw [hzero] at hh
  have hh1 : HasFDerivAt (fun y => Q y - Q x) (0 : E →L[ℝ] ℝ) ((1 : ℝ) • x) := by simpa using hh
  have h1 := hh1.comp_hasDerivAt (1 : ℝ)
    (show HasDerivAt (fun t : ℝ => t • x) x 1 from by simpa using (hasDerivAt_id' (1 : ℝ)).smul_const x)
  have h2 := (((hasDerivAt_id' (1 : ℝ)).pow 2).mul_const (Q x)).sub_const (Q x)
  have he : (fun y => Q y - Q x) ∘ (fun t : ℝ => t • x) = fun t : ℝ => t ^ 2 * Q x - Q x :=
    funext fun t => by simp only [Function.comp_apply, hom]
  rw [he] at h1
  have ha := h1.unique h2
  simp at ha
  exact hne ha

lemma two_smooth {x y : E} : SmoothSurface (TwoHoles x y) := by
  refine smooth_level (Q := fun z => ⟪z, z⟫) (contDiff_id.inner ℝ contDiff_id)
    (by intro t z; rw [real_inner_smul_left, real_inner_smul_right]; ring) ?_
  rintro z ⟨hz, hx, hy⟩
  refine ⟨by rw [real_inner_self_eq_norm_sq, hz]; norm_num, {x, y}ᶜ,
    (Set.finite_singleton y |>.insert x |>.isClosed).isOpen_compl, by simp [hx, hy], ?_⟩
  intro w hw
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hw
  rw [← norm_iff, hz]
  exact ⟨fun h => h.1, fun h => ⟨h, hw⟩⟩

lemma two_connected {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hne : x ≠ y) :
    IsConnected (TwoHoles x y) := by
  let : Fact (Module.finrank ℝ E = 2 + 1) := ⟨by simp [E]⟩
  let p : Metric.sphere (0 : E) 1 := ⟨x, by simpa [Metric.mem_sphere] using hx⟩
  let q : Metric.sphere (0 : E) 1 := ⟨y, by simpa [Metric.mem_sphere] using hy⟩
  let f := stereographic' 2 p
  have hsource (a) : a ∈ f.source ↔ a ≠ p := by simp [f]
  have htarget (a) : a ∈ f.target := by simp [f]
  have hq : q ∈ f.source := (hsource _).mpr (fun e => hne (congrArg Subtype.val e.symm))
  let g := fun w => (f.symm w).val
  have hg : ContinuousOn g {f q}ᶜ :=
    continuous_subtype_val.comp_continuousOn (f.continuousOn_symm.mono fun w _ => htarget w)
  have he : g '' {f q}ᶜ = TwoHoles x y := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hp := (hsource _).mp (f.map_target (htarget w))
      refine ⟨norm_eq_of_mem_sphere _, fun h => hp (Subtype.ext h), ?_⟩
      intro e
      have e' : f.symm w = q := Subtype.ext e
      exact hw (show w = f q from (f.right_inv (htarget w)).symm.trans (congrArg f e'))
    · rintro ⟨hz, hzx, hzy⟩
      let r : Metric.sphere (0 : E) 1 := ⟨z, by simpa [Metric.mem_sphere] using hz⟩
      have hr := (hsource r).mpr (fun e => hzx (congrArg Subtype.val e))
      exact ⟨f r, fun e => hzy (congrArg Subtype.val (f.injOn hr hq e)),
        congrArg Subtype.val (f.left_inv hr)⟩
  rw [← he]
  exact (isPathConnected_compl_singleton_of_one_lt_rank
    (Module.one_lt_rank_of_one_lt_finrank (by simp)) _).isConnected.image g hg

lemma two_open_ends {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hne : x ≠ y) :
    ¬ IsClosed (TwoHoles x y) := by
  intro hc
  have hs := (isPathConnected_sphere
    (Module.one_lt_rank_of_one_lt_finrank (by simp [E])) (0 : E) (by norm_num : (0:ℝ) ≤ 1)).isConnected
  obtain ⟨z, hz⟩ := (two_connected hx hy hne).nonempty
  have hu : Metric.sphere (0 : E) 1 ⊆ TwoHoles x y ∪ {x,y} := by
    intro w hw
    have hn : ‖w‖ = 1 := by simpa [Metric.mem_sphere] using hw
    simp only [TwoHoles, mem_union, mem_ofPred_eq, hn, mem_insert_iff, mem_singleton_iff]
    tauto
  obtain ⟨w, -, hw, he⟩ := isPreconnected_closed_iff.mp hs.isPreconnected
    _ _ hc (Set.finite_singleton y |>.insert x |>.isClosed) hu
    ⟨z, by simpa [Metric.mem_sphere] using hz.1, hz⟩ ⟨x, by simpa [Metric.mem_sphere] using hx, by simp⟩
  exact (show w = x ∨ w = y from he).elim hw.2.1 hw.2.2

lemma a₀_unit : ‖a₀‖ = 1 := by
  have h : ⟪a₀, a₀⟫ = 1 := by rw [inner3]; simp [a₀]
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg a₀]

lemma a₁_unit : ‖a₁‖ = 1 := by
  have h : ⟪a₁, a₁⟫ = 1 := by rw [inner3]; simp [a₁]
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg a₁]

lemma a₂_unit : ‖a₂‖ = 1 := by
  have h : ⟪a₂, a₂⟫ = 1 := by rw [inner3]; simp [a₂]
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg a₂]

lemma two_no_axis : ¬ IsSurfaceOfRevolution (TwoHoles a₀ a₁) := by
  intro h
  have h₂ : a₂ ∈ TwoHoles a₀ a₁ := by
    refine ⟨a₂_unit, ?_, ?_⟩ <;> intro he <;>
      have := congrArg (fun z : E => z 2) he <;> simp [a₀, a₁, a₂] at this
  have hm : -a₂ ∈ TwoHoles a₀ a₁ := by
    refine ⟨by rw [norm_neg, a₂_unit], ?_, ?_⟩ <;> intro he <;>
      have := congrArg (fun z : E => z 2) he <;> simp [a₀, a₁, a₂] at this
  obtain ⟨v, hv, ha⟩ := through_zero h₂ hm (fun z hz => by
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hz.1, a₂_unit]) h
  have h₀ : cr v a₀ = 0 := by
    refine short_orbit (b := a₁) hv ?_
    intro z hz he
    by_contra! hne
    have hmem : z ∈ TwoHoles a₀ a₁ := ⟨((norm_iff _ _).mpr he).symm.trans a₀_unit, hne⟩
    exact ((ha _ _ hz he).mpr hmem).2.1 rfl
  have h₁ : cr v a₁ = 0 := by
    refine short_orbit (b := a₀) hv ?_
    intro z hz he
    by_contra! hne
    have hmem : z ∈ TwoHoles a₀ a₁ :=
      ⟨((norm_iff _ _).mpr he).symm.trans a₁_unit, hne.2, hne.1⟩
    exact ((ha _ _ hz he).mpr hmem).2.2 rfl
  have e₁ := congrArg (fun z : E => z 2) h₀
  have e₂ := congrArg (fun z : E => z 1) h₀
  have e₀ := congrArg (fun z : E => z 2) h₁
  simp [cr2, cr1, a₀, a₁] at e₁ e₂ e₀
  exact hv (ext3 (by simpa using e₀) (by simpa using e₁) (by simpa using e₂))

/-- Deleting two non-antipodal points works even though the remaining
surface is connected and smooth. It is contained in a quadric, but is
not a component of its zero set. -/
theorem closedness_needed :
    ∃ S : Set E, IsConnected S ∧ SmoothSurface S ∧ HasSectionSymmetry S ∧
      ¬ IsClosed S ∧ ¬ IsQuadric S ∧ ¬ IsSurfaceOfRevolution S := by
  have hn : a₀ ≠ a₁ := by
    intro h
    have := congrArg (fun z : E => z 0) h
    simp [a₀, a₁] at this
  have ho := two_open_ends a₀_unit a₁_unit hn
  exact ⟨TwoHoles a₀ a₁, two_connected a₀_unit a₁_unit hn, two_smooth,
    sections_two a₀_unit a₁_unit hn, ho, fun h => ho (quad_closed h), two_no_axis⟩

end Sol.Scope


/-!
## Two concentric triaxial ellipsoids

The restriction of the common quadratic form to a plane has two orthogonal
principal directions. One line reflection therefore works for both levels.
Along each line through zero there are four intersections, precluding even
containment in a quadratic zero set.
-/
namespace Sol.Scope
open scoped ContDiff RealInnerProductSpace
open Set OMA.S_mo_293892

noncomputable def B (x y : E) : ℝ :=
  x 0 * y 0 + 4 * x 1 * y 1 + 9 * x 2 * y 2

noncomputable def Q (x : E) : ℝ := B x x

def shells : Set E := {x | Q x = 1 ∨ Q x = 4}

lemma B_sym (x y : E) : B x y = B y x := by unfold B; ring
lemma B_sub (x y z : E) : B x (y - z) = B x y - B x z := by
  simp only [B, PiLp.sub_apply]
  ring
lemma B_add (x y z : E) : B x (y + z) = B x y + B x z := by
  simp only [B, PiLp.add_apply]
  ring
lemma B_smul (x y : E) (r : ℝ) : B x (r • y) = r * B x y := by
  simp only [B, PiLp.smul_apply, smul_eq_mul]
  ring

lemma Q_exp (x : E) : Q x = x 0 ^ 2 + 4 * x 1 ^ 2 + 9 * x 2 ^ 2 := by
  unfold Q B
  ring

lemma Q_scale (r : ℝ) (x : E) : Q (r • x) = r ^ 2 * Q x := by
  simp only [Q_exp, PiLp.smul_apply, smul_eq_mul]
  ring

lemma Q_smooth : ContDiff ℝ ∞ Q := by
  unfold Q B
  fun_prop

lemma Q_low (x : E) : ⟪x, x⟫ ≤ Q x := by
  rw [inner3, Q_exp]
  nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]

lemma Q_pos {x : E} (hx : x ≠ 0) : 0 < Q x :=
  (real_inner_self_pos.mpr hx).trans_le (Q_low x)

lemma shells_smooth : SmoothSurface shells := by
  refine smooth_level Q_smooth Q_scale ?_
  intro x hx
  have h₁ : IsClosed {x | Q x = 1} := isClosed_eq Q_smooth.continuous continuous_const
  have h₄ : IsClosed {x | Q x = 4} := isClosed_eq Q_smooth.continuous continuous_const
  rcases hx with h | h
  · refine ⟨by rw [h]; norm_num, _, h₄.isOpen_compl, by change Q x ≠ 4; linarith, ?_⟩
    intro y hy
    change Q y ≠ 4 at hy
    exact ⟨fun e => (Or.resolve_right e hy).trans h.symm, fun e => Or.inl (e.trans h)⟩
  · refine ⟨by rw [h]; norm_num, _, h₁.isOpen_compl, by change Q x ≠ 1; linarith, ?_⟩
    intro y hy
    change Q y ≠ 1 at hy
    exact ⟨fun e => (Or.resolve_left e hy).trans h.symm, fun e => Or.inr (e.trans h)⟩

lemma shells_closed : IsClosed shells :=
  (isClosed_eq Q_smooth.continuous (continuous_const (y := (1 : ℝ)))).union
    (isClosed_eq Q_smooth.continuous continuous_const)

/-- Rotate a vector within the plane by a quarter turn. The mixed term
changes sign up to a positive scalar, so it vanishes somewhere. -/
lemma diagonal_direction {n : E} (hn : n ≠ 0) :
    ∃ v : E, v ≠ 0 ∧ ⟪v, n⟫ = 0 ∧ B v (cr n v) = 0 := by
  obtain ⟨u, hu, hun, -⟩ := perp_two n n hn
  let w := cr n u
  have hnu : ⟪n, u⟫ = 0 := (real_inner_comm _ _).trans hun
  have hnn := real_inner_self_pos.mpr hn
  have huu := real_inner_self_pos.mpr hu
  have hww : 0 < ⟪w, w⟫ := by
    unfold w
    rw [cr_sq, hnu, zero_pow (by decide : 2 ≠ 0), sub_zero]
    exact mul_pos hnn huu
  have hwu : ⟪w, u⟫ = 0 := (real_inner_comm _ _).trans (cr_perp_right n u)
  have hwn : ⟪w, n⟫ = 0 := (real_inner_comm _ _).trans (cr_perp_left n u)
  have hcr : cr n w = (-⟪n, n⟫) • u := by
    have eq : cr n (cr n u) = ⟪n, u⟫ • n - ⟪n, n⟫ • u := by
      apply ext3 <;> simp only [cr0, cr1, cr2, inner3, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] <;> ring
    simpa only [hnu, zero_smul, zero_sub, neg_smul] using eq
  let z := fun t : ℝ => (1 - t) • u + t • w
  let g := fun t => B (z t) (cr n (z t))
  have hc : Continuous g := by
    unfold g B z cr
    fun_prop
  have h0 : g 0 = B u w := by simp [g, z, w]
  have h1 : g 1 = -⟪n, n⟫ * B u w := by
    simp only [g, z, sub_self, zero_smul, one_smul, zero_add, hcr, B_smul, B_sym w u]
  have hex : (0 : ℝ) ∈ g '' Set.Icc 0 1 := by
    rcases le_total (B u w) 0 with h | h
    · exact intermediate_value_Icc zero_le_one hc.continuousOn ⟨by rwa [h0],
        by rw [h1]; exact mul_nonneg_of_nonpos_of_nonpos (by linarith) h⟩
    · exact intermediate_value_Icc' zero_le_one hc.continuousOn
        ⟨by rw [h1]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) h, by rwa [h0]⟩
  obtain ⟨t, -, ht⟩ := hex
  refine ⟨z t, ?_, ?_, ht⟩
  · intro hz
    have e := congrArg (fun a : E => ⟪a, u⟫) hz
    simp only [z, inner_add_left, real_inner_smul_left, hwu, mul_zero, add_zero, inner_zero_left] at e
    have h : t = 1 := by nlinarith
    rw [h] at hz
    simp [z] at hz
    exact (real_inner_self_pos.mp hww) hz
  · simp only [z, inner_add_left, real_inner_smul_left, hun, hwn, mul_zero, add_zero]

lemma principal {v n : E} (hn : n ≠ 0) (hvn : ⟪v, n⟫ = 0)
    (hb : B v (cr n v) = 0) (y : E) (hy : ⟪y, n⟫ = 0) :
    ⟪v, v⟫ * B v y = ⟪y, v⟫ * Q v := by
  have hnv : ⟪n, v⟫ = 0 := (real_inner_comm _ _).trans hvn
  have he := congrArg (B v) (cr_expand n v y)
  simp only [cr_sq, hnv, hy, B_add, B_smul, hb, mul_zero, zero_mul, zero_pow
    (by decide : 2 ≠ 0), sub_zero, zero_add] at he
  apply mul_left_cancel₀ (show ⟪n, n⟫ ≠ 0 from inner_self_ne_zero.mpr hn)
  unfold Q
  linear_combination he

lemma shells_symmetry : HasSectionSymmetry shells := by
  intro p n hn
  obtain ⟨v, hv, hvn, hb⟩ := diagonal_direction hn
  have hd : ⟪v, v⟫ ≠ 0 := inner_self_ne_zero.mpr hv
  let a := p - (B v p / Q v) • v
  have han : ⟪a - p, n⟫ = 0 := by simp [a, real_inner_smul_left, hvn]
  have ha : B v a = 0 := by
    unfold a
    rw [B_sub, B_smul, show B v v = Q v from rfl,
      div_mul_cancel₀ _ (Q_pos hv).ne', sub_self]
  refine ⟨a, v, han, hv, hvn, ?_⟩
  intro x hx
  have hxa : ⟪x - a, n⟫ = 0 := by
    rw [inner_sub_left] at hx han ⊢
    linarith
  have he := principal hn hvn hb _ hxa
  rw [B_sub, ha, sub_zero] at he
  let k := 2 * ⟪x - a, v⟫ / ⟪v, v⟫
  have hk : k * Q v = 2 * B v x := by
    unfold k
    field_simp
    linear_combination -he
  have hq : Q (reflect a v x) = Q x := by
    change B (x - k • v) (x - k • v) = B x x
    rw [B_sub, B_smul, B_sym _ x, B_sub, B_smul, B_sym x v, B_sym _ v, B_sub, B_smul]
    change k * B v v = _ at hk
    linear_combination k * hk
  simp only [shells, mem_ofPred_eq, hq]

open MvPolynomial

lemma shells_algebraic :
    ∃ p : MvPolynomial (Fin 3) ℝ, shells = {x : E | eval (fun i => x i) p = 0} := by
  let q : MvPolynomial (Fin 3) ℝ := X 0 ^ 2 + C 4 * X 1 ^ 2 + C 9 * X 2 ^ 2
  refine ⟨(q - C 1) * (q - C 4), ?_⟩
  ext x
  simp only [shells, mem_ofPred_eq, map_mul, map_sub, mul_eq_zero, sub_eq_zero, eval_C]
  simp only [q, map_add, map_mul, map_pow, eval_C, eval_X, Q_exp]

lemma along_line (q : MvPolynomial (Fin 3) ℝ) (hq : q.totalDegree ≤ 2) (x : E) (t : ℝ) :
    let f := fun r : ℝ => eval (fun i => (r • x) i) q
    6 * f t = (t-1)*(t-2)* f (-1) - 3*(t+1)*(t-2)* f 1 + 2*(t+1)*(t-1)* f 2 := by
  intro f
  let W := fun d : Fin 3 →₀ ℕ => coeff d q * ∏ i ∈ d.support, x i ^ d i
  have he (r : ℝ) : f r = ∑ d ∈ q.support, W d * r ^ (∑ i ∈ d.support, d i) := by
    unfold f
    rw [MvPolynomial.eval_eq]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [W, PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
    ring
  simp only [he, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd2 : ∑ i ∈ d.support, d i ≤ 2 := (le_totalDegree hd).trans hq
  generalize (∑ i ∈ d.support, d i) = n at *
  interval_cases n <;> ring

lemma no_low_degree (q : MvPolynomial (Fin 3) ℝ) (hq : q.totalDegree ≤ 2)
    (h : ∀ x ∈ shells, eval (fun i => x i) q = 0) : q = 0 := by
  have line {x : E} (hx : Q x = 1) (t : ℝ) : eval (fun i => (t • x) i) q = 0 := by
    have he := along_line q hq x t
    dsimp only at he
    have h1 := h ((1 : ℝ) • x) (Or.inl (by rw [Q_scale, hx]; norm_num))
    have hm := h ((-1 : ℝ) • x) (Or.inl (by rw [Q_scale, hx]; norm_num))
    have h2 := h ((2 : ℝ) • x) (Or.inr (by rw [Q_scale, hx]; norm_num))
    rw [hm, h1, h2] at he
    linarith
  have hx (x : E) : eval (fun i => x i) q = 0 := by
    by_cases hx : x = 0
    · simpa [hx] using line (x := a₀) (by simp [Q_exp, a₀]) 0
    let s := Real.sqrt (Q x)
    have hs : 0 < s := Real.sqrt_pos.mpr (Q_pos hx)
    have h1 : Q (s⁻¹ • x) = 1 := by
      rw [Q_scale, inv_pow, show s ^ 2 = Q x from Real.sq_sqrt (Q_pos hx).le,
        inv_mul_cancel₀ (Q_pos hx).ne']
    simpa only [smul_inv_smul₀ hs.ne'] using line h1 s
  apply MvPolynomial.funext
  intro x
  rw [map_zero]
  exact hx (WithLp.toLp 2 x)

lemma shells_disconnected : ¬ IsConnected shells := by
  intro hc
  have h₀ : Q a₀ = 1 := by simp [Q_exp, a₀]
  have h₂ : Q ((2 : ℝ) • a₀) = 4 := by rw [Q_scale, h₀]; norm_num
  obtain ⟨z, -, hz, hz'⟩ := isPreconnected_closed_iff.mp hc.isPreconnected
    {x | Q x = 1} {x | Q x = 4}
    (isClosed_eq Q_smooth.continuous continuous_const)
    (isClosed_eq Q_smooth.continuous continuous_const) (fun _ h => h)
    ⟨a₀, Or.inl h₀, h₀⟩ ⟨(2 : ℝ) • a₀, Or.inr h₂, h₂⟩
  change Q z = 1 at hz
  change Q z = 4 at hz'
  linarith

lemma shells_max {x : E} (hx : x ∈ shells) (he : ⟪x, x⟫ = 4) :
    x = (2 : ℝ) • a₀ ∨ x = -((2 : ℝ) • a₀) := by
  have h : Q x ≤ 4 := by rcases hx with h|h <;> linarith
  rw [Q_exp] at h
  rw [inner3] at he
  have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 2)]
  have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 1)]
  have h0 : x 0 = 2 ∨ x 0 = -2 := by
    apply or_iff_not_imp_left.mpr
    intro hne
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (x 0 - 2) * (x 0 - -2) = 0 by
      rw [h1, h2] at he; nlinarith)).resolve_left
    exact sub_ne_zero.mpr hne
  rcases h0 with h0 | h0
  · left; apply ext3 <;> simp [h0, h1, h2, a₀]
  · right; apply ext3 <;> simp [h0, h1, h2, a₀]

lemma shells_min {x : E} (hx : x ∈ shells) (he : ⟪x, x⟫ = 1/9) :
    x = (1/3 : ℝ) • a₂ ∨ x = -((1/3 : ℝ) • a₂) := by
  have h : 1 ≤ Q x := by rcases hx with h|h <;> linarith
  rw [Q_exp] at h
  rw [inner3] at he
  have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 1)]
  have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0)]
  have h2 : x 2 = 1/3 ∨ x 2 = -(1/3) := by
    rw [← sub_eq_zero, ← sub_eq_zero (a := x 2) (b := -(1/3)), ← mul_eq_zero]
    rw [h0, h1] at he
    nlinarith
  rcases h2 with h2 | h2
  · left; apply ext3 <;> simp [h0, h1, h2, a₂]
  · right; apply ext3 <;> simp [h0, h1, h2, a₂]

lemma shells_no_axis : ¬ IsSurfaceOfRevolution shells := by
  intro h
  let p := (2 : ℝ) • a₀
  let q := (1/3 : ℝ) • a₂
  have hp : p ∈ shells := Or.inr (by simp [p, Q_exp, a₀]; norm_num)
  have hm : -p ∈ shells := Or.inr (by simp [p, Q_exp, a₀]; norm_num)
  have hq : q ∈ shells := Or.inl (by simp [q, Q_exp, a₂]; norm_num)
  have hpp : ⟪p, p⟫ = 4 := by rw [inner3]; simp [p, a₀]; norm_num
  have hqq : ⟪q, q⟫ = 1/9 := by rw [inner3]; simp [q, a₂]; norm_num
  obtain ⟨v, hv, ha⟩ := through_zero hp hm (fun z hz => by
    refine (Q_low z).trans ?_
    rw [hpp]
    rcases hz with hz|hz <;> linarith) h
  have h₀ : cr v p = 0 :=
    short_orbit (b := -p) hv fun z hz he => shells_max ((ha _ _ hz he).mp hp) (he.symm.trans hpp)
  have h₂ : cr v q = 0 :=
    short_orbit (b := -q) hv fun z hz he => shells_min ((ha _ _ hz he).mp hq) (he.symm.trans hqq)
  have e₁ := congrArg (fun z : E => z 2) h₀
  have e₂ := congrArg (fun z : E => z 1) h₀
  have e₀ := congrArg (fun z : E => z 1) h₂
  simp [cr2, cr1, p, q, a₀, a₂] at e₁ e₂ e₀
  apply hv
  apply ext3 <;> simp only [PiLp.zero_apply] <;> linarith

/-- Without connectedness the classification can fail for a closed smooth
algebraic set, even if "quadric" were relaxed to containment. -/
theorem connectedness_needed :
    ∃ S : Set E, IsClosed S ∧ SmoothSurface S ∧ HasSectionSymmetry S ∧
      ¬ IsConnected S ∧ ¬ IsQuadric S ∧ ¬ IsSurfaceOfRevolution S ∧
      (∃ p : MvPolynomial (Fin 3) ℝ, S = {x : E | eval (fun i => x i) p = 0}) ∧
      ∀ q : MvPolynomial (Fin 3) ℝ, q.totalDegree ≤ 2 →
        (∀ x ∈ S, eval (fun i => x i) q = 0) → q = 0 := by
  refine ⟨shells, shells_closed, shells_smooth, shells_symmetry, shells_disconnected,
    ?_, shells_no_axis, shells_algebraic, no_low_degree⟩
  rintro ⟨q, a, -, ha, he⟩
  exact shells_disconnected (he.symm ▸ isConnected_connectedComponentIn_iff.mpr ha)

end Sol.Scope


theorem OMA.solution : type_of% @OMA.S_mo_293892.main := by
  intro S hcl hconn hsm hsy
  refine Sol.classify_four S hcl hconn ?_ hsy
  intro x hx
  obtain ⟨U, f, ho, hu, hc, hd, he⟩ := hsm x hx
  exact ⟨U, f, ho, hu, hc.of_le (WithTop.coe_le_coe.2 (le_top : (4 : ℕ∞) ≤ ⊤)), hd, he⟩
