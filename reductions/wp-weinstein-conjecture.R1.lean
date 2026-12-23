import OMAStatements.S_wp_weinstein_conjecture
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic

/-! Pointwise Reeb existence and uniqueness, and a discrete closing criterion.
The bounded time window is independent of the discretization. -/
namespace OMA.R_wp_weinstein_conjecture_R1
open OMA.S_wp_weinstein_conjecture
open scoped ContDiff Manifold
universe u

theorem reebLinear {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (a : V →ₗ[ℝ] ℝ) (b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (ha : a ≠ 0)
    (alt : ∀ x, b x x = 0)
    (nd : ∀ x, a x = 0 → (∀ y, a y = 0 → b x y = 0) → x = 0) :
    ∃! x, a x = 1 ∧ ∀ y, b x y = 0 := by
  let L : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := b + a.smulRight a
  have e (x y : V) : L x y = b x y + a x * a y := by simp [L]
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro x hx
    have z : a x = 0 := by
      have eq := e x x
      rw [hx,alt] at eq
      simpa using eq.symm
    exact nd x z (fun y _ => by simpa [hx,z] using (e x y).symm)
  have sur : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := ℝ) (V := V)).symm).mp inj
  obtain ⟨x,hx⟩ := sur a
  have z : a x = 1 := by
    have eq := e x x
    rw [hx,alt] at eq
    have nz : a x ≠ 0 := by
      intro h
      have h0 := nd x h (fun y hy => by simpa [hx,h,hy] using (e x y).symm)
      exact ha (by rw [← hx,h0,map_zero])
    exact mul_left_cancel₀ nz (by linarith : a x * a x = a x * 1)
  refine ⟨x,⟨z,fun y => by have h := e x y; rw [hx,z] at h; linarith⟩,?_⟩
  intro y hy
  apply inj
  rw [hx]
  ext v
  simp [e,hy.1,hy.2]

theorem altPull {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V →L[ℝ] W)
    (D : W →L[ℝ] W →L[ℝ] ℝ) :
    ∃ b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ, ∀ x y, b x y = D (L x) (L y) - D (L y) (L x) := by
  let f : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun x y => D (L x) (L y))
      (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  exact ⟨f - f.flip, fun x y => rfl⟩

theorem reeb {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M]
    (α : OneForm n M) (ha : IsContactForm α) (p : M) :
    ∃! x, α p x = 1 ∧ ∀ y, exteriorDerivative α p x y = 0 := by
  let : FiniteDimensional ℝ (TangentSpace (𝓘(ℝ, Model n)) p) :=
    inferInstanceAs (FiniteDimensional ℝ (Model n))
  let chart := extChartAt (𝓘(ℝ, Model n)) p
  let L : Model n →L[ℝ] Model n := mfderiv (𝓘(ℝ, Model n)) (𝓘(ℝ, Model n)) chart p
  obtain ⟨b,hb⟩ := altPull L (fderiv ℝ (formInChart α p) (chart p))
  have e (x y : TangentSpace (𝓘(ℝ, Model n)) p) :
      exteriorDerivative α p x y = b x y := (hb x y).symm
  have nz : (α p).toLinearMap ≠ 0 := by
    intro he
    apply (ha.2 p).1
    ext v
    exact LinearMap.congr_fun he v
  have alt (x : Model n) : b x x = 0 := by rw [hb,sub_self]
  have nd : ∀ x, α p x = 0 → (∀ y, α p y = 0 → b x y = 0) → x = 0 := by
    intro x hx hx'
    exact (ha.2 p).2 x hx (fun y hy => (e x y).trans (hx' y hy))
  simp only [e]
  exact reebLinear (α p).toLinearMap b nz alt nd

theorem accumulated {P : Type u} (F : ℝ → P → P) (D : P → P → ℝ)
    (zero : ∀ p, F 0 p = p)
    (act : ∀ s t p, F (s+t) p = F s (F t p))
    (self : ∀ p, D p p = 0)
    (tri : ∀ x y z, D x z ≤ D x y + D y z)
    {B C : ℝ} (hc : 0 < C)
    (lip : ∀ t : ℝ, 0 ≤ t → t ≤ B → ∀ x y, D (F t x) (F t y) ≤ C * D x y)
    {N : ℕ} {h : ℝ} (hh : 0 < h) (hb : N*h ≤ B)
    (z : ℕ → P) (closed : z N = z 0)
    (err : ∀ i < N, D (F h (z i)) (z (i+1)) ≤ 1 / (N : ℝ)^2) :
    D (F (N*h) (z 0)) (z 0) ≤ N * (C * (1 / (N : ℝ)^2)) := by
  let w := fun i : ℕ => F (N*h - i*h) (z i)
  have chain (i : ℕ) (hi : i ≤ N) :
      D (w 0) (w i) ≤ i * (C * (1 / (N : ℝ)^2)) := by
    induction i with
    | zero => simp [self]
    | succ i ih =>
      let t := (N : ℝ)*h - ((i : ℝ)+1)*h
      have ht : 0 ≤ t := sub_nonneg.mpr (mul_le_mul_of_nonneg_right
        (by exact_mod_cast hi) hh.le)
      have ht' : t ≤ B := (sub_le_self _ (by positivity)).trans hb
      have e : D (w i) (w (i+1)) ≤ C * (1 / (N : ℝ)^2) := by
        have e₁ : w i = F t (F h (z i)) := by
          rw [← act, show t + h = N*h - i*h by unfold t; ring]
        have e₂ : w (i+1) = F t (z (i+1)) := by simp [w,t]
        rw [e₁,e₂]
        exact (lip t ht ht' _ _).trans (mul_le_mul_of_nonneg_left (err i hi) hc.le)
      refine (tri _ (w i) _).trans ?_
      rw [Nat.cast_succ, add_mul, one_mul]
      exact add_le_add (ih (by omega)) e
  have hN : w N = z 0 := by simp only [w,sub_self,zero,closed]
  have h0 : w 0 = F (N*h) (z 0) := by simp [w]
  simpa only [hN,h0] using chain N le_rfl

theorem returnPoint {P : Type u} [TopologicalSpace P] [CompactSpace P] [Nonempty P]
    (F : ℝ → P → P) (D : P → P → ℝ)
    (cont : Continuous (fun v : ℝ × P => D (F v.1 v.2) v.2))
    (sep : ∀ x y, D x y ≤ 0 → x = y)
    {a b C : ℝ} (ha : 0 < a) (hb : a ≤ b)
    (ret : ∀ N : ℕ, 0 < N → ∃ t ∈ Set.Icc a b, ∃ p,
      D (F t p) p ≤ N * (C * (1 / (N : ℝ)^2))) :
    ∃ t : ℝ, 0 < t ∧ ∃ p, F t p = p := by
  let K := Set.Icc a b ×ˢ (Set.univ : Set P)
  have ne : K.Nonempty := ⟨(a,Classical.arbitrary P),⟨le_rfl,hb⟩,Set.mem_univ _⟩
  have cp : IsCompact K := isCompact_Icc.prod isCompact_univ
  obtain ⟨⟨t,p⟩,ht,hm⟩ := cp.exists_isMinOn ne cont.continuousOn
  refine ⟨t,ha.trans_le ht.1.1,p,sep _ _ ?_⟩
  by_contra! hpos
  obtain ⟨N,hN⟩ := exists_nat_gt (max 0 (C / D (F t p) p))
  have hn := lt_of_le_of_lt (le_max_left _ _) hN
  have hs := lt_of_le_of_lt (le_max_right _ _) hN
  obtain ⟨s,hs',q,hq⟩ := ret N (by exact_mod_cast hn)
  have lo : D (F t p) p ≤ D (F s q) q := hm (show (s,q) ∈ K from ⟨hs', Set.mem_univ _⟩)
  have bound : D (F t p) p ≤ C / (N : ℝ) := by
    refine (lo.trans hq).trans_eq ?_
    field_simp
  exact (not_lt.mpr ((le_div_iff₀ hn).mp bound)) (by
    rw [mul_comm]
    exact (div_lt_iff₀ hpos).mp hs)

theorem codePoints (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] :
    ∃ f : M → Set ℕ, Function.Injective f := by
  classical
  obtain ⟨b,hb,_,base⟩ := TopologicalSpace.exists_countable_basis M
  obtain ⟨g,hg⟩ := hb.to_subtype
  refine ⟨fun x => g '' {U : b | x ∈ U.val}, ?_⟩
  intro x y he
  dsimp only at he
  by_contra h
  obtain ⟨U,hU,hx,hy⟩ := base.exists_subset_of_mem_open
    (show x ∈ ({y}ᶜ : Set M) from h) isOpen_compl_singleton
  have hm : g ⟨U,hU⟩ ∈ g '' {V : b | y ∈ V.val} := by
    rw [← he]
    exact ⟨⟨U,hU⟩,hx,rfl⟩
  obtain ⟨V,hV,eq⟩ := hm
  have hv := hg eq
  subst V
  exact hy hV rfl

theorem chartsMove {M : Type u} {P : Type} [TopologicalSpace M] [TopologicalSpace P]
    (n : ℕ) [ChartedSpace (Model n) M] [IsManifold (𝓘(ℝ, Model n)) ∞ M] (e : P ≃ₜ M) :
    ∃ c : ChartedSpace (Model n) P, IsManifold (𝓘(ℝ, Model n)) ∞ P ∧
      ∀ p : P, chartAt (Model n) p = e.transOpenPartialHomeomorph (chartAt (Model n) (e p)) := by
  let c : ChartedSpace (Model n) P := {
    atlas := Set.range (fun p : P => e.transOpenPartialHomeomorph (chartAt (Model n) (e p)))
    chartAt := fun p => e.transOpenPartialHomeomorph (chartAt (Model n) (e p))
    mem_chart_source := fun _ => mem_chart_source _ _
    chart_mem_atlas := fun p => ⟨p,rfl⟩ }
  refine ⟨c,?_,fun _ => rfl⟩
  refine { compatible := ?_ }
  rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
  have eq (a b : OpenPartialHomeomorph M (Model n)) :
      (e.transOpenPartialHomeomorph a).symm.trans (e.transOpenPartialHomeomorph b) =
        a.symm.trans b := by
    apply OpenPartialHomeomorph.ext
    · intro x; change b (e (e.symm (a.symm x))) = b (a.symm x); simp
    · intro x; change a (e (e.symm (b.symm x))) = a (b.symm x); simp
    · ext x
      change (x ∈ a.target ∧ e (e.symm (a.symm x)) ∈ b.source) ↔
        (x ∈ a.target ∧ a.symm x ∈ b.source)
      simp
  rw [eq]
  exact StructureGroupoid.compatible _ (chart_mem_atlas _ _) (chart_mem_atlas _ _)

section Transport
variable {n : ℕ} {M : Type u} {P : Type} [TopologicalSpace M] [TopologicalSpace P]
  [ChartedSpace (Model n) M] [ChartedSpace (Model n) P] (e : P ≃ₜ M)
  (ec : ∀ p : P, chartAt (Model n) p = e.transOpenPartialHomeomorph (chartAt (Model n) (e p)))

include ec in
theorem movedCharts (p : P) :
    (∀ q, extChartAt (𝓘(ℝ, Model n)) p q = extChartAt (𝓘(ℝ, Model n)) (e p) (e q)) ∧
    (∀ y, (extChartAt (𝓘(ℝ, Model n)) p).symm y = e.symm ((extChartAt (𝓘(ℝ, Model n)) (e p)).symm y)) ∧
    (extChartAt (𝓘(ℝ, Model n)) p).target = (extChartAt (𝓘(ℝ, Model n)) (e p)).target := by
  unfold extChartAt
  rw [ec]
  exact ⟨fun _ => rfl, fun _ => rfl,rfl⟩

include ec in
theorem movedInv (p : P) (y : Model n) :
    (mfderiv (𝓘(ℝ, Model n)) (𝓘(ℝ, Model n)) (extChartAt (𝓘(ℝ, Model n)) p).symm y : Model n →L[ℝ] Model n) =
    (mfderiv (𝓘(ℝ, Model n)) (𝓘(ℝ, Model n)) (extChartAt (𝓘(ℝ, Model n)) (e p)).symm y : Model n →L[ℝ] Model n) := by
  have eq : writtenInExtChartAt (𝓘(ℝ, Model n)) (𝓘(ℝ, Model n)) y (extChartAt (𝓘(ℝ, Model n)) p).symm =
      writtenInExtChartAt (𝓘(ℝ, Model n)) (𝓘(ℝ, Model n)) y (extChartAt (𝓘(ℝ, Model n)) (e p)).symm := by
    funext z
    simp only [writtenInExtChartAt,Function.comp_apply,(movedCharts e ec _).1,
      (movedCharts e ec p).2.1,e.apply_symm_apply]
  have hc : ContinuousAt (extChartAt (𝓘(ℝ, Model n)) p).symm y ↔
      ContinuousAt (extChartAt (𝓘(ℝ, Model n)) (e p)).symm y := by
    constructor
    · intro h
      have h' := e.continuous.continuousAt.comp h
      simpa only [Function.comp_def,(movedCharts e ec p).2.1,e.apply_symm_apply] using h'
    · intro h
      rw [show ⇑(extChartAt (𝓘(ℝ, Model n)) p).symm = e.symm ∘ (extChartAt (𝓘(ℝ, Model n)) (e p)).symm from
        funext (movedCharts e ec p).2.1]
      exact e.symm.continuous.continuousAt.comp h
  have iff : MDifferentiableAt (𝓘(ℝ, Model n)) (𝓘(ℝ, Model n)) (extChartAt (𝓘(ℝ, Model n)) p).symm y ↔
      MDifferentiableAt (𝓘(ℝ, Model n)) (𝓘(ℝ, Model n)) (extChartAt (𝓘(ℝ, Model n)) (e p)).symm y := by
    rw [mdifferentiableAt_iff,mdifferentiableAt_iff,hc,eq]
  classical
  unfold mfderiv
  apply if_congr iff
  · rw [eq]
  · rfl

include ec in
theorem movedFwd (p : P) :
    (mfderiv (𝓘(ℝ, Model n)) (𝓘(ℝ, Model n)) (extChartAt (𝓘(ℝ, Model n)) p) p : Model n →L[ℝ] Model n) =
    (mfderiv (𝓘(ℝ, Model n)) (𝓘(ℝ, Model n)) (extChartAt (𝓘(ℝ, Model n)) (e p)) (e p) : Model n →L[ℝ] Model n) := by
  have eq : writtenInExtChartAt (𝓘(ℝ, Model n)) (𝓘(ℝ, Model n)) p (extChartAt (𝓘(ℝ, Model n)) p) =
      writtenInExtChartAt (𝓘(ℝ, Model n)) (𝓘(ℝ, Model n)) (e p) (extChartAt (𝓘(ℝ, Model n)) (e p)) := by
    funext z
    simp only [writtenInExtChartAt,Function.comp_apply,(movedCharts e ec p).1,
      (movedCharts e ec p).2.1,e.apply_symm_apply]
  have iff : MDifferentiableAt (𝓘(ℝ, Model n)) (𝓘(ℝ, Model n)) (extChartAt (𝓘(ℝ, Model n)) p) p ↔
      MDifferentiableAt (𝓘(ℝ, Model n)) (𝓘(ℝ, Model n)) (extChartAt (𝓘(ℝ, Model n)) (e p)) (e p) := by
    rw [mdifferentiableAt_iff,mdifferentiableAt_iff,eq,(movedCharts e ec p).1]
    exact and_congr (iff_of_true (continuousAt_extChartAt ..) (continuousAt_extChartAt ..)) Iff.rfl
  classical
  unfold mfderiv
  apply if_congr iff
  · rw [eq,(movedCharts e ec p).1]
  · rfl

include ec in
theorem movedContact (α : OneForm n M) (ha : IsContactForm α) :
    IsContactForm (n := n) (M := P) (fun p => α (e p)) ∧
    ∀ (p : P) (x y : Model n), exteriorDerivative (n := n) (M := P)
      (fun r => α (e r)) p x y = exteriorDerivative α (e p) x y := by
  let β : OneForm n P := fun p => α (e p)
  have hf (p : P) : formInChart β p = formInChart α (e p) := by
    funext y
    ext v
    change (α (e ((extChartAt (𝓘(ℝ, Model n)) p).symm y)) : Model n →L[ℝ] ℝ)
      ((mfderiv (𝓘(ℝ, Model n)) (𝓘(ℝ, Model n)) (extChartAt (𝓘(ℝ, Model n)) p).symm y : Model n →L[ℝ] Model n) v) = _
    rw [movedInv e ec, (movedCharts e ec p).2.1, e.apply_symm_apply]
    rfl
  have hd (p : P) (x y : Model n) :
      exteriorDerivative β p x y = exteriorDerivative α (e p) x y := by
    simp only [exteriorDerivative,hf,(movedCharts e ec p).1,movedFwd e ec] <;> rfl
  refine ⟨⟨?_,?_⟩,hd⟩
  · intro p
    change ContDiffOn ℝ ∞ (formInChart β p) _
    rw [hf,(movedCharts e ec p).2.2]
    exact ha.1 _
  · intro p
    refine ⟨(ha.2 (e p)).1, fun v h h' => (ha.2 (e p)).2 v h ?_⟩
    exact fun w hw => (hd p v w).symm.trans (h' w hw)

include ec in
theorem movedCurve (X : (p : P) → TangentSpace (𝓘(ℝ, Model n)) p) (γ : ℝ → P)
    (h : IsMIntegralCurve γ X) :
    IsMIntegralCurve (I := (𝓘(ℝ, Model n))) (e ∘ γ) (fun p : M => (X (e.symm p) : TangentSpace (𝓘(ℝ, Model n)) p)) := by
  intro t
  have he : writtenInExtChartAt 𝓘(ℝ, ℝ) (𝓘(ℝ, Model n)) t (e ∘ γ) =
      writtenInExtChartAt 𝓘(ℝ, ℝ) (𝓘(ℝ, Model n)) t γ := by
    funext s
    simp only [writtenInExtChartAt, Function.comp_apply, (movedCharts e ec _).1]
  refine ⟨e.continuous.continuousAt.comp (h t).1,?_⟩
  rw [he]
  have aux (q : P) (hq : q = γ t) :
      HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℝ, ℝ) (𝓘(ℝ, Model n)) t γ)
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X q : Model n)) (Set.range ⇑𝓘(ℝ, ℝ))
        (extChartAt 𝓘(ℝ, ℝ) t t) := by
    subst q
    exact (h t).2
  exact aux _ (e.symm_apply_apply (γ t))

include ec in
theorem liftOrbit (α : OneForm n M)
    (X : (p : P) → TangentSpace (𝓘(ℝ, Model n)) p) (γ : ℝ → P) (T : ℝ)
    (hr : ∀ p, α (e p) (X p) = 1 ∧ ∀ v, exteriorDerivative α (e p) (X p) v = 0)
    (ht : 0 < T) (hp : Function.Periodic γ T) (hi : IsMIntegralCurve γ X) :
    ∃ (Y : (p : M) → TangentSpace (𝓘(ℝ, Model n)) p) (δ : ℝ → M) (s : ℝ),
      (∀ p, α p (Y p) = 1 ∧ ∀ v, exteriorDerivative α p (Y p) v = 0) ∧
      0 < s ∧ Function.Periodic δ s ∧ IsMIntegralCurve δ Y := by
  refine ⟨fun p => X (e.symm p), e ∘ γ, T, ?_, ht, fun t => congrArg e (hp t),
    movedCurve e ec X γ hi⟩
  intro p
  have aux (q : P) (hq : e q = p) :
      α p (X q) = 1 ∧ ∀ v, exteriorDerivative α p (X q) v = 0 := by
    subst p
    exact hr q
  exact aux _ (e.apply_symm_apply p)
end Transport

/-- Global flow and bounded-time control in a separating distance. -/
def H1 : Prop := ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Model n) M]
    [IsManifold (𝓘(ℝ, Model n)) ∞ M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [Nonempty M] (α : OneForm n M), IsContactForm α →
    ∀ X : (p : M) → TangentSpace (𝓘(ℝ, Model n)) p,
    (∀ p, α p (X p) = 1 ∧ ∀ v, exteriorDerivative α p (X p) v = 0) →
    ∃ (F : ℝ → M → M) (D : M → M → ℝ),
    (∀ p, F 0 p = p) ∧ (∀ s t p, F (s+t) p = F s (F t p)) ∧
    (∀ p, IsMIntegralCurve (fun t => F t p) X) ∧
    Continuous (fun v : ℝ × M => D (F v.1 v.2) v.2) ∧
    (∀ p, D p p = 0) ∧ (∀ x y, D x y ≤ 0 → x = y) ∧
    (∀ x y z, D x z ≤ D x y + D y z) ∧
    (∀ B : ℝ, 0 < B → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → t ≤ B →
      ∀ x y, D (F t x) (F t y) ≤ C * D x y)

/-- Discrete closing problem. Total times are bounded away from zero
and infinity independently of the number of steps. -/
def H2 : Prop := ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Model n) M]
    [IsManifold (𝓘(ℝ, Model n)) ∞ M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [Nonempty M] (α : OneForm n M), IsContactForm α →
    ∀ X : (p : M) → TangentSpace (𝓘(ℝ, Model n)) p,
    (∀ p, α p (X p) = 1 ∧ ∀ v, exteriorDerivative α p (X p) v = 0) →
    ∀ (F : ℝ → M → M) (D : M → M → ℝ),
    ((∀ p, F 0 p = p) ∧ (∀ s t p, F (s+t) p = F s (F t p)) ∧
    (∀ p, IsMIntegralCurve (fun t => F t p) X) ∧
    Continuous (fun v : ℝ × M => D (F v.1 v.2) v.2) ∧
    (∀ p, D p p = 0) ∧ (∀ x y, D x y ≤ 0 → x = y) ∧
    (∀ x y z, D x z ≤ D x y + D y z) ∧
    (∀ B : ℝ, 0 < B → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → t ≤ B →
      ∀ x y, D (F t x) (F t y) ≤ C * D x y)) →
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ N : ℕ, 0 < N →
      ∃ (h : ℝ) (z : ℕ → M), 0 < h ∧ N*h ∈ Set.Icc a b ∧ z N = z 0 ∧
        ∀ i < N, D (F h (z i)) (z (i+1)) ≤ 1 / (N : ℝ)^2

theorem smallOrbit (h₁ : H1) (h₂ : H2) (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Model n) M] [IsManifold (𝓘(ℝ, Model n)) ∞ M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [Nonempty M] (α : OneForm n M)
    (ha : IsContactForm α) :
    ∃ (X : (p : M) → TangentSpace (𝓘(ℝ, Model n)) p) (γ : ℝ → M) (T : ℝ),
      (∀ p, α p (X p) = 1 ∧ ∀ v, exteriorDerivative α p (X p) v = 0) ∧
      0 < T ∧ Function.Periodic γ T ∧ IsMIntegralCurve γ X := by
  choose X spec using fun p => (reeb α ha p).exists
  obtain ⟨F,D,hf⟩ := h₁ n M α ha X spec
  obtain ⟨a,b,ha',hb,loops⟩ := h₂ n M α ha X spec F D hf
  obtain ⟨zero,act,curve,cont,self,sep,tri,lip⟩ := hf
  obtain ⟨C,hc,hl⟩ := lip b (ha'.trans_le hb)
  have ret : ∀ N : ℕ, 0 < N → ∃ t ∈ Set.Icc a b, ∃ p,
      D (F t p) p ≤ N * (C * (1 / (N : ℝ)^2)) := by
    intro N hN
    obtain ⟨h,z,hh,ht,hz,err⟩ := loops N hN
    exact ⟨N*h,ht,z 0,accumulated F D zero act self tri hc hl hh ht.2 z hz err⟩
  obtain ⟨t,ht,p,hp⟩ := returnPoint F D cont sep ha' hb ret
  refine ⟨X,(fun s => F s p),t,spec,ht,?_,curve p⟩
  intro s
  exact (act s t p).trans (congrArg (F s) hp)

theorem main : H1 → H2 → type_of% @OMA.S_wp_weinstein_conjecture.main := by
  intro h₁ h₂ n M _ _ _ _ _ _ _ α ha
  obtain ⟨f,hf⟩ := codePoints M
  let P := ↥(Set.range f)
  let g : P ≃ M := (Equiv.ofInjective f hf).symm
  let : TopologicalSpace P := TopologicalSpace.induced g inferInstance
  let e := g.toHomeomorphOfIsInducing ⟨rfl⟩
  let : SecondCountableTopology P := e.secondCountableTopology
  let : T2Space P := e.symm.t2Space
  let : CompactSpace P := e.symm.compactSpace
  let : Nonempty P := ⟨e.symm (Classical.arbitrary M)⟩
  obtain ⟨c,hm,ec⟩ := chartsMove n e
  obtain ⟨hβ,hd⟩ := movedContact e ec α ha
  obtain ⟨X,γ,T,hr,ht,hp,hi⟩ := smallOrbit h₁ h₂ n P _ hβ
  apply liftOrbit e ec α X γ T _ ht hp hi
  exact fun p => ⟨(hr p).1,fun v => (hd p (X p) v).symm.trans ((hr p).2 v)⟩

end OMA.R_wp_weinstein_conjecture_R1
