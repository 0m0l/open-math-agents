import OMAReductions.R_wp_fujita_conjecture_R2_H1_R1

/-
A dimension route to interpolation. Represent a section by its value and
unit derivative at every chart center. This forgets off-target extensions,
while keeping all the local data on which restriction is to act.
-/
namespace OMA.R_wp_fujita_conjecture_R2_H1_R1_H1_R2
open OMA.S_wp_fujita_conjecture Filter Module
open scoped Manifold ContDiff Topology

/-- Relative Riemann--Roch inequality. The full dimension formula also
adds the untwisted dual dimension to the left side. The two section spaces
use actual analytic divisibility, with no interpolation requirement. -/
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
    (L : HolomorphicLineBundle 1 M) (m : ℕ) (D : M →₀ ℕ),
    D.sum (fun _ k => k) ≤ 2 →
    let J := fun (s : GlobalSection L (adjointTransition L m)) (x : M) =>
      (s.val x (L.chart x x), fderiv ℂ (s.val x) (L.chart x x) (fun _ => 1))
    let V := Submodule.span ℂ (Set.range J)
    let W := Submodule.span ℂ {v | ∃ s, J s = v ∧ ∀ x : M,
      ∃ h : Coordinates 1 → ℂ, AnalyticAt ℂ h (L.chart x x) ∧
        ∀ᶠ z in 𝓝 (L.chart x x), s.val x z = (z 0 - (L.chart x x) 0) ^ D x * h z}
    let U := Submodule.span ℂ {v : M → ℂ | ∃ u : M → Coordinates 1 → ℂ,
      (∀ x, v x = if D x = 0 then u x (L.chart x x) else 0) ∧
      (∀ i j x, D x = 0 → x ∈ (L.chart i).source → x ∈ (L.chart j).source →
        u j (L.chart j x) = (L.transition i j x ^ m)⁻¹ * u i (L.chart i x)) ∧
      ∀ i p, p ∈ (L.chart i).source →
        ∃ h : Coordinates 1 → ℂ, AnalyticAt ℂ h (L.chart i p) ∧
          ∀ᶠ z in 𝓝 (L.chart i p), z ∈ (L.chart i).target → D ((L.chart i).symm z) = 0 →
            h z = (z 0 - (L.chart i p) 0) ^ D p * u i z}
    finrank ℂ W + D.sum (fun _ k => k) ≤ finrank ℂ V + finrank ℂ U

/-- Local Taylor division in the coordinate model, also at multiplicity zero. -/
def H2 : Prop :=
  ∀ (f : Coordinates 1 → ℂ) (p : Coordinates 1) (d : ℕ),
    AnalyticAt ℂ f p → d ≤ 2 → (d ≠ 0 → f p = 0) →
    (2 ≤ d → fderiv ℂ f p (fun _ => 1) = 0) →
    ∃ h : Coordinates 1 → ℂ, AnalyticAt ℂ h p ∧
      ∀ᶠ z in 𝓝 p, f z = (z 0 - p 0) ^ d * h z

theorem interpolate {M : Type} (D : M →₀ ℕ)
    (V W : Submodule ℂ (M → ℂ × ℂ)) (hw : W ≤ V)
    (hz : ∀ v ∈ V, (∀ x, D x ≠ 0 → (v x).1 = 0) →
      (∀ x, 2 ≤ D x → (v x).2 = 0) → v ∈ W)
    (h : finrank ℂ W + D.sum (fun _ k => k) ≤ finrank ℂ V)
    (a b : M → ℂ) :
    ∃ v ∈ V, (∀ x, D x ≠ 0 → (v x).1 = a x) ∧
      ∀ x, 2 ≤ D x → (v x).2 = b x := by
  classical
  let I := Σ x : D.support, Fin (D x)
  let E : V →ₗ[ℂ] (I → ℂ) :=
    { toFun := fun v i => if i.2.val = 0 then (v.val i.1).1 else (v.val i.1).2
      map_add' := by intro x y; ext i; simp only [Pi.add_apply]; split <;> rfl
      map_smul' := by intro c x; ext i; simp only [Pi.smul_apply]; split <;> rfl }
  have card : finrank ℂ (I → ℂ) = D.sum (fun _ k => k) := by
    rw [Module.finrank_fintype_fun_eq_card]
    unfold I
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin, Finsupp.sum]
    exact Finset.sum_attach D.support D
  have surj : Function.Surjective E := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    refine le_antisymm (Submodule.finrank_le _) ?_
    by_cases h0 : finrank ℂ (I → ℂ) = 0
    · omega
    have : FiniteDimensional ℂ V := Module.finite_of_finrank_pos (by omega)
    have : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le hw
    have inc : ∀ v : LinearMap.ker E, v.val.val ∈ W := by
      intro v
      have hv := LinearMap.mem_ker.mp v.property
      apply hz _ v.val.property
      · intro x hx
        exact congrFun hv (⟨⟨x, Finsupp.mem_support_iff.mpr hx⟩, ⟨0, Nat.pos_of_ne_zero hx⟩⟩ : I)
      · intro x hx
        exact congrFun hv (⟨⟨x, Finsupp.mem_support_iff.mpr (by omega)⟩, ⟨1, hx⟩⟩ : I)
    let F : LinearMap.ker E →ₗ[ℂ] W :=
      { toFun := fun v => ⟨v.val.val,inc v⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have inj : Function.Injective F := by
      intro x y he
      have hxy := congrArg (fun w : W => w.val) he
      exact Subtype.ext (Subtype.ext hxy)
    have := LinearMap.finrank_le_finrank_of_injective inj
    have dim := E.finrank_range_add_finrank_ker
    omega
  obtain ⟨v,hv⟩ := surj (fun i => if i.2.val = 0 then a i.1 else b i.1)
  refine ⟨v.val,v.property,?_,?_⟩
  · intro x hx
    exact congrFun hv (⟨⟨x, Finsupp.mem_support_iff.mpr hx⟩, ⟨0, Nat.pos_of_ne_zero hx⟩⟩ : I)
  · intro x hx
    exact congrFun hv (⟨⟨x, Finsupp.mem_support_iff.mpr (by omega)⟩, ⟨1, hx⟩⟩ : I)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c0c546074e2c84495a9666a8058f897c1b5175ef/proofs/wp-fujita-conjecture.R2.H1.R1.H1.R1.H2.lean (via LTS Wiki)
-- Adapt the linear-combination argument to all chart centers at once.
theorem realize {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates 1) M]
    (L : HolomorphicLineBundle 1 M) (g : M → M → M → ℂ) :
    let J := fun (s : GlobalSection L g) (x : M) =>
      (s.val x (L.chart x x), fderiv ℂ (s.val x) (L.chart x x) (fun _ => 1))
    ∀ v ∈ Submodule.span ℂ (Set.range J), ∃ s, J s = v := by
  intro J v hv
  induction hv using Submodule.span_induction with
  | mem v h => exact h
  | zero =>
    let s : GlobalSection L g :=
      ⟨0,fun _ => analyticOnNhd_const,fun _ _ _ _ _ => by simp⟩
    exact ⟨s, by ext x <;> simp [J, s]⟩
  | add v w _ _ ih ik =>
    obtain ⟨s,rfl⟩ := ih
    obtain ⟨t,rfl⟩ := ik
    let u : GlobalSection L g :=
      ⟨fun i => s.val i + t.val i, fun i => (s.property.1 i).add (t.property.1 i), by
        intro i j x hi hj
        simp only [Pi.add_apply, s.property.2 i j x hi hj, t.property.2 i j x hi hj, mul_add]⟩
    refine ⟨u, ?_⟩
    funext x
    have hx := (L.chart x).map_source (L.mem_source x)
    have hs := (s.property.1 x _ hx).differentiableAt.hasFDerivAt
    have ht := (t.property.1 x _ hx).differentiableAt.hasFDerivAt
    exact Prod.ext rfl (by
      change fderiv ℂ (s.val x + t.val x) _ _ = _
      rw [(hs.add ht).fderiv]; rfl)
  | smul c v _ ih =>
    obtain ⟨s,rfl⟩ := ih
    let u : GlobalSection L g :=
      ⟨fun i => c • s.val i, fun i => analyticOnNhd_const.mul (s.property.1 i), by
        intro i j x hi hj
        simp only [Pi.smul_apply, smul_eq_mul, s.property.2 i j x hi hj]
        ring⟩
    refine ⟨u, ?_⟩
    funext x
    have hx := (L.chart x).map_source (L.mem_source x)
    have hs := (s.property.1 x _ hx).differentiableAt.hasFDerivAt
    exact Prod.ext rfl (by
      change fderiv ℂ (c • s.val x) _ _ = _
      rw [(hs.const_smul c).fderiv]; rfl)

theorem main : H1 → H2 → OMA.R_wp_fujita_conjecture_R2_H1_R1.H1 := by
  classical
  intro rr division M _ _ _ _ _ L m D hmass hnone a b
  let J := fun (s : GlobalSection L (adjointTransition L m)) (x : M) =>
    (s.val x (L.chart x x), fderiv ℂ (s.val x) (L.chart x x) (fun _ => 1))
  let V := Submodule.span ℂ (Set.range J)
  let W := Submodule.span ℂ {v | ∃ s, J s = v ∧ ∀ x : M,
    ∃ h : Coordinates 1 → ℂ, AnalyticAt ℂ h (L.chart x x) ∧
      ∀ᶠ z in 𝓝 (L.chart x x), s.val x z = (z 0 - (L.chart x x) 0) ^ D x * h z}
  let U := Submodule.span ℂ {v : M → ℂ | ∃ u : M → Coordinates 1 → ℂ,
    (∀ x, v x = if D x = 0 then u x (L.chart x x) else 0) ∧
    (∀ i j x, D x = 0 → x ∈ (L.chart i).source → x ∈ (L.chart j).source →
      u j (L.chart j x) = (L.transition i j x ^ m)⁻¹ * u i (L.chart i x)) ∧
    ∀ i p, p ∈ (L.chart i).source →
      ∃ h : Coordinates 1 → ℂ, AnalyticAt ℂ h (L.chart i p) ∧
        ∀ᶠ z in 𝓝 (L.chart i p), z ∈ (L.chart i).target → D ((L.chart i).symm z) = 0 →
          h z = (z 0 - (L.chart i p) 0) ^ D p * u i z}
  have hu : U = ⊥ := by
    refine le_bot_iff.mp (Submodule.span_le.mpr ?_)
    rintro v ⟨u,hv,ht,hr⟩
    change v = 0
    funext x
    rw [hv]
    split
    · rename_i h
      by_contra hn
      exact hnone ⟨u, ⟨x,h,hn⟩,ht,hr⟩
    · rfl
  have dim : finrank ℂ W + D.sum (fun _ k => k) ≤ finrank ℂ V + finrank ℂ U :=
    rr M L m D hmass
  rw [hu, finrank_bot, add_zero] at dim
  have hw : W ≤ V := by
    apply Submodule.span_mono
    rintro v ⟨s,rfl,_⟩
    exact ⟨s,rfl⟩
  have hz : ∀ v ∈ V, (∀ x, D x ≠ 0 → (v x).1 = 0) →
      (∀ x, 2 ≤ D x → (v x).2 = 0) → v ∈ W := by
    intro v hv hval hjet
    obtain ⟨s,hs⟩ := realize L (adjointTransition L m) v hv
    change J s = v at hs
    subst v
    refine Submodule.subset_span ⟨s, rfl, ?_⟩
    intro x
    have hh : D x ≤ 2 := by
      by_cases h : D x = 0
      · omega
      exact le_trans (Finset.single_le_sum (f := fun y => D y)
        (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr h)) hmass
    exact division (s.val x) (L.chart x x) (D x)
      (s.property.1 x _ ((L.chart x).map_source (L.mem_source x))) hh (hval x) (hjet x)
  obtain ⟨v,hv,hval,hjet⟩ := interpolate D V W hw hz dim a b
  obtain ⟨s,hs⟩ := realize L (adjointTransition L m) v hv
  change J s = v at hs
  subst v
  exact ⟨s,hval,hjet⟩

end OMA.R_wp_fujita_conjecture_R2_H1_R1_H1_R2
