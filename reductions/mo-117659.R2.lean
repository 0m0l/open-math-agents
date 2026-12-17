import OMAStatements.S_mo_117659

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_117659_R2

open OMA.S_mo_117659 (Sph IsRoundSphere MobiusGen IsMobius)

/-- A nonconstant sphere self-map with an ambient affine extension is the restriction of
an orthogonal linear map. This needs neither the circle condition nor general position. -/
def H1 : Prop :=
  ∀ (n : ℕ), let E := EuclideanSpace ℝ (Fin (n + 1));
    ∀ (f : Sph n → Sph n) (A : E →ₗ[ℝ] E) (b : E),
      (∃ x y : Sph n, f x ≠ f y) →
      (∀ x : Sph n, (f x : E) = A (x : E) + b) →
      ∃ U : E ≃ₗᵢ[ℝ] E, ∀ x : Sph n, (f x : E) = U (x : E)

/-- The non-affine remainder: one orthogonal-sphere inversion on the output side
suffices to give the map an ambient affine extension. -/
def H2 : Prop :=
  ∀ (n : ℕ), let E := EuclideanSpace ℝ (Fin (n + 1));
    1 < n → ∀ (f : Sph n → Sph n),
      (∀ C : Set E, IsRoundSphere n 2 C →
        ∃ C' : Set E, IsRoundSphere n 2 C' ∧
          ∀ x : Sph n, (x : E) ∈ C → ((f x : Sph n) : E) ∈ C') →
      (∃ p : Fin (n + 3) → Sph n, Function.Injective p ∧ (∀ i, p i ∈ Set.range f) ∧
        ∀ i : Fin (n + 3), ¬ ∃ T : Set E, IsRoundSphere n n T ∧
          ∀ j : Fin (n + 3), j ≠ i → (p j : E) ∈ T) →
      (¬ ∃ (A : E →ₗ[ℝ] E) (b : E), ∀ x : Sph n, (f x : E) = A (x : E) + b) →
      ∃ (c : E) (g : Sph n → Sph n), 1 < ‖c‖ ∧
        (∀ z : Sph n, (g z : E) =
          EuclideanGeometry.inversion c (Real.sqrt (‖c‖ ^ 2 - 1)) (z : E)) ∧
        (∃ (A : E →ₗ[ℝ] E) (b : E), ∀ x : Sph n, (g (f x) : E) = A (x : E) + b)

lemma inversion_properties (n : ℕ) (c : EuclideanSpace ℝ (Fin (n + 1)))
    (g : Sph n → Sph n) (hc : 1 < ‖c‖)
    (hg : ∀ z : Sph n, (g z : EuclideanSpace ℝ (Fin (n + 1))) =
      EuclideanGeometry.inversion c (Real.sqrt (‖c‖ ^ 2 - 1))
        (z : EuclideanSpace ℝ (Fin (n + 1)))) :
    g ∈ MobiusGen n ∧ Function.Involutive g := by
  have hr : 0 < ‖c‖ ^ 2 - 1 := by
    have hh := mul_pos (sub_pos.mpr hc) (by positivity : 0 < ‖c‖ + 1)
    nlinarith only [hh]
  constructor
  · right
    refine ⟨c, hc, fun z => (hg z).trans ?_⟩
    rw [EuclideanGeometry.inversion, dist_eq_norm, div_pow, Real.sq_sqrt hr.le]
    exact add_comm _ _
  · intro z
    apply Subtype.ext
    rw [hg (g z), hg z]
    exact EuclideanGeometry.inversion_inversion c (Real.sqrt_pos.2 hr).ne' _

theorem main : H1 → H2 → type_of% @OMA.S_mo_117659.main := by
  intro h1 h2 n hn f hcir hp
  have hf : ∃ x y : Sph n, f x ≠ f y := by
    obtain ⟨p, hpinj, hpr, _⟩ := hp
    let i : Fin (n + 3) := ⟨0, by omega⟩
    let j : Fin (n + 3) := ⟨1, by omega⟩
    have hij : i ≠ j := by
      intro h
      have hv : (0 : ℕ) = 1 := congrArg Fin.val h
      omega
    obtain ⟨x, hx⟩ := hpr i
    obtain ⟨y, hy⟩ := hpr j
    exact ⟨x, y, fun h => hij (hpinj (hx.symm.trans (h.trans hy)))⟩
  let E := EuclideanSpace ℝ (Fin (n + 1))
  by_cases ha : ∃ (A : E →ₗ[ℝ] E) (b : E), ∀ x : Sph n, (f x : E) = A (x : E) + b
  · obtain ⟨A, b, hab⟩ := ha
    change f ∈ Submonoid.closure (MobiusGen n)
    exact Submonoid.subset_closure (Or.inl (h1 n f A b hf hab))
  · obtain ⟨c, g, hc, hg, A, b, hab⟩ := h2 n hn f hcir hp ha
    obtain ⟨hggen, hgg⟩ := inversion_properties n c g hc hg
    let k : Function.End (Sph n) := fun x => g (f x)
    have hk : ∃ x y : Sph n, k x ≠ k y := by
      obtain ⟨x, y, hxy⟩ := hf
      exact ⟨x, y, fun h => hxy (hgg.injective h)⟩
    have hkgen : k ∈ MobiusGen n := Or.inl (h1 n k A b hk hab)
    let u : Function.End (Sph n) := g
    have heq : u * k = f := by
      funext x
      exact hgg (f x)
    change f ∈ Submonoid.closure (MobiusGen n)
    rw [← heq]
    exact (Submonoid.closure (MobiusGen n)).mul_mem
      (Submonoid.subset_closure hggen) (Submonoid.subset_closure hkgen)

end OMA.R_mo_117659_R2
