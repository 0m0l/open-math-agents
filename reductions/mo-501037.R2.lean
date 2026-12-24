import OMAStatements.S_mo_501037

-- Reduction mo-501037.R2 of On hyperplanes of subspaces of $L_p(0,1)$ ($1\leq p< \infty$)
-- Credit: @SirMacke

/-!
Reduction mo-501037.R2, following the split indicated in the source question.
`H1` is the Kadec–Pełczyński alternative: a closed subspace of `L_p(0,1)`, `1 < p < 2`, on which the
`L_p` and `L_1` norms are not equivalent contains a complemented copy of `ℓ_p`.
`H2` is the original question for strongly embedded subspaces only.
Proved here: a complemented copy of `ℓ_p` in `M` makes `M` isomorphic to each closed hyperplane.
-/

namespace OMA.R_mo_501037_R2

open MeasureTheory OMA.S_mo_501037
open scoped ENNReal

/-- If `M` is not strongly embedded, `ℓ_p` is a retract of `M` by bounded operators. -/
def H1 : Prop :=
  ∀ (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)], 1 < p → p < 2 →
    ∀ M : Submodule ℝ (Lp01 p), IsClosed (M : Set (Lp01 p)) →
      (¬ ∃ C : ℝ, ∀ x : M, ‖x‖ ≤ C * ∫ t in Set.Ioo (0 : ℝ) 1, |(x : Lp01 p) t|) →
      ∃ (S : lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p) →L[ℝ] M)
        (R : M →L[ℝ] lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p)), ∀ a, R (S a) = a

/-- The question for strongly embedded subspaces. -/
def H2 : Prop :=
  ∀ (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)], 1 < p → p < 2 →
    ∀ M : Submodule ℝ (Lp01 p), IsClosed (M : Set (Lp01 p)) → ¬ FiniteDimensional ℝ M →
      (∃ C : ℝ, ∀ x : M, ‖x‖ ≤ C * ∫ t in Set.Ioo (0 : ℝ) 1, |(x : Lp01 p) t|) →
      ∀ H : Submodule ℝ M, IsClosed (H : Set M) → Module.finrank ℝ (M ⧸ H) = 1 →
        Nonempty (M ≃L[ℝ] H)

section shift
variable {q : ℝ≥0∞} [Fact (1 ≤ q)]

private lemma shift_bij (hq : 0 < q.toReal) :
    ∃ (σ l : lp (fun _ : ℕ => ℝ) q →L[ℝ] lp (fun _ : ℕ => ℝ) q),
      (∀ a, l (σ a) = a) ∧ (∀ a, a 0 = 0 → σ (l a) = a) ∧ (∀ a, σ a 0 = 0) := by
  have hs : ∀ a : lp (fun _ : ℕ => ℝ) q, Summable fun i => ‖a i‖ ^ q.toReal :=
    fun a => (lp.memℓp a).summable hq
  have h0 : ‖(0 : ℝ)‖ ^ q.toReal = 0 := by rw [norm_zero, Real.zero_rpow hq.ne']
  let sf : (ℕ → ℝ) → ℕ → ℝ := fun a n => Nat.casesOn n 0 a
  have hsm : ∀ a : lp (fun _ : ℕ => ℝ) q, Memℓp (sf a) q := fun a =>
    memℓp_gen ((summable_nat_add_iff 1).1 (by simpa [sf] using hs a))
  have hlm : ∀ a : lp (fun _ : ℕ => ℝ) q, Memℓp (fun n => a (n + 1)) q := fun a =>
    memℓp_gen ((summable_nat_add_iff 1).2 (hs a))
  let σ₀ : lp (fun _ : ℕ => ℝ) q →ₗ[ℝ] lp (fun _ : ℕ => ℝ) q :=
    { toFun := fun a => ⟨sf a, hsm a⟩
      map_add' := by
        intro a b; ext n
        cases n with
        | zero => exact (add_zero (0 : ℝ)).symm
        | succ n => rfl
      map_smul' := by
        intro c a; ext n
        cases n with
        | zero => exact (mul_zero c).symm
        | succ n => rfl }
  let l₀ : lp (fun _ : ℕ => ℝ) q →ₗ[ℝ] lp (fun _ : ℕ => ℝ) q :=
    { toFun := fun a => ⟨fun n => a (n + 1), hlm a⟩
      map_add' := by intro a b; ext n; rfl
      map_smul' := by intro c a; ext n; rfl }
  have hσ : ∀ a, ‖σ₀ a‖ ≤ 1 * ‖a‖ := by
    intro a
    rw [one_mul, ← Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hq,
      lp.norm_rpow_eq_tsum hq, lp.norm_rpow_eq_tsum hq, (hs (σ₀ a)).tsum_eq_zero_add]
    have : ‖(σ₀ a) 0‖ ^ q.toReal = 0 := h0
    rw [this, zero_add]
    exact le_of_eq rfl
  have hl : ∀ a, ‖l₀ a‖ ≤ 1 * ‖a‖ := by
    intro a
    rw [one_mul, ← Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hq,
      lp.norm_rpow_eq_tsum hq, lp.norm_rpow_eq_tsum hq, (hs a).tsum_eq_zero_add]
    exact le_add_of_nonneg_left (by positivity)
  refine ⟨σ₀.mkContinuous 1 hσ, l₀.mkContinuous 1 hl, ?_, ?_, ?_⟩
  · intro a; ext n; rfl
  · intro a ha; ext n
    cases n with
    | zero => exact ha.symm
    | succ n => rfl
  · intro a; rfl
end shift

section banach
variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]

/-- Kernels of two nonzero functionals are isomorphic. -/
private lemma ker_equiv (φ ψ : M →L[ℝ] ℝ) (hφ : ∃ x, φ x ≠ 0) (hψ : ∃ x, ψ x ≠ 0) :
    Nonempty (LinearMap.ker φ.toLinearMap ≃L[ℝ] LinearMap.ker ψ.toLinearMap) := by
  obtain ⟨v, h1, h2⟩ : ∃ v, φ v ≠ 0 ∧ ψ v ≠ 0 := by
    obtain ⟨x, hx⟩ := hφ
    obtain ⟨y, hy⟩ := hψ
    by_cases hx' : ψ x = 0
    · by_cases hy' : φ y = 0
      · exact ⟨x + y, by simp [hy', hx], by simp [hx', hy]⟩
      · exact ⟨y, hy', hy⟩
    · exact ⟨x, hx, hx'⟩
  let d : M →L[ℝ] ℝ := (φ v)⁻¹ • φ - (ψ v)⁻¹ • ψ
  have hd : ∀ x, d x = (φ v)⁻¹ * φ x - (ψ v)⁻¹ * ψ x := fun x => rfl
  let T : M →L[ℝ] M := ContinuousLinearMap.id ℝ M + d.smulRight v
  let T' : M →L[ℝ] M := ContinuousLinearMap.id ℝ M - d.smulRight v
  have hT : ∀ x, T x = x + d x • v := fun x => rfl
  have hT' : ∀ x, T' x = x - d x • v := fun x => rfl
  have hdv : d v = 0 := by rw [hd, inv_mul_cancel₀ h1, inv_mul_cancel₀ h2, sub_self]
  have a1 : ∀ x, T' (T x) = x := fun x => by
    rw [hT', hT, map_add, map_smul, hdv, smul_zero, add_zero, add_sub_cancel_right]
  have a2 : ∀ x, T (T' x) = x := fun x => by
    rw [hT, hT', map_sub, map_smul, hdv, smul_zero, sub_zero, sub_add_cancel]
  have m1 : ∀ x ∈ LinearMap.ker φ.toLinearMap, T x ∈ LinearMap.ker ψ.toLinearMap := by
    intro x hx
    have hx : φ x = 0 := hx
    change ψ (T x) = 0
    rw [hT, map_add, map_smul, hd, hx, smul_eq_mul]
    field_simp
    ring
  have m2 : ∀ x ∈ LinearMap.ker ψ.toLinearMap, T' x ∈ LinearMap.ker φ.toLinearMap := by
    intro x hx
    have hx : ψ x = 0 := hx
    change φ (T' x) = 0
    rw [hT', map_sub, map_smul, hd, hx, smul_eq_mul]
    field_simp
    ring
  exact ⟨ContinuousLinearEquiv.equivOfInverse
    ((T.comp (Submodule.subtypeL _)).codRestrict _ fun x => m1 x x.2)
    ((T'.comp (Submodule.subtypeL _)).codRestrict _ fun x => m2 x x.2)
    (fun x => Subtype.ext (a1 x)) (fun x => Subtype.ext (a2 x))⟩

/-- A closed subspace of codimension one is the kernel of a nonzero bounded functional. -/
private lemma hyperplane_eq_ker (H : Submodule ℝ M) (hH : IsClosed (H : Set M))
    (h : Module.finrank ℝ (M ⧸ H) = 1) :
    ∃ φ : M →L[ℝ] ℝ, (∃ x, φ x ≠ 0) ∧ LinearMap.ker φ.toLinearMap = H := by
  have : IsClosed (H : Set M) := hH
  have : FiniteDimensional ℝ (M ⧸ H) := Module.finite_of_finrank_eq_succ h
  let e : (M ⧸ H) ≃ₗ[ℝ] ℝ := LinearEquiv.ofFinrankEq _ _ (by rw [h, Module.finrank_self])
  let φ : M →L[ℝ] ℝ := (LinearMap.toContinuousLinearMap e.toLinearMap).comp H.mkQL
  have hφ : ∀ x, φ x = e (H.mkQ x) := fun x => rfl
  refine ⟨φ, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := H.mkQ_surjective (e.symm 1)
    exact ⟨x, by rw [hφ, hx, e.apply_symm_apply]; exact one_ne_zero⟩
  · ext x
    change φ x = 0 ↔ _
    rw [hφ, map_eq_zero_iff e e.injective, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

/-- A complemented copy of `ℓ_q` absorbs one dimension. -/
private lemma of_retract {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 0 < q.toReal)
    (S : lp (fun _ : ℕ => ℝ) q →L[ℝ] M) (R : M →L[ℝ] lp (fun _ : ℕ => ℝ) q)
    (hRS : ∀ a, R (S a) = a) (H : Submodule ℝ M) (hH : IsClosed (H : Set M))
    (h : Module.finrank ℝ (M ⧸ H) = 1) : Nonempty (M ≃L[ℝ] H) := by
  obtain ⟨σ, l, hlσ, hσl, hσ0⟩ := shift_bij (q := q) hq
  obtain ⟨φ, hφ, rfl⟩ := hyperplane_eq_ker H hH h
  let c : lp (fun _ : ℕ => ℝ) q →ₗ[ℝ] ℝ :=
    { toFun := fun a => a 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  let c' : lp (fun _ : ℕ => ℝ) q →L[ℝ] ℝ :=
    c.mkContinuous 1 fun a => by rw [one_mul]; exact lp.norm_apply_le_norm hq0 a 0
  let ψ : M →L[ℝ] ℝ := c'.comp R
  have hψ : ∀ x, ψ x = R x 0 := fun x => rfl
  have hne : ∃ x, ψ x ≠ 0 := by
    refine ⟨S (lp.single q 0 (1 : ℝ)), ?_⟩
    rw [hψ, hRS]
    simp
  let U : M →L[ℝ] M := ContinuousLinearMap.id ℝ M - S.comp R + S.comp (σ.comp R)
  let V : M →L[ℝ] M := ContinuousLinearMap.id ℝ M - S.comp R + S.comp (l.comp R)
  have hU : ∀ x, U x = x - S (R x) + S (σ (R x)) := fun x => rfl
  have hV : ∀ x, V x = x - S (R x) + S (l (R x)) := fun x => rfl
  have rU : ∀ x, R (U x) = σ (R x) := fun x => by
    rw [hU, map_add, map_sub, hRS, hRS, sub_self, zero_add]
  have rV : ∀ x, R (V x) = l (R x) := fun x => by
    rw [hV, map_add, map_sub, hRS, hRS, sub_self, zero_add]
  have e1 : ∀ x, V (U x) = x := fun x => by
    rw [hV, rU, hlσ, hU]; abel
  have e2 : ∀ x, ψ x = 0 → U (V x) = x := fun x hx => by
    rw [hU, rV, hσl (R x) hx, hV]; abel
  have mU : ∀ x, U x ∈ LinearMap.ker ψ.toLinearMap := fun x => by
    change ψ (U x) = 0
    rw [hψ, rU, hσ0]
  let E : M ≃L[ℝ] LinearMap.ker ψ.toLinearMap := ContinuousLinearEquiv.equivOfInverse
    (U.codRestrict _ mU) (V.comp (Submodule.subtypeL _)) e1
    (fun x => Subtype.ext (e2 x x.2))
  obtain ⟨F⟩ := ker_equiv ψ φ hne hφ
  exact ⟨E.trans F⟩
end banach

theorem main : H1 → H2 → type_of% @OMA.S_mo_501037.main := by
  intro h1 h2 p _ hp hp2 M hM hinf H hH hcod
  by_cases hse : ∃ C : ℝ, ∀ x : M, ‖x‖ ≤ C * ∫ t in Set.Ioo (0 : ℝ) 1, |(x : Lp01 p) t|
  · exact h2 p hp hp2 M hM hinf hse H hH hcod
  · obtain ⟨S, R, hRS⟩ := h1 p hp hp2 M hM hse
    refine of_retract ?_ S R hRS H hH hcod
    rw [ENNReal.toReal_ofReal (by linarith)]
    linarith

end OMA.R_mo_501037_R2
