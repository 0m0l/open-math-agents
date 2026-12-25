import Mathlib.Algebra.Module.Projective
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.MvPowerSeries.Basic

/-!
# MathOverflow 479986: Quillen-Suslin theorem for non-strict polydiscs in the sense of Berkovich

Let `K` be a complete non-archimedean field of mixed characteristic `(0, p)` and choose
`ρ₁, ..., ρₙ ∈ ℝ_{>0}` (not necessarily in `√|Kˣ|`). Is every finite projective module over the
non-strict Berkovich polydisc algebra `K⟨ρ₁⁻¹ t₁, ..., ρₙ⁻¹ tₙ⟩` free?

Source: https://mathoverflow.net/questions/479986
-/

namespace OMA.S_mo_479986

universe u v

/-- A non-archimedean normed field `K` has mixed characteristic `(0, p)` if `K` has characteristic
`0`, `p` is prime, and the residue field `{x : K | ‖x‖ ≤ 1} / {x : K | ‖x‖ < 1}` has
characteristic `p` (i.e., `‖(p : K)‖ < 1`, equivalently `∀ m : ℕ, ‖(m : K)‖ < 1 ↔ p ∣ m`). -/
def IsMixedCharacteristic (K : Type u) [NormedField K] [IsUltrametricDist K] (p : ℕ) : Prop :=
  CharZero K ∧ p.Prime ∧ ‖(p : K)‖ < 1

/-- The polyradius weight `ρ^α = ∏ᵢ ρᵢ^{αᵢ}` of a multi-index `α : Fin n →₀ ℕ`. -/
noncomputable def polyradiusWeight {n : ℕ} (ρ : Fin n → ℝ) (α : Fin n →₀ ℕ) : ℝ :=
  Finset.univ.prod fun i => ρ i ^ α i

/-- A formal power series `f = ∑_α c_α t^α ∈ K⟦t₁, ..., tₙ⟧` belongs to the Berkovich polydisc
algebra `K⟨ρ₁⁻¹ t₁, ..., ρₙ⁻¹ tₙ⟩` if `‖c_α‖ · ρ^α → 0` along the cofinite filter on
multi-indices (equivalently as `|α| → ∞`). -/
def IsRestrictedSeries {K : Type u} [NormedField K] {n : ℕ} (ρ : Fin n → ℝ)
    (f : MvPowerSeries (Fin n) K) : Prop :=
  Filter.Tendsto
    (fun α : Fin n →₀ ℕ => ‖MvPowerSeries.coeff α f‖ * polyradiusWeight ρ α)
    Filter.cofinite (nhds 0)

/-- The `K`-subalgebra `K⟨ρ₁⁻¹ t₁, ..., ρₙ⁻¹ tₙ⟩ ⊆ K⟦t₁, ..., tₙ⟧` of restricted power series on
the closed Berkovich polydisc of polyradius `ρ = (ρ₁, ..., ρₙ) ∈ (ℝ_{>0})^n`. -/
noncomputable def polydiscAlgebra (K : Type u) [NormedField K] [IsUltrametricDist K]
    {n : ℕ} (ρ : Fin n → ℝ) (hρ : ∀ i, 0 < ρ i) :
    Subalgebra K (MvPowerSeries (Fin n) K) where
  carrier := {f | IsRestrictedSeries ρ f}
  algebraMap_mem' c :=
    tendsto_const_nhds.congr'
      ((Filter.eventually_cofinite_ne (0 : Fin n →₀ ℕ)).mono fun α hα =>
        (zero_mul (polyradiusWeight ρ α)).symm.trans
          (congrArg (· * polyradiusWeight ρ α)
            (norm_zero.symm.trans
              (congrArg norm ((MvPowerSeries.coeff_C α c).trans (if_neg hα)).symm))))
  add_mem' {f g} hf hg :=
    have hw : ∀ α : Fin n →₀ ℕ, 0 ≤ polyradiusWeight ρ α := fun α =>
      Finset.prod_nonneg fun i _ => le_of_lt (pow_pos (hρ i) (α i))
    squeeze_zero
      (fun α => mul_nonneg (norm_nonneg _) (hw α))
      (fun α =>
        (mul_le_mul_of_nonneg_right
          ((congrArg norm (map_add (MvPowerSeries.coeff α) f g)).le.trans (norm_add_le _ _))
          (hw α)).trans_eq (add_mul _ _ _))
      ((Filter.Tendsto.add hf hg).trans_eq (congrArg nhds (add_zero 0)))
  mul_mem' {f g} hf hg :=
    have hw : ∀ α : Fin n →₀ ℕ, 0 < polyradiusWeight ρ α := fun α =>
      Finset.prod_pos fun i _ => pow_pos (hρ i) (α i)
    have hw_add : ∀ β γ : Fin n →₀ ℕ,
        polyradiusWeight ρ (β + γ) = polyradiusWeight ρ β * polyradiusWeight ρ γ := fun β γ =>
      (Finset.prod_congr rfl fun i _ => pow_add (ρ i) (β i) (γ i)).trans Finset.prod_mul_distrib
    have hfin : ∀ {h : MvPowerSeries (Fin n) K}, IsRestrictedSeries ρ h →
        ∀ {δ : ℝ}, 0 < δ →
        {α : Fin n →₀ ℕ | δ ≤ ‖MvPowerSeries.coeff α h‖ * polyradiusWeight ρ α}.Finite :=
      fun {_} hh {δ} hδ => (Filter.eventually_cofinite.mp <|
        (Metric.tendsto_nhds.mp hh δ hδ).mono fun _ hlt hge =>
          not_lt_of_ge hge
            ((le_abs_self _).trans_lt
              ((congrArg abs (sub_zero _)).symm.trans_lt
                ((Real.dist_eq _ _).symm.trans_lt hlt)))).subset fun _ h => not_not.mpr h
    have hbdd : ∀ {h : MvPowerSeries (Fin n) K}, IsRestrictedSeries ρ h →
        ∃ M : ℝ, 0 < M ∧ ∀ α, ‖MvPowerSeries.coeff α h‖ * polyradiusWeight ρ α ≤ M :=
      fun {h} hh =>
        have hs := hfin hh zero_lt_one
        ⟨1 + hs.toFinset.sum (fun α => ‖MvPowerSeries.coeff α h‖ * polyradiusWeight ρ α),
          add_pos_of_pos_of_nonneg zero_lt_one
            (Finset.sum_nonneg fun α _ => mul_nonneg (norm_nonneg _) (le_of_lt (hw α))),
          fun α =>
            dite (1 ≤ ‖MvPowerSeries.coeff α h‖ * polyradiusWeight ρ α)
              (fun hα =>
                (Finset.single_le_sum
                  (f := fun β => ‖MvPowerSeries.coeff β h‖ * polyradiusWeight ρ β)
                  (fun β _ => mul_nonneg (norm_nonneg _) (le_of_lt (hw β)))
                  (hs.mem_toFinset.mpr hα)).trans (le_add_of_nonneg_left zero_le_one))
              (fun hα =>
                (le_of_not_ge hα).trans
                  (le_add_of_nonneg_right
                    (Finset.sum_nonneg fun β _ =>
                      mul_nonneg (norm_nonneg _) (le_of_lt (hw β)))))⟩
    Metric.tendsto_nhds.mpr fun ε hε =>
      Exists.elim (hbdd hf) fun Mf ⟨hMf, hMfb⟩ =>
      Exists.elim (hbdd hg) fun Mg ⟨hMg, hMgb⟩ =>
      have hsf := hfin hf (div_pos (half_pos hε) hMg)
      have hsg := hfin hg (div_pos (half_pos hε) hMf)
      Filter.mem_cofinite.mpr <|
        (hsf.image2 (· + ·) hsg).subset fun α hα =>
          have hge : ε ≤ ‖MvPowerSeries.coeff α (f * g)‖ * polyradiusWeight ρ α :=
            le_of_not_gt fun hlt =>
              hα ((Real.dist_eq _ _).trans_lt <|
                (congrArg abs (sub_zero _)).trans_lt <|
                (abs_of_nonneg (mul_nonneg (norm_nonneg _) (le_of_lt (hw α)))).trans_lt hlt)
          have hterm : ∃ q ∈ Finset.antidiagonal α,
              ε / 2 ≤ (‖MvPowerSeries.coeff q.1 f‖ * polyradiusWeight ρ q.1) *
                (‖MvPowerSeries.coeff q.2 g‖ * polyradiusWeight ρ q.2) :=
            Classical.byContradiction fun hno =>
              have hle : ‖MvPowerSeries.coeff α (f * g)‖ ≤ (ε / 2) / polyradiusWeight ρ α :=
                (congrArg norm (MvPowerSeries.coeff_mul α f g)).le.trans <|
                  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
                    (le_of_lt (div_pos (half_pos hε) (hw α))) fun q hq =>
                      (le_div_iff₀ (hw α)).mpr <|
                        ((congrArg (· * polyradiusWeight ρ α) (norm_mul _ _)).trans
                          ((congrArg (_ * ·)
                            ((congrArg (polyradiusWeight ρ)
                              (Finset.mem_antidiagonal.mp hq)).symm.trans
                              (hw_add q.1 q.2))).trans
                            (mul_mul_mul_comm _ _ _ _))).le.trans <|
                          le_of_not_ge fun hqge => hno ⟨q, hq, hqge⟩
              not_lt_of_ge hge (((le_div_iff₀ (hw α)).mp hle).trans_lt (half_lt_self hε))
          Exists.elim hterm fun q ⟨hq, hqε⟩ =>
            ⟨q.1,
              le_of_not_gt fun (h1 : _ < (ε / 2) / Mg) =>
                not_lt_of_ge hqε
                  ((mul_comm _ _).trans_lt <|
                    (mul_lt_mul_of_nonneg_of_pos' (hMgb q.2) h1
                      (mul_nonneg (norm_nonneg _) (le_of_lt (hw q.1))) hMg).trans_eq
                      ((mul_comm _ _).trans (div_mul_cancel₀ (ε / 2) (ne_of_gt hMg)))),
              q.2,
              le_of_not_gt fun (h2 : _ < (ε / 2) / Mf) =>
                not_lt_of_ge hqε
                  ((mul_lt_mul_of_nonneg_of_pos' (hMfb q.1) h2
                    (mul_nonneg (norm_nonneg _) (le_of_lt (hw q.2))) hMf).trans_eq
                    ((mul_comm _ _).trans (div_mul_cancel₀ (ε / 2) (ne_of_gt hMf)))),
              Finset.mem_antidiagonal.mp hq⟩

/-- Every finite projective module over a Berkovich polydisc algebra `K⟨ρ₁⁻¹ t₁, ..., ρₙ⁻¹ tₙ⟩`
over a complete non-archimedean field `K` of mixed characteristic `(0, p)` with arbitrary positive
radii `ρ₁, ..., ρₙ ∈ ℝ_{>0}` (including non-strict polydiscs where some `ρᵢ ∉ √|Kˣ|`) is free. -/
theorem main :
    ∀ (K : Type u) [NormedField K] [CompleteSpace K] [IsUltrametricDist K] (p : ℕ),
      IsMixedCharacteristic K p →
      ∀ (n : ℕ) (ρ : Fin n → ℝ) (hρ : ∀ i, 0 < ρ i)
        (P : Type v) [AddCommGroup P] [Module (polydiscAlgebra K ρ hρ) P]
        [Module.Finite (polydiscAlgebra K ρ hρ) P]
        [Module.Projective (polydiscAlgebra K ρ hρ) P],
        Module.Free (polydiscAlgebra K ρ hρ) P := by
  sorry

end OMA.S_mo_479986
