import OMAStatements.S_arxiv_1912_00614
import Mathlib

/-!
# Reduction to tangled ideal clutters

Maximal deletion preserving the intersection condition makes every
remaining ground element belong to a two-element cover. Idealness
survives deletion via a minimal feasible lift of an extreme point.
A linear objective on a compact sublevel set gives an extreme
fractional cover no heavier than a given feasible point.

The deletion reduction is described by Abdi, Cornuéjols, Huynh and Lee,
arXiv:1912.00614. The arguments here use the original covering
polyhedron and its deletion minors.
-/

namespace OMA.R_arxiv_1912_00614_R1

open OMA.S_arxiv_1912_00614

private def deleteSet {m : ℕ} (C : Finset (Finset (Fin m))) (T : Finset (Fin m)) :
    Finset (Finset (Fin m)) := C.filter fun S ↦ Disjoint S T

private def PairCoveredOn {m : ℕ} (C : Finset (Finset (Fin m))) (U : Finset (Fin m)) : Prop :=
  ∀ i ∈ U, ∃ j ∈ U, i ≠ j ∧ ∀ S ∈ C, i ∈ S ∨ j ∈ S

private def common {m : ℕ} (J : Finset (Finset (Fin m))) : Finset (Fin m) :=
  Finset.univ.filter fun i ↦ ∀ S ∈ J, i ∈ S

/-- Deletion preserves idealness by lifting extreme points. -/
def H1 : Prop :=
  ∀ (m : ℕ) (C : Finset (Finset (Fin m))) (d : Fin m),
    IsIdealClutter C → IsIdealClutter (C.filter fun S ↦ d ∉ S)

/-- Maximal deletion gives a two-element cover through every surviving element. -/
def H2 : Prop :=
  ∀ (m k : ℕ) (C : Finset (Finset (Fin m))), IsKWiseIntersecting k C →
    ∃ T : Finset (Fin m),
      IsKWiseIntersecting k (deleteSet C T) ∧ PairCoveredOn (deleteSet C T) Tᶜ

/-- An extreme fractional cover attains weight at most that of any given cover. -/
def H3 : Prop :=
  ∀ (m : ℕ) (C : Finset (Finset (Fin m))) (x : Fin m → ℝ), x ∈ coveringPolyhedron C →
    ∃ y ∈ (coveringPolyhedron C).extremePoints ℝ, (∑ e, y e) ≤ ∑ e, x e

/-- The remaining clutters are tangled and must meet the width and fractional-cover bounds. -/
def H4 : Prop :=
  ∃ k : ℕ, 4 ≤ k ∧
    ∀ (m : ℕ) (C : Finset (Finset (Fin m))) (U : Finset (Fin m)),
      IsClutter C → IsKWiseIntersecting k C → (∀ S ∈ C, S ⊆ U) → PairCoveredOn C U →
      2 * k ≤ U.card →
      (∀ w : Fin m → ℝ, (∀ e, 0 ≤ w e) → (∑ e, w e) = 1 →
        ∃ S ∈ C, (∑ e ∈ S, w e) ≤ 1 / 2) →
      (∀ J ⊆ C, J.Nonempty → k < J.card + (common J).card) →
      ¬ IsIdealClutter C

theorem ideal_deleteSet (h : H1) {m : ℕ} (C : Finset (Finset (Fin m)))
    (T : Finset (Fin m)) (hC : IsIdealClutter C) :
    IsIdealClutter (deleteSet C T) := by
  induction T using Finset.induction_on with
  | empty => simpa [deleteSet] using hC
  | @insert d T _ ih =>
    have hfilter : deleteSet C (insert d T) = (deleteSet C T).filter (fun S ↦ d ∉ S) := by
      ext S
      simp only [deleteSet, Finset.mem_filter, Finset.disjoint_insert_right]
      tauto
    rw [hfilter]
    exact h m _ d ih

theorem common_of_small_family {m k : ℕ} {C : Finset (Finset (Fin m))}
    (hk : IsKWiseIntersecting k C) {ι : Type} [Fintype ι] [Nonempty ι]
    (F : ι → Finset (Fin m)) (hF : ∀ i, F i ∈ C) (hcard : Fintype.card ι ≤ k) :
    ∃ e : Fin m, ∀ i, e ∈ F i := by
  classical
  let f : ι ↪ Fin k := (Fintype.equivFin ι).toEmbedding.trans (Fin.castLEEmb hcard)
  let g : Fin k → ι := Function.invFun f
  have hg : Function.Surjective g := (Function.leftInverse_invFun f.injective).surjective
  obtain ⟨e, he⟩ := hk.2.1 (F ∘ g) fun j ↦ hF (g j)
  refine ⟨e, ?_⟩
  intro i
  obtain ⟨j, rfl⟩ := hg i
  exact he j

theorem common_lower_bound {m k : ℕ} {C : Finset (Finset (Fin m))}
    (hk : IsKWiseIntersecting k C) (J : Finset (Finset (Fin m))) (hJ : J ⊆ C)
    (hne : J.Nonempty) : k < J.card + (common J).card := by
  classical
  by_contra! hsmall
  have hmiss (i : ↥(common J)) : ∃ S ∈ C, i.val ∉ S := by
    by_contra! h
    exact hk.2.2 ⟨i.val, h⟩
  choose missing hm hnot using hmiss
  have : Nonempty ↥J := hne.to_subtype
  let F : ↥J ⊕ ↥(common J) → Finset (Fin m) := Sum.elim Subtype.val missing
  have hF (i : ↥J ⊕ ↥(common J)) : F i ∈ C := by
    rcases i with S | e
    · exact hJ S.property
    · exact hm e
  have hcard : Fintype.card (↥J ⊕ ↥(common J)) ≤ k := by simpa using hsmall
  obtain ⟨e, he⟩ := common_of_small_family hk F hF hcard
  have heJ : e ∈ common J := by
    simp only [common, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun S hS ↦ he (.inl ⟨S, hS⟩)
  exact hnot ⟨e, heJ⟩ (he (.inr ⟨e, heJ⟩))

theorem member_card_lower_bound {m k : ℕ} {C : Finset (Finset (Fin m))}
    (hk : IsKWiseIntersecting k C) (S : Finset (Fin m)) (hS : S ∈ C) :
    k ≤ S.card := by
  have heq : common {S} = S := by
    ext e
    simp [common]
  have h := common_lower_bound hk {S} (Finset.singleton_subset_iff.mpr hS) (by simp)
  rw [heq, Finset.card_singleton] at h
  omega

theorem ideal_weight_lower_bound (extreme : H3) {m k : ℕ}
    {C : Finset (Finset (Fin m))} (hk : IsKWiseIntersecting k C)
    (hC : IsIdealClutter C) (x : Fin m → ℝ) (hx : x ∈ coveringPolyhedron C) :
    (2 : ℝ) ≤ ∑ e, x e := by
  classical
  obtain ⟨y, hy, hyx⟩ := extreme m C x hx
  have hfeas : y ∈ coveringPolyhedron C := hy.1
  have hnonneg : ∀ e, 0 ≤ y e := hfeas.1
  have hpos : ∃ e, 0 < y e := by
    by_contra! h
    obtain ⟨S, hS⟩ := hk.1
    have hu : ∑ e ∈ S, y e ≤ 0 := Finset.sum_nonpos fun e _ ↦ h e
    have hv := hfeas.2 S hS
    linarith
  obtain ⟨i, hi⟩ := hpos
  obtain ⟨z, hz⟩ := hC.2 y hy i
  have hzpos : (0 : ℤ) < z := by exact_mod_cast (hz ▸ hi)
  have hi1 : 1 ≤ y i := by
    rw [hz]
    exact_mod_cast (show (1 : ℤ) ≤ z by omega)
  have hmiss : ∃ S ∈ C, i ∉ S := by
    by_contra! hn
    exact hk.2.2 ⟨i, hn⟩
  obtain ⟨S, hS, hiS⟩ := hmiss
  have hle : (∑ e ∈ insert i S, y e) ≤ ∑ e, y e :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ ↦ hnonneg e
  rw [Finset.sum_insert hiS] at hle
  have hsumS := hfeas.2 S hS
  linarith

theorem ideal_half_weight_member (extreme : H3) {m k : ℕ}
    {C : Finset (Finset (Fin m))} (hk : IsKWiseIntersecting k C)
    (hC : IsIdealClutter C) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e)
    (hmass : (∑ e, w e) = 1) :
    ∃ S ∈ C, (∑ e ∈ S, w e) ≤ 1 / 2 := by
  obtain ⟨S, hS, hmin⟩ :=
    Finset.exists_min_image C (fun T => ∑ e ∈ T, w e) hk.1
  refine ⟨S, hS, ?_⟩
  let t : ℝ := ∑ e ∈ S, w e
  change t ≤ 1 / 2
  by_contra! h
  have ht : 0 < t := by linarith
  let x (e : Fin m) : ℝ := w e / t
  have hx : x ∈ coveringPolyhedron C := by
    refine ⟨fun e ↦ div_nonneg (hw e) ht.le, fun T hT ↦ ?_⟩
    change 1 ≤ ∑ e ∈ T, w e / t
    rw [← Finset.sum_div, le_div_iff₀ ht, one_mul]
    exact hmin T hT
  have hmassx := ideal_weight_lower_bound extreme hk hC x hx
  change (2 : ℝ) ≤ ∑ e, w e / t at hmassx
  rw [← Finset.sum_div, hmass, le_div_iff₀ ht] at hmassx
  linarith

theorem ideal_ground_lower_bound (extreme : H3) {m k : ℕ}
    {C : Finset (Finset (Fin m))} (hk : IsKWiseIntersecting k C) (hkpos : 0 < k)
    (hC : IsIdealClutter C) (U : Finset (Fin m)) (hU : ∀ S ∈ C, S ⊆ U) :
    2 * k ≤ U.card := by
  have hr : (0 : ℝ) < k := by exact_mod_cast hkpos
  let w (e : Fin m) : ℝ := if e ∈ U then (k : ℝ)⁻¹ else 0
  have hw : w ∈ coveringPolyhedron C := by
    refine ⟨fun e ↦ ?_, fun S hS ↦ ?_⟩
    · dsimp [w]
      split_ifs
      · exact inv_nonneg.mpr hr.le
      · exact le_rfl
    · have hsize := member_card_lower_bound hk S hS
      have hsum : (∑ e ∈ S, w e) = (S.card : ℝ) / k := by
        calc
          _ = ∑ _ ∈ S, (k : ℝ)⁻¹ :=
            Finset.sum_congr rfl fun e he ↦ if_pos (hU S hS he)
          _ = _ := by simp [div_eq_mul_inv]
      rw [hsum, le_div_iff₀ hr, one_mul]
      exact_mod_cast hsize
  have h := ideal_weight_lower_bound extreme hk hC w hw
  change (2 : ℝ) ≤ ∑ e, if e ∈ U then (k : ℝ)⁻¹ else 0 at h
  rw [← Finset.sum_filter] at h
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul, ← div_eq_mul_inv] at h
  exact_mod_cast (le_div_iff₀ hr).mp h

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_1912_00614.main := by
  intro deletion tangled extreme remaining
  obtain ⟨k, hk, hremaining⟩ := remaining
  refine ⟨k, hk, ?_⟩
  intro m C _hC hwise hideal
  obtain ⟨T, hdwise, hpair⟩ := tangled m k C hwise
  let D := deleteSet C T
  have hdideal : IsIdealClutter D := ideal_deleteSet deletion C T hideal
  have hs : ∀ S ∈ D, S ⊆ Tᶜ := by
    intro S hS e he
    exact Finset.mem_compl.mpr ((Finset.disjoint_left.mp (Finset.mem_filter.mp hS).2) he)
  exact hremaining m D Tᶜ hdideal.1 hdwise hs hpair
    (ideal_ground_lower_bound extreme hdwise (by omega) hdideal _ hs)
    (ideal_half_weight_member extreme hdwise hdideal)
    (fun J hj hn ↦ common_lower_bound hdwise J hj hn) hdideal

end OMA.R_arxiv_1912_00614_R1
