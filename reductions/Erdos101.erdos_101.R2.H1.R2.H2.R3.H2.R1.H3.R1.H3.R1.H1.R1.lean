import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R1_H3_R1_H3_R1
import Mathlib.Data.Fin.Tuple.Sort

/-!
A fixed order type on the first coordinates makes all triangle products
positive. There are only six order types for three distinct coordinates.
-/

open EuclideanGeometry Finset
open scoped EuclideanGeometry Classical

-- Credit: @pRizz

namespace OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R1_H3_R1_H3_R1_H1_R1

private theorem positive_ratio {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hs : 0 < a ↔ 0 < b) : 0 < a / b := by
  rcases lt_or_gt_of_ne ha with han | hap
  · exact div_pos_of_neg_of_neg han (lt_of_le_of_ne (not_lt.mp (fun h => han.not_gt (hs.mpr h))) hb)
  · exact div_pos hap (hs.mp hap)

/-- The coordinate product is positive once each pair of labels has the same
order in both of its occurrences. -/
theorem scalar_product_data {x y z w₁ w₂ w₃ t₁ t₂ t₃ : ℝ}
    (h₁ : w₁ = (1-t₁)*x+t₁*y)
    (h₂ : z = (1-t₂)*x+t₂*w₂)
    (h₃ : z = (1-t₃)*w₃+t₃*y)
    (hxy : y-x ≠ 0)
    (h01a : y-w₃ ≠ 0) (h01b : w₂-x ≠ 0)
    (h02a : w₁-x ≠ 0) (h02b : z-w₃ ≠ 0)
    (h12a : w₂-z ≠ 0) (h12b : y-w₁ ≠ 0)
    (s01 : 0 < y-w₃ ↔ 0 < w₂-x)
    (s02 : 0 < w₁-x ↔ 0 < z-w₃)
    (s12 : 0 < w₂-z ↔ 0 < y-w₁) :
    (0 < (1-t₂) * (t₁ / (1-t₁)) / t₃) ∧
      Real.log ((1-t₂) * (t₁ / (1-t₁)) / t₃) =
        (Real.log (y-w₃) - Real.log (w₂-x)) +
        (Real.log (w₁-x) - Real.log (z-w₃)) +
        (Real.log (w₂-z) - Real.log (y-w₁)) := by
  have hxa : w₁-x = t₁*(y-x) := by nlinarith [h₁]
  have hya : y-w₁ = (1-t₁)*(y-x) := by nlinarith [h₁]
  have hya' : 1-t₁ ≠ 0 := by
    intro h
    exact h12b (by simp [hya,h])
  have ha : t₁/(1-t₁) = (w₁-x)/(y-w₁) := by
    rw [hxa,hya]
    field_simp [hxy,hya']
  have hb : 1-t₂ = (w₂-z)/(w₂-x) := by
    apply (eq_div_iff h01b).2
    nlinarith [h₂]
  have hc : t₃ = (z-w₃)/(y-w₃) := by
    apply (eq_div_iff h01a).2
    nlinarith [h₃]
  rw [ha,hb,hc]
  have hrewrite :
      ((w₂-z)/(w₂-x)) * ((w₁-x)/(y-w₁)) / ((z-w₃)/(y-w₃)) =
        ((y-w₃)/(w₂-x)) * ((w₁-x)/(z-w₃)) * ((w₂-z)/(y-w₁)) := by
    field_simp [h01a,h01b,h02b,h12b]
  rw [hrewrite]
  constructor
  · exact mul_pos (mul_pos (positive_ratio h01a h01b s01) (positive_ratio h02a h02b s02))
      (positive_ratio h12a h12b s12)
  · have h01 := div_ne_zero h01a h01b
    have h02 := div_ne_zero h02a h02b
    have h12 := div_ne_zero h12a h12b
    rw [Real.log_mul (mul_ne_zero h01 h02) h12, Real.log_mul h01 h02,
      Real.log_div h01a h01b, Real.log_div h02a h02b, Real.log_div h12a h12b]

/-- One of the six strict coordinate orders occurs on at least one sixth
of the given family. -/
theorem uniform_order {α : Type} (A : Finset α) (pos : α → Fin 3 → ℝ)
    (hinj : ∀ L ∈ A, Function.Injective (pos L)) :
    ∃ r : Equiv.Perm (Fin 3), ∃ B ⊆ A, (A.card : ℝ) / 6 ≤ B.card ∧
      ∀ L ∈ B, ∀ i j : Fin 3, pos L i < pos L j ↔ r i < r j := by
  classical
  let rank (L : α) := (Tuple.sort (pos L)).symm
  let fiber (r : Equiv.Perm (Fin 3)) := A.filter (fun L => rank L = r)
  have hsum : (∑ r : Equiv.Perm (Fin 3), ((fiber r).card : ℝ)) = (A.card : ℝ) := by
    exact_mod_cast (by
      simpa [fiber] using (sum_card_fiberwise_eq_card_filter A Finset.univ rank) :
        ∑ r : Equiv.Perm (Fin 3), (fiber r).card = A.card)
  have hlarge : ∃ r : Equiv.Perm (Fin 3), (A.card : ℝ) / 6 ≤ (fiber r).card := by
    by_contra! hall
    have hsumlt := sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Equiv.Perm (Fin 3))))
      Finset.univ_nonempty (fun r _ => hall r)
    rw [hsum, sum_const, nsmul_eq_mul, card_univ, Fintype.card_perm, Fintype.card_fin] at hsumlt
    norm_num at hsumlt
    linarith
  obtain ⟨r,hr⟩ := hlarge
  refine ⟨r,fiber r,filter_subset _ _,hr,?_⟩
  intro L hL i j
  obtain ⟨hLA, hRank⟩ := mem_filter.mp hL
  have hstrict := (Tuple.monotone_sort (pos L)).strictMono_of_injective
    ((hinj L hLA).comp (Tuple.sort (pos L)).injective)
  rw [← hRank]
  simpa [rank, Function.comp_def] using (hstrict.lt_iff_lt (a := rank L i) (b := rank L j))

private theorem one_point {P : Type} {V : Finset P} {c : P → Prop} [DecidablePred c]
    (h : (V.filter c).card = 1) :
    ∃ p, p ∈ V ∧ c p ∧ ∀ q ∈ V, c q → q = p := by
  obtain ⟨p,hp⟩ := card_eq_one.mp h
  have hmem : p ∈ V.filter c := by rw [hp]; simp
  refine ⟨p,(mem_filter.mp hmem).1,(mem_filter.mp hmem).2,?_⟩
  intro q hq hc
  have hq' := mem_filter.mpr ⟨hq,hc⟩
  simpa only [hp,mem_singleton] using hq'

/-- Turn the unique incidence witnesses into an order-refined dense family. -/
theorem select_transversal_order {Lines P : Type} (A : Finset Lines)
    (V : Fin 3 → Finset P) (contains : Lines → P → Prop) (coord : P → ℝ)
    [∀ L, DecidablePred (contains L)]
    (hcard : ∀ L ∈ A, ∀ i, ((V i).filter (contains L)).card = 1)
    (hne : ∀ L ∈ A, ∀ i j, i ≠ j → ∀ x ∈ V i, ∀ y ∈ V j,
      contains L x → contains L y → coord x ≠ coord y) :
    ∃ r : Equiv.Perm (Fin 3), ∃ B ⊆ A, (A.card : ℝ)/6 ≤ B.card ∧
      ∀ L ∈ B, ∀ points : Fin 3 → P, (∀ i, points i ∈ V i ∧ contains L (points i)) →
        ∀ i j, coord (points i) < coord (points j) ↔ r i < r j := by
  classical
  choose pick hV hL hUnique using fun (L : {L // L ∈ A}) (i : Fin 3) =>
    one_point (hcard L.1 L.2 i)
  let pos (L : Lines) (i : Fin 3) : ℝ := if h : L ∈ A then coord (pick ⟨L,h⟩ i) else 0
  have hinj (L) (hLA : L ∈ A) : Function.Injective (pos L) := by
    intro i j heq
    by_contra hij
    have hd := hne L hLA i j hij _ (hV ⟨L,hLA⟩ i) _
      (hV ⟨L,hLA⟩ j) (hL ⟨L,hLA⟩ i) (hL ⟨L,hLA⟩ j)
    exact hd (by simpa only [pos,dif_pos hLA] using heq)
  obtain ⟨r,B,hBsub,hBd,hord⟩ := uniform_order A pos hinj
  refine ⟨r,B,hBsub,hBd,?_⟩
  intro L hB points hp i j
  have hLA := hBsub hB
  have agree (k : Fin 3) : points k = pick ⟨L,hLA⟩ k :=
    hUnique ⟨L,hLA⟩ k _ (hp k).1 (hp k).2
  rw [agree i,agree j]
  simpa only [pos,dif_pos hLA] using hord L hB i j

private theorem ordered_differences {r : Equiv.Perm (Fin 3)} {f g : Fin 3 → ℝ}
    (hf : ∀ i j, f i < f j ↔ r i < r j) (hg : ∀ i j, g i < g j ↔ r i < r j)
    {i j : Fin 3} (hij : i ≠ j) :
    f j-f i ≠ 0 ∧ g j-g i ≠ 0 ∧ (0 < f j-f i ↔ 0 < g j-g i) := by
  have hne : r i ≠ r j := fun h => hij (r.injective h)
  have hNonzero {w : Fin 3 → ℝ} (hw : ∀ i j, w i < w j ↔ r i < r j) :
      w j-w i ≠ 0 := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact (sub_pos.mpr ((hw i j).mpr h)).ne'
    · exact (sub_neg.mpr ((hw j i).mpr h)).ne
  exact ⟨hNonzero hf,hNonzero hg,by rw [sub_pos,sub_pos,hf,hg]⟩

/-- Positivity for three affine interpolations with the same orientation
of each label pair. -/
theorem ordered_triangle_data {r : Equiv.Perm (Fin 3)}
    {x y z w₁ w₂ w₃ : ℝ²} {t₁ t₂ t₃ : ℝ}
    (o₁ : ∀ i j : Fin 3, (![x 0,y 0,w₁ 0] : Fin 3 → ℝ) i <
      (![x 0,y 0,w₁ 0] : Fin 3 → ℝ) j ↔ r i < r j)
    (o₂ : ∀ i j : Fin 3, (![x 0,w₂ 0,z 0] : Fin 3 → ℝ) i <
      (![x 0,w₂ 0,z 0] : Fin 3 → ℝ) j ↔ r i < r j)
    (o₃ : ∀ i j : Fin 3, (![w₃ 0,y 0,z 0] : Fin 3 → ℝ) i <
      (![w₃ 0,y 0,z 0] : Fin 3 → ℝ) j ↔ r i < r j)
    (h₁ : w₁ = (1-t₁) • x + t₁ • y) (h₂ : z = (1-t₂) • x + t₂ • w₂)
    (h₃ : z = (1-t₃) • w₃ + t₃ • y) :
    (0 < (1-t₂) * (t₁ / (1-t₁)) / t₃) ∧
      Real.log ((1-t₂) * (t₁ / (1-t₁)) / t₃) =
        (Real.log (y 0-w₃ 0) - Real.log (w₂ 0-x 0)) +
        (Real.log (w₁ 0-x 0) - Real.log (z 0-w₃ 0)) +
        (Real.log (w₂ 0-z 0) - Real.log (y 0-w₁ 0)) := by
  obtain ⟨h01a,h01b,s01⟩ := ordered_differences o₃ o₂ (i := 0) (j := 1) (by decide)
  obtain ⟨h02a,h02b,s02⟩ := ordered_differences o₁ o₃ (i := 0) (j := 2) (by decide)
  obtain ⟨h12a,h12b,s12⟩ := ordered_differences o₂ o₁ (i := 2) (j := 1) (by decide)
  have hxy := (ordered_differences o₁ o₁ (i := 0) (j := 1) (by decide)).1
  have h₁' := congrArg (fun v : ℝ² => v 0) h₁
  have h₂' := congrArg (fun v : ℝ² => v 0) h₂
  have h₃' := congrArg (fun v : ℝ² => v 0) h₃
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] at h₁' h₂' h₃'
  exact scalar_product_data h₁' h₂' h₃' hxy h01a h01b h02a h02b h12a h12b s01 s02 s12

/-- The V0 middle-label case with a logarithmic palette. -/
def H1 : Prop :=
  (∀ (c : ℝ) (S : Set ℝ²), (∀ p ∈ S, p 0 = c) → Collinear ℝ S) →
  (∀ (c : ℝ) (S : Set ℝ²), (∀ p ∈ S, p 1 = c) → Collinear ℝ S) →
  (∀ ρ : ℝ, 0 < ρ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ r : Equiv.Perm (Fin 3), r 0 = 1 →
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ V0 V1 V2 V3 : Finset ℝ²,
      V0 ⊆ S → V1 ⊆ S → V2 ⊆ S → V3 ⊆ S →
      Disjoint V0 V1 → Disjoint V0 V2 → Disjoint V0 V3 →
      Disjoint V1 V2 → Disjoint V1 V3 → Disjoint V2 V3 →
      ρ * (S.card : ℝ) ≤ V0.card → ρ * (S.card : ℝ) ≤ V1.card →
      ρ * (S.card : ℝ) ≤ V2.card → ρ * (S.card : ℝ) ≤ V3.card →
      ∀ A' : Finset (AffineSubspace ℝ ℝ²), ρ * (S.card : ℝ) ^ 2 ≤ A'.card →
        (∀ L ∈ A', L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          (V0.filter (fun p => p ∈ L)).card = 1 ∧
          (V1.filter (fun p => p ∈ L)).card = 1 ∧
          (V2.filter (fun p => p ∈ L)).card = 1 ∧
          (V3.filter (fun p => p ∈ L)).card = 1) →
        (∀ L ∈ A', ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) →
        (∀ L ∈ A', ∀ x ∈ V0, ∀ y ∈ V1, x ∈ L → y ∈ L →
          0 < (y 0 - x 0) * (y 1 - x 1)) →
        (∀ L ∈ A', ∀ x ∈ V0, ∀ y ∈ V1, ∀ z ∈ V2, x ∈ L → y ∈ L → z ∈ L →
          ∀ i j : Fin 3, (![x 0,y 0,z 0] : Fin 3 → ℝ) i <
            (![x 0,y 0,z 0] : Fin 3 → ℝ) j ↔ r i < r j) →
        ∃ B ⊆ A', η * (S.card : ℝ) ^ 2 ≤ B.card ∧
          ∃ K : Finset ℝ, K.card ≤ k ∧
            ∀ L1 ∈ B, ∀ L2 ∈ B, ∀ L3 ∈ B,
              ∀ x ∈ V0, ∀ y ∈ V1, ∀ z ∈ V2, ∀ w1 ∈ V2, ∀ w2 ∈ V1, ∀ w3 ∈ V0,
                x ∈ L1 → y ∈ L1 → w1 ∈ L1 →
                x ∈ L2 → w2 ∈ L2 → z ∈ L2 →
                w3 ∈ L3 → y ∈ L3 → z ∈ L3 →
                ∃ u ∈ K, u =
                  (Real.log (y 0 - w3 0) - Real.log (w2 0 - x 0)) +
                  (Real.log (w1 0 - x 0) - Real.log (z 0 - w3 0)) +
                  (Real.log (w2 0 - z 0) - Real.log (y 0 - w1 0)))

/-- The V1 middle-label case with a logarithmic palette. -/
def H2 : Prop :=
  (∀ (c : ℝ) (S : Set ℝ²), (∀ p ∈ S, p 0 = c) → Collinear ℝ S) →
  (∀ (c : ℝ) (S : Set ℝ²), (∀ p ∈ S, p 1 = c) → Collinear ℝ S) →
  (∀ ρ : ℝ, 0 < ρ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ r : Equiv.Perm (Fin 3), r 1 = 1 →
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ V0 V1 V2 V3 : Finset ℝ²,
      V0 ⊆ S → V1 ⊆ S → V2 ⊆ S → V3 ⊆ S →
      Disjoint V0 V1 → Disjoint V0 V2 → Disjoint V0 V3 →
      Disjoint V1 V2 → Disjoint V1 V3 → Disjoint V2 V3 →
      ρ * (S.card : ℝ) ≤ V0.card → ρ * (S.card : ℝ) ≤ V1.card →
      ρ * (S.card : ℝ) ≤ V2.card → ρ * (S.card : ℝ) ≤ V3.card →
      ∀ A' : Finset (AffineSubspace ℝ ℝ²), ρ * (S.card : ℝ) ^ 2 ≤ A'.card →
        (∀ L ∈ A', L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          (V0.filter (fun p => p ∈ L)).card = 1 ∧
          (V1.filter (fun p => p ∈ L)).card = 1 ∧
          (V2.filter (fun p => p ∈ L)).card = 1 ∧
          (V3.filter (fun p => p ∈ L)).card = 1) →
        (∀ L ∈ A', ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) →
        (∀ L ∈ A', ∀ x ∈ V0, ∀ y ∈ V1, x ∈ L → y ∈ L →
          0 < (y 0 - x 0) * (y 1 - x 1)) →
        (∀ L ∈ A', ∀ x ∈ V0, ∀ y ∈ V1, ∀ z ∈ V2, x ∈ L → y ∈ L → z ∈ L →
          ∀ i j : Fin 3, (![x 0,y 0,z 0] : Fin 3 → ℝ) i <
            (![x 0,y 0,z 0] : Fin 3 → ℝ) j ↔ r i < r j) →
        ∃ B ⊆ A', η * (S.card : ℝ) ^ 2 ≤ B.card ∧
          ∃ K : Finset ℝ, K.card ≤ k ∧
            ∀ L1 ∈ B, ∀ L2 ∈ B, ∀ L3 ∈ B,
              ∀ x ∈ V0, ∀ y ∈ V1, ∀ z ∈ V2, ∀ w1 ∈ V2, ∀ w2 ∈ V1, ∀ w3 ∈ V0,
                x ∈ L1 → y ∈ L1 → w1 ∈ L1 →
                x ∈ L2 → w2 ∈ L2 → z ∈ L2 →
                w3 ∈ L3 → y ∈ L3 → z ∈ L3 →
                ∃ u ∈ K, u =
                  (Real.log (y 0 - w3 0) - Real.log (w2 0 - x 0)) +
                  (Real.log (w1 0 - x 0) - Real.log (z 0 - w3 0)) +
                  (Real.log (w2 0 - z 0) - Real.log (y 0 - w1 0)))

/-- The V2 middle-label case with a logarithmic palette. -/
def H3 : Prop :=
  (∀ (c : ℝ) (S : Set ℝ²), (∀ p ∈ S, p 0 = c) → Collinear ℝ S) →
  (∀ (c : ℝ) (S : Set ℝ²), (∀ p ∈ S, p 1 = c) → Collinear ℝ S) →
  (∀ ρ : ℝ, 0 < ρ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ r : Equiv.Perm (Fin 3), r 2 = 1 →
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ V0 V1 V2 V3 : Finset ℝ²,
      V0 ⊆ S → V1 ⊆ S → V2 ⊆ S → V3 ⊆ S →
      Disjoint V0 V1 → Disjoint V0 V2 → Disjoint V0 V3 →
      Disjoint V1 V2 → Disjoint V1 V3 → Disjoint V2 V3 →
      ρ * (S.card : ℝ) ≤ V0.card → ρ * (S.card : ℝ) ≤ V1.card →
      ρ * (S.card : ℝ) ≤ V2.card → ρ * (S.card : ℝ) ≤ V3.card →
      ∀ A' : Finset (AffineSubspace ℝ ℝ²), ρ * (S.card : ℝ) ^ 2 ≤ A'.card →
        (∀ L ∈ A', L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          (V0.filter (fun p => p ∈ L)).card = 1 ∧
          (V1.filter (fun p => p ∈ L)).card = 1 ∧
          (V2.filter (fun p => p ∈ L)).card = 1 ∧
          (V3.filter (fun p => p ∈ L)).card = 1) →
        (∀ L ∈ A', ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) →
        (∀ L ∈ A', ∀ x ∈ V0, ∀ y ∈ V1, x ∈ L → y ∈ L →
          0 < (y 0 - x 0) * (y 1 - x 1)) →
        (∀ L ∈ A', ∀ x ∈ V0, ∀ y ∈ V1, ∀ z ∈ V2, x ∈ L → y ∈ L → z ∈ L →
          ∀ i j : Fin 3, (![x 0,y 0,z 0] : Fin 3 → ℝ) i <
            (![x 0,y 0,z 0] : Fin 3 → ℝ) j ↔ r i < r j) →
        ∃ B ⊆ A', η * (S.card : ℝ) ^ 2 ≤ B.card ∧
          ∃ K : Finset ℝ, K.card ≤ k ∧
            ∀ L1 ∈ B, ∀ L2 ∈ B, ∀ L3 ∈ B,
              ∀ x ∈ V0, ∀ y ∈ V1, ∀ z ∈ V2, ∀ w1 ∈ V2, ∀ w2 ∈ V1, ∀ w3 ∈ V0,
                x ∈ L1 → y ∈ L1 → w1 ∈ L1 →
                x ∈ L2 → w2 ∈ L2 → z ∈ L2 →
                w3 ∈ L3 → y ∈ L3 → z ∈ L3 →
                ∃ u ∈ K, u =
                  (Real.log (y 0 - w3 0) - Real.log (w2 0 - x 0)) +
                  (Real.log (w1 0 - x 0) - Real.log (z 0 - w3 0)) +
                  (Real.log (w2 0 - z 0) - Real.log (y 0 - w1 0)))

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R1_H3_R1_H3_R1.H1 := by
  intro h₀ h₁ h₂ hVert hHoriz ρ hρ
  have hρ' : 0 < ρ/6 := by positivity
  obtain ⟨k₀,η₀,hη₀,N₀,hN₀⟩ := h₀ hVert hHoriz (ρ/6) hρ'
  obtain ⟨k₁,η₁,hη₁,N₁,hN₁⟩ := h₁ hVert hHoriz (ρ/6) hρ'
  obtain ⟨k₂,η₂,hη₂,N₂,hN₂⟩ := h₂ hVert hHoriz (ρ/6) hρ'
  let k := max k₀ (max k₁ k₂)
  let η := min η₀ (min η₁ η₂)
  let N := max N₀ (max N₁ N₂)
  refine ⟨k,η,lt_min hη₀ (lt_min hη₁ hη₂),N,?_⟩
  intro S hN hcol V0 V1 V2 V3 v0 v1 v2 v3 hd01 hd02 hd03 hd12 hd13 hd23
    hd0 hd1 hd2 hd3 A' hAcard hArain haxis hslope
  let V : Fin 3 → Finset ℝ² := ![V0,V1,V2]
  have hVsub (i : Fin 3) : V i ⊆ S := by
    fin_cases i
    · exact v0
    · exact v1
    · exact v2
  have hVdisj (i j : Fin 3) (hij : i ≠ j) : Disjoint (V i) (V j) := by
    fin_cases i <;> fin_cases j <;> first
      | contradiction
      | exact hd01
      | exact hd01.symm
      | exact hd02
      | exact hd02.symm
      | exact hd12
      | exact hd12.symm
  have hUnique (L : AffineSubspace ℝ ℝ²) (hL : L ∈ A') (i : Fin 3) :
      ((V i).filter (fun p => p ∈ L)).card = 1 := by
    have h := hArain L hL
    fin_cases i
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2.1
  have hSep (L : AffineSubspace ℝ ℝ²) (hL : L ∈ A') (i j : Fin 3) (hij : i ≠ j)
      (x : ℝ²) (hx : x ∈ V i) (y : ℝ²) (hy : y ∈ V j) (hxL : x ∈ L) (hyL : y ∈ L) :
      x 0 ≠ y 0 :=
    (haxis L hL x (hVsub i hx) y (hVsub j hy) hxL hyL
      (disjoint_iff_ne.mp (hVdisj i j hij) x hx y hy)).1
  obtain ⟨r,C,hCsub,hCcard,hOrder⟩ := select_transversal_order A' V
    (fun (L : AffineSubspace ℝ ℝ²) (p : ℝ²) => p ∈ L) (fun p => p 0) hUnique hSep
  have hCdense : ρ/6 * (S.card : ℝ)^2 ≤ C.card := by
    calc
      _ = (ρ * (S.card : ℝ)^2)/6 := by ring
      _ ≤ (A'.card : ℝ)/6 := div_le_div_of_nonneg_right hAcard (by norm_num)
      _ ≤ _ := hCcard
  have hρle : ρ/6 ≤ ρ := by linarith
  have hd0' := (mul_le_mul_of_nonneg_right hρle (Nat.cast_nonneg S.card)).trans hd0
  have hd1' := (mul_le_mul_of_nonneg_right hρle (Nat.cast_nonneg S.card)).trans hd1
  have hd2' := (mul_le_mul_of_nonneg_right hρle (Nat.cast_nonneg S.card)).trans hd2
  have hd3' := (mul_le_mul_of_nonneg_right hρle (Nat.cast_nonneg S.card)).trans hd3
  have hCrain L hL := hArain L (hCsub hL)
  have hCaxis L hL := haxis L (hCsub hL)
  have hCslope L hL := hslope L (hCsub hL)
  have hFixed (L : AffineSubspace ℝ ℝ²) (hL : L ∈ C)
      (x : ℝ²) (hx : x ∈ V0) (y : ℝ²) (hy : y ∈ V1) (z : ℝ²) (hz : z ∈ V2)
      (hxL : x ∈ L) (hyL : y ∈ L) (hzL : z ∈ L) :
      ∀ i j : Fin 3, (![x 0,y 0,z 0] : Fin 3 → ℝ) i <
        (![x 0,y 0,z 0] : Fin 3 → ℝ) j ↔ r i < r j := by
    let pts : Fin 3 → ℝ² := ![x,y,z]
    have hp (i : Fin 3) : pts i ∈ V i ∧ pts i ∈ L := by
      fin_cases i
      · exact ⟨hx,hxL⟩
      · exact ⟨hy,hyL⟩
      · exact ⟨hz,hzL⟩
    have hcoord (i : Fin 3) : pts i 0 = (![x 0,y 0,z 0] : Fin 3 → ℝ) i := by
      fin_cases i <;> rfl
    intro i j
    rw [← hcoord i, ← hcoord j]
    exact hOrder L hL pts hp i j
  have hmid : r 0 = 1 ∨ r 1 = 1 ∨ r 2 = 1 := by
    obtain ⟨i,hi⟩ := r.surjective (1 : Fin 3)
    fin_cases i <;> tauto
  have finish (B : Finset (AffineSubspace ℝ ℝ²)) (hBC : B ⊆ C)
      (hBcard : η * (S.card : ℝ)^2 ≤ B.card)
      (K : Finset ℝ) (hKcard : K.card ≤ k)
      (hK :
        ∀ L1 ∈ B, ∀ L2 ∈ B, ∀ L3 ∈ B,
          ∀ x ∈ V0, ∀ y ∈ V1, ∀ z ∈ V2, ∀ w1 ∈ V2, ∀ w2 ∈ V1, ∀ w3 ∈ V0,
            x ∈ L1 → y ∈ L1 → w1 ∈ L1 →
            x ∈ L2 → w2 ∈ L2 → z ∈ L2 →
            w3 ∈ L3 → y ∈ L3 → z ∈ L3 →
            ∃ u ∈ K, u =
              (Real.log (y 0 - w3 0) - Real.log (w2 0 - x 0)) +
              (Real.log (w1 0 - x 0) - Real.log (z 0 - w3 0)) +
              (Real.log (w2 0 - z 0) - Real.log (y 0 - w1 0))) :
      ∃ B ⊆ A', η * (S.card : ℝ) ^ 2 ≤ B.card ∧
          ∃ K : Finset ℝˣ, K.card ≤ k ∧
            ∀ L1 ∈ B, ∀ L2 ∈ B, ∀ L3 ∈ B,
              ∀ x ∈ V0, ∀ y ∈ V1, ∀ z ∈ V2, ∀ w1 ∈ V2, ∀ w2 ∈ V1, ∀ w3 ∈ V0,
                x ∈ L1 → y ∈ L1 → w1 ∈ L1 →
                x ∈ L2 → w2 ∈ L2 → z ∈ L2 →
                w3 ∈ L3 → y ∈ L3 → z ∈ L3 →
                ∀ t1 t2 t3 : ℝ,
                  w1 = (1 - t1) • x + t1 • y →
                  z = (1 - t2) • x + t2 • w2 →
                  z = (1 - t3) • w3 + t3 • y →
                  ∃ u ∈ K, (u : ℝ) = (1 - t2) * (t1 / (1 - t1)) / t3 := by
    let expUnit (t : ℝ) : ℝˣ := Units.mk0 (Real.exp t) (Real.exp_pos t).ne'
    refine ⟨B,hBC.trans hCsub,hBcard,K.image expUnit,Finset.card_image_le.trans hKcard,?_⟩
    intro L1 hL1 L2 hL2 L3 hL3 x hx y hy z hz w1 hw1 w2 hw2 w3 hw3
      hx1 hy1 hw11 hx2 hw22 hz2 hw33 hy3 hz3 t1 t2 t3 ht1 ht2 ht3
    obtain ⟨a,ha,haval⟩ := hK L1 hL1 L2 hL2 L3 hL3 x hx y hy z hz w1 hw1 w2 hw2 w3 hw3
      hx1 hy1 hw11 hx2 hw22 hz2 hw33 hy3 hz3
    have hp := ordered_triangle_data
      (hFixed L1 (hBC hL1) x hx y hy w1 hw1 hx1 hy1 hw11)
      (hFixed L2 (hBC hL2) x hx w2 hw2 z hz hx2 hw22 hz2)
      (hFixed L3 (hBC hL3) w3 hw3 y hy z hz hw33 hy3 hz3)
      ht1 ht2 ht3
    refine ⟨expUnit a,mem_image_of_mem _ ha,?_⟩
    change Real.exp a = _
    rw [haval, ← hp.2, Real.exp_log hp.1]
  rcases hmid with hmid | hmid | hmid
  · obtain ⟨B,hB,hBd,K,hKd,hLog⟩ := hN₀ r hmid S ((le_max_left _ _).trans hN) hcol
      V0 V1 V2 V3 v0 v1 v2 v3 hd01 hd02 hd03 hd12 hd13 hd23
      hd0' hd1' hd2' hd3' C hCdense hCrain hCaxis hCslope hFixed
    exact finish B hB ((mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans hBd)
      K (hKd.trans (le_max_left _ _)) hLog
  · have hBound : N₁ ≤ N := (le_max_left _ _).trans (le_max_right _ _)
    obtain ⟨B,hB,hBd,K,hKd,hLog⟩ := hN₁ r hmid S (hBound.trans hN) hcol
      V0 V1 V2 V3 v0 v1 v2 v3 hd01 hd02 hd03 hd12 hd13 hd23
      hd0' hd1' hd2' hd3' C hCdense hCrain hCaxis hCslope hFixed
    exact finish B hB
      ((mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (sq_nonneg _)).trans hBd)
      K (hKd.trans ((le_max_left _ _).trans (le_max_right _ _))) hLog
  · have hBound : N₂ ≤ N := (le_max_right _ _).trans (le_max_right _ _)
    obtain ⟨B,hB,hBd,K,hKd,hLog⟩ := hN₂ r hmid S (hBound.trans hN) hcol
      V0 V1 V2 V3 v0 v1 v2 v3 hd01 hd02 hd03 hd12 hd13 hd23
      hd0' hd1' hd2' hd3' C hCdense hCrain hCaxis hCslope hFixed
    exact finish B hB
      ((mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (sq_nonneg _)).trans hBd)
      K (hKd.trans ((le_max_right _ _).trans (le_max_right _ _))) hLog

end OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R1_H3_R1_H3_R1_H1_R1
