import OMAReductions.R_arxiv_2108_13277_R1
import Mathlib

/-!
# Covering from finite color tests on extreme points

Credit: @TheBeems
The two open problems concern finitely and infinitely many extreme points.
For each color only subfamilies of at most n+1 points are tested.
In the infinite case the radius must be fixed before sampling.

Helly gives a common shift per color on one finite net. To extend from
extreme points, attach a probability vector to each point. Its i-th weight
scales both shift i and its error ball. The resulting feasibility condition
is convex. One weight is at least 1 / 2^n, so a single scale suffices.
Closed constraints retain the margin through the Krein-Milman closure.
-/

open Set Metric
open scoped Classical

namespace OMA.R_arxiv_2108_13277_R1_H2_R2

def H1 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ K : Set (EuclideanSpace ℝ (Fin n)),
    Convex ℝ K → IsCompact K → (interior K).Nonempty →
    (¬ ∃ v : Fin (n + 1) → EuclideanSpace ℝ (Fin n),
      AffineIndependent ℝ v ∧ K = convexHull ℝ (Set.range v)) →
    (K.extremePoints ℝ).Finite →
    ∃ r : ℝ, 0 < r ∧
      ∃ c : EuclideanSpace ℝ (Fin n) → Fin (2 ^ n),
          ∀ i : Fin (2 ^ n), ∀ G : Finset (EuclideanSpace ℝ (Fin n)),
            (∀ x ∈ G, x ∈ K.extremePoints ℝ ∧ c x = i) → G.card ≤ n + 1 →
              ∃ t : EuclideanSpace ℝ (Fin n),
                ∀ x ∈ G, ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ < r → x + (t + z) ∈ K

def H2 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ K : Set (EuclideanSpace ℝ (Fin n)),
    Convex ℝ K → IsCompact K → (interior K).Nonempty →
    (¬ ∃ v : Fin (n + 1) → EuclideanSpace ℝ (Fin n),
      AffineIndependent ℝ v ∧ K = convexHull ℝ (Set.range v)) →
    (K.extremePoints ℝ).Infinite →
    ∃ r : ℝ, 0 < r ∧
      ∀ F : Finset (EuclideanSpace ℝ (Fin n)), (∀ x ∈ F, x ∈ K.extremePoints ℝ) →
        ∃ c : EuclideanSpace ℝ (Fin n) → Fin (2 ^ n),
          ∀ i : Fin (2 ^ n), ∀ G : Finset (EuclideanSpace ℝ (Fin n)),
            (∀ x ∈ G, x ∈ F ∧ c x = i) → G.card ≤ n + 1 →
              ∃ t : EuclideanSpace ℝ (Fin n),
                ∀ x ∈ G, ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ < r → x + (t + z) ∈ K

lemma helly_shift {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex ℝ K)
    (F : Finset (EuclideanSpace ℝ (Fin n))) (r : ℝ)
    (test : ∀ G ⊆ F, G.card ≤ n + 1 → ∃ t : EuclideanSpace ℝ (Fin n),
      ∀ x ∈ G, ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ < r → x + (t + z) ∈ K) :
    ∃ t : EuclideanSpace ℝ (Fin n),
      ∀ x ∈ F, ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ < r → x + (t + z) ∈ K := by
  let C (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
    {t | ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ < r → x + (t + z) ∈ K}
  have hc : ∀ x ∈ F, Convex ℝ (C x) := by
    intro x _
    apply convex_iff_add_mem.mpr
    intro s hs t ht a b ha hb hab z hz
    have h := convex_iff_add_mem.mp hK (hs z hz) (ht z hz) ha hb hab
    have e : a • (x + (s + z)) + b • (x + (t + z)) =
        x + ((a • s + b • t) + z) := by
      calc
        _ = (a + b) • x + ((a • s + b • t) + (a + b) • z) := by
          simp only [smul_add, add_smul]
          abel
        _ = _ := by rw [hab, one_smul, one_smul]
    rwa [e] at h
  have meet : (⋂ x ∈ F, C x).Nonempty :=
    Convex.helly_theorem' (𝕜 := ℝ) (F := C) (s := F) hc (by
      intro G hG hsize
      rw [finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)] at hsize
      obtain ⟨t, ht⟩ := test G hG hsize
      exact ⟨t, by simpa only [Set.mem_iInter, C, Set.mem_setOf_eq] using ht⟩)
  obtain ⟨t, ht⟩ := meet
  exact ⟨t, by simpa only [Set.mem_iInter, C, Set.mem_setOf_eq] using ht⟩

lemma extreme_shifts {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex ℝ K) (hk : IsCompact K) {r : ℝ} (hr : 0 < r)
    (test : ∀ F : Finset (EuclideanSpace ℝ (Fin n)), (∀ x ∈ F, x ∈ K.extremePoints ℝ) →
        ∃ c : EuclideanSpace ℝ (Fin n) → Fin (2 ^ n),
          ∀ i : Fin (2 ^ n), ∀ G : Finset (EuclideanSpace ℝ (Fin n)),
            (∀ x ∈ G, x ∈ F ∧ c x = i) → G.card ≤ n + 1 →
              ∃ t : EuclideanSpace ℝ (Fin n),
                ∀ x ∈ G, ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ < r → x + (t + z) ∈ K) :
    ∃ D : Fin (2 ^ n) → EuclideanSpace ℝ (Fin n), ∀ x ∈ K.extremePoints ℝ,
      ∃ i, ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ < r / 2 → x + (D i + z) ∈ K := by
  have hhalf : 0 < r / 2 := half_pos hr
  have hcl : IsCompact (closure (K.extremePoints ℝ)) :=
    hk.of_isClosed_subset isClosed_closure (closure_minimal extremePoints_subset hk.isClosed)
  have hcov : closure (K.extremePoints ℝ) ⊆
      ⋃ p : ↥(K.extremePoints ℝ), ball p.val (r / 2) := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx (r / 2) hhalf
    exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball.mpr hxy⟩
  obtain ⟨P, hP⟩ := hcl.elim_finite_subcover
    (fun p : ↥(K.extremePoints ℝ) => ball p.val (r / 2)) (fun _ => isOpen_ball) hcov
  let F := P.image (fun p => p.val)
  have hF : ∀ x ∈ F, x ∈ K.extremePoints ℝ := by
    intro x hx
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
    exact p.property
  obtain ⟨c, hc⟩ := test F hF
  have per (i : Fin (2 ^ n)) : ∃ t : EuclideanSpace ℝ (Fin n),
      ∀ x ∈ F.filter (fun x => c x = i), ∀ z : EuclideanSpace ℝ (Fin n),
        ‖z‖ < r → x + (t + z) ∈ K := by
    apply helly_shift hK
    intro G hG hs
    exact hc i G (fun x hx => Finset.mem_filter.mp (hG hx)) hs
  choose D hD using per
  refine ⟨D, ?_⟩
  intro x hx
  have hxP := hP (subset_closure hx)
  simp only [Set.mem_iUnion] at hxP
  obtain ⟨p, hp, hxp⟩ := hxP
  have hsub : ‖x - p.val‖ < r / 2 := by
    rw [← dist_eq_norm]
    exact Metric.mem_ball.mp hxp
  have hpF : p.val ∈ F := Finset.mem_image.mpr ⟨p, hp, rfl⟩
  refine ⟨c p.val, ?_⟩
  intro z hz
  have small : ‖x - p.val + z‖ < r :=
    (norm_add_le _ _).trans_lt (by linarith)
  have h := hD (c p.val) p.val (Finset.mem_filter.mpr ⟨hpF, rfl⟩) _ small
  convert h using 1
  abel

set_option maxHeartbeats 1600000 in
lemma hull_weights {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {K : Set E} (hK : Convex ℝ K) (D : Fin m → E) {r : ℝ}
    (hD : ∀ x ∈ K.extremePoints ℝ, ∃ i, ∀ z : E, ‖z‖ < r → x + (D i + z) ∈ K)
    (x : E) (hx : x ∈ convexHull ℝ (K.extremePoints ℝ)) :
    ∃ w : Fin m → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      ∀ i, ∀ z : E, ‖z‖ < r → x + w i • (D i + z) ∈ K := by
  let A : Set (E) := {x | ∃ w : Fin m → ℝ,
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ ∀ i, ∀ z : E,
      ‖z‖ < r → x + w i • (D i + z) ∈ K}
  have hA : Convex ℝ A := by
    apply convex_iff_add_mem.mpr
    rintro x ⟨u, hu, su, xu⟩ y ⟨v, hv, sv, yv⟩ a b ha hb hab
    refine ⟨fun i => a * u i + b * v i,
      fun i => add_nonneg (mul_nonneg ha (hu i)) (mul_nonneg hb (hv i)), ?_, ?_⟩
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, su, sv, mul_one, mul_one]
      exact hab
    · intro i z hz
      have h := convex_iff_add_mem.mp hK (xu i z hz) (yv i z hz) ha hb hab
      simp only [smul_add, add_smul, smul_smul] at h ⊢
      convert h using 1
      abel
  have hEA : K.extremePoints ℝ ⊆ A := by
    intro x hx
    obtain ⟨i, hi⟩ := hD x hx
    refine ⟨fun j => if j = i then 1 else 0, ?_, ?_, ?_⟩
    · intro j
      by_cases hj : j = i <;> simp [hj]
    · simp
    · intro j z hz
      by_cases h : j = i
      · subst j
        simpa using hi z hz
      · simpa [h] using (extremePoints_subset hx : x ∈ K)
  exact convexHull_min hEA hA hx

set_option maxHeartbeats 1600000 in
lemma weighted_extension {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (hmpos : 0 < m) {K : Set E}
    (hK : Convex ℝ K) (hk : IsCompact K) (D : Fin m → E)
    {r : ℝ} (hr : 0 < r)
    (hD : ∀ x ∈ K.extremePoints ℝ, ∃ i, ∀ z : E,
      ‖z‖ < r → x + (D i + z) ∈ K) :
    ∃ T : Finset (E), T.card ≤ m ∧
      K ⊆ ⋃ t ∈ T, (fun x => t + x) '' interior K := by
  let ε : ℝ := 1 / (m : ℝ)
  have hm : 0 < (m : ℝ) := by exact_mod_cast hmpos
  have hε : 0 < ε := one_div_pos.mpr hm
  let B (i : Fin m) : Set (E) :=
    ⋂ z : E, ⋂ (_ : ‖z‖ < r),
      (fun x => x + ε • (D i + z)) ⁻¹' K
  have hB : IsClosed (⋃ i, B i) := by
    apply isClosed_iUnion_of_finite
    intro i
    exact isClosed_iInter fun z => isClosed_iInter fun _ =>
      hk.isClosed.preimage (continuous_id.add continuous_const)
  have hHull : convexHull ℝ (K.extremePoints ℝ) ⊆ ⋃ i, B i := by
    intro x hx
    have hxK : x ∈ K := convexHull_min extremePoints_subset hK hx
    obtain ⟨w, _, sw, hw⟩ := hull_weights hK D hD x hx
    have hn : (Finset.univ : Finset (Fin m)).Nonempty :=
      ⟨⟨0, hmpos⟩, Finset.mem_univ _⟩
    obtain ⟨i, _, hi⟩ : ∃ i ∈ (Finset.univ : Finset (Fin m)), ε ≤ w i := by
      apply Finset.exists_le_of_sum_le hn
      rw [Finset.sum_const, nsmul_eq_mul, sw, Finset.card_univ, Fintype.card_fin]
      change (m : ℝ) * (1 / (m : ℝ)) ≤ 1
      rw [mul_one_div, div_self hm.ne']
    have hwi : 0 < w i := hε.trans_le hi
    have hratio : ε / w i ≤ 1 := (div_le_one hwi).mpr hi
    refine Set.mem_iUnion.mpr ⟨i, Set.mem_iInter.mpr fun z => Set.mem_iInter.mpr fun hz => ?_⟩
    change x + ε • (D i + z) ∈ K
    have h := convex_iff_add_mem.mp hK hxK (hw i z hz)
      (sub_nonneg.mpr hratio) (div_pos hε hwi).le (by ring)
    rw [smul_add, smul_smul, div_mul_cancel₀ _ hwi.ne', sub_smul, one_smul] at h
    convert h using 1
    abel
  have hcover : K ⊆ ⋃ i, B i := by
    have cl := closure_minimal hHull hB
    rwa [closure_convexHull_extremePoints hk hK] at cl
  refine ⟨Finset.univ.image (fun i => -(ε • D i)), ?_, ?_⟩
  · exact Finset.card_image_le.trans (by simp)
  intro x hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover hx)
  let U := {y : E | ‖ε⁻¹ • (y - (x + ε • D i))‖ < r}
  have ho : IsOpen U := isOpen_lt
    ((continuous_const.smul (continuous_id.sub continuous_const)).norm) continuous_const
  have hu : x + ε • D i ∈ U := by simpa [U] using hr
  have hUK : U ⊆ K := by
    intro y hy
    have h := Set.mem_iInter.mp (Set.mem_iInter.mp hi (ε⁻¹ • (y - (x + ε • D i)))) hy
    change x + ε • (D i + ε⁻¹ • (y - (x + ε • D i))) ∈ K at h
    rw [smul_add, smul_inv_smul₀ hε.ne'] at h
    convert h using 1
    abel
  have hiK := interior_maximal hUK ho hu
  simp only [Set.mem_iUnion, Set.mem_image, Finset.mem_image]
  exact ⟨-(ε • D i), ⟨i, Finset.mem_univ _, rfl⟩, x + ε • D i, hiK, by abel⟩

theorem main : H1 → H2 → OMA.R_arxiv_2108_13277_R1.H2 := by
  intro fin inf n hn K hK hk hint hns
  have tests : ∃ r : ℝ, 0 < r ∧
      ∀ F : Finset (EuclideanSpace ℝ (Fin n)), (∀ x ∈ F, x ∈ K.extremePoints ℝ) →
        ∃ c : EuclideanSpace ℝ (Fin n) → Fin (2 ^ n),
          ∀ i : Fin (2 ^ n), ∀ G : Finset (EuclideanSpace ℝ (Fin n)),
            (∀ x ∈ G, x ∈ F ∧ c x = i) → G.card ≤ n + 1 →
              ∃ t : EuclideanSpace ℝ (Fin n),
                ∀ x ∈ G, ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ < r → x + (t + z) ∈ K := by
    by_cases h : (K.extremePoints ℝ).Finite
    · obtain ⟨r, hr, c, hc⟩ := fin n hn K hK hk hint hns h
      refine ⟨r, hr, ?_⟩
      intro F hF
      refine ⟨c, ?_⟩
      intro i G hG hs
      exact hc i G (fun x hx => ⟨hF x (hG x hx).1, (hG x hx).2⟩) hs
    · exact inf n hn K hK hk hint hns h
  obtain ⟨r, hr, test⟩ := tests
  obtain ⟨D, hD⟩ := extreme_shifts hK hk hr test
  exact weighted_extension (m := 2 ^ n) (by positivity) hK hk D (half_pos hr) hD

end OMA.R_arxiv_2108_13277_R1_H2_R2
