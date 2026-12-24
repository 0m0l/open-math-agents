import OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1

-- Problem: Erdős Problem 99 (Step R3.H3.R1.H2.R2.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1)
-- Credit: @Stratkoss

/-!
# Structural reduction of `OpenRim` (`B9.H1.R1.H2`): any proper pop, zigzag terrace, 2nd-order rigidity, and negative truss virtual work

Splits `OpenRim` (`B9.H1.R1.H2`) into three hypotheses:
- `H1` (`OpenRimPop`): any proper pop `S ⊂ V` (no bound on `|S|`, including `0-pop` `S = ∅` that only
  releases the interior `A \ V` without deleting any diametral pin) contracts `A` via the
  already-available Gordan pin velocity field `w` on `V`.
- `H2` (`ZigzagTerrace`): global disk packing bound `diam(B) < sqrt(2 * sqrt 3 / pi * n) - 1 / 500000`.
- `H3` (`OpenRimCore`): remaining open-rim truss core equipped with the tighter window
  `D < D0 - 1 / 500000`, `¬(any proper pop)`, global second-order rigidity on the unit-contact core
  (re-derived from `global_second_order_rigidity_core`), and strictly negative virtual work of
  the truss bars against the Gordan pin motion (`∑_{v ∈ V, p ∈ A \ V} ω(v, p) ⟨v - p, w(v)⟩ < 0`).
-/

open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal

namespace OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

lemma sym_weighted_inner_sum (S : Finset ℝ²) (f : ℝ² → ℝ² → ℝ) (w : ℝ² → ℝ²)
    (hf : ∀ p q, f p q = f q p) :
    2 * ∑ p ∈ S, ∑ q ∈ S, f p q * ⟪p - q, w p⟫_ℝ =
      ∑ p ∈ S, ∑ q ∈ S, f p q * ⟪p - q, w p - w q⟫_ℝ := by
  have hswap : ∑ p ∈ S, ∑ q ∈ S, f p q * ⟪p - q, w p⟫_ℝ =
      ∑ p ∈ S, ∑ q ∈ S, f p q * ⟪q - p, w q⟫_ℝ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [hf q p]
  have hadd : 2 * ∑ p ∈ S, ∑ q ∈ S, f p q * ⟪p - q, w p⟫_ℝ =
      ∑ p ∈ S, ∑ q ∈ S, (f p q * ⟪p - q, w p⟫_ℝ + f p q * ⟪q - p, w q⟫_ℝ) := by
    simp only [Finset.sum_add_distrib]
    linarith only [hswap]
  rw [hadd]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  have h1 : ⟪q - p, w q⟫_ℝ = -⟪p - q, w q⟫_ℝ := by
    rw [← neg_sub p q, inner_neg_left]
  rw [h1, inner_sub_right]; ring

lemma truss_virtual_work_neg (A V : Finset ℝ²) (D : ℝ)
    (hV : ∀ x, x ∈ V ↔ x ∈ A ∧ ∃ q ∈ A, dist x q = D)
    (ω lam : ℝ² → ℝ² → ℝ)
    (hω : ∀ p q, 0 ≤ ω p q ∧ ω p q = ω q p)
    (hωs : ∀ p ∈ A, ∀ q ∈ A, ω p q ≠ 0 → dist p q = 1)
    (hl : ∀ p q, 0 ≤ lam p q ∧ lam p q = lam q p)
    (hls : ∀ p ∈ A, ∀ q ∈ A, lam p q ≠ 0 → dist p q = D)
    (hlam1 : ∑ p ∈ A, ∑ q ∈ A, lam p q = 1)
    (hbal : ∀ p ∈ A, ∑ q ∈ A, ω p q • (p - q) = ∑ q ∈ A, lam p q • (p - q))
    (w : ℝ² → ℝ²)
    (hw1 : ∀ p ∈ V, ∀ q ∈ V, dist p q = 1 → 0 < ⟪p - q, w p - w q⟫_ℝ)
    (hwD : ∀ p ∈ V, ∀ q ∈ V, dist p q = D → ⟪p - q, w p - w q⟫_ℝ < 0) :
    ∑ v ∈ V, ∑ p ∈ A \ V, ω v p * ⟪v - p, w v⟫_ℝ < 0 := by
  have hVA : V ⊆ A := fun x hx => ((hV x).mp hx).1
  -- Balance dotted with w v and summed over v ∈ V
  have hbal_dot : ∑ v ∈ V, ∑ q ∈ A, ω v q * ⟪v - q, w v⟫_ℝ =
      ∑ v ∈ V, ∑ q ∈ A, lam v q * ⟪v - q, w v⟫_ℝ := by
    refine Finset.sum_congr rfl fun v hv => ?_
    have h1 := congrArg (fun u : ℝ² => ⟪u, w v⟫_ℝ) (hbal v (hVA hv))
    simpa only [sum_inner, real_inner_smul_left] using h1
  -- Split LHS into V and A \ V
  have hlhs_split : ∑ v ∈ V, ∑ q ∈ A, ω v q * ⟪v - q, w v⟫_ℝ =
      (∑ v ∈ V, ∑ q ∈ V, ω v q * ⟪v - q, w v⟫_ℝ) +
      (∑ v ∈ V, ∑ p ∈ A \ V, ω v p * ⟪v - p, w v⟫_ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hunion : V ∪ (A \ V) = A := Finset.union_sdiff_of_subset hVA
    have hdisj : Disjoint V (A \ V) := disjoint_sdiff_self_right
    rw [← Finset.sum_union hdisj, hunion]
  -- Restrict RHS to V × V since lam vanishes outside V
  have hlam_V : ∀ p ∈ A, ∀ q ∈ A, lam p q ≠ 0 → p ∈ V ∧ q ∈ V := by
    intro p hp q hq hnz
    have hd := hls p hp q hq hnz
    exact ⟨(hV p).mpr ⟨hp, q, hq, hd⟩, (hV q).mpr ⟨hq, p, hp, by rw [dist_comm]; exact hd⟩⟩
  have hrhs_eq : ∑ v ∈ V, ∑ q ∈ A, lam v q * ⟪v - q, w v⟫_ℝ =
      ∑ v ∈ V, ∑ q ∈ V, lam v q * ⟪v - q, w v⟫_ℝ := by
    refine Finset.sum_congr rfl fun v hv => ?_
    symm
    refine Finset.sum_subset hVA fun q hqA hqV => ?_
    have hz : lam v q = 0 := by
      by_contra hnz
      exact hqV (hlam_V v (hVA hv) q hqA hnz).2
    simp [hz]
  -- ω-part on V × V is ≥ 0
  have hωV_nonneg : 0 ≤ ∑ v ∈ V, ∑ q ∈ V, ω v q * ⟪v - q, w v⟫_ℝ := by
    have h2 := sym_weighted_inner_sum V ω w (fun p q => (hω p q).2)
    have hsum_nn : 0 ≤ ∑ p ∈ V, ∑ q ∈ V, ω p q * ⟪p - q, w p - w q⟫_ℝ := by
      refine Finset.sum_nonneg fun p hp => Finset.sum_nonneg fun q hq => ?_
      by_cases hz : ω p q = 0
      · simp [hz]
      · exact mul_nonneg (hω p q).1 (hw1 p hp q hq (hωs p (hVA hp) q (hVA hq) hz)).le
    linarith only [h2, hsum_nn]
  -- lam-part on V × V is < 0
  have hlamV_neg : ∑ v ∈ V, ∑ q ∈ V, lam v q * ⟪v - q, w v⟫_ℝ < 0 := by
    have h2 := sym_weighted_inner_sum V lam w (fun p q => (hl p q).2)
    have hsum_le : ∀ p ∈ V, ∀ q ∈ V, lam p q * ⟪p - q, w p - w q⟫_ℝ ≤ 0 := by
      intro p hp q hq
      by_cases hz : lam p q = 0
      · simp [hz]
      · exact mul_nonpos_of_nonneg_of_nonpos (hl p q).1
          (hwD p hp q hq (hls p (hVA hp) q (hVA hq) hz)).le
    have hne0 : ∑ p ∈ A, ∑ q ∈ A, lam p q ≠ 0 := by rw [hlam1]; exact one_ne_zero
    obtain ⟨p0, hp0A, hp0nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
    obtain ⟨q0, hq0A, hq0nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp0nz
    obtain ⟨hp0V, hq0V⟩ := hlam_V p0 hp0A q0 hq0A hq0nz
    have hstrict : lam p0 q0 * ⟪p0 - q0, w p0 - w q0⟫_ℝ < 0 :=
      mul_neg_of_pos_of_neg (lt_of_le_of_ne (hl p0 q0).1 (Ne.symm hq0nz))
        (hwD p0 hp0V q0 hq0V (hls p0 hp0A q0 hq0A hq0nz))
    have hinner_neg : ∑ q ∈ V, lam p0 q * ⟪p0 - q, w p0 - w q⟫_ℝ < 0 := by
      have hsplit := Finset.add_sum_erase V (fun q => lam p0 q * ⟪p0 - q, w p0 - w q⟫_ℝ) hq0V
      have hrest : ∑ q ∈ V.erase q0, lam p0 q * ⟪p0 - q, w p0 - w q⟫_ℝ ≤ 0 :=
        Finset.sum_nonpos fun q hq => hsum_le p0 hp0V q (Finset.mem_of_mem_erase hq)
      linarith only [hsplit, hstrict, hrest]
    have hsum_neg : ∑ p ∈ V, ∑ q ∈ V, lam p q * ⟪p - q, w p - w q⟫_ℝ < 0 := by
      have hsplit := Finset.add_sum_erase V (fun p => ∑ q ∈ V, lam p q * ⟪p - q, w p - w q⟫_ℝ) hp0V
      have hrest : ∑ p ∈ V.erase p0, ∑ q ∈ V, lam p q * ⟪p - q, w p - w q⟫_ℝ ≤ 0 :=
        Finset.sum_nonpos fun p hp => Finset.sum_nonpos fun q hq =>
          hsum_le p (Finset.mem_of_mem_erase hp) q hq
      linarith only [hsplit, hinner_neg, hrest]
    linarith only [h2, hsum_neg]
  linarith only [hbal_dot, hlhs_split, hrhs_eq, hωV_nonneg, hlamV_neg]

def H1 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop,
  ∀ A : Finset ℝ², A.card = n → let D := diam (A : Set ℝ²)
  let V := A.filter (fun p => ∃ q ∈ A, dist p q = D)
  (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) →
  (∃ w : ℝ² → ℝ², (∀ p ∈ V, ∀ q ∈ V, dist p q = 1 → 0 < ⟪p - q, w p - w q⟫_ℝ) ∧
    (∀ p ∈ V, ∀ q ∈ V, dist p q = D → ⟪p - q, w p - w q⟫_ℝ < 0)) →
  (∃ S ⊂ V, ∃ T : Finset ℝ², T.card = (A \ V).card + S.card ∧
    (∀ s ∈ T, ∀ t ∈ T, s ≠ t → 1 ≤ dist s t) ∧
    (∀ t ∈ T, ∀ v ∈ V \ S, 1 < dist t v) ∧
    (∀ t ∈ T, ∀ y ∈ (V \ S) ∪ T, dist t y < D)) →
  ∃ B : Finset ℝ², B.card = n ∧ (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧ diam (B : Set ℝ²) < D

def H2 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop,
    ∃ B : Finset ℝ², B.card = n ∧
      (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧
      diam (B : Set ℝ²) < Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) - 1 / 500000

def H3 : Prop :=
∀ᶠ n : ℕ in atTop,
let s3 := √3; let D0 := √(2*s3/π*n)
let K := (π/s3*D0+π/3)/(π/18-s3/12)
∀ A : Finset ℝ², A.card=n→let D := diam (A : Set ℝ²)
let V := A.filter (∃ q ∈ A, dist · q=D)
let I := A.filter (fun p => p ∉ V ∧ ∃ q ∈ A, dist p q=1)
(∀ p ∈ A, ∀ q ∈ A, p ≠ q→1 ≤ dist p q)→D0-2/s3 ≤ D→D < D0-1/500000→
(n-K ≤ ((A.filter fun p => 6 ≤ ((A.erase p).filter (dist p · < 2/s3)).card).card : ℝ))→
(V.card : ℝ) ≤ K→
(∀ w : ℝ²→ℝ², (∀ p ∈ V, w p=0)→
 (∀ p ∈ A, ∀ q ∈ A, dist p q=1→⟪p-q, w p-w q⟫_ℝ=0)→
 ∀ p ∈ A, ∀ q ∈ A, dist p q=1→w p=w q)→
(∀ v a : ℝ²→ℝ², (∀ p ∈ A, ∀ q ∈ A, dist p q=1→0 < ⟪p-q, v p-v q⟫_ℝ ∨
 (⟪p-q, v p-v q⟫_ℝ=0 ∧ 0 < ‖v p-v q‖^2+⟪p-q, a p-a q⟫_ℝ))→
 ∃ p ∈ A, ∃ q ∈ A, (∃ u ∈ A, dist p u=1) ∧ (∃ u ∈ A, dist q u=1) ∧ dist p q=D ∧
 (0 < ⟪p-q, v p-v q⟫_ℝ ∨ (⟪p-q, v p-v q⟫_ℝ=0 ∧ 0 ≤ ‖v p-v q‖^2+⟪p-q, a p-a q⟫_ℝ)))→
4*I.card+2 ≤ ((A ×ˢ A).filter fun z => dist z.1 z.2=1 ∧ (z.1 ∉ V ∨ z.2 ∉ V)).card→
(∃ s : ℝ²→ℝ²→ℝ, (∀ p q, 0 ≤ s p q ∧ s p q=s q p) ∧
 (∀ p ∈ A, ∀ q ∈ A, s p q ≠ 0→dist p q=1 ∧ (p ∉ V ∨ q ∉ V)) ∧
 (∀ p ∈ A, ∀ q ∈ A, dist p q=1→p ∉ V ∨ q ∉ V→0 < s p q) ∧
 ∀ p ∈ A, p ∉ V→∑ q ∈ A, s p q • (p-q)=0)→
¬(∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q=1 ∧ dist q r=1 ∧ dist p r=1)→
(∃ v ∈ V, (V.filter (dist v ·=1)).card ≤ 1)→
(∃ w : ℝ²→ℝ², (∀ p ∈ V, ∀ q ∈ V, dist p q=1→0 < ⟪p-q, w p-w q⟫_ℝ) ∧
 (∀ p ∈ V, ∀ q ∈ V, dist p q=D→⟪p-q, w p-w q⟫_ℝ < 0) ∧
 ∃ ω l : ℝ²→ℝ²→ℝ, (∀ p q, 0 ≤ ω p q ∧ ω p q=ω q p) ∧
 (∀ p ∈ A, ∀ q ∈ A, ω p q ≠ 0→dist p q=1) ∧ (∀ p q, 0 ≤ l p q ∧ l p q=l q p) ∧
 (∀ p ∈ A, ∀ q ∈ A, l p q ≠ 0→dist p q=D) ∧ ∑ p ∈ A, ∑ q ∈ A, l p q=1 ∧
 (∀ p ∈ A, ∑ q ∈ A, ω p q • (p-q)=∑ q ∈ A, l p q • (p-q)) ∧
 ∑ v ∈ V, ∑ p ∈ A \ V, ω v p*⟪v-p, w v⟫_ℝ < 0)→
¬(∃ S ⊂ V, ∃ T : Finset ℝ², T.card=(A \ V).card+S.card ∧
 (∀ s ∈ T, ∀ t ∈ T, s ≠ t→1 ≤ dist s t) ∧ (∀ t ∈ T, ∀ v ∈ V \ S, 1 < dist t v) ∧
 ∀ t ∈ T, ∀ y ∈ (V \ S) ∪ T, dist t y < D)→False

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  classical
  intro h1 h2 h3
  filter_upwards [h1, h2, h3] with n hn1 hn2 hn3
  dsimp only at hn1 hn2 hn3 ⊢
  intro A hcard hsep hDlo _hDhi hdeg hVcard hrig hstress hbars hnc hpos htf hopen hw
  set D := diam (A : Set ℝ²)
  set V := A.filter (fun p => ∃ q ∈ A, dist p q = D)
  by_cases hpop : ∃ S ⊂ V, ∃ T : Finset ℝ², T.card = (A \ V).card + S.card ∧
      (∀ s ∈ T, ∀ t ∈ T, s ≠ t → 1 ≤ dist s t) ∧
      (∀ t ∈ T, ∀ v ∈ V \ S, 1 < dist t v) ∧
      (∀ t ∈ T, ∀ y ∈ (V \ S) ∪ T, dist t y < D)
  · exact hn1 A hcard hsep hw hpop
  · by_cases htight : D < Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) - 1 / 500000
    · by_contra hbetter
      have hD_pos : 0 < D := by
        obtain ⟨p, hp, _, q, hq, _, _, hpq, _, _⟩ := hnc
        exact lt_of_lt_of_le (by rw [hpq]; norm_num)
          (dist_le_diam_of_mem A.finite_toSet.isBounded hp hq)
      have hmin : ∀ B : Finset ℝ², B.card = A.card →
          (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) → D ≤ diam (B : Set ℝ²) := by
        intro B hBc hBsep
        by_contra! hlt
        exact hbetter ⟨B, hBc.trans hcard, hBsep, hlt⟩
      have hrig2 := OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1.global_second_order_rigidity_core
        A hsep hD_pos hmin
      obtain ⟨w, hw1, hwD⟩ := hw
      obtain ⟨ω, lam, hω, hωs, hl, hls, hlam1, hbal⟩ := hstress
      have hvw := truss_virtual_work_neg A V D (fun _ => Finset.mem_filter)
        ω lam hω hωs hl hls hlam1 hbal w hw1 hwD
      exact hn3 A hcard hsep hDlo htight hdeg hVcard hrig hrig2 hbars hpos htf hopen
        ⟨w, hw1, hwD, ω, lam, hω, hωs, hl, hls, hlam1, hbal, hvw⟩ hpop
    · obtain ⟨B, hBc, hBsep, hBdiam⟩ := hn2
      exact ⟨B, hBc, hBsep, lt_of_lt_of_le hBdiam (not_lt.mp htight)⟩

end OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
