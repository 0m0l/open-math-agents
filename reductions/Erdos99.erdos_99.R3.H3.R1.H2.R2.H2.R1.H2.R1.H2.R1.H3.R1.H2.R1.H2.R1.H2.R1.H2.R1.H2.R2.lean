import OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Problem: Erdős Problem 99 (Step R3.H3.R1.H2.R2.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R2)
-- Credit: @Stratkoss

/-!
# Narrowing `DeepRimStressed` (`B9.H2.R1.H2`) by free capacity, unbounded pop, and 2nd-order rigidity

Splits `DeepRimStressed` into:
- `H1`: a 1-separated `n`-point set of diameter `< sqrt(2 * sqrt 3 / pi * n) - 43 / 1250` exists
  for all large `n` (two-for-three exchanges on a translated triangular lattice, twelve sectors).
- `H2` (`DeepRimStressedCore`): `DeepRimStressed` upgraded with `D < D0 - 43 / 1250`,
  global second-order rigidity on the unit-contact core (`global_second_order_rigidity_core`),
  and unbounded nonempty pop prohibition `¬(∃ S ⊆ V, S.Nonempty ∧ ∃ T, ...)` (removing `S.card ≤ 8`,
  derived directly from global optimality via `alt (V \ S) D`, `exposed_active`, and `small_step`).
-/

open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal

namespace OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2

private lemma small_step (W T : Finset ℝ²) (D : ℝ) (hD : 1 < D)
    (hW1 : ∀ p ∈ W, ∀ q ∈ W, p ≠ q → 1 ≤ dist p q)
    (hWD : ∀ p ∈ W, ∀ q ∈ W, dist p q ≤ D)
    (hT1 : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → 1 ≤ dist s t)
    (hTW : ∀ t ∈ T, ∀ v ∈ W, 1 < dist t v)
    (hTD : ∀ t ∈ T, ∀ y ∈ W ∪ T, dist t y < D)
    (w : ℝ² → ℝ²)
    (hw1 : ∀ p ∈ W, ∀ q ∈ W, dist p q = 1 → 0 < ⟪p - q, w p - w q⟫_ℝ)
    (hwD : ∀ p ∈ W, ∀ q ∈ W, dist p q = D → ⟪p - q, w p - w q⟫_ℝ < 0) :
    ∃ B : Finset ℝ², B.card = W.card + T.card ∧
      (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧ diam (B : Set ℝ²) < D := by
  classical
  let w' : ℝ² → ℝ² := fun x => if x ∈ W then w x else 0
  let f (t : ℝ) (p : ℝ²) := p + t • w' p
  have hdisj : Disjoint W T := by
    rw [Finset.disjoint_left]
    intro x hxW hxT
    have h := hTW x hxT x hxW
    rw [dist_self] at h
    linarith
  have hC1 : ∀ x ∈ W ∪ T, ∀ y ∈ W ∪ T, x ≠ y → 1 ≤ dist x y := by
    intro x hx y hy hne
    rcases Finset.mem_union.mp hx with hxW | hxT <;>
      rcases Finset.mem_union.mp hy with hyW | hyT
    · exact hW1 x hxW y hyW hne
    · rw [dist_comm]
      exact (hTW y hyT x hxW).le
    · exact (hTW x hxT y hyW).le
    · exact hT1 x hxT y hyT hne
  have hCD : ∀ x ∈ W ∪ T, ∀ y ∈ W ∪ T, dist x y ≤ D := by
    intro x hx y hy
    rcases Finset.mem_union.mp hx with hxW | hxT
    · rcases Finset.mem_union.mp hy with hyW | hyT
      · exact hWD x hxW y hyW
      · rw [dist_comm]
        exact (hTD y hyT x hx).le
    · exact (hTD x hxT y hy).le
  have hunit : ∀ x ∈ W ∪ T, ∀ y ∈ W ∪ T, dist x y = 1 →
      (x ∈ W ∧ y ∈ W) ∨ (x ∉ W ∧ y ∉ W) := by
    intro x hx y hy h
    by_cases hxW : x ∈ W <;> by_cases hyW : y ∈ W
    · exact Or.inl ⟨hxW, hyW⟩
    · have hyT : y ∈ T := (Finset.mem_union.mp hy).resolve_left hyW
      have h' := hTW y hyT x hxW
      rw [dist_comm, h] at h'
      exact absurd h' (lt_irrefl _)
    · have hxT : x ∈ T := (Finset.mem_union.mp hx).resolve_left hxW
      have h' := hTW x hxT y hyW
      rw [h] at h'
      exact absurd h' (lt_irrefl _)
    · exact Or.inr ⟨hxW, hyW⟩
  have hdiamW : ∀ x ∈ W ∪ T, ∀ y ∈ W ∪ T, dist x y = D → x ∈ W ∧ y ∈ W := by
    intro x hx y hy h
    constructor
    · by_contra hxW
      have hxT : x ∈ T := (Finset.mem_union.mp hx).resolve_left hxW
      have h' := hTD x hxT y hy
      rw [h] at h'
      exact lt_irrefl _ h'
    · by_contra hyW
      have hyT : y ∈ T := (Finset.mem_union.mp hy).resolve_left hyW
      have h' := hTD y hyT x hx
      rw [dist_comm, h] at h'
      exact lt_irrefl _ h'
  have hcont (p q : ℝ²) : Continuous (fun t => dist (f t p) (f t q)) := by
    dsimp [f]
    fun_prop
  have hev1 : ∀ z ∈ ((W ∪ T) ×ˢ (W ∪ T)).filter (fun z => 1 < dist z.1 z.2),
      ∀ᶠ t : ℝ in 𝓝[>] 0, 1 < dist (f t z.1) (f t z.2) := by
    intro z hz
    exact nhdsWithin_le_nhds ((hcont z.1 z.2).continuousAt.eventually
      (isOpen_Ioi.mem_nhds (by simpa [f] using (Finset.mem_filter.mp hz).2)))
  have hevD : ∀ z ∈ ((W ∪ T) ×ˢ (W ∪ T)).filter (fun z => dist z.1 z.2 < D),
      ∀ᶠ t : ℝ in 𝓝[>] 0, dist (f t z.1) (f t z.2) < D := by
    intro z hz
    exact nhdsWithin_le_nhds ((hcont z.1 z.2).continuousAt.eventually
      (isOpen_Iio.mem_nhds (by simpa [f] using (Finset.mem_filter.mp hz).2)))
  have hsq (t : ℝ) (p q : ℝ²) (hp : p ∈ W) (hq : q ∈ W) :
      dist (f t p) (f t q) ^ 2 =
        dist p q ^ 2 + 2 * t * ⟪p - q, w p - w q⟫_ℝ + t ^ 2 * ‖w p - w q‖ ^ 2 := by
    have hh : f t p - f t q = (p - q) + t • (w p - w q) := by
      simp only [f, w', hp, hq, if_true]
      rw [smul_sub]
      abel
    rw [dist_eq_norm, hh, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, ← dist_eq_norm]
    ring
  have hevDD : ∀ z ∈ (W ×ˢ W).filter (fun z => dist z.1 z.2 = D),
      ∀ᶠ t : ℝ in 𝓝[>] 0, dist (f t z.1) (f t z.2) < D := by
    intro z hz
    obtain ⟨hzW, hzD⟩ := Finset.mem_filter.mp hz
    obtain ⟨hz1, hz2⟩ := Finset.mem_product.mp hzW
    have hc := hwD z.1 hz1 z.2 hz2 hzD
    have hδ : 0 < -2 * ⟪z.1 - z.2, w z.1 - w z.2⟫_ℝ / (‖w z.1 - w z.2‖ ^ 2 + 1) :=
      div_pos (by linarith) (by positivity)
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    have h1 : t * (‖w z.1 - w z.2‖ ^ 2 + 1) < -2 * ⟪z.1 - z.2, w z.1 - w z.2⟫_ℝ :=
      (lt_div_iff₀ (by positivity)).mp ht.2
    have h2 := hsq t z.1 z.2 hz1 hz2
    rw [hzD] at h2
    have h3 : dist (f t z.1) (f t z.2) ^ 2 < D ^ 2 := by
      nlinarith [mul_pos ht.1 (sub_pos.mpr h1), sq_nonneg t]
    exact lt_of_pow_lt_pow_left₀ 2 (by linarith) h3
  have ht0 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, ht1, htD, htDD⟩ := (ht0.and (((Filter.eventually_all_finset _).mpr hev1).and
    (((Filter.eventually_all_finset _).mpr hevD).and
      ((Filter.eventually_all_finset _).mpr hevDD)))).exists
  have hfixW (x : ℝ²) (hx : x ∉ W) : f t x = x := by simp [f, w', hx]
  have hstrict1 (x : ℝ²) (hx : x ∈ W) (y : ℝ²) (hy : y ∈ W) (h : dist x y = 1) :
      1 < dist (f t x) (f t y) := by
    have h2 := hsq t x y hx hy
    rw [h] at h2
    have hpos := hw1 x hx y hy h
    nlinarith [mul_pos ht hpos, mul_nonneg (sq_nonneg t) (sq_nonneg ‖w x - w y‖),
      dist_nonneg (x := f t x) (y := f t y)]
  have hsep' : ∀ x ∈ W ∪ T, ∀ y ∈ W ∪ T, x ≠ y → 1 ≤ dist (f t x) (f t y) := by
    intro x hx y hy hne
    rcases (hC1 x hx y hy hne).lt_or_eq with h | h
    · exact (ht1 (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, h⟩)).le
    · rcases hunit x hx y hy h.symm with ⟨hxW, hyW⟩ | ⟨hxW, hyW⟩
      · exact (hstrict1 x hxW y hyW h.symm).le
      · rw [hfixW x hxW, hfixW y hyW, ← h]
  have hlt' : ∀ x ∈ W ∪ T, ∀ y ∈ W ∪ T, dist (f t x) (f t y) < D := by
    intro x hx y hy
    rcases (hCD x hx y hy).lt_or_eq with h | h
    · exact htD (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, h⟩)
    · obtain ⟨hxW, hyW⟩ := hdiamW x hx y hy h
      exact htDD (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxW, hyW⟩, h⟩)
  have hinj : Set.InjOn (f t) ((W ∪ T : Finset ℝ²) : Set ℝ²) := by
    intro p hp q hq he
    by_contra hn
    have h := hsep' p hp q hq hn
    rw [he, dist_self] at h
    norm_num at h
  refine ⟨(W ∪ T).image (f t), ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, Finset.card_union_of_disjoint hdisj]
  · intro p hp q hq hn
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hq
    exact hsep' x hx y hy (fun he => hn (congrArg (f t) he))
  · by_cases hne : ((W ∪ T).image (f t)).Nonempty
    · obtain ⟨⟨x, y⟩, hxy, hm⟩ := Finset.exists_max_image
        (((W ∪ T).image (f t)) ×ˢ ((W ∪ T).image (f t))) (fun z => dist z.1 z.2)
        (hne.product hne)
      have h1 : diam (((W ∪ T).image (f t) : Finset ℝ²) : Set ℝ²) ≤ dist x y :=
        Metric.diam_le_of_forall_dist_le dist_nonneg fun a ha b hb =>
          hm (a, b) (Finset.mem_product.mpr ⟨ha, hb⟩)
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
      exact h1.trans_lt (hlt' x' hx' y' hy')
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.coe_empty, Metric.diam_empty]
      linarith

def H1 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop,
    ∃ B : Finset ℝ², B.card = n ∧
      (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧
      diam (B : Set ℝ²) < Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) - 43 / 1250

def H2 : Prop :=
∀ᶠ n : ℕ in atTop,
let s3 := √3; let D0 := √(2*s3/π*n)
let K := (π/s3*D0+π/3)/(π/18-s3/12)
∀ A : Finset ℝ², A.card=n→let D := diam (A : Set ℝ²)
let V := A.filter (∃ q ∈ A, dist · q=D)
let I := A.filter (fun p => p ∉ V ∧ ∃ q ∈ A, dist p q=1)
(∀ p∈A, ∀ q∈A, p≠q→1 ≤ dist p q)→D0-2/s3≤D→D < D0-43/1250→
(n-K≤((A.filter fun p => 6≤((A.erase p).filter (dist p · < 2/s3)).card).card : ℝ))→
1/(2*sin (π/(2*V.card)))≤D→D≤1/sin (π/V.card)→
(∀ v∈V, ∀ x∈V, ∀ y∈V, x≠y→dist v x=1→dist v y=1→1-⟪v-x,y-v⟫_ℝ≤1/20000)→
(∀ p∈I, (V.filter (dist p ·=1)).card≤1)→
(∀ v∈V, (I.filter (dist v ·=1)).card≤1)→
(∀ w : ℝ²→ℝ², (∀ p∈V, w p=0)→
 (∀ p∈A, ∀ q∈A, dist p q=1→⟪p-q,w p-w q⟫_ℝ=0)→
 ∀ p∈A, ∀ q∈A, dist p q=1→w p=w q)→
(∀ v a : ℝ²→ℝ², (∀ p∈A, ∀ q∈A, dist p q=1→0 < ⟪p-q,v p-v q⟫_ℝ∨
 (⟪p-q,v p-v q⟫_ℝ=0∧0 < ‖v p-v q‖^2+⟪p-q,a p-a q⟫_ℝ))→
 ∃ p∈A, ∃ q∈A, (∃ u∈A, dist p u=1)∧(∃ u∈A, dist q u=1)∧dist p q=D∧
 (0 < ⟪p-q,v p-v q⟫_ℝ∨(⟪p-q,v p-v q⟫_ℝ=0∧0≤‖v p-v q‖^2+⟪p-q,a p-a q⟫_ℝ)))→
4*I.card+2 ≤ ((A×ˢ A).filter fun z => dist z.1 z.2=1∧(z.1∉V∨z.2∉V)).card→
(∃ s : ℝ²→ℝ²→ℝ, (∀ p q, 0 ≤ s p q∧s p q=s q p)∧
 (∀ p∈A, ∀ q∈A, s p q≠0 ↔ dist p q=1∧(p∉V∨q∉V))∧
 ∀ p∈I, ∑ q∈A, s p q • (p-q)=0)→
¬(∃ p∈A, ∃ q∈A, ∃ r∈A, dist p q=1∧dist q r=1∧dist p r=1)→
¬(∃ S⊆V, S.Nonempty∧∃ T : Finset ℝ², T.card=(A \ V).card+S.card∧
 (∀ s∈T, ∀ t∈T, s≠t→1 ≤ dist s t)∧(∀ t∈T, ∀ v∈V \ S, 1 < dist t v)∧
 ∀ t∈T, ∀ y∈(V \ S)∪T, dist t y < D)→
(∃ p∈I, ∀ v∈V, ∀ u∈V, dist v u=1→2 < |(u-v) 0*(p-v) 1-(u-v) 1*(p-v) 0|)→
(∃ ω l : ℝ²→ℝ²→ℝ, (∀ p q, 0 ≤ ω p q∧ω p q=ω q p)∧
 (∀ p∈V, ∀ q∈V, ω p q≠0 ↔ dist p q=1)∧(∀ p q, 0 ≤ l p q∧l p q=l q p)∧
 (∀ p∈V, ∀ q∈V, l p q≠0→dist p q=D)∧(∀ v∈V, ∃ q∈V, l v q≠0)∧
 ∑ p∈V, ∑ q∈V, l p q=1∧∑ p∈V, ∑ q∈V, ω p q=D^2∧
 ∀ p∈V, ∑ q∈V, ω p q • (p-q)=∑ q∈V, l p q • (p-q))→False

theorem main : H1 → H2 →
    OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro h1 h2
  filter_upwards [h1, h2, Filter.eventually_ge_atTop 65] with n hn1 hn2 hn65
  dsimp only at hn1 hn2 ⊢
  intro A hcard hsep hDlo _hDhi hdeg hsq1 hsq2 hturn hspin hsbar hrig hbars hpos htf _hnopop hdelem hst
  set D := diam (A : Set ℝ²)
  set V := A.filter (fun p => ∃ q ∈ A, dist p q = D)
  by_cases htight : D < Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) - 43 / 1250
  · by_contra hbetter
    have hD2 : (2 : ℝ) ≤ D :=
      OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.diam_ge_two
        A (by omega) hsep
    have hD_pos : 0 < D := by linarith
    have hD1 : D ≠ 1 := by linarith
    have hmin : ∀ B : Finset ℝ², B.card = A.card →
        (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) → D ≤ diam (B : Set ℝ²) := by
      intro B hBc hBsep
      by_contra! hlt
      exact hbetter ⟨B, hBc.trans hcard, hBsep, hlt⟩
    have hrig2 := OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1.global_second_order_rigidity_core
      A hsep hD_pos hmin
    obtain ⟨s, hs1, hs2, hs3, hs4⟩ := hpos
    have hs_iff : ∀ p ∈ A, ∀ q ∈ A, s p q ≠ 0 ↔ dist p q = 1 ∧ (p ∉ V ∨ q ∉ V) := by
      intro p hp q hq
      exact ⟨hs2 p hp q hq, fun ⟨hd, hor⟩ => (hs3 p hp q hq hd hor).ne'⟩
    have hnopop_full : ¬(∃ S ⊆ V, S.Nonempty ∧ ∃ T : Finset ℝ², T.card = (A \ V).card + S.card ∧
        (∀ s ∈ T, ∀ t ∈ T, s ≠ t → 1 ≤ dist s t) ∧
        (∀ t ∈ T, ∀ v ∈ V \ S, 1 < dist t v) ∧
        ∀ t ∈ T, ∀ y ∈ (V \ S) ∪ T, dist t y < D) := by
      rintro ⟨S, hSV, hSne, T, hTc, hT1, hTW, hTD⟩
      obtain ⟨s0, hs0S⟩ := hSne
      obtain ⟨hs0A, s0', hs0'A, hs00⟩ := Finset.mem_filter.mp (hSV hs0S)
      have hWA : V \ S ⊆ A := fun x hx => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1
      have hWV : ∀ v ∈ V \ S, ∃ v' ∈ A, dist v v' = D := fun v hv =>
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2
      rcases OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.alt
          (V \ S) D hD1 with ⟨w, hw1, hwD⟩ | ⟨β, hβ, hβs, hβne, heq⟩
      · obtain ⟨B, hBc, hBs, hBd⟩ := small_step (V \ S) T D (by linarith)
          (fun p hp q hq hne => hsep p (hWA hp) q (hWA hq) hne)
          (fun p hp q hq => dist_le_diam_of_mem A.finite_toSet.isBounded (hWA hp) (hWA hq))
          hT1 hTW hTD w hw1 hwD
        apply hbetter
        refine ⟨B, ?_, hBs, hBd⟩
        have c1 := Finset.card_sdiff_add_card_eq_card hSV
        have c2 := Finset.card_sdiff_add_card_eq_card
          (Finset.filter_subset (fun p => ∃ q ∈ A, dist p q = D) A)
        rw [hBc, hTc]
        change (V \ S).card + ((A \ V).card + S.card) = n
        change (A \ V).card + V.card = A.card at c2
        omega
      · obtain ⟨q, hq⟩ := OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.exposed_active
            A (V \ S) hsep hD2 hWA hWV β hβ hβs heq hβne s0 hs0A _ _
            (OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.expose_all
              A s0 s0' hs0'A hs00)
        exact absurd (hβs s0 q hq).1 (fun h => (Finset.mem_sdiff.mp h).2 hs0S)
    exact hn2 A hcard hsep hDlo htight hdeg hsq1 hsq2 hturn hspin hsbar hrig hrig2 hbars
      ⟨s, hs1, hs_iff, fun p hp => hs4 p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2.1⟩
      htf hnopop_full hdelem hst
  · obtain ⟨B, hBc, hBsep, hBdiam⟩ := hn1
    exact ⟨B, hBc, hBsep, lt_of_lt_of_le hBdiam (not_lt.mp htight)⟩

end OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2
