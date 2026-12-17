import OMAReductions.R_Erdos101_erdos_101_R41

/-!
# Proof of Erdos101.erdos_101.R41.H1

General-position origin `o` avoiding `S` and all lines `L ∈ B`, normalized
polar covectors `(uL, vL)`, dual collinearity of concurrent triples, and
Kelvin circle-inversion duality.
-/

open EuclideanGeometry
open scoped Classical Finset BigOperators

private noncomputable def pt (x y : ℝ) : ℝ² :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

private lemma pt_zero (x y : ℝ) : pt x y 0 = x := by simp [pt]
private lemma pt_one (x y : ℝ) : pt x y 1 = y := by simp [pt]

private lemma r2_ext {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i <;> [exact h0; exact h1]

private lemma line_covector {u v : ℝ²} (huv : u ≠ v) :
    let a : ℝ := -(v 1 - u 1)
    let b : ℝ := v 0 - u 0
    let c : ℝ := -(a * u 0 + b * u 1)
    0 < a ^ 2 + b ^ 2 ∧ ∀ p : ℝ², p ∈ line[ℝ, u, v] ↔ a * p 0 + b * p 1 + c = 0 := by
  intro a b c
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push Not at h
    exact huv (r2_ext (by dsimp only [b] at h; linarith) (by dsimp only [a] at h; linarith))
  have hpos : 0 < a ^ 2 + b ^ 2 := by
    rcases hab with ha | hb
    · linarith [sq_pos_of_ne_zero ha, sq_nonneg b]
    · linarith [sq_pos_of_ne_zero hb, sq_nonneg a]
  refine ⟨hpos, fun p => ?_⟩
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    have h0 : (AffineMap.lineMap u v t) 0 = u 0 + t * (v 0 - u 0) := by
      simp [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]; ring
    have h1 : (AffineMap.lineMap u v t) 1 = u 1 + t * (v 1 - u 1) := by
      simp [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]; ring
    rw [h0, h1]; dsimp only [a, b, c]; ring
  · intro heq
    rcases hab with ha | hb
    · have h1ne : v 1 - u 1 ≠ 0 := fun h0 => ha (by dsimp only [a]; linarith)
      refine ⟨(p 1 - u 1) / (v 1 - u 1), r2_ext ?_ ?_⟩
      · simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
          PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        dsimp only [a, b, c] at heq; field_simp [h1ne]; linarith
      · simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
          PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        field_simp [h1ne]; ring
    · have h0ne : v 0 - u 0 ≠ 0 := hb
      refine ⟨(p 0 - u 0) / (v 0 - u 0), r2_ext ?_ ?_⟩
      · simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
          PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        field_simp [h0ne]; ring
      · simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
          PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        dsimp only [a, b, c] at heq; field_simp [h0ne]; linarith

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R41.H1 := by
  intro S B hB
  -- First pick raw covectors (aL, bL, cL) for every L ∈ B.
  have hex : ∀ L ∈ B, ∃ a b c : ℝ,
      0 < a ^ 2 + b ^ 2 ∧ ∀ p : ℝ², p ∈ L ↔ a * p 0 + b * p 1 + c = 0 := by
    intro L hL
    rcases hB L hL with ⟨⟨u, _, v, _, huv, rfl⟩, _⟩
    exact ⟨-(v 1 - u 1), v 0 - u 0, -(-(v 1 - u 1) * u 0 + (v 0 - u 0) * u 1), line_covector huv⟩
  let pick : AffineSubspace ℝ ℝ² → ℝ × ℝ × ℝ := fun L =>
    if h : L ∈ B then
      let a := Classical.choose (hex L h)
      let h1 := Classical.choose_spec (hex L h)
      let b := Classical.choose h1
      let h2 := Classical.choose_spec h1
      let c := Classical.choose h2
      (a, b, c)
    else (1, 0, 0)
  let aL : AffineSubspace ℝ ℝ² → ℝ := fun L => (pick L).1
  let bL : AffineSubspace ℝ ℝ² → ℝ := fun L => (pick L).2.1
  let cL : AffineSubspace ℝ ℝ² → ℝ := fun L => (pick L).2.2
  have hrep : ∀ L ∈ B,
      0 < (aL L) ^ 2 + (bL L) ^ 2 ∧
      ∀ p : ℝ², p ∈ L ↔ aL L * p 0 + bL L * p 1 + cL L = 0 := by
    intro L hL
    dsimp only [aL, bL, cL, pick]
    rw [dif_pos hL]
    exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hex L hL)))
  -- Pick x0 avoiding S.image (· 0) and all vertical lines (bL L = 0) in B.
  let BadX : Finset ℝ :=
    S.image (fun p => p 0) ∪ (B.filter (fun L => bL L = 0)).image (fun L => -cL L / aL L)
  obtain ⟨x0, hx0⟩ := Infinite.exists_notMem_finset BadX
  -- Pick y0 avoiding all non-vertical lines (bL L ≠ 0) at x = x0.
  let BadY : Finset ℝ :=
    (B.filter (fun L => bL L ≠ 0)).image (fun L => -(aL L * x0 + cL L) / bL L)
  obtain ⟨y0, hy0⟩ := Infinite.exists_notMem_finset BadY
  let o : ℝ² := pt x0 y0
  have ho0 : o 0 = x0 := pt_zero x0 y0
  have ho1 : o 1 = y0 := pt_one x0 y0
  have ho_S : ∀ p ∈ S, 0 < (p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2 := by
    intro p hp
    have hne : p 0 - o 0 ≠ 0 := by
      intro h0
      apply hx0
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨p, hp, by rw [← ho0]; linarith⟩
    linarith [sq_pos_of_ne_zero hne, sq_nonneg (p 1 - o 1)]
  have ho_B : ∀ L ∈ B, o ∉ L := by
    intro L hL hoL
    have heq : aL L * x0 + bL L * y0 + cL L = 0 := by
      rw [← ho0, ← ho1]; exact ((hrep L hL).2 o).mp hoL
    by_cases hb0 : bL L = 0
    · have ha0 : aL L ≠ 0 := by
        intro ha
        have hpos := (hrep L hL).1; rw [ha, hb0] at hpos; norm_num at hpos
      apply hx0
      apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨L, Finset.mem_filter.mpr ⟨hL, hb0⟩, ?_⟩
      rw [hb0] at heq
      field_simp [ha0]; linarith
    · apply hy0
      refine Finset.mem_image.mpr ⟨L, Finset.mem_filter.mpr ⟨hL, hb0⟩, ?_⟩
      field_simp [hb0]; linarith
  -- Normalize covectors relative to o: d(L) = -(aL L * o 0 + bL L * o 1 + cL L) ≠ 0.
  let dL : AffineSubspace ℝ ℝ² → ℝ := fun L => -(aL L * o 0 + bL L * o 1 + cL L)
  have hdL_ne : ∀ L ∈ B, dL L ≠ 0 := by
    intro L hL h0
    apply ho_B L hL
    rw [(hrep L hL).2]
    dsimp only [dL] at h0
    linarith
  let uL : AffineSubspace ℝ ℝ² → ℝ := fun L => aL L / dL L
  let vL : AffineSubspace ℝ ℝ² → ℝ := fun L => bL L / dL L
  have hpolar : ∀ L ∈ B,
      0 < (uL L) ^ 2 + (vL L) ^ 2 ∧
      ∀ p : ℝ², p ∈ L ↔ uL L * (p 0 - o 0) + vL L * (p 1 - o 1) = 1 := by
    intro L hL
    have hd : dL L ≠ 0 := hdL_ne L hL
    have hpos : 0 < (uL L) ^ 2 + (vL L) ^ 2 := by
      dsimp only [uL, vL]
      have : (aL L / dL L) ^ 2 + (bL L / dL L) ^ 2 = ((aL L) ^ 2 + (bL L) ^ 2) / (dL L) ^ 2 := by
        field_simp [hd]
      rw [this]
      exact div_pos (hrep L hL).1 (sq_pos_of_ne_zero hd)
    refine ⟨hpos, fun p => ?_⟩
    rw [(hrep L hL).2]
    dsimp only [uL, vL]
    constructor
    · intro h
      have h' : aL L * (p 0 - o 0) + bL L * (p 1 - o 1) = dL L := by dsimp only [dL]; linarith
      field_simp [hd]; exact h'
    · intro h
      have h' : aL L * (p 0 - o 0) + bL L * (p 1 - o 1) = dL L := by field_simp [hd] at h; exact h
      dsimp only [dL] at h'; linarith
  refine ⟨o, uL, vL, ho_S, ho_B, hpolar, ?_, ?_, ?_, ?_⟩
  · -- Injectivity of L ↦ (uL L, vL L) on B.
    intro L1 hL1 L2 hL2 hu hv
    apply SetLike.ext
    intro p
    rw [(hpolar L1 hL1).2, (hpolar L2 hL2).2, hu, hv]
  · -- Dual collinearity of concurrent triples.
    intro L1 hL1 L2 hL2 L3 hL3 p hp1 hp2 hp3
    have e1 : uL L1 * (p 0 - o 0) + vL L1 * (p 1 - o 1) = 1 := ((hpolar L1 hL1).2 p).mp hp1
    have e2 : uL L2 * (p 0 - o 0) + vL L2 * (p 1 - o 1) = 1 := ((hpolar L2 hL2).2 p).mp hp2
    have e3 : uL L3 * (p 0 - o 0) + vL L3 * (p 1 - o 1) = 1 := ((hpolar L3 hL3).2 p).mp hp3
    have hpne : p 0 - o 0 ≠ 0 ∨ p 1 - o 1 ≠ 0 := by
      by_contra h; push Not at h
      rw [h.1, h.2] at e1
      norm_num at e1
    rcases hpne with hx | hy
    · apply mul_left_cancel₀ hx
      rw [mul_zero]
      linear_combination (vL L3 - vL L1) * (e2 - e1) - (vL L2 - vL L1) * (e3 - e1)
    · apply mul_left_cancel₀ hy
      rw [mul_zero]
      linear_combination -(uL L3 - uL L1) * (e2 - e1) + (uL L2 - uL L1) * (e3 - e1)
  · -- Injectivity of Kelvin inversion on S.
    intro p hp q hq h0 h1
    let Np := (p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2
    let Nq := (q 0 - o 0) ^ 2 + (q 1 - o 1) ^ 2
    have hNp : 0 < Np := ho_S p hp
    have hNq : 0 < Nq := ho_S q hq
    have hinv : 1 / Np = 1 / Nq := by
      have hsq : ((p 0 - o 0) / Np) ^ 2 + ((p 1 - o 1) / Np) ^ 2 =
          ((q 0 - o 0) / Nq) ^ 2 + ((q 1 - o 1) / Nq) ^ 2 := by rw [h0, h1]
      have hL : ((p 0 - o 0) / Np) ^ 2 + ((p 1 - o 1) / Np) ^ 2 = 1 / Np := by
        have hNp_ne : Np ≠ 0 := ne_of_gt hNp
        dsimp only [Np] at hNp_ne ⊢
        field_simp [hNp_ne]
      have hR : ((q 0 - o 0) / Nq) ^ 2 + ((q 1 - o 1) / Nq) ^ 2 = 1 / Nq := by
        have hNq_ne : Nq ≠ 0 := ne_of_gt hNq
        dsimp only [Nq] at hNq_ne ⊢
        field_simp [hNq_ne]
      linarith
    have hNeq : Np = Nq := by
      have : Np⁻¹ = Nq⁻¹ := by simpa only [one_div] using hinv
      exact inv_injective this
    have hx : p 0 = q 0 := by
      have hNp_ne : Np ≠ 0 := ne_of_gt hNp
      change (p 0 - o 0) / Np = (q 0 - o 0) / Nq at h0
      rw [← hNeq] at h0
      have := (div_left_inj' hNp_ne).mp h0
      linarith
    have hy : p 1 = q 1 := by
      have hNp_ne : Np ≠ 0 := ne_of_gt hNp
      change (p 1 - o 1) / Np = (q 1 - o 1) / Nq at h1
      rw [← hNeq] at h1
      have := (div_left_inj' hNp_ne).mp h1
      linarith
    ext i
    fin_cases i
    · exact hx
    · exact hy
  · -- Kelvin circle-inversion equivalence.
    intro L hL p hNp
    rw [(hpolar L hL).2]
    let Np := (p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2
    have hNp_ne : Np ≠ 0 := ne_of_gt hNp
    change uL L * (p 0 - o 0) + vL L * (p 1 - o 1) = 1 ↔
      ((p 0 - o 0) / Np - uL L / 2) ^ 2 + ((p 1 - o 1) / Np - vL L / 2) ^ 2 =
      ((uL L) ^ 2 + (vL L) ^ 2) / 4
    have halg : ((p 0 - o 0) / Np - uL L / 2) ^ 2 + ((p 1 - o 1) / Np - vL L / 2) ^ 2 -
        ((uL L) ^ 2 + (vL L) ^ 2) / 4 =
        (1 - (uL L * (p 0 - o 0) + vL L * (p 1 - o 1))) / Np := by
      field_simp [hNp_ne]
      dsimp only [Np]
      ring
    constructor
    · intro h
      have h0 : ((p 0 - o 0) / Np - uL L / 2) ^ 2 + ((p 1 - o 1) / Np - vL L / 2) ^ 2 -
          ((uL L) ^ 2 + (vL L) ^ 2) / 4 = 0 := by rw [halg, h]; simp
      linarith
    · intro h
      have h0 : (1 - (uL L * (p 0 - o 0) + vL L * (p 1 - o 1))) / Np = 0 := by
        rw [← halg]; linarith
      have hnum : 1 - (uL L * (p 0 - o 0) + vL L * (p 1 - o 1)) = 0 :=
        (div_eq_zero_iff.mp h0).resolve_right hNp_ne
      linarith
