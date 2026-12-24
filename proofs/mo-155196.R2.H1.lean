import OMAReductions.R_mo_155196_R2
import Mathlib

/-!
# Vertical Trapezoidal Decomposition for Planar Line Arrangements

Proves `OMA.R_mo_155196_R2.H1`: every finite arrangement of lines in the real plane extends to a
finite arrangement whose bounded complementary components are interiors of 4-vertex convex hulls
(open trapezoids or degenerate triangles).

## Proof outline
1. Pick a direction `d = (1, t₀)` not lying in any `L.direction` for `L ∈ lines`, and work in the
   sheared coordinates `Φ p = (p 1 - t₀ * p 0, p 0) : Plane ≃L[ℝ] ℝ × ℝ` in which `Φ d = (0, 1)`.
2. Every `L ∈ lines` is the graph `y = m_L * s + c_L` of an affine function of `s = (Φ p).1`.
3. Extend `lines` by adding the vertical `d`-line `s = a` through every crossing `s`-coordinate `a`
   of distinct non-parallel pairs in `lines`.
4. Any bounded complementary component `C` of `ext` must be bracketed by lines `s = a`, `s = b`,
   `y = f_bot s`, and `y = f_top s` in `ext` (otherwise an unbounded ray or curve stays in `C`).
   Because no crossings lie in `(a, b)`, `C` equals the open trapezoid
   `{p | a < s ∧ s < b ∧ f_bot s < y ∧ y < f_top s}`, which is the interior of the convex hull of
   its four corners `Φ.symm (a, f_bot a)`, `Φ.symm (a, f_top a)`, `Φ.symm (b, f_bot b)`,
   `Φ.symm (b, f_top b)`.
-/

namespace Mo155196H1

open OMA.S_mo_155196 Set

-- Construct a point in Plane from two real coordinates
private noncomputable def mkP (x y : ℝ) : Plane :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

private lemma mkP_apply_zero (x y : ℝ) : mkP x y 0 = x := rfl
private lemma mkP_apply_one (x y : ℝ) : mkP x y 1 = y := rfl

-- Sheared coordinate system Φ t₀ p = (p 1 - t₀ * p 0, p 0)
private noncomputable def shearEquiv (t₀ : ℝ) : Plane ≃L[ℝ] ℝ × ℝ :=
  { toFun := fun p => (p 1 - t₀ * p 0, p 0)
    invFun := fun q => mkP q.2 (q.1 + t₀ * q.2)
    map_add' := fun p q => Prod.ext (by simp; ring) (by simp)
    map_smul' := fun r p => Prod.ext (by simp; ring) (by simp)
    left_inv := fun p => by
      ext i
      fin_cases i
      · rfl
      · change (p 1 - t₀ * p 0) + t₀ * p 0 = p 1; ring
    right_inv := fun ⟨s, y⟩ => by
      ext
      · change (s + t₀ * y) - t₀ * y = s; ring
      · rfl
    continuous_toFun := by
      have hc0 : Continuous (fun p : Plane => p 0) :=
        PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
      have hc1 : Continuous (fun p : Plane => p 1) :=
        PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1
      exact (hc1.sub (continuous_const.mul hc0)).prodMk hc0
    continuous_invFun := by
      have hlin : Continuous (WithLp.equiv 2 (Fin 2 → ℝ)).symm :=
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.continuous
      refine hlin.comp ?_
      rw [continuous_pi_iff]
      intro i
      fin_cases i
      · exact continuous_snd
      · exact continuous_fst.add (continuous_const.mul continuous_snd) }

private lemma finrank_plane : Module.finrank ℝ Plane = 2 := by
  simp [Plane]

-- Existence of a direction d = mkP 1 t₀ not in any L.direction for a finite set of lines
private lemma exists_nonparallel_slope {lines : Set (AffineSubspace ℝ Plane)}
    (hfin : lines.Finite) (hline : ∀ L ∈ lines, IsLine L) :
    ∃ t₀ : ℝ, ∀ L ∈ lines, mkP 1 t₀ ∉ L.direction := by
  have hbad_fin : {t : ℝ | ∃ L ∈ lines, mkP 1 t ∈ L.direction}.Finite := by
    have hunion : {t : ℝ | ∃ L ∈ lines, mkP 1 t ∈ L.direction} =
        ⋃ L ∈ lines, {t : ℝ | mkP 1 t ∈ L.direction} := by
      ext t; simp
    rw [hunion]
    refine hfin.biUnion fun L hL => ?_
    refine Set.Subsingleton.finite fun t₁ ht₁ t₂ ht₂ => ?_
    by_contra hne
    have hli : LinearIndependent ℝ ![mkP 1 t₁, mkP 1 t₂] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h0 : g 0 * 1 + g 1 * 1 = 0 := by
        have := congrArg (fun p : Plane => p 0) hg
        simpa [Fin.sum_univ_two, mkP_apply_zero] using this
      have h1 : g 0 * t₁ + g 1 * t₂ = 0 := by
        have := congrArg (fun p : Plane => p 1) hg
        simpa [Fin.sum_univ_two, mkP_apply_one] using this
      have hg1 : g 1 = 0 := by
        have : g 1 * (t₂ - t₁) = 0 := by
          calc g 1 * (t₂ - t₁) = (g 0 * t₁ + g 1 * t₂) - (g 0 * 1 + g 1 * 1) * t₁ := by ring
            _ = 0 := by rw [h0, h1]; ring
        exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr (Ne.symm hne))
      have hg0 : g 0 = 0 := by linarith
      intro i; fin_cases i <;> assumption
    have hsub : Submodule.span ℝ (Set.range ![mkP 1 t₁, mkP 1 t₂]) ≤ L.direction := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact ht₁
      · exact ht₂
    have hle := Submodule.finrank_mono hsub
    rw [finrank_span_eq_card hli, Fintype.card_fin, (hline L hL).2] at hle
    omega
  obtain ⟨t₀, ht₀⟩ := (Set.infinite_univ.sdiff hbad_fin).nonempty
  refine ⟨t₀, fun L hL hmem => ht₀.2 ⟨L, hL, hmem⟩⟩

-- A line not containing mkP 1 t₀ in its direction is a graph y = m * s + c in shearEquiv t₀ coordinates
private lemma line_as_graph {t₀ : ℝ} {L : AffineSubspace ℝ Plane} (hL : IsLine L)
    (hnot : mkP 1 t₀ ∉ L.direction) :
    ∃ m c : ℝ, ∀ p : Plane, p ∈ L ↔ (shearEquiv t₀ p).2 = m * (shearEquiv t₀ p).1 + c := by
  obtain ⟨p₀, hp₀⟩ := hL.1
  have hne_bot : L.direction ≠ ⊥ := by
    intro hbot
    have := hL.2
    rw [hbot, finrank_bot] at this
    omega
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hspan : Submodule.span ℝ {v} = L.direction := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_le, Set.singleton_subset_iff]; exact hv_mem
    · rw [finrank_span_singleton hv_ne, hL.2]
  have hv1_ne : (shearEquiv t₀ v).1 ≠ 0 := by
    intro h0
    have hv_eq : v = (v 0) • mkP 1 t₀ := by
      ext i
      fin_cases i
      · simp [mkP_apply_zero]
      · have h1 : v 1 - t₀ * v 0 = 0 := h0
        simp [mkP_apply_one]; linarith
    have hv0_ne : v 0 ≠ 0 := by
      intro hz; apply hv_ne; rw [hv_eq, hz, zero_smul]
    have hmem_d : mkP 1 t₀ ∈ L.direction := by
      have hm := L.direction.smul_mem (v 0)⁻¹ hv_mem
      have hsmul : (v 0)⁻¹ • (v 0 • mkP 1 t₀) = mkP 1 t₀ := by
        rw [smul_smul, inv_mul_cancel₀ hv0_ne, one_smul]
      rw [← hsmul]
      convert hm using 2
      exact hv_eq.symm
    exact hnot hmem_d
  let m : ℝ := (shearEquiv t₀ v).2 / (shearEquiv t₀ v).1
  let c : ℝ := (shearEquiv t₀ p₀).2 - m * (shearEquiv t₀ p₀).1
  refine ⟨m, c, fun p => ?_⟩
  have hmem_iff : p ∈ L ↔ ∃ r : ℝ, p - p₀ = r • v := by
    rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hp₀, ← hspan, Submodule.mem_span_singleton]
    simp [vsub_eq_sub, eq_comm]
  rw [hmem_iff]
  constructor
  · rintro ⟨r, hr⟩
    have hΦ := congrArg (shearEquiv t₀) hr
    rw [map_sub, map_smul] at hΦ
    have h1 : (shearEquiv t₀ p).1 - (shearEquiv t₀ p₀).1 = r * (shearEquiv t₀ v).1 := congrArg Prod.fst hΦ
    have h2 : (shearEquiv t₀ p).2 - (shearEquiv t₀ p₀).2 = r * (shearEquiv t₀ v).2 := congrArg Prod.snd hΦ
    have hm : m * (shearEquiv t₀ v).1 = (shearEquiv t₀ v).2 := div_mul_cancel₀ _ hv1_ne
    dsimp only [c]
    calc (shearEquiv t₀ p).2
        = (shearEquiv t₀ p₀).2 + r * (shearEquiv t₀ v).2 := by linarith
      _ = (shearEquiv t₀ p₀).2 + r * (m * (shearEquiv t₀ v).1) := by rw [← hm]
      _ = (shearEquiv t₀ p₀).2 + m * (r * (shearEquiv t₀ v).1) := by ring
      _ = (shearEquiv t₀ p₀).2 + m * ((shearEquiv t₀ p).1 - (shearEquiv t₀ p₀).1) := by rw [← h1]
      _ = m * (shearEquiv t₀ p).1 + ((shearEquiv t₀ p₀).2 - m * (shearEquiv t₀ p₀).1) := by ring
  · intro heq
    let r : ℝ := ((shearEquiv t₀ p).1 - (shearEquiv t₀ p₀).1) / (shearEquiv t₀ v).1
    refine ⟨r, (shearEquiv t₀).injective ?_⟩
    rw [map_sub, map_smul]
    ext
    · change (shearEquiv t₀ p).1 - (shearEquiv t₀ p₀).1 = r * (shearEquiv t₀ v).1
      exact (div_mul_cancel₀ _ hv1_ne).symm
    · change (shearEquiv t₀ p).2 - (shearEquiv t₀ p₀).2 = r * (shearEquiv t₀ v).2
      have h1 : r * (shearEquiv t₀ v).1 = (shearEquiv t₀ p).1 - (shearEquiv t₀ p₀).1 := div_mul_cancel₀ _ hv1_ne
      have hm : m * (shearEquiv t₀ v).1 = (shearEquiv t₀ v).2 := div_mul_cancel₀ _ hv1_ne
      dsimp only [c] at heq
      have hmul : (shearEquiv t₀ p).2 - (shearEquiv t₀ p₀).2 = m * ((shearEquiv t₀ p).1 - (shearEquiv t₀ p₀).1) := by
        linarith
      rw [hmul, ← h1, ← hm]
      ring

-- Vertical line in shearEquiv t₀ coordinates: {p | (shearEquiv t₀ p).1 = a}
private noncomputable def vertLine (t₀ a : ℝ) : AffineSubspace ℝ Plane :=
  AffineSubspace.mk' (mkP 0 a) (Submodule.span ℝ {mkP 1 t₀})

private lemma mem_vertLine_iff (t₀ a : ℝ) (p : Plane) :
    p ∈ vertLine t₀ a ↔ (shearEquiv t₀ p).1 = a := by
  rw [vertLine, AffineSubspace.mem_mk', Submodule.mem_span_singleton]
  simp only [vsub_eq_sub]
  constructor
  · rintro ⟨r, hr⟩
    have h0 := congrArg (fun q : Plane => q 0) hr
    have h1 := congrArg (fun q : Plane => q 1) hr
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mkP_apply_zero, mkP_apply_one] at h0 h1
    change p 1 - t₀ * p 0 = a
    have hr0 : r = p 0 := by linarith
    rw [hr0] at h1
    linarith
  · intro heq
    refine ⟨p 0, ?_⟩
    ext i
    fin_cases i
    · simp [mkP_apply_zero]
    · change p 0 * t₀ = p 1 - a
      have : p 1 - t₀ * p 0 = a := heq
      linarith

private lemma isLine_vertLine (t₀ a : ℝ) : IsLine (vertLine t₀ a) := by
  refine ⟨⟨mkP 0 a, (mem_vertLine_iff t₀ a _).mpr (by change a - t₀ * 0 = a; ring)⟩, ?_⟩
  have hd_ne : mkP 1 t₀ ≠ 0 := by
    intro h
    have := congrArg (fun q : Plane => q 0) h
    simp [mkP_apply_zero] at this
  rw [vertLine, AffineSubspace.direction_mk', finrank_span_singleton hd_ne]

-- Affine function nonnegativity at endpoints from strict positivity on (a, b)
private lemma affine_le_at_endpoints {m₁ c₁ m₂ c₂ a b : ℝ} (hab : a < b)
    (hlt : ∀ s, a < s → s < b → m₁ * s + c₁ < m₂ * s + c₂) :
    m₁ * a + c₁ ≤ m₂ * a + c₂ ∧ m₁ * b + c₁ ≤ m₂ * b + c₂ := by
  constructor
  · by_contra hgt; push Not at hgt
    let K : ℝ := |m₁ - m₂| + 1
    have hK : 0 < K := by positivity
    let δ : ℝ := min ((b - a) / 2) (((m₁ * a + c₁) - (m₂ * a + c₂)) / (2 * K))
    have hδ : 0 < δ := lt_min (by linarith) (div_pos (by linarith) (by positivity))
    have hδ1 : δ < b - a := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hδ2 : δ * K ≤ ((m₁ * a + c₁) - (m₂ * a + c₂)) / 2 := by
      have := min_le_right ((b - a) / 2) (((m₁ * a + c₁) - (m₂ * a + c₂)) / (2 * K))
      have hmul := mul_le_mul_of_nonneg_right this hK.le
      have hsimp : ((m₁ * a + c₁) - (m₂ * a + c₂)) / (2 * K) * K = ((m₁ * a + c₁) - (m₂ * a + c₂)) / 2 := by
        field_simp [hK.ne']
      linarith
    have hlt' := hlt (a + δ) (by linarith) (by linarith)
    have habs : (m₂ - m₁) * δ ≤ K * δ := by
      have : m₂ - m₁ ≤ |m₁ - m₂| := by
        rw [abs_sub_comm]; exact le_abs_self _
      nlinarith
    nlinarith
  · by_contra hgt; push Not at hgt
    let K : ℝ := |m₁ - m₂| + 1
    have hK : 0 < K := by positivity
    let δ : ℝ := min ((b - a) / 2) (((m₁ * b + c₁) - (m₂ * b + c₂)) / (2 * K))
    have hδ : 0 < δ := lt_min (by linarith) (div_pos (by linarith) (by positivity))
    have hδ1 : δ < b - a := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hδ2 : δ * K ≤ ((m₁ * b + c₁) - (m₂ * b + c₂)) / 2 := by
      have := min_le_right ((b - a) / 2) (((m₁ * b + c₁) - (m₂ * b + c₂)) / (2 * K))
      have hmul := mul_le_mul_of_nonneg_right this hK.le
      have hsimp : ((m₁ * b + c₁) - (m₂ * b + c₂)) / (2 * K) * K = ((m₁ * b + c₁) - (m₂ * b + c₂)) / 2 := by
        field_simp [hK.ne']
      linarith
    have hlt' := hlt (b - δ) (by linarith) (by linarith)
    have habs : (m₁ - m₂) * δ ≤ K * δ := by
      have : m₁ - m₂ ≤ |m₁ - m₂| := le_abs_self _
      nlinarith
    nlinarith

-- Open trapezoid equals interior of convex hull of its 4 corners
private lemma open_trapezoid_eq_interior_convexHull {t₀ a b m₁ c₁ m₂ c₂ : ℝ} (hab : a < b)
    (hlt : ∀ s, a < s → s < b → m₁ * s + c₁ < m₂ * s + c₂) :
    let Φ := shearEquiv t₀
    let v : Fin 4 → Plane := fun i =>
      match i with
      | ⟨0, _⟩ => Φ.symm (a, m₁ * a + c₁)
      | ⟨1, _⟩ => Φ.symm (a, m₂ * a + c₂)
      | ⟨2, _⟩ => Φ.symm (b, m₁ * b + c₁)
      | ⟨3, _⟩ => Φ.symm (b, m₂ * b + c₂)
    {p : Plane | a < (Φ p).1 ∧ (Φ p).1 < b ∧
        m₁ * (Φ p).1 + c₁ < (Φ p).2 ∧ (Φ p).2 < m₂ * (Φ p).1 + c₂} =
      interior (convexHull ℝ (Set.range v)) := by
  intro Φ v
  have ⟨hend_a, hend_b⟩ := affine_le_at_endpoints hab hlt
  let W : Set Plane := {p | a < (Φ p).1 ∧ (Φ p).1 < b ∧
      m₁ * (Φ p).1 + c₁ < (Φ p).2 ∧ (Φ p).2 < m₂ * (Φ p).1 + c₂}
  let T : Set Plane := {p | a ≤ (Φ p).1 ∧ (Φ p).1 ≤ b ∧
      m₁ * (Φ p).1 + c₁ ≤ (Φ p).2 ∧ (Φ p).2 ≤ m₂ * (Φ p).1 + c₂}
  -- Step 1: convexHull ℝ (Set.range v) = T
  have hconv_T : Convex ℝ T := by
    intro p₁ hp₁ p₂ hp₂ r₁ r₂ hr₁ hr₂ hrsum
    have hlin : Φ (r₁ • p₁ + r₂ • p₂) = (r₁ * (Φ p₁).1 + r₂ * (Φ p₂).1, r₁ * (Φ p₁).2 + r₂ * (Φ p₂).2) := by
      rw [map_add, map_smul, map_smul]; rfl
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hlin] <;> dsimp only
    · have h1 := mul_le_mul_of_nonneg_left hp₁.1 hr₁
      have h2 := mul_le_mul_of_nonneg_left hp₂.1 hr₂
      have h3 : (r₁ + r₂) * a = a := by rw [hrsum, one_mul]
      linarith
    · have h1 := mul_le_mul_of_nonneg_left hp₁.2.1 hr₁
      have h2 := mul_le_mul_of_nonneg_left hp₂.2.1 hr₂
      have h3 : (r₁ + r₂) * b = b := by rw [hrsum, one_mul]
      linarith
    · have h1 := mul_le_mul_of_nonneg_left hp₁.2.2.1 hr₁
      have h2 := mul_le_mul_of_nonneg_left hp₂.2.2.1 hr₂
      have h3 : (r₁ + r₂) * c₁ = c₁ := by rw [hrsum, one_mul]
      linarith
    · have h1 := mul_le_mul_of_nonneg_left hp₁.2.2.2 hr₁
      have h2 := mul_le_mul_of_nonneg_left hp₂.2.2.2 hr₂
      have h3 : (r₁ + r₂) * c₂ = c₂ := by rw [hrsum, one_mul]
      linarith
  have hhull : convexHull ℝ (Set.range v) = T := by
    apply subset_antisymm
    · refine convexHull_min ?_ hconv_T
      rintro _ ⟨i, rfl⟩
      fin_cases i <;> simp only [T, v, Set.mem_ofPred_eq, ContinuousLinearEquiv.apply_symm_apply]
      · exact ⟨le_rfl, hab.le, le_rfl, hend_a⟩
      · exact ⟨le_rfl, hab.le, hend_a, le_rfl⟩
      · exact ⟨hab.le, le_rfl, le_rfl, hend_b⟩
      · exact ⟨hab.le, le_rfl, hend_b, le_rfl⟩
    · intro p hp
      obtain ⟨hpa, hpb, hp1, hp2⟩ := hp
      let s : ℝ := (Φ p).1
      let y : ℝ := (Φ p).2
      let lam : ℝ := (s - a) / (b - a)
      have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (by linarith)
      have hlam1 : lam ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have h1mlam : 0 ≤ 1 - lam := by linarith
      have hv0 : v 0 ∈ convexHull ℝ (Set.range v) := subset_convexHull ℝ _ ⟨0, rfl⟩
      have hv1 : v 1 ∈ convexHull ℝ (Set.range v) := subset_convexHull ℝ _ ⟨1, rfl⟩
      have hv2 : v 2 ∈ convexHull ℝ (Set.range v) := subset_convexHull ℝ _ ⟨2, rfl⟩
      have hv3 : v 3 ∈ convexHull ℝ (Set.range v) := subset_convexHull ℝ _ ⟨3, rfl⟩
      have hbot_mem : Φ.symm (s, m₁ * s + c₁) ∈ convexHull ℝ (Set.range v) := by
        have heq : Φ.symm (s, m₁ * s + c₁) = (1 - lam) • v 0 + lam • v 2 := by
          apply Φ.injective
          rw [map_add, map_smul, map_smul]
          simp only [v, ContinuousLinearEquiv.apply_symm_apply]
          ext
          · change s = (1 - lam) * a + lam * b
            dsimp only [lam]; field_simp [(sub_ne_zero.mpr hab.ne')]; ring
          · change m₁ * s + c₁ = (1 - lam) * (m₁ * a + c₁) + lam * (m₁ * b + c₁)
            dsimp only [lam]; field_simp [(sub_ne_zero.mpr hab.ne')]; ring
        rw [heq]
        exact (convex_convexHull ℝ _) hv0 hv2 h1mlam hlam0 (by ring)
      have htop_mem : Φ.symm (s, m₂ * s + c₂) ∈ convexHull ℝ (Set.range v) := by
        have heq : Φ.symm (s, m₂ * s + c₂) = (1 - lam) • v 1 + lam • v 3 := by
          apply Φ.injective
          rw [map_add, map_smul, map_smul]
          simp only [v, ContinuousLinearEquiv.apply_symm_apply]
          ext
          · change s = (1 - lam) * a + lam * b
            dsimp only [lam]; field_simp [(sub_ne_zero.mpr hab.ne')]; ring
          · change m₂ * s + c₂ = (1 - lam) * (m₂ * a + c₂) + lam * (m₂ * b + c₂)
            dsimp only [lam]; field_simp [(sub_ne_zero.mpr hab.ne')]; ring
        rw [heq]
        exact (convex_convexHull ℝ _) hv1 hv3 h1mlam hlam0 (by ring)
      by_cases heq_bt : m₁ * s + c₁ = m₂ * s + c₂
      · have hy_eq : y = m₁ * s + c₁ := by linarith
        have hp_eq : p = Φ.symm (s, m₁ * s + c₁) := by
          apply Φ.injective; rw [ContinuousLinearEquiv.apply_symm_apply]; exact Prod.ext rfl hy_eq
        rwa [hp_eq]
      · have hlt_bt : m₁ * s + c₁ < m₂ * s + c₂ := lt_of_le_of_ne (by linarith) heq_bt
        let mu : ℝ := (y - (m₁ * s + c₁)) / ((m₂ * s + c₂) - (m₁ * s + c₁))
        have hmu0 : 0 ≤ mu := div_nonneg (by linarith) (by linarith)
        have hmu1 : mu ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        have hp_eq : p = (1 - mu) • Φ.symm (s, m₁ * s + c₁) + mu • Φ.symm (s, m₂ * s + c₂) := by
          apply Φ.injective
          rw [map_add, map_smul, map_smul, ContinuousLinearEquiv.apply_symm_apply,
            ContinuousLinearEquiv.apply_symm_apply]
          ext
          · change s = (1 - mu) * s + mu * s; ring
          · change y = (1 - mu) * (m₁ * s + c₁) + mu * (m₂ * s + c₂)
            have hmu_eq : mu * ((m₂ * s + c₂) - (m₁ * s + c₁)) = y - (m₁ * s + c₁) :=
              div_mul_cancel₀ _ (sub_ne_zero.mpr hlt_bt.ne')
            have hrew : (1 - mu) * (m₁ * s + c₁) + mu * (m₂ * s + c₂) =
                (m₁ * s + c₁) + mu * ((m₂ * s + c₂) - (m₁ * s + c₁)) := by ring
            rw [hrew, hmu_eq]; ring
        rw [hp_eq]
        exact (convex_convexHull ℝ _) hbot_mem htop_mem (by linarith) hmu0 (by ring)
  -- Step 2: interior T = W
  rw [hhull]
  have hW_open : IsOpen W := by
    have h1 : IsOpen {p : Plane | a < (Φ p).1} :=
      isOpen_lt continuous_const (continuous_fst.comp Φ.continuous)
    have h2 : IsOpen {p : Plane | (Φ p).1 < b} :=
      isOpen_lt (continuous_fst.comp Φ.continuous) continuous_const
    have h3 : IsOpen {p : Plane | m₁ * (Φ p).1 + c₁ < (Φ p).2} :=
      isOpen_lt ((continuous_const.mul (continuous_fst.comp Φ.continuous)).add continuous_const)
        (continuous_snd.comp Φ.continuous)
    have h4 : IsOpen {p : Plane | (Φ p).2 < m₂ * (Φ p).1 + c₂} :=
      isOpen_lt (continuous_snd.comp Φ.continuous)
        ((continuous_const.mul (continuous_fst.comp Φ.continuous)).add continuous_const)
    exact h1.inter (h2.inter (h3.inter h4))
  have hW_sub : W ⊆ T := fun p hp => ⟨hp.1.le, hp.2.1.le, hp.2.2.1.le, hp.2.2.2.le⟩
  apply subset_antisymm (interior_maximal hW_sub hW_open)
  intro p hp
  have hpT : p ∈ T := interior_subset hp
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  have hstep : ∀ w : Plane, ∃ ε : ℝ, 0 < ε ∧ p + ε • w ∈ T := by
    intro w
    by_cases hw : w = 0
    · exact ⟨1, one_pos, by simpa [hw] using hpT⟩
    · refine ⟨r / (2 * ‖w‖), div_pos hr (by positivity), interior_subset (hball ?_)⟩
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
      have : r / (2 * ‖w‖) * ‖w‖ = r / 2 := by field_simp [hwn.ne']
      linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- a < (Φ p).1
    obtain ⟨ε, hε, hmem⟩ := hstep (Φ.symm (-1, 0))
    have h1 := hmem.1
    rw [map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply] at h1
    change a ≤ (Φ p).1 + ε * (-1) at h1
    linarith
  · -- (Φ p).1 < b
    obtain ⟨ε, hε, hmem⟩ := hstep (Φ.symm (1, 0))
    have h1 := hmem.2.1
    rw [map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply] at h1
    change (Φ p).1 + ε * 1 ≤ b at h1
    linarith
  · -- m₁ * (Φ p).1 + c₁ < (Φ p).2
    obtain ⟨ε, hε, hmem⟩ := hstep (Φ.symm (0, -1))
    have h1 := hmem.2.2.1
    rw [map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply] at h1
    change m₁ * ((Φ p).1 + ε * 0) + c₁ ≤ (Φ p).2 + ε * (-1) at h1
    linarith
  · -- (Φ p).2 < m₂ * (Φ p).1 + c₂
    obtain ⟨ε, hε, hmem⟩ := hstep (Φ.symm (0, 1))
    have h1 := hmem.2.2.2
    rw [map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply] at h1
    change (Φ p).2 + ε * 1 ≤ m₂ * ((Φ p).1 + ε * 0) + c₂ at h1
    linarith

-- Helper: a connected subset of (Complement ext) containing x stays on the same side of any linear inequality
private lemma connected_same_side {U C : Set Plane} {g : Plane → ℝ} {x : Plane}
    (hg_cont : Continuous g) (hC_sub : C ⊆ U) (hC_conn : IsConnected C) (hxC : x ∈ C)
    (hne0 : ∀ p ∈ U, g p ≠ 0) (hx_pos : 0 < g x) :
    ∀ p ∈ C, 0 < g p := by
  have himg : IsConnected (g '' C) := hC_conn.image g hg_cont.continuousOn
  have hpre : IsPreconnected (g '' C) := himg.isPreconnected
  intro p hp
  by_contra hle; push Not at hle
  have hlt : g p < 0 := lt_of_le_of_ne hle (hne0 p (hC_sub hp))
  have h0_mem : (0 : ℝ) ∈ g '' C :=
    hpre.Icc_subset ⟨p, hp, rfl⟩ ⟨x, hxC, rfl⟩ ⟨hlt.le, hx_pos.le⟩
  rcases h0_mem with ⟨q, hqC, hq0⟩
  exact hne0 q (hC_sub hqC) hq0

-- Unboundedness helper: if an affine ray t ↦ Φ.symm (s_fn t, y_fn t) lies in C for all t ≥ 0
-- and either |s_fn t| → ∞ or |y_fn t| → ∞, then C is not bounded!
private lemma not_bounded_of_ray {C : Set Plane} {p₀ w : Plane} (hw : w ≠ 0)
    (hray : ∀ t : ℝ, 0 ≤ t → p₀ + t • w ∈ C) :
    ¬ Bornology.IsBounded C := by
  intro hb
  obtain ⟨R, hR⟩ := hb.subset_closedBall p₀
  let t : ℝ := (max R 0 + 1) / ‖w‖
  have ht0 : 0 ≤ t := div_nonneg (by positivity) (norm_nonneg w)
  have hmem := hR (hray t ht0)
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0] at hmem
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hsimp : t * ‖w‖ = max R 0 + 1 := div_mul_cancel₀ _ hwn.ne'
  have hleR : R ≤ max R 0 := le_max_left R 0
  linarith

end Mo155196H1

/-- Every finite planar line arrangement extends to one whose bounded complementary cells are
interiors of 4-vertex convex hulls (vertical trapezoidal decomposition). -/
theorem OMA.solution : OMA.R_mo_155196_R2.H1 := by
  open OMA.S_mo_155196 Mo155196H1 in
  intro lines hfin hline
  obtain ⟨t₀, ht₀⟩ := exists_nonparallel_slope hfin hline
  let Φ := shearEquiv t₀
  let S : Finset (AffineSubspace ℝ Plane) := hfin.toFinset
  have hmemS : ∀ L, L ∈ S ↔ L ∈ lines := fun L => hfin.mem_toFinset
  -- Extract affine parameters (m L, c L) for each L ∈ lines via choice
  have hex_mc : ∀ L : AffineSubspace ℝ Plane,
      ∃ mc : ℝ × ℝ, L ∈ lines → ∀ p : Plane, p ∈ L ↔ (Φ p).2 = mc.1 * (Φ p).1 + mc.2 := by
    intro L
    by_cases hL : L ∈ lines
    · obtain ⟨m, c, hmc⟩ := line_as_graph (hline L hL) (ht₀ L hL)
      exact ⟨(m, c), fun _ => hmc⟩
    · exact ⟨(0, 0), fun h => (hL h).elim⟩
  choose mc hmc using hex_mc
  let m : AffineSubspace ℝ Plane → ℝ := fun L => (mc L).1
  let c : AffineSubspace ℝ Plane → ℝ := fun L => (mc L).2
  let f : AffineSubspace ℝ Plane → ℝ → ℝ := fun L s => m L * s + c L
  have hf_iff : ∀ L ∈ S, ∀ p : Plane, p ∈ L ↔ (Φ p).2 = f L (Φ p).1 := fun L hL =>
    hmc L ((hmemS L).mp hL)
  -- Finite set of crossing s-coordinates of all non-parallel pairs in S
  let Xv : Finset ℝ := (S ×ˢ S).biUnion fun p =>
    if m p.1 ≠ m p.2 then {(c p.2 - c p.1) / (m p.1 - m p.2)} else ∅
  have hcross_mem : ∀ L₁ ∈ S, ∀ L₂ ∈ S, ∀ s : ℝ,
      f L₁ s = f L₂ s → f L₁ ≠ f L₂ → s ∈ Xv := by
    intro L₁ h1 L₂ h2 s heq hne
    have hm_ne : m L₁ ≠ m L₂ := by
      intro hm_eq
      apply hne
      ext s'
      have hc_eq : c L₁ = c L₂ := by
        dsimp only [f] at heq; rw [hm_eq] at heq; linarith
      simp [f, hm_eq, hc_eq]
    refine Finset.mem_biUnion.mpr ⟨(L₁, L₂), Finset.mem_product.mpr ⟨h1, h2⟩, ?_⟩
    rw [if_pos hm_ne, Finset.mem_singleton]
    have hsub : (m L₁ - m L₂) * s = c L₂ - c L₁ := by dsimp only [f] at heq; linarith
    exact (eq_div_iff (sub_ne_zero.mpr hm_ne)).mpr (by linarith)
  -- Extended line arrangement: lines ∪ vertical lines through every crossing in Xv
  let ext : Set (AffineSubspace ℝ Plane) := lines ∪ (vertLine t₀ '' (Xv : Set ℝ))
  refine ⟨ext, hfin.union (Xv.finite_toSet.image _), Set.subset_union_left, ?_, ?_⟩
  · intro L hL
    rcases hL with h1 | ⟨a, _, rfl⟩
    · exact hline L h1
    · exact isLine_vertLine t₀ a
  · -- Analyze a bounded connected component C of Complement ext containing x
    intro x hx hb
    let C : Set Plane := connectedComponentIn (OMA.S_mo_155196.Complement ext) x
    have hxC : x ∈ C := mem_connectedComponentIn hx
    have hC_sub : C ⊆ OMA.S_mo_155196.Complement ext := connectedComponentIn_subset (OMA.S_mo_155196.Complement ext) x
    have hC_conn : IsConnected C := isConnected_connectedComponentIn_iff.mpr hx
    let s₀ : ℝ := (Φ x).1
    let y₀ : ℝ := (Φ x).2
    have hnot_vert : ∀ a ∈ Xv, ∀ p ∈ OMA.S_mo_155196.Complement ext, (Φ p).1 ≠ a := by
      intro a ha p hp hEq
      apply hp
      exact Set.mem_iUnion₂.mpr ⟨vertLine t₀ a, Or.inr ⟨a, ha, rfl⟩, (mem_vertLine_iff t₀ a p).mpr hEq⟩
    have hnot_line : ∀ L ∈ S, ∀ p ∈ OMA.S_mo_155196.Complement ext, (Φ p).2 ≠ f L (Φ p).1 := by
      intro L hL p hp hEq
      apply hp
      exact Set.mem_iUnion₂.mpr ⟨L, Or.inl ((hmemS L).mp hL), (hf_iff L hL p).mpr hEq⟩
    -- Vertical rays prove B_below and B_above are nonempty!
    let B_below : Finset (AffineSubspace ℝ Plane) := S.filter fun L => f L s₀ < y₀
    let B_above : Finset (AffineSubspace ℝ Plane) := S.filter fun L => y₀ < f L s₀
    have hB_below_ne : B_below.Nonempty := by
      by_contra hEmpty
      rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
      have hray : ∀ t : ℝ, 0 ≤ t → x + t • Φ.symm (0, -1) ∈ C := by
        let ray : Set Plane := (fun t : ℝ => x + t • Φ.symm (0, -1)) '' Set.Ici (0 : ℝ)
        have hray_sub : ray ⊆ OMA.S_mo_155196.Complement ext := by
          rintro _ ⟨t, ht, rfl⟩ hmem
          rcases Set.mem_iUnion₂.mp hmem with ⟨L, hL, hpL⟩
          have hΦt : Φ (x + t • Φ.symm (0, -1)) = (s₀, y₀ - t) := by
            rw [map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply]
            ext
            · change s₀ + t * 0 = s₀; ring
            · change y₀ + t * (-1) = y₀ - t; ring
          rcases hL with hL1 | ⟨a, ha, rfl⟩
          · have hLS : L ∈ S := (hmemS L).mpr hL1
            have hEq := (hf_iff L hLS _).mp hpL
            rw [hΦt] at hEq
            have hnot_lt : ¬ f L s₀ < y₀ := fun hlt => by
              have : L ∈ B_below := Finset.mem_filter.mpr ⟨hLS, hlt⟩
              rw [hEmpty] at this; exact Finset.notMem_empty L this
            have hne0 : y₀ ≠ f L s₀ := hnot_line L hLS x hx
            have hgt0 : y₀ < f L s₀ := lt_of_le_of_ne (le_of_not_gt hnot_lt) hne0
            have ht0 : 0 ≤ t := ht
            dsimp only at hEq; linarith
          · have hEq := (mem_vertLine_iff t₀ a _).mp hpL
            rw [hΦt] at hEq
            exact hnot_vert a ha x hx hEq
        have hray_conn : IsConnected ray :=
          isConnected_Ici.image _ (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
        have hray_subC : ray ⊆ C := hray_conn.isPreconnected.subset_connectedComponentIn
          ⟨0, Set.mem_Ici.mpr le_rfl, by simp⟩ hray_sub
        exact fun t ht => hray_subC ⟨t, ht, rfl⟩
      have hw_ne : Φ.symm (0, -1) ≠ 0 := fun h => by
        have := congrArg (fun p => (Φ p).2) h
        simp [Φ] at this
      exact not_bounded_of_ray hw_ne hray hb
    have hB_above_ne : B_above.Nonempty := by
      by_contra hEmpty
      rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
      have hray : ∀ t : ℝ, 0 ≤ t → x + t • Φ.symm (0, 1) ∈ C := by
        let ray : Set Plane := (fun t : ℝ => x + t • Φ.symm (0, 1)) '' Set.Ici (0 : ℝ)
        have hray_sub : ray ⊆ OMA.S_mo_155196.Complement ext := by
          rintro _ ⟨t, ht, rfl⟩ hmem
          rcases Set.mem_iUnion₂.mp hmem with ⟨L, hL, hpL⟩
          have hΦt : Φ (x + t • Φ.symm (0, 1)) = (s₀, y₀ + t) := by
            rw [map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply]
            ext
            · change s₀ + t * 0 = s₀; ring
            · change y₀ + t * 1 = y₀ + t; ring
          rcases hL with hL1 | ⟨a, ha, rfl⟩
          · have hLS : L ∈ S := (hmemS L).mpr hL1
            have hEq := (hf_iff L hLS _).mp hpL
            rw [hΦt] at hEq
            have hnot_gt : ¬ y₀ < f L s₀ := fun hgt => by
              have : L ∈ B_above := Finset.mem_filter.mpr ⟨hLS, hgt⟩
              rw [hEmpty] at this; exact Finset.notMem_empty L this
            have hne0 : y₀ ≠ f L s₀ := hnot_line L hLS x hx
            have hlt0 : f L s₀ < y₀ := lt_of_le_of_ne (le_of_not_gt hnot_gt) hne0.symm
            have ht0 : 0 ≤ t := ht
            dsimp only at hEq; linarith
          · have hEq := (mem_vertLine_iff t₀ a _).mp hpL
            rw [hΦt] at hEq
            exact hnot_vert a ha x hx hEq
        have hray_conn : IsConnected ray :=
          isConnected_Ici.image _ (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
        have hray_subC : ray ⊆ C := hray_conn.isPreconnected.subset_connectedComponentIn
          ⟨0, Set.mem_Ici.mpr le_rfl, by simp⟩ hray_sub
        exact fun t ht => hray_subC ⟨t, ht, rfl⟩
      have hw_ne : Φ.symm (0, 1) ≠ 0 := fun h => by
        have := congrArg (fun p => (Φ p).2) h
        simp [Φ] at this
      exact not_bounded_of_ray hw_ne hray hb
    obtain ⟨L_bot, hLb_mem, hLb_max⟩ := Finset.exists_max_image B_below (fun L => f L s₀) hB_below_ne
    obtain ⟨L_top, hLt_mem, hLt_min⟩ := Finset.exists_min_image B_above (fun L => f L s₀) hB_above_ne
    have hLb_S : L_bot ∈ S := (Finset.mem_filter.mp hLb_mem).1
    have hLt_S : L_top ∈ S := (Finset.mem_filter.mp hLt_mem).1
    have hLb_lt : f L_bot s₀ < y₀ := (Finset.mem_filter.mp hLb_mem).2
    have hLt_gt : y₀ < f L_top s₀ := (Finset.mem_filter.mp hLt_mem).2
    -- Define the open s-interval I around s₀ avoiding Xv
    let A_left : Finset ℝ := Xv.filter (· < s₀)
    let A_right : Finset ℝ := Xv.filter (s₀ < ·)
    let I : Set ℝ := {s : ℝ | (∀ a ∈ A_left, a < s) ∧ (∀ b ∈ A_right, s < b)}
    have hs₀_I : s₀ ∈ I := ⟨fun _ ha => (Finset.mem_filter.mp ha).2, fun _ hb => (Finset.mem_filter.mp hb).2⟩
    have hI_no_Xv : ∀ s ∈ I, s ∉ Xv := by
      intro s hs hsXv
      have hne : s₀ ≠ s := hnot_vert s hsXv x hx
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact lt_irrefl s (hs.2 s (Finset.mem_filter.mpr ⟨hsXv, hlt⟩))
      · exact lt_irrefl s (hs.1 s (Finset.mem_filter.mpr ⟨hsXv, hgt⟩))
    have hI_conv : Convex ℝ I := by
      intro s₁ h1 s₂ h2 r₁ r₂ hr₁ hr₂ hrsum
      refine ⟨fun a ha => ?_, fun b hb => ?_⟩
      · have hs1 := h1.1 a ha; have hs2 := h2.1 a ha
        rcases eq_or_lt_of_le hr₁ with rfl | hr₁'
        · have : r₂ = 1 := by linarith
          subst this; simpa using hs2
        · have hm1 := mul_lt_mul_of_pos_left hs1 hr₁'
          have hm2 := mul_le_mul_of_nonneg_left hs2.le hr₂
          have h3 : (r₁ + r₂) * a = a := by rw [hrsum, one_mul]
          simp only [smul_eq_mul]; linarith
      · have hs1 := h1.2 b hb; have hs2 := h2.2 b hb
        rcases eq_or_lt_of_le hr₁ with rfl | hr₁'
        · have : r₂ = 1 := by linarith
          subst this; simpa using hs2
        · have hm1 := mul_lt_mul_of_pos_left hs1 hr₁'
          have hm2 := mul_le_mul_of_nonneg_left hs2.le hr₂
          have h3 : (r₁ + r₂) * b = b := by rw [hrsum, one_mul]
          simp only [smul_eq_mul]; linarith
    -- On I, strict ordering at s₀ persists for every pair of lines in S!
    have horder_I : ∀ L₁ ∈ S, ∀ L₂ ∈ S, f L₁ s₀ < f L₂ s₀ → ∀ s ∈ I, f L₁ s < f L₂ s := by
      intro L₁ h1 L₂ h2 hlt0 s hs
      have hne_f : f L₁ ≠ f L₂ := fun h => ne_of_lt hlt0 (congrFun h s₀)
      by_contra hge; push Not at hge
      have hconn : IsConnected I := ⟨⟨s₀, hs₀_I⟩, hI_conv.isPreconnected⟩
      have hcont : Continuous (fun u : ℝ => f L₂ u - f L₁ u) := by
        dsimp only [f]; fun_prop
      have h0_mem : (0 : ℝ) ∈ (fun u : ℝ => f L₂ u - f L₁ u) '' I :=
        (hconn.image _ hcont.continuousOn).isPreconnected.Icc_subset
          ⟨s, hs, rfl⟩ ⟨s₀, hs₀_I, rfl⟩ ⟨by linarith, by linarith⟩
      rcases h0_mem with ⟨u, huI, hu0⟩
      exact hI_no_Xv u huI (hcross_mem L₁ h1 L₂ h2 u (by linarith) hne_f)
    have horder_le_I : ∀ L₁ ∈ S, ∀ L₂ ∈ S, f L₁ s₀ ≤ f L₂ s₀ → ∀ s ∈ I, f L₁ s ≤ f L₂ s := by
      intro L₁ h1 L₂ h2 hle0 s hs
      rcases lt_or_eq_of_le hle0 with hlt0 | heq0
      · exact (horder_I L₁ h1 L₂ h2 hlt0 s hs).le
      · by_cases hne_f : f L₁ = f L₂
        · rw [hne_f]
        · exact (hI_no_Xv s₀ hs₀_I (hcross_mem L₁ h1 L₂ h2 s₀ heq0 hne_f)).elim
    -- Define the open strip-trapezoid W and prove C = W!
    let W : Set Plane := {p : Plane | (Φ p).1 ∈ I ∧ f L_bot (Φ p).1 < (Φ p).2 ∧ (Φ p).2 < f L_top (Φ p).1}
    have hxW : x ∈ W := ⟨hs₀_I, hLb_lt, hLt_gt⟩
    have hW_sub : W ⊆ OMA.S_mo_155196.Complement ext := by
      intro p hp hmem
      rcases Set.mem_iUnion₂.mp hmem with ⟨L, hL, hpL⟩
      rcases hL with hL1 | ⟨a, ha, rfl⟩
      · have hLS : L ∈ S := (hmemS L).mpr hL1
        have hEq := (hf_iff L hLS p).mp hpL
        have hne0 : y₀ ≠ f L s₀ := hnot_line L hLS x hx
        rcases lt_or_gt_of_ne hne0 with hgt | hlt
        · have hle : f L_top s₀ ≤ f L s₀ := hLt_min L (Finset.mem_filter.mpr ⟨hLS, hgt⟩)
          have hle_p := horder_le_I L_top hLt_S L hLS hle (Φ p).1 hp.1
          linarith [hp.2.2]
        · have hle : f L s₀ ≤ f L_bot s₀ := hLb_max L (Finset.mem_filter.mpr ⟨hLS, hlt⟩)
          have hle_p := horder_le_I L hLS L_bot hLb_S hle (Φ p).1 hp.1
          linarith [hp.2.1]
      · exact hI_no_Xv (Φ p).1 hp.1 ((mem_vertLine_iff t₀ a p).mp hpL ▸ ha)
    have hW_conv : Convex ℝ W := by
      intro p₁ h1 p₂ h2 r₁ r₂ hr₁ hr₂ hrsum
      have hlin : Φ (r₁ • p₁ + r₂ • p₂) = (r₁ * (Φ p₁).1 + r₂ * (Φ p₂).1, r₁ * (Φ p₁).2 + r₂ * (Φ p₂).2) := by
        rw [map_add, map_smul, map_smul]; rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [hlin]; exact hI_conv h1.1 h2.1 hr₁ hr₂ hrsum
      · rw [hlin]; dsimp only [f] at h1 h2 ⊢
        rcases eq_or_lt_of_le hr₁ with rfl | hr₁'
        · have : r₂ = 1 := by linarith
          subst this; simpa using h2.2.1
        · have hm1 := mul_lt_mul_of_pos_left h1.2.1 hr₁'
          have hm2 := mul_le_mul_of_nonneg_left h2.2.1.le hr₂
          have h3 : (r₁ + r₂) * c L_bot = c L_bot := by rw [hrsum, one_mul]
          linarith
      · rw [hlin]; dsimp only [f] at h1 h2 ⊢
        rcases eq_or_lt_of_le hr₁ with rfl | hr₁'
        · have : r₂ = 1 := by linarith
          subst this; simpa using h2.2.2
        · have hm1 := mul_lt_mul_of_pos_left h1.2.2 hr₁'
          have hm2 := mul_le_mul_of_nonneg_left h2.2.2.le hr₂
          have h3 : (r₁ + r₂) * c L_top = c L_top := by rw [hrsum, one_mul]
          linarith
    have hC_eq_W : C = W := by
      apply subset_antisymm
      · intro p hp
        refine ⟨⟨fun a ha => ?_, fun b hb => ?_⟩, ?_, ?_⟩
        · have hlt := connected_same_side (g := fun q : Plane => (Φ q).1 - a)
            (by fun_prop) hC_sub hC_conn hxC
            (fun q hq h0 => hnot_vert a (Finset.mem_filter.mp ha).1 q hq (by linarith))
            (by linarith [(Finset.mem_filter.mp ha).2]) p hp
          linarith
        · have hlt := connected_same_side (g := fun q : Plane => b - (Φ q).1)
            (by fun_prop) hC_sub hC_conn hxC
            (fun q hq h0 => hnot_vert b (Finset.mem_filter.mp hb).1 q hq (by linarith))
            (by linarith [(Finset.mem_filter.mp hb).2]) p hp
          linarith
        · have hlt := connected_same_side (g := fun q : Plane => (Φ q).2 - f L_bot (Φ q).1)
            (by dsimp only [f]; fun_prop) hC_sub hC_conn hxC
            (fun q hq h0 => hnot_line L_bot hLb_S q hq (by linarith))
            (by linarith) p hp
          linarith
        · have hlt := connected_same_side (g := fun q : Plane => f L_top (Φ q).1 - (Φ q).2)
            (by dsimp only [f]; fun_prop) hC_sub hC_conn hxC
            (fun q hq h0 => hnot_line L_top hLt_S q hq (by linarith))
            (by linarith) p hp
          linarith
      · exact hW_conv.isPreconnected.subset_connectedComponentIn hxW hW_sub
    -- Since C = W is bounded, BOTH A_left and A_right must be nonempty!
    have hAl_ne : A_left.Nonempty := by
      by_contra hEmpty
      rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
      let p_mid : Plane := Φ.symm (s₀, (f L_bot s₀ + f L_top s₀) / 2)
      let w_dir : Plane := Φ.symm (-1, -(m L_bot + m L_top) / 2)
      have hw_ne : w_dir ≠ 0 := fun h => by
        have := congrArg (fun q => (Φ q).1) h
        simp [w_dir, Φ] at this
      have hray : ∀ t : ℝ, 0 ≤ t → p_mid + t • w_dir ∈ C := by
        intro t ht
        rw [hC_eq_W]
        have hΦt : Φ (p_mid + t • w_dir) = (s₀ - t, (f L_bot (s₀ - t) + f L_top (s₀ - t)) / 2) := by
          rw [map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
          ext
          · change s₀ + t * (-1) = s₀ - t; ring
          · change (f L_bot s₀ + f L_top s₀) / 2 + t * (-(m L_bot + m L_top) / 2) =
              (f L_bot (s₀ - t) + f L_top (s₀ - t)) / 2
            dsimp only [f]; ring
        have hsI : s₀ - t ∈ I := by
          refine ⟨fun a ha => ?_, fun b hb => ?_⟩
          · rw [hEmpty] at ha; exact (Finset.notMem_empty a ha).elim
          · linarith [(Finset.mem_filter.mp hb).2]
        have hlt_t : f L_bot (s₀ - t) < f L_top (s₀ - t) :=
          horder_I L_bot hLb_S L_top hLt_S (lt_trans hLb_lt hLt_gt) (s₀ - t) hsI
        refine ⟨by rw [hΦt]; exact hsI, ?_, ?_⟩ <;> rw [hΦt] <;> dsimp only <;> linarith
      exact not_bounded_of_ray hw_ne hray hb
    have hAr_ne : A_right.Nonempty := by
      by_contra hEmpty
      rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
      let p_mid : Plane := Φ.symm (s₀, (f L_bot s₀ + f L_top s₀) / 2)
      let w_dir : Plane := Φ.symm (1, (m L_bot + m L_top) / 2)
      have hw_ne : w_dir ≠ 0 := fun h => by
        have := congrArg (fun q => (Φ q).1) h
        simp [w_dir, Φ] at this
      have hray : ∀ t : ℝ, 0 ≤ t → p_mid + t • w_dir ∈ C := by
        intro t ht
        rw [hC_eq_W]
        have hΦt : Φ (p_mid + t • w_dir) = (s₀ + t, (f L_bot (s₀ + t) + f L_top (s₀ + t)) / 2) := by
          rw [map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
          ext
          · change s₀ + t * 1 = s₀ + t; ring
          · change (f L_bot s₀ + f L_top s₀) / 2 + t * ((m L_bot + m L_top) / 2) =
              (f L_bot (s₀ + t) + f L_top (s₀ + t)) / 2
            dsimp only [f]; ring
        have hsI : s₀ + t ∈ I := by
          refine ⟨fun a ha => ?_, fun b hb => ?_⟩
          · linarith [(Finset.mem_filter.mp ha).2]
          · rw [hEmpty] at hb; exact (Finset.notMem_empty b hb).elim
        have hlt_t : f L_bot (s₀ + t) < f L_top (s₀ + t) :=
          horder_I L_bot hLb_S L_top hLt_S (lt_trans hLb_lt hLt_gt) (s₀ + t) hsI
        refine ⟨by rw [hΦt]; exact hsI, ?_, ?_⟩ <;> rw [hΦt] <;> dsimp only <;> linarith
      exact not_bounded_of_ray hw_ne hray hb
    let a : ℝ := A_left.max' hAl_ne
    let b : ℝ := A_right.min' hAr_ne
    have ha_lt : a < s₀ := (Finset.mem_filter.mp (A_left.max'_mem hAl_ne)).2
    have hb_gt : s₀ < b := (Finset.mem_filter.mp (A_right.min'_mem hAr_ne)).2
    have hab : a < b := lt_trans ha_lt hb_gt
    have hI_eq : ∀ s : ℝ, s ∈ I ↔ a < s ∧ s < b := by
      intro s
      constructor
      · intro hs
        exact ⟨hs.1 a (A_left.max'_mem hAl_ne), hs.2 b (A_right.min'_mem hAr_ne)⟩
      · rintro ⟨has, hsb⟩
        exact ⟨fun a' ha' => lt_of_le_of_lt (A_left.le_max' a' ha') has,
          fun b' hb' => lt_of_lt_of_le hsb (A_right.min'_le b' hb')⟩
    have hW_eq_trap : W = {p : Plane | a < (Φ p).1 ∧ (Φ p).1 < b ∧
        m L_bot * (Φ p).1 + c L_bot < (Φ p).2 ∧ (Φ p).2 < m L_top * (Φ p).1 + c L_top} := by
      ext p
      simp only [W, Set.mem_ofPred_eq, hI_eq, f, and_assoc]
    have hlt_ab : ∀ s, a < s → s < b → m L_bot * s + c L_bot < m L_top * s + c L_top :=
      fun s has hsb => horder_I L_bot hLb_S L_top hLt_S (lt_trans hLb_lt hLt_gt) s ((hI_eq s).mpr ⟨has, hsb⟩)
    refine ⟨fun i =>
      match i with
      | ⟨0, _⟩ => Φ.symm (a, m L_bot * a + c L_bot)
      | ⟨1, _⟩ => Φ.symm (a, m L_top * a + c L_top)
      | ⟨2, _⟩ => Φ.symm (b, m L_bot * b + c L_bot)
      | ⟨3, _⟩ => Φ.symm (b, m L_top * b + c L_top), ?_⟩
    change C = _
    rw [hC_eq_W, hW_eq_trap]
    exact open_trapezoid_eq_interior_convexHull hab hlt_ab
