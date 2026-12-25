import OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Problem: Erdős Problem 99 (Step R3.H3.R1.H2.R2.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1)
-- Credit: @Stratkoss

/-! # Path of near contacts from every rim vertex (`H1` of the path reduction on `L2coreFullSmooth`)

Idea: unreviewed preprint «What obstructs a contraction at a fixed size?»,
github.com/Bruhder101/erdos-99-partial-results, `papers/fixed-n.tex`, Theorem 1.1.
If every directed path from the rim vertex `p` is dearer than `‖w‖`, moving `p` by `s' > ‖w‖` along the bisector
and every interior site by `max 0 (s' - (1-η)·cost)` is a pop with `S = {p}`. -/

open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal

namespace TCesta


lemma nsq (z : ℝ²) : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

lemma inr (a b : ℝ²) : ⟪a, b⟫_ℝ = a 0 * b 0 + a 1 * b 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two]
  ring

lemma dsq (a b : ℝ²) : dist a b ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
  rw [dist_eq_norm, nsq]; simp

lemma sub0 (a b : ℝ²) : (a - b) 0 = a 0 - b 0 := by simp
lemma sub1 (a b : ℝ²) : (a - b) 1 = a 1 - b 1 := by simp
lemma add0 (a b : ℝ²) : (a + b) 0 = a 0 + b 0 := by simp
lemma add1 (a b : ℝ²) : (a + b) 1 = a 1 + b 1 := by simp
lemma smul0 (t : ℝ) (a : ℝ²) : (t • a) 0 = t * a 0 := by simp
lemma smul1 (t : ℝ) (a : ℝ²) : (t • a) 1 = t * a 1 := by simp

/-- `s²‖Δ - a w‖² = (⟪Δ,w⟫ - a s²)² + (Δ × w)²`. -/
lemma key_id (Δ w : ℝ²) (a : ℝ) :
    ‖w‖ ^ 2 * ‖Δ - a • w‖ ^ 2 = (⟪Δ, w⟫_ℝ - a * ‖w‖ ^ 2) ^ 2 + ((Δ 0 * w 1 - Δ 1 * w 0 : ℝ)) ^ 2 := by
  rw [nsq, nsq, inr]; simp only [sub0, sub1, smul0, smul1]; ring

/-- Krok grafu: když se zadní bod posune o méně než cena, vzdálenost zůstane > 1. -/
lemma sep_step (Δ w : ℝ²) (a : ℝ) (hw : 0 < ‖w‖) (hk : |(Δ 0 * w 1 - Δ 1 * w 0 : ℝ)| ≤ ‖w‖)
    (ha : a * ‖w‖ ^ 2 < ⟪Δ, w⟫_ℝ - √(‖w‖ ^ 2 - ((Δ 0 * w 1 - Δ 1 * w 0 : ℝ)) ^ 2)) : 1 < ‖Δ - a • w‖ := by
  have hk2 : ((Δ 0 * w 1 - Δ 1 * w 0 : ℝ)) ^ 2 ≤ ‖w‖ ^ 2 := by
    have := abs_le.mp hk; nlinarith [abs_nonneg ((Δ 0 * w 1 - Δ 1 * w 0 : ℝ))]
  have hsq := Real.sq_sqrt (sub_nonneg.mpr hk2)
  have hs0 := Real.sqrt_nonneg (‖w‖ ^ 2 - ((Δ 0 * w 1 - Δ 1 * w 0 : ℝ)) ^ 2)
  have hL : √(‖w‖ ^ 2 - ((Δ 0 * w 1 - Δ 1 * w 0 : ℝ)) ^ 2) < ⟪Δ, w⟫_ℝ - a * ‖w‖ ^ 2 := by linarith
  have h2 : ‖w‖ ^ 2 - ((Δ 0 * w 1 - Δ 1 * w 0 : ℝ)) ^ 2 < (⟪Δ, w⟫_ℝ - a * ‖w‖ ^ 2) ^ 2 := by nlinarith
  have hid := key_id Δ w a
  have hw2 : 0 < ‖w‖ ^ 2 := by positivity
  have : 1 < ‖Δ - a • w‖ ^ 2 := by nlinarith
  nlinarith [norm_nonneg (Δ - a • w)]

/-- Velká příčná složka: posuny podél `w` ji nemění. -/
lemma sep_trans (Δ w : ℝ²) (a : ℝ) (hw : 0 < ‖w‖) (hk : ‖w‖ < |(Δ 0 * w 1 - Δ 1 * w 0 : ℝ)|) :
    1 < ‖Δ - a • w‖ := by
  have hid := key_id Δ w a
  have hk2 : ‖w‖ ^ 2 < ((Δ 0 * w 1 - Δ 1 * w 0 : ℝ)) ^ 2 := by
    have := abs_nonneg ((Δ 0 * w 1 - Δ 1 * w 0 : ℝ)); nlinarith [sq_abs ((Δ 0 * w 1 - Δ 1 * w 0 : ℝ))]
  have hw2 : 0 < ‖w‖ ^ 2 := by positivity
  have : 1 < ‖Δ - a • w‖ ^ 2 := by nlinarith [sq_nonneg (⟪Δ, w⟫_ℝ - a * ‖w‖ ^ 2)]
  nlinarith [norm_nonneg (Δ - a • w)]

/-- Bod za námi: když zadní bod jede aspoň tolik co přední, mezera neklesne. -/
lemma sep_behind (Δ w : ℝ²) (a : ℝ) (hw : 0 < ‖w‖) (h : ⟪Δ, w⟫_ℝ ≤ 0) (ha : 0 ≤ a) :
    ‖Δ‖ ≤ ‖Δ - a • w‖ := by
  have hid := key_id Δ w a
  have hid0 := key_id Δ w 0
  simp only [zero_smul, sub_zero, zero_mul] at hid0
  have hw2 : 0 < ‖w‖ ^ 2 := by positivity
  have has : 0 ≤ a * ‖w‖ ^ 2 := by positivity
  have h1 : ⟪Δ, w⟫_ℝ ^ 2 ≤ (⟪Δ, w⟫_ℝ - a * ‖w‖ ^ 2) ^ 2 := by
    nlinarith [mul_nonneg has (by linarith : 0 ≤ a * ‖w‖ ^ 2 - 2 * ⟪Δ, w⟫_ℝ)]
  have h2 : ‖Δ‖ ^ 2 ≤ ‖Δ - a • w‖ ^ 2 := by nlinarith
  by_contra hc; push Not at hc
  nlinarith [norm_nonneg Δ, norm_nonneg (Δ - a • w)]

/-- Cena kroku délky > 1 je kladná. -/
lemma sig_pos (Δ w : ℝ²) (hw : 0 < ‖w‖) (h1 : 1 < ‖Δ‖) (hb : 0 < ⟪Δ, w⟫_ℝ)
    (hk : |(Δ 0 * w 1 - Δ 1 * w 0 : ℝ)| ≤ ‖w‖) : 0 < ⟪Δ, w⟫_ℝ - √(‖w‖ ^ 2 - ((Δ 0 * w 1 - Δ 1 * w 0 : ℝ)) ^ 2) := by
  have hid0 := key_id Δ w 0
  simp only [zero_smul, sub_zero, zero_mul] at hid0
  have hw2 : 0 < ‖w‖ ^ 2 := by positivity
  have h1' : 1 < ‖Δ‖ ^ 2 := by nlinarith
  have : ‖w‖ ^ 2 - ((Δ 0 * w 1 - Δ 1 * w 0 : ℝ)) ^ 2 < ⟪Δ, w⟫_ℝ ^ 2 := by nlinarith [mul_lt_mul_of_pos_left h1' hw2]
  have := (Real.sqrt_lt' hb).mpr this
  linarith

lemma sig_nonneg (Δ w : ℝ²) (hw : 0 < ‖w‖) (h1 : 1 ≤ ‖Δ‖) (hb : 0 < ⟪Δ, w⟫_ℝ) :
    0 ≤ ⟪Δ, w⟫_ℝ - √(‖w‖ ^ 2 - ((Δ 0 * w 1 - Δ 1 * w 0 : ℝ)) ^ 2) := by
  have hid0 := key_id Δ w 0
  simp only [zero_smul, sub_zero, zero_mul] at hid0
  have hw2 : 0 < ‖w‖ ^ 2 := by positivity
  have h1' : 1 ≤ ‖Δ‖ ^ 2 := by nlinarith
  have : ‖w‖ ^ 2 - ((Δ 0 * w 1 - Δ 1 * w 0 : ℝ)) ^ 2 ≤ ⟪Δ, w⟫_ℝ ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left h1' hw2.le]
  have := (Real.sqrt_le_sqrt this).trans_eq (Real.sqrt_sq hb.le)
  linarith

/-! ## Rozklady podle jednotkového vektoru -/

lemma lagr (e z : ℝ²) (he : ‖e‖ = 1) : ‖z‖ ^ 2 = ⟪z, e⟫_ℝ ^ 2 + ((e 0 * z 1 - e 1 * z 0 : ℝ)) ^ 2 := by
  have h := nsq e; rw [he] at h
  rw [nsq, inr]; linear_combination (z 0 ^ 2 + z 1 ^ 2) * h

lemma cr_next (e e' z : ℝ²) (he : ‖e‖ = 1) :
    (e' 0 * (z - e) 1 - e' 1 * (z - e) 0 : ℝ) = ⟪e, e'⟫_ℝ * (e 0 * z 1 - e 1 * z 0 : ℝ) - (e 0 * e' 1 - e 1 * e' 0 : ℝ) * (⟪z, e⟫_ℝ - 1) := by
  have h := nsq e; rw [he] at h
  rw [inr, inr]; simp only [sub0, sub1]
  linear_combination (e' 0 * z 1 - e' 1 * z 0) * h

lemma cr_prev (e e' z : ℝ²) (he : ‖e‖ = 1) :
    (e' 0 * z 1 - e' 1 * z 0 : ℝ) = ⟪e', e⟫_ℝ * (e 0 * z 1 - e 1 * z 0 : ℝ) + (e' 0 * e 1 - e' 1 * e 0 : ℝ) * ⟪z, e⟫_ℝ := by
  have h := nsq e; rw [he] at h
  rw [inr, inr]
  linear_combination (e' 0 * z 1 - e' 1 * z 0) * h

lemma inner_le_one (e e' : ℝ²) (he : ‖e‖ = 1) (he' : ‖e'‖ = 1) : ⟪e, e'⟫_ℝ ≤ 1 := by
  have := real_inner_le_norm e e'; rw [he, he'] at this; linarith

lemma abs_cr_le (e z : ℝ²) (he : ‖e‖ = 1) : |(e 0 * z 1 - e 1 * z 0 : ℝ)| ≤ ‖z‖ := by
  have h := lagr e z he
  rw [← Real.sqrt_sq (norm_nonneg z), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ⟪z, e⟫_ℝ])

/-! ## Geometrie cyklického konvexního ráfku -/

section rim
variable (c : ℕ → ℝ²) (N : ℕ) (hper : ∀ j, c (j + N) = c j)
include hper

lemma per_add (r k : ℕ) : c (r + N * k) = c r := by
  induction k with
  | zero => simp
  | succ k ih => rw [show r + N * (k + 1) = (r + N * k) + N by ring, hper, ih]

lemma per_mod (j : ℕ) : c (j % N) = c j := by
  conv_rhs => rw [← Nat.mod_add_div j N]
  exact (per_add c N hper _ _).symm

lemma per_mod1 (j : ℕ) : c (j % N + 1) = c (j + 1) := by
  rw [← per_mod c N hper (j % N + 1), ← per_mod c N hper (j + 1), Nat.mod_add_mod]

lemma per_pred (j : ℕ) (hN : 0 < N) : c (j + N - 1 + 1) = c j := by
  rw [show j + N - 1 + 1 = j + N by omega, hper]

variable (hu : ∀ j, ‖c (j + 1) - c j‖ = 1)
  (hturn : ∀ j, 0 < ((c (j + 1) - c j) 0 * (c (j + 2) - c (j + 1)) 1 - (c (j + 1) - c j) 1 * (c (j + 2) - c (j + 1)) 0 : ℝ))
include hu hturn

/-- Vnitřní bod ve vzdálenosti ≥ 1 od všech vrcholů má hloubku ≥ 1/2 pod přímkou každé strany. -/
lemma depth (hN : 0 < N) (x : ℝ²) (hleft : ∀ j, 0 < ((c (j + 1) - c j) 0 * (x - c j) 1 - (c (j + 1) - c j) 1 * (x - c j) 0 : ℝ))
    (hfar : ∀ j, 1 ≤ dist x (c j)) : ∀ j, 1 / 2 ≤ ((c (j + 1) - c j) 0 * (x - c j) 1 - (c (j + 1) - c j) 1 * (x - c j) 0 : ℝ) := by
  set Y : ℕ → ℝ := fun j => ((c (j + 1) - c j) 0 * (x - c j) 1 - (c (j + 1) - c j) 1 * (x - c j) 0 : ℝ) with hY
  have hYper : ∀ j, Y (j % N) = Y j := by
    intro j; simp only [hY, per_mod1 c N hper, per_mod c N hper]
  obtain ⟨j0, hj0, hmin0⟩ := Finset.exists_min_image (Finset.range N) Y ⟨0, by simp [hN]⟩
  have hmin : ∀ j, Y j0 ≤ Y j := fun j => by
    rw [← hYper j]; exact hmin0 _ (Finset.mem_range.mpr (Nat.mod_lt _ hN))
  suffices h : 1 / 2 ≤ Y j0 from fun j => h.trans (hmin j)
  set e := c (j0 + 1) - c j0 with he_def
  set z := x - c j0 with hz_def
  have he : ‖e‖ = 1 := hu j0
  have hy : 0 < (e 0 * z 1 - e 1 * z 0 : ℝ) := hleft j0
  rcases lt_or_ge 1 ⟪z, e⟫_ℝ with hl | hl
  · -- další strana má menší hloubku
    exfalso
    set e' := c (j0 + 1 + 1) - c (j0 + 1) with he'_def
    have h1 : Y (j0 + 1) = (e' 0 * (z - e) 1 - e' 1 * (z - e) 0 : ℝ) := by
      simp only [hY, he'_def, hz_def, he_def]; congr 1 <;> simp <;> ring
    have hS : 0 < (e 0 * e' 1 - e 1 * e' 0 : ℝ) := hturn j0
    have hC := inner_le_one e e' he (hu (j0 + 1))
    have hn := cr_next e e' z he
    have := hmin (j0 + 1)
    have hYj0 : Y j0 = (e 0 * z 1 - e 1 * z 0 : ℝ) := rfl
    nlinarith
  rcases lt_or_ge ⟪z, e⟫_ℝ 0 with hl0 | hl0
  · -- předchozí strana má menší hloubku
    exfalso
    set j1 := j0 + N - 1
    set e' := c (j1 + 1) - c j1 with he'_def
    have hj1 : c (j1 + 1) = c j0 := per_pred c N hper j0 hN
    have hj2 : c (j1 + 2) = c (j0 + 1) := by
      rw [show j1 + 2 = (j0 + 1) + N by omega, hper]
    have h1 : Y j1 = (e' 0 * z 1 - e' 1 * z 0 : ℝ) := by
      simp only [hY, he'_def, hz_def, hj1]; simp; ring
    have hS : 0 < (e' 0 * e 1 - e' 1 * e 0 : ℝ) := by
      have := hturn j1; rw [hj2, hj1] at this; simpa [he'_def, hj1, he_def] using this
    have hC := inner_le_one e' e (by simpa [he'_def] using hu j1) he
    have hp := cr_prev e e' z he
    have := hmin j1
    have hYj0 : Y j0 = (e 0 * z 1 - e 1 * z 0 : ℝ) := rfl
    nlinarith
  · -- pata kolmice na straně: blízký krajní bod
    have hd0 : 1 ≤ ‖z‖ ^ 2 := by
      have := hfar j0; rw [dist_eq_norm] at this; nlinarith [norm_nonneg z]
    have hd1 : 1 ≤ ‖z - e‖ ^ 2 := by
      have := hfar (j0 + 1)
      rw [dist_eq_norm, show x - c (j0 + 1) = z - e by simp [hz_def, he_def]] at this
      nlinarith [norm_nonneg (z - e)]
    have l0 := lagr e z he
    have l1 := lagr e (z - e) he
    have hi : ⟪z - e, e⟫_ℝ = ⟪z, e⟫_ℝ - 1 := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, he]; ring
    have hc : (e 0 * (z - e) 1 - e 1 * (z - e) 0 : ℝ) = (e 0 * z 1 - e 1 * z 0 : ℝ) := by simp only [sub0, sub1]; ring
    rw [hi, hc] at l1
    have hYj0 : Y j0 = (e 0 * z 1 - e 1 * z 0 : ℝ) := rfl
    nlinarith

/-- Bod (neostře) vlevo od všech stran leží v konvexním obalu vrcholů. -/
lemma conv_mem (hN : 0 < N) (V : Finset ℝ²) (himg : (Finset.range N).image c = V) (z : ℝ²)
    (hz : ∀ j, 0 ≤ ((c (j + 1) - c j) 0 * (z - c j) 1 - (c (j + 1) - c j) 1 * (z - c j) 0 : ℝ)) : z ∈ convexHull ℝ (V : Set ℝ²) := by
  by_contra hz'
  have hcl : IsClosed (convexHull ℝ (V : Set ℝ²)) :=
    (V.finite_toSet.isCompact_convexHull ℝ).isClosed
  obtain ⟨f, u, hfu, hfz⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hcl hz'
  have hcV : ∀ j, c j ∈ V := fun j => by
    rw [← per_mod c N hper j, ← himg]
    exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.mod_lt _ hN))
  obtain ⟨j0, hj0, hmax0⟩ := Finset.exists_max_image (Finset.range N) (fun j => f (c j))
    ⟨0, by simp [hN]⟩
  have hmax : ∀ j, f (c j) ≤ f (c j0) := fun j => by
    rw [← per_mod c N hper j]; exact hmax0 _ (Finset.mem_range.mpr (Nat.mod_lt _ hN))
  set j1 := j0 + N - 1
  have hj1 : c (j1 + 1) = c j0 := per_pred c N hper j0 hN
  have hj2 : c (j1 + 2) = c (j0 + 1) := by rw [show j1 + 2 = (j0 + 1) + N by omega, hper]
  set em := c j0 - c j1
  set ep := c (j0 + 1) - c j0
  set ω := z - c j0
  have hκ : 0 < (em 0 * ep 1 - em 1 * ep 0 : ℝ) := by
    have := hturn j1; rw [hj2, hj1] at this; exact this
  have ha : 0 ≤ (em 0 * ω 1 - em 1 * ω 0 : ℝ) := by
    have := hz j1; rw [hj1] at this
    have e1 : (em 0 * ω 1 - em 1 * ω 0 : ℝ) = ((c j0 - c j1) 0 * (z - c j1) 1 - (c j0 - c j1) 1 * (z - c j1) 0 : ℝ) := by simp only [em, ω, sub0, sub1]; ring
    rw [e1]; exact this
  have hb : 0 ≤ (ep 0 * ω 1 - ep 1 * ω 0 : ℝ) := hz j0
  have hid : ((em 0 * ep 1 - em 1 * ep 0 : ℝ)) • ω = ((ω 0 * ep 1 - ω 1 * ep 0 : ℝ)) • em + ((em 0 * ω 1 - em 1 * ω 0 : ℝ)) • ep := by
    ext k; fin_cases k <;> simp <;> ring
  have hfω : 0 < f ω := by
    have := hfu _ (subset_convexHull ℝ _ (hcV j0)); simp only [ω, map_sub]; linarith
  have hfm : 0 ≤ f em := by simp only [em, map_sub]; linarith [hmax j1]
  have hfp : f ep ≤ 0 := by simp only [ep, map_sub]; linarith [hmax (j0 + 1)]
  have := congrArg f hid
  simp only [map_add, map_smul, smul_eq_mul] at this
  have h1 : (ω 0 * ep 1 - ω 1 * ep 0 : ℝ) * f em ≤ 0 := by
    have : (ω 0 * ep 1 - ω 1 * ep 0 : ℝ) = - (ep 0 * ω 1 - ep 1 * ω 0 : ℝ) := by ring
    rw [this]; nlinarith
  have h2 : (em 0 * ω 1 - em 1 * ω 0 : ℝ) * f ep ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha hfp
  nlinarith

/-- Bod ostře vlevo od všech stran je od každého bodu obalu `A` blíž než `diam A`. -/
lemma lt_diam (hN : 0 < N) (A V : Finset ℝ²) (hVA : V ⊆ A) (himg : (Finset.range N).image c = V)
    (hD : 0 < diam (A : Set ℝ²)) (z : ℝ²) (hz : ∀ j, 0 < ((c (j + 1) - c j) 0 * (z - c j) 1 - (c (j + 1) - c j) 1 * (z - c j) 0 : ℝ))
    (y : ℝ²) (hy : y ∈ convexHull ℝ (A : Set ℝ²)) : dist z y < diam (A : Set ℝ²) := by
  set D := diam (A : Set ℝ²)
  obtain ⟨j0, hj0, hmin0⟩ := Finset.exists_min_image (Finset.range N)
    (fun j => ((c (j + 1) - c j) 0 * (z - c j) 1 - (c (j + 1) - c j) 1 * (z - c j) 0 : ℝ)) ⟨0, by simp [hN]⟩
  set m := ((c (j0 + 1) - c j0) 0 * (z - c j0) 1 - (c (j0 + 1) - c j0) 1 * (z - c j0) 0 : ℝ)
  have hm : 0 < m := hz j0
  have hmin : ∀ j, m ≤ ((c (j + 1) - c j) 0 * (z - c j) 1 - (c (j + 1) - c j) 1 * (z - c j) 0 : ℝ) := fun j => by
    have := hmin0 (j % N) (Finset.mem_range.mpr (Nat.mod_lt _ hN))
    simpa only [per_mod1 c N hper, per_mod c N hper] using this
  set d := ‖z - y‖
  set ε := m / (2 * (d + 1))
  have hε : 0 < ε := by positivity
  set z' := z + ε • (z - y)
  have hz' : ∀ j, 0 ≤ ((c (j + 1) - c j) 0 * (z' - c j) 1 - (c (j + 1) - c j) 1 * (z' - c j) 0 : ℝ) := by
    intro j
    have hcr := abs_cr_le (c (j + 1) - c j) (z - y) (hu j)
    have e1 : ((c (j + 1) - c j) 0 * (z' - c j) 1 - (c (j + 1) - c j) 1 * (z' - c j) 0 : ℝ) =
        ((c (j + 1) - c j) 0 * (z - c j) 1 - (c (j + 1) - c j) 1 * (z - c j) 0 : ℝ) + ε * ((c (j + 1) - c j) 0 * (z - y) 1 - (c (j + 1) - c j) 1 * (z - y) 0 : ℝ) := by
      simp only [z', sub0, sub1, add0, add1, smul0, smul1]; ring
    rw [e1]
    have h3 : ε * d ≤ m / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [norm_nonneg (z - y)]
    have := hmin j
    nlinarith [abs_le.mp hcr, norm_nonneg (z - y)]
  have hmem : z' ∈ convexHull ℝ (A : Set ℝ²) :=
    convexHull_mono (by exact_mod_cast hVA) (conv_mem c N hper hu hturn hN V himg z' hz')
  have hbd : Bornology.IsBounded (convexHull ℝ (A : Set ℝ²)) :=
    isBounded_convexHull.2 A.finite_toSet.isBounded
  have hle : dist z' y ≤ D := by
    have := dist_le_diam_of_mem hbd hmem hy
    rwa [convexHull_diam] at this
  have heq : dist z' y = (1 + ε) * d := by
    rw [dist_eq_norm, show z' - y = (1 + ε) • (z - y) by simp only [z']; module, norm_smul,
      Real.norm_of_nonneg (by positivity)]
  rw [heq] at hle
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (z - y)]

end rim


/-! ## Jádro: bez levné cesty z `p = c (i+1)` existuje pop se `S = {p}` -/

set_option maxHeartbeats 4000000 in
theorem core (A : Finset ℝ²) (D : ℝ) (hDd : D = diam (A : Set ℝ²)) (hD : 10 ^ 12 ≤ D)
    (V : Finset ℝ²) (hVd : V = A.filter (fun p => ∃ q ∈ A, dist p q = D))
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (hunit : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → p ∈ V)
    (hNpos : 0 < V.card)
    (hpop : ¬∃ S ⊂ V, S.Nonempty ∧ ∃ T : Finset ℝ², T.card = (A \ V).card + S.card ∧
      (∀ s ∈ T, ∀ t ∈ T, s ≠ t → 1 ≤ dist s t) ∧ (∀ t ∈ T, ∀ v ∈ V \ S, 1 < dist t v) ∧
      ∀ t ∈ T, ∀ y ∈ (V \ S) ∪ T, dist t y < D)
    (c : ℕ → ℝ²) (hper : ∀ i, c (i + V.card) = c i) (himg : (Finset.range V.card).image c = V)
    (hside : ∀ i, dist (c i) (c (i+1)) = 1 ∧ ∀ r ∈ A, r ≠ c i → r ≠ c (i+1) →
      0 < (c (i+1) 0 - c i 0) * (r 1 - c i 1) - (c (i+1) 1 - c i 1) * (r 0 - c i 0))
    (hlo : ∀ i, ⟪c (i+1) - c i, c (i+2) - c (i+1)⟫_ℝ ≤ 1 - 1 / (2 * D ^ 2))
    (hsm : ∀ i, (1 - ⟪c (i+1) - c i, c (i+2) - c (i+1)⟫_ℝ) ^ 2 * D ≤ 5 * 10 ^ 7)
    (hcons : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 →
      ∃ i, (p = c i ∧ q = c (i+1)) ∨ (q = c i ∧ p = c (i+1)))
    (i : ℕ) :
    let w := c i + c (i+2) - 2 • c (i+1)
    ∃ m : ℕ, ∃ x : ℕ → ℝ², x 0 = c (i+1) ∧ x m ∈ V ∧ x m ≠ c (i+1) ∧
      (m = 1 → x 1 ≠ c i ∧ x 1 ≠ c (i+2)) ∧ (∀ j, 0 < j → j < m → x j ∈ A \ V) ∧
      (let d := fun j => x (j+1) - x j; let k := fun j => d j 0 * w 1 - d j 1 * w 0
       (∀ j < m, 0 < ⟪d j, w⟫_ℝ ∧ |k j| ≤ ‖w‖) ∧
        ∑ j ∈ Finset.range m, (⟪d j, w⟫_ℝ - √(‖w‖ ^ 2 - k j ^ 2)) ≤ ‖w‖ ^ 2) := by
  intro w
  classical
  set N := V.card with hNdef
  set p := c (i+1) with hp
  set a := c i with ha
  set b := c (i+2) with hb
  -- ### základní fakta o ráfku
  have hVA : V ⊆ A := by rw [hVd]; exact Finset.filter_subset _ _
  have hcV : ∀ j, c j ∈ V := fun j => by
    rw [← per_mod c N hper j, ← himg]
    exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.mod_lt _ hNpos))
  have hcA : ∀ j, c j ∈ A := fun j => hVA (hcV j)
  have hu : ∀ j, ‖c (j+1) - c j‖ = 1 := fun j => by
    rw [← dist_eq_norm, dist_comm]; exact (hside j).1
  have hD0 : 0 < D := by linarith
  have hbdd : Bornology.IsBounded (A : Set ℝ²) := A.finite_toSet.isBounded
  have hdle : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D := fun x hx y hy => by
    rw [hDd]; exact dist_le_diam_of_mem hbdd hx hy
  have hne2 : ∀ j, c (j+2) ≠ c j := by
    intro j h
    have h1 : c (j+2) - c (j+1) = -(c (j+1) - c j) := by rw [h]; abel
    have h2 := hsm j
    rw [h1, inner_neg_right, real_inner_self_eq_norm_sq, hu j] at h2
    nlinarith
  have hcr_side : ∀ j r, (c (j+1) 0 - c j 0) * (r 1 - c j 1) - (c (j+1) 1 - c j 1) * (r 0 - c j 0)
      = ((c (j+1) - c j) 0 * (r - c j) 1 - (c (j+1) - c j) 1 * (r - c j) 0 : ℝ) := fun j r => by simp only [sub0, sub1]
  have hturn : ∀ j, 0 < ((c (j+1) - c j) 0 * (c (j+2) - c (j+1)) 1 - (c (j+1) - c j) 1 * (c (j+2) - c (j+1)) 0 : ℝ) := by
    intro j
    have hne1 : c (j+2) ≠ c (j+1) := by
      intro h
      have := (hside (j+1)).1
      rw [show j + 1 + 1 = j + 2 from rfl, h, dist_self] at this; norm_num at this
    have := (hside j).2 (c (j+2)) (hcA _) (hne2 j) hne1
    rw [hcr_side] at this
    have e : ((c (j+1) - c j) 0 * (c (j+2) - c (j+1)) 1 - (c (j+1) - c j) 1 * (c (j+2) - c (j+1)) 0 : ℝ) = ((c (j+1) - c j) 0 * (c (j+2) - c j) 1 - (c (j+1) - c j) 1 * (c (j+2) - c j) 0 : ℝ) := by
      simp only [sub0, sub1]; ring
    rw [e]; exact this
  -- ### malý úhel v p
  set C0 := ⟪c (i+1) - c i, c (i+2) - c (i+1)⟫_ℝ with hC0
  have hu1 : ‖c (i+1) - c i‖ = 1 := hu i
  have hu2 : ‖c (i+2) - c (i+1)‖ = 1 := hu (i+1)
  have hw_eq : w = (c (i+2) - c (i+1)) - (c (i+1) - c i) := by
    simp only [w, two_nsmul]; abel
  have hs2 : ‖w‖ ^ 2 = 2 - 2 * C0 := by
    rw [hw_eq, norm_sub_sq_real, hu1, hu2, real_inner_comm]; ring
  have hC0lo := hlo i
  have hC0sm := hsm i
  have hDsq : 0 < D ^ 2 := by positivity
  have hs2pos : 0 < ‖w‖ ^ 2 := by
    rw [hs2]; have : 0 < 1 / (2 * D ^ 2) := by positivity
    linarith
  have hspos : 0 < ‖w‖ := by
    rcases (norm_nonneg w).lt_or_eq with h | h
    · exact h
    · rw [← h] at hs2pos; norm_num at hs2pos
  have hs2small : ‖w‖ ^ 2 ≤ 3 / 200 := by
    rw [hs2]
    have h1 : (1 - C0) ^ 2 * 10 ^ 12 ≤ 5 * 10 ^ 7 := by
      nlinarith [sq_nonneg (1 - C0)]
    nlinarith [sq_nonneg (1 - C0)]
  have hssmall : ‖w‖ < 1 / 8 := by nlinarith
  set s2 := ‖w‖ ^ 2 with hs2def
  set s := ‖w‖ with hsdef
  -- ### jednotkové páry u p
  have hinj : Set.InjOn c (Finset.range N) := by
    apply Finset.card_image_iff.mp; rw [himg, Finset.card_range]
  have hmodeq : ∀ j k, c j = c k → j % N = k % N := by
    intro j k h
    apply hinj (by simp [Nat.mod_lt _ hNpos]) (by simp [Nat.mod_lt _ hNpos])
    rw [per_mod c N hper, per_mod c N hper]; exact h
  have hpunit : ∀ y ∈ A, dist p y = 1 → y = a ∨ y = b := by
    intro y hy h1
    obtain ⟨k, hk | hk⟩ := hcons p (hcA _) y hy h1
    · right
      have h := hmodeq _ _ hk.1
      rw [hk.2, ← per_mod1 c N hper k, ← h, per_mod1 c N hper (i+1)]
    · left
      have h : (k + 1) % N = (i + 1) % N := hmodeq _ _ hk.2.symm
      have h' : k % N = i % N := Nat.ModEq.add_right_cancel' 1 h
      rw [hk.1, ← per_mod c N hper k, h', per_mod c N hper i]
  have hap : a ≠ p := by
    intro h; have := (hside i).1; rw [← ha, ← hp, h, dist_self] at this; norm_num at this
  have hbp : b ≠ p := by
    intro h; have := (hside (i+1)).1
    rw [show i + 1 + 1 = i + 2 from rfl, ← hb, ← hp, h, dist_self] at this; norm_num at this
  have hab : a ≠ b := fun h => hne2 i h.symm
  have haV : a ∈ V := hcV i
  have hbV : b ∈ V := hcV (i+2)
  have hpV : p ∈ V := hcV (i+1)
  have hpA : p ∈ A := hcA (i+1)
  -- ### vnitřní body
  set X := A \ V with hXdef
  have hXA : ∀ x ∈ X, x ∈ A := fun x hx => (Finset.mem_sdiff.mp hx).1
  have hXnV : ∀ x ∈ X, x ∉ V := fun x hx => (Finset.mem_sdiff.mp hx).2
  have hXfar : ∀ x ∈ X, ∀ y ∈ A, x ≠ y → 1 < dist x y := by
    intro x hx y hy hne
    rcases (hsep x (hXA x hx) y hy hne).lt_or_eq with h | h
    · exact h
    · exact absurd (hunit x (hXA x hx) y hy h.symm) (hXnV x hx)
  have hXD : ∀ x ∈ X, ∀ y ∈ A, dist x y < D := by
    intro x hx y hy
    rcases (hdle x (hXA x hx) y hy).lt_or_eq with h | h
    · exact h
    · exfalso; apply hXnV x hx; rw [hVd]; simp only [Finset.mem_filter]
      exact ⟨hXA x hx, y, hy, h⟩
  have hpfar : ∀ y ∈ A, y ≠ p → y ≠ a → y ≠ b → 1 < dist p y := by
    intro y hy h1 h2 h3
    rcases (hsep p hpA y hy (Ne.symm h1)).lt_or_eq with h | h
    · exact h
    · rcases hpunit y hy h.symm with h' | h'
      · exact absurd h' h2
      · exact absurd h' h3
  have hXleft : ∀ x ∈ X, ∀ j, 0 < ((c (j+1) - c j) 0 * (x - c j) 1 - (c (j+1) - c j) 1 * (x - c j) 0 : ℝ) := by
    intro x hx j
    have := (hside j).2 x (hXA x hx) (fun h => hXnV x hx (h ▸ hcV j))
      (fun h => hXnV x hx (h ▸ hcV (j+1)))
    rwa [hcr_side] at this
  have hXdepth : ∀ x ∈ X, ∀ j, 1 / 2 ≤ ((c (j+1) - c j) 0 * (x - c j) 1 - (c (j+1) - c j) 1 * (x - c j) 0 : ℝ) := fun x hx =>
    depth c N hper hu hturn hNpos x (hXleft x hx)
      (fun j => hsep x (hXA x hx) (c j) (hcA j) (fun h => hXnV x hx (h ▸ hcV j)))
  -- ### kužel u p
  set a1 := a - p with ha1
  set b1 := b - p with hb1
  have hwab : w = a1 + b1 := by simp only [w, a1, b1, two_nsmul]; abel
  have hna1 : ‖a1‖ = 1 := by rw [ha1, norm_sub_rev]; exact hu1
  have hnb1 : ‖b1‖ = 1 := hu2
  have hs2ab : s2 = 2 + 2 * ⟪a1, b1⟫_ℝ := by
    rw [hs2def, hsdef, hwab, norm_add_sq_real, hna1, hnb1]; ring
  have hia : ⟪a1, w⟫_ℝ = s2 / 2 := by
    rw [hwab, inner_add_right, real_inner_self_eq_norm_sq, hna1, hs2ab]; ring
  have hib : ⟪b1, w⟫_ℝ = s2 / 2 := by
    rw [hwab, inner_add_right, real_inner_self_eq_norm_sq, hnb1, hs2ab, real_inner_comm]; ring
  have hκ : (a1 0 * b1 1 - a1 1 * b1 0 : ℝ) < 0 := by
    have := (hside i).2 b (hcA _) hab.symm hbp
    rw [hcr_side] at this
    have e : ((c (i+1) - c i) 0 * (b - c i) 1 - (c (i+1) - c i) 1 * (b - c i) 0 : ℝ) = - (a1 0 * b1 1 - a1 1 * b1 0 : ℝ) := by
      simp only [a1, b1, sub0, sub1]; ring
    rw [e] at this; linarith
  have hcone : ∀ y ∈ A, y ≠ p → ‖y - p‖ * s2 / 2 ≤ ⟪y - p, w⟫_ℝ := by
    intro y hy hyp
    by_cases hya : y = a
    · rw [hya, ← ha1, hia, hna1]; ring_nf; rfl
    by_cases hyb : y = b
    · rw [hyb, ← hb1, hib, hnb1]; ring_nf; rfl
    set z := y - p with hz
    have hA' : (a1 0 * z 1 - a1 1 * z 0 : ℝ) < 0 := by
      have := (hside i).2 y hy hya hyp
      rw [hcr_side] at this
      have e : ((c (i+1) - c i) 0 * (y - c i) 1 - (c (i+1) - c i) 1 * (y - c i) 0 : ℝ) = - (a1 0 * z 1 - a1 1 * z 0 : ℝ) := by
        simp only [a1, z, sub0, sub1]; ring
      rw [e] at this; linarith
    have hB' : (z 0 * b1 1 - z 1 * b1 0 : ℝ) < 0 := by
      have := (hside (i+1)).2 y hy hyp (show y ≠ c (i+1+1) from hyb)
      rw [hcr_side] at this
      have e : ((c (i+1+1) - c (i+1)) 0 * (y - c (i+1)) 1 - (c (i+1+1) - c (i+1)) 1 * (y - c (i+1)) 0 : ℝ) = - (z 0 * b1 1 - z 1 * b1 0 : ℝ) := by
        simp only [b1, z, sub0, sub1]; ring
      rw [e] at this; linarith
    have hid : ((a1 0 * b1 1 - a1 1 * b1 0 : ℝ)) • z = ((z 0 * b1 1 - z 1 * b1 0 : ℝ)) • a1 + ((a1 0 * z 1 - a1 1 * z 0 : ℝ)) • b1 := by
      ext k; fin_cases k <;> simp <;> ring
    have hin := congrArg (fun v => ⟪v, w⟫_ℝ) hid
    simp only [inner_add_left, real_inner_smul_left, hia, hib] at hin
    have hno := congrArg norm hid
    have hle : ‖((a1 0 * b1 1 - a1 1 * b1 0 : ℝ)) • z‖ ≤ ‖((z 0 * b1 1 - z 1 * b1 0 : ℝ)) • a1‖ + ‖((a1 0 * z 1 - a1 1 * z 0 : ℝ)) • b1‖ := by
      rw [hno]; exact norm_add_le _ _
    rw [norm_smul, norm_smul, norm_smul, hna1, hnb1, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_neg hκ, abs_of_neg hA', abs_of_neg hB'] at hle
    have hz0 := norm_nonneg z
    nlinarith
  -- ### cesty
  set ok : ℝ² → Prop := fun d => 0 < ⟪d, w⟫_ℝ ∧ |(d 0 * w 1 - d 1 * w 0 : ℝ)| ≤ s with hok
  set sg : ℝ² → ℝ := fun d => ⟪d, w⟫_ℝ - √(s2 - ((d 0 * w 1 - d 1 * w 0 : ℝ)) ^ 2) with hsg
  set Pth : ℕ → (ℕ → ℝ²) → Prop := fun m x => x 0 = p ∧ (∀ j, 0 < j → j < m → x j ∈ X) ∧
    (∀ j < m, ok (x (j+1) - x j)) ∧ (m = 1 → x 1 ≠ a ∧ x 1 ≠ b) with hPth
  set cost : ℕ → (ℕ → ℝ²) → ℝ := fun m x => ∑ j ∈ Finset.range m, sg (x (j+1) - x j) with hcost
  by_contra hcon
  have hno : ∀ m x, Pth m x → x m ∈ V → x m ≠ p → s2 < cost m x := by
    intro m x hP hxm hxp
    by_contra hle; push Not at hle
    exact hcon ⟨m, x, hP.1, hxm, hxp, hP.2.2.2, hP.2.1, fun j hj => hP.2.2.1 j hj, hle⟩
  have hmono : ∀ m x, Pth m x → ∀ j k, j < k → k ≤ m → ⟪x j, w⟫_ℝ < ⟪x k, w⟫_ℝ := by
    intro m x hP j k hjk hkm
    induction k with
    | zero => omega
    | succ k ih =>
      have hstep := (hP.2.2.1 k (by omega)).1
      rw [inner_sub_left] at hstep
      rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with h | h
      · have := ih h (by omega); linarith
      · rw [h]; linarith
  have hpA' : ∀ m x, Pth m x → x m ∈ A → ∀ j ≤ m, x j ∈ A := by
    intro m x hP hxm j hj
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · rw [h0, hP.1]; exact hpA
    rcases hj.lt_or_eq with h | h
    · exact hXA _ (hP.2.1 j h0 h)
    · rw [h]; exact hxm
  have hplen : ∀ m x, Pth m x → x m ∈ A → m < A.card := by
    intro m x hP hxm
    have hinjx : Set.InjOn x (Finset.range (m+1)) := by
      intro j hj k hk hjk
      simp only [Finset.coe_range, Set.mem_Iio] at hj hk
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have := hmono m x hP j k h (by omega); rw [hjk] at this; exact lt_irrefl _ this
      · have := hmono m x hP k j h (by omega); rw [hjk] at this; exact lt_irrefl _ this
    have := Finset.card_le_card_of_injOn x (fun j hj => hpA' m x hP hxm j
      (by simp only [Finset.coe_range, Set.mem_Iio] at hj; omega)) hinjx
    simp only [Finset.card_range] at this; omega
  have hsg0 : ∀ u ∈ A, ∀ v ∈ A, ok (v - u) → 0 ≤ sg (v - u) := by
    intro u hu' v hv hokv
    have hne : u ≠ v := by
      intro h; have h0 := hokv.1; rw [h, sub_self, inner_zero_left] at h0; exact lt_irrefl _ h0
    have h1 : 1 ≤ ‖v - u‖ := by rw [← dist_eq_norm, dist_comm]; exact hsep u hu' v hv hne
    exact sig_nonneg (v - u) w hspos h1 hokv.1
  have hcost0 : ∀ m x, Pth m x → x m ∈ A → 0 ≤ cost m x := by
    intro m x hP hxm
    apply Finset.sum_nonneg
    intro j hj
    have hj' := Finset.mem_range.mp hj
    exact hsg0 _ (hpA' m x hP hxm j (by omega)) _ (hpA' m x hP hxm (j+1) (by omega))
      (hP.2.2.1 j hj')
  have hfin : {C | ∃ m x, Pth m x ∧ x m ∈ A ∧ C = cost m x}.Finite := by
    apply Set.Finite.subset (Set.finite_iUnion (fun m : Fin A.card =>
      Set.finite_range (fun f : Fin (m.1+1) → A =>
        ∑ j : Fin m.1, sg ((f j.succ : ℝ²) - f (Fin.castSucc j)))))
    rintro C ⟨m, x, hP, hxm, rfl⟩
    simp only [Set.mem_iUnion, Set.mem_range]
    refine ⟨⟨m, hplen m x hP hxm⟩, fun j => ⟨x j, hpA' m x hP hxm j (Nat.lt_succ_iff.mp j.2)⟩, ?_⟩
    simp only [hcost]
    rw [Finset.sum_range]
    rfl
  -- ### volba θ a κ0
  set CV := {C | ∃ m x, Pth m x ∧ x m ∈ V ∧ x m ≠ p ∧ C = cost m x} with hCV
  have hCVfin : CV.Finite := hfin.subset (by
    rintro C ⟨m, x, hP, hxm, -, rfl⟩; exact ⟨m, x, hP, hVA hxm, rfl⟩)
  obtain ⟨Cs, hCs1, hCs2⟩ : ∃ Cs, s2 < Cs ∧ ∀ C ∈ CV, Cs ≤ C := by
    by_cases hne : CV.Nonempty
    · obtain ⟨C0', hC0', hmin⟩ := Set.exists_min_image CV id hCVfin hne
      obtain ⟨m, x, hP, hxm, hxp, rfl⟩ := hC0'
      exact ⟨cost m x, hno m x hP hxm hxp, fun C hC => hmin C hC⟩
    · exact ⟨2 * s2, by linarith, fun C hC => absurd ⟨C, hC⟩ hne⟩
  obtain ⟨m0, hm01, hm0⟩ : ∃ m0, 1 < m0 ∧ ∀ y ∈ A, y ≠ p → y ≠ a → y ≠ b → m0 ≤ dist p y := by
    set Y := A.filter (fun y => y ≠ p ∧ y ≠ a ∧ y ≠ b)
    by_cases hY : Y.Nonempty
    · obtain ⟨y0, hy0, hmin⟩ := Finset.exists_min_image Y (fun y => dist p y) hY
      refine ⟨dist p y0, ?_, fun y hy h1 h2 h3 => hmin y (by simp [Y, hy, h1, h2, h3])⟩
      simp only [Y, Finset.mem_filter] at hy0
      exact hpfar y0 hy0.1 hy0.2.1 hy0.2.2.1 hy0.2.2.2
    · exact ⟨2, by norm_num, fun y hy h1 h2 h3 => absurd ⟨y, by simp [Y, hy, h1, h2, h3]⟩ hY⟩
  set θ := min (min ((s2 + Cs) / 2) (s2 * (1 + m0) / 2)) (s / 4) with hθ
  have hm0s : 0 < s2 * (m0 - 1) := mul_pos hs2pos (sub_pos.mpr hm01)
  have hss : s2 = s * s := by rw [hs2def, hsdef]; ring
  have hs14 : 0 < s * (1 / 4 - s) := mul_pos hspos (by linarith)
  have hθ1 : s2 < θ := by
    have h1 : s2 < (s2 + Cs) / 2 := by linarith
    have h2 : s2 < s2 * (1 + m0) / 2 := by linarith
    have h3 : s2 < s / 4 := by linarith
    exact lt_min (lt_min h1 h2) h3
  have hθ2 : θ < Cs := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hθ3 : θ < s2 * m0 := (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith))
  have hθ4 : θ ≤ s / 4 := min_le_right _ _
  have hθpos : 0 < θ := by linarith
  have hCspos : 0 < Cs := by linarith
  set κ0 := θ / Cs with hκ0
  have hκ0pos : 0 < κ0 := by positivity
  have hκ01 : κ0 < 1 := by rw [hκ0, div_lt_one hCspos]; exact hθ2
  have hκCV : ∀ C ∈ CV, θ ≤ κ0 * C := by
    intro C hC
    have := hCs2 C hC
    rw [hκ0, div_mul_eq_mul_div, le_div_iff₀ hCspos]
    exact mul_le_mul_of_nonneg_left this hθpos.le
  -- ### funkce posunu
  set Sz : ℝ² → Set ℝ := fun z => insert 0 {r | ∃ m x, Pth m x ∧ x m = z ∧ r = θ - κ0 * cost m x}
    with hSz
  set μ : ℝ² → ℝ := fun z => sSup (Sz z) with hμ
  have hSbdd : ∀ z ∈ A, BddAbove (Sz z) := by
    intro z hz
    refine ⟨θ, ?_⟩
    rintro r (rfl | ⟨m, x, hP, hxm, rfl⟩)
    · exact hθpos.le
    · have := hcost0 m x hP (hxm ▸ hz); nlinarith
  have hμ0 : ∀ z ∈ A, 0 ≤ μ z := fun z hz => le_csSup (hSbdd z hz) (Set.mem_insert _ _)
  have hμθ : ∀ z ∈ A, μ z ≤ θ := by
    intro z hz
    apply csSup_le (Set.insert_nonempty _ _)
    rintro r (rfl | ⟨m, x, hP, hxm, rfl⟩)
    · exact hθpos.le
    · have := hcost0 m x hP (hxm ▸ hz); nlinarith
  have hP0 : Pth 0 (fun _ => p) := ⟨rfl, fun j h1 h2 => by omega, fun j hj => by omega,
    fun h => by omega⟩
  have hμp : μ p = θ := by
    apply le_antisymm (hμθ p hpA)
    apply le_csSup (hSbdd p hpA)
    exact Or.inr ⟨0, fun _ => p, hP0, rfl, by simp [hcost]⟩
  have hμV : ∀ y ∈ V, y ≠ p → μ y = 0 := by
    intro y hy hyp
    apply le_antisymm _ (hμ0 y (hVA hy))
    apply csSup_le (Set.insert_nonempty _ _)
    rintro r (rfl | ⟨m, x, hP, hxm, rfl⟩)
    · exact le_rfl
    · have := hκCV _ ⟨m, x, hP, hxm ▸ hy, hxm ▸ hyp, rfl⟩; linarith
  have hμstep : ∀ z ∈ A, (z = p ∨ z ∈ X) → ∀ y ∈ A, y ≠ p → ok (y - z) →
      ¬(z = p ∧ (y = a ∨ y = b)) → μ z ≤ μ y + κ0 * sg (y - z) := by
    intro z hz hzX y hy hyp hokz hab'
    have hsgz := hsg0 z hz y hy hokz
    apply csSup_le (Set.insert_nonempty _ _)
    rintro r (rfl | ⟨m, x, hP, hxm, rfl⟩)
    · have := hμ0 y hy; positivity
    · set x' : ℕ → ℝ² := fun j => if j ≤ m then x j else y with hx'
      have hx'm : ∀ j ≤ m, x' j = x j := fun j hj => by simp [hx', hj]
      have hx'y : x' (m+1) = y := by simp [hx']
      have hzX' : 0 < m → z ∈ X := by
        intro hm
        rcases hzX with h | h
        · exfalso
          have := hmono m x hP 0 m hm le_rfl
          rw [hP.1, hxm, h] at this; exact lt_irrefl _ this
        · exact h
      have hP' : Pth (m+1) x' := by
        refine ⟨by rw [hx'm 0 (Nat.zero_le _)]; exact hP.1, ?_, ?_, ?_⟩
        · intro j hj0 hj
          rw [hx'm j (by omega)]
          rcases Nat.lt_or_ge j m with h | h
          · exact hP.2.1 j hj0 h
          · rw [show j = m by omega, hxm]; exact hzX' (by omega)
        · intro j hj
          rcases Nat.lt_or_ge j m with h | h
          · rw [hx'm j h.le, hx'm (j+1) h]; exact hP.2.2.1 j h
          · rw [show j = m by omega, hx'y, hx'm m le_rfl, hxm]; exact hokz
        · intro h1
          have hm0 : m = 0 := by omega
          have hz' : z = p := by rw [← hxm, hm0]; exact hP.1
          rw [show (1 : ℕ) = m + 1 by omega, hx'y]
          refine ⟨fun h => hab' ⟨hz', Or.inl h⟩, fun h => hab' ⟨hz', Or.inr h⟩⟩
      have hc' : cost (m+1) x' = cost m x + sg (y - z) := by
        simp only [hcost]
        rw [Finset.sum_range_succ, hx'y, hx'm m le_rfl, hxm]
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        have := Finset.mem_range.mp hj
        rw [hx'm j this.le, hx'm (j+1) this]
      have hmem : θ - κ0 * cost (m+1) x' ∈ Sz y := Or.inr ⟨m+1, x', hP', hx'y, rfl⟩
      have := le_csSup (hSbdd y hy) hmem
      rw [hc'] at this
      show θ - κ0 * cost m x ≤ μ y + κ0 * sg (y - z)
      nlinarith
  -- ### posun F a separace
  have hokne : ∀ u v, ok (v - u) → u ≠ v := fun u v h e => by
    have h0 := h.1; rw [e, sub_self, inner_zero_left] at h0; exact lt_irrefl _ h0
  have hsq_lt : ∀ t : ℝ, 0 ≤ t → t ^ 2 < D ^ 2 → t < D := fun t ht h => by
    by_contra h'; push Not at h'
    have := mul_le_mul h' h' hD0.le ht; nlinarith
  have hsq_gt : ∀ t : ℝ, 0 ≤ t → 1 < t ^ 2 → 1 < t := fun t ht h => by
    by_contra h'; push Not at h'
    have := mul_le_mul h' h' ht zero_le_one; nlinarith
  set F : ℝ² → ℝ² := fun z => z + (μ z / s2) • w with hF
  have hFV : ∀ y ∈ V, y ≠ p → F y = y := fun y hy hyp => by
    simp only [hF, hμV y hy hyp, zero_div, zero_smul, add_zero]
  have hFp : F p = p + (θ / s2) • w := by simp only [hF, hμp]
  have hFdiff : ∀ z y, F y - F z = (y - z) - ((μ z - μ y) / s2) • w := by
    intro z y; simp only [hF, sub_div, sub_smul]; abel
  have hconepos : ∀ y ∈ A, y ≠ p → 0 < ⟪y - p, w⟫_ℝ := by
    intro y hy hyp
    have h1 := hcone y hy hyp
    have h2 : 0 < ‖y - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyp)
    have h3 : 0 < ‖y - p‖ * s2 / 2 := by positivity
    linarith
  have hori : ∀ z ∈ A, (z = p ∨ z ∈ X) → ∀ y ∈ A, y ≠ p → ok (y - z) →
      ¬(z = p ∧ (y = a ∨ y = b)) → 1 < dist (F z) (F y) := by
    intro z hz hzX y hy hyp hokz hab'
    have hfar1 : 1 < ‖y - z‖ := by
      rw [← dist_eq_norm, dist_comm]
      rcases hzX with h | h
      · rw [h]
        exact hpfar y hy hyp (fun h' => hab' ⟨h, Or.inl h'⟩) (fun h' => hab' ⟨h, Or.inr h'⟩)
      · exact hXfar z h y hy (hokne z y hokz)
    have hpos := sig_pos (y - z) w hspos hfar1 hokz.1 hokz.2
    have hst := hμstep z hz hzX y hy hyp hokz hab'
    rw [dist_comm, dist_eq_norm, hFdiff]
    apply sep_step (y - z) w _ hspos hokz.2
    rw [← hs2def, div_mul_cancel₀ _ hs2pos.ne']
    show μ z - μ y < sg (y - z)
    have : κ0 * sg (y - z) < sg (y - z) := by
      have := mul_lt_mul_of_pos_right hκ01 hpos; linarith
    linarith
  have htrans : ∀ z y, s < |((y - z) 0 * w 1 - (y - z) 1 * w 0 : ℝ)| → 1 < dist (F z) (F y) := by
    intro z y h
    rw [dist_comm, dist_eq_norm, hFdiff]
    exact sep_trans (y - z) w _ hspos h
  have hXp : ∀ x ∈ X, x ≠ p := fun x hx h => hXnV x hx (h ▸ hpV)
  have hXab : ∀ x ∈ X, ¬(p = p ∧ (x = a ∨ x = b)) := by
    rintro x hx ⟨-, h | h⟩
    · exact hXnV x hx (h ▸ haV)
    · exact hXnV x hx (h ▸ hbV)
  have hi1 : ∀ x ∈ X, 1 < dist (F p) (F x) := by
    intro x hx
    by_cases ht : s < |((x - p) 0 * w 1 - (x - p) 1 * w 0 : ℝ)|
    · exact htrans p x ht
    push Not at ht
    exact hori p hpA (Or.inl rfl) x (hXA x hx) (hXp x hx)
      ⟨hconepos x (hXA x hx) (hXp x hx), ht⟩ (hXab x hx)
  have hi2 : ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → 1 < dist (F x) (F x') := by
    intro x hx x' hx' hne
    by_cases ht : s < |((x' - x) 0 * w 1 - (x' - x) 1 * w 0 : ℝ)|
    · exact htrans x x' ht
    push Not at ht
    have hfar := hXfar x hx x' (hXA x' hx') hne
    rcases lt_trichotomy (⟪x' - x, w⟫_ℝ) 0 with h | h | h
    · have e : ((x - x') 0 * w 1 - (x - x') 1 * w 0 : ℝ) = - ((x' - x) 0 * w 1 - (x' - x) 1 * w 0 : ℝ) := by simp only [sub0, sub1]; ring
      have hok' : ok (x - x') := by
        refine ⟨?_, ?_⟩
        · rw [← neg_sub, inner_neg_left]; linarith
        · rw [e, abs_neg]; exact ht
      rw [dist_comm]
      exact hori x' (hXA x' hx') (Or.inr hx') x (hXA x hx) (hXp x hx) hok'
        (fun h => hXp x' hx' h.1)
    · exfalso
      have hid := key_id (x' - x) w 0
      rw [← hsdef] at hid
      simp only [zero_smul, sub_zero, zero_mul, h] at hid
      have h1 : 1 < ‖x' - x‖ := by rw [← dist_eq_norm, dist_comm]; exact hfar
      have hk2 : (((x' - x) 0 * w 1 - (x' - x) 1 * w 0 : ℝ)) ^ 2 ≤ s ^ 2 := by
        have := abs_le.mp ht; nlinarith [abs_nonneg (((x' - x) 0 * w 1 - (x' - x) 1 * w 0 : ℝ))]
      have : 1 < ‖x' - x‖ ^ 2 := by nlinarith
      nlinarith
    · exact hori x (hXA x hx) (Or.inr hx) x' (hXA x' hx') (hXp x' hx') ⟨h, ht⟩
        (fun h => hXp x hx h.1)
  have hi3 : ∀ x ∈ X, ∀ y ∈ V, y ≠ p → 1 < dist (F x) y := by
    intro x hx y hy hyp
    have hxy : x ≠ y := fun h => hXnV x hx (h ▸ hy)
    have hfar := hXfar x hx y (hVA hy) hxy
    rw [← hFV y hy hyp]
    by_cases ht : s < |((y - x) 0 * w 1 - (y - x) 1 * w 0 : ℝ)|
    · exact htrans x y ht
    push Not at ht
    rcases lt_or_ge 0 ⟪y - x, w⟫_ℝ with h | h
    · exact hori x (hXA x hx) (Or.inr hx) y (hVA hy) hyp ⟨h, ht⟩ (fun h => hXp x hx h.1)
    · rw [dist_comm, dist_eq_norm, hFdiff, hμV y hy hyp, sub_zero]
      have := sep_behind (y - x) w (μ x / s2) hspos h (div_nonneg (hμ0 x (hXA x hx)) hs2pos.le)
      have h1 : 1 < ‖y - x‖ := by rw [← dist_eq_norm, dist_comm]; exact hfar
      linarith
  have hlam : 1 < θ / s2 := by rw [one_lt_div hs2pos]; exact hθ1
  have hi4 : ∀ y ∈ V, y ≠ p → 1 < dist (F p) y := by
    intro y hy hyp
    by_cases hyab : y = a ∨ y = b
    · have hn1 : ‖y - p‖ = 1 := by rcases hyab with rfl | rfl; exacts [hna1, hnb1]
      have hin : ⟪y - p, w⟫_ℝ = s2 / 2 := by rcases hyab with rfl | rfl; exacts [hia, hib]
      rw [hFp, dist_eq_norm, show p + (θ / s2) • w - y = -(y - p) + (θ / s2) • w by abel]
      have e : ‖-(y - p) + (θ / s2) • w‖ ^ 2 = 1 + (θ / s2) * s2 * (θ / s2 - 1) := by
        rw [norm_add_sq_real, norm_neg, hn1, inner_neg_left, real_inner_smul_right, hin,
          norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, ← hs2def]
        ring
      apply hsq_gt _ (norm_nonneg _)
      rw [e]
      have : 0 < (θ / s2) * s2 * (θ / s2 - 1) := by
        have := mul_pos (mul_pos (by linarith : (0:ℝ) < θ / s2) hs2pos) (by linarith : 0 < θ / s2 - 1)
        exact this
      linarith
    push Not at hyab
    rw [← hFV y hy hyp]
    by_cases ht : s < |((y - p) 0 * w 1 - (y - p) 1 * w 0 : ℝ)|
    · exact htrans p y ht
    push Not at ht
    exact hori p hpA (Or.inl rfl) y (hVA hy) hyp ⟨hconepos y (hVA hy) hyp, ht⟩
      (fun h => by rcases h.2 with h' | h'; exacts [hyab.1 h', hyab.2 h'])
  -- ### průměr
  have hFleft : ∀ x ∈ X, ∀ j, 0 < ((c (j+1) - c j) 0 * (F x - c j) 1 - (c (j+1) - c j) 1 * (F x - c j) 0 : ℝ) := by
    intro x hx j
    have hd := hXdepth x hx j
    have hcrw := abs_cr_le (c (j+1) - c j) w (hu j)
    rw [← hsdef] at hcrw
    have e : ((c (j+1) - c j) 0 * (F x - c j) 1 - (c (j+1) - c j) 1 * (F x - c j) 0 : ℝ) =
        ((c (j+1) - c j) 0 * (x - c j) 1 - (c (j+1) - c j) 1 * (x - c j) 0 : ℝ) + (μ x / s2) * ((c (j+1) - c j) 0 * w 1 - (c (j+1) - c j) 1 * w 0 : ℝ) := by
      simp only [hF, sub0, sub1, add0, add1, smul0, smul1]; ring
    rw [e]
    have hl0 : 0 ≤ μ x / s2 := div_nonneg (hμ0 x (hXA x hx)) hs2pos.le
    have hl1 : μ x / s2 * s ≤ 1 / 4 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hs2pos]
      have := mul_le_mul_of_nonneg_right ((hμθ x (hXA x hx)).trans hθ4) hspos.le
      nlinarith
    have h2 := mul_le_mul_of_nonneg_left (abs_le.mp hcrw).1 hl0
    nlinarith
  have hFconv : ∀ x ∈ X, F x ∈ convexHull ℝ (A : Set ℝ²) := fun x hx =>
    convexHull_mono (by exact_mod_cast hVA)
      (conv_mem c N hper hu hturn hNpos V himg _ (fun j => (hFleft x hx j).le))
  have hFD : ∀ x ∈ X, ∀ y ∈ convexHull ℝ (A : Set ℝ²), dist (F x) y < D := by
    intro x hx y hy
    rw [hDd]
    exact lt_diam c N hper hu hturn hNpos A V hVA himg (hDd ▸ hD0) _ (hFleft x hx) y hy
  have hi8 : ∀ y ∈ A, y ≠ p → dist (F p) (F y) < D := by
    intro y hy hyp
    have hμy0 := hμ0 y hy
    have hμyθ := hμθ y hy
    set l := (θ - μ y) / s2 with hl
    have hl0 : 0 ≤ l := div_nonneg (by linarith) hs2pos.le
    have hlθ : l ≤ θ / s2 := div_le_div_of_nonneg_right (by linarith) hs2pos.le
    have hdiff : F p - F y = -(y - p) + l • w := by
      rw [hFp]; simp only [hF, hl, sub_div, sub_smul]; abel
    have hcy := hcone y hy hyp
    have hsq : ‖F p - F y‖ ^ 2 = ‖y - p‖ ^ 2 - 2 * l * ⟪y - p, w⟫_ℝ + l ^ 2 * s2 := by
      rw [hdiff, norm_add_sq_real, norm_neg, inner_neg_left, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg hl0, mul_pow, ← hs2def]
      ring
    rw [dist_eq_norm]
    apply hsq_lt _ (norm_nonneg _)
    by_cases hyab : y = a ∨ y = b
    · have hyV : y ∈ V := by rcases hyab with rfl | rfl; exacts [haV, hbV]
      have hn1 : ‖y - p‖ = 1 := by rcases hyab with rfl | rfl; exacts [hna1, hnb1]
      have hin : ⟪y - p, w⟫_ℝ = s2 / 2 := by rcases hyab with rfl | rfl; exacts [hia, hib]
      have hl' : l = θ / s2 := by rw [hl, hμV y hyV hyp, sub_zero]
      have hθθ : θ * θ ≤ s / 4 * (s / 4) := mul_le_mul hθ4 hθ4 hθpos.le (by positivity)
      have h16 : l ^ 2 * s2 ≤ 1 / 16 := by
        rw [hl', div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_right hθθ hs2pos.le
        nlinarith
      rw [hsq, hn1, hin]
      have : 0 ≤ l * s2 := mul_nonneg hl0 hs2pos.le
      nlinarith
    push Not at hyab
    have hm := hm0 y hy hyp hyab.1 hyab.2
    have hpy : m0 ≤ ‖y - p‖ := by rw [← dist_eq_norm, dist_comm]; exact hm
    have hlm : l < ‖y - p‖ := by
      refine lt_of_le_of_lt hlθ ?_
      rw [div_lt_iff₀ hs2pos]
      have := mul_le_mul_of_nonneg_left hpy hs2pos.le
      linarith
    have hle : ‖F p - F y‖ ^ 2 ≤ ‖y - p‖ ^ 2 - l * s2 * (‖y - p‖ - l) := by
      rw [hsq]; nlinarith
    have hDy : ‖y - p‖ ≤ D := by rw [← dist_eq_norm]; exact hdle y hy p hpA
    by_cases hyV : y ∈ V
    · have hl' : l = θ / s2 := by rw [hl, hμV y hyV hyp, sub_zero]
      have hlp : 0 < l := by rw [hl']; positivity
      have hlpos : 0 < l * s2 * (‖y - p‖ - l) := mul_pos (mul_pos hlp hs2pos) (by linarith)
      nlinarith [norm_nonneg (y - p)]
    · have hyX : y ∈ X := Finset.mem_sdiff.mpr ⟨hy, hyV⟩
      have hlt : ‖y - p‖ < D := by rw [← dist_eq_norm]; exact hXD y hyX p hpA
      have : 0 ≤ l * s2 * (‖y - p‖ - l) :=
        mul_nonneg (mul_nonneg hl0 hs2pos.le) (by linarith)
      nlinarith [norm_nonneg (y - p)]
  -- ### pop se S = {p}
  set T := insert (F p) (X.image F) with hT
  have hFinj : Set.InjOn F X := fun x hx x' hx' h => by
    by_contra hne
    have := hi2 x hx x' hx' hne; rw [h, dist_self] at this; norm_num at this
  have hFpnot : F p ∉ X.image F := by
    intro h; obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp h
    have := hi1 x hx; rw [hxe, dist_self] at this; norm_num at this
  have hTcard : T.card = (A \ V).card + ({p} : Finset ℝ²).card := by
    rw [hT, Finset.card_insert_of_notMem hFpnot, Finset.card_image_of_injOn hFinj,
      Finset.card_singleton]
  apply hpop
  refine ⟨{p}, ?_, Finset.singleton_nonempty p, T, hTcard, ?_, ?_, ?_⟩
  · rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.singleton_subset_iff.mpr hpV, fun h => hap ?_⟩
    have : a ∈ ({p} : Finset ℝ²) := h ▸ haV
    simpa using this
  · intro u hu v hv huv
    rw [hT, Finset.mem_insert, Finset.mem_image] at hu hv
    rcases hu with rfl | ⟨x, hx, rfl⟩ <;> rcases hv with rfl | ⟨x', hx', rfl⟩
    · exact absurd rfl huv
    · exact (hi1 x' hx').le
    · rw [dist_comm]; exact (hi1 x hx).le
    · exact (hi2 x hx x' hx' (fun h => huv (h ▸ rfl))).le
  · intro u hu v hv
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hv
    rw [hT, Finset.mem_insert, Finset.mem_image] at hu
    rcases hu with rfl | ⟨x, hx, rfl⟩
    · exact hi4 v hv.1 hv.2
    · exact hi3 x hx v hv.1 hv.2
  · intro u hu v hv
    rw [hT, Finset.mem_insert, Finset.mem_image] at hu
    rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton, hT, Finset.mem_insert,
      Finset.mem_image] at hv
    rcases hu with rfl | ⟨x, hx, rfl⟩
    · rcases hv with ⟨hvV, hvp⟩ | rfl | ⟨x', hx', rfl⟩
      · rw [← hFV v hvV hvp]; exact hi8 v (hVA hvV) hvp
      · rw [dist_self]; exact hD0
      · exact hi8 x' (hXA x' hx') (hXp x' hx')
    · rcases hv with ⟨hvV, hvp⟩ | rfl | ⟨x', hx', rfl⟩
      · exact hFD x hx v (subset_convexHull ℝ _ (hVA hvV))
      · rw [dist_comm]; exact hi8 x (hXA x hx) (hXp x hx)
      · exact hFD x hx _ (hFconv x' hx')

end TCesta

theorem OMA.solution : OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  have hev : ∀ᶠ n : ℕ in atTop, ((10:ℝ) ^ 12 + 1) ^ 2 ≤ (n : ℝ) := by
    filter_upwards [eventually_ge_atTop ⌈((10:ℝ) ^ 12 + 1) ^ 2⌉₊] with n hn
    exact Nat.ceil_le.mp hn
  filter_upwards [hev] with n hn
  intro A hcard
  dsimp only
  intro hsep hunit hV1 hpop c hc
  obtain ⟨hper, himg, hside, hlo, hsm, -, hcons⟩ := hc
  have hAne : A.Nonempty := by
    rw [← Finset.card_pos, hcard]; exact_mod_cast (show (0:ℝ) < n by nlinarith)
  have hiso := OMA.R_Erdos99_erdos_99_R3.isodiametric_disk_packing_lower_bound A hAne hsep
  rw [hcard] at hiso
  have hsq : (10:ℝ) ^ 12 + 1 ≤ √(n : ℝ) :=
    (Real.sqrt_sq (by positivity)).symm.le.trans (Real.sqrt_le_sqrt hn)
  have hD : (10:ℝ) ^ 12 ≤ diam (A : Set ℝ²) := by linarith
  have h0 : (0:ℝ) ≤ π * diam (A : Set ℝ²) - 1 := by nlinarith [Real.pi_gt_three]
  have hN := Nat.cast_pos.mp (h0.trans_lt hV1)
  intro i
  exact TCesta.core A _ rfl hD _ rfl hsep hunit hN hpop c hper himg hside hlo hsm hcons i
