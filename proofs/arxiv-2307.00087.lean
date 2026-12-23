import OMAStatements.S_arxiv_2307_00087
/- References:
Jaume Llibre, Douglas D. Novaes, and Claudia Valls. Existence of a cylinder foliated by periodic orbits in the generalized Chazy differential equation (2023), arXiv:2307.00087. https://arxiv.org/abs/2307.00087
Mathlib, Picard–Lindelöf existence and Grönwall dependence for ODEs. https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/ODE/PicardLindelof.html
The inward derivative comparison adapts the corresponding Lean argument in proofs/mo-485056.lean.
-/


open Set MeasureTheory
open scoped NNReal

namespace OMA.Chazy

def segment : Set ℝ := Icc (-1) 1

def position (s : ℝ) : ℝ := 1 - s ^ 2

lemma segment_zero : (0 : ℝ) ∈ segment := by norm_num [segment]

lemma abs_le_one {s : ℝ} (hs : s ∈ segment) : |s| ≤ 1 :=
  abs_le.mpr ⟨hs.1, hs.2⟩

lemma position_mem {s : ℝ} (hs : s ∈ segment) : position s ∈ Icc (0 : ℝ) 1 := by
  have h := abs_le_one hs
  have hsq : |s| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hsq
  exact ⟨by unfold position; linarith, by unfold position; nlinarith⟩

lemma position_pos {s : ℝ} (hs : s ∈ Ioo (-1) 1) : 0 < position s := by
  unfold position
  nlinarith [mul_pos (show 0 < 1 - s by linarith [hs.2])
    (show 0 < 1 + s by linarith [hs.1])]

noncomputable def cutoff (δ M s u : ℝ) : ℝ :=
  max ((δ * |s|) ^ 2) (s ^ 2 + position s * min u M)

noncomputable def rhs (q : ℕ) (δ M d s u : ℝ) : ℝ :=
  -(4 * d) * (position s ^ (q - 1) * (|s| * Real.sqrt (cutoff δ M s u)))

lemma cutoff_nonneg (δ M s u : ℝ) : 0 ≤ cutoff δ M s u :=
  (sq_nonneg _).trans (le_max_left _ _)

lemma cutoff_lip {δ M s : ℝ} (hs : s ∈ segment) (hδ : 0 < δ) (u v : ℝ) :
    |(|s| * Real.sqrt (cutoff δ M s u) - |s| * Real.sqrt (cutoff δ M s v))| ≤
      (1 / δ) * |u - v| := by
  by_cases hz : s = 0
  · simp only [hz, abs_zero, zero_mul, sub_self]
    exact mul_nonneg (div_nonneg zero_le_one hδ.le) (abs_nonneg _)
  have hs0 : 0 < |s| := abs_pos.mpr hz
  let a := Real.sqrt (cutoff δ M s u)
  let b := Real.sqrt (cutoff δ M s v)
  have ha : δ * |s| ≤ a := by
    rw [← Real.sqrt_sq (mul_nonneg hδ.le (abs_nonneg _))]
    exact Real.sqrt_le_sqrt (le_max_left _ _)
  have hb : δ * |s| ≤ b := by
    rw [← Real.sqrt_sq (mul_nonneg hδ.le (abs_nonneg _))]
    exact Real.sqrt_le_sqrt (le_max_left _ _)
  have he : |a ^ 2 - b ^ 2| ≤ |u - v| := by
    dsimp [a, b]
    rw [Real.sq_sqrt (cutoff_nonneg δ M s u), Real.sq_sqrt (cutoff_nonneg δ M s v)]
    unfold cutoff
    calc
      _ ≤ |(s ^ 2 + position s * min u M) - (s ^ 2 + position s * min v M)| := by
        simpa only [max_comm ((δ * |s|) ^ 2)] using
          (abs_max_sub_max_le_abs (s ^ 2 + position s * min u M)
            (s ^ 2 + position s * min v M) ((δ * |s|) ^ 2))
      _ = position s * |min u M - min v M| := by
        rw [show s ^ 2 + position s * min u M - (s ^ 2 + position s * min v M) =
          position s * (min u M - min v M) by ring, abs_mul, abs_of_nonneg (position_mem hs).1]
      _ ≤ |u - v| := by
        refine (mul_le_of_le_one_left (abs_nonneg _) (position_mem hs).2).trans ?_
        have hneg (a : ℝ) : max (-a) (-M) = -(min a M) := by
          by_cases ha : a ≤ M
          · rw [min_eq_left ha, max_eq_left (neg_le_neg ha)]
          · rw [min_eq_right (le_of_not_ge ha), max_eq_right (neg_le_neg (le_of_not_ge ha))]
        simpa only [hneg, neg_sub_neg, abs_sub_comm] using
          abs_max_sub_max_le_abs (-u) (-v) (-M)
  have hab : 0 ≤ a + b := by positivity
  rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul, abs_of_nonneg hab] at he
  rw [← mul_sub, abs_mul, abs_abs, div_mul_eq_mul_div, one_mul, le_div_iff₀ hδ]
  calc
    |s| * |a - b| * δ = |a - b| * (δ * |s|) := by ring
    _ ≤ |a - b| * (a + b) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      linarith [mul_nonneg hδ.le (abs_nonneg s)]
    _ ≤ |u - v| := he

lemma rhs_lip (q : ℕ) {δ M D d s : ℝ} (hs : s ∈ segment) (hδ : 0 < δ)
    (hd : d ∈ Icc 0 D) :
    LipschitzWith ⟨4 * D * (1 / δ),
      mul_nonneg (mul_nonneg (by norm_num) (hd.1.trans hd.2))
        (div_nonneg zero_le_one hδ.le)⟩ (rhs q δ M d s) := by
  have hD : 0 ≤ D := hd.1.trans hd.2
  refine LipschitzWith.of_dist_le_mul fun u v => ?_
  let a := |s| * Real.sqrt (cutoff δ M s u)
  let b := |s| * Real.sqrt (cutoff δ M s v)
  let p := position s ^ (q - 1)
  change |-(4 * d) * (p * a) - -(4 * d) * (p * b)| ≤ 4 * D * (1 / δ) * |u - v|
  rw [show -(4 * d) * (p * a) - -(4 * d) * (p * b) =
    -(4 * d * p) * (a - b) by ring, abs_mul, abs_neg,
    abs_of_nonneg (mul_nonneg (by linarith [hd.1]) (pow_nonneg (position_mem hs).1 _))]
  calc
    _ ≤ 4 * D * |a - b| := by
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      exact (mul_le_of_le_one_right (by linarith [hd.1]) (pow_le_one₀ (position_mem hs).1
        (position_mem hs).2)).trans (by linarith [hd.2])
    _ ≤ _ := by
      rw [mul_assoc (4 * D)]
      exact mul_le_mul_of_nonneg_left (cutoff_lip hs hδ u v) (by positivity)

lemma cutoff_bound {δ B s u : ℝ} (hs : s ∈ segment)
    (hδ : δ ∈ Icc 0 1) (hB : 0 ≤ B) :
    Real.sqrt (cutoff δ (B ^ 2) s u) ≤ B + 1 := by
  have h := abs_le_one hs
  have hsq : s ^ 2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [← Real.sqrt_sq (show 0 ≤ B + 1 by linarith)]
  apply Real.sqrt_le_sqrt
  apply max_le
  · have hprod : δ * |s| ≤ 1 := (mul_le_of_le_one_right hδ.1 h).trans hδ.2
    calc
      _ ≤ 1 ^ 2 := pow_le_pow_left₀ (mul_nonneg hδ.1 (abs_nonneg _)) hprod _
      _ ≤ _ := by nlinarith
  · have hmul : position s * min u (B ^ 2) ≤ B ^ 2 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (position_mem hs).1).trans
        (mul_le_of_le_one_left (sq_nonneg _) (position_mem hs).2)
    nlinarith

lemma rhs_bound (q : ℕ) {δ B D d s u : ℝ} (hs : s ∈ segment) (hδ : δ ∈ Icc 0 1)
    (hB : 0 ≤ B) (hd : d ∈ Icc 0 D) :
    ‖rhs q δ (B ^ 2) d s u‖ ≤ 4 * D * (B + 1) := by
  simp only [Real.norm_eq_abs, rhs, abs_mul, abs_neg, abs_abs,
    abs_of_nonneg (show 0 ≤ (4 : ℝ) by norm_num), abs_of_nonneg hd.1,
    abs_of_nonneg (pow_nonneg (position_mem hs).1 _), abs_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_mul (show 4 * d ≤ 4 * D by linarith [hd.2]) _
    (mul_nonneg (pow_nonneg (position_mem hs).1 _)
      (mul_nonneg (abs_nonneg s) (Real.sqrt_nonneg _))) (by linarith [hd.1, hd.2])
  exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg s) (Real.sqrt_nonneg (cutoff δ (B ^ 2) s u)))
    (pow_le_one₀ (position_mem hs).1 (position_mem hs).2)).trans
    ((mul_le_of_le_one_left (Real.sqrt_nonneg _) (abs_le_one hs)).trans
      (cutoff_bound hs hδ hB))

lemma inward_nonneg {f f' : ℝ → ℝ} (h₀ : 0 ≤ f 0)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Icc 0 1) t)
    (hin : ∀ t ∈ Ioo (0 : ℝ) 1, f t < 0 → 0 ≤ f' t) :
    ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f t := by
  intro t ht
  by_contra! hneg
  let good := Icc 0 t ∩ f ⁻¹' Ici 0
  have hc : ContinuousOn f (Icc 0 1) := fun u hu => (hd u hu).continuousWithinAt
  have hsub : Icc 0 t ⊆ Icc (0 : ℝ) 1 := fun _ hu => ⟨hu.1, hu.2.trans ht.2⟩
  have hclosed : IsClosed good :=
    (hc.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hcomp : IsCompact good := by
    have hi : IsCompact (Icc 0 t ∩ good) := isCompact_Icc.inter_right hclosed
    rwa [inter_eq_right.mpr (show good ⊆ Icc 0 t from inter_subset_left)] at hi
  obtain ⟨a, ha, hgreat⟩ := hcomp.exists_isGreatest ⟨0, ⟨le_rfl, ht.1⟩, h₀⟩
  have hsub' : Icc a t ⊆ Icc (0 : ℝ) 1 := fun _ hu => hsub ⟨ha.1.1.trans hu.1, hu.2⟩
  have hm : MonotoneOn f (Icc a t) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a t) (hc.mono hsub')
    · intro u hu
      exact (hd u (hsub' (interior_subset hu))).mono (interior_subset.trans hsub')
    · intro u hu
      rw [interior_Icc] at hu
      apply hin u ⟨ha.1.1.trans_lt hu.1, hu.2.trans_le ht.2⟩
      by_contra! hn
      exact hu.1.not_ge (hgreat ⟨⟨ha.1.1.trans hu.1.le, hu.2.le⟩, hn⟩)
  exact hneg.not_ge (ha.2.trans (hm ⟨le_rfl, ha.1.2⟩ ⟨ha.1.2, le_rfl⟩ ha.1.2))

noncomputable def squareSpeed (u : ℝ → ℝ) (s : ℝ) : ℝ :=
  s ^ 2 + position s * u s

noncomputable def shootField (q : ℕ) (d : ℝ) (u : ℝ → ℝ) (s : ℝ) : ℝ :=
  -(4 * d) * (position s ^ (q - 1) * (|s| * Real.sqrt (squareSpeed u s)))

lemma neg_mem_segment {s : ℝ} (hs : s ∈ segment) : -s ∈ segment :=
  ⟨by linarith [hs.2], by linarith [hs.1]⟩

lemma pos_sub_segment : Icc (0 : ℝ) 1 ⊆ segment :=
  fun _ hs => ⟨by linarith [hs.1], hs.2⟩

lemma interior_segment : interior segment = Ioo (-1 : ℝ) 1 := interior_Icc

lemma aux_solution (q : ℕ) {D : ℝ} (hD : 0 < D) :
    ∃ δ B : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < B ∧ 4 * D * δ ≤ 1 ∧ 4 * D * (B + 1) ≤ B ^ 2 ∧
      ∀ d ∈ Icc 0 D, ∃ u : ℝ → ℝ, u 0 = 0 ∧
        ∀ s ∈ segment, HasDerivWithinAt u (rhs q δ (B ^ 2) d s (u s)) segment s := by
  let δ := 1 / (4 * (D + 1))
  let B := 8 * (D + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 / 2 := by
    dsimp [δ]
    apply (div_le_div_iff₀ (by positivity : 0 < 4 * (D + 1)) (by norm_num : (0 : ℝ) < 2)).2
    linarith
  have hB : 0 < B := by dsimp [B]; positivity
  have hDδ : 4 * D * δ ≤ 1 := by
    dsimp [δ]
    rw [mul_one_div, div_le_one (by positivity : 0 < 4 * (D + 1))]
    linarith
  have hBD : 4 * D * (B + 1) ≤ B ^ 2 := by
    dsimp [B]
    nlinarith
  refine ⟨δ, B, hδ, hδ1, hB, hDδ, hBD, ?_⟩
  intro d hd
  let init : segment := ⟨0, segment_zero⟩
  let L : ℝ≥0 := ⟨4 * D * (B + 1), by positivity⟩
  let K : ℝ≥0 := ⟨4 * D * (1 / δ), by positivity⟩
  have hPic : IsPicardLindelof (rhs q δ (B ^ 2) d) init 0 ⟨B ^ 2, sq_nonneg _⟩ 0 L K := by
    refine ⟨fun t ht => (rhs_lip q ht hδ hd).lipschitzOnWith, ?_, ?_, ?_⟩
    · intro u _
      apply Continuous.continuousOn
      unfold rhs cutoff position
      fun_prop
    · intro t ht u _
      exact rhs_bound q ht ⟨hδ.le, hδ1.trans (by norm_num)⟩ hB.le hd
    · change 4 * D * (B + 1) * max (1 - (0 : ℝ)) (0 - (-1)) ≤ B ^ 2 - 0
      simp only [sub_zero, zero_sub, neg_neg, max_self, mul_one]
      exact hBD
  exact hPic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

lemma clear_cutoff {q : ℕ} {δ B D d : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hB : 0 < B) (hBD : 4 * D * (B + 1) ≤ B ^ 2)
    (hDδ : 4 * D * δ ≤ 1) (hd : d ∈ Icc 0 D)
    {u : ℝ → ℝ} (hu₀ : u 0 = 0)
    (hu : ∀ s ∈ segment, HasDerivWithinAt u (rhs q δ (B ^ 2) d s (u s)) segment s) :
    (∀ s ∈ segment, (δ * |s|) ^ 2 ≤ squareSpeed u s) ∧
      ∀ s ∈ segment, HasDerivWithinAt u (shootField q d u s) segment s := by
  have hD : 0 ≤ D := hd.1.trans hd.2
  have hc : ContinuousOn u segment := fun t ht => (hu t ht).continuousWithinAt
  have hub : ∀ s ∈ segment, u s ≤ B ^ 2 := by
    intro s hs
    have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
      hu (fun t ht => rhs_bound q ht ⟨hδ.le, hδ1.trans (by norm_num)⟩ hB.le hd)
      (convex_Icc _ _) segment_zero hs
    rw [hu₀, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hh
    exact (le_abs_self _).trans (hh.trans ((mul_le_of_le_one_right (by positivity : 0 ≤ 4 * D * (B + 1))
      (abs_le_one hs)).trans hBD))
  have hu_antitone : AntitoneOn u segment := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hc
    · intro t ht
      exact (hu t (interior_subset ht)).mono interior_subset
    · intro t ht
      have hpos := (position_mem (interior_subset ht)).1
      unfold rhs
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hd.1])
        (mul_nonneg (pow_nonneg hpos _) (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)))
  have hsmall : ∀ s ∈ segment, 0 ≤ s → u s ≤ 0 := fun s hs hs0 =>
    (hu_antitone segment_zero hs hs0).trans_eq hu₀
  have hlarge : ∀ s ∈ segment, s ≤ 0 → 0 ≤ u s := fun s hs hs0 =>
    hu₀.symm.trans_le (hu_antitone hs segment_zero hs0)
  let f := fun s => squareSpeed u s - δ ^ 2 * s ^ 2
  let f' := fun s => 2 * s - 2 * s * u s + position s * rhs q δ (B ^ 2) d s (u s) -
    δ ^ 2 * (2 * s)
  have hf' (s : ℝ) (hs : s ∈ segment) : HasDerivWithinAt f (f' s) segment s := by
    have hsq : HasDerivWithinAt (fun s : ℝ => s ^ 2) (2 * s) segment s := by
      simpa using ((hasDerivAt_id s).fun_pow 2).hasDerivWithinAt (s := segment)
    have hp : HasDerivWithinAt position (-(2 * s)) segment s := hsq.const_sub 1
    have hh := (hsq.add (hp.mul (hu s hs))).sub (hsq.const_mul (δ ^ 2))
    have he : f' s = 2 * s + (-(2 * s) * u s +
        position s * rhs q δ (B ^ 2) d s (u s)) - δ ^ 2 * (2 * s) := by
      dsimp [f']
      ring
    rw [he]
    exact hh
  have hfloor : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ f s := by
    apply inward_nonneg (by norm_num [f, squareSpeed, hu₀, position])
      (fun s hs => (hf' s (pos_sub_segment hs)).mono pos_sub_segment)
    intro s hs hf
    have hs' := pos_sub_segment (show s ∈ Icc (0 : ℝ) 1 from ⟨hs.1.le, hs.2.le⟩)
    have hup := hsmall s hs' hs.1.le
    have hδsq : δ ^ 2 ≤ 1 / 4 := by
      have hh := mul_nonneg (show 0 ≤ 1 / 2 - δ by linarith) (show 0 ≤ 1 / 2 + δ by linarith)
      nlinarith
    have hcut : cutoff δ (B ^ 2) s (u s) = (δ * s) ^ 2 := by
      unfold cutoff
      rw [abs_of_pos hs.1, min_eq_left (hub s hs')]
      apply max_eq_left
      change squareSpeed u s ≤ (δ * s) ^ 2
      change squareSpeed u s - δ ^ 2 * s ^ 2 < 0 at hf
      rw [mul_pow]
      linarith
    have hbound : 4 * d * δ * (s * s) * position s ^ (q - 1) * position s ≤ s := by
      have hD' : 4 * d * δ ≤ 1 :=
        (mul_le_mul_of_nonneg_right (by linarith [hd.2]) hδ.le).trans hDδ
      have h : 0 ≤ 4 * d * δ * (s * s) := by
        exact mul_nonneg (mul_nonneg (by linarith [hd.1]) hδ.le) (mul_self_nonneg s)
      have hp := position_mem hs'
      calc
        _ ≤ 4 * d * δ * (s * s) * position s ^ (q - 1) :=
          mul_le_of_le_one_right (mul_nonneg h (pow_nonneg hp.1 _)) hp.2
        _ ≤ 4 * d * δ * (s * s) :=
          mul_le_of_le_one_right h (pow_le_one₀ hp.1 hp.2)
        _ ≤ s * s := mul_le_of_le_one_left (mul_self_nonneg s) hD'
        _ ≤ s := mul_le_of_le_one_right hs.1.le hs.2.le
    change 0 ≤ f' s
    dsimp only [f', rhs]
    rw [hcut, Real.sqrt_sq (mul_nonneg hδ.le hs.1.le), abs_of_pos hs.1]
    nlinarith only [hs.1, hbound, mul_nonpos_of_nonneg_of_nonpos hs.1.le hup,
      mul_le_mul_of_nonneg_right hδsq hs.1.le]
  have hfloor' (s : ℝ) (hs : s ∈ segment) : (δ * |s|) ^ 2 ≤ squareSpeed u s := by
    rw [mul_pow, sq_abs]
    by_cases hz : 0 ≤ s
    · exact sub_nonneg.mp (hfloor s ⟨hz, hs.2⟩)
    · have hh := mul_nonneg (position_mem hs).1 (hlarge s hs (le_of_not_ge hz))
      change δ ^ 2 * s ^ 2 ≤ s ^ 2 + position s * u s
      refine (mul_le_of_le_one_left (sq_nonneg _) ?_).trans (le_add_of_nonneg_right hh)
      nlinarith [mul_nonneg (show 0 ≤ 1 - δ by linarith) (show 0 ≤ 1 + δ by linarith)]
  refine ⟨hfloor', fun s hs => ?_⟩
  have heq : cutoff δ (B ^ 2) s (u s) = squareSpeed u s := by
    unfold cutoff
    rw [min_eq_left (hub s hs)]
    exact max_eq_right (hfloor' s hs)
  simpa only [rhs, heq, shootField] using hu s hs

lemma endpoint_continuous (q : ℕ) {δ B D : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hB : 0 < B) (hD : 0 < D) (u : ℝ → ℝ → ℝ)
    (hu₀ : ∀ d ∈ Icc 0 D, u d 0 = 0)
    (hu : ∀ d ∈ Icc 0 D, ∀ s ∈ segment,
      HasDerivWithinAt (u d) (rhs q δ (B ^ 2) d s (u d s)) segment s)
    {e : ℝ} (he : e = 1 ∨ e = -1) :
    ContinuousOn (fun d => u d e) (Icc 0 D) := by
  let K : ℝ≥0 := ⟨4 * D * (1 / δ), by positivity⟩
  have hK : 0 < (K : ℝ) := by change 0 < 4 * D * (1 / δ); positivity
  let C := 4 * (B + 1)
  let L := C / (K : ℝ) * (Real.exp (K : ℝ) - 1)
  have hL : 0 ≤ L := by
    have hex := Real.one_le_exp_iff.mpr hK.le
    exact mul_nonneg (div_nonneg (by dsimp [C]; positivity) hK.le) (sub_nonneg.mpr hex)
  apply (show LipschitzOnWith (⟨L, hL⟩ : ℝ≥0) (fun d => u d e) (Icc 0 D) from ?_).continuousOn
  apply LipschitzOnWith.of_dist_le_mul
  intro d hd d' hd'
  let clip := fun t : ℝ => max (-1) (min 1 t)
  have hclip (t : ℝ) : clip t ∈ segment :=
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hclipeq (t : ℝ) (ht : t ∈ segment) : clip t = t := by
    dsimp [clip]
    rw [min_eq_right ht.2, max_eq_right ht.1]
  let v := fun d t x => e * rhs q δ (B ^ 2) d (e * clip t) x
  have hnorme : |e| = 1 := by rcases he with rfl | rfl <;> norm_num
  have hemem (t : ℝ) (ht : t ∈ segment) : e * t ∈ segment := by
    rcases he with rfl | rfl
    · simpa only [one_mul] using ht
    · simpa only [neg_one_mul] using neg_mem_segment ht
  have hvlip (t : ℝ) : LipschitzWith K (v d t) := by
    have hh := rhs_lip (M := B ^ 2) q (hemem _ (hclip t)) hδ hd
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simpa only [v, Real.dist_eq, ← mul_sub, abs_mul, hnorme, one_mul] using
      hh.dist_le_mul a b
  have hmap : MapsTo (fun t : ℝ => e * t) (Icc 0 1) segment :=
    fun t ht => hemem t (pos_sub_segment ht)
  have hvcont (a : ℝ) (ha : a ∈ Icc 0 D) :
      ContinuousOn (fun t => u a (e * t)) (Icc 0 1) :=
    (show ContinuousOn (u a) segment from fun t ht => (hu a ha t ht).continuousWithinAt).comp
      (by fun_prop) hmap
  have hvder (a : ℝ) (ha : a ∈ Icc 0 D) (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      HasDerivWithinAt (fun t => u a (e * t)) (v a t (u a (e * t))) (Ici t) t := by
    have hm : e * t ∈ Ioo (-1 : ℝ) 1 := by
      have ht0 := ht.1
      have ht1 := ht.2
      rcases he with rfl | rfl <;> constructor <;> linarith
    have hder := (hu a ha _ ⟨hm.1.le, hm.2.le⟩).hasDerivAt (Icc_mem_nhds hm.1 hm.2)
    have hc : HasDerivAt (fun t : ℝ => e * t) e t := by
      simpa only [mul_one, id_eq] using (hasDerivAt_id t).const_mul e
    have hf := (hder.comp t hc).hasDerivWithinAt (s := Ici t)
    have ht' := pos_sub_segment (show t ∈ Icc (0 : ℝ) 1 from ⟨ht.1, ht.2.le⟩)
    simpa only [v, hclipeq t ht', mul_comm e, Function.comp_def] using hf
  have hvbound (t : ℝ) (x : ℝ) : dist (v d' t x) (v d t x) ≤ C * dist d d' := by
    let s := e * clip t
    let speed := position s ^ (q - 1) * (|s| * Real.sqrt (cutoff δ (B ^ 2) s x))
    have hs := hemem _ (hclip t)
    have hh : |speed| ≤ B + 1 := by
      have hp := position_mem hs
      have hr := Real.sqrt_nonneg (cutoff δ (B ^ 2) s x)
      rw [abs_of_nonneg (mul_nonneg (pow_nonneg hp.1 _) (mul_nonneg (abs_nonneg _) hr))]
      exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) hr) (pow_le_one₀ hp.1 hp.2)).trans
        ((mul_le_of_le_one_left hr (abs_le_one hs)).trans (cutoff_bound hs ⟨hδ.le, hδ1⟩ hB.le))
    rw [Real.dist_eq, Real.dist_eq]
    change |e * (-(4 * d') * speed) - e * (-(4 * d) * speed)| ≤ C * |d - d'|
    rw [show e * (-(4 * d') * speed) - e * (-(4 * d) * speed) =
      (e * 4 * speed) * (d - d') by ring, abs_mul, abs_mul, abs_mul, hnorme, one_mul,
      abs_of_nonneg (show 0 ≤ (4 : ℝ) by norm_num)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num)) (abs_nonneg _)
  have hb := dist_le_of_approx_trajectories_ODE (v := v d) (K := K)
    (f := fun t => u d (e * t)) (g := fun t => u d' (e * t))
    (f' := fun t => v d t (u d (e * t))) (g' := fun t => v d' t (u d' (e * t)))
    (a := 0) (b := 1) (εf := 0) (εg := C * dist d d') (δ := 0)
    hvlip (hvcont d hd) (hvder d hd) (fun t _ => by simp)
    (hvcont d' hd') (hvder d' hd') (fun t _ => hvbound t _) (by simp [hu₀ d hd, hu₀ d' hd'])
    1 (by norm_num)
  simp only [mul_one, sub_zero, zero_add, gronwallBound, hK.ne', if_false, zero_mul] at hb
  refine hb.trans_eq ?_
  change C * dist d d' / (K : ℝ) * (Real.exp (K : ℝ) - 1) = L * dist d d'
  dsimp [L]
  ring

lemma choose_shot (q : ℕ) : ∃ (d δ : ℝ) (u : ℝ → ℝ),
    0 < d ∧ 0 < δ ∧ u 0 = 0 ∧ u (-1) + u 1 = 2 ∧
      (∀ s ∈ segment, (δ * |s|) ^ 2 ≤ squareSpeed u s) ∧
      ∀ s ∈ segment, HasDerivWithinAt u (shootField q d u s) segment s := by
  let η := (1 / 4 : ℝ) ^ (q - 1)
  let D := 256 / η
  have hη : 0 < η := by dsimp [η]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hDη : D * η = 256 := by dsimp [D]; exact div_mul_cancel₀ _ hη.ne'
  obtain ⟨δ, B, hδ, hδ1, hB, hDδ, hBD, haux⟩ := aux_solution q hD
  choose! u hu₀ hu using haux
  have hclear (d : ℝ) (hd : d ∈ Icc 0 D) := clear_cutoff hδ hδ1 hB hBD hDδ hd (hu₀ d hd) (hu d hd)
  let F := fun d => u d (-1) + u d 1
  have hF : ContinuousOn F (Icc 0 D) :=
    (endpoint_continuous q hδ (hδ1.trans (by norm_num)) hB hD u hu₀ hu (Or.inr rfl)).add
      (endpoint_continuous q hδ (hδ1.trans (by norm_num)) hB hD u hu₀ hu (Or.inl rfl))
  have h0 : (0 : ℝ) ∈ Icc 0 D := ⟨le_rfl, hD.le⟩
  have hD' : D ∈ Icc (0 : ℝ) D := ⟨hD.le, le_rfl⟩
  have hF0 : F 0 = 0 := by
    have hd' : ∀ s ∈ segment, HasDerivWithinAt (u 0) 0 segment s := by
      intro s hs
      simpa [shootField] using (hclear 0 h0).2 s hs
    have hEq (s : ℝ) (hs : s ∈ segment) : u 0 s = 0 := by
      have heq := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
        hd' (fun x hx => le_rfl : ∀ x ∈ segment, ‖(0 : ℝ)‖ ≤ ‖(0 : ℝ)‖)
        (convex_Icc _ _) segment_zero hs
      simpa only [hu₀ 0 h0, sub_zero, norm_zero, zero_mul, norm_le_zero_iff] using heq
    simp [F, hEq (-1) (by norm_num [segment]), hEq 1 (by norm_num [segment])]
  let w := u D
  have hw₀ : w 0 = 0 := hu₀ D hD'
  have hw := (hclear D hD').2
  have hwc : ContinuousOn w segment := fun s hs => (hw s hs).continuousWithinAt
  have hwanti : AntitoneOn w segment := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hwc
    · intro s hs
      exact (hw s (interior_subset hs)).mono interior_subset
    · intro s hs
      unfold shootField
      apply mul_nonpos_of_nonpos_of_nonneg (by linarith)
      exact mul_nonneg (pow_nonneg (position_mem (interior_subset hs)).1 _)
        (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
  have hwle (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : w s ≤ 0 :=
    (hwanti segment_zero (pos_sub_segment hs) hs.1).trans_eq hw₀
  have hwge (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : 0 ≤ w (-s) :=
    hw₀.symm.trans_le (hwanti (neg_mem_segment (pos_sub_segment hs)) segment_zero (by linarith [hs.1]))
  let G := fun s : ℝ => w (-s)
  let G' := fun s : ℝ => (4 * D) * (position s ^ (q - 1) *
    (|s| * Real.sqrt (squareSpeed w (-s))))
  have hG' (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : HasDerivAt G (G' s) s := by
    have hn : -s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hh := ((hw _ ⟨hn.1.le, hn.2.le⟩).hasDerivAt (Icc_mem_nhds hn.1 hn.2)).comp s (hasDerivAt_id s).neg
    simpa [G, G', shootField, position, Function.comp_def] using hh
  let S := fun s : ℝ => G s + w s
  let S' := fun s : ℝ => G' s + shootField q D w s
  have hS' (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : HasDerivAt S (S' s) s := by
    have hs' : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
    exact (hG' s hs).add ((hw s ⟨hs'.1.le, hs'.2.le⟩).hasDerivAt (Icc_mem_nhds hs'.1 hs'.2))
  have hcG : ContinuousOn G (Icc 0 1) :=
    hwc.comp (by fun_prop) (fun s hs => neg_mem_segment (pos_sub_segment hs))
  have hcS : ContinuousOn S (Icc 0 1) := hcG.add (hwc.mono pos_sub_segment)
  have hSqLower (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      s ≤ Real.sqrt (squareSpeed w (-s)) := by
    calc
      s = Real.sqrt (s ^ 2) := (Real.sqrt_sq hs.1).symm
      _ ≤ _ := by
        apply Real.sqrt_le_sqrt
        unfold squareSpeed
        rw [neg_sq]
        exact le_add_of_nonneg_right (mul_nonneg (position_mem (neg_mem_segment (pos_sub_segment hs))).1 (hwge s hs))
  have hSqUpper (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      Real.sqrt (squareSpeed w s) ≤ s := by
    calc
      _ ≤ Real.sqrt (s ^ 2) := Real.sqrt_le_sqrt
        (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (position_mem (pos_sub_segment hs)).1 (hwle s hs)))
      _ = s := Real.sqrt_sq hs.1
  have hSfact (s : ℝ) : S' s = 4 * D * (position s ^ (q - 1) * (|s| *
      (Real.sqrt (squareSpeed w (-s)) - Real.sqrt (squareSpeed w s)))) := by
    dsimp [S', G', shootField]
    ring
  have hSmono : MonotoneOn S (Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hcS
    · intro s hs
      rw [interior_Icc] at hs
      exact (hS' s hs).hasDerivWithinAt
    · intro s hs
      have hs' := interior_subset hs
      rw [hSfact]
      apply mul_nonneg (by positivity)
      apply mul_nonneg (pow_nonneg (position_mem (pos_sub_segment hs')).1 _)
      exact mul_nonneg (abs_nonneg _) (sub_nonneg.mpr ((hSqUpper s hs').trans (hSqLower s hs')))
  have hη_le {s : ℝ} (hs : s ∈ Icc (1 / 4 : ℝ) (3 / 4)) : η ≤ position s ^ (q - 1) := by
    apply pow_le_pow_left₀ (by norm_num)
    unfold position
    nlinarith [hs.1, hs.2, mul_nonneg (show 0 ≤ 3 / 4 - s by linarith [hs.2])
      (show 0 ≤ 3 / 4 + s by linarith [hs.1])]
  have slope {f f' : ℝ → ℝ} {a b m : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
      (hc : ContinuousOn f (Icc 0 1)) (hd : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' s) s)
      (hle : ∀ s ∈ Ioo a b, m ≤ f' s) : m * (b - a) ≤ f b - f a := by
    have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := fun s hs => ⟨ha.trans hs.1, hs.2.trans hb⟩
    have hm : MonotoneOn (fun t : ℝ => f t - m * t) (Icc a b) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) ((hc.mono hsub).sub (by fun_prop))
      · intro s hs
        rw [interior_Icc] at hs
        have hconst : HasDerivAt (fun t : ℝ => m * t) m s := by
          simpa using (hasDerivAt_id s).const_mul m
        exact ((hd s ⟨ha.trans_lt hs.1, hs.2.trans_le hb⟩).sub hconst).hasDerivWithinAt
      · simpa only [interior_Icc, sub_nonneg] using hle
    have hh := hm ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    linarith
  have hGlarge : 16 ≤ G (1 / 2) := by
    have hh := slope (a := 1 / 4) (b := 1 / 2) (m := 64)
      (by norm_num) (by norm_num) (by norm_num) hcG hG' (by
        intro s hs
        have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have hprod : (1 / 4 : ℝ) * (1 / 4) ≤ |s| * Real.sqrt (squareSpeed w (-s)) := by
          rw [abs_of_nonneg hs'.1]
          exact mul_le_mul hs.1.le (hs.1.le.trans (hSqLower s hs')) (by norm_num) hs'.1
        have hprod' := mul_le_mul (hη_le ⟨hs.1.le, by linarith [hs.2]⟩) hprod (by norm_num)
          (pow_nonneg (position_mem (pos_sub_segment hs')).1 _)
        have hfin := mul_le_mul_of_nonneg_left hprod' (show 0 ≤ 4 * D by positivity)
        change 64 ≤ G' s
        dsimp [G']
        nlinarith)
    have hnon : 0 ≤ G (1 / 4) := hwge _ (by norm_num)
    linarith
  have hSlarge : 2 ≤ S 1 := by
    have hh := slope (a := 1 / 2) (b := 3 / 4) (m := 8)
      (by norm_num) (by norm_num) (by norm_num) hcS hS' (by
        intro s hs
        have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have hGs : 16 ≤ w (-s) := hGlarge.trans (hwanti (neg_mem_segment (pos_sub_segment hs'))
          (by norm_num [segment] : -(1 / 2 : ℝ) ∈ segment) (by linarith [hs.1]))
        have hxp : (1 / 4 : ℝ) ≤ position (-s) := by
          unfold position
          nlinarith [mul_nonneg (show 0 ≤ 3 / 4 - s by linarith [hs.2])
            (show 0 ≤ 3 / 4 + s by linarith [hs.1])]
        have hsqrt : 2 ≤ Real.sqrt (squareSpeed w (-s)) := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
          apply Real.sqrt_le_sqrt
          have hp := mul_le_mul hxp hGs (by norm_num) ((by norm_num : (0 : ℝ) ≤ 1 / 4).trans hxp)
          unfold squareSpeed
          nlinarith [sq_nonneg s]
        rw [hSfact, abs_of_nonneg hs'.1]
        have hdiff : 1 ≤ Real.sqrt (squareSpeed w (-s)) - Real.sqrt (squareSpeed w s) := by
          linarith [hSqUpper s hs', hs'.2]
        have hpr := mul_le_mul hs.1.le hdiff (by norm_num : (0 : ℝ) ≤ 1) hs'.1
        have hpro := mul_le_mul (hη_le ⟨by linarith [hs.1], hs.2.le⟩) hpr
          (by norm_num) (pow_nonneg (position_mem (pos_sub_segment hs')).1 _)
        have hfin := mul_le_mul_of_nonneg_left hpro (show 0 ≤ 4 * D by positivity)
        nlinarith)
    have hl := hSmono (show (0 : ℝ) ∈ Icc 0 1 by norm_num) (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num) (by norm_num)
    have hr := hSmono (show (3 / 4 : ℝ) ∈ Icc 0 1 by norm_num) (show (1 : ℝ) ∈ Icc 0 1 by norm_num) (by norm_num)
    have hz : S 0 = 0 := by simp [S, G, hw₀]
    linarith
  have hmem : (2 : ℝ) ∈ Icc (F 0) (F D) := ⟨by rw [hF0]; norm_num, hSlarge⟩
  obtain ⟨d, hd, hFd⟩ := intermediate_value_Icc hD.le hF hmem
  have hdpos : 0 < d := lt_of_le_of_ne hd.1 (by
    rintro rfl
    rw [hF0] at hFd
    norm_num at hFd)
  exact ⟨d, δ, u d, hdpos, hδ, hu₀ d hd, hFd, (hclear d hd).1, (hclear d hd).2⟩

end OMA.Chazy

namespace OMA.Chazy

open OMA.S_arxiv_2307_00087
open Filter MeasureTheory Set
open scoped Topology

noncomputable def velocity (d : ℝ) (u : ℝ → ℝ) (s : ℝ) : ℝ :=
  (if s < 0 then Real.sqrt (squareSpeed u s) else -Real.sqrt (squareSpeed u s)) / d

noncomputable def acceleration (q : ℕ) (d : ℝ) (u : ℝ → ℝ) (s : ℝ) : ℝ :=
  (u s - 1) / (2 * d ^ 2) - position s ^ q * velocity d u s

noncomputable def arc (q : ℕ) (d : ℝ) (u : ℝ → ℝ) (s : ℝ) : Phase :=
  ![position s, velocity d u s, acceleration q d u s]

noncomputable def energy (q : ℕ) (p : Phase) : ℝ :=
  p 0 * p 2 - (p 1) ^ 2 / 2 + |p 0| ^ q * p 0 * p 1

lemma energy_continuous (q : ℕ) : Continuous (energy q) := by
  unfold energy
  fun_prop

lemma energy_neg (q : ℕ) (p : Phase) : energy q (-p) = energy q p := by
  simp only [energy, Pi.neg_apply, abs_neg, neg_sq, neg_mul, mul_neg, neg_neg]

lemma squareSpeed_nonneg {δ : ℝ} {u : ℝ → ℝ} {s : ℝ}
    (h : (δ * |s|) ^ 2 ≤ squareSpeed u s) : 0 ≤ squareSpeed u s :=
  (sq_nonneg _).trans h

lemma velocity_sq {d : ℝ} {u : ℝ → ℝ} (hd : d ≠ 0) {s : ℝ}
    (hs : 0 ≤ squareSpeed u s) : d ^ 2 * velocity d u s ^ 2 = squareSpeed u s := by
  unfold velocity
  split <;> rw [div_pow] <;> field_simp <;> rw [Real.sq_sqrt hs] <;> ring

lemma speed_floor {d δ : ℝ} {u : ℝ → ℝ} {s : ℝ} (hd : 0 < d) (hδ : 0 < δ)
    (hs : (δ * |s|) ^ 2 ≤ squareSpeed u s) : δ * |s| / d ≤ |velocity d u s| := by
  unfold velocity
  rw [abs_div, abs_of_pos hd]
  apply div_le_div_of_nonneg_right _ hd.le
  split <;> simp only [abs_of_nonneg (Real.sqrt_nonneg _), abs_neg] <;>
    rw [← Real.sqrt_sq (mul_nonneg hδ.le (abs_nonneg _))] <;>
    exact Real.sqrt_le_sqrt hs

lemma velocity_nonzero {d δ : ℝ} {u : ℝ → ℝ} {s : ℝ} (hd : 0 < d) (hδ : 0 < δ)
    (hs : (δ * |s|) ^ 2 ≤ squareSpeed u s) (hs₀ : s ≠ 0) : velocity d u s ≠ 0 :=
  abs_pos.mp ((div_pos (mul_pos hδ (abs_pos.mpr hs₀)) hd).trans_le (speed_floor hd hδ hs))

lemma velocity_sign {d δ : ℝ} {u : ℝ → ℝ} {s : ℝ} (hd : 0 < d) (hδ : 0 < δ)
    (hs : (δ * |s|) ^ 2 ≤ squareSpeed u s) :
    (s < 0 → 0 < velocity d u s) ∧ (0 < s → velocity d u s < 0) := by
  have hpos (h : s ≠ 0) : 0 < squareSpeed u s :=
    (sq_pos_of_pos (mul_pos hδ (abs_pos.mpr h))).trans_le hs
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [velocity, if_pos h]
    exact div_pos (Real.sqrt_pos.2 (hpos h.ne)) hd
  · simp only [velocity, if_neg h.not_gt]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (Real.sqrt_pos.2 (hpos h.ne'))) hd

lemma velocity_continuousOn {d : ℝ} {u : ℝ → ℝ} (hu₀ : u 0 = 0)
    (hu : ContinuousOn u segment) : ContinuousOn (velocity d u) segment := by
  have hw : ContinuousOn (fun s => Real.sqrt (squareSpeed u s) / d) segment := by
    unfold squareSpeed position
    fun_prop
  have hn : ContinuousOn (fun s => - (Real.sqrt (squareSpeed u s) / d)) segment := hw.neg
  have hc₁ : ContinuousOn (velocity d u) (Icc (-1 : ℝ) 0) := by
    have hsub : Icc (-1 : ℝ) 0 ⊆ segment := fun _ hs => ⟨hs.1, hs.2.trans zero_le_one⟩
    apply (hw.mono hsub).congr
    intro s hs
    rcases hs.2.lt_or_eq with h | rfl
    · simp [velocity, h]
    · norm_num [velocity, squareSpeed, hu₀]
  have hc₂ : ContinuousOn (velocity d u) (Icc (0 : ℝ) 1) := by
    apply (hn.mono pos_sub_segment).congr
    intro s hs
    simp [velocity, not_lt.mpr hs.1, neg_div]
  rw [show segment = Icc (-1 : ℝ) 0 ∪ Icc 0 1 by
    ext s
    simp only [segment, mem_union, mem_Icc]
    constructor
    · rintro ⟨h₁, h₂⟩
      rcases le_total s 0 with hs | hs
      · exact Or.inl ⟨h₁, hs⟩
      · exact Or.inr ⟨hs, h₂⟩
    · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) <;> constructor <;> linarith]
  exact hc₁.union_of_isClosed hc₂ isClosed_Icc isClosed_Icc

lemma arc_continuousOn {q : ℕ} {d : ℝ} {u : ℝ → ℝ} (hu₀ : u 0 = 0)
    (hu : ContinuousOn u segment) : ContinuousOn (arc q d u) segment := by
  have hv := velocity_continuousOn (d := d) hu₀ hu
  apply continuousOn_pi.mpr
  intro i
  fin_cases i <;> simp only [arc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_succ] <;>
    unfold acceleration position at * <;> fun_prop

lemma arc_energy {q : ℕ} {d δ : ℝ} {u : ℝ → ℝ} (hd : 0 < d)
    {s : ℝ} (hs : s ∈ segment) (hw : (δ * |s|) ^ 2 ≤ squareSpeed u s) :
    energy q (arc q d u s) = -(1 / (2 * d ^ 2)) := by
  have hxx := (position_mem hs).1
  have hh := velocity_sq hd.ne' (squareSpeed_nonneg hw)
  change position s * acceleration q d u s - velocity d u s ^ 2 / 2 +
      |position s| ^ q * position s * velocity d u s = _
  rw [abs_of_nonneg hxx]
  unfold acceleration
  field_simp
  unfold squareSpeed position at *
  linear_combination -hh

lemma arc_endpoints {q : ℕ} {d : ℝ} {u : ℝ → ℝ} (h : u (-1) + u 1 = 2) :
    arc q d u 1 = -arc q d u (-1) := by
  ext i
  fin_cases i
  · change position 1 = -position (-1)
    norm_num [position]
  · change velocity d u 1 = -velocity d u (-1)
    norm_num [velocity, squareSpeed, position, neg_div]
  · change acceleration q d u 1 = -acceleration q d u (-1)
    have hh : u 1 - 1 = -(u (-1) - 1) := by linarith
    rw [acceleration, acceleration, hh, neg_div]
    have hp (s : ℝ) (hs : s = 1 ∨ s = -1) : position s = 0 := by
      rcases hs with rfl | rfl <;> norm_num [position]
    rw [hp 1 (Or.inl rfl), hp (-1) (Or.inr rfl)]
    cases q <;> norm_num [velocity, squareSpeed, position, neg_div] <;> ring

lemma arc_injective {q : ℕ} {d δ : ℝ} {u : ℝ → ℝ} (hd : 0 < d) (hδ : 0 < δ)
    (hw : ∀ s ∈ segment, (δ * |s|) ^ 2 ≤ squareSpeed u s) :
    InjOn (arc q d u) segment := by
  intro x hx y hy h
  have hp : position x = position y := congrFun h 0
  have hv : velocity d u x = velocity d u y := congrFun h 1
  unfold position at hp
  rcases (sq_eq_sq_iff_eq_or_eq_neg).mp (show x ^ 2 = y ^ 2 by linarith) with he | he
  · exact he
  rcases lt_trichotomy x 0 with hneg | hz | hpos
  · have hypos : 0 < y := by linarith
    exact False.elim ((velocity_sign hd hδ (hw y hy)).2 hypos |>.not_gt
      (hv ▸ (velocity_sign hd hδ (hw x hx)).1 hneg))
  · linarith
  · have hyneg : y < 0 := by linarith
    exact False.elim ((velocity_sign hd hδ (hw x hx)).2 hpos |>.not_gt
      (hv.symm ▸ (velocity_sign hd hδ (hw y hy)).1 hyneg))

noncomputable def clockSpeed (d : ℝ) (u : ℝ → ℝ) (s : ℝ) : ℝ :=
  -(2 * s) / velocity d u s

lemma clockSpeed_nonneg {d δ : ℝ} {u : ℝ → ℝ} (hd : 0 < d) (hδ : 0 < δ)
    {s : ℝ} (hs : (δ * |s|) ^ 2 ≤ squareSpeed u s) : 0 ≤ clockSpeed d u s := by
  rcases lt_trichotomy s 0 with h | rfl | h
  · exact (div_pos (by linarith) ((velocity_sign hd hδ hs).1 h)).le
  · simp [clockSpeed]
  · exact (div_pos_of_neg_of_neg (by linarith) ((velocity_sign hd hδ hs).2 h)).le

lemma clockSpeed_pos {d δ : ℝ} {u : ℝ → ℝ} (hd : 0 < d) (hδ : 0 < δ)
    {s : ℝ} (hs : (δ * |s|) ^ 2 ≤ squareSpeed u s) (hs₀ : s ≠ 0) :
    0 < clockSpeed d u s :=
  lt_of_le_of_ne (clockSpeed_nonneg hd hδ hs)
    (div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (by norm_num) hs₀)) (velocity_nonzero hd hδ hs hs₀)).symm

lemma clockSpeed_le {d δ : ℝ} {u : ℝ → ℝ} (hd : 0 < d) (hδ : 0 < δ)
    {s : ℝ} (hs : (δ * |s|) ^ 2 ≤ squareSpeed u s) :
    ‖clockSpeed d u s‖ ≤ 2 * d / δ := by
  by_cases h : s = 0
  · simp [clockSpeed, h, div_nonneg, hd.le, hδ.le]
  rw [Real.norm_eq_abs, clockSpeed, abs_div, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  apply (div_le_iff₀ (abs_pos.mpr (velocity_nonzero hd hδ hs h))).2
  calc
    _ = (2 * d / δ) * (δ * |s| / d) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (speed_floor hd hδ hs) (by positivity)

lemma arc_deriv {q : ℕ} (hq : 0 < q) {d δ : ℝ} {u : ℝ → ℝ} (hd : 0 < d) (hδ : 0 < δ)
    (hu : ∀ s ∈ segment, HasDerivWithinAt u (shootField q d u s) segment s)
    {s : ℝ} (hs : s ∈ Ioo (-1) 1) (hs₀ : s ≠ 0)
    (hw : (δ * |s|) ^ 2 ≤ squareSpeed u s) :
    HasDerivAt (arc q d u) (clockSpeed d u s • field q (arc q d u s)) s := by
  let x := position
  let y := velocity d u
  let z := acceleration q d u
  let k := clockSpeed d u s
  have hx : HasDerivAt x (-(2 * s)) s := by
    change HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-(2 * s)) s
    have h : HasDerivAt (fun s : ℝ => s ^ 2) (2 * s) s := by
      simpa using (hasDerivAt_id s).fun_pow 2
    exact h.const_sub 1
  have hxp : 0 < x s := position_pos hs
  have hy₀ : y s ≠ 0 := velocity_nonzero hd hδ hw hs₀
  have hk : k * y s = -(2 * s) := div_mul_cancel₀ _ hy₀
  have hu' := (hu s ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have hf : shootField q d u s = 4 * d ^ 2 * s * x s ^ (q - 1) * y s := by
    dsimp [shootField, y, velocity, x]
    rcases lt_or_gt_of_ne hs₀ with h | h
    · rw [if_pos h, abs_of_neg h]
      field_simp
    · rw [if_neg h.not_gt, abs_of_pos h]
      field_simp
  rw [hf] at hu'
  have hsq : HasDerivAt (fun s => s ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_id s).fun_pow 2
  have hW : HasDerivAt (squareSpeed u)
      (2 * s + (-(2 * s) * u s + x s * (4 * d ^ 2 * s * x s ^ (q - 1) * y s))) s :=
    hsq.add (hx.mul hu')
  have hWpos : 0 < squareSpeed u s := (sq_pos_of_pos (mul_pos hδ (abs_pos.mpr hs₀))).trans_le hw
  have hydiff : DifferentiableAt ℝ y s := by
    have hS := (hW.sqrt hWpos.ne').differentiableAt
    rcases lt_or_gt_of_ne hs₀ with h | h
    · refine (hS.div_const d).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds h] with t ht
      simp [y, velocity, show t < 0 from ht]
    · refine (hS.neg.div_const d).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds h] with t ht
      simp [y, velocity, show ¬t < 0 from (show 0 < t from ht).not_gt]
  have hdy := hydiff.hasDerivAt
  have hloc : (fun t => d ^ 2 * y t ^ 2) =ᶠ[𝓝 s] squareSpeed u := by
    have hc : ∀ᶠ t in 𝓝 s, squareSpeed u t ∈ Ioi (0 : ℝ) :=
      hW.continuousAt (Ioi_mem_nhds hWpos)
    filter_upwards [hc] with t ht
    exact velocity_sq hd.ne' (show 0 < squareSpeed u t from ht).le
  have hyEq : d ^ 2 * ((2 : ℝ) * y s * deriv y s) =
      2 * s + (-(2 * s) * u s + x s * (4 * d ^ 2 * s * x s ^ (q - 1) * y s)) :=
    by simpa using ((hdy.fun_pow 2).const_mul (d ^ 2)).unique (hW.congr_of_eventuallyEq hloc)
  have hxpow : x s ^ q = x s ^ (q - 1) * x s :=
    (congrArg (fun n => x s ^ n) (show q = q - 1 + 1 by omega)).trans (pow_succ _ _)
  have hy' : HasDerivAt y (k * z s) s := by
    have hyy : 2 * d ^ 2 * y s * deriv y s = 2 * d ^ 2 * y s * (k * z s) := by
      calc
        _ = 2 * s + (-(2 * s) * u s + x s * (4 * d ^ 2 * s * x s ^ (q - 1) * y s)) := by
          norm_num at hyEq ⊢
          linear_combination hyEq
        _ = 2 * d ^ 2 * (-(2 * s)) * z s := by
          dsimp [z, acceleration, y, x] at *
          rw [hxpow]
          field_simp
          ring
        _ = _ := by rw [← hk]; ring
    exact hdy.congr_deriv (mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num)
      (pow_ne_zero _ hd.ne')) hy₀) hyy)
  have hz := ((hu'.sub_const 1).div_const (2 * d ^ 2)).sub ((hx.fun_pow q).mul hy')
  have hxdiv : x s ^ q / x s = x s ^ (q - 1) := by
    rw [hxpow, mul_div_cancel_right₀ _ hxp.ne']
  have hz' : HasDerivAt z
      (k * (-x s ^ q * z s - (q + 1 : ℝ) * (x s ^ q / x s) * y s ^ 2)) s := by
    refine hz.congr_deriv ?_
    rw [hxdiv]
    calc
      _ = 2 * s * x s ^ (q - 1) * y s -
          ((q : ℝ) * x s ^ (q - 1) * (-(2 * s)) * y s + x s ^ q * (k * z s)) := by
        field_simp
        ring
      _ = _ := by
        conv_rhs => rw [mul_sub, show k * ((q + 1 : ℝ) * x s ^ (q - 1) * y s ^ 2) =
            (q + 1 : ℝ) * x s ^ (q - 1) * (k * y s) * y s by ring, hk]
        ring
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · change HasDerivAt x (k * y s) s
    rw [hk]
    exact hx
  · exact hy'
  · change HasDerivAt z
      (k * (-|x s| ^ q * z s - (q + 1 : ℝ) * (|x s| ^ q / x s) * y s ^ 2)) s
    rwa [abs_of_pos hxp]
end OMA.Chazy

namespace OMA.Chazy

open OMA.S_arxiv_2307_00087
open Set Filter MeasureTheory
open scoped Topology

noncomputable def clockIntegrand (d : ℝ) (u : ℝ → ℝ) (s : ℝ) : ℝ :=
  segment.indicator (clockSpeed d u) s

lemma clockIntegrand_measurable {d : ℝ} {u : ℝ → ℝ} (hu₀ : u 0 = 0)
    (hu : ContinuousOn u segment) : Measurable (clockIntegrand d u) := by
  classical
  have hv := velocity_continuousOn (d := d) hu₀ hu
  have hm : Measurable (segment.indicator (velocity d u)) :=
    hv.measurable_piecewise continuousOn_const (show MeasurableSet segment from measurableSet_Icc)
  have heq : clockIntegrand d u = fun s => -(2 * s) / segment.indicator (velocity d u) s := by
    funext s
    by_cases hs : s ∈ segment <;> simp [hs, clockIntegrand, clockSpeed]
  rw [heq]
  exact ((measurable_const.mul measurable_id).neg).div hm

lemma clockIntegrand_integrable {d δ : ℝ} {u : ℝ → ℝ} (hd : 0 < d) (hδ : 0 < δ)
    (hu₀ : u 0 = 0) (hu : ContinuousOn u segment)
    (hw : ∀ s ∈ segment, (δ * |s|) ^ 2 ≤ squareSpeed u s) :
    IntegrableOn (clockIntegrand d u) segment := by
  apply IntegrableOn.of_bound (show volume segment < ⊤ from isCompact_Icc.measure_lt_top)
    (clockIntegrand_measurable hu₀ hu).aestronglyMeasurable (2 * d / δ)
  filter_upwards [ae_restrict_mem (show MeasurableSet segment from measurableSet_Icc)] with s hs
  simpa only [clockIntegrand, Set.indicator_of_mem hs] using clockSpeed_le hd hδ (hw s hs)

lemma clockIntegrand_strict {d δ : ℝ} {u : ℝ → ℝ} (hd : 0 < d) (hδ : 0 < δ)
    (hi : IntegrableOn (clockIntegrand d u) segment)
    (hw : ∀ s ∈ segment, (δ * |s|) ^ 2 ≤ squareSpeed u s) :
    StrictMonoOn (fun s => ∫ t in (-1 : ℝ)..s, clockIntegrand d u t) segment := by
  intro a ha b hb hab
  have hInt (x y : ℝ) (hx : x ∈ segment) (hy : y ∈ segment) (hxy : x ≤ y) :
      IntervalIntegrable (clockIntegrand d u) volume x y := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hxy).2
    exact hi.mono_set (fun s hs => ⟨hx.1.trans hs.1, hs.2.trans hy.2⟩)
  have hnon : 0 ≤ᵐ[volume] clockIntegrand d u := ae_of_all _ fun s => by
    change 0 ≤ clockIntegrand d u s
    by_cases hs : s ∈ segment
    · simpa only [clockIntegrand, indicator_of_mem hs] using clockSpeed_nonneg hd hδ (hw s hs)
    · simp [clockIntegrand, hs]
  have hpos : 0 < ∫ t in a..b, clockIntegrand d u t := by
    apply (intervalIntegral.integral_pos_iff_support_of_nonneg_ae hnon (hInt a b ha hb hab.le)).mpr
    refine ⟨hab, ?_⟩
    have hsub : Ioc a b \ {0} ⊆ Function.support (clockIntegrand d u) ∩ Ioc a b := by
      intro s hs
      have hs' : s ∈ segment := ⟨ha.1.trans hs.1.1.le, hs.1.2.trans hb.2⟩
      refine ⟨?_, hs.1⟩
      rw [Function.mem_support, clockIntegrand, indicator_of_mem hs']
      exact (clockSpeed_pos hd hδ (hw s hs') hs.2).ne'
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [measure_sdiff_null (measure_singleton (0 : ℝ)), Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  have hh := intervalIntegral.integral_add_adjacent_intervals
    (hInt (-1) a (by norm_num [segment]) ha ha.1) (hInt a b ha hb hab.le)
  linarith

noncomputable def rightField (q : ℕ) (p : Phase) : Phase :=
  ![p 1, p 2, -(p 0) ^ q * p 2 - (q + 1 : ℝ) * (p 0) ^ (q - 1) * (p 1) ^ 2]

lemma rightField_continuous (q : ℕ) : Continuous (rightField q) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [rightField] <;> fun_prop

lemma rightField_eq {q : ℕ} (hq : 0 < q) {p : Phase} (hp : 0 < p 0) :
    rightField q p = field q p := by
  have he : (p 0) ^ q / p 0 = (p 0) ^ (q - 1) := by
    have hpow : (p 0) ^ q = (p 0) ^ (q - 1) * (p 0) := by
      rw [← pow_succ, Nat.sub_add_cancel hq]
    rw [hpow, mul_div_cancel_right₀ _ hp.ne']
  ext i
  fin_cases i <;> simp [rightField, field, abs_of_pos hp, he]

lemma half_orbit {q : ℕ} (hq : 0 < q) {d δ : ℝ} {u : ℝ → ℝ}
    (hd : 0 < d) (hδ : 0 < δ) (hu₀ : u 0 = 0) (hend : u (-1) + u 1 = 2)
    (hw : ∀ s ∈ segment, (δ * |s|) ^ 2 ≤ squareSpeed u s)
    (hu : ∀ s ∈ segment, HasDerivWithinAt u (shootField q d u s) segment s) :
    ∃ (L : ℝ) (f : ℝ → Phase), 0 < L ∧ Continuous f ∧ InjOn f (Icc 0 L) ∧
      f L = -f 0 ∧ f 0 0 = 0 ∧ f 0 1 = 1 / d ∧
      (∀ t ∈ Ioo 0 L, 0 < f t 0) ∧
      (∀ t ∈ Icc 0 L, energy q (f t) = -(1 / (2 * d ^ 2))) ∧
      ∀ a ∈ Icc 0 L, ∀ b ∈ Icc 0 L,
        IntervalIntegrable (fun t => field q (f t)) volume a b ∧
          (∫ t in a..b, field q (f t)) = f b - f a := by
  have huc : ContinuousOn u segment := fun s hs => (hu s hs).continuousWithinAt
  let g := clockIntegrand d u
  let K := fun s => ∫ t in (-1 : ℝ)..s, g t
  have hg := clockIntegrand_integrable hd hδ hu₀ huc hw
  have hm := clockIntegrand_strict hd hδ hg hw
  have hKc : ContinuousOn K segment := by
    have he : uIcc (-1 : ℝ) 1 = segment := uIcc_of_le (by norm_num)
    have hh := intervalIntegral.continuousOn_primitive_interval (a := -1) (b := 1)
      (μ := volume) (f := g) (he.symm ▸ hg)
    rwa [he] at hh
  have hKm : K (-1) = 0 := by simp [K]
  let L := K 1
  have hLp : 0 < L := hKm ▸ hm (by norm_num [segment]) (by norm_num [segment]) (by norm_num)
  have hKr : K '' segment = Icc 0 L := by
    apply Subset.antisymm
    · rintro t ⟨s, hs, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [← hKm]
        exact hm.monotoneOn (by norm_num [segment]) hs hs.1
      · exact hm.monotoneOn hs (by norm_num [segment]) hs.2
    · have hh := intermediate_value_Icc (show (-1 : ℝ) ≤ 1 by norm_num) hKc
      rwa [hKm] at hh
  let E : segment ≃o Icc 0 L := (hm.orderIso K segment).trans (OrderIso.setCongr _ _ hKr)
  have hE (s : segment) : (E s : ℝ) = K s := rfl
  let W := fun t : ℝ => max 0 (min L t)
  have hW t : W t ∈ Icc 0 L := ⟨le_max_left _ _, max_le hLp.le (min_le_left _ _)⟩
  have hWeq {t : ℝ} (ht : t ∈ Icc 0 L) : W t = t := by
    change max 0 (min L t) = t
    rw [min_eq_right ht.2, max_eq_right ht.1]
  let J := fun t : ℝ => (E.symm (⟨W t, hW t⟩ : Icc (0 : ℝ) L) : ℝ)
  have hJ (t : ℝ) : J t ∈ segment := (E.symm _).property
  have hJc : Continuous J := by
    have ht : Continuous (fun t : ℝ => (⟨W t, hW t⟩ : Icc 0 L)) :=
      Continuous.subtype_mk (by unfold W; fun_prop) _
    let : CompactSpace segment := isCompact_iff_compactSpace.mp isCompact_Icc
    have hEc : Continuous (E : segment → Icc 0 L) :=
      ((continuousOn_iff_continuous_restrict.mp hKc)).subtype_mk _
    have hEs : Continuous (E.symm : Icc 0 L → segment) :=
      Continuous.continuous_symm_of_equiv_compact_to_t2 (f := E.toEquiv) hEc
    exact continuous_subtype_val.comp (hEs.comp ht)
  have hKJ (t : ℝ) (ht : t ∈ Icc 0 L) : K (J t) = t := by
    change K (E.symm (⟨W t, hW t⟩ : Icc 0 L)) = t
    rw [← hE, E.apply_symm_apply]
    exact hWeq ht
  have hJL : J L = 1 := hm.injOn (hJ L) (by norm_num [segment]) (hKJ L ⟨hLp.le, le_rfl⟩)
  have hJ0 : J 0 = -1 := hm.injOn (hJ 0) (by norm_num [segment]) ((hKJ 0 ⟨le_rfl, hLp.le⟩).trans hKm.symm)
  have hJi (t : ℝ) (ht : t ∈ Ioo 0 L) : J t ∈ Ioo (-1) 1 := by
    have ht' : t ∈ Icc 0 L := ⟨ht.1.le, ht.2.le⟩
    have hne₁ : J t ≠ -1 := by
      intro he
      have hh := hKJ t ht'
      rw [he, hKm] at hh
      exact ht.1.ne hh
    have hne₂ : J t ≠ 1 := by
      intro he
      have hh := hKJ t ht'
      rw [he] at hh
      exact ht.2.ne hh.symm
    exact ⟨lt_of_le_of_ne (hJ t).1 hne₁.symm, lt_of_le_of_ne (hJ t).2 hne₂⟩
  let f := arc q d u ∘ J
  have hfc : Continuous f := (arc_continuousOn hu₀ huc).comp_continuous hJc hJ
  have hfi : InjOn f (Icc 0 L) := by
    intro a ha b hb he
    have hh := arc_injective hd hδ hw (hJ a) (hJ b) he
    rw [← hKJ a ha, ← hKJ b hb, hh]
  have hfL : f L = -(f 0) := by
    simpa only [f, Function.comp_apply, hJL, hJ0] using (arc_endpoints (q := q) (d := d) hend)
  have hfx (t : ℝ) (ht : t ∈ Ioo 0 L) : 0 < f t 0 := position_pos (hJi t ht)
  have hfE (t : ℝ) : energy q (f t) = -(1 / (2 * d ^ 2)) := arc_energy hd (hJ t) (hw _ (hJ t))
  have hfD (t : ℝ) (ht : t ∈ Ioo 0 L) (hne : t ≠ K 0) :
      HasDerivAt f (rightField q (f t)) t := by
    have hs := hJi t ht
    have hne' : J t ≠ 0 := by
      intro he
      have he' := hKJ t ⟨ht.1.le, ht.2.le⟩
      exact hne (he'.symm.trans (congrArg K he))
    have hv := velocity_continuousOn (d := d) hu₀ huc
    have hvc := hv.continuousAt (Icc_mem_nhds hs.1 hs.2)
    have hgcon : ContinuousAt g (J t) := by
      have he : clockSpeed d u =ᶠ[𝓝 (J t)] g := by
        filter_upwards [Icc_mem_nhds hs.1 hs.2] with s hs'
        exact (indicator_of_mem (show s ∈ segment from hs') _).symm
      exact ((continuousAt_const.mul continuousAt_id).neg.div hvc
        (velocity_nonzero hd hδ (hw _ (hJ t)) hne')).congr he
    have hKder : HasDerivAt K (g (J t)) (J t) := by
      refine intervalIntegral.integral_hasDerivAt_right ?_
        (clockIntegrand_measurable hu₀ huc).aestronglyMeasurable.stronglyMeasurableAtFilter hgcon
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le (hJ t).1).2
        (hg.mono_set (fun s hs' => ⟨hs'.1, hs'.2.trans (hJ t).2⟩))
    have hge : g (J t) = clockSpeed d u (J t) := indicator_of_mem (hJ t) _
    rw [hge] at hKder
    have hkp := clockSpeed_pos hd hδ (hw _ (hJ t)) hne'
    have hJder := hKder.of_local_left_inverse (hJc.continuousAt (x := t)) hkp.ne'
      (by filter_upwards [Icc_mem_nhds ht.1 ht.2] with x hx; exact hKJ x hx)
    have hArc := arc_deriv hq hd hδ hu hs hne' (hw _ (hJ t))
    have h := hArc.scomp t hJder
    rw [smul_smul, inv_mul_cancel₀ hkp.ne', one_smul] at h
    rw [rightField_eq hq (hfx t ht)]
    exact h
  refine ⟨L, f, hLp, hfc, hfi, hfL, ?_, ?_, hfx, fun t _ => hfE t, ?_⟩
  · change position (J 0) = 0
    rw [hJ0]
    norm_num [position]
  · change velocity d u (J 0) = 1 / d
    rw [hJ0]
    norm_num [velocity, squareSpeed, position]
  have hcalc (a : ℝ) (ha : a ∈ Icc 0 L) (b : ℝ) (hb : b ∈ Icc 0 L) (hab : a ≤ b) :
      IntervalIntegrable (fun t => field q (f t)) volume a b ∧
        (∫ t in a..b, field q (f t)) = f b - f a := by
    let g' := rightField q ∘ f
    have hg' : Continuous g' := (rightField_continuous q).comp hfc
    have hi' (x y : ℝ) : IntervalIntegrable g' volume x y := hg'.intervalIntegrable _ _
    have hnull (x : ℝ) : ∀ᵐ t : ℝ ∂volume, t ≠ x := by
      rw [ae_iff]
      simpa only [not_not, ofPred_eq_eq_singleton] using measure_singleton x
    have heq : g' =ᵐ[volume.restrict (uIoc a b)] (fun t => field q (f t)) := by
      filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae (hnull L)] with t ht hnt
      rw [uIoc_of_le hab] at ht
      exact rightField_eq hq (hfx t ⟨ha.1.trans_lt ht.1, lt_of_le_of_ne (ht.2.trans hb.2) hnt⟩)
    refine ⟨(hi' a b).congr_ae heq, ?_⟩
    have heq' : ∀ᵐ t : ℝ ∂volume, t ∈ uIoc a b → g' t = field q (f t) :=
      (ae_restrict_iff' measurableSet_uIoc).1 heq
    rw [← intervalIntegral.integral_congr_ae heq']
    have hFTC (x y : ℝ) (hx : a ≤ x) (hy : y ≤ b) (hxy : x ≤ y)
        (hh : K 0 ≤ x ∨ y ≤ K 0) : (∫ t in x..y, g' t) = f y - f x := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy hfc.continuousOn _ (hi' _ _)
      intro t ht
      exact hfD t ⟨ha.1.trans_lt (hx.trans_lt ht.1), ht.2.trans_le (hy.trans hb.2)⟩
        (hh.elim (fun h => (h.trans_lt ht.1).ne') (fun h => (ht.2.trans_le h).ne))
    by_cases hmid : a < K 0 ∧ K 0 < b
    · rw [← intervalIntegral.integral_add_adjacent_intervals (hi' a (K 0)) (hi' (K 0) b),
        hFTC a (K 0) le_rfl (hmid.2.le) hmid.1.le (Or.inr le_rfl),
        hFTC (K 0) b hmid.1.le le_rfl hmid.2.le (Or.inl le_rfl)]
      abel
    · exact hFTC a b le_rfl le_rfl hab ((not_and_or.mp hmid).imp le_of_not_gt le_of_not_gt)
  intro a ha b hb
  rcases le_total a b with hab | hba
  · exact hcalc a ha b hb hab
  · obtain ⟨hi, he⟩ := hcalc b hb a ha hba
    refine ⟨hi.symm, ?_⟩
    rw [intervalIntegral.integral_symm, he, neg_sub]

end OMA.Chazy

namespace OMA.Chazy

open OMA.S_arxiv_2307_00087
open Set Filter MeasureTheory

lemma field_neg (q : ℕ) (p : Phase) : field q (-p) = -field q p := by
  ext i
  fin_cases i <;> simp [field, abs_neg, neg_sq, div_neg] <;> ring

lemma coe_mod {P : ℝ} (hP : 0 < P) (t : ℝ) :
    ((toIcoMod hP 0 t : ℝ) : AddCircle P) = (t : AddCircle P) := by
  change QuotientAddGroup.mk (toIcoMod hP 0 t) = QuotientAddGroup.mk t
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  apply AddSubgroup.mem_zmultiples_iff.mpr
  refine ⟨-toIcoDiv hP 0 t, ?_⟩
  simp only [toIcoMod, neg_zsmul, sub_sub_cancel_left]

lemma periodic_to_mod {P : ℝ} (hP : 0 < P) {E : Type*} {f : ℝ → E}
    (hp : Function.Periodic f P) (t : ℝ) : f (toIcoMod hP 0 t) = f t := by
  have heq : toIcoMod hP 0 t = t + (-(toIcoDiv hP 0 t) : ℤ) * P := by
    simp [toIcoMod, zsmul_eq_mul, sub_eq_add_neg]
  rw [heq]
  exact hp.int_mul _ t

lemma periodic_integration {P : ℝ} (hP : 0 < P) {u v : ℝ → Phase}
    (hu : Function.Periodic u P) (hv : Function.Periodic v P)
    (hi : IntervalIntegrable v volume 0 P)
    (h : ∀ b ∈ Icc 0 P, (∫ t in (0 : ℝ)..b, v t) = u b - u 0) :
    (∀ a b : ℝ, IntervalIntegrable v volume a b) ∧
      ∀ a b : ℝ, (∫ t in a..b, v t) = u b - u a := by
  have hall := hv.intervalIntegrable (t := 0) hP.ne' (by simpa only [zero_add] using hi)
  let vInt := fun b => ∫ t in (0 : ℝ)..b, v t
  have hzero : vInt P = 0 := by
    rw [show vInt P = _ from h P ⟨hP.le, le_rfl⟩]
    have hP0 : u P = u 0 := by simpa only [zero_add] using hu 0
    rw [hP0, sub_self]
  have hpp : Function.Periodic vInt P := by
    intro b
    have hh : (∫ t in b..b+P, v t) = vInt P := by
      simpa only [zero_add] using hv.intervalIntegral_add_eq b 0
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hall 0 b) (hall b (b + P))
    change vInt b + (∫ t in b..b+P, v t) = vInt (b + P) at hadd
    rw [hh, hzero, add_zero] at hadd
    exact hadd.symm
  have hFull (b : ℝ) : vInt b = u b - u 0 := by
    have hb := toIcoMod_mem_Ico hP 0 b
    have he := h _ ⟨hb.1, hb.2.le.trans_eq (zero_add _)⟩
    change vInt (toIcoMod hP 0 b) = _ at he
    rwa [periodic_to_mod hP hpp, periodic_to_mod hP hu] at he
  refine ⟨hall, fun a b => ?_⟩
  have hadd := intervalIntegral.integral_add_adjacent_intervals (hall 0 a) (hall a b)
  change vInt a + (∫ t in a..b, v t) = vInt b at hadd
  rw [hFull a, hFull b] at hadd
  rw [eq_sub_of_add_eq' hadd]
  abel

lemma whole_orbit {q : ℕ} {d L : ℝ} {f : ℝ → Phase}
    (hd : 0 < d) (hL : 0 < L) (hfc : Continuous f) (hfi : InjOn f (Icc 0 L))
    (hfL : f L = -f 0) (hf0 : f 0 0 = 0) (hf1 : f 0 1 = 1 / d)
    (hfx : ∀ t ∈ Ioo 0 L, 0 < f t 0)
    (hfE : ∀ t ∈ Icc 0 L, energy q (f t) = -(1 / (2 * d ^ 2)))
    (hfInt : ∀ a ∈ Icc 0 L, ∀ b ∈ Icc 0 L,
      IntervalIntegrable (fun t => field q (f t)) volume a b ∧
        (∫ t in a..b, field q (f t)) = f b - f a) :
    ∃ b : AddCircle (2 * L) → Phase, Topology.IsEmbedding b ∧
      (∀ θ, energy q (b θ) = -(1 / (2 * d ^ 2))) ∧
      IsTrajectory q (fun t : ℝ => b (t : AddCircle (2 * L))) := by
  let P := 2 * L
  have hP : 0 < P := by dsimp [P]; positivity
  letI : Fact (0 < P) := ⟨hP⟩
  let G : ℝ → Phase := (Iic L).piecewise f (fun t => -f (t - L))
  have hGc : Continuous G := by
    apply continuous_piecewise
    · intro t ht
      rw [frontier_Iic, mem_singleton_iff] at ht
      subst t
      simpa using hfL
    · exact hfc.continuousOn
    · exact (hfc.comp (continuous_id.sub continuous_const)).neg.continuousOn
  have hG1 {t : ℝ} (ht : t ∈ Icc 0 L) : G t = f t := piecewise_eq_of_mem _ _ _ ht.2
  have hG2 {t : ℝ} (ht : t ∈ Icc L P) : G t = -f (t - L) := by
    rcases ht.1.eq_or_lt with he | he
    · subst t
      rw [hG1 ⟨hL.le, le_rfl⟩, sub_self, hfL]
    · exact piecewise_eq_of_notMem _ _ _ he.not_ge
  have hGL : G P = G 0 := by
    rw [hG2 ⟨by dsimp [P]; linarith, le_rfl⟩, hG1 ⟨le_rfl, hL.le⟩,
      show P - L = L by dsimp [P]; ring, hfL, neg_neg]
  let b : AddCircle P → Phase := AddCircle.liftIco P 0 G
  let U := fun t : ℝ => b (t : AddCircle P)
  have huEq {t : ℝ} (ht : t ∈ Icc 0 P) : U t = G t := by
    rcases ht.2.lt_or_eq with ht₂ | rfl
    · exact AddCircle.liftIco_coe_apply ⟨ht.1, by simpa only [zero_add] using ht₂⟩
    · change b (P : AddCircle P) = G P
      have he : (↑P : AddCircle P) = (↑(0 : ℝ) : AddCircle P) := by
        simpa only [zero_add] using AddCircle.coe_add_period P 0
      rw [he, hGL]
      exact AddCircle.liftIco_coe_apply ⟨le_rfl, by simpa only [zero_add] using hP⟩
  have hsurj : ∀ θ : AddCircle P, ∃ t ∈ Ico 0 P, (t : AddCircle P) = θ := by
    intro θ
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    refine ⟨toIcoMod hP 0 t, ?_, coe_mod hP t⟩
    simpa only [zero_add] using toIcoMod_mem_Ico hP 0 t
  have hbc : Continuous b := by
    apply AddCircle.liftIco_continuous
    · simpa only [zero_add] using hGL.symm
    · exact hGc.continuousOn
  have hseparate (s t : ℝ) (hs : s ∈ Icc 0 L) (ht : t ∈ Ioo L P) :
      G s ≠ G t := by
    have hsub : t - L ∈ Ioo 0 L := ⟨sub_pos.mpr ht.1, by dsimp [P] at ht; linarith [ht.2]⟩
    have h₁ : 0 ≤ f s 0 := by
      rcases hs.1.eq_or_lt with h | h
      · simp [← h, hf0]
      rcases hs.2.lt_or_eq with h' | rfl
      · exact (hfx s ⟨h, h'⟩).le
      · simp [hfL, hf0]
    intro he
    rw [hG1 hs, hG2 ⟨ht.1.le, ht.2.le⟩] at he
    have hh : f s 0 = -f (t - L) 0 := congrFun he 0
    linarith [hfx (t - L) hsub]
  have hbI : Function.Injective b := by
    intro a c h
    obtain ⟨s, hs, rfl⟩ := hsurj a
    obtain ⟨t, ht, rfl⟩ := hsurj c
    have he : G s = G t := (huEq ⟨hs.1, hs.2.le⟩).symm.trans (h.trans (huEq ⟨ht.1, ht.2.le⟩))
    congr 1
    rcases le_or_gt s L with hsl | hsl <;> rcases le_or_gt t L with htl | htl
    · rw [hG1 ⟨hs.1, hsl⟩, hG1 ⟨ht.1, htl⟩] at he
      exact hfi ⟨hs.1, hsl⟩ ⟨ht.1, htl⟩ he
    · exact (hseparate s t ⟨hs.1, hsl⟩ ⟨htl, ht.2⟩ he).elim
    · exact (hseparate t s ⟨ht.1, htl⟩ ⟨hsl, hs.2⟩ he.symm).elim
    · rw [hG2 ⟨hsl.le, hs.2.le⟩, hG2 ⟨htl.le, ht.2.le⟩, neg_inj] at he
      have hh := hfi ⟨by linarith, by dsimp [P] at hs; linarith [hs.2]⟩
        ⟨by linarith, by dsimp [P] at ht; linarith [ht.2]⟩ he
      linarith
  have hEall (θ : AddCircle P) : energy q (b θ) = -(1 / (2 * d ^ 2)) := by
    obtain ⟨t, ht, rfl⟩ := hsurj θ
    change energy q (U t) = _
    rw [huEq ⟨ht.1, ht.2.le⟩]
    rcases le_or_gt t L with htl | htl
    · rw [hG1 ⟨ht.1, htl⟩]
      exact hfE t ⟨ht.1, htl⟩
    · rw [hG2 ⟨htl.le, ht.2.le⟩, energy_neg]
      exact hfE _ ⟨by linarith, by dsimp [P] at ht; linarith [ht.2]⟩
  have huPer : Function.Periodic U P := by
    intro t
    exact congrArg b (AddCircle.coe_add_period P t)
  let v := fun t => field q (U t)
  have hvPer : Function.Periodic v P := fun t => congrArg (field q) (huPer t)
  have h1 (a : ℝ) (ha : a ∈ Icc 0 L) (b : ℝ) (hb : b ∈ Icc 0 L) :
      IntervalIntegrable v volume a b ∧ (∫ t in a..b, v t) = U b - U a := by
    have hsub : Icc 0 L ⊆ Icc (0 : ℝ) P := fun t ht => ⟨ht.1, by dsimp [P]; linarith [ht.2]⟩
    have heq (t : ℝ) (ht : t ∈ Icc 0 L) : U t = f t := (huEq (hsub ht)).trans (hG1 ht)
    have hset : uIcc a b ⊆ Icc 0 L := by
      rw [uIcc]
      exact Icc_subset_Icc (le_min ha.1 hb.1) (max_le ha.2 hb.2)
    have hcong : EqOn (fun t => field q (f t)) v (uIcc a b) :=
      fun t ht => congrArg (field q) (heq t (hset ht)).symm
    obtain ⟨hi, hcalc⟩ := hfInt a ha b hb
    exact ⟨hi.congr (hcong.mono uIoc_subset_uIcc), by rw [← intervalIntegral.integral_congr hcong, hcalc, heq a ha, heq b hb]⟩
  have h2 (a : ℝ) (ha : a ∈ Icc L P) (b : ℝ) (hb : b ∈ Icc L P) :
      IntervalIntegrable v volume a b ∧ (∫ t in a..b, v t) = U b - U a := by
    have hsub (t : ℝ) (ht : t ∈ Icc L P) : t - L ∈ Icc 0 L :=
      ⟨sub_nonneg.mpr ht.1, by dsimp [P] at ht; linarith [ht.2]⟩
    have heq (t : ℝ) (ht : t ∈ Icc L P) : U t = -f (t - L) :=
      (huEq ⟨hL.le.trans ht.1, ht.2⟩).trans (hG2 ht)
    have hset : uIcc a b ⊆ Icc L P := by
      rw [uIcc]
      exact Icc_subset_Icc (le_min ha.1 hb.1) (max_le ha.2 hb.2)
    let g := fun t => -field q (f (t + -L))
    have hcong : EqOn g v (uIcc a b) := by
      intro t ht
      dsimp [g, v]
      rw [heq t (hset ht), field_neg, sub_eq_add_neg]
    obtain ⟨hi, hcalc⟩ := hfInt (a - L) (hsub a ha) (b - L) (hsub b hb)
    have ht := hi.neg.comp_add_right (-L)
    simp only [sub_neg_eq_add, sub_add_cancel] at ht
    have hgcalc : (∫ t in a..b, g t) = -f (b - L) - -f (a - L) := by
      dsimp only [g]
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_add_right
        (fun t => field q (f t)) (-L), ← sub_eq_add_neg, ← sub_eq_add_neg, hcalc]
      abel
    exact ⟨ht.congr (hcong.mono uIoc_subset_uIcc), by rw [← intervalIntegral.integral_congr hcong, hgcalc, heq a ha, heq b hb]⟩
  have hpart (b : ℝ) (hb : b ∈ Icc 0 P) :
      IntervalIntegrable v volume 0 b ∧ (∫ t in (0 : ℝ)..b, v t) = U b - U 0 := by
    have h0 : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
    rcases le_or_gt b L with h | h
    · exact h1 0 h0 b ⟨hb.1, h⟩
    · obtain ⟨hi₁, he₁⟩ := h1 0 h0 L ⟨hL.le, le_rfl⟩
      obtain ⟨hi₂, he₂⟩ := h2 L ⟨le_rfl, by dsimp [P]; linarith⟩ b ⟨h.le, hb.2⟩
      refine ⟨hi₁.trans hi₂, ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂, he₁, he₂]
      abel
  obtain ⟨hIntAll, hCalcAll⟩ := periodic_integration hP huPer hvPer
    (hpart P ⟨hP.le, le_rfl⟩).1 (fun x hx => (hpart x hx).2)
  refine ⟨b, (hbc.isClosedEmbedding hbI).isEmbedding, hEall,
    hbc.comp (AddCircle.continuous_mk' P), hIntAll, fun a b => ?_⟩
  change U b = U a + ∫ t in a..b, v t
  rw [hCalcAll]
  abel

end OMA.Chazy

namespace OMA.Chazy

open OMA.S_arxiv_2307_00087
open Set MeasureTheory

def weight (q : ℕ) : Fin 3 → ℕ := ![1, q + 1, 2 * q + 1]

noncomputable def scale (q : ℕ) (r : ℝ) (p : Phase) : Phase :=
  fun i => r ^ weight q i * p i

noncomputable def scaleLinear (q : ℕ) (r : ℝ) : Phase →L[ℝ] Phase :=
  ContinuousLinearMap.pi (fun i => (r ^ weight q i) • ContinuousLinearMap.proj i)

lemma scaleLinear_apply (q : ℕ) (r : ℝ) (p : Phase) : scaleLinear q r p = scale q r p := rfl

lemma scale_continuous (q : ℕ) : Continuous (fun z : ℝ × Phase => scale q z.1 z.2) := by
  apply continuous_pi
  intro i
  unfold scale
  fun_prop

lemma scale_scale (q : ℕ) (r s : ℝ) (p : Phase) :
    scale q r (scale q s p) = scale q (r * s) p := by
  ext i
  simp only [scale, mul_pow, mul_assoc]

lemma scale_one (q : ℕ) (p : Phase) : scale q 1 p = p := by
  ext i
  simp [scale]

lemma energy_scale (q : ℕ) {r : ℝ} (hr : 0 < r) (p : Phase) :
    energy q (scale q r p) = r ^ (2 * q + 2) * energy q p := by
  change r ^ 1 * p 0 * (r ^ (2 * q + 1) * p 2) -
      (r ^ (q + 1) * p 1) ^ 2 / 2 +
      |r ^ 1 * p 0| ^ q * (r ^ 1 * p 0) * (r ^ (q + 1) * p 1) =
    r ^ (2 * q + 2) * (p 0 * p 2 - p 1 ^ 2 / 2 + |p 0| ^ q * p 0 * p 1)
  rw [pow_one, abs_mul, abs_of_pos hr, mul_pow, show 2 * q + 2 = 2 * q + 1 + 1 by omega]
  rw [pow_succ r (2 * q + 1), pow_succ r (2 * q), pow_succ r q, pow_mul r 2 q]
  ring

lemma field_scale {q : ℕ} (hq : 0 < q) {r : ℝ} (hr : 0 < r) (p : Phase) :
    field q (scale q r p) = r ^ q • scale q r (field q p) := by
  ext i
  cases i using Fin.cases with
  | zero =>
    change r ^ (q + 1) * p 1 = r ^ q * (r ^ 1 * p 1)
    simp [pow_succ, mul_assoc]
  | succ i =>
    cases i using Fin.cases with
    | zero =>
      change r ^ (2 * q + 1) * p 2 = r ^ q * (r ^ (q + 1) * p 2)
      have he : 2 * q + 1 = q + (q + 1) := by omega
      rw [he, pow_add, mul_assoc]
    | succ i =>
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      change -|r ^ 1 * p 0| ^ q * (r ^ (2 * q + 1) * p 2) -
          (q + 1 : ℝ) * (|r ^ 1 * p 0| ^ q / (r ^ 1 * p 0)) *
            (r ^ (q + 1) * p 1) ^ 2 =
        r ^ q * (r ^ (2 * q + 1) *
          (-|p 0| ^ q * p 2 - (q + 1 : ℝ) * (|p 0| ^ q / p 0) * p 1 ^ 2))
      rw [pow_one, abs_mul, abs_of_pos hr, mul_pow]
      have hpow : r ^ q = r ^ (q - 1) * r := by
        rw [← pow_succ, Nat.sub_add_cancel hq]
      have he : (r ^ q * |p 0| ^ q) / (r * p 0) = r ^ (q - 1) * (|p 0| ^ q / p 0) := by
        rw [mul_div_mul_comm, hpow, mul_div_cancel_right₀ _ hr.ne']
      have he₂ : r ^ (q - 1) * (r ^ (q + 1)) ^ 2 = r ^ q * r ^ (2 * q + 1) := by
        rw [← pow_mul, ← pow_add, ← pow_add]
        congr 1
        omega
      rw [he]
      calc
        _ = -(r ^ q * |p 0| ^ q) * (r ^ (2 * q + 1) * p 2) -
            (q + 1 : ℝ) * (r ^ (q - 1) * (r ^ (q + 1)) ^ 2) * (|p 0| ^ q / p 0) * p 1 ^ 2 := by
          rw [mul_pow]
          ring
        _ = _ := by rw [he₂]; ring

lemma scaled_trajectory {q : ℕ} (hq : 0 < q) {r : ℝ} (hr : 0 < r)
    {u : ℝ → Phase} (hu : IsTrajectory q u) :
    IsTrajectory q (fun t => scale q r (u (r ^ q * t))) := by
  let k := r ^ q
  let S := scaleLinear q r
  have hk : 0 < k := pow_pos hr _
  have hcon (t : ℝ) : field q (S (u (k * t))) = k • S (field q (u (k * t))) :=
    field_scale hq hr _
  refine ⟨S.continuous.comp (hu.1.comp (by fun_prop)), ?_, ?_⟩
  · intro a b
    have hi := (hu.2.1 (k * a) (k * b)).comp_mul_left (c := k)
    rw [mul_div_cancel_left₀ _ hk.ne', mul_div_cancel_left₀ _ hk.ne'] at hi
    change IntervalIntegrable (fun t => field q (S (u (k * t)))) volume a b
    simp_rw [hcon]
    exact (show IntervalIntegrable (fun t => S (field q (u (k * t)))) volume a b from
      ⟨S.integrable_comp hi.1, S.integrable_comp hi.2⟩).smul k
  · intro a b
    change S (u (k * b)) = S (u (k * a)) + ∫ t in a..b, field q (S (u (k * t)))
    simp_rw [hcon]
    rw [intervalIntegral.integral_smul, intervalIntegral.integral_comp_mul_left
      (fun t => S (field q (u t))) hk.ne', smul_smul, mul_inv_cancel₀ hk.ne', one_smul,
      S.intervalIntegral_comp_comm (hu.2.1 _ _)]
    rw [hu.2.2 (k * a) (k * b), map_add]

noncomputable def radiusFactor (q : ℕ) (r : ℝ) : ℝ :=
  r ^ (1 / ((2 * q + 2 : ℕ) : ℝ))

lemma radiusFactor_pos (q : ℕ) {r : ℝ} (hr : 0 < r) : 0 < radiusFactor q r :=
  Real.rpow_pos_of_pos hr _

lemma radiusFactor_power (q : ℕ) {r : ℝ} (hr : 0 < r) :
    radiusFactor q r ^ (2 * q + 2) = r := by
  unfold radiusFactor
  rw [← Real.rpow_natCast _ (2 * q + 2), ← Real.rpow_mul hr.le, one_div,
    inv_mul_cancel₀ (by positivity : ((2 * q + 2 : ℕ) : ℝ) ≠ 0), Real.rpow_one]

lemma radiusFactor_continuous (q : ℕ) : Continuous (radiusFactor q) := by
  unfold radiusFactor
  exact Real.continuous_rpow_const (by positivity)

lemma cylindrical {q : ℕ} (hq : 0 < q) {P d : ℝ} (hP : 0 < P) (hd : 0 < d)
    {b : AddCircle P → Phase} (hbe : Topology.IsEmbedding b)
    (hE : ∀ θ, energy q (b θ) = -(1 / (2 * d ^ 2)))
    (hU : IsTrajectory q (fun t : ℝ => b (t : AddCircle P))) :
    ∃ (c : OMA.S_arxiv_2307_00087.Circle × Radius → Phase) (T : Radius → ℝ),
      Topology.IsEmbedding c ∧ ∀ r : Radius, 0 < T r ∧ IsTrajectory q (leaf c T r) := by
  let e := AddCircle.homeomorphAddCircle (1 : ℝ) P one_ne_zero hP.ne'
  let base : OMA.S_arxiv_2307_00087.Circle → Phase := b ∘ e
  have hBase : Topology.IsEmbedding base := hbe.comp e.isEmbedding
  let c : OMA.S_arxiv_2307_00087.Circle × Radius → Phase := fun z => scale q (radiusFactor q z.2.val) (base z.1)
  let rExtract : Phase → ℝ := fun p => -(2 * d ^ 2) * energy q p
  have hrc : Continuous rExtract := continuous_const.mul (energy_continuous q)
  have hrExtract (z : OMA.S_arxiv_2307_00087.Circle × Radius) : rExtract (c z) = z.2.val := by
    have hr : 0 < (z.2 : ℝ) := z.2.property
    change -(2 * d ^ 2) * energy q (scale q (radiusFactor q z.2.val) (b (e z.1))) = _
    rw [energy_scale q (radiusFactor_pos q hr), hE, radiusFactor_power q hr]
    field_simp
  let positivePhase := {p : Phase | 0 < rExtract p}
  let C : OMA.S_arxiv_2307_00087.Circle × Radius → positivePhase := fun z => ⟨c z, by
    change 0 < rExtract (c z)
    rw [hrExtract]
    exact z.2.property⟩
  have hc : Continuous c := (scale_continuous q).comp ((radiusFactor_continuous q).comp
    (continuous_subtype_val.comp continuous_snd) |>.prodMk (hBase.continuous.comp continuous_fst))
  have hC : Continuous C := hc.subtype_mk _
  let back : positivePhase → Phase × ℝ := fun p =>
    (scale q ((radiusFactor q (rExtract p.val))⁻¹) p.val, rExtract p.val)
  have hback : Continuous back := by
    have he := hrc.comp (f := fun p : positivePhase => p.val) continuous_subtype_val
    have hf := (radiusFactor_continuous q).comp he
    have hi := hf.inv₀ (fun p => (radiusFactor_pos q p.property).ne')
    exact ((scale_continuous q).comp (hi.prodMk continuous_subtype_val)).prodMk he
  have hcompose : back ∘ C = Prod.map base (fun r : Radius => (r : ℝ)) := by
    funext z
    change (scale q ((radiusFactor q (rExtract (c z)))⁻¹) (c z), rExtract (c z)) =
      (base z.1, (z.2 : ℝ))
    rw [hrExtract]
    dsimp only [c]
    rw [scale_scale, inv_mul_cancel₀ (radiusFactor_pos q z.2.property).ne', scale_one]
  have hCe : Topology.IsEmbedding C := Topology.IsEmbedding.of_comp hC hback
    (by rw [hcompose]; exact hBase.prodMap Topology.IsEmbedding.subtypeVal)
  have hce : Topology.IsEmbedding c := Topology.IsEmbedding.subtypeVal.comp hCe
  let T : Radius → ℝ := fun r => P / radiusFactor q r.val ^ q
  refine ⟨c, T, hce, fun r => ⟨div_pos hP (pow_pos (radiusFactor_pos q r.property) _), ?_⟩⟩
  have hL : leaf c T r = fun t => scale q (radiusFactor q r.val)
      (b (((radiusFactor q r.val ^ q * t : ℝ)) : AddCircle P)) := by
    funext t
    change scale q (radiusFactor q r.val) (b (e (↑(t / T r)))) =
      scale q (radiusFactor q r.val) (b (↑(radiusFactor q r.val ^ q * t)))
    congr 2
    change (((t / T r) * (1⁻¹ * P) : ℝ) : AddCircle P) = ↑(radiusFactor q r.val ^ q * t)
    congr 1
    dsimp [T]
    field_simp [hP.ne', (radiusFactor_pos q r.property).ne']
  rw [hL]
  exact scaled_trajectory hq (radiusFactor_pos q r.property) hU

end OMA.Chazy

open OMA.Chazy

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_00087.main := by
  intro q hq
  obtain ⟨d, δ, u, hd, hδ, hzero, hend, hw, hu⟩ := choose_shot q
  obtain ⟨L, f, hL, hfc, hfi, hfL, hf0, hf1, hfx, hfE, hfInt⟩ :=
    half_orbit hq hd hδ hzero hend hw hu
  obtain ⟨b, hb, hE, hU⟩ := whole_orbit hd hL hfc hfi hfL hf0 hf1 hfx hfE hfInt
  exact cylindrical hq (by positivity : 0 < 2 * L) hd hb hE hU
