import OMAReductions.R_mo_510489_R2_H2_R1_H1_R1

-- Adapted from the grid enclosure argument of #226957 by @yizhizhangxiu.
section BundlePart001





/-!
# Crosscut geometry and transfer

These lemmas use the registered definitions. The final transfer lemma isolates
the geometric inputs needed for the reduction to domains with no half-plane.
-/

open Set
open scoped BigOperators NNReal

namespace Mo510489

open OMA.S_mo_510489

private theorem sum_partition_sub (n : ℕ) (t : Fin (n + 1) → ℝ) :
    (∑ i : Fin n, (t i.succ - t i.castSucc)) = t (Fin.last n) - t 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have ht := ih (fun i => t i.succ)
    simp only [Fin.succ_last] at ht
    simp only [Fin.castSucc_zero, Fin.castSucc_succ]
    rw [ht]
    ring

/-- The registered polygonal-partition length bound follows from an interval Lipschitz bound. -/
theorem length_le_of_lipschitz {γ : Curve} {K : ℝ≥0}
    (h : LipschitzOnWith K γ interval) : LengthLE γ K := by
  intro n t hmono ht0 ht1
  have hmem (i : Fin (n + 1)) : t i ∈ interval := by
    exact ⟨ht0 ▸ hmono.monotone (Fin.zero_le i),
      ht1 ▸ hmono.monotone (Fin.le_last i)⟩
  calc
    (∑ i : Fin n, dist (γ (t i.castSucc)) (γ (t i.succ))) ≤
        ∑ i : Fin n, (K : ℝ) * (t i.succ - t i.castSucc) := by
      apply Finset.sum_le_sum
      intro i _
      have hi := hmono (Fin.castSucc_lt_succ (i := i))
      simpa [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hi.le), neg_sub] using
        h.dist_le_mul _ (hmem i.castSucc) _ (hmem i.succ)
    _ = K := by rw [← Finset.mul_sum, sum_partition_sub, ht0, ht1]; ring

/-- Lipschitz maps multiply the registered upper length bound. -/
theorem length_le_comp {f : Plane → Plane} {K : ℝ≥0} (hf : LipschitzWith K f)
    {γ : Curve} {b : ℝ} (hγ : LengthLE γ b) :
    LengthLE (f ∘ γ) ((K : ℝ) * b) := by
  intro n t hmono ht0 ht1
  calc
    (∑ i : Fin n, dist ((f ∘ γ) (t i.castSucc)) ((f ∘ γ) (t i.succ))) ≤
        ∑ i : Fin n, (K : ℝ) * dist (γ (t i.castSucc)) (γ (t i.succ)) :=
      Finset.sum_le_sum fun i _ => hf.dist_le_mul _ _
    _ ≤ (K : ℝ) * b := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hγ n t hmono ht0 ht1) K.2

theorem isPath_map {f : Plane → Plane} (hf : Continuous f)
    {U : Set Plane} {x y : Plane} {γ : Curve} (h : IsPath U x y γ) :
    IsPath (f '' U) (f x) (f y) (f ∘ γ) :=
  ⟨hf.comp_continuousOn h.1, fun _ ht => ⟨γ _, h.2.1 ht, rfl⟩,
    congrArg f h.2.2.1, congrArg f h.2.2.2⟩

theorem crosscut_map (e : Plane ≃ₜ Plane)
    {U : Set Plane} {γ : Curve} (h : IsCrosscut U γ) :
    IsCrosscut (e '' U) (e ∘ γ) := by
  refine ⟨e.continuous.comp_continuousOn h.1, ?_, ?_, ?_, ?_⟩
  · exact fun _ hx _ hy eq => h.2.1 hx hy (e.injective eq)
  · rw [← e.image_frontier]
    exact ⟨γ 0, h.2.2.1, rfl⟩
  · rw [← e.image_frontier]
    exact ⟨γ 1, h.2.2.2.1, rfl⟩
  · exact fun _ ht => ⟨γ _, h.2.2.2.2 ht, rfl⟩

/-- Homeomorphisms preserve the based-loop definition used by this problem. -/
theorem simplyConnected_image (e : Plane ≃ₜ Plane) {U : Set Plane}
    (hU : OMA.S_mo_510489.IsSimplyConnected U) : OMA.S_mo_510489.IsSimplyConnected (e '' U) := by
  refine ⟨hU.1.image e, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    obtain ⟨γ, hγ⟩ := hU.2.1 x hx y hy
    exact ⟨e ∘ γ, isPath_map e.continuous hγ⟩
  · rintro _ ⟨x, hx, rfl⟩ γ hγ
    have hback : IsPath U x x (e.symm ∘ γ) := by
      simpa [Set.image_image, Function.comp_def] using isPath_map e.symm.continuous hγ
    obtain ⟨H, hH, hHU, hh, hv⟩ := hU.2.2 x hx (e.symm ∘ γ) hback
    refine ⟨e ∘ H, e.continuous.comp_continuousOn hH,
      fun _ ht => ⟨H _, hHU ht, rfl⟩, ?_, ?_⟩
    · intro s hs
      obtain ⟨h0, h1⟩ := hh s hs
      exact ⟨by simp [h0], congrArg e h1⟩
    · intro t ht
      obtain ⟨h0, h1⟩ := hv t ht
      exact ⟨congrArg e h0, congrArg e h1⟩

/-- A common Lipschitz constant for a homeomorphism and its inverse squares
the quasiconvexity constant when the paths are transported. -/
theorem componentsQuasiconvex_image (e : Plane ≃ₜ Plane) {K : ℝ≥0}
    (hK : 0 < K) (he : LipschitzWith K e) (hi : LipschitzWith K e.symm)
    {U : Set Plane} {C : ℝ} (hC : 0 ≤ C) (hU : ComponentsQuasiconvex U C) :
    ComponentsQuasiconvex (e '' U) ((K : ℝ) ^ 2 * C) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ ⟨γ, hγ⟩ ε hε
  have hKreal : 0 < (K : ℝ) := by exact_mod_cast hK
  have hback : ∃ δ : Curve, IsPath U x y δ :=
    ⟨e.symm ∘ γ, by
      simpa [Set.image_image, Function.comp_def] using isPath_map e.symm.continuous hγ⟩
  obtain ⟨δ, hδ, hlen⟩ := hU x hx y hy hback (ε / K) (div_pos hε hKreal)
  refine ⟨e ∘ δ, isPath_map e.continuous hδ, ?_⟩
  have hb := length_le_comp he hlen
  have hdist := mul_le_mul_of_nonneg_left (hi.dist_le_mul (e x) (e y)) (mul_nonneg K.2 hC)
  simp only [e.symm_apply_apply] at hdist
  have hcancel : (K : ℝ) * (ε / K) = ε := by field_simp
  intro n t hmono ht0 ht1
  refine (hb n t hmono ht0 ht1).trans ?_
  rw [mul_add, hcancel]
  calc
    (K : ℝ) * (C * dist x y) + ε ≤ (K : ℝ) * C * ((K : ℝ) * dist (e x) (e y)) + ε := by
      rw [← mul_assoc]
      exact add_le_add_left hdist ε
    _ = _ := by ring

/-- The remainder of an image decomposition is the image of the original remainder. -/
theorem remainder_image (e : Plane ≃ₜ Plane) (U : Set Plane) (cuts : Set Curve) :
    remainder (e '' U) ((fun γ : Curve => e ∘ γ) '' cuts) = e '' remainder U cuts := by
  have hUnion :
      (⋃ δ ∈ (fun γ : Curve => e ∘ γ) '' cuts, δ '' Ioo (0 : ℝ) 1) =
        e '' (⋃ γ ∈ cuts, γ '' Ioo (0 : ℝ) 1) := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
    constructor
    · rintro ⟨δ, ⟨γ, hγ, rfl⟩, t, ht, rfl⟩
      exact ⟨γ t, ⟨γ, hγ, t, ht, rfl⟩, rfl⟩
    · rintro ⟨v, ⟨γ, hγ, t, ht, rfl⟩, rfl⟩
      exact ⟨e ∘ γ, ⟨γ, hγ, rfl⟩, t, ht, rfl⟩
  unfold remainder
  rw [hUnion, Set.image_sdiff e.injective]

/-- A decomposition of one domain with a specified quasiconvexity constant. -/
def Decomposes (U : Set Plane) (C : ℝ) : Prop :=
  ∃ cuts : Set Curve,
    cuts.Countable ∧ (∀ γ ∈ cuts, IsCrosscut U γ) ∧
    (∀ γ ∈ cuts, ∀ δ ∈ cuts, γ ≠ δ → Disjoint (γ '' Ioo 0 1) (δ '' Ioo 0 1)) ∧
    IsOpen (remainder U cuts) ∧ ComponentsQuasiconvex (remainder U cuts) C

theorem decomposes_image (e : Plane ≃ₜ Plane) {K : ℝ≥0}
    (hK : 0 < K) (he : LipschitzWith K e) (hi : LipschitzWith K e.symm)
    {U : Set Plane} {C : ℝ} (hC : 0 ≤ C) (hU : Decomposes U C) :
    Decomposes (e '' U) ((K : ℝ) ^ 2 * C) := by
  obtain ⟨cuts, hcount, hcut, hdisj, hopen, hquasi⟩ := hU
  refine ⟨(fun γ : Curve => e ∘ γ) '' cuts, hcount.image _, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    exact crosscut_map e (hcut γ hγ)
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨δ, hδ, rfl⟩ hne
    have hγδ : γ ≠ δ := fun h => hne (congrArg (fun g : Curve => e ∘ g) h)
    simpa only [Set.image_comp] using disjoint_image_of_injective e.injective (hdisj γ hγ δ hδ hγδ)
  · rw [remainder_image]
    exact e.isOpenMap _ hopen
  · rw [remainder_image]
    exact componentsQuasiconvex_image e hK he hi hC hquasi

/-- Convex open domains need no cuts. -/
theorem decomposes_convex {U : Set Plane} (ho : IsOpen U) (hc : Convex ℝ U) :
    Decomposes U 1 := by
  refine ⟨∅, countable_empty, by simp, by simp, ?_, ?_⟩
  · simpa [remainder] using ho
  · have hr : remainder U ∅ = U := by simp [remainder]
    rw [hr]
    intro x hx y hy _ ε hε
    let γ : Curve := fun t => x + t • (y - x)
    refine ⟨γ, ⟨(continuous_const.add (continuous_id.smul continuous_const)).continuousOn,
      ?_, by simp [γ], by simp [γ]⟩, ?_⟩
    · intro t ht
      have h := hc hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring : 1 - t + t = 1)
      convert h using 1
      dsimp [γ]
      module
    · let K : ℝ≥0 := ⟨dist x y, dist_nonneg⟩
      have hγ : LipschitzOnWith K γ interval := by
        rw [lipschitzOnWith_iff_dist_le_mul]
        intro s _ t _
        have h : γ s - γ t = (s - t) • (y - x) := by
          dsimp [γ]
          module
        rw [dist_eq_norm, h, norm_smul, ← dist_eq_norm y x, dist_comm y x, Real.dist_eq]
        change |s - t| * dist x y ≤ dist x y * |s - t|
        exact le_of_eq (mul_comm _ _)
      have hb := length_le_of_lipschitz hγ
      intro n t ht h0 h1
      exact (hb n t ht h0 h1).trans (by change dist x y ≤ 1 * dist x y + ε; linarith)

/-- The exact registered goal follows from the bounded-geometry result and a
bi-Lipschitz normalization into its domain of applicability. -/
theorem crosscutDecomposition_of_normalization
    (Good : Set Plane → Prop) (A : ℝ) (hA : 1 ≤ A)
    (restricted : ∀ V : Set Plane, IsOpen V → OMA.S_mo_510489.IsSimplyConnected V → Good V → Decomposes V A)
    (normalize : ∀ U : Set Plane, IsOpen U → OMA.S_mo_510489.IsSimplyConnected U →
      U ≠ univ → ∃ e : Plane ≃ₜ Plane,
        LipschitzWith 2 e ∧ LipschitzWith 2 e.symm ∧ Good (e '' U)) :
    CrosscutDecomposition := by
  refine ⟨4 * A, by linarith, ?_⟩
  intro U ho hs
  change Decomposes U (4 * A)
  by_cases hU : U = univ
  · subst U
    obtain ⟨cuts, hcount, hcut, hdisj, hopen, hq⟩ := decomposes_convex isOpen_univ convex_univ
    refine ⟨cuts, hcount, hcut, hdisj, hopen, ?_⟩
    intro x hx y hy hpath ε hε
    obtain ⟨γ, hγ, hl⟩ := hq x hx y hy hpath ε hε
    refine ⟨γ, hγ, ?_⟩
    intro n t ht h0 h1
    have hc : (1 : ℝ) ≤ 4 * A := by linarith
    exact (hl n t ht h0 h1).trans
      (add_le_add_left (mul_le_mul_of_nonneg_right hc dist_nonneg) ε)
  · obtain ⟨e, he, hi, hg⟩ := normalize U ho hs hU
    have h := restricted (e '' U) (e.isOpenMap _ ho) (simplyConnected_image e hs) hg
    have result := decomposes_image e.symm (K := 2) (by norm_num) hi
      (by simpa using he) (by linarith : 0 ≤ A) h
    simpa [Set.image_image, Function.comp_def, show (2 : ℝ) ^ 2 = 4 by norm_num] using result

end Mo510489
end BundlePart001


/- Source module: Mo510489.Twist -/
section BundlePart002




/-!
# The metric estimate for the logarithmic radial twist

This treats an arbitrary 1-Lipschitz angle function. The choice of angles
sending a given unbounded complement into the desired configuration is separate.
-/

namespace Mo510489

noncomputable section

open OMA.S_mo_510489

/-- Multiplying by a unit complex number rotates each circle independently.
Mathlib defines `Real.log 0 = 0`; the factor `z` makes the twist fix zero. -/
def radialTwist (φ : ℝ → ℝ) (z : ℂ) : ℂ :=
  z * Complex.exp (Complex.I * (φ (Real.log ‖z‖) : ℂ))

@[simp] theorem norm_radialTwist (φ : ℝ → ℝ) (z : ℂ) : ‖radialTwist φ z‖ = ‖z‖ := by
  simp [radialTwist, Complex.norm_exp_I_mul_ofReal]

private theorem phase_dist_le (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ |a - b| := by
  have he : Complex.exp (Complex.I * (a : ℂ)) =
      Complex.exp (Complex.I * (b : ℂ)) * Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, Complex.ofReal_sub]
    congr 1
    ring
  rw [he, ← mul_sub_one, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := a - b)

private theorem radialTwist_bound_of_norm_le (φ : ℝ → ℝ) (hφ : LipschitzWith 1 φ)
    (z w : ℂ) (hle : ‖w‖ ≤ ‖z‖) :
    ‖radialTwist φ z - radialTwist φ w‖ ≤ 2 * ‖z - w‖ := by
  by_cases hw : w = 0
  · subst w
    simpa [radialTwist, norm_mul, Complex.norm_exp_I_mul_ofReal] using
      (show ‖z‖ ≤ 2 * ‖z‖ by linarith [norm_nonneg z])
  let a := φ (Real.log ‖z‖)
  let b := φ (Real.log ‖w‖)
  let u := Complex.exp (Complex.I * (a : ℂ))
  let v := Complex.exp (Complex.I * (b : ℂ))
  have hu : ‖u‖ = 1 := Complex.norm_exp_I_mul_ofReal a
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hzpos : 0 < ‖z‖ := hwpos.trans_le hle
  have hlog : Real.log ‖w‖ ≤ Real.log ‖z‖ := Real.log_le_log hwpos hle
  have hangle : |a - b| ≤ Real.log ‖z‖ - Real.log ‖w‖ := by
    have hd := hφ.dist_le_mul (Real.log ‖z‖) (Real.log ‖w‖)
    simpa [a, b, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlog)] using hd
  have hratio : ‖w‖ * (Real.log ‖z‖ - Real.log ‖w‖) ≤ ‖z‖ - ‖w‖ := by
    rw [← Real.log_div hzpos.ne' hwpos.ne']
    calc
      _ ≤ ‖w‖ * (‖z‖ / ‖w‖ - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hzpos hwpos)) hwpos.le
      _ = ‖z‖ - ‖w‖ := by field_simp
  calc
    ‖radialTwist φ z - radialTwist φ w‖ = ‖(z - w) * u + w * (u - v)‖ := by
      change ‖z * u - w * v‖ = _
      congr 1
      ring
    _ ≤ ‖(z - w) * u‖ + ‖w * (u - v)‖ := norm_add_le _ _
    _ = ‖z - w‖ + ‖w‖ * ‖u - v‖ := by rw [norm_mul, norm_mul, hu, mul_one]
    _ ≤ ‖z - w‖ + ‖w‖ * (Real.log ‖z‖ - Real.log ‖w‖) :=
      add_le_add_right (mul_le_mul_of_nonneg_left ((phase_dist_le a b).trans hangle) hwpos.le) _
    _ ≤ ‖z - w‖ + (‖z‖ - ‖w‖) := add_le_add_right hratio _
    _ ≤ 2 * ‖z - w‖ := by linarith [norm_sub_norm_le z w]

/-- The forward radial twist has Lipschitz constant at most 2. -/
theorem lipschitz_radialTwist {φ : ℝ → ℝ} (hφ : LipschitzWith 1 φ) :
    LipschitzWith 2 (radialTwist φ) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro z w
  simp only [dist_eq_norm, NNReal.coe_ofNat]
  rcases le_total ‖w‖ ‖z‖ with h | h
  · exact radialTwist_bound_of_norm_le φ hφ z w h
  · simpa only [norm_sub_rev] using radialTwist_bound_of_norm_le φ hφ w z h

private theorem radialTwist_neg_radialTwist (φ : ℝ → ℝ) (z : ℂ) :
    radialTwist (-φ) (radialTwist φ z) = z := by
  rw [radialTwist, norm_radialTwist]
  rw [show (-φ) (Real.log ‖z‖) = -(φ (Real.log ‖z‖)) from rfl]
  rw [radialTwist]
  rw [mul_assoc, ← Complex.exp_add, Complex.ofReal_neg, mul_neg, add_neg_cancel,
    Complex.exp_zero, mul_one]

/-- The twist and its inverse form a homeomorphism of the complex plane. -/
def radialTwistHomeomorph (φ : ℝ → ℝ) (hφ : LipschitzWith 1 φ) : ℂ ≃ₜ ℂ where
  toFun := radialTwist φ
  invFun := radialTwist (-φ)
  left_inv := radialTwist_neg_radialTwist φ
  right_inv z := by simpa using radialTwist_neg_radialTwist (-φ) z
  continuous_toFun := (lipschitz_radialTwist hφ).continuous
  continuous_invFun := (lipschitz_radialTwist hφ.neg).continuous

/-- Transfer the metric bound to the exact `Plane` used by the statement. -/
theorem exists_plane_radialTwist (φ : ℝ → ℝ) (hφ : LipschitzWith 1 φ) :
    ∃ e : Plane ≃ₜ Plane, LipschitzWith 2 e ∧ LipschitzWith 2 e.symm ∧
      ∀ z, Complex.orthonormalBasisOneI.repr.symm (e z) =
        radialTwist φ (Complex.orthonormalBasisOneI.repr.symm z) := by
  let i := Complex.orthonormalBasisOneI.repr.symm
  let twist := radialTwistHomeomorph φ hφ
  refine ⟨i.toHomeomorph.trans (twist.trans i.symm.toHomeomorph), ?_, ?_, ?_⟩
  · change LipschitzWith 2 (fun z : Plane => i.symm (radialTwist φ (i z)))
    simpa only [one_mul, mul_one, Function.comp_def] using
      i.symm.isometry.lipschitz.comp ((lipschitz_radialTwist hφ).comp i.isometry.lipschitz)
  · change LipschitzWith 2 (fun z : Plane => i.symm (radialTwist (-φ) (i z)))
    simpa only [one_mul, mul_one, Function.comp_def] using
      i.symm.isometry.lipschitz.comp ((lipschitz_radialTwist hφ.neg).comp i.isometry.lipschitz)
  · intro z
    change i (i.symm (radialTwist φ (i z))) = _
    exact i.apply_symm_apply _

end

end Mo510489
end BundlePart002


/- Source module: Mo510489.Normalization -/
section BundlePart003




/-!
# Normalizing domains with unbounded complement

Use sparse logarithmic radii so the principal arguments already form
1-Lipschitz data. Mathlib's real-valued Lipschitz extension fills the gaps.
-/

namespace Mo510489

open Set
open scoped InnerProductSpace ComplexConjugate
open OMA.S_mo_510489

private theorem exists_separated_log_radii {E : Set ℂ} (hE : ¬ Bornology.IsBounded E) :
    ∃ z : ℕ → ℂ, (∀ n, z n ∈ E) ∧ (∀ n : ℕ, (n : ℝ) + 1 ≤ ‖z n‖) ∧
      ∀ n, Real.log ‖z n‖ + 2 * Real.pi ≤ Real.log ‖z (n + 1)‖ := by
  classical
  have hex (r : ℝ) : ∃ w ∈ E, r < ‖w‖ := by
    by_contra! h
    exact hE (isBounded_iff_forall_norm_le.mpr ⟨r, h⟩)
  choose pick hpE hp using hex
  let bound (w : ℂ) := max (‖w‖ + 1) (Real.exp (Real.log ‖w‖ + 2 * Real.pi))
  let z : ℕ → ℂ := Nat.rec (pick 1) (fun _ w => pick (bound w))
  have hmem (n : ℕ) : z n ∈ E := by
    cases n with
    | zero => exact hpE 1
    | succ n => exact hpE (bound (z n))
  have hgrow (n : ℕ) : ‖z n‖ + 1 < ‖z (n + 1)‖ :=
    (le_max_left _ _).trans_lt (hp (bound (z n)))
  have hnorm (n : ℕ) : (n : ℝ) + 1 ≤ ‖z n‖ := by
    induction n with
    | zero => simpa [z] using (hp 1).le
    | succ n hn =>
      push_cast
      linarith [hgrow n]
  refine ⟨z, hmem, hnorm, fun n => ?_⟩
  have h := (le_max_right (‖z n‖ + 1)
    (Real.exp (Real.log ‖z n‖ + 2 * Real.pi))).trans_lt (hp (bound (z n)))
  have hlog := Real.log_le_log (Real.exp_pos _) h.le
  simpa only [Real.log_exp] using hlog

private theorem exists_lipschitz_log_interpolant {t a : ℕ → ℝ}
    (hgap : ∀ n, t n + 2 * Real.pi ≤ t (n + 1))
    (ha : ∀ n, |a n| ≤ Real.pi) :
    ∃ φ : ℝ → ℝ, LipschitzWith 1 φ ∧ ∀ n, φ (t n) = a n := by
  classical
  have hπ := Real.pi_pos
  have hmono : StrictMono t := strictMono_nat_of_lt_succ fun n => by linarith [hgap n]
  let f (x : ℝ) : ℝ := if h : x ∈ range t then a (Classical.choose h) else 0
  have hf (n : ℕ) : f (t n) = a n := by
    dsimp only [f]
    rw [dif_pos (mem_range_self n)]
    exact congrArg a (hmono.injective (Classical.choose_spec (mem_range_self n)))
  have hpair (m n : ℕ) (hmn : m < n) : dist (a n) (a m) ≤ dist (t n) (t m) := by
    have hs := hmono.monotone (Nat.succ_le_of_lt hmn)
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hmono hmn).le)]
    have hb := abs_sub (a n) (a m)
    linarith [hgap m, ha n, ha m]
  have hlip : LipschitzOnWith 1 f (range t) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
    rw [hf n, hf m, NNReal.coe_one, one_mul]
    rcases lt_trichotomy m n with h | rfl | h
    · exact hpair m n h
    · simp
    · rw [dist_comm (a n), dist_comm (t n)]
      exact hpair n m h
  obtain ⟨φ, hφ, heq⟩ := hlip.extend_real
  exact ⟨φ, hφ, fun n => (heq (mem_range_self n)).symm.trans (hf n)⟩

private theorem radialTwist_of_phase {φ : ℝ → ℝ} {z d : ℂ} (hz : z ≠ 0) (hd : ‖d‖ = 1)
    (hφ : φ (Real.log ‖z‖) = Complex.arg (d * conj z)) :
    radialTwist φ z = (‖z‖ : ℂ) * d := by
  have hnorm : ‖d * conj z‖ = ‖z‖ := by simp [hd]
  have hphase := Complex.norm_mul_exp_arg_mul_I (d * conj z)
  rw [hnorm, mul_comm (_ : ℂ) Complex.I] at hphase
  have hprod : z * conj z = (‖z‖ : ℂ) ^ 2 := by
    rw [Complex.mul_conj, ← Complex.sq_norm, Complex.ofReal_pow]
  have hne : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  apply (mul_right_inj' hne).mp
  rw [radialTwist, hφ]
  let p := Complex.exp (Complex.I * (Complex.arg (d * conj z) : ℂ))
  change (‖z‖ : ℂ) * (z * p) = _
  calc
    (‖z‖ : ℂ) * (z * p) = z * ((‖z‖ : ℂ) * p) := by ring
    _ = z * (d * conj z) := by rw [hphase]
    _ = d * (z * conj z) := by ring
    _ = (‖z‖ : ℂ) * ((‖z‖ : ℂ) * d) := by rw [hprod]; ring

/-- Prescribe arbitrary unit directions at a sequence of points in an unbounded set. -/
theorem exists_twist_on_rays {E : Set ℂ} (hE : ¬ Bornology.IsBounded E)
    (d : ℕ → ℂ) (hd : ∀ n, ‖d n‖ = 1) :
    ∃ (φ : ℝ → ℝ) (z : ℕ → ℂ), LipschitzWith 1 φ ∧
      (∀ n, z n ∈ E) ∧ (∀ n : ℕ, (n : ℝ) + 1 ≤ ‖z n‖) ∧
      ∀ n, radialTwist φ (z n) = (‖z n‖ : ℂ) * d n := by
  obtain ⟨z, hmem, hnorm, hgap⟩ := exists_separated_log_radii hE
  obtain ⟨φ, hφ, hval⟩ := exists_lipschitz_log_interpolant hgap
    (fun n => Complex.abs_arg_le_pi (d n * conj (z n)))
  refine ⟨φ, z, hφ, hmem, hnorm, fun n => radialTwist_of_phase ?_ (hd n) (hval n)⟩
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact norm_pos_iff.mp (by linarith [hnorm n])

private def axisDirection : Fin 4 → ℂ := ![1, -1, Complex.I, -Complex.I]

private theorem norm_axisDirection (j : Fin 4) : ‖axisDirection j‖ = 1 := by
  fin_cases j <;> simp [axisDirection]

private theorem exists_axis_inner_pos {v : ℂ} (hv : v ≠ 0) :
    ∃ j : Fin 4, 0 < ⟪axisDirection j, v⟫_ℝ := by
  by_contra! h
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  have h₃ := h 3
  have hre : v.re = 0 := by
    norm_num [axisDirection, Complex.inner, Complex.mul_re] at h₀ h₁
    linarith
  have him : v.im = 0 := by
    rw [show axisDirection (2 : Fin 4) = Complex.I from rfl] at h₂
    rw [show axisDirection (3 : Fin 4) = -Complex.I from rfl] at h₃
    norm_num [Complex.inner, Complex.mul_re] at h₂ h₃
    linarith
  exact hv (Complex.ext (by simpa using hre) (by simpa using him))

private theorem exists_twist_meets_halfPlanes {E : Set ℂ} (hE : ¬ Bornology.IsBounded E) :
    ∃ φ : ℝ → ℝ, LipschitzWith 1 φ ∧
      ∀ v : ℂ, v ≠ 0 → ∀ b : ℝ, ∃ w ∈ E, b < ⟪radialTwist φ w, v⟫_ℝ := by
  let j (n : ℕ) : Fin 4 := ⟨n % 4, Nat.mod_lt _ (by decide)⟩
  obtain ⟨φ, z, hφ, hz, hnorm, hval⟩ :=
    exists_twist_on_rays hE (fun n => axisDirection (j n)) (fun n => norm_axisDirection (j n))
  refine ⟨φ, hφ, fun v hv b => ?_⟩
  obtain ⟨k, hk⟩ := exists_axis_inner_pos hv
  obtain ⟨N, hN⟩ := exists_nat_gt (b / ⟪axisDirection k, v⟫_ℝ)
  let n : ℕ := 4 * N + k.val
  have hnk : j n = k := by
    apply Fin.ext
    change (4 * N + k.val) % 4 = k.val
    rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt k.isLt]
  have hNn : (N : ℝ) ≤ (n : ℝ) := by
    dsimp [n]
    norm_cast
    omega
  refine ⟨z n, hz n, ?_⟩
  rw [hval, hnk]
  change b < ⟪‖z n‖ • axisDirection k, v⟫_ℝ
  rw [real_inner_smul_left]
  exact ((div_lt_iff₀ hk).mp hN).trans_le
    (mul_le_mul_of_nonneg_right (by linarith [hnorm n]) hk.le)

/-- Every open half-plane meets the image of an unbounded planar set under
some homeomorphism with forward and inverse Lipschitz constants at most 2. -/
theorem exists_bilipschitz_meets_halfPlanes {E : Set Plane} (hE : ¬ Bornology.IsBounded E) :
    ∃ e : Plane ≃ₜ Plane, LipschitzWith 2 e ∧ LipschitzWith 2 e.symm ∧
      ∀ v : Plane, v ≠ 0 → ∀ b : ℝ, ∃ z ∈ e '' E, b < ⟪z, v⟫_ℝ := by
  let i := Complex.orthonormalBasisOneI.repr.symm
  have himg : ¬ Bornology.IsBounded (i '' E) := by
    intro h
    obtain ⟨R, hR⟩ := h.exists_norm_le
    apply hE
    refine isBounded_iff_forall_norm_le.mpr ⟨R, fun z hz => ?_⟩
    simpa only [i.norm_map] using hR (i z) (mem_image_of_mem i hz)
  obtain ⟨φ, hφ, hhit⟩ := exists_twist_meets_halfPlanes himg
  obtain ⟨e, he, hei, heq⟩ := exists_plane_radialTwist φ hφ
  refine ⟨e, he, hei, fun v hv b => ?_⟩
  obtain ⟨_, ⟨z, hz, rfl⟩, hlt⟩ := hhit (i v) (fun h => hv (i.injective (by simpa using h))) b
  refine ⟨e z, mem_image_of_mem e hz, ?_⟩
  rw [show ⟪e z, v⟫_ℝ = ⟪i (e z), i v⟫_ℝ from (i.inner_map_map _ _).symm, heq z]
  exact hlt

end Mo510489
end BundlePart003


/- Source module: Mo510489.Complement -/
section BundlePart004




/-!
# Unboundedness of the complement and the reduction to half-plane-free domains
-/

namespace Mo510489

open Set
open scoped InnerProductSpace
open OMA.S_mo_510489 hiding IsSimplyConnected

/-- The registered path and based homotopy condition implies Mathlib's
simply connectedness of the same domain. -/
theorem simplyConnected_of_registered {U : Set Plane}
    (hs : OMA.S_mo_510489.IsSimplyConnected U) : IsSimplyConnected U := by
  rw [isSimplyConnected_iff_exists_homotopy_refl_forall_mem]
  constructor
  · obtain ⟨x, hx⟩ := hs.1
    refine ⟨x, hx, fun y hy => ?_⟩
    obtain ⟨γ, hγ⟩ := hs.2.1 x hx y hy
    let p : Path x y :=
      ⟨⟨fun t => γ t, hγ.1.domRestrict⟩, hγ.2.2.1, hγ.2.2.2⟩
    exact ⟨p, fun t => hγ.2.1 t.property⟩
  · intro x p hp
    have hpath : IsPath U x x p.extend := by
      refine ⟨p.continuous_extend.continuousOn, ?_, p.extend_zero, p.extend_one⟩
      intro s hs
      rw [p.extend_apply hs]
      exact hp ⟨s, hs⟩
    obtain ⟨H, hHc, hHU, hends, hbased⟩ := hs.2.2 x (by simpa using hp 0) p.extend hpath
    let valPair (p : unitInterval × unitInterval) : ℝ × ℝ := (p.1.val, p.2.val)
    have hc : Continuous valPair :=
      (continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)
    let F : p.Homotopy (Path.refl x) :=
      { toFun := H ∘ valPair
        continuous_toFun := hHc.comp_continuous hc (fun t => ⟨t.1.property, t.2.property⟩)
        map_zero_left := fun s => (hends s s.property).1.trans (p.extend_apply s.property)
        map_one_left := fun s => (hends s s.property).2
        prop' := by
          intro t s hs
          rcases hs with hs | hs
          · have he : s = 0 := hs
            subst s
            exact (hbased t t.property).1.trans p.source.symm
          · have he : s = 1 := hs
            subst s
            exact (hbased t t.property).2.trans p.target.symm }
    exact ⟨F, fun t => hHU (show valPair t ∈ interval ×ˢ interval from ⟨t.1.property, t.2.property⟩)⟩

private theorem unbounded_complement_complex {U : Set ℂ} (hopen : IsOpen U)
    (hs : IsSimplyConnected U) {a : ℂ} (ha : a ∉ U) : ¬ Bornology.IsBounded Uᶜ := by
  intro hbounded
  obtain ⟨M, hM⟩ := hbounded.exists_norm_le
  let R : ℝ := max M 0 + ‖a‖ + 1
  have hR : 0 < R := by
    dsimp [R]
    linarith [le_max_right M (0 : ℝ), norm_nonneg a]
  let p (t : ℝ) : ℂ := t * Complex.I
  let loop (t : ℝ) : ℂ := a + (R : ℂ) * Complex.exp (p t)
  have hp : Continuous p := Complex.continuous_ofReal.mul continuous_const
  have hloop : Continuous loop :=
    continuous_const.add (continuous_const.mul (Complex.continuous_exp.comp hp))
  have hsub (t : ℝ) : loop t - a = (R : ℂ) * Complex.exp (p t) := by simp [loop]
  have hmem (t : ℝ) : loop t ∈ U := by
    by_contra h
    have hb := hM (loop t) h
    have htriangle := norm_sub_le (loop t) a
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
      Complex.norm_exp_ofReal_mul_I, mul_one] at htriangle
    dsimp [R] at htriangle
    linarith [le_max_left M (0 : ℝ)]
  obtain ⟨f, hfc, hf⟩ := Complex.exists_continuousOn_eqOn_exp_comp hs hopen
    (continuous_id.sub continuous_const).continuousOn (g := fun z => z - a) (by
      rintro ⟨z, hz, hza⟩
      exact ha ((sub_eq_zero.mp hza) ▸ hz))
  have hexp (t : ℝ) : Complex.exp (f (loop t)) = (R : ℂ) * Complex.exp (p t) :=
    (hf (hmem t)).trans (hsub t)
  let l (t : ℝ) := f (loop t) - f (loop 0)
  have hl : Continuous l := (hfc.comp_continuous hloop hmem).sub continuous_const
  have hpzero : p 0 = 0 := by simp [p]
  let expLift (z : ℂ) : {w : ℂ // w ≠ 0} := ⟨Complex.exp z, Complex.exp_ne_zero z⟩
  have heq : expLift ∘ l = expLift ∘ p := by
    funext t
    apply Subtype.ext
    change Complex.exp (f (loop t) - f (loop 0)) = Complex.exp (p t)
    rw [Complex.exp_sub, hexp, hexp, hpzero, Complex.exp_zero, mul_one, mul_div_cancel_left₀]
    exact_mod_cast hR.ne'
  have hlp : l = p :=
    Complex.isCoveringMap_exp.eq_of_comp_eq hl hp heq 0 (by simp [l, hpzero])
  have hturn : loop (2 * Real.pi) = loop 0 := by
    have hexpturn : Complex.exp (p (2 * Real.pi)) = 1 := by
      simp [p, Complex.exp_two_pi_mul_I]
    simp [loop, hexpturn, hpzero]
  have hzero : p (2 * Real.pi) = 0 := by
    rw [← hlp]
    simp [l, hturn]
  have hne : (↑(2 * Real.pi) : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  exact (mul_ne_zero hne Complex.I_ne_zero) hzero

/-- A proper simply connected open domain has unbounded complement. -/
theorem unbounded_complement_of_registered {U : Set Plane} (hopen : IsOpen U)
    (hs : OMA.S_mo_510489.IsSimplyConnected U) (hproper : U ≠ univ) :
    ¬ Bornology.IsBounded Uᶜ := by
  intro hbounded
  let i := Complex.orthonormalBasisOneI.repr.symm
  have hne : Uᶜ.Nonempty := by
    by_contra h
    exact hproper (by simpa using Set.not_nonempty_iff_eq_empty.mp h)
  obtain ⟨a, ha⟩ := hne
  have hia : i a ∉ i '' U := by
    rintro ⟨b, hb, hab⟩
    exact ha (i.injective hab ▸ hb)
  have hc : (i '' U)ᶜ = i '' Uᶜ := by
    ext z
    obtain ⟨x, rfl⟩ := i.surjective z
    simp only [mem_compl_iff, i.injective.mem_set_image]
  have himg : Bornology.IsBounded ((i '' U)ᶜ) := by
    rw [hc]
    exact i.isometry.lipschitz.isBounded_image hbounded
  exact unbounded_complement_complex (i.toHomeomorph.isOpenMap _ hopen)
    ((i.toHomeomorph.isSimplyConnected_image (s := U)).mpr (simplyConnected_of_registered hs)) hia himg

/-- Every open half-plane contains a point of the complement. -/
def ComplementMeetsOpenHalfPlanes (U : Set Plane) : Prop :=
  ∀ v : Plane, v ≠ 0 → ∀ b : ℝ, ∃ z ∉ U, b < ⟪z, v⟫_ℝ

/-- The normalization is fully supplied for the half-plane condition in the proof. -/
theorem crosscutDecomposition_of_halfPlane_restriction (A : ℝ) (hA : 1 ≤ A)
    (restricted : ∀ U : Set Plane, IsOpen U → OMA.S_mo_510489.IsSimplyConnected U →
      ComplementMeetsOpenHalfPlanes U → Decomposes U A) :
    CrosscutDecomposition := by
  apply crosscutDecomposition_of_normalization ComplementMeetsOpenHalfPlanes A hA restricted
  intro U hopen hs hproper
  obtain ⟨e, he, hei, hhit⟩ :=
    exists_bilipschitz_meets_halfPlanes (unbounded_complement_of_registered hopen hs hproper)
  refine ⟨e, he, hei, fun v hv b => ?_⟩
  obtain ⟨_, ⟨z, hz, rfl⟩, hlt⟩ := hhit v hv b
  exact ⟨e z, fun ⟨w, hw, heq⟩ => hz (e.injective heq ▸ hw), hlt⟩

end Mo510489
end BundlePart004


/- Source module: Mo510489.PolygonWinding -/
section BundlePart005





/-!
# Logarithmic increments on straight edges

The principal logarithm of the endpoint quotient measures the change of any
continuous logarithm along the edge. Consequently an oriented polygonal chain
in a simply connected domain has zero winding about points outside the domain.
-/

namespace Mo510489

open Set
open scoped Topology BigOperators

noncomputable section

/-- Change in the logarithm along an edge, when the excluded point is off it. -/
def edgeLog (p a b : ℂ) : ℂ := Complex.log ((b - p) / (a - p))

private theorem lineMap_sub_div (p a b : ℂ) (t : ℝ) (ha : a - p ≠ 0) :
    (AffineMap.lineMap (k := ℝ) a b t - p) / (a - p) =
      (1 - (t : ℂ)) + (t : ℂ) * ((b - p) / (a - p)) := by
  rw [AffineMap.lineMap_apply_module]
  simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
  field_simp [ha]
  ring

theorem edgeQuotient_mem_slitPlane {p a b : ℂ} {t : ℝ}
    (hp : p ∉ segment ℝ a b) (ht : t ∈ Icc (0 : ℝ) 1) :
    (AffineMap.lineMap (k := ℝ) a b t - p) / (a - p) ∈ Complex.slitPlane := by
  have ha : a - p ≠ 0 := sub_ne_zero.mpr fun e => hp (e ▸ left_mem_segment ℝ a b)
  let w := (b - p) / (a - p)
  have hw : w ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_contra! hn
    obtain ⟨hr, hi⟩ := hn
    have hden : 0 < 1 - w.re := by linarith
    let s : ℝ := (1 - w.re)⁻¹
    have hs : s ∈ Icc (0 : ℝ) 1 := ⟨(inv_pos.mpr hden).le,
      inv_le_one_of_one_le₀ (by linarith : 1 ≤ 1 - w.re)⟩
    have he : (1 - (s : ℂ)) + (s : ℂ) * w = 0 := by
      apply Complex.ext
      · simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
          Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re]
        dsimp [s]
        field_simp
        ring
      · simp [Complex.mul_im, hi]
    have hz : AffineMap.lineMap (k := ℝ) a b s = p := by
      have hq := (lineMap_sub_div p a b s ha).trans he
      exact sub_eq_zero.mp ((div_eq_zero_iff.mp hq).resolve_right ha)
    exact hp (hz ▸ lineMap_mem_segment ℝ a b hs)
  rw [lineMap_sub_div p a b t ha, Complex.mem_slitPlane_iff]
  rcases eq_or_lt_of_le ht.1 with h | h
  · subst t
    simp
  rcases Complex.mem_slitPlane_iff.mp hw with hreal | him
  · left
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2) (mul_pos h hreal)
  · right
    simpa [Complex.mul_im] using mul_ne_zero h.ne' him

/-- Any continuous logarithm on an ambient set changes by the principal
endpoint log quotient on a straight edge in that set. -/
theorem edgeLog_eq_sub_of_continuous_log {U : Set ℂ} {p a b : ℂ} {F : ℂ → ℂ}
    (hF : ContinuousOn F U) (hexp : ∀ z ∈ U, Complex.exp (F z) = z - p)
    (hp : p ∉ U) (hseg : segment ℝ a b ⊆ U) :
    edgeLog p a b = F b - F a := by
  let seg (t : unitInterval) := AffineMap.lineMap (k := ℝ) a b (t : ℝ)
  have hsegc : Continuous seg := by
    unfold seg
    fun_prop
  have hsegIn (t : unitInterval) : seg t ∈ U := hseg (lineMap_mem_segment ℝ a b t.property)
  have ha : a ∈ U := hseg (left_mem_segment ℝ a b)
  have hap : a - p ≠ 0 := sub_ne_zero.mpr (fun e => hp (e ▸ ha))
  let q (t : unitInterval) := (seg t - p) / (a - p)
  have hqslit (t : unitInterval) : q t ∈ Complex.slitPlane :=
    edgeQuotient_mem_slitPlane (fun h => hp (hseg h)) t.property
  let G (t : unitInterval) := Complex.log (q t)
  let L (t : unitInterval) := F (seg t) - F a
  have hL : Continuous L := (hF.comp_continuous hsegc hsegIn).sub continuous_const
  have hq : Continuous q := (hsegc.sub continuous_const).div_const _
  have hG : Continuous G := hq.clog hqslit
  let e (z : ℂ) : {w : ℂ // w ≠ 0} := ⟨Complex.exp z, Complex.exp_ne_zero z⟩
  have heq : e ∘ L = e ∘ G := by
    funext t
    apply Subtype.ext
    change Complex.exp (F (seg t) - F a) = Complex.exp (Complex.log (q t))
    rw [Complex.exp_sub, hexp _ (hsegIn t), hexp _ ha,
      Complex.exp_log (Complex.slitPlane_ne_zero (hqslit t))]
  have hconn : PreconnectedSpace unitInterval :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hzero : L 0 = G 0 := by simp [L, G, q, seg, hap]
  have hLG : L = G := Complex.isCoveringMap_exp.eq_of_comp_eq hL hG heq 0 hzero
  simpa [L, G, q, seg, edgeLog] using (congrFun hLG 1).symm

/-- The edge contribution reverses sign when the orientation is reversed. -/
theorem edgeLog_reverse {p a b : ℂ} (hp : p ∉ segment ℝ a b) :
    edgeLog p b a = -edgeLog p a b := by
  have ha : a - p ≠ 0 := sub_ne_zero.mpr fun e => hp (e ▸ left_mem_segment ℝ a b)
  have hb : b - p ≠ 0 := sub_ne_zero.mpr fun e => hp (e ▸ right_mem_segment ℝ a b)
  have hslit : (b - p) / (a - p) ∈ Complex.slitPlane := by
    simpa using edgeQuotient_mem_slitPlane hp (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
  rw [edgeLog, edgeLog, ← inv_div]
  apply Complex.log_inv
  exact (Complex.arg_lt_pi_iff.mpr ((Complex.mem_slitPlane_iff.mp hslit).imp
    (fun h => h.le) id)).ne

/-- Finite oriented edges with zero boundary have zero logarithmic increment
in a simply connected open set, about any point outside it. -/
theorem sum_edgeLog_eq_zero {ι : Type*} (s : Finset ι) (a b : ι → ℂ) (w : ι → ℂ)
    {U : Set ℂ} (hU : IsOpen U) (hsc : IsSimplyConnected U) {p : ℂ} (hp : p ∉ U)
    (hseg : ∀ i ∈ s, segment ℝ (a i) (b i) ⊆ U)
    (hbalance : ∀ F : ℂ → ℂ, ∑ i ∈ s, w i * (F (b i) - F (a i)) = 0) :
    ∑ i ∈ s, w i * edgeLog p (a i) (b i) = 0 := by
  obtain ⟨F, hF, hexp⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc hU
    (g := fun z => z - p) (continuous_id.sub continuous_const).continuousOn (by
      rintro ⟨z, hz, he⟩
      exact hp ((sub_eq_zero.mp he) ▸ hz))
  rw [← hbalance F]
  apply Finset.sum_congr rfl
  intro i hi
  rw [edgeLog_eq_sub_of_continuous_log hF (fun z hz => hexp hz) hp (hseg i hi)]

end

end Mo510489
end BundlePart005


section BundlePart007




/-!
# Relatively compact planar exhaustions

Finite unions of axis-aligned open squares give a concrete inner
approximation. A separate refinement hypothesis yields Jordan polygons.
-/

namespace Mo510489

open Set Metric
open OMA.S_mo_510489 hiding IsSimplyConnected

/-- An open square in the two Euclidean coordinates. -/
def openSquare (c : Plane) (r : ℝ) : Set Plane :=
  {z | ∀ i : Fin 2, dist (z i) (c i) < r}

/-- The coordinate inequalities defining a square are strict. -/
theorem isOpen_openSquare (c : Plane) (r : ℝ) : IsOpen (openSquare c r) := by
  have heq : openSquare c r = ⋂ i : Fin 2, (fun z : Plane => z i) ⁻¹' ball (c i) r := by
    ext z
    simp [openSquare, mem_ball]
  rw [heq]
  exact isOpen_iInter_of_finite (fun i => isOpen_ball.preimage
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i))

private theorem mem_openSquare_self (c : Plane) {r : ℝ} (hr : 0 < r) :
    c ∈ openSquare c r := fun i => by simpa using hr

theorem openSquare_subset_closedBall (c : Plane) {r : ℝ} (hr : 0 < r) :
    openSquare c r ⊆ closedBall c (2 * r) := by
  intro z hz
  have h0 := hz 0
  have h1 := hz 1
  have h0sq := pow_le_pow_left₀ (dist_nonneg (x := z 0) (y := c 0)) h0.le 2
  have h1sq := pow_le_pow_left₀ (dist_nonneg (x := z 1) (y := c 1)) h1.le 2
  have hs : dist z c ^ 2 ≤ (2 * r) ^ 2 := by
    rw [PiLp.dist_sq_eq_of_L2, Fin.sum_univ_two]
    nlinarith [sq_nonneg r]
  exact mem_closedBall.mpr ((sq_le_sq₀ dist_nonneg (by positivity)).mp hs)

theorem isPathConnected_openSquare (c : Plane) {r : ℝ} (hr : 0 < r) :
    IsPathConnected (openSquare c r) := by
  apply Convex.isPathConnected _ ⟨c, mem_openSquare_self c hr⟩
  intro z hz w hw a b ha hb hab i
  have hs := convex_ball (c i) r (show z i ∈ ball (c i) r from hz i)
    (show w i ∈ ball (c i) r from hw i) ha hb hab
  simpa only [PiLp.add_apply, PiLp.smul_apply, mem_ball] using hs

/-- A finite open union of axis-aligned squares. -/
def FiniteSquareUnion (P : Set Plane) : Prop :=
  ∃ s : Finset (Plane × ℝ), (∀ q ∈ s, 0 < q.2) ∧
    P = ⋃ q ∈ s, openSquare q.1 q.2

private theorem exists_finite_square_neighborhood {U K : Set Plane} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ s : Finset (Plane × ℝ), (∀ q ∈ s, q.1 ∈ K ∧ 0 < q.2) ∧
      K ⊆ (⋃ q ∈ s, openSquare q.1 q.2) ∧
      IsCompact (closure (⋃ q ∈ s, openSquare q.1 q.2)) ∧
      closure (⋃ q ∈ s, openSquare q.1 q.2) ⊆ U := by
  classical
  have hr (c : K) : ∃ r > 0, closedBall c.val (2 * r) ⊆ U := by
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU c.val (hKU c.property)
    refine ⟨ε / 4, by positivity, fun _ hz => hεU (mem_ball.mpr ?_)⟩
    exact (mem_closedBall.mp hz).trans_lt (by linarith)
  choose r hrpos hrU using hr
  let boxes (c : K) := openSquare c.val (r c)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover boxes
    (fun c => isOpen_openSquare c.val (r c))
    (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, mem_openSquare_self z (hrpos ⟨z, hz⟩)⟩)
  let f (c : K) : Plane × ℝ := (c.val, r c)
  let W := ⋃ q ∈ t.image f, openSquare q.1 q.2
  let C := ⋃ c ∈ t, closedBall c.val (2 * r c)
  have hcompact : IsCompact C := t.isCompact_biUnion (fun c _ => isCompact_closedBall _ _)
  have hWC : W ⊆ C := by
    intro z hz
    rcases mem_iUnion.mp hz with ⟨q, hq⟩
    rcases mem_iUnion.mp hq with ⟨hqt, hzq⟩
    rcases Finset.mem_image.mp hqt with ⟨c, hc, rfl⟩
    exact mem_iUnion.mpr ⟨c, mem_iUnion.mpr ⟨hc, openSquare_subset_closedBall _ (hrpos c) hzq⟩⟩
  have hcl : closure W ⊆ C := closure_minimal hWC hcompact.isClosed
  refine ⟨t.image f, ?_, ?_, hcompact.of_isClosed_subset isClosed_closure hcl, hcl.trans ?_⟩
  · intro q hq
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hq
    exact ⟨c.property, hrpos c⟩
  · intro z hz
    rcases mem_iUnion.mp (ht hz) with ⟨c, hc⟩
    rcases mem_iUnion.mp hc with ⟨hct, hzc⟩
    exact mem_iUnion.mpr ⟨f c, mem_iUnion.mpr ⟨Finset.mem_image_of_mem f hct, hzc⟩⟩
  · intro z hz
    rcases mem_iUnion.mp hz with ⟨c, hc⟩
    rcases mem_iUnion.mp hc with ⟨_, hzc⟩
    exact hrU c hzc

/-- Take a compact subset of a path-connected open domain and attach finitely many
paths and closed balls to place it in a compact path-connected subset. -/
theorem exists_compact_pathConnected_superset {U K : Set Plane}
    (hU : IsOpen U) (hpc : IsPathConnected U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ T : Set Plane, K ⊆ T ∧ T ⊆ U ∧ IsCompact T ∧ IsPathConnected T := by
  classical
  obtain ⟨x, hx⟩ := hpc.nonempty
  have hlocal (z : K) : ∃ r > 0, closedBall z.val r ⊆ U := by
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU z.val (hKU z.property)
    exact ⟨ε / 2, by positivity, fun _ hz => hεU (mem_ball.mpr
      ((mem_closedBall.mp hz).trans_lt (by linarith)))⟩
  choose r hr hball using hlocal
  have hJoin (z : K) : JoinedIn U x z.val := hpc.joinedIn x hx z.val (hKU z.property)
  choose path hpath using hJoin
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun z : K => ball z.val (r z))
    (fun _ => isOpen_ball)
    (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (hr ⟨z, hz⟩)⟩)
  let part (z : K) : Set Plane := range (path z) ∪ closedBall z.val (r z)
  have : PathConnectedSpace unitInterval :=
    isPathConnected_iff_pathConnectedSpace.mp ((convex_Icc (0 : ℝ) 1).isPathConnected
      ⟨0, le_rfl, zero_le_one⟩)
  have hxpart (z : K) : x ∈ part z := Or.inl ⟨0, (path z).source⟩
  have hpartpc (z : K) : IsPathConnected (part z) :=
    (isPathConnected_range (path z).continuous).union
      ((convex_closedBall z.val (r z)).isPathConnected
        ⟨z.val, mem_closedBall_self (hr z).le⟩)
      ⟨z.val, ⟨1, (path z).target⟩, mem_closedBall_self (hr z).le⟩
  let T := {x} ∪ ⋃ z ∈ s, part z
  refine ⟨T, ?_, ?_, isCompact_singleton.union (s.isCompact_biUnion (fun z _ =>
    (isCompact_range (path z).continuous).union (isCompact_closedBall _ _))), ?_⟩
  · intro w hw
    rcases mem_iUnion.mp (hs hw) with ⟨z, hz⟩
    rcases mem_iUnion.mp hz with ⟨hzs, hwz⟩
    exact Or.inr (mem_iUnion.mpr ⟨z, mem_iUnion.mpr ⟨hzs, Or.inr (ball_subset_closedBall hwz)⟩⟩)
  · rintro w (hw | hw)
    · exact (mem_singleton_iff.mp hw).symm ▸ hx
    · rcases mem_iUnion.mp hw with ⟨z, hz⟩
      rcases mem_iUnion.mp hz with ⟨_, hwz⟩
      rcases hwz with ⟨t, rfl⟩ | hwz
      · exact hpath z t
      · exact hball z hwz
  · refine ⟨x, Or.inl rfl, ?_⟩
    rintro w (hw | hw)
    · have he : w = x := hw
      subst w
      exact JoinedIn.refl (Or.inl rfl)
    · rcases mem_iUnion.mp hw with ⟨z, hz⟩
      rcases mem_iUnion.mp hz with ⟨hzs, hwz⟩
      exact ((hpartpc z).joinedIn x (hxpart z) w hwz).mono
        (fun _ hp => Or.inr (mem_iUnion.mpr ⟨z, mem_iUnion.mpr ⟨hzs, hp⟩⟩))

/-- A relatively compact, path-connected finite square union around any given
compact subset. Every square center lies in a common path-connected subset. -/
theorem exists_pathConnected_square_neighborhood {U K : Set Plane}
    (hU : IsOpen U) (hpc : IsPathConnected U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ P : Set Plane, FiniteSquareUnion P ∧ IsPathConnected P ∧ IsOpen P ∧
      K ⊆ P ∧ IsCompact (closure P) ∧ closure P ⊆ U := by
  obtain ⟨T, hKT, hTU, hTc, hTpc⟩ := exists_compact_pathConnected_superset hU hpc hK hKU
  obtain ⟨s, hcenters, hTP, hcl, hclU⟩ := exists_finite_square_neighborhood hU hTc hTU
  let P := ⋃ q ∈ s, openSquare q.1 q.2
  refine ⟨P, ⟨s, fun q hq => (hcenters q hq).2, rfl⟩, ?_,
    isOpen_iUnion (fun q => isOpen_iUnion (fun _ => isOpen_openSquare q.1 q.2)),
    hKT.trans hTP, hcl, hclU⟩
  obtain ⟨x, hx⟩ := hTpc.nonempty
  refine ⟨x, hTP hx, fun y hy => ?_⟩
  rcases mem_iUnion.mp hy with ⟨q, hq⟩
  rcases mem_iUnion.mp hq with ⟨hqs, hyq⟩
  obtain ⟨hqT, hqr⟩ := hcenters q hqs
  exact ((hTpc.joinedIn x hx q.1 hqT).mono hTP).trans
    (((isPathConnected_openSquare q.1 hqr).joinedIn q.1
      (mem_openSquare_self _ hqr) y hyq).mono
      (fun _ hw => mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨hqs, hw⟩⟩))

/-- A cofinal supply of relatively compact open refinements can be made into
a nested exhaustion. This handles the sequence bookkeeping for Jordan polygons. -/
theorem exists_nested_exhaustion_of_compact_refinement {U : Set Plane} (hU : IsOpen U)
    (Good : Set Plane → Prop)
    (refineK : ∀ K : Set Plane, IsCompact K → K ⊆ U →
      ∃ P : Set Plane, Good P ∧ IsOpen P ∧ K ⊆ P ∧
        IsCompact (closure P) ∧ closure P ⊆ U) :
    ∃ P : ℕ → Set Plane, (∀ n, Good (P n) ∧ IsOpen (P n) ∧ IsCompact (closure (P n))) ∧
      (∀ n, closure (P n) ⊆ P (n + 1)) ∧ (⋃ n, P n) = U := by
  classical
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  let K (n : ℕ) : Set Plane := Subtype.val '' compactCovering U n
  have hKc (n : ℕ) : IsCompact (K n) :=
    (isCompact_compactCovering U n).image continuous_subtype_val
  have hKU (n : ℕ) : K n ⊆ U := by rintro _ ⟨x, _, rfl⟩; exact x.property
  have hKcover (x : Plane) (hx : x ∈ U) : ∃ n, x ∈ K n := by
    let z : U := ⟨x, hx⟩
    obtain ⟨n, hn⟩ := iUnion_eq_univ_iff.mp (iUnion_compactCovering U) z
    exact ⟨n, z, hn, rfl⟩
  let State := {P : Set Plane // Good P ∧ IsOpen P ∧
    IsCompact (closure P) ∧ closure P ⊆ U}
  have hex (n : ℕ) (L : Set Plane) (hL : IsCompact L) (hLU : L ⊆ U) :
      ∃ p : State, K n ∪ L ⊆ p.val := by
    obtain ⟨P, hG, hPo, hsub, hPc, hPU⟩ :=
      refineK (K n ∪ L) ((hKc n).union hL) (union_subset (hKU n) hLU)
    exact ⟨⟨P, hG, hPo, hPc, hPU⟩, hsub⟩
  let state : ℕ → State := Nat.rec (Classical.choose (hex 0 ∅ isCompact_empty (empty_subset U)))
    (fun n p => Classical.choose (hex (n + 1) (closure p.val) p.property.2.2.1 p.property.2.2.2))
  have hnest (n : ℕ) : K (n + 1) ∪ closure (state n).val ⊆ (state (n + 1)).val :=
    Classical.choose_spec (hex (n + 1) (closure (state n).val)
      (state n).property.2.2.1 (state n).property.2.2.2)
  refine ⟨fun n => (state n).val, fun n => ⟨(state n).property.1, (state n).property.2.1,
    (state n).property.2.2.1⟩, fun n => subset_union_right.trans (hnest n), ?_⟩
  apply subset_antisymm
  · intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    exact (state n).property.2.2.2 (subset_closure hn)
  · intro x hx
    obtain ⟨n, hn⟩ := hKcover x hx
    refine mem_iUnion.mpr ⟨n, ?_⟩
    cases n with
    | zero => exact (Classical.choose_spec (hex 0 ∅ isCompact_empty (empty_subset U))) (Or.inl hn)
    | succ n => exact hnest n (Or.inl hn)

/-- Every simply connected open domain has an inner exhaustion by
path-connected finite unions of open squares with compact closures. -/
theorem exists_nested_pathConnected_square_exhaustion {U : Set Plane}
    (hU : IsOpen U) (hs : OMA.S_mo_510489.IsSimplyConnected U) :
    ∃ P : ℕ → Set Plane, (∀ n, (FiniteSquareUnion (P n) ∧ IsPathConnected (P n)) ∧
      IsOpen (P n) ∧ IsCompact (closure (P n))) ∧
      (∀ n, closure (P n) ⊆ P (n + 1)) ∧ (⋃ n, P n) = U := by
  apply exists_nested_exhaustion_of_compact_refinement hU
    (fun P => FiniteSquareUnion P ∧ IsPathConnected P)
  intro K hK hKU
  obtain ⟨P, hsquares, hpath, ho, hsub, hc, hCU⟩ :=
    exists_pathConnected_square_neighborhood hU (simplyConnected_of_registered hs).isPathConnected hK hKU
  exact ⟨P, ⟨hsquares, hpath⟩, ho, hsub, hc, hCU⟩

end Mo510489
end BundlePart007


section BundlePart015



/-!
# General position of square edges

For finitely many square centers the widths can be increased within any
prescribed open intervals so that no two parallel edges share a supporting line.
-/

namespace Mo510489

open Set
open OMA.S_mo_510489

/-- Coordinate values of the two lines supporting the edges perpendicular
to the indicated axis. -/
def squareEdgeCoordinates (c : Plane) (r : ℝ) (axis : Fin 2) : Set ℝ :=
  {c axis - r, c axis + r}

theorem openSquare_mono_width (c : Plane) {r s : ℝ} (hrs : r ≤ s) :
    openSquare c r ⊆ openSquare c s :=
  fun _ hx i => (hx i).trans_le hrs

/-- The frontier of one square lies on its supporting coordinate lines. -/
theorem frontier_openSquare_on_supporting_lines {c z : Plane} {r : ℝ}
    (hz : z ∈ frontier (openSquare c r)) : ∃ i : Fin 2, z i ∈ squareEdgeCoordinates c r i := by
  classical
  have hclosed : IsClosed {w : Plane | ∀ i : Fin 2, dist (w i) (c i) ≤ r} := by
    have heq : {w : Plane | ∀ i : Fin 2, dist (w i) (c i) ≤ r} =
        ⋂ i : Fin 2, {w : Plane | dist (w i) (c i) ≤ r} := by ext w; simp
    rw [heq]
    exact isClosed_iInter (fun i => isClosed_le
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).dist continuous_const) continuous_const)
  have hweak : openSquare c r ⊆ {w : Plane | ∀ i : Fin 2, dist (w i) (c i) ≤ r} := by
    intro w hw
    change ∀ i : Fin 2, dist (w i) (c i) ≤ r
    exact fun i => (hw i).le
  have hle : ∀ i : Fin 2, dist (z i) (c i) ≤ r :=
    closure_minimal hweak hclosed (frontier_subset_closure hz)
  have hnot : ¬ ∀ i : Fin 2, dist (z i) (c i) < r := fun h =>
    disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr (isOpen_openSquare c r)) hz h
  obtain ⟨i, hi⟩ := not_forall.mp hnot
  have he := (hle i).antisymm (le_of_not_gt hi)
  rw [Real.dist_eq] at he
  refine ⟨i, ?_⟩
  rw [squareEdgeCoordinates, mem_insert_iff, mem_singleton_iff]
  by_cases h : 0 ≤ z i - c i
  · rw [abs_of_nonneg h] at he
    exact Or.inr (by linarith)
  · rw [abs_of_neg (lt_of_not_ge h)] at he
    exact Or.inl (by linarith)

/-- A finite square union has its frontier on the grid of its supporting lines. -/
theorem frontier_finite_square_union_on_supporting_lines {ι : Type*} (s : Finset ι)
    (c : ι → Plane) (r : ι → ℝ) {z : Plane}
    (hz : z ∈ frontier (⋃ j ∈ s, openSquare (c j) (r j))) :
    ∃ j ∈ s, ∃ i : Fin 2, z i ∈ squareEdgeCoordinates (c j) (r j) i := by
  have ho : IsOpen (⋃ j ∈ s, openSquare (c j) (r j)) :=
    isOpen_iUnion fun j => isOpen_iUnion fun _ => isOpen_openSquare (c j) (r j)
  have hcl := frontier_subset_closure hz
  rw [s.closure_biUnion] at hcl
  obtain ⟨j, hj⟩ := mem_iUnion.mp hcl
  obtain ⟨hjs, hjz⟩ := mem_iUnion.mp hj
  have hnot (hm : z ∈ openSquare (c j) (r j)) : False :=
    disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr ho) hz
      (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hjs, hm⟩⟩)
  refine ⟨j, hjs, frontier_openSquare_on_supporting_lines ?_⟩
  rw [frontier, (isOpen_openSquare (c j) (r j)).interior_eq]
  exact ⟨hjz, hnot⟩

/-- The new widths can be chosen independently between their lower and upper
bounds, with disjoint edge-coordinate sets in each axis across all squares. -/
theorem exists_square_widths_in_general_position {ι : Type*} (s : Finset ι)
    (c : ι → Plane) (lo hi : ι → ℝ) (hlo : ∀ j ∈ s, lo j < hi j) :
    ∃ r : ι → ℝ, (∀ j ∈ s, lo j < r j ∧ r j < hi j) ∧
      ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ∀ axis : Fin 2,
        Disjoint (squareEdgeCoordinates (c j) (r j) axis)
          (squareEdgeCoordinates (c k) (r k) axis) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, (by simp), (by simp)⟩
  | @insert a s ha ih =>
    obtain ⟨r, hr, hdisj⟩ := ih (fun j hj => hlo j (Finset.mem_insert_of_mem hj))
    let old (i : Fin 2) := ⋃ j ∈ (s : Set ι), squareEdgeCoordinates (c j) (r j) i
    have hold (i : Fin 2) : (old i).Finite :=
      s.finite_toSet.biUnion (fun j _ => by simp [squareEdgeCoordinates])
    let bad (i : Fin 2) := ((fun y : ℝ => c a i - y) '' old i) ∪
      ((fun y : ℝ => y - c a i) '' old i)
    have hbad (i : Fin 2) : (bad i).Finite :=
      ((hold i).image _).union ((hold i).image _)
    have hall : (⋃ i, bad i).Finite := finite_iUnion hbad
    obtain ⟨w, hw, hwbad⟩ := ((Set.Ioo_infinite (hlo a (Finset.mem_insert_self a s))).sdiff hall).nonempty
    have hfresh (j : ι) (hj : j ∈ s) (i : Fin 2) :
        Disjoint (squareEdgeCoordinates (c a) w i) (squareEdgeCoordinates (c j) (r j) i) := by
      apply Set.disjoint_left.mpr
      intro y hnew hjy
      have hy : y ∈ old i := mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj, hjy⟩⟩
      apply hwbad
      refine mem_iUnion.mpr ⟨i, ?_⟩
      rcases mem_insert_iff.mp hnew with h | h
      · exact Or.inl ⟨y, hy, by rw [h]; ring⟩
      · exact Or.inr ⟨y, hy, by rw [mem_singleton_iff.mp h]; ring⟩
    let r' (j : ι) := if j = a then w else r j
    refine ⟨r', ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simpa only [r', if_pos rfl] using (mem_Ioo.mp hw)
      · have hne : j ≠ a := fun e => ha (e ▸ hj)
        simpa only [r', if_neg hne] using hr j hj
    · intro j hj k hk hjk i
      by_cases hja : j = a
      · subst j
        have hks := (Finset.mem_insert.mp hk).resolve_left hjk.symm
        simpa only [r', if_pos rfl, if_neg hjk.symm] using hfresh k hks i
      · have hjs := (Finset.mem_insert.mp hj).resolve_left hja
        by_cases hka : k = a
        · subst k
          simpa only [r', if_pos rfl, if_neg hja] using (hfresh j hjs i).symm
        · have hks := (Finset.mem_insert.mp hk).resolve_left hka
          simpa only [r', if_neg hja, if_neg hka] using hdisj j hjs k hks hjk i

end Mo510489
end BundlePart015


/- Source module: Mo510489.GridQuadrants -/
section BundlePart016



/-!
# Local quadrant patterns of squares in general position

At a grid vertex, a square occupies a quadrant according to which of
its coordinate inequalities are strict or tight. Distinct supporting lines
rule out two opposite occupied quadrants with both neighbors unoccupied.
-/

namespace Mo510489

open Set Metric
open OMA.S_mo_510489

/-- Positive directions are true and negative directions are false. -/
def SquareAdmitsQuadrant (p c : Plane) (r : ℝ) (d : Fin 2 → Bool) : Prop :=
  ∀ i : Fin 2, p i ∈ Ioo (c i - r) (c i + r) ∨
    (p i = c i - r ∧ d i = true) ∨ (p i = c i + r ∧ d i = false)

def SquareUnionAdmitsQuadrant {ι : Type*} (s : Finset ι)
    (p : Plane) (c : ι → Plane) (r : ι → ℝ) (d : Fin 2 → Bool) : Prop :=
  ∃ j ∈ s, SquareAdmitsQuadrant p (c j) (r j) d

private theorem edge_of_blocked_quadrant_flip {ι : Type*} {s : Finset ι}
    {p : Plane} {c : ι → Plane} {r : ι → ℝ} {d : Fin 2 → Bool}
    {j : ι} (hj : j ∈ s) (h : SquareAdmitsQuadrant p (c j) (r j) d)
    (i : Fin 2) (hflip : ¬ SquareUnionAdmitsQuadrant s p c r (Function.update d i (!d i))) :
    p i ∈ squareEdgeCoordinates (c j) (r j) i := by
  classical
  by_contra hnot
  apply hflip
  refine ⟨j, hj, fun k => ?_⟩
  by_cases hk : k = i
  · subst k
    rcases h i with hs | hs | hs
    · exact Or.inl hs
    · exact (hnot (Or.inl hs.1)).elim
    · exact (hnot (Or.inr hs.1)).elim
  · simpa only [Function.update_of_ne hk] using h k

private theorem same_sign_at_tight_coordinate {p c : Plane} {r : ℝ}
    (hr : 0 < r) {d e : Fin 2 → Bool}
    (hd : SquareAdmitsQuadrant p c r d) (he : SquareAdmitsQuadrant p c r e)
    {i : Fin 2} (ht : p i ∈ squareEdgeCoordinates c r i) :
    d i = e i := by
  rw [squareEdgeCoordinates, mem_insert_iff, mem_singleton_iff] at ht
  rcases ht with ht | ht
  · have htrue (f : Fin 2 → Bool) (hf : SquareAdmitsQuadrant p c r f) : f i = true := by
      rcases hf i with hf' | hf' | hf'
      · exact (hf'.1.ne ht.symm).elim
      · exact hf'.2
      · exfalso; linarith [hf'.1]
    exact (htrue d hd).trans (htrue e he).symm
  · have hfalse (f : Fin 2 → Bool) (hf : SquareAdmitsQuadrant p c r f) : f i = false := by
      rcases hf i with hf' | hf' | hf'
      · exact (hf'.2.ne ht).elim
      · exfalso; linarith [hf'.1]
      · exact hf'.2
    exact (hfalse d hd).trans (hfalse e he).symm

/-- Two occupied quadrants with opposite signs along an axis cannot both
have their neighbors along that axis unoccupied in general position. -/
theorem no_opposite_blocked_quadrants {ι : Type*} {s : Finset ι}
    {p : Plane} {c : ι → Plane} {r : ι → ℝ}
    (hr : ∀ j ∈ s, 0 < r j)
    (hgen : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ∀ i : Fin 2,
      Disjoint (squareEdgeCoordinates (c j) (r j) i) (squareEdgeCoordinates (c k) (r k) i))
    {d e : Fin 2 → Bool} (i : Fin 2) (hsign : d i ≠ e i)
    (hd : SquareUnionAdmitsQuadrant s p c r d) (he : SquareUnionAdmitsQuadrant s p c r e)
    (hflipd : ¬ SquareUnionAdmitsQuadrant s p c r (Function.update d i (!d i)))
    (hflipe : ¬ SquareUnionAdmitsQuadrant s p c r (Function.update e i (!e i))) : False := by
  obtain ⟨j, hj, hjd⟩ := hd
  obtain ⟨k, hk, hke⟩ := he
  have hline := edge_of_blocked_quadrant_flip hj hjd i hflipd
  have hline' := edge_of_blocked_quadrant_flip hk hke i hflipe
  have hjk : j ≠ k := by
    intro h
    subst k
    exact hsign (same_sign_at_tight_coordinate (hr j hj) hjd hke hline)
  exact Set.disjoint_left.mp (hgen j hj k hk hjk i) hline hline'

/-- Open directional box around a vertex, with a common positive radius. -/
def InNearQuadrant (p z : Plane) (δ : ℝ) (d : Fin 2 → Bool) : Prop :=
  ∀ i : Fin 2, if d i then p i < z i ∧ z i < p i + δ else p i - δ < z i ∧ z i < p i

private def quadrantInterval (p : Plane) (δ : ℝ) (d : Fin 2 → Bool) (i : Fin 2) : Set ℝ :=
  if d i then Ioo (p i) (p i + δ) else Ioo (p i - δ) (p i)

private theorem nearQuadrant_eq_iInter (p : Plane) (δ : ℝ) (d : Fin 2 → Bool) :
    {z | InNearQuadrant p z δ d} =
      ⋂ i : Fin 2, (fun z : Plane => z i) ⁻¹' quadrantInterval p δ d i := by
  ext z
  rw [mem_iInter]
  change _ ↔ ∀ i : Fin 2, z i ∈ quadrantInterval p δ d i
  apply forall_congr'
  intro i
  cases h : d i <;> simp [quadrantInterval, mem_Ioo, h]

theorem isOpen_nearQuadrant (p : Plane) (δ : ℝ) (d : Fin 2 → Bool) :
    IsOpen {z | InNearQuadrant p z δ d} := by
  rw [nearQuadrant_eq_iInter]
  refine isOpen_iInter_of_finite (fun i => ?_)
  apply IsOpen.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i)
  unfold quadrantInterval
  split <;> exact isOpen_Ioo

theorem convex_nearQuadrant (p : Plane) (δ : ℝ) (d : Fin 2 → Bool) :
    Convex ℝ {z | InNearQuadrant p z δ d} := by
  rw [nearQuadrant_eq_iInter]
  refine convex_iInter (fun i => ?_)
  have hI : Convex ℝ (quadrantInterval p δ d i) := by
    unfold quadrantInterval
    split <;> exact convex_Ioo _ _
  exact hI.linear_preimage (EuclideanSpace.projₗ i)

/-- An open quadrant that misses the square union lies in a single component
of the complement of its closure. -/
theorem nearQuadrant_subset_component_of_unoccupied {W : Set Plane}
    {p x : Plane} {δ : ℝ} {d : Fin 2 → Bool}
    (hx : InNearQuadrant p x δ d)
    (hmiss : ∀ z, InNearQuadrant p z δ d → z ∉ W) :
    {z | InNearQuadrant p z δ d} ⊆ connectedComponentIn (closure W)ᶜ x := by
  let Q : Set Plane := {z | InNearQuadrant p z δ d}
  have hcl : closure W ⊆ Qᶜ := closure_minimal (fun z hz hq => hmiss z hq hz)
    (isOpen_nearQuadrant p δ d).isClosed_compl
  have hsub : Q ⊆ (closure W)ᶜ := fun _ hq hW => hcl hW hq
  exact (convex_nearQuadrant p δ d).isPreconnected.subset_connectedComponentIn hx hsub

private theorem cuts_near_coordinate {a p z δ : ℝ} (d : Bool)
    (hp : p ≠ a → δ ≤ |p - a|)
    (hz : if d then p < z ∧ z < p + δ else p - δ < z ∧ z < p) :
    (a < z ↔ a < p ∨ p = a ∧ d = true) ∧
    (z < a ↔ p < a ∨ p = a ∧ d = false) := by
  rcases lt_trichotomy p a with h | rfl | h
  · have hmargin := hp h.ne
    rw [abs_of_neg (sub_neg.mpr h)] at hmargin
    have hz' : z < a := by cases d <;> simp only [Bool.false_eq_true, ↓reduceIte] at hz <;> linarith [hz.2]
    simp [hz', h, h.ne, h.asymm, hz'.asymm]
  · cases d <;> simp_all <;> linarith [hz.1, hz.2]
  · have hmargin := hp h.ne'
    rw [abs_of_pos (sub_pos.mpr h)] at hmargin
    have hz' : a < z := by cases d <;> simp only [Bool.false_eq_true, ↓reduceIte] at hz <;> linarith [hz.1]
    simp [hz', h, h.ne', h.asymm, hz'.asymm]

private theorem openSquare_iff_admits_near_quadrant {p z c : Plane} {δ r : ℝ} {d : Fin 2 → Bool}
    (hr : 0 < r) (hz : InNearQuadrant p z δ d)
    (hδ : ∀ i x, x ∈ squareEdgeCoordinates c r i → p i ≠ x → δ ≤ |p i - x|) :
    z ∈ openSquare c r ↔ SquareAdmitsQuadrant p c r d := by
  change (∀ i : Fin 2, dist (z i) (c i) < r) ↔ _
  unfold SquareAdmitsQuadrant
  apply forall_congr'
  intro i
  have hlo := (cuts_near_coordinate (d i) (hδ i _ (Or.inl rfl)) (hz i)).1
  have hhi := (cuts_near_coordinate (d i) (hδ i _ (Or.inr rfl)) (hz i)).2
  have he : dist (z i) (c i) < r ↔ c i - r < z i ∧ z i < c i + r := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
  rw [he, hlo, hhi, mem_Ioo]
  constructor
  · rintro ⟨hl | hl, hu | hu⟩
    · exact Or.inl ⟨hl, hu⟩
    · exact Or.inr (Or.inr hu)
    · exact Or.inr (Or.inl hl)
    · exfalso; linarith [hl.1, hu.1]
  · intro h
    rcases h with ⟨hl, hu⟩ | hl | hu
    · exact ⟨Or.inl hl, Or.inl hu⟩
    · exact ⟨Or.inr hl, Or.inl (by linarith [hl.1])⟩
    · exact ⟨Or.inl (by linarith [hu.1]), Or.inr hu⟩

/-- The symbolic test gives actual membership throughout each sufficiently
small open quadrant of the finite square union. -/
theorem exists_near_quadrant_description {ι : Type*} (s : Finset ι)
    (p : Plane) (c : ι → Plane) (r : ι → ℝ) (hr : ∀ j ∈ s, 0 < r j) :
    ∃ δ > 0, ∀ (d : Fin 2 → Bool) (z : Plane), InNearQuadrant p z δ d →
      (z ∈ ⋃ j ∈ s, openSquare (c j) (r j) ↔ SquareUnionAdmitsQuadrant s p c r d) := by
  classical
  let widths := s.biUnion fun j => Finset.univ.biUnion (fun i : Fin 2 =>
    { |p i - (c j i - r j)|, |p i - (c j i + r j)| })
  let margins := insert (1 : ℝ) (widths.erase 0)
  have hm : margins.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let δ := margins.min' hm
  have hmemb := margins.min'_mem hm
  have hpos : 0 < δ := by
    rcases Finset.mem_insert.mp hmemb with he | he
    · rw [show δ = 1 from he]; norm_num
    · have hn := Finset.mem_erase.mp he
      obtain ⟨j, _, hi⟩ := Finset.mem_biUnion.mp hn.2
      obtain ⟨i, _, hvalue⟩ := Finset.mem_biUnion.mp hi
      rcases Finset.mem_insert.mp hvalue with h | h
      · exact lt_of_le_of_ne (show 0 ≤ δ by rw [show δ = _ from h]; exact abs_nonneg _) hn.1.symm
      · rw [Finset.mem_singleton] at h
        exact lt_of_le_of_ne (show 0 ≤ δ by rw [show δ = _ from h]; exact abs_nonneg _) hn.1.symm
  have hmargin (j : ι) (hj : j ∈ s) (i : Fin 2) (x : ℝ)
      (hx : x ∈ squareEdgeCoordinates (c j) (r j) i) (hn : p i ≠ x) : δ ≤ |p i - x| := by
    apply margins.min'_le
    refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr
      ⟨(abs_pos.mpr (sub_ne_zero.mpr hn)).ne', Finset.mem_biUnion.mpr ⟨j, hj, ?_⟩⟩)
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
    rcases mem_insert_iff.mp hx with he | he
    · rw [he]
      exact Finset.mem_insert_self _ _
    · rw [mem_singleton_iff.mp he]
      simp
  refine ⟨δ, hpos, fun d z hz => ?_⟩
  constructor
  · intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    obtain ⟨hjs, hzj⟩ := mem_iUnion.mp hj
    exact ⟨j, hjs, (openSquare_iff_admits_near_quadrant (hr j hjs) hz
      (hmargin j hjs)).mp hzj⟩
  · rintro ⟨j, hj, h⟩
    exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj,
      (openSquare_iff_admits_near_quadrant (hr j hj) hz (hmargin j hj)).mpr h⟩⟩

/-- Signs of the two coordinates of a quadrant. -/
def quadrantSigns (x y : Bool) : Fin 2 → Bool := ![x, y]

private theorem quadrantSigns_flip_first (x y : Bool) :
    Function.update (quadrantSigns x y) 0 (!(quadrantSigns x y 0)) = quadrantSigns (!x) y := by
  funext i
  fin_cases i <;> simp [quadrantSigns]

/-- Number of changes in four occupancy flags in cyclic order. -/
def quadrantTransitionCount (a b c d : Bool) : ℕ :=
  (if a = b then 0 else 1) + (if b = c then 0 else 1) +
    (if c = d then 0 else 1) + (if d = a then 0 else 1)

/-- In cyclic order around a grid vertex, the square union in general position
has either zero or two transitions between occupied and unoccupied quadrants. -/
theorem quadrant_transition_count_eq_zero_or_two {ι : Type*} {s : Finset ι}
    {p : Plane} {c : ι → Plane} {r : ι → ℝ} (hr : ∀ j ∈ s, 0 < r j)
    (hgen : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ∀ i : Fin 2,
      Disjoint (squareEdgeCoordinates (c j) (r j) i) (squareEdgeCoordinates (c k) (r k) i))
    (a b c' d : Bool)
    (ha : a = true ↔ SquareUnionAdmitsQuadrant s p c r (quadrantSigns false false))
    (hb : b = true ↔ SquareUnionAdmitsQuadrant s p c r (quadrantSigns true false))
    (hc : c' = true ↔ SquareUnionAdmitsQuadrant s p c r (quadrantSigns true true))
    (hd : d = true ↔ SquareUnionAdmitsQuadrant s p c r (quadrantSigns false true)) :
    quadrantTransitionCount a b c' d = 0 ∨ quadrantTransitionCount a b c' d = 2 := by
  have hac (ha' : a = true) (hc' : c' = true) (hb' : b = false) (hd' : d = false) : False := by
    apply no_opposite_blocked_quadrants hr hgen 0 (by decide) (ha.mp ha') (hc.mp hc')
    · rw [quadrantSigns_flip_first]
      exact fun h => Bool.false_ne_true (hb'.symm.trans (hb.mpr h))
    · rw [quadrantSigns_flip_first]
      exact fun h => Bool.false_ne_true (hd'.symm.trans (hd.mpr h))
  have hbd (hb' : b = true) (hd' : d = true) (ha' : a = false) (hc' : c' = false) : False := by
    apply no_opposite_blocked_quadrants hr hgen 0 (by decide) (hb.mp hb') (hd.mp hd')
    · rw [quadrantSigns_flip_first]
      exact fun h => Bool.false_ne_true (ha'.symm.trans (ha.mpr h))
    · rw [quadrantSigns_flip_first]
      exact fun h => Bool.false_ne_true (hc'.symm.trans (hc.mpr h))
  cases a <;> cases b <;> cases c' <;> cases d <;> simp_all [quadrantTransitionCount]

/-- A compact subset admits a relatively compact path-connected square
neighborhood in general position. The squares are first chosen with room
to enlarge, and then their widths are increased within that room. -/
theorem exists_generalPosition_square_neighborhood {U K : Set Plane}
    (hU : IsOpen U) (hpc : IsPathConnected U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ s : Finset (Plane × ℝ),
      (∀ q ∈ s, 0 < q.2) ∧
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∀ i : Fin 2,
        Disjoint (squareEdgeCoordinates a.1 a.2 i) (squareEdgeCoordinates b.1 b.2 i)) ∧
      IsPathConnected (⋃ q ∈ s, openSquare q.1 q.2) ∧
      K ⊆ (⋃ q ∈ s, openSquare q.1 q.2) ∧
      IsCompact (closure (⋃ q ∈ s, openSquare q.1 q.2)) ∧
      closure (⋃ q ∈ s, openSquare q.1 q.2) ⊆ U := by
  classical
  obtain ⟨T, hKT, hTU, hT, hTpc⟩ := exists_compact_pathConnected_superset hU hpc hK hKU
  have hlocal (c : T) : ∃ r > 0, closedBall c.val (4 * r) ⊆ U := by
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU c.val (hTU c.property)
    refine ⟨ε / 8, by positivity, fun _ hz => hεU (mem_ball.mpr ?_)⟩
    exact (mem_closedBall.mp hz).trans_lt (by linarith)
  choose r hr hrU using hlocal
  let base (c : T) := openSquare c.val (r c)
  obtain ⟨s, hs⟩ := hT.elim_finite_subcover base (fun c => isOpen_openSquare c.val (r c))
    (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, fun i => by simpa using hr ⟨z, hz⟩⟩)
  obtain ⟨r', hr', hedge⟩ := exists_square_widths_in_general_position s
    (Subtype.val : T → Plane) r (fun c => 2 * r c) (fun c _ => by linarith [hr c])
  let f (c : T) : Plane × ℝ := (c.val, r' c)
  let P : Set Plane := ⋃ q ∈ s.image f, openSquare q.1 q.2
  let C : Set Plane := ⋃ c ∈ s, closedBall c.val (4 * r c)
  have hTP : T ⊆ P := by
    intro z hz
    obtain ⟨c, hc⟩ := mem_iUnion.mp (hs hz)
    obtain ⟨hcs, hzc⟩ := mem_iUnion.mp hc
    exact mem_iUnion.mpr ⟨f c, mem_iUnion.mpr ⟨Finset.mem_image_of_mem f hcs,
      openSquare_mono_width _ (hr' c hcs).1.le hzc⟩⟩
  have hC : IsCompact C := s.isCompact_biUnion (fun c _ => isCompact_closedBall _ _)
  have hPC : P ⊆ C := by
    intro z hz
    obtain ⟨a, ha⟩ := mem_iUnion.mp hz
    obtain ⟨has, hza⟩ := mem_iUnion.mp ha
    obtain ⟨c, hcs, rfl⟩ := Finset.mem_image.mp has
    have hp : 0 < r' c := (hr c).trans (hr' c hcs).1
    exact mem_iUnion.mpr ⟨c, mem_iUnion.mpr ⟨hcs, closedBall_subset_closedBall
      (show 2 * r' c ≤ 4 * r c by linarith [(hr' c hcs).2])
      (openSquare_subset_closedBall _ hp hza)⟩⟩
  have hcl : closure P ⊆ C := closure_minimal hPC hC.isClosed
  refine ⟨s.image f, ?_, ?_, ?_, hKT.trans hTP,
    hC.of_isClosed_subset isClosed_closure hcl, hcl.trans ?_⟩
  · intro a ha
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ha
    exact (hr c).trans (hr' c hc).1
  · intro a ha b hb hab i
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hb
    exact hedge c hc d hd (fun h => hab (congrArg f h)) i
  · obtain ⟨x, hx⟩ := hTpc.nonempty
    refine ⟨x, hTP hx, fun z hz => ?_⟩
    obtain ⟨a, ha⟩ := mem_iUnion.mp hz
    obtain ⟨has, hza⟩ := mem_iUnion.mp ha
    obtain ⟨c, hcs, rfl⟩ := Finset.mem_image.mp has
    have hp : 0 < r' c := (hr c).trans (hr' c hcs).1
    have hc : c.val ∈ openSquare c.val (r' c) := fun i => by simpa using hp
    exact ((hTpc.joinedIn x hx c.val c.property).mono hTP).trans
      (((isPathConnected_openSquare c.val hp).joinedIn c.val hc z hza).mono (fun _ h =>
        mem_iUnion.mpr ⟨f c, mem_iUnion.mpr ⟨Finset.mem_image_of_mem f hcs, h⟩⟩))
  · intro z hz
    obtain ⟨c, hc⟩ := mem_iUnion.mp hz
    obtain ⟨_, hzc⟩ := mem_iUnion.mp hc
    exact hrU c hzc

end Mo510489
end BundlePart016


/- Source module: Mo510489.GridHomeomorph -/
section BundlePart017





/-!
# Coordinate homeomorphisms preserving a finite grid

An increasing map can move any point of a grid interval to any other while
fixing all grid lines. Its coordinate action preserves the square union,
its closure, and the component defining the exterior enclosure.
-/

namespace Mo510489

open Set
open OMA.S_mo_510489

noncomputable section

private def ramp (l r x : ℝ) : ℝ := max 0 (min 1 ((x - l) / (r - l)))

private theorem ramp_left {l r x : ℝ} (h : l < r) (hx : x ≤ l) : ramp l r x = 0 := by
  have hs : (x - l) / (r - l) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx)
    (sub_pos.mpr h).le
  exact max_eq_left ((min_le_right _ _).trans hs)

private theorem ramp_right {l r x : ℝ} (h : l < r) (hx : r ≤ x) : ramp l r x = 1 := by
  have hs : 1 ≤ (x - l) / (r - l) := (le_div_iff₀ (sub_pos.mpr h)).mpr (by linarith)
  simp [ramp, min_eq_left hs]

private theorem ramp_middle {l r x : ℝ} (h : l < r) (hx : x ∈ Icc l r) :
    ramp l r x = (x - l) / (r - l) := by
  have hb := sub_pos.mpr h
  rw [ramp, min_eq_right ((div_le_iff₀ hb).mpr (by linarith [hx.2])),
    max_eq_right (div_nonneg (sub_nonneg.mpr hx.1) hb.le)]

private def slide (l a b r x : ℝ) : ℝ :=
  x + (b - a) * (ramp l a x - ramp a r x)

private theorem slide_left {l a b r x : ℝ} (ha : l < a) (har : a < r) (hx : x ≤ l) :
    slide l a b r x = x := by
  simp [slide, ramp_left ha hx, ramp_left har (hx.trans ha.le)]

private theorem slide_right {l a b r x : ℝ} (ha : l < a) (har : a < r) (hx : r ≤ x) :
    slide l a b r x = x := by
  simp [slide, ramp_right ha (har.le.trans hx), ramp_right har hx]

private theorem slide_lower {l a b r x : ℝ} (ha : l < a) (har : a < r) (hx : x ∈ Icc l a) :
    slide l a b r x = l + (b - l) / (a - l) * (x - l) := by
  rw [slide, ramp_middle ha hx, ramp_left har hx.2, sub_zero]
  field_simp [ne_of_gt (sub_pos.mpr ha)]
  ring

private theorem slide_upper {l a b r x : ℝ} (ha : l < a) (har : a < r) (hx : x ∈ Icc a r) :
    slide l a b r x = b + (r - b) / (r - a) * (x - a) := by
  rw [slide, ramp_right ha hx.1, ramp_middle har hx]
  field_simp [ne_of_gt (sub_pos.mpr har)]
  ring

private theorem continuous_slide (l a b r : ℝ) : Continuous (slide l a b r) := by
  unfold slide ramp
  fun_prop

/-- A point can be moved within an open real interval by an increasing
homeomorphism which fixes every point outside the interval. -/
theorem exists_orderIso_slide {l r a b : ℝ} (ha : a ∈ Ioo l r) (hb : b ∈ Ioo l r) :
    ∃ e : ℝ ≃o ℝ, e a = b ∧ ∀ x ∉ Ioo l r, e x = x := by
  let f := slide l a b r
  have hlow : StrictMonoOn f (Icc l a) := by
    intro x hx y hy hxy
    change slide l a b r x < slide l a b r y
    rw [slide_lower ha.1 ha.2 hx, slide_lower ha.1 ha.2 hy]
    linarith [mul_lt_mul_of_pos_left (sub_lt_sub_right hxy l)
      (div_pos (sub_pos.mpr hb.1) (sub_pos.mpr ha.1))]
  have hupp : StrictMonoOn f (Icc a r) := by
    intro x hx y hy hxy
    change slide l a b r x < slide l a b r y
    rw [slide_upper ha.1 ha.2 hx, slide_upper ha.1 ha.2 hy]
    linarith [mul_lt_mul_of_pos_left (sub_lt_sub_right hxy a)
      (div_pos (sub_pos.mpr hb.2) (sub_pos.mpr ha.2))]
  have hleft : StrictMonoOn f (Iic l) := by
    intro x hx y hy hxy
    change slide l a b r x < slide l a b r y
    rwa [slide_left ha.1 ha.2 hx, slide_left ha.1 ha.2 hy]
  have hright : StrictMonoOn f (Ici r) := by
    intro x hx y hy hxy
    change slide l a b r x < slide l a b r y
    rwa [slide_right ha.1 ha.2 hx, slide_right ha.1 ha.2 hy]
  have hl : StrictMonoOn f (Iic a) := by
    rw [← Iic_union_Icc_eq_Iic ha.1.le]
    exact hleft.union hlow isGreatest_Iic ⟨⟨le_rfl, ha.1.le⟩, fun _ x => x.1⟩
  have hr : StrictMonoOn f (Ici a) := by
    rw [← Icc_union_Ici_eq_Ici ha.2.le]
    exact hupp.union hright ⟨⟨ha.2.le, le_rfl⟩, fun _ x => x.2⟩ isLeast_Ici
  have hm : StrictMono f := hl.Iic_union_Ici hr
  have hfix (x : ℝ) (hx : x ∉ Ioo l r) : f x = x := by
    by_cases h : x ≤ l
    · exact slide_left ha.1 ha.2 h
    · exact slide_right ha.1 ha.2 (le_of_not_gt (fun h' => hx ⟨lt_of_not_ge h, h'⟩))
  have hsur : Function.Surjective f := by
    intro x
    by_cases hx : x ∈ Ioo l r
    · have hsub := intermediate_value_Icc (ha.1.trans ha.2).le
        (continuous_slide l a b r).continuousOn
      change Icc (f l) (f r) ⊆ f '' Icc l r at hsub
      have hx' : x ∈ Icc (f l) (f r) := by
        change x ∈ Icc (slide l a b r l) (slide l a b r r)
        rw [slide_left ha.1 ha.2 le_rfl, slide_right ha.1 ha.2 le_rfl]
        exact mem_Icc_of_Ioo hx
      obtain ⟨y, _, hey⟩ := hsub hx'
      exact ⟨y, hey⟩
    · exact ⟨x, hfix x hx⟩
  refine ⟨OrderIso.ofSurjective (OrderEmbedding.ofStrictMono f hm) hsur, ?_, hfix⟩
  change slide l a b r a = b
  simp [slide_upper ha.1 ha.2 (show a ∈ Icc a r from ⟨le_rfl, ha.2.le⟩)]

/-- The product action of increasing coordinate maps in the exact Euclidean plane. -/
def coordinateHomeomorph (e : Fin 2 → ℝ ≃o ℝ) : Plane ≃ₜ Plane :=
  (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).trans
    ((Homeomorph.piCongrRight (fun i => (e i).toHomeomorph)).trans
      (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).symm)

@[simp] theorem coordinateHomeomorph_apply (e : Fin 2 → ℝ ≃o ℝ) (z : Plane) (i : Fin 2) :
    coordinateHomeomorph e z i = e i (z i) := rfl

/-- The condition says that fixing all supporting lines preserves the set. -/
def InvariantUnderGrid (lines : Fin 2 → Finset ℝ) (K : Set Plane) : Prop :=
  ∀ e : Fin 2 → ℝ ≃o ℝ, (∀ i x, x ∈ lines i → e i x = x) →
    coordinateHomeomorph e '' K = K

theorem InvariantUnderGrid.closure {L : Fin 2 → Finset ℝ} {K : Set Plane}
    (h : InvariantUnderGrid L K) : InvariantUnderGrid L (closure K) := by
  intro e he
  rw [Homeomorph.image_closure, h e he]

theorem InvariantUnderGrid.frontier {L : Fin 2 → Finset ℝ} {K : Set Plane}
    (h : InvariantUnderGrid L K) : InvariantUnderGrid L (frontier K) := by
  intro e he
  rw [Homeomorph.image_frontier, h e he]

theorem InvariantUnderGrid.compl {L : Fin 2 → Finset ℝ} {K : Set Plane}
    (h : InvariantUnderGrid L K) : InvariantUnderGrid L Kᶜ := by
  intro e he
  rw [Homeomorph.image_compl, h e he]

theorem InvariantUnderGrid.connectedComponentIn {L : Fin 2 → Finset ℝ} {K : Set Plane}
    (h : InvariantUnderGrid L K) {a : Plane} (ha : a ∈ K) (hLa : ∀ i, a i ∈ L i) :
    InvariantUnderGrid L (connectedComponentIn K a) := by
  intro e he
  have hfix : coordinateHomeomorph e a = a := by
    ext i
    exact he i _ (hLa i)
  rw [(coordinateHomeomorph e).image_connectedComponentIn ha, h e he, hfix]

/-- Fixing both edge coordinates of each square preserves their union. -/
theorem invariantUnderGrid_square_union {ι : Type*} (s : Finset ι) (c : ι → Plane)
    (r : ι → ℝ) (L : Fin 2 → Finset ℝ)
    (hL : ∀ j ∈ s, ∀ i, squareEdgeCoordinates (c j) (r j) i ⊆ L i) :
    InvariantUnderGrid L (⋃ j ∈ s, openSquare (c j) (r j)) := by
  intro e he
  have hmem (z : Plane) (j : ι) (hj : j ∈ s) :
      coordinateHomeomorph e z ∈ openSquare (c j) (r j) ↔ z ∈ openSquare (c j) (r j) := by
    change (∀ i, dist (coordinateHomeomorph e z i) (c j i) < r j) ↔ _
    simp only [coordinateHomeomorph_apply, openSquare, mem_ofPred_eq, Real.dist_eq, abs_lt]
    apply forall_congr'
    intro i
    have hl := he i _ (hL j hj i (Or.inl rfl))
    have hr := he i _ (hL j hj i (Or.inr rfl))
    have hlow : e i (c j i - r j) < e i (z i) ↔ c j i - r j < z i := (e i).lt_iff_lt
    have hhigh : e i (z i) < e i (c j i + r j) ↔ z i < c j i + r j := (e i).lt_iff_lt
    rw [hl] at hlow
    rw [hr] at hhigh
    have hleft : -(r j) < e i (z i) - c j i ↔ -(r j) < z i - c j i := by
      rwa [lt_sub_iff_add_lt, lt_sub_iff_add_lt, add_comm (-(r j)), ← sub_eq_add_neg]
    have hright : e i (z i) - c j i < r j ↔ z i - c j i < r j := by
      rwa [sub_lt_iff_lt_add, sub_lt_iff_lt_add, add_comm (r j)]
    exact and_congr hleft hright
  apply subset_antisymm
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp hz
    obtain ⟨hjs, hzj⟩ := mem_iUnion.mp hj
    exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hjs, (hmem z j hjs).mpr hzj⟩⟩
  · intro z hz
    obtain ⟨y, rfl⟩ := (coordinateHomeomorph e).surjective z
    obtain ⟨j, hj⟩ := mem_iUnion.mp hz
    obtain ⟨hjs, hzj⟩ := mem_iUnion.mp hj
    exact ⟨y, mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hjs, (hmem y j hjs).mp hzj⟩⟩, rfl⟩

/-- Membership is constant when one coordinate moves inside a gap of the grid
and every other coordinate is fixed. -/
theorem InvariantUnderGrid.move_inside_gap {L : Fin 2 → Finset ℝ} {K : Set Plane}
    (h : InvariantUnderGrid L K) {p q : Plane} (hp : p ∈ K)
    (i : Fin 2) (hsame : ∀ j, j ≠ i → q j = p j) {l r : ℝ}
    (hpI : p i ∈ Ioo l r) (hqI : q i ∈ Ioo l r) (hgap : ∀ x ∈ L i, x ∉ Ioo l r) :
    q ∈ K := by
  obtain ⟨e, hmove, hfix⟩ := exists_orderIso_slide hpI hqI
  let es (j : Fin 2) : ℝ ≃o ℝ := if j = i then e else OrderIso.refl _
  have hfixed (j : Fin 2) (x : ℝ) (hx : x ∈ L j) : es j x = x := by
    by_cases hj : j = i
    · subst j
      simpa [es] using hfix x (hgap x hx)
    · simp [es, hj]
  have heq : coordinateHomeomorph es p = q := by
    ext j
    rw [coordinateHomeomorph_apply]
    by_cases hj : j = i
    · subst j
      simpa [es] using hmove
    · simp [es, hj, hsame j hj]
  exact h es hfixed ▸ ⟨p, hp, heq⟩

end

end Mo510489
end BundlePart017


/- Source module: Mo510489.RectangleWinding -/
section BundlePart018



/-!
# Winding of an axis-aligned rectangle

We use the logarithm increments of the four counterclockwise sides. Their
sum is one period of the exponential inside the rectangle and zero outside.
-/

namespace Mo510489

open Set

noncomputable section

/-- Counterclockwise sum of the logarithmic increments of a rectangle. -/
def rectangleLog (p : ℂ) (x₀ x₁ y₀ y₁ : ℝ) : ℂ :=
  edgeLog p ⟨x₀, y₀⟩ ⟨x₁, y₀⟩ + edgeLog p ⟨x₁, y₀⟩ ⟨x₁, y₁⟩ +
    edgeLog p ⟨x₁, y₁⟩ ⟨x₀, y₁⟩ + edgeLog p ⟨x₀, y₁⟩ ⟨x₀, y₀⟩

private theorem im_edgeQuotient_pos {p a b : ℂ}
    (h : 0 < (b.im - p.im) * (a.re - p.re) - (b.re - p.re) * (a.im - p.im)) :
    0 < ((b - p) / (a - p)).im := by
  have ha : a - p ≠ 0 := by
    intro he
    have ha := sub_eq_zero.mp he
    simp [ha] at h
  rw [Complex.div_im, ← sub_div]
  exact div_pos h (Complex.normSq_pos.mpr ha)

private theorem edgeLog_im_mem_Ioo {p a b : ℂ} (h : 0 < ((b - p) / (a - p)).im) :
    (edgeLog p a b).im ∈ Ioo 0 Real.pi := by
  rw [edgeLog, Complex.log_im]
  exact ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr h.le) (fun he =>
    h.ne' (Complex.arg_eq_zero_iff.mp he.symm).2),
    Complex.arg_lt_pi_iff.mpr (Or.inr h.ne')⟩

private theorem exp_edgeLog {p a b : ℂ} (ha : a - p ≠ 0) (hb : b - p ≠ 0) :
    Complex.exp (edgeLog p a b) = (b - p) / (a - p) :=
  Complex.exp_log (div_ne_zero hb ha)

/-- The rectangle winds once counterclockwise about a strictly interior point. -/
theorem rectangleLog_eq_period_of_inside {p : ℂ} {x₀ x₁ y₀ y₁ : ℝ}
    (hx : p.re ∈ Ioo x₀ x₁) (hy : p.im ∈ Ioo y₀ y₁) :
    rectangleLog p x₀ x₁ y₀ y₁ = 2 * (Real.pi : ℂ) * Complex.I := by
  let a : ℂ := ⟨x₀, y₀⟩
  let b : ℂ := ⟨x₁, y₀⟩
  let c : ℂ := ⟨x₁, y₁⟩
  let d : ℂ := ⟨x₀, y₁⟩
  have hab : 0 < ((b - p) / (a - p)).im := by
    apply im_edgeQuotient_pos
    change 0 < (y₀ - p.im) * (x₀ - p.re) - (x₁ - p.re) * (y₀ - p.im)
    have e := mul_pos (sub_pos.mpr (hx.1.trans hx.2)) (sub_pos.mpr hy.1)
    nlinarith only [e]
  have hbc : 0 < ((c - p) / (b - p)).im := by
    apply im_edgeQuotient_pos
    change 0 < (y₁ - p.im) * (x₁ - p.re) - (x₁ - p.re) * (y₀ - p.im)
    have e := mul_pos (sub_pos.mpr (hy.1.trans hy.2)) (sub_pos.mpr hx.2)
    nlinarith only [e]
  have hcd : 0 < ((d - p) / (c - p)).im := by
    apply im_edgeQuotient_pos
    change 0 < (y₁ - p.im) * (x₁ - p.re) - (x₀ - p.re) * (y₁ - p.im)
    have e := mul_pos (sub_pos.mpr (hx.1.trans hx.2)) (sub_pos.mpr hy.2)
    nlinarith only [e]
  have hda : 0 < ((a - p) / (d - p)).im := by
    apply im_edgeQuotient_pos
    change 0 < (y₀ - p.im) * (x₀ - p.re) - (x₀ - p.re) * (y₁ - p.im)
    have e := mul_pos (sub_pos.mpr (hy.1.trans hy.2)) (sub_pos.mpr hx.1)
    nlinarith only [e]
  have ha : a - p ≠ 0 := by
    intro he
    have hre := congrArg Complex.re (sub_eq_zero.mp he)
    exact hx.1.ne hre
  have hb : b - p ≠ 0 := by
    intro he
    have hre := congrArg Complex.re (sub_eq_zero.mp he)
    exact hx.2.ne' hre
  have hc : c - p ≠ 0 := by
    intro he
    have hre := congrArg Complex.re (sub_eq_zero.mp he)
    exact hx.2.ne' hre
  have hd : d - p ≠ 0 := by
    intro he
    have hre := congrArg Complex.re (sub_eq_zero.mp he)
    exact hx.1.ne hre
  have hexp : Complex.exp (rectangleLog p x₀ x₁ y₀ y₁) = 1 := by
    change Complex.exp (edgeLog p a b + edgeLog p b c + edgeLog p c d + edgeLog p d a) = _
    simp only [Complex.exp_add, exp_edgeLog ha hb, exp_edgeLog hb hc,
      exp_edgeLog hc hd, exp_edgeLog hd ha]
    field_simp [ha, hb, hc, hd]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
  have hIm₁ : 0 < (rectangleLog p x₀ x₁ y₀ y₁).im := by
    change 0 < (edgeLog p a b + edgeLog p b c + edgeLog p c d + edgeLog p d a).im
    simp only [Complex.add_im]
    linarith only [(edgeLog_im_mem_Ioo hab).1, (edgeLog_im_mem_Ioo hbc).1,
      (edgeLog_im_mem_Ioo hcd).1, (edgeLog_im_mem_Ioo hda).1]
  have hIm₂ : (rectangleLog p x₀ x₁ y₀ y₁).im < 4 * Real.pi := by
    change (edgeLog p a b + edgeLog p b c + edgeLog p c d + edgeLog p d a).im < _
    simp only [Complex.add_im]
    linarith only [(edgeLog_im_mem_Ioo hab).2, (edgeLog_im_mem_Ioo hbc).2,
      (edgeLog_im_mem_Ioo hcd).2, (edgeLog_im_mem_Ioo hda).2]
  have hkIm : (rectangleLog p x₀ x₁ y₀ y₁).im = (k : ℝ) * (2 * Real.pi) := by
    simpa [Complex.mul_im, Complex.mul_re] using congrArg Complex.im hk
  have h₁ : 0 < (k : ℝ) := by
    rw [hkIm] at hIm₁
    exact pos_of_mul_pos_left hIm₁ Real.two_pi_pos.le
  have h₂ : (k : ℝ) < 2 := by
    rw [hkIm] at hIm₂
    by_contra! hn
    have h := mul_le_mul_of_nonneg_right hn Real.two_pi_pos.le
    linarith
  have h₁' : (0 : ℤ) < k := by exact_mod_cast h₁
  have h₂' : k < (2 : ℤ) := by exact_mod_cast h₂
  rw [hk, show k = 1 by omega, Int.cast_one, one_mul]

private theorem quadrilateralLog_eq_zero_of_convex {U : Set ℂ} (hU : IsOpen U)
    (hconv : Convex ℝ U) {p a b c d : ℂ} (hp : p ∉ U)
    (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (hd : d ∈ U) :
    edgeLog p a b + edgeLog p b c + edgeLog p c d + edgeLog p d a = 0 := by
  have : ContractibleSpace U := hconv.contractibleSpace ⟨a, ha⟩
  have hsc : IsSimplyConnected U := inferInstanceAs (SimplyConnectedSpace U)
  obtain ⟨F, hF, hexp⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc hU
    (g := fun z => z - p) (continuous_id.sub continuous_const).continuousOn (by
      rintro ⟨z, hz, he⟩
      exact hp ((sub_eq_zero.mp he) ▸ hz))
  have h (u v : ℂ) (hu : u ∈ U) (hv : v ∈ U) : edgeLog p u v = F v - F u :=
    edgeLog_eq_sub_of_continuous_log hF (fun _ hz => hexp hz) hp (hconv.segment_subset hu hv)
  rw [h a b ha hb, h b c hb hc, h c d hc hd, h d a hd ha]
  ring

/-- If a coordinate strictly separates the point from the rectangle, the
boundary has zero logarithmic increment about the point. -/
theorem rectangleLog_eq_zero_of_outside {p : ℂ} {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁)
    (h : p.re < x₀ ∨ x₁ < p.re ∨ p.im < y₀ ∨ y₁ < p.im) :
    rectangleLog p x₀ x₁ y₀ y₁ = 0 := by
  unfold rectangleLog
  rcases h with h | h | h | h
  · exact quadrilateralLog_eq_zero_of_convex (isOpen_lt continuous_const Complex.continuous_re)
      (convex_halfSpace_re_gt p.re) (lt_irrefl p.re) h (h.trans_le hx) (h.trans_le hx) h
  · exact quadrilateralLog_eq_zero_of_convex (isOpen_lt Complex.continuous_re continuous_const)
      (convex_halfSpace_re_lt p.re) (lt_irrefl p.re) (hx.trans_lt h) h h (hx.trans_lt h)
  · exact quadrilateralLog_eq_zero_of_convex (isOpen_lt continuous_const Complex.continuous_im)
      (convex_halfSpace_im_gt p.im) (lt_irrefl p.im) h h (h.trans_le hy) (h.trans_le hy)
  · exact quadrilateralLog_eq_zero_of_convex (isOpen_lt Complex.continuous_im continuous_const)
      (convex_halfSpace_im_lt p.im) (lt_irrefl p.im) (hy.trans_lt h) (hy.trans_lt h) h h

end

end Mo510489
end BundlePart018


/- Source module: Mo510489.GridFill -/
section BundlePart019



/-!
# Finite grid filling in a simply connected domain

The boundary chain of a finite grid region cancels all internal edges.
The remaining oriented edges detect the interior cells by winding.
-/

namespace Mo510489

open Set
open scoped BigOperators

noncomputable section

/-- An oriented grid edge. Horizontal edges point east; vertical edges point north. -/
inductive GridEdge where
  | horizontal (i j : ℤ)
  | vertical (i j : ℤ)
  deriving DecidableEq

/-- Strictly increasing coordinates for the grid lines. -/
structure RectangularGrid where
  x : ℤ → ℝ
  y : ℤ → ℝ
  mono_x : StrictMono x
  mono_y : StrictMono y

namespace RectangularGrid

def vertex (g : RectangularGrid) (i j : ℤ) : ℂ := ⟨g.x i, g.y j⟩

def edgeStart (g : RectangularGrid) : GridEdge → ℂ
  | .horizontal i j | .vertical i j => g.vertex i j

def edgeEnd (g : RectangularGrid) : GridEdge → ℂ
  | .horizontal i j => g.vertex (i + 1) j
  | .vertical i j => g.vertex i (j + 1)

def edgeSegment (g : RectangularGrid) (e : GridEdge) : Set ℂ :=
  segment ℝ (g.edgeStart e) (g.edgeEnd e)

/-- The open cell indexed by its southwest corner. -/
def cellInterior (g : RectangularGrid) (ij : ℤ × ℤ) : Set ℂ :=
  {p | p.re ∈ Ioo (g.x ij.1) (g.x (ij.1 + 1)) ∧
      p.im ∈ Ioo (g.y ij.2) (g.y (ij.2 + 1))}

/-- The corresponding closed cell, including all four edges. -/
def cellClosed (g : RectangularGrid) (ij : ℤ × ℤ) : Set ℂ :=
  {p | p.re ∈ Icc (g.x ij.1) (g.x (ij.1 + 1)) ∧
      p.im ∈ Icc (g.y ij.2) (g.y (ij.2 + 1))}

theorem cellInterior_subset_cellClosed (g : RectangularGrid) (ij : ℤ × ℤ) :
    g.cellInterior ij ⊆ g.cellClosed ij :=
  fun _ hz => ⟨mem_Icc_of_Ioo hz.1, mem_Icc_of_Ioo hz.2⟩

theorem convex_cellClosed (g : RectangularGrid) (ij : ℤ × ℤ) : Convex ℝ (g.cellClosed ij) :=
  ((convex_Icc _ _).linear_preimage Complex.reCLM.toLinearMap).inter
    ((convex_Icc _ _).linear_preimage Complex.imCLM.toLinearMap)

private theorem cellInterior_unique (g : RectangularGrid) {p : ℂ} {a b : ℤ × ℤ}
    (ha : p ∈ g.cellInterior a) (hb : p ∈ g.cellInterior b) : a = b := by
  have same {i j : ℤ} {f : ℤ → ℝ} (hf : StrictMono f) {t : ℝ}
      (hi : t ∈ Ioo (f i) (f (i + 1))) (hj : t ∈ Ioo (f j) (f (j + 1))) : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · have h' : i + 1 ≤ j := by omega
      exact ((hi.2.trans_le (hf.monotone h')).not_gt hj.1).elim
    · exact h
    · have h' : j + 1 ≤ i := by omega
      exact ((hj.2.trans_le (hf.monotone h')).not_gt hi.1).elim
  exact Prod.ext (same g.mono_x ha.1 hb.1) (same g.mono_y ha.2 hb.2)

/-- A point off the grid lines is off every grid edge. -/
theorem notMem_edgeSegment (g : RectangularGrid) {p : ℂ}
    (hx : ∀ i, p.re ≠ g.x i) (hy : ∀ j, p.im ≠ g.y j) (e : GridEdge) : p ∉ g.edgeSegment e := by
  intro h
  unfold edgeSegment at h
  rw [segment_eq_image_lineMap] at h
  obtain ⟨t, _, he⟩ := h
  cases e with
  | horizontal i j =>
    apply hy j
    rw [← he, AffineMap.lineMap_apply_module']
    simp [edgeStart, edgeEnd, vertex, Complex.real_smul, Complex.mul_im]
  | vertical i j =>
    apply hx i
    rw [← he, AffineMap.lineMap_apply_module']
    simp [edgeStart, edgeEnd, vertex, Complex.real_smul, Complex.mul_re]

end RectangularGrid

/-- Counterclockwise boundary of the grid cell indexed by its southwest corner. -/
def gridCellBoundary (ij : ℤ × ℤ) : GridEdge →₀ ℂ :=
  Finsupp.single (.horizontal ij.1 ij.2) 1 +
    Finsupp.single (.vertical (ij.1 + 1) ij.2) 1 -
    Finsupp.single (.horizontal ij.1 (ij.2 + 1)) 1 -
    Finsupp.single (.vertical ij.1 ij.2) 1

/-- Boundary chain of a finite set of grid cells, with internal edges canceled. -/
def gridBoundary (cells : Finset (ℤ × ℤ)) : GridEdge →₀ ℂ :=
  ∑ ij ∈ cells, gridCellBoundary ij

theorem gridBoundary_horizontal (cells : Finset (ℤ × ℤ)) (i j : ℤ) :
    gridBoundary cells (.horizontal i j) =
      (if (i, j) ∈ cells then 1 else 0) - (if (i, j - 1) ∈ cells then 1 else 0) := by
  classical
  have h (ij : ℤ × ℤ) : gridCellBoundary ij (.horizontal i j) =
      (if ij = (i, j) then 1 else 0) - (if ij = (i, j - 1) then 1 else 0) := by
    have hshift : GridEdge.horizontal ij.1 (ij.2 + 1) = .horizontal i j ↔ ij = (i, j - 1) := by
      rw [GridEdge.horizontal.injEq, Prod.ext_iff]
      change (_ ∧ ij.2 + 1 = j) ↔ (_ ∧ ij.2 = j - 1)
      omega
    simp [gridCellBoundary, Finsupp.single_apply, hshift, GridEdge.horizontal.injEq, Prod.ext_iff]
  simp [gridBoundary, Finsupp.finsetSum_apply, h, Finset.sum_sub_distrib]

theorem gridBoundary_vertical (cells : Finset (ℤ × ℤ)) (i j : ℤ) :
    gridBoundary cells (.vertical i j) =
      (if (i - 1, j) ∈ cells then 1 else 0) - (if (i, j) ∈ cells then 1 else 0) := by
  classical
  have h (ij : ℤ × ℤ) : gridCellBoundary ij (.vertical i j) =
      (if ij = (i - 1, j) then 1 else 0) - (if ij = (i, j) then 1 else 0) := by
    have hshift : GridEdge.vertical (ij.1 + 1) ij.2 = .vertical i j ↔ ij = (i - 1, j) := by
      rw [GridEdge.vertical.injEq, Prod.ext_iff]
      change (ij.1 + 1 = i ∧ _) ↔ (ij.1 = i - 1 ∧ _)
      omega
    simp [gridCellBoundary, Finsupp.single_apply, hshift, GridEdge.vertical.injEq, Prod.ext_iff]
  simp [gridBoundary, Finsupp.finsetSum_apply, h, Finset.sum_sub_distrib]

/-- Each surviving boundary edge lies in a selected cell and in an adjacent
unselected cell. This is the precise cancellation property used to locate it
near the original frontier. -/
theorem exists_cells_of_mem_gridBoundary_support (g : RectangularGrid) (cells : Finset (ℤ × ℤ))
    (e : GridEdge) (he : e ∈ (gridBoundary cells).support) :
    ∃ k ∈ cells, ∃ l ∉ cells,
      g.edgeSegment e ⊆ g.cellClosed k ∧ g.edgeSegment e ⊆ g.cellClosed l := by
  classical
  have xle (i : ℤ) : g.x i ≤ g.x (i + 1) := g.mono_x.monotone (by omega)
  have yle (j : ℤ) : g.y j ≤ g.y (j + 1) := g.mono_y.monotone (by omega)
  have xle' (i : ℤ) : g.x (i - 1) ≤ g.x i := g.mono_x.monotone (by omega)
  have yle' (j : ℤ) : g.y (j - 1) ≤ g.y j := g.mono_y.monotone (by omega)
  cases e with
  | horizontal i j =>
    have ha : g.edgeSegment (.horizontal i j) ⊆ g.cellClosed (i, j) :=
      (g.convex_cellClosed _).segment_subset
        ⟨⟨le_rfl, xle i⟩, ⟨le_rfl, yle j⟩⟩ ⟨⟨xle i, le_rfl⟩, ⟨le_rfl, yle j⟩⟩
    have hb : g.edgeSegment (.horizontal i j) ⊆ g.cellClosed (i, j - 1) := by
      apply (g.convex_cellClosed _).segment_subset
      · exact ⟨⟨le_rfl, xle i⟩, ⟨yle' j, by simp [RectangularGrid.edgeStart, RectangularGrid.vertex]⟩⟩
      · exact ⟨⟨xle i, le_rfl⟩, ⟨yle' j, by simp [RectangularGrid.edgeEnd, RectangularGrid.vertex]⟩⟩
    rw [Finsupp.mem_support_iff, gridBoundary_horizontal] at he
    by_cases h₁ : (i, j) ∈ cells <;> by_cases h₂ : (i, j - 1) ∈ cells
    · simp [h₁, h₂] at he
    · exact ⟨_, h₁, _, h₂, ha, hb⟩
    · exact ⟨_, h₂, _, h₁, hb, ha⟩
    · simp [h₁, h₂] at he
  | vertical i j =>
    have ha : g.edgeSegment (.vertical i j) ⊆ g.cellClosed (i, j) :=
      (g.convex_cellClosed _).segment_subset
        ⟨⟨le_rfl, xle i⟩, ⟨le_rfl, yle j⟩⟩ ⟨⟨le_rfl, xle i⟩, ⟨yle j, le_rfl⟩⟩
    have hb : g.edgeSegment (.vertical i j) ⊆ g.cellClosed (i - 1, j) := by
      apply (g.convex_cellClosed _).segment_subset
      · exact ⟨⟨xle' i, by simp [RectangularGrid.edgeStart, RectangularGrid.vertex]⟩, ⟨le_rfl, yle j⟩⟩
      · exact ⟨⟨xle' i, by simp [RectangularGrid.edgeEnd, RectangularGrid.vertex]⟩, ⟨yle j, le_rfl⟩⟩
    rw [Finsupp.mem_support_iff, gridBoundary_vertical] at he
    by_cases h₁ : (i, j) ∈ cells <;> by_cases h₂ : (i - 1, j) ∈ cells
    · simp [h₁, h₂] at he
    · exact ⟨_, h₁, _, h₂, ha, hb⟩
    · exact ⟨_, h₂, _, h₁, hb, ha⟩
    · simp [h₁, h₂] at he

theorem gridBoundary_balanced (g : RectangularGrid) (cells : Finset (ℤ × ℤ)) (F : ℂ → ℂ) :
    Finsupp.linearCombination ℂ (fun e => F (g.edgeEnd e) - F (g.edgeStart e))
      (gridBoundary cells) = 0 := by
  rw [gridBoundary, map_sum]
  apply Finset.sum_eq_zero
  intro ij _
  simp only [gridCellBoundary, map_add, map_sub, Finsupp.linearCombination_single,
    one_smul, RectangularGrid.edgeStart, RectangularGrid.edgeEnd]
  ring

private theorem gridCellBoundary_log (g : RectangularGrid) (ij : ℤ × ℤ) {p : ℂ}
    (hx : ∀ i, p.re ≠ g.x i) (hy : ∀ j, p.im ≠ g.y j) :
    Finsupp.linearCombination ℂ (fun e => edgeLog p (g.edgeStart e) (g.edgeEnd e))
      (gridCellBoundary ij) = rectangleLog p (g.x ij.1) (g.x (ij.1 + 1)) (g.y ij.2) (g.y (ij.2 + 1)) := by
  have ht := edgeLog_reverse (g.notMem_edgeSegment hx hy (.horizontal ij.1 (ij.2 + 1)))
  have hl := edgeLog_reverse (g.notMem_edgeSegment hx hy (.vertical ij.1 ij.2))
  simp only [RectangularGrid.edgeStart, RectangularGrid.edgeEnd,
    RectangularGrid.vertex] at ht hl
  simp only [gridCellBoundary, map_add, map_sub, Finsupp.linearCombination_single, one_smul,
    RectangularGrid.edgeStart, RectangularGrid.edgeEnd, RectangularGrid.vertex, rectangleLog, ht, hl]
  ring

private theorem gridCellBoundary_log_zero_of_not_mem (g : RectangularGrid)
    (ij : ℤ × ℤ) {p : ℂ} (hx : ∀ i, p.re ≠ g.x i) (hy : ∀ j, p.im ≠ g.y j)
    (hp : p ∉ g.cellInterior ij) :
    Finsupp.linearCombination ℂ (fun e => edgeLog p (g.edgeStart e) (g.edgeEnd e))
      (gridCellBoundary ij) = 0 := by
  rw [gridCellBoundary_log g ij hx hy]
  apply rectangleLog_eq_zero_of_outside (g.mono_x (by omega)).le (g.mono_y (by omega)).le
  by_contra! h
  exact hp ⟨⟨lt_of_le_of_ne h.1 (hx _).symm, lt_of_le_of_ne h.2.1 (hx _)⟩,
    ⟨lt_of_le_of_ne h.2.2.1 (hy _).symm, lt_of_le_of_ne h.2.2.2 (hy _)⟩⟩

/-- Winding of the surviving boundary edges places every point off the grid
lines in a selected open cell inside the simply connected ambient domain. -/
theorem mem_domain_of_grid_boundary (g : RectangularGrid) (cells : Finset (ℤ × ℤ))
    {U : Set ℂ} (hU : IsOpen U) (hsc : IsSimplyConnected U)
    (hboundary : ∀ e ∈ (gridBoundary cells).support, g.edgeSegment e ⊆ U)
    {p : ℂ} (hx : ∀ i, p.re ≠ g.x i) (hy : ∀ j, p.im ≠ g.y j)
    {ij : ℤ × ℤ} (hij : ij ∈ cells) (hp : p ∈ g.cellInterior ij) : p ∈ U := by
  classical
  by_contra hnot
  let E (e : GridEdge) := edgeLog p (g.edgeStart e) (g.edgeEnd e)
  let D := gridBoundary cells
  have hzero : Finsupp.linearCombination ℂ E D = 0 := by
    change ∑ e ∈ D.support, D e * E e = 0
    apply sum_edgeLog_eq_zero D.support _ _ D hU hsc hnot hboundary
    intro F
    exact gridBoundary_balanced g cells F
  have hsum : Finsupp.linearCombination ℂ E D =
      Finsupp.linearCombination ℂ E (gridCellBoundary ij) := by
    rw [show D = ∑ k ∈ cells, gridCellBoundary k from rfl, map_sum]
    apply Finset.sum_eq_single ij
    · intro k _ hne
      exact gridCellBoundary_log_zero_of_not_mem g k hx hy
        (fun hk => hne (g.cellInterior_unique hk hp))
    · exact fun h => (h hij).elim
  rw [hsum, gridCellBoundary_log g ij hx hy,
    rectangleLog_eq_period_of_inside hp.1 hp.2] at hzero
  have hpine : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  exact (mul_ne_zero (mul_ne_zero (by norm_num) hpine) Complex.I_ne_zero) hzero

end

end Mo510489
end BundlePart019


/- Source module: Mo510489.HoleFilling -/
section BundlePart020




/-!
# Filling bounded planar holes

Place a fine rectangular grid with the tested point in the center of a cell.
Select exactly the closed cells meeting the bounded set. Every surviving
boundary edge is near the original frontier, so the winding obstruction
applies inside the ambient simply connected domain.
-/

namespace Mo510489

open Set Metric

noncomputable section

private def centeredGrid (p : ℂ) (r : ℝ) (hr : 0 < r) : RectangularGrid where
  x i := p.re + r * ((i : ℝ) - 1 / 2)
  y j := p.im + r * ((j : ℝ) - 1 / 2)
  mono_x := by
    intro i j h
    have h' : (i : ℝ) < j := by exact_mod_cast h
    exact add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right h' _) hr) _
  mono_y := by
    intro i j h
    have h' : (i : ℝ) < j := by exact_mod_cast h
    exact add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right h' _) hr) _

private theorem half_ne_int (i : ℤ) : (i : ℝ) ≠ 1 / 2 := by
  intro h
  have h' : (i * 2 : ℤ) = 1 := by exact_mod_cast (show (i : ℝ) * 2 = 1 by linarith)
  omega

private theorem center_off_lines (a r : ℝ) (hr : 0 < r) (i : ℤ) :
    a ≠ a + r * ((i : ℝ) - 1 / 2) := by
  intro he
  have he' : r * ((i : ℝ) - 1 / 2) = 0 := by linarith
  exact half_ne_int i (sub_eq_zero.mp ((mul_eq_zero.mp he').resolve_left hr.ne'))

private theorem bounded_indices (a r M : ℝ) (hr : 0 < r) :
    ∃ N : ℤ, ∀ i : ℤ, ∀ b : ℝ, |b| ≤ M →
      a + r * ((i : ℝ) - 1 / 2) ≤ b →
      b ≤ a + r * (((i + 1 : ℤ) : ℝ) - 1 / 2) →
      i ∈ Icc (-N) N := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((M + |a|) / r + 1)
  have h := (div_lt_iff₀ hr).mp (show (M + |a|) / r < (N : ℝ) - 1 by linarith)
  have he := abs_le.mp (le_refl |a|)
  refine ⟨N, fun i b hb hlo hhi => ?_⟩
  have hb' := abs_le.mp hb
  push_cast at hhi
  constructor
  · by_contra! hn
    have hn' : (i : ℝ) < -(N : ℝ) := by exact_mod_cast hn
    have hm := mul_lt_mul_of_pos_left hn' hr
    linarith
  · by_contra! hn
    have hn' : (N : ℝ) < (i : ℝ) := by exact_mod_cast hn
    have hm := mul_lt_mul_of_pos_left hn' hr
    linarith

private theorem finite_cells_meeting_bounded (p : ℂ) (r : ℝ) (hr : 0 < r)
    {V : Set ℂ} (hV : Bornology.IsBounded V) :
    {ij | ((centeredGrid p r hr).cellClosed ij ∩ V).Nonempty}.Finite := by
  obtain ⟨M, hM⟩ := hV.exists_norm_le
  obtain ⟨Nx, hx⟩ := bounded_indices p.re r M hr
  obtain ⟨Ny, hy⟩ := bounded_indices p.im r M hr
  apply ((finite_Icc (-Nx) Nx).prod (finite_Icc (-Ny) Ny)).subset
  rintro ij ⟨z, hcell, hz⟩
  exact ⟨hx ij.1 z.re ((Complex.abs_re_le_norm z).trans (hM z hz)) hcell.1.1 hcell.1.2,
    hy ij.2 z.im ((Complex.abs_im_le_norm z).trans (hM z hz)) hcell.2.1 hcell.2.2⟩

private theorem centeredGrid_dist_le (p : ℂ) (r : ℝ) (hr : 0 < r) {ij : ℤ × ℤ} {z w : ℂ}
    (hz : z ∈ (centeredGrid p r hr).cellClosed ij)
    (hw : w ∈ (centeredGrid p r hr).cellClosed ij) :
    dist z w ≤ 2 * r := by
  have coord {a b base : ℝ} {i : ℤ}
      (ha : a ∈ Icc (base + r * ((i : ℝ) - 1 / 2))
        (base + r * (((i + 1 : ℤ) : ℝ) - 1 / 2)))
      (hb : b ∈ Icc (base + r * ((i : ℝ) - 1 / 2))
        (base + r * (((i + 1 : ℤ) : ℝ) - 1 / 2))) : |a - b| ≤ r := by
    have ha₁ := ha.1
    have ha₂ := ha.2
    have hb₁ := hb.1
    have hb₂ := hb.2
    push_cast at ha₂ hb₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hx : |z.re - w.re| ≤ r := coord (base := p.re) (i := ij.1) hz.1 hw.1
  have hy : |z.im - w.im| ≤ r := coord (base := p.im) (i := ij.2) hz.2 hw.2
  rw [dist_eq_norm]
  exact (Complex.norm_le_abs_re_add_abs_im (z - w)).trans (by
    rw [Complex.sub_re, Complex.sub_im]
    linarith)

private theorem segment_meets_frontier {V : Set ℂ} {z w : ℂ} (hz : z ∈ V) (hw : w ∉ V) :
    (segment ℝ z w ∩ frontier V).Nonempty := by
  by_contra h
  have hsubset : segment ℝ z w ⊆ interior V ∪ interior Vᶜ := by
    rw [← compl_frontier_eq_union_interior]
    exact fun x hx hfront => h ⟨x, hx, hfront⟩
  have hdisj : Disjoint (interior V) (interior Vᶜ) :=
    Set.disjoint_left.mpr fun _ hx hy => (interior_subset hy) (interior_subset hx)
  rcases IsPreconnected.subset_or_subset isOpen_interior isOpen_interior hdisj hsubset
    (convex_segment (𝕜 := ℝ) z w).isPreconnected with hin | hout
  · exact hw (interior_subset (hin (right_mem_segment ℝ z w)))
  · exact (interior_subset (hout (left_mem_segment ℝ z w))) hz

/-- In a simply connected open complex domain, enclosing the frontier of a
bounded planar set forces the entire bounded set to lie in the domain. -/
theorem bounded_region_subset_of_frontier_subset {V U : Set ℂ}
    (hV : Bornology.IsBounded V) (hU : IsOpen U) (hsc : IsSimplyConnected U)
    (hfront : frontier V ⊆ U) : V ⊆ U := by
  classical
  intro p hp
  have hcompact : IsCompact (frontier V) := by
    obtain ⟨M, hM⟩ := hV.closure.exists_norm_le
    refine (isCompact_closedBall (0 : ℂ) M).of_isClosed_subset isClosed_frontier ?_
    intro z hz
    exact mem_closedBall.mpr (by rw [dist_zero_right]; exact hM z (frontier_subset_closure hz))
  obtain ⟨ε, hε, hthick⟩ := hcompact.exists_thickening_subset_open hU hfront
  let r := ε / 4
  have hr : 0 < r := by dsimp [r]; positivity
  let g := centeredGrid p r hr
  let eligible := {ij | (g.cellClosed ij ∩ V).Nonempty}
  have hfin : eligible.Finite := finite_cells_meeting_bounded p r hr hV
  let cells := hfin.toFinset
  have hmem (ij : ℤ × ℤ) : ij ∈ cells ↔ (g.cellClosed ij ∩ V).Nonempty :=
    hfin.mem_toFinset
  have hbdy (e : GridEdge) (he : e ∈ (gridBoundary cells).support) : g.edgeSegment e ⊆ U := by
    obtain ⟨k, hk, l, hl, heK, heL⟩ := exists_cells_of_mem_gridBoundary_support g cells e he
    intro w hw
    obtain ⟨z, hzK, hzV⟩ := (hmem k).mp hk
    have hwV : w ∉ V := fun hm => hl ((hmem l).mpr ⟨w, heL hw, hm⟩)
    obtain ⟨q, hqseg, hqfront⟩ := segment_meets_frontier hzV hwV
    have hd : dist q w ≤ 2 * r := (mem_closedBall.mp
      (segment_subset_closedBall_right z w hqseg)).trans (centeredGrid_dist_le p r hr hzK (heK hw))
    apply hthick (ball_subset_thickening hqfront ε ?_)
    exact mem_ball.mpr (by rw [dist_comm]; exact hd.trans_lt (by dsimp [r]; linarith))
  have hp0 : p ∈ g.cellInterior (0, 0) := by
    change p.re ∈ Ioo (g.x 0) (g.x (0 + 1)) ∧ p.im ∈ Ioo (g.y 0) (g.y (0 + 1))
    simp only [g, centeredGrid, mem_Ioo, Int.cast_zero, zero_add, Int.cast_one]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  exact mem_domain_of_grid_boundary g cells hU hsc hbdy
    (center_off_lines p.re r hr) (center_off_lines p.im r hr)
    ((hmem (0, 0)).mpr ⟨p, g.cellInterior_subset_cellClosed _ hp0, hp⟩) hp0

/-- The same frontier criterion on the Euclidean plane of the registered
problem; it also contains the closure of the bounded set in the domain. -/
theorem closure_subset_of_bounded_region_frontier_subset
    {U V : Set OMA.S_mo_510489.Plane} (hV : Bornology.IsBounded V)
    (hU : IsOpen U) (hsc : OMA.S_mo_510489.IsSimplyConnected U) (hfront : frontier V ⊆ U) :
    closure V ⊆ U := by
  let i := Complex.orthonormalBasisOneI.repr.symm
  have hfront' : frontier (i '' V) ⊆ i '' U := by
    change frontier (i.toHomeomorph '' V) ⊆ i.toHomeomorph '' U
    rw [← i.toHomeomorph.image_frontier V]
    exact image_mono hfront
  have hsub' := bounded_region_subset_of_frontier_subset
    (i.isometry.lipschitz.isBounded_image hV) (i.toHomeomorph.isOpenMap _ hU)
    ((i.toHomeomorph.isSimplyConnected_image (s := U)).mpr (simplyConnected_of_registered hsc))
    hfront'
  have hsub : V ⊆ U := fun x hx =>
    i.injective.mem_set_image.mp (hsub' (mem_image_of_mem i hx))
  rw [closure_eq_self_union_frontier]
  exact union_subset hsub hfront

/-- The frontier of a component of an open set lies outside the open set. -/
theorem frontier_connectedComponentIn_subset_compl {α : Type*} [TopologicalSpace α]
    [LocallyConnectedSpace α] {W : Set α} (hW : IsOpen W) (x : α) :
    frontier (connectedComponentIn W x) ⊆ Wᶜ := by
  intro y hy hyW
  have hyCl := frontier_subset_closure hy
  have ho : IsOpen (connectedComponentIn W y) := hW.connectedComponentIn
  obtain ⟨z, hzY, hzX⟩ := mem_closure_iff_nhds.mp hyCl _
    (ho.mem_nhds (mem_connectedComponentIn hyW))
  have he := (connectedComponentIn_eq hzY).trans (connectedComponentIn_eq hzX).symm
  have hyV : y ∈ connectedComponentIn W x := he ▸ mem_connectedComponentIn hyW
  exact (disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hW.connectedComponentIn) hy) hyV

/-- Bounded holes of a closed set inside a registered simply connected domain
may be filled, including their closures. -/
theorem closure_bounded_complement_component_subset
    {U K : Set OMA.S_mo_510489.Plane} (hK : IsClosed K) (hKU : K ⊆ U)
    (hU : IsOpen U) (hsc : OMA.S_mo_510489.IsSimplyConnected U)
    (x : OMA.S_mo_510489.Plane) (hx : Bornology.IsBounded (connectedComponentIn Kᶜ x)) :
    closure (connectedComponentIn Kᶜ x) ⊆ U := by
  apply closure_subset_of_bounded_region_frontier_subset hx hU hsc
  have hfront := frontier_connectedComponentIn_subset_compl hK.isOpen_compl x
  simpa only [compl_compl] using hfront.trans (show (Kᶜ)ᶜ ⊆ U by simpa using hKU)

end

end Mo510489
end BundlePart020


/- Source module: Mo510489.OuterEnclosure -/
section BundlePart021




/-!
# Bounded enclosures with connected exterior

The exterior component is selected by four overlapping half-planes, so its
complement is bounded independently of any Jordan boundary construction.
-/

namespace Mo510489

open Set Metric
open OMA.S_mo_510489 hiding IsSimplyConnected

private def outsideBox (R : ℝ) : Set ℂ :=
  (({z | R < z.re} ∪ {z | R < z.im}) ∪ {z | z.re < -R}) ∪ {z | z.im < -R}

private theorem outsideBox_pathConnected (R : ℝ) : IsPathConnected (outsideBox R) := by
  have hr : IsPathConnected {z : ℂ | R < z.re} :=
    (convex_halfSpace_re_gt R).isPathConnected ⟨⟨R + 1, 0⟩, by change R < R + 1; linarith⟩
  have hu : IsPathConnected {z : ℂ | R < z.im} :=
    (convex_halfSpace_im_gt R).isPathConnected ⟨⟨0, R + 1⟩, by change R < R + 1; linarith⟩
  have hl : IsPathConnected {z : ℂ | z.re < -R} :=
    (convex_halfSpace_re_lt (-R)).isPathConnected ⟨⟨-R - 1, 0⟩, by change -R - 1 < -R; linarith⟩
  have hd : IsPathConnected {z : ℂ | z.im < -R} :=
    (convex_halfSpace_im_lt (-R)).isPathConnected ⟨⟨0, -R - 1⟩, by change -R - 1 < -R; linarith⟩
  have h₁ : R < R + 1 := by linarith
  have h₂ : -R - 1 < -R := by linarith
  exact (((hr.union hu ⟨⟨R + 1, R + 1⟩, h₁, h₁⟩).union hl
    ⟨⟨-R - 1, R + 1⟩, Or.inr h₁, h₂⟩).union hd
    ⟨⟨R + 1, -R - 1⟩, Or.inl (Or.inl h₁), h₂⟩)

private theorem outsideBox_disjoint_closedBall (R : ℝ) :
    Disjoint (outsideBox R) (closedBall (0 : ℂ) R) := by
  apply Set.disjoint_left.mpr
  intro z hz hball
  have hn : ‖z‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hball
  have hre := abs_le.mp ((Complex.abs_re_le_norm z).trans hn)
  have him := abs_le.mp ((Complex.abs_im_le_norm z).trans hn)
  rcases hz with ((hz | hz) | hz) | hz
  · exact (not_lt_of_ge hre.2) hz
  · exact (not_lt_of_ge him.2) hz
  · exact (not_lt_of_ge hre.1) hz
  · exact (not_lt_of_ge him.1) hz

private theorem outsideBox_compl_isBounded (R : ℝ) : Bornology.IsBounded (outsideBox R)ᶜ := by
  refine isBounded_iff_forall_norm_le.mpr ⟨2 * R, fun z hz => ?_⟩
  have hre : |z.re| ≤ R := abs_le.mpr
    ⟨le_of_not_gt (fun h => hz (Or.inl (Or.inr h))),
      le_of_not_gt (fun h => hz (Or.inl (Or.inl (Or.inl h))))⟩
  have him : |z.im| ≤ R := abs_le.mpr
    ⟨le_of_not_gt (fun h => hz (Or.inr h)),
      le_of_not_gt (fun h => hz (Or.inl (Or.inl (Or.inr h))))⟩
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith)

/-- The enclosure can be specified by the component of a point in the exterior. -/
theorem exists_component_enclosure_with_connected_exterior {K : Set Plane} (hK : IsCompact K) :
    ∃ V : Set Plane, IsOpen V ∧ Bornology.IsBounded V ∧ interior K ⊆ V ∧
      frontier V ⊆ K ∧ IsConnected Vᶜ ∧
      ∃ x ∈ Kᶜ, V = (closure (connectedComponentIn Kᶜ x))ᶜ := by
  let i := Complex.orthonormalBasisOneI.repr.symm
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  let O : Set Plane := i ⁻¹' outsideBox R
  have hO : IsPathConnected O :=
    (i.toHomeomorph.isPathConnected_preimage).mpr (outsideBox_pathConnected R)
  have hOK : O ⊆ Kᶜ := by
    intro z hz hzK
    have hzB : i z ∈ closedBall (0 : ℂ) R := by simpa [mem_closedBall] using hR z hzK
    exact (Set.disjoint_left.mp (outsideBox_disjoint_closedBall R) hz) hzB
  obtain ⟨x, hx⟩ := hO.nonempty
  let E := connectedComponentIn Kᶜ x
  have hOE : O ⊆ E := hO.isConnected.isPreconnected.subset_connectedComponentIn hx hOK
  have hEK : E ⊆ Kᶜ := connectedComponentIn_subset _ _
  have hEopen : IsOpen E := hK.isClosed.isOpen_compl.connectedComponentIn
  let V := (closure E)ᶜ
  have hVbound : Bornology.IsBounded V := by
    have hsub : V ⊆ i.symm '' (outsideBox R)ᶜ := by
      intro z hz
      exact ⟨i z, fun ho => hz (subset_closure (hOE ho)), i.symm_apply_apply z⟩
    exact (i.symm.isometry.lipschitz.isBounded_image (outsideBox_compl_isBounded R)).subset hsub
  refine ⟨V, isClosed_closure.isOpen_compl, hVbound, ?_, ?_, ?_, x, hOK hx, rfl⟩
  · rw [interior_eq_compl_closure_compl]
    exact compl_subset_compl.mpr (closure_mono hEK)
  · have hfront : frontier E ⊆ K := by
      simpa only [compl_compl] using frontier_connectedComponentIn_subset_compl hK.isClosed.isOpen_compl x
    change frontier ((closure E)ᶜ) ⊆ K
    rw [frontier_compl]
    exact frontier_closure_subset.trans hfront
  · change IsConnected ((closure E)ᶜ)ᶜ
    rw [compl_compl]
    exact (isConnected_connectedComponentIn_iff.mpr (hOK hx)).closure

/-- A compact set admits a bounded open interior enclosure, with connected
exterior and frontier contained in the compact set. -/
theorem exists_open_enclosure_with_connected_exterior {K : Set Plane} (hK : IsCompact K) :
    ∃ V : Set Plane, IsOpen V ∧ Bornology.IsBounded V ∧ interior K ⊆ V ∧
      frontier V ⊆ K ∧ IsConnected Vᶜ := by
  obtain ⟨V, hVo, hVb, hInt, hfront, hconn, _⟩ :=
    exists_component_enclosure_with_connected_exterior hK
  exact ⟨V, hVo, hVb, hInt, hfront, hconn⟩

/-- Inside a simply connected domain every compact set fits into a relatively
compact open enclosure with connected exterior. Its frontier belongs to the
frontier of a finite path-connected square union inside the original domain. -/
theorem exists_relativelyCompact_open_enclosure_with_connected_exterior
    {U K : Set Plane} (hU : IsOpen U) (hsc : OMA.S_mo_510489.IsSimplyConnected U)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ V W : Set Plane, IsOpen V ∧ K ⊆ V ∧ IsCompact (closure V) ∧ closure V ⊆ U ∧
      IsConnected Vᶜ ∧ frontier V ⊆ frontier W ∧ FiniteSquareUnion W ∧
      IsPathConnected W ∧ IsCompact (closure W) ∧ closure W ⊆ U := by
  obtain ⟨W, hW, hWpath, hWo, hKW, hWc, hWU⟩ :=
    exists_pathConnected_square_neighborhood hU
      (simplyConnected_of_registered hsc).isPathConnected hK hKU
  obtain ⟨V, hVo, hVb, hWV, hfront, hconn⟩ := exists_open_enclosure_with_connected_exterior hWc
  have hKV : K ⊆ V := hKW.trans ((interior_maximal subset_closure hWo).trans hWV)
  have hfrontW : frontier V ⊆ frontier W := by
    intro z hz
    refine ⟨hfront hz, fun hzi => ?_⟩
    exact (disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hVo) hz)
      (hWV (interior_mono subset_closure hzi))
  have hVc : IsCompact (closure V) := by
    obtain ⟨R, hR⟩ := hVb.closure.exists_norm_le
    refine (isCompact_closedBall (0 : Plane) R).of_isClosed_subset isClosed_closure ?_
    intro z hz
    simpa [mem_closedBall] using hR z hz
  exact ⟨V, W, hVo, hKV, hVc,
    closure_subset_of_bounded_region_frontier_subset hVb hU hsc (hfront.trans hWU),
    hconn, hfrontW, hW, hWpath, hWc, hWU⟩

/-- The bounded enclosure can be chosen with its frontier supported by
finitely many horizontal and vertical lines. -/
theorem exists_relativelyCompact_grid_frontier_enclosure
    {U K : Set Plane} (hU : IsOpen U) (hsc : OMA.S_mo_510489.IsSimplyConnected U)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (V : Set Plane) (s : Finset (Plane × ℝ)), IsOpen V ∧ K ⊆ V ∧
      IsCompact (closure V) ∧ closure V ⊆ U ∧ IsConnected Vᶜ ∧
      ∀ z ∈ frontier V, ∃ q ∈ s, ∃ i : Fin 2, z i ∈ squareEdgeCoordinates q.1 q.2 i := by
  obtain ⟨V, W, hVo, hKV, hVc, hVU, hconn, hfront, ⟨s, _, hs⟩, _⟩ :=
    exists_relativelyCompact_open_enclosure_with_connected_exterior hU hsc hK hKU
  refine ⟨V, s, hVo, hKV, hVc, hVU, hconn, fun z hz => ?_⟩
  have hz' := hfront hz
  rw [hs] at hz'
  exact frontier_finite_square_union_on_supporting_lines s Prod.fst Prod.snd hz'

end Mo510489
end BundlePart021
section BundlePart022






/-!
# Finite line segments in a grid frontier

An invariant closed boundary contains an entire open grid edge as soon
as it contains a point of that edge. Closedness then includes its endpoints.
-/

namespace Mo510489

open Set Metric
open OMA.S_mo_510489 hiding IsSimplyConnected

noncomputable section

private theorem exists_grid_gap (L : Finset ℝ) {t : ℝ} (ht : t ∉ L)
    (hlo : ∃ l ∈ L, l ≤ t) (hhi : ∃ r ∈ L, t ≤ r) :
    ∃ l ∈ L, ∃ r ∈ L, t ∈ Ioo l r ∧ ∀ x ∈ L, x ∉ Ioo l r := by
  classical
  let B := L.filter (fun x => x < t)
  let A := L.filter (fun x => t < x)
  obtain ⟨x, hx, hxt⟩ := hlo
  obtain ⟨y, hy, hty⟩ := hhi
  have hB : B.Nonempty := ⟨x, Finset.mem_filter.mpr
    ⟨hx, lt_of_le_of_ne hxt (fun h => ht (h ▸ hx))⟩⟩
  have hA : A.Nonempty := ⟨y, Finset.mem_filter.mpr
    ⟨hy, lt_of_le_of_ne hty (fun h => ht (h.symm ▸ hy))⟩⟩
  let l := B.max' hB
  let r := A.min' hA
  obtain ⟨hl, hlt⟩ := Finset.mem_filter.mp (B.max'_mem hB)
  obtain ⟨hr, htr⟩ := Finset.mem_filter.mp (A.min'_mem hA)
  refine ⟨l, hl, r, hr, ⟨hlt, htr⟩, fun z hz hzr => ?_⟩
  rcases lt_trichotomy z t with h | rfl | h
  · exact (not_lt_of_ge (B.le_max' z (Finset.mem_filter.mpr ⟨hz, h⟩))) hzr.1
  · exact ht hz
  · exact (not_lt_of_ge (A.min'_le z (Finset.mem_filter.mpr ⟨hz, h⟩))) hzr.2

/-- Move a point along one coordinate axis. -/
def replaceCoordinate (p : Plane) (i : Fin 2) (t : ℝ) : Plane :=
  WithLp.toLp 2 (Function.update (WithLp.ofLp p) i t)

@[simp] theorem replaceCoordinate_same (p : Plane) (i : Fin 2) (t : ℝ) :
    replaceCoordinate p i t i = t := by simp [replaceCoordinate]

@[simp] theorem replaceCoordinate_ne (p : Plane) (i j : Fin 2) (t : ℝ) (h : j ≠ i) :
    replaceCoordinate p i t j = p j := by simp [replaceCoordinate, h]

private theorem lineMap_coordinate (a b : Plane) (t : ℝ) (i : Fin 2) :
    AffineMap.lineMap (k := ℝ) a b t i = (1 - t) * a i + t * b i := by
  simp [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

theorem mem_segment_of_coordinate_between {p : Plane} {i : Fin 2} {l r : ℝ}
    (h : l < r) (hp : p i ∈ Icc l r) :
    p ∈ segment ℝ (replaceCoordinate p i l) (replaceCoordinate p i r) := by
  rw [segment_eq_image_lineMap]
  have hr := sub_pos.mpr h
  refine ⟨(p i - l) / (r - l), ⟨div_nonneg (sub_nonneg.mpr hp.1) hr.le,
    (div_le_iff₀ hr).mpr (by simpa using sub_le_sub_right hp.2 l)⟩, ?_⟩
  ext j
  rw [lineMap_coordinate]
  by_cases hj : j = i
  · subst j
    rw [replaceCoordinate_same, replaceCoordinate_same]
    field_simp [hr.ne']
    ring
  · rw [replaceCoordinate_ne _ _ _ _ hj, replaceCoordinate_ne _ _ _ _ hj]
    ring

private theorem closed_gap_segment_subset {L : Fin 2 → Finset ℝ} {F : Set Plane}
    (hclosed : IsClosed F) (hinv : InvariantUnderGrid L F)
    {p : Plane} (hp : p ∈ F) {i : Fin 2} {l r : ℝ}
    (hpI : p i ∈ Ioo l r) (hgap : ∀ x ∈ L i, x ∉ Ioo l r) :
    segment ℝ (replaceCoordinate p i l) (replaceCoordinate p i r) ⊆ F := by
  rw [← closure_openSegment]
  apply closure_minimal _ hclosed
  rw [openSegment_eq_image_lineMap]
  rintro _ ⟨t, ht, rfl⟩
  apply hinv.move_inside_gap hp i _ hpI _ hgap
  · intro j hj
    rw [lineMap_coordinate, replaceCoordinate_ne _ _ _ _ hj, replaceCoordinate_ne _ _ _ _ hj]
    ring
  · rw [lineMap_coordinate, replaceCoordinate_same, replaceCoordinate_same]
    have hlr := sub_pos.mpr (hpI.1.trans hpI.2)
    exact ⟨by nlinarith only [mul_pos ht.1 hlr],
      by nlinarith only [mul_pos (sub_pos.mpr ht.2) hlr]⟩

/-- Points whose coordinates are both grid levels. -/
def gridVertices (L : Fin 2 → Finset ℝ) : Set Plane :=
  {p | ∀ i, p i ∈ L i}

private theorem gridVertices_finite (L : Fin 2 → Finset ℝ) : (gridVertices L).Finite := by
  let f (p : gridVertices L) (i : Fin 2) : ↥(L i) := ⟨p.val i, p.property i⟩
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    ext i
    exact congrArg Subtype.val (congrFun h i)
  have : Finite (gridVertices L) := Finite.of_injective f hf
  exact Set.toFinite _

/-- An oriented edge between consecutive levels, with both endpoints on the grid. -/
def IsGridEdge (L : Fin 2 → Finset ℝ) (a b : Plane) : Prop :=
  a ∈ gridVertices L ∧ b ∈ gridVertices L ∧
    ∃ i : Fin 2, a i < b i ∧ (∀ j, j ≠ i → a j = b j) ∧
      ∀ x ∈ L i, x ∉ Ioo (a i) (b i)

/-- A closed invariant subset supported by finitely many grid lines is a
finite union of elementary grid edges, provided its coordinates lie
between grid levels. Grid vertices may be listed as degenerate segments. -/
theorem exists_elementary_segments_of_grid_invariance {L : Fin 2 → Finset ℝ} {F : Set Plane}
    (hclosed : IsClosed F) (hinv : InvariantUnderGrid L F)
    (hsupport : ∀ p ∈ F, ∃ i, p i ∈ L i)
    (hbounds : ∀ p ∈ F, ∀ i, ∃ a ∈ L i, ∃ b ∈ L i, p i ∈ Icc a b) :
    ∃ s : Finset (Plane × Plane),
      (∀ z ∈ s, (z.1 = z.2 ∧ z.1 ∈ gridVertices L) ∨ IsGridEdge L z.1 z.2) ∧
      F = ⋃ z ∈ s, segment ℝ z.1 z.2 := by
  classical
  let good := {z : Plane × Plane | z.1 ∈ gridVertices L ∧ z.2 ∈ gridVertices L ∧
    (z.1 = z.2 ∨ IsGridEdge L z.1 z.2) ∧ segment ℝ z.1 z.2 ⊆ F}
  have hf : good.Finite := ((gridVertices_finite L).prod (gridVertices_finite L)).subset
    (fun _ hz => ⟨hz.1, hz.2.1⟩)
  let s := hf.toFinset
  have hs (z : Plane × Plane) : z ∈ s ↔ z ∈ good := hf.mem_toFinset
  refine ⟨s, fun z hz => ?_, ?_⟩
  · have hz' := (hs z).mp hz
    exact hz'.2.2.1.imp (fun h => ⟨h, hz'.1⟩) id
  apply subset_antisymm
  · intro p hp
    have hgoal (a b : Plane) (ha : a ∈ gridVertices L) (hb : b ∈ gridVertices L)
        (haxis : a = b ∨ IsGridEdge L a b) (hF : segment ℝ a b ⊆ F)
        (hpseg : p ∈ segment ℝ a b) : p ∈ ⋃ z ∈ s, segment ℝ z.1 z.2 :=
      mem_iUnion.mpr ⟨(a, b), mem_iUnion.mpr ⟨(hs _).mpr ⟨ha, hb, haxis, hF⟩, hpseg⟩⟩
    by_cases hvertex : p ∈ gridVertices L
    · exact hgoal p p hvertex hvertex (Or.inl rfl) (by simpa [segment_same] using hp)
        (left_mem_segment ℝ _ _)
    · change ¬ ∀ i, p i ∈ L i at hvertex
      obtain ⟨i, hi⟩ := not_forall.mp hvertex
      obtain ⟨j, hj⟩ := hsupport p hp
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      obtain ⟨a, ha, b, hb, hab⟩ := hbounds p hp i
      obtain ⟨l, hl, r, hr, hpI, hgap⟩ := exists_grid_gap (L i) hi ⟨a, ha, hab.1⟩ ⟨b, hb, hab.2⟩
      have hreplace (t : ℝ) (ht : t ∈ L i) : replaceCoordinate p i t ∈ gridVertices L := by
        intro k
        by_cases hk : k = i
        · subst k
          simpa using ht
        · have he : k = j := by
            fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
          subst k
          simpa [replaceCoordinate_ne _ _ _ _ hji] using hj
      have haxis : IsGridEdge L (replaceCoordinate p i l) (replaceCoordinate p i r) := by
        refine ⟨hreplace _ hl, hreplace _ hr, i, ?_, ?_, ?_⟩
        · simpa only [replaceCoordinate_same] using hpI.1.trans hpI.2
        · intro k hk
          simp [replaceCoordinate_ne _ _ _ _ hk]
        · simpa only [replaceCoordinate_same] using hgap
      exact hgoal _ _ (hreplace _ hl) (hreplace _ hr) (Or.inr haxis)
        (closed_gap_segment_subset hclosed hinv hp hpI hgap)
        (mem_segment_of_coordinate_between (hpI.1.trans hpI.2) (mem_Icc_of_Ioo hpI))
  · intro p hp
    obtain ⟨z, hz⟩ := mem_iUnion.mp hp
    obtain ⟨hzs, hzp⟩ := mem_iUnion.mp hz
    exact ((hs z).mp hzs).2.2.2 hzp

private theorem opposite_axis_ne (i : Fin 2) : 1 - i ≠ i := by
  fin_cases i <;> decide

theorem IsGridEdge.axis_aligned {L : Fin 2 → Finset ℝ} {a b : Plane} (h : IsGridEdge L a b) :
    ∃ i, a i = b i := by
  obtain ⟨_, _, i, _, he, _⟩ := h
  exact ⟨1 - i, he _ (opposite_axis_ne i)⟩

theorem segment_coordinate {a b q : Plane} {i : Fin 2}
    (hab : a i < b i) (he : ∀ j, j ≠ i → a j = b j) (hq : q ∈ segment ℝ a b) :
    q i ∈ Icc (a i) (b i) ∧ ∀ j, j ≠ i → q j = a j := by
  rw [segment_eq_image_lineMap] at hq
  obtain ⟨t, ht, rfl⟩ := hq
  constructor
  · rw [lineMap_coordinate]
    have hd := sub_pos.mpr hab
    exact ⟨by nlinarith only [mul_nonneg ht.1 hd.le],
      by nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) hd.le]⟩
  · intro j hj
    rw [lineMap_coordinate, ← he j hj]
    ring

private theorem openSegment_coordinate {a b q : Plane} {i : Fin 2} (hab : a i < b i)
    (hq : q ∈ openSegment ℝ a b) : q i ∈ Ioo (a i) (b i) := by
  rw [openSegment_eq_image_lineMap] at hq
  obtain ⟨t, ht, rfl⟩ := hq
  rw [lineMap_coordinate]
  have hd := sub_pos.mpr hab
  exact ⟨by nlinarith only [mul_pos ht.1 hd],
    by nlinarith only [mul_pos (sub_pos.mpr ht.2) hd]⟩

/-- If a point of the edge lies between a grid vertex and the next level in
one coordinate, the edge is incident to that vertex. -/
theorem IsGridEdge.endpoint_of_nearby_point {L : Fin 2 → Finset ℝ} {a b p q : Plane}
    (hab : IsGridEdge L a b) {i : Fin 2} (hp : p ∈ gridVertices L)
    (hq : q ∈ segment ℝ a b) (hqi : q i ∉ L i)
    (hsame : ∀ j, j ≠ i → q j = p j)
    (hnear : ∀ u ∈ L i, u ∈ uIcc (p i) (q i) → u = p i) :
    p = a ∨ p = b := by
  obtain ⟨ha, hb, j, hj, hjother, hgap⟩ := hab
  have hqj := segment_coordinate hj hjother hq
  have hji : j = i := by
    by_contra h
    exact hqi (hqj.2 i (Ne.symm h) ▸ ha i)
  subst j
  have hleft : a i < q i := lt_of_le_of_ne hqj.1.1 (fun h => hqi (h ▸ ha i))
  have hright : q i < b i := lt_of_le_of_ne hqj.1.2 (fun h => hqi (h.symm ▸ hb i))
  have hcoord : p i = a i ∨ p i = b i := by
    by_cases h : p i ≤ q i
    · have hpa : p i ≤ a i := le_of_not_gt
        (fun hlt => hgap _ (hp i) ⟨hlt, h.trans_lt hright⟩)
      exact Or.inl ((hnear _ (ha i) (by rw [uIcc_of_le h]; exact ⟨hpa, hleft.le⟩)).symm)
    · have h' := (lt_of_not_ge h).le
      have hbp : b i ≤ p i := le_of_not_gt
        (fun hlt => hgap _ (hp i) ⟨hleft.trans_le h', hlt⟩)
      exact Or.inr ((hnear _ (hb i) (by rw [uIcc_of_ge h']; exact ⟨hright.le, hbp⟩)).symm)
  rcases hcoord with hap | hbp
  · left
    ext k
    by_cases hk : k = i
    · exact hk.symm ▸ hap
    · exact (hsame k hk).symm.trans (hqj.2 k hk)
  · right
    ext k
    by_cases hk : k = i
    · exact hk.symm ▸ hbp
    · exact (hsame k hk).symm.trans ((hqj.2 k hk).trans (hjother k hk))

/-- An elementary grid edge's open interior is disjoint from every other
elementary edge, including that other edge's endpoints. -/
theorem IsGridEdge.disjoint_openSegment {L : Fin 2 → Finset ℝ} {a b c d : Plane}
    (hab : IsGridEdge L a b) (hcd : IsGridEdge L c d) (hne : (a, b) ≠ (c, d)) :
    Disjoint (openSegment ℝ a b) (segment ℝ c d) := by
  apply Set.disjoint_left.mpr
  intro q hq hq'
  obtain ⟨ha, hb, i, hi, hsame, hgap⟩ := hab
  obtain ⟨hc, hd, j, hj, hsame', hgap'⟩ := hcd
  have haqb := openSegment_coordinate hi hq
  have haq := (segment_coordinate hi hsame (openSegment_subset_segment ℝ a b hq)).2
  have hcqd := segment_coordinate hj hsame' hq'
  by_cases hij : i = j
  · subst j
    have hca : c i ≤ a i := by
      by_contra! h
      exact hgap _ (hc i) ⟨h, hcqd.1.1.trans_lt haqb.2⟩
    have hbd : b i ≤ d i := by
      by_contra! h
      exact hgap _ (hd i) ⟨haqb.1.trans_le hcqd.1.2, h⟩
    have hac : a i = c i := hca.antisymm' (le_of_not_gt (fun h =>
      hgap' _ (ha i) ⟨h, hi.trans_le hbd⟩))
    have hdb : b i = d i := hbd.antisymm (le_of_not_gt (fun h =>
      hgap' _ (hb i) ⟨hca.trans_lt hi, h⟩))
    have he₁ : a = c := by
      ext k
      by_cases hk : k = i
      · exact hk.symm ▸ hac
      · exact (haq k hk).symm.trans (hcqd.2 k hk)
    have he₂ : b = d := by
      ext k
      by_cases hk : k = i
      · exact hk.symm ▸ hdb
      · rw [← hsame k hk, ← hsame' k hk, he₁]
    exact hne (Prod.ext he₁ he₂)
  · exact hgap _ (hcqd.2 i hij ▸ hc i) haqb

/-- Distinct elementary edges intersect only at shared endpoints. -/
theorem IsGridEdge.inter_segment_subset_endpoints {L : Fin 2 → Finset ℝ} {a b c d : Plane}
    (hab : IsGridEdge L a b) (hcd : IsGridEdge L c d) (hne : (a, b) ≠ (c, d)) :
    segment ℝ a b ∩ segment ℝ c d ⊆ ({a, b} : Set Plane) ∩ {c, d} := by
  intro q hq
  have hend (x y z w : Plane) (hs : q ∈ segment ℝ x y)
      (hd : Disjoint (openSegment ℝ x y) (segment ℝ z w))
      (ht : q ∈ segment ℝ z w) : q ∈ ({x, y} : Set Plane) := by
    rw [← insert_endpoints_openSegment] at hs
    obtain h | h := mem_insert_iff.mp hs
    · exact Or.inl h
    · obtain h | h := mem_insert_iff.mp h
      · exact Or.inr h
      · exact False.elim (disjoint_left.mp hd h ht)
  exact ⟨hend a b c d hq.1 (hab.disjoint_openSegment hcd hne) hq.2,
    hend c d a b hq.2 (hcd.disjoint_openSegment hab hne.symm) hq.1⟩

private theorem closure_openSquare_coordinate_le {p c : Plane} {r : ℝ}
    (hp : p ∈ closure (openSquare c r)) (i : Fin 2) : p i ∈ Icc (c i - r) (c i + r) := by
  let S := (fun x : Plane => x i) ⁻¹' Icc (c i - r) (c i + r)
  have ho : IsClosed S := isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i)
  have hsub : openSquare c r ⊆ S := by
    intro z hz
    have hz' := hz i
    rw [Real.dist_eq, abs_lt] at hz'
    exact ⟨by linarith [hz'.1], by linarith [hz'.2]⟩
  exact closure_minimal hsub ho hp

/-- A compact subset of the original domain fits inside a bounded open
enclosure with connected exterior and a finite elementary grid frontier. -/
theorem exists_relativelyCompact_segment_frontier_enclosure
    {U K : Set Plane} (hU : IsOpen U) (hsc : OMA.S_mo_510489.IsSimplyConnected U)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (V : Set Plane) (L : Fin 2 → Finset ℝ) (edges : Finset (Plane × Plane)), IsOpen V ∧ K ⊆ V ∧
      IsCompact (closure V) ∧ closure V ⊆ U ∧ IsConnected Vᶜ ∧
      (∀ e ∈ edges, (e.1 = e.2 ∧ e.1 ∈ gridVertices L) ∨ IsGridEdge L e.1 e.2) ∧
      frontier V = (⋃ e ∈ edges, segment ℝ e.1 e.2) ∧
      ∃ squares : Finset (Plane × ℝ), (∀ c ∈ squares, 0 < c.2) ∧
        (∀ c ∈ squares, ∀ d ∈ squares, c ≠ d → ∀ i : Fin 2,
          Disjoint (squareEdgeCoordinates c.1 c.2 i) (squareEdgeCoordinates d.1 d.2 i)) ∧
        let W := ⋃ c ∈ squares, openSquare c.1 c.2
        K ⊆ W ∧ IsPathConnected W ∧ closure W ⊆ U ∧ frontier V ⊆ frontier W ∧
          ∃ a ∈ (closure W)ᶜ, V = (closure (connectedComponentIn (closure W)ᶜ a))ᶜ := by
  classical
  obtain ⟨s, hpos, hgen, hWpath, hKW, hWc, hWU⟩ :=
    exists_generalPosition_square_neighborhood hU
      (simplyConnected_of_registered hsc).isPathConnected hK hKU
  let W := ⋃ c ∈ s, openSquare c.1 c.2
  have hs : W = ⋃ c ∈ s, openSquare c.1 c.2 := rfl
  have hWo : IsOpen W := isOpen_iUnion fun c => isOpen_iUnion fun _ => isOpen_openSquare c.1 c.2
  obtain ⟨V, hVo, hVb, hWV, hfront, hconn, a, ha, heq⟩ :=
    exists_component_enclosure_with_connected_exterior hWc
  let L (i : Fin 2) := insert (a i) (s.biUnion fun q => {q.1 i - q.2, q.1 i + q.2})
  have hL (j : Plane × ℝ) (hj : j ∈ s) (i : Fin 2) :
      squareEdgeCoordinates j.1 j.2 i ⊆ L i := by
    intro t ht
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨j, hj, by simpa [squareEdgeCoordinates] using ht⟩)
  have hinvW : InvariantUnderGrid L W := by
    rw [hs]
    exact invariantUnderGrid_square_union s Prod.fst Prod.snd L hL
  have hinvE : InvariantUnderGrid L (connectedComponentIn (closure W)ᶜ a) :=
    (hinvW.closure.compl).connectedComponentIn ha (fun i => Finset.mem_insert_self _ _)
  have hinv : InvariantUnderGrid L (frontier V) := by
    rw [heq]
    exact (hinvE.closure.compl).frontier
  have hfrontW : frontier V ⊆ frontier W := by
    intro z hz
    refine ⟨hfront hz, fun hzi => ?_⟩
    exact (disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hVo) hz)
      (hWV (interior_mono subset_closure hzi))
  have hsupport (p : Plane) (hp : p ∈ frontier V) : ∃ i, p i ∈ L i := by
    have hp' := hfrontW hp
    rw [hs] at hp'
    obtain ⟨j, hj, i, hpj⟩ := frontier_finite_square_union_on_supporting_lines
      s Prod.fst Prod.snd hp'
    exact ⟨i, hL j hj i hpj⟩
  have hbound (p : Plane) (hp : p ∈ frontier V) (i : Fin 2) :
      ∃ l ∈ L i, ∃ r ∈ L i, p i ∈ Icc l r := by
    have hl := hfront hp
    rw [s.closure_biUnion] at hl
    obtain ⟨j, hj⟩ := mem_iUnion.mp hl
    obtain ⟨hjs, hpj⟩ := mem_iUnion.mp hj
    exact ⟨j.1 i - j.2, hL j hjs i (Or.inl rfl), j.1 i + j.2, hL j hjs i (Or.inr rfl),
      closure_openSquare_coordinate_le hpj i⟩
  obtain ⟨edges, haxis, hf⟩ :=
    exists_elementary_segments_of_grid_invariance isClosed_frontier hinv hsupport hbound
  have hVc : IsCompact (closure V) := by
    obtain ⟨R, hR⟩ := hVb.closure.exists_norm_le
    refine (isCompact_closedBall (0 : Plane) R).of_isClosed_subset isClosed_closure ?_
    intro z hz
    simpa [mem_closedBall] using hR z hz
  exact ⟨V, L, edges, hVo, hKW.trans ((interior_maximal subset_closure hWo).trans hWV),
    hVc, closure_subset_of_bounded_region_frontier_subset hVb hU hsc (hfront.trans hWU),
    hconn, haxis, hf, s, hpos, hgen, hKW, hWpath, hWU, hfrontW, a, ha, heq⟩

end

end Mo510489
end BundlePart022


/- Source module: Mo510489.FilledQuadrants -/
section BundlePart023



/-!
# Quadrants and the exterior component

Adjacent empty quadrants communicate through an open half-box. This allows
the quadrant labels of a square neighborhood to be transferred through filling.
-/

namespace Mo510489

open Set Metric
open OMA.S_mo_510489
open scoped Topology

/-- Reverse the sign in one coordinate. -/
def flip (d : Fin 2 → Bool) (i : Fin 2) : Fin 2 → Bool :=
  Function.update d i (!d i)

private def halfInterval (p : Plane) (δ : ℝ) (d : Fin 2 → Bool) (i j : Fin 2) : Set ℝ :=
  if j = i then Ioo (p j - δ) (p j + δ)
  else if d j then Ioo (p j) (p j + δ) else Ioo (p j - δ) (p j)

/-- Neighboring quadrants and the open ray between them. -/
def nearHalfBox (p : Plane) (δ : ℝ) (d : Fin 2 → Bool) (i : Fin 2) : Set Plane :=
  ⋂ j : Fin 2, (fun z : Plane => z j) ⁻¹' halfInterval p δ d i j

theorem mem_nearHalfBox_of_ray {p q : Plane} {δ : ℝ} {d : Fin 2 → Bool} {i : Fin 2}
    (hδ : 0 < δ) (hi : q i = p i)
    (hside : ∀ j, j ≠ i → if d j then q j ∈ Ioo (p j) (p j + δ)
      else q j ∈ Ioo (p j - δ) (p j)) : q ∈ nearHalfBox p δ d i := by
  apply mem_iInter.mpr
  intro j
  change q j ∈ halfInterval p δ d i j
  by_cases h : j = i
  · subst j
    rw [halfInterval, if_pos rfl, hi]
    exact ⟨by linarith, by linarith⟩
  · rw [halfInterval, if_neg h]
    have hj := hside j h
    cases hd : d j <;> simpa only [hd, Bool.false_eq_true, ↓reduceIte] using hj

private theorem isOpen_nearHalfBox (p : Plane) (δ : ℝ) (d : Fin 2 → Bool) (i : Fin 2) :
    IsOpen (nearHalfBox p δ d i) := by
  apply isOpen_iInter_of_finite
  intro j
  apply IsOpen.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) j)
  unfold halfInterval
  split
  · exact isOpen_Ioo
  · split <;> exact isOpen_Ioo

private theorem convex_nearHalfBox (p : Plane) (δ : ℝ) (d : Fin 2 → Bool) (i : Fin 2) :
    Convex ℝ (nearHalfBox p δ d i) := by
  apply convex_iInter
  intro j
  have h : Convex ℝ (halfInterval p δ d i j) := by
    unfold halfInterval
    split
    · exact convex_Ioo _ _
    · split <;> exact convex_Ioo _ _
  exact h.linear_preimage (EuclideanSpace.projₗ j)

private theorem openMap_coordinate (i : Fin 2) :
    IsOpenMap (fun z : Plane => z i) :=
  (isOpenMap_eval i).comp (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).isOpenMap

private theorem inNearQuadrant_subset_halfBox {p z : Plane} {δ : ℝ}
    {d : Fin 2 → Bool} (i : Fin 2) (hz : InNearQuadrant p z δ d) :
    z ∈ nearHalfBox p δ d i := by
  apply mem_iInter.mpr
  intro j
  change z j ∈ halfInterval p δ d i j
  by_cases hji : j = i
  · subst j
    rw [halfInterval, if_pos rfl]
    have hi := hz i
    cases h : d i <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at hi <;>
      exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  · rw [halfInterval, if_neg hji]
    exact (by cases h : d j <;> simpa [h, mem_Ioo] using hz j)

private theorem nearHalfBox_flip (p : Plane) (δ : ℝ) (d : Fin 2 → Bool) (i : Fin 2) :
    nearHalfBox p δ (flip d i) i = nearHalfBox p δ d i := by
  unfold nearHalfBox
  congr 1
  funext j
  by_cases hj : j = i
  · subst j
    simp [halfInterval]
  · simp [halfInterval, flip, hj]

private theorem nearHalfBox_cases {p z : Plane} {δ : ℝ} {d : Fin 2 → Bool} {i : Fin 2}
    (hz : z ∈ nearHalfBox p δ d i) (hne : z i ≠ p i) :
    InNearQuadrant p z δ d ∨ InNearQuadrant p z δ (flip d i) := by
  have hcoord (j : Fin 2) := mem_iInter.mp hz j
  have hcentral := hcoord i
  change z i ∈ halfInterval p δ d i i at hcentral
  rw [halfInterval, if_pos rfl] at hcentral
  have hother (j : Fin 2) (hj : j ≠ i) := hcoord j
  have hcase (f : Fin 2 → Bool) (hf : ∀ j, j ≠ i → f j = d j)
      (hs : if f i then p i < z i ∧ z i < p i + δ else p i - δ < z i ∧ z i < p i) :
      InNearQuadrant p z δ f := by
    intro j
    by_cases hj : j = i
    · subst j
      exact hs
    · have h := hother j hj
      change z j ∈ halfInterval p δ d i j at h
      rw [halfInterval, if_neg hj] at h
      rw [hf j hj]
      cases hd : d j <;> simpa [hd, mem_Ioo] using h
  rcases lt_or_gt_of_ne hne with hl | hr
  · cases hd : d i
    · exact Or.inl (hcase d (fun _ _ => rfl) (by simpa [hd] using And.intro hcentral.1 hl))
    · exact Or.inr (hcase (flip d i) (fun j hj => by simp [flip, hj])
        (by simpa [flip, hd] using And.intro hcentral.1 hl))
  · cases hd : d i
    · exact Or.inr (hcase (flip d i) (fun j hj => by simp [flip, hj])
        (by simpa [flip, hd] using And.intro hr hcentral.2))
    · exact Or.inl (hcase d (fun _ _ => rfl) (by simpa [hd] using And.intro hr hcentral.2))

private theorem nearHalfBox_subset_compl_closure {W : Set Plane}
    {p : Plane} {δ : ℝ} {d : Fin 2 → Bool} {i : Fin 2} (hW : IsOpen W)
    (h₁ : ∀ z, InNearQuadrant p z δ d → z ∉ W)
    (h₂ : ∀ z, InNearQuadrant p z δ (flip d i) → z ∉ W) :
    nearHalfBox p δ d i ⊆ (closure W)ᶜ := by
  have hO := isOpen_nearHalfBox p δ d i
  have hDense : Dense {z : Plane | z i ≠ p i} := (dense_compl_singleton (p i)).preimage
    (openMap_coordinate i)
  have hdis : Disjoint (nearHalfBox p δ d i) W := by
    apply Set.disjoint_left.mpr
    intro z hz hzW
    obtain ⟨u, ⟨hu, huW⟩, hne⟩ :=
      hDense.inter_open_nonempty _ (hO.inter hW) ⟨z, hz, hzW⟩
    rcases nearHalfBox_cases hu hne with h | h
    · exact h₁ u h huW
    · exact h₂ u h huW
  have hc : closure W ⊆ (nearHalfBox p δ d i)ᶜ :=
    closure_minimal hdis.symm.subset_compl_right hO.isClosed_compl
  exact fun z hz hcl => hc hcl hz

/-- The open half-box between two empty quadrants is in the same component
of the complement of the closed square neighborhood. -/
theorem adjacent_empty_quadrants_in_same_component {W : Set Plane}
    {p x : Plane} {δ : ℝ} {d : Fin 2 → Bool} (i : Fin 2)
    (hW : IsOpen W) (hx : InNearQuadrant p x δ d)
    (h₁ : ∀ z, InNearQuadrant p z δ d → z ∉ W)
    (h₂ : ∀ z, InNearQuadrant p z δ (Function.update d i (!d i)) → z ∉ W) :
    nearHalfBox p δ d i ⊆ connectedComponentIn (closure W)ᶜ x :=
  (convex_nearHalfBox p δ d i).isPreconnected.subset_connectedComponentIn
    (inNearQuadrant_subset_halfBox i hx) (nearHalfBox_subset_compl_closure hW h₁ h₂)

private theorem nearQuadrant_nonempty (p : Plane) {δ : ℝ} (hδ : 0 < δ)
    (d : Fin 2 → Bool) : ∃ z, InNearQuadrant p z δ d := by
  refine ⟨WithLp.toLp 2 (fun i => if d i then p i + δ / 2 else p i - δ / 2), ?_⟩
  intro i
  change (if d i then p i < (if d i then p i + δ / 2 else p i - δ / 2) ∧
    (if d i then p i + δ / 2 else p i - δ / 2) < p i + δ
    else p i - δ < (if d i then p i + δ / 2 else p i - δ / 2) ∧
    (if d i then p i + δ / 2 else p i - δ / 2) < p i)
  cases d i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> constructor <;> linarith

private theorem bool_not_eq_of_ne {a b : Bool} (h : a ≠ b) : (!a) = b := by
  cases a <;> cases b <;> simp_all

private theorem empty_near_quadrants_share_component {ι : Type*} {s : Finset ι}
    {p x y : Plane} {c : ι → Plane} {r : ι → ℝ} {δ : ℝ} {W : Set Plane}
    (hW : IsOpen W) (hδ : 0 < δ) (hr : ∀ j ∈ s, 0 < r j)
    (hgen : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ∀ i : Fin 2,
      Disjoint (squareEdgeCoordinates (c j) (r j) i) (squareEdgeCoordinates (c k) (r k) i))
    (hdesc : ∀ d z, InNearQuadrant p z δ d →
      (z ∈ W ↔ SquareUnionAdmitsQuadrant s p c r d))
    {d e : Fin 2 → Bool} (hx : InNearQuadrant p x δ d) (hy : InNearQuadrant p y δ e)
    (hd : ¬ SquareUnionAdmitsQuadrant s p c r d) (he : ¬ SquareUnionAdmitsQuadrant s p c r e) :
    y ∈ connectedComponentIn (closure W)ᶜ x := by
  have hmiss {f} (hf : ¬ SquareUnionAdmitsQuadrant s p c r f) :
      ∀ z, InNearQuadrant p z δ f → z ∉ W := fun z hz hw => hf ((hdesc f z hz).mp hw)
  have adjacent {f : Fin 2 → Bool} (i : Fin 2) {u v : Plane}
      (hu : InNearQuadrant p u δ f) (hv : InNearQuadrant p v δ (flip f i))
      (hf : ¬ SquareUnionAdmitsQuadrant s p c r f)
      (hg : ¬ SquareUnionAdmitsQuadrant s p c r (flip f i)) :
      v ∈ connectedComponentIn (closure W)ᶜ u := by
    apply adjacent_empty_quadrants_in_same_component i hW hu (hmiss hf) (hmiss hg)
    rw [← nearHalfBox_flip p δ f i]
    exact inNearQuadrant_subset_halfBox i hv
  by_cases h₀ : d 0 = e 0
  · by_cases h₁ : d 1 = e 1
    · have hde : d = e := by funext j; fin_cases j; exacts [h₀, h₁]
      subst e
      exact nearQuadrant_subset_component_of_unoccupied hx (hmiss hd) hy
    · have hef : flip d 1 = e := by
        funext j
        fin_cases j
        · simpa [flip] using h₀
        · simpa [flip] using bool_not_eq_of_ne h₁
      subst e
      exact adjacent 1 hx hy hd he
  · by_cases h₁ : d 1 = e 1
    · have hef : flip d 0 = e := by
        funext j
        fin_cases j
        · simpa [flip] using bool_not_eq_of_ne h₀
        · simpa [flip] using h₁
      subst e
      exact adjacent 0 hx hy hd he
    · have hleft : flip (flip d 0) 1 = e := by
        funext j
        fin_cases j
        · simpa [flip] using bool_not_eq_of_ne h₀
        · simpa [flip] using bool_not_eq_of_ne h₁
      have hright : flip (flip d 1) 0 = e := by
        funext j
        fin_cases j
        · simpa [flip] using bool_not_eq_of_ne h₀
        · simpa [flip] using bool_not_eq_of_ne h₁
      have hback : flip (flip d 0) 0 = d := by
        funext j
        fin_cases j <;> simp [flip]
      have bridge (i j : Fin 2) (hij : flip (flip d i) j = e)
          (hf : ¬ SquareUnionAdmitsQuadrant s p c r (flip d i)) :
          y ∈ connectedComponentIn (closure W)ᶜ x := by
        obtain ⟨z, hz⟩ := nearQuadrant_nonempty p hδ (flip d i)
        have hxz := adjacent i hx hz hd hf
        rw [connectedComponentIn_eq hxz]
        exact adjacent j hz (hij ▸ hy) hf (hij ▸ he)
      by_cases hf : SquareUnionAdmitsQuadrant s p c r (flip d 0)
      · apply bridge 1 0 hright
        intro hg
        apply no_opposite_blocked_quadrants hr hgen 0
          (show flip d 0 0 ≠ flip d 1 0 by simp [flip]) hf hg
        · change ¬ SquareUnionAdmitsQuadrant s p c r (flip (flip d 0) 0)
          rwa [hback]
        · change ¬ SquareUnionAdmitsQuadrant s p c r (flip (flip d 1) 0)
          rwa [hright]
      · exact bridge 0 1 hleft hf

private theorem exists_near_quadrant_in_open {E : Set Plane} {p : Plane} {δ : ℝ}
    (hδ : 0 < δ) (hE : IsOpen E) (hpE : p ∈ closure E) :
    ∃ d z, InNearQuadrant p z δ d ∧ z ∈ E := by
  have hδball : (ball p δ ∩ E).Nonempty := mem_closure_iff_nhds.mp hpE _ (ball_mem_nhds p hδ)
  have hDense (i : Fin 2) : Dense {z : Plane | z i ≠ p i} :=
    (dense_compl_singleton (p i)).preimage (openMap_coordinate i)
  have hopen (i : Fin 2) : IsOpen {z : Plane | z i ≠ p i} :=
    isClosed_singleton.isOpen_compl.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i)
  obtain ⟨z, ⟨hzball, hzE⟩, hz₀, hz₁⟩ := ((hDense 0).inter_of_isOpen_right (hDense 1)
    (hopen 1)).inter_open_nonempty _ (isOpen_ball.inter hE) hδball
  refine ⟨fun i => decide (p i < z i), z, ?_, hzE⟩
  intro i
  have hne : z i ≠ p i := by fin_cases i; exacts [hz₀, hz₁]
  have hi : dist (z i) (p i) < δ :=
    (PiLp.dist_apply_le z p i).trans_lt (mem_ball.mp hzball)
  rw [Real.dist_eq, abs_lt] at hi
  rcases lt_or_gt_of_ne hne with h | h
  · simp only [decide_eq_false (not_lt_of_ge h.le), Bool.false_eq_true, ↓reduceIte]
    exact ⟨by linarith [hi.1], h⟩
  · simp only [decide_eq_true h, ↓reduceIte]
    exact ⟨h, by linarith [hi.2]⟩

/-- At a boundary point after filling, every empty quadrant is in the exterior
component and every occupied quadrant is in the filled open set. -/
theorem filled_frontier_quadrants {ι : Type*} {s : Finset ι}
    {p a : Plane} {c : ι → Plane} {r : ι → ℝ} {δ : ℝ} {W : Set Plane}
    (hW : IsOpen W) (hδ : 0 < δ) (hr : ∀ j ∈ s, 0 < r j)
    (hgen : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ∀ i : Fin 2,
      Disjoint (squareEdgeCoordinates (c j) (r j) i) (squareEdgeCoordinates (c k) (r k) i))
    (hdesc : ∀ d z, InNearQuadrant p z δ d →
      (z ∈ W ↔ SquareUnionAdmitsQuadrant s p c r d))
    (hp : p ∈ frontier (closure (connectedComponentIn (closure W)ᶜ a))ᶜ)
    {d : Fin 2 → Bool} {z : Plane} (hz : InNearQuadrant p z δ d) :
    (z ∈ (closure (connectedComponentIn (closure W)ᶜ a))ᶜ ↔
      SquareUnionAdmitsQuadrant s p c r d) ∧
    (z ∈ connectedComponentIn (closure W)ᶜ a ↔
      ¬ SquareUnionAdmitsQuadrant s p c r d) := by
  let E := connectedComponentIn (closure W)ᶜ a
  have he : E ⊆ (closure W)ᶜ := connectedComponentIn_subset _ _
  have heW : E ⊆ Wᶜ := he.trans (compl_subset_compl.mpr subset_closure)
  have hcl : closure E ⊆ Wᶜ := closure_minimal heW hW.isClosed_compl
  have hE : z ∈ E ↔ ¬ SquareUnionAdmitsQuadrant s p c r d := by
    refine ⟨fun h hd => heW h ((hdesc d z hz).mpr hd), fun hd => ?_⟩
    have hpE : p ∈ closure E := by
      change p ∈ frontier (closure E)ᶜ at hp
      rw [frontier_compl] at hp
      simpa only [closure_closure] using frontier_subset_closure hp
    obtain ⟨f, u, hu, huE⟩ := exists_near_quadrant_in_open hδ
      isClosed_closure.isOpen_compl.connectedComponentIn hpE
    have hf : ¬ SquareUnionAdmitsQuadrant s p c r f :=
      fun h => heW huE ((hdesc f u hu).mpr h)
    change z ∈ connectedComponentIn (closure W)ᶜ a
    rw [connectedComponentIn_eq huE]
    exact empty_near_quadrants_share_component hW hδ hr hgen hdesc hu hz hf hd
  refine ⟨⟨?_, fun hd hc => hcl hc ((hdesc d z hz).mpr hd)⟩, hE⟩
  exact fun hin => not_not.mp (fun hd => hin (subset_closure (hE.mpr hd)))

private theorem ray_mem_closure_quadrant {p q : Plane} {δ : ℝ} {d : Fin 2 → Bool}
    {i : Fin 2} (hδ : 0 < δ) (hq : q ∈ nearHalfBox p δ d i) (hqi : q i = p i) :
    q ∈ closure {z | InNearQuadrant p z δ d} := by
  obtain ⟨x, hx⟩ := nearQuadrant_nonempty p hδ d
  apply closure_mono (t := {z | InNearQuadrant p z δ d})
    (s := openSegment ℝ q x) _ (segment_subset_closure_openSegment (left_mem_segment ℝ q x))
  rw [openSegment_eq_image_lineMap]
  rintro z ⟨t, ht, rfl⟩
  intro j
  have hxj := hx j
  have hseg : (AffineMap.lineMap q x t) j = (1 - t) * q j + t * x j := by
    rw [AffineMap.lineMap_apply_module]
    rfl
  by_cases hji : j = i
  · subst j
    rw [hseg, hqi]
    cases hd : d i <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hxj ⊢ <;>
      constructor <;> nlinarith only [ht.1, ht.2, hδ, hxj.1, hxj.2,
        mul_pos ht.1 (sub_pos.mpr hxj.1), mul_pos ht.1 (sub_pos.mpr hxj.2),
        mul_pos (sub_pos.mpr ht.2) hδ]
  · have hqj := mem_iInter.mp hq j
    change q j ∈ halfInterval p δ d i j at hqj
    rw [halfInterval, if_neg hji] at hqj
    rw [hseg]
    cases hd : d j <;> simp only [hd, Bool.false_eq_true, ↓reduceIte, mem_Ioo] at hxj hqj ⊢ <;>
      constructor <;> nlinarith only [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr hqj.1),
        mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr hqj.2),
        mul_pos ht.1 (sub_pos.mpr hxj.1), mul_pos ht.1 (sub_pos.mpr hxj.2)]

/-- A point on an open coordinate ray is on the filled frontier precisely
when the quadrants next to it have different occupancy. -/
theorem filled_frontier_ray_iff {ι : Type*} {s : Finset ι}
    {p q a : Plane} {c : ι → Plane} {r : ι → ℝ} {δ : ℝ} {W : Set Plane}
    (hW : IsOpen W) (hδ : 0 < δ) (hr : ∀ j ∈ s, 0 < r j)
    (hgen : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ∀ i : Fin 2,
      Disjoint (squareEdgeCoordinates (c j) (r j) i) (squareEdgeCoordinates (c k) (r k) i))
    (hdesc : ∀ d z, InNearQuadrant p z δ d →
      (z ∈ W ↔ SquareUnionAdmitsQuadrant s p c r d))
    (hp : p ∈ frontier (closure (connectedComponentIn (closure W)ᶜ a))ᶜ)
    {d : Fin 2 → Bool} {i : Fin 2} (hq : q ∈ nearHalfBox p δ d i) (hqi : q i = p i) :
    q ∈ frontier (closure (connectedComponentIn (closure W)ᶜ a))ᶜ ↔
      ¬ (SquareUnionAdmitsQuadrant s p c r d ↔ SquareUnionAdmitsQuadrant s p c r (flip d i)) := by
  let E := connectedComponentIn (closure W)ᶜ a
  let V : Set Plane := (closure E)ᶜ
  have hE : IsOpen E := isClosed_closure.isOpen_compl.connectedComponentIn
  have hV : IsOpen V := isClosed_closure.isOpen_compl
  have hside {f : Fin 2 → Bool} {z : Plane} (hz : InNearQuadrant p z δ f) :=
    filled_frontier_quadrants hW hδ hr hgen hdesc hp hz
  have hq₁ := ray_mem_closure_quadrant hδ hq hqi
  have hq₂ : q ∈ closure {z | InNearQuadrant p z δ (flip d i)} :=
    ray_mem_closure_quadrant hδ ((nearHalfBox_flip p δ d i).symm ▸ hq) hqi
  change q ∈ frontier V ↔ _
  rw [frontier_eq_closure_inter_closure]
  have occupies {f : Fin 2 → Bool} (hf : SquareUnionAdmitsQuadrant s p c r f) :
      {z | InNearQuadrant p z δ f} ⊆ V := fun _ hz => (hside hz).1.mpr hf
  have empty {f : Fin 2 → Bool} (hf : ¬ SquareUnionAdmitsQuadrant s p c r f) :
      {z | InNearQuadrant p z δ f} ⊆ E := fun _ hz => (hside hz).2.mpr hf
  constructor
  · intro hf hab
    by_cases hd : SquareUnionAdmitsQuadrant s p c r d
    · have hn : q ∈ V := nearHalfBox_subset_compl_closure hE
        (fun z hz he => occupies hd hz (subset_closure he))
        (fun z hz he => occupies (hab.mp hd) hz (subset_closure he)) hq
      exact (closure_minimal (Subset.rfl : Vᶜ ⊆ Vᶜ) hV.isClosed_compl hf.2) hn
    · have he := empty (mt hab.mpr hd)
      have hn : q ∈ (closure V)ᶜ := nearHalfBox_subset_compl_closure hV
        (fun z hz hv => hv (subset_closure (empty hd hz)))
        (fun z hz hv => hv (subset_closure (he hz))) hq
      exact hn hf.1
  · intro hne
    have hEV : E ⊆ Vᶜ := fun _ he hv => hv (subset_closure he)
    by_cases hd : SquareUnionAdmitsQuadrant s p c r d
    · have hf : ¬ SquareUnionAdmitsQuadrant s p c r (flip d i) :=
        fun hf => hne ⟨fun _ => hf, fun _ => hd⟩
      exact ⟨closure_mono (occupies hd) hq₁, closure_mono ((empty hf).trans hEV) hq₂⟩
    · have hf : SquareUnionAdmitsQuadrant s p c r (flip d i) :=
        not_not.mp fun hf => hne ⟨fun h => (hd h).elim, fun h => (hf h).elim⟩
      exact ⟨closure_mono (occupies hf) hq₂, closure_mono ((empty hd).trans hEV) hq₁⟩

private theorem all_labels_eq_of_no_transition (a b c d : Bool) :
    quadrantTransitionCount a b c d = 0 → a = b ∧ a = c ∧ a = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- The occupancy labels at a filled boundary point have exactly two
transitions. Together with the ray criterion, these are the two boundary rays. -/
theorem filled_frontier_transition_count {ι : Type*} {s : Finset ι}
    {p a : Plane} {c : ι → Plane} {r : ι → ℝ} {δ : ℝ} {W : Set Plane}
    (hW : IsOpen W) (hδ : 0 < δ) (hr : ∀ j ∈ s, 0 < r j)
    (hgen : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ∀ i : Fin 2,
      Disjoint (squareEdgeCoordinates (c j) (r j) i) (squareEdgeCoordinates (c k) (r k) i))
    (hdesc : ∀ d z, InNearQuadrant p z δ d →
      (z ∈ W ↔ SquareUnionAdmitsQuadrant s p c r d))
    (hp : p ∈ frontier (closure (connectedComponentIn (closure W)ᶜ a))ᶜ)
    (b₀ b₁ b₂ b₃ : Bool)
    (h₀ : b₀ = true ↔ SquareUnionAdmitsQuadrant s p c r (quadrantSigns false false))
    (h₁ : b₁ = true ↔ SquareUnionAdmitsQuadrant s p c r (quadrantSigns true false))
    (h₂ : b₂ = true ↔ SquareUnionAdmitsQuadrant s p c r (quadrantSigns true true))
    (h₃ : b₃ = true ↔ SquareUnionAdmitsQuadrant s p c r (quadrantSigns false true)) :
    quadrantTransitionCount b₀ b₁ b₂ b₃ = 2 := by
  let E := connectedComponentIn (closure W)ᶜ a
  let V : Set Plane := (closure E)ᶜ
  have hpE : p ∈ closure E := by
    have h := hp
    change p ∈ frontier (closure E)ᶜ at h
    rw [frontier_compl] at h
    simpa only [closure_closure] using frontier_subset_closure h
  obtain ⟨d, x, hx, hxV⟩ := exists_near_quadrant_in_open hδ
    (show IsOpen V from isClosed_closure.isOpen_compl) (frontier_subset_closure hp)
  obtain ⟨e, y, hy, hyE⟩ := exists_near_quadrant_in_open hδ
    (show IsOpen E from isClosed_closure.isOpen_compl.connectedComponentIn) hpE
  have hd := (filled_frontier_quadrants hW hδ hr hgen hdesc hp hx).1.mp hxV
  have he := (filled_frontier_quadrants hW hδ hr hgen hdesc hp hy).2.mp hyE
  rcases quadrant_transition_count_eq_zero_or_two hr hgen b₀ b₁ b₂ b₃ h₀ h₁ h₂ h₃ with hz | ht
  · exfalso
    have hab := all_labels_eq_of_no_transition b₀ b₁ b₂ b₃ hz
    have hflag (f : Fin 2 → Bool) : b₀ = true ↔ SquareUnionAdmitsQuadrant s p c r f := by
      have hf : quadrantSigns (f 0) (f 1) = f := by
        funext j
        fin_cases j <;> rfl
      rw [← hf]
      cases hfirst : f 0 <;> cases hlast : f 1
      · exact h₀
      · exact hab.2.2 ▸ h₃
      · exact hab.1 ▸ h₁
      · exact hab.2.1 ▸ h₂
    exact he ((hflag e).mp ((hflag d).mpr hd))
  · exact ht

/-- Filling a path-connected square union keeps its interior connected.
The complement of the resulting closed enclosure is the original open
exterior component. -/
theorem connected_filled_square_union {ι : Type*} (s : Finset ι)
    (c : ι → Plane) (r : ι → ℝ) (a : Plane) (hr : ∀ j ∈ s, 0 < r j)
    (hgen : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ∀ i : Fin 2,
      Disjoint (squareEdgeCoordinates (c j) (r j) i) (squareEdgeCoordinates (c k) (r k) i))
    (hW : IsConnected (⋃ j ∈ s, openSquare (c j) (r j)))
    (ha : a ∈ (closure (⋃ j ∈ s, openSquare (c j) (r j)))ᶜ) :
    let W := ⋃ j ∈ s, openSquare (c j) (r j)
    let E := connectedComponentIn (closure W)ᶜ a
    let V := (closure E)ᶜ
    IsConnected V ∧ (closure V)ᶜ = E := by
  let W := ⋃ j ∈ s, openSquare (c j) (r j)
  let E := connectedComponentIn (closure W)ᶜ a
  let V := (closure E)ᶜ
  change IsConnected V ∧ (closure V)ᶜ = E
  have ho : IsOpen W := isOpen_iUnion fun j => isOpen_iUnion fun _ => isOpen_openSquare (c j) (r j)
  have hE : IsOpen E := isClosed_closure.isOpen_compl.connectedComponentIn
  have hV : IsOpen V := isClosed_closure.isOpen_compl
  have haE : a ∈ E := mem_connectedComponentIn ha
  have hWV : W ⊆ V := by
    have hsub : E ⊆ Wᶜ := (connectedComponentIn_subset _ _).trans
      (compl_subset_compl.mpr subset_closure)
    exact fun _ hz he => closure_minimal hsub ho.isClosed_compl he hz
  obtain ⟨w, hw⟩ := hW.nonempty
  constructor
  · have hsub : V ⊆ connectedComponentIn V w := by
      intro z hz
      let C := connectedComponentIn V z
      have hzC : z ∈ C := mem_connectedComponentIn hz
      have haC : a ∉ C := fun h => connectedComponentIn_subset V z h (subset_closure haE)
      have hC : IsOpen C := hV.connectedComponentIn
      have hproper : C ≠ univ := fun h => haC (h ▸ mem_univ a)
      obtain ⟨p, hp⟩ := nonempty_frontier_iff.mpr ⟨⟨z, hzC⟩, hproper⟩
      have hpV : p ∈ frontier V :=
        ⟨closure_mono (connectedComponentIn_subset V z) (frontier_subset_closure hp),
          fun h => frontier_connectedComponentIn_subset_compl hV z hp (interior_subset h)⟩
      obtain ⟨δ, hδ, hdesc⟩ := exists_near_quadrant_description s p c r hr
      obtain ⟨d, x, hx, hxC⟩ := exists_near_quadrant_in_open hδ hC (frontier_subset_closure hp)
      have hxV : x ∈ V := connectedComponentIn_subset V z hxC
      have hxW : x ∈ W := (hdesc d x hx).mpr
        ((filled_frontier_quadrants ho hδ hr hgen hdesc hpV hx).1.mp hxV)
      have hxw := hW.isPreconnected.subset_connectedComponentIn hw hWV hxW
      rw [connectedComponentIn_eq hxw, ← connectedComponentIn_eq hxC]
      exact hzC
    rw [subset_antisymm hsub (connectedComponentIn_subset V w)]
    exact isConnected_connectedComponentIn_iff.mpr (hWV hw)
  · have hVE : V ⊆ Eᶜ := fun _ h he => h (subset_closure he)
    have hfrontE : frontier E ⊆ closure W := by
      simpa only [compl_compl] using
        frontier_connectedComponentIn_subset_compl isClosed_closure.isOpen_compl a
    refine subset_antisymm (fun z hz => ?_) (fun _ he hz => closure_minimal hVE hE.isClosed_compl hz he)
    have hze : z ∈ closure E := not_not.mp fun hn => hz (subset_closure hn)
    rw [closure_eq_self_union_frontier] at hze
    exact hze.resolve_right (fun h => hz (closure_mono hWV (hfrontE h)))

end Mo510489
end BundlePart023


/- Source module: Mo510489.FrontierGraph -/
section BundlePart024



/-!
# The finite graph drawn by elementary frontier segments

The ordered geometric edges determine a simple graph on their endpoints.
After the local degree-two check, Mathlib supplies the cycle of each
nontrivial connected component.
-/

namespace Mo510489

open Set
open OMA.S_mo_510489

noncomputable section

def frontierVertices (edges : Finset (Plane × Plane)) : Finset Plane := by
  classical
  exact edges.biUnion fun e => {e.1, e.2}

def frontierGraph (edges : Finset (Plane × Plane)) : SimpleGraph (frontierVertices edges) where
  Adj a b := a ≠ b ∧ ((a.val, b.val) ∈ edges ∨ (b.val, a.val) ∈ edges)
  symm := by
    constructor
    intro _ _ h
    exact ⟨h.1.symm, h.2.symm⟩
  loopless := by
    constructor
    intro _ h
    exact h.1 rfl

/-- Each nondegenerate segment from the frontier list gives a graph edge. -/
theorem frontierGraph_edge {edges : Finset (Plane × Plane)} {a b : Plane}
    (h : (a, b) ∈ edges) (hne : a ≠ b) :
    ∃ x y : frontierVertices edges, x.val = a ∧ y.val = b ∧ (frontierGraph edges).Adj x y := by
  classical
  let x : frontierVertices edges := ⟨a, Finset.mem_biUnion.mpr ⟨(a, b), h, by simp⟩⟩
  let y : frontierVertices edges := ⟨b, Finset.mem_biUnion.mpr ⟨(a, b), h, by simp⟩⟩
  exact ⟨x, y, rfl, rfl, ⟨fun he => hne (congrArg Subtype.val he), Or.inl h⟩⟩

/-- The segment of an adjacency lies in the given frontier. -/
theorem frontierGraph_adj_segment_subset {F : Set Plane} {edges : Finset (Plane × Plane)}
    (hF : F = ⋃ e ∈ edges, segment ℝ e.1 e.2)
    {a b : frontierVertices edges} (h : (frontierGraph edges).Adj a b) :
    segment ℝ a.val b.val ⊆ F := by
  rw [hF]
  rcases h.2 with he | he
  · exact fun _ hx => mem_iUnion.mpr ⟨(a.val, b.val), mem_iUnion.mpr ⟨he, hx⟩⟩
  · rw [segment_symm ℝ a.val b.val]
    exact fun _ hx => mem_iUnion.mpr ⟨(b.val, a.val), mem_iUnion.mpr ⟨he, hx⟩⟩

/-- A point on the frontier just off a grid vertex belongs to a unique
elementary edge, with the vertex as one of its endpoints. -/
theorem existsUnique_frontier_edge_of_nearby_point {L : Fin 2 → Finset ℝ} {F : Set Plane}
    {edges : Finset (Plane × Plane)}
    (hedges : ∀ e ∈ edges, (e.1 = e.2 ∧ e.1 ∈ gridVertices L) ∨ IsGridEdge L e.1 e.2)
    (hF : F = ⋃ e ∈ edges, segment ℝ e.1 e.2)
    {p q : Plane} {i : Fin 2} (hp : p ∈ gridVertices L) (hq : q ∈ F)
    (hqi : q i ∉ L i) (hsame : ∀ j, j ≠ i → q j = p j)
    (hnear : ∀ u ∈ L i, u ∈ uIcc (p i) (q i) → u = p i) :
    ∃! e : Plane × Plane, e ∈ edges ∧ IsGridEdge L e.1 e.2 ∧
      q ∈ openSegment ℝ e.1 e.2 ∧ (p = e.1 ∨ p = e.2) := by
  rw [hF] at hq
  obtain ⟨e, hqe⟩ := mem_iUnion.mp hq
  obtain ⟨he, hqe⟩ := mem_iUnion.mp hqe
  have hgrid : IsGridEdge L e.1 e.2 := by
    rcases hedges e he with ⟨heq, hg⟩ | hg
    · rw [← heq, segment_same] at hqe
      exact (hqi ((mem_singleton_iff.mp hqe).symm ▸ hg i)).elim
    · exact hg
  have hopen : q ∈ openSegment ℝ e.1 e.2 := by
    have h := hqe
    rw [← insert_endpoints_openSegment] at h
    rcases mem_insert_iff.mp h with h | h
    · exact (hqi (h.symm ▸ hgrid.1 i)).elim
    · rcases mem_insert_iff.mp h with h | h
      · exact (hqi (h.symm ▸ hgrid.2.1 i)).elim
      · exact h
  refine ⟨e, ⟨he, hgrid, hopen, hgrid.endpoint_of_nearby_point hp hqe hqi hsame hnear⟩, ?_⟩
  intro f hf
  by_contra hne
  exact disjoint_left.mp (hf.2.1.disjoint_openSegment hgrid hne) hf.2.2.1 hqe

/-- When the frontier graph is locally of degree two, a component with
an edge has a cycle covering its vertices. -/
theorem frontierGraph_exists_component_cycle {edges : Finset (Plane × Plane)}
    (hdegree : (frontierGraph edges).IsCycles) {a b : frontierVertices edges}
    (hab : (frontierGraph edges).Adj a b) :
    ∃ w : (frontierGraph edges).Walk a a, w.IsCycle ∧
      w.toSubgraph.verts = ((frontierGraph edges).connectedComponentMk a).supp := by
  exact hdegree.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp rfl ⟨b, hab⟩

end

end Mo510489
end BundlePart024


/- Source module: Mo510489.FrontierDegree -/
section BundlePart025



/-!
# Degrees of the grid frontier

A sample on each coordinate ray gives a bijection between occupied
frontier rays and the graph neighbors of a vertex.
-/

namespace Mo510489

open Set
open OMA.S_mo_510489

noncomputable section

private abbrev Ray := Fin 2 × Bool

private def rayPoint (p : Plane) (t : ℝ) (d : Ray) : Plane :=
  replaceCoordinate p d.1 (if d.2 then p d.1 + t else p d.1 - t)

private theorem rayPoint_same (p : Plane) (t : ℝ) (d : Ray) :
    rayPoint p t d d.1 = if d.2 then p d.1 + t else p d.1 - t := by simp [rayPoint]

private theorem rayPoint_other (p : Plane) (t : ℝ) (d : Ray) (j : Fin 2) (h : j ≠ d.1) :
    rayPoint p t d j = p j := by simp [rayPoint, h]

private theorem rayPoint_ne (p : Plane) {t : ℝ} (ht : 0 < t) (d : Ray) :
    rayPoint p t d d.1 ≠ p d.1 := by
  rw [rayPoint_same]
  cases d.2 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith

private theorem exists_radius_below_grid_levels (L : Fin 2 → Finset ℝ) (p : Plane)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ t, 0 < t ∧ t < δ ∧ ∀ i, ∀ u ∈ L i, u ≠ p i → t < |u - p i| := by
  classical
  let D : Finset ℝ := Finset.univ.biUnion (fun i : Fin 2 => (L i).image (fun u => |u - p i|))
  let M := insert δ (D.filter (fun x => 0 < x))
  have hM : M.Nonempty := ⟨δ, Finset.mem_insert_self _ _⟩
  let m := M.min' hM
  have hm : 0 < m := by
    rcases Finset.mem_insert.mp (M.min'_mem hM) with h | h
    · rw [show m = δ from h]
      exact hδ
    · exact (Finset.mem_filter.mp h).2
  have hmδ : m ≤ δ := M.min'_le _ (Finset.mem_insert_self _ _)
  refine ⟨m / 2, by linarith, by linarith, fun i u hu hne => ?_⟩
  have huv : |u - p i| ∈ M := Finset.mem_insert_of_mem (Finset.mem_filter.mpr
    ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hu⟩,
      abs_pos.mpr (sub_ne_zero.mpr hne)⟩)
  exact (half_lt_self hm).trans_le (M.min'_le _ huv)

private theorem rayPoint_no_intermediate_level {L : Fin 2 → Finset ℝ} {p : Plane} {t : ℝ}
    (ht : 0 < t) (hgap : ∀ i, ∀ u ∈ L i, u ≠ p i → t < |u - p i|) (d : Ray) :
    ∀ u ∈ L d.1, u ∈ uIcc (p d.1) (rayPoint p t d d.1) → u = p d.1 := by
  intro u hu hbetween
  by_contra hne
  have hdist := hgap d.1 u hu hne
  have hd : |u - p d.1| ≤ t := by
    rw [abs_le]
    rw [rayPoint_same, mem_uIcc] at hbetween
    rcases hbetween with h | h <;> by_cases hb : d.2 = true <;>
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at h <;>
      exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩
  exact hdist.not_ge hd

private theorem gridEdge_sample_at_endpoint {L : Fin 2 → Finset ℝ} {u v p : Plane} {t : ℝ}
    (he : IsGridEdge L u v) (hp : p = u ∨ p = v) (ht : 0 < t)
    (hgap : ∀ i, ∀ w ∈ L i, w ≠ p i → t < |w - p i|) :
    ∃! d : Ray, rayPoint p t d ∈ segment ℝ u v := by
  rcases he with ⟨hu, hv, i, huv, hs, _⟩
  have pick_axis (d : Ray) (hmem : rayPoint p t d ∈ segment ℝ u v) : d.1 = i := by
    by_contra hne
    have h := (segment_coordinate huv hs hmem).2 d.1 hne
    rcases hp with rfl | rfl
    · exact rayPoint_ne p ht d h
    · exact rayPoint_ne p ht d (h.trans (hs d.1 hne))
  have in_segment {q : Plane} (hq : q i ∈ Icc (u i) (v i))
      (hs' : ∀ j, j ≠ i → q j = u j) : q ∈ segment ℝ u v := by
    have hu' : replaceCoordinate q i (u i) = u := by
      ext j
      by_cases hj : j = i
      · subst j; simp
      · simp [hj, hs' j hj]
    have hv' : replaceCoordinate q i (v i) = v := by
      ext j
      by_cases hj : j = i
      · subst j; simp
      · simp [hj, hs' j hj, hs j hj]
    simpa only [hu', hv'] using mem_segment_of_coordinate_between huv hq
  rcases hp with rfl | rfl
  · refine ⟨(i, true), in_segment ?_ (fun j hj => rayPoint_other p t (i, true) j hj), ?_⟩
    · have h := hgap i (v i) (hv i) huv.ne'
      rw [abs_of_pos (sub_pos.mpr huv)] at h
      rw [rayPoint_same p t (i, true)]
      simp only [↓reduceIte]
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨j, b⟩ hj
      have heq := pick_axis (j, b) hj
      change j = i at heq
      subst j
      cases b
      · have h := (segment_coordinate huv hs hj).1.1
        rw [rayPoint_same p t (i, false)] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        linarith
      · rfl
  · refine ⟨(i, false), in_segment ?_ (fun j hj => (rayPoint_other p t (i, false) j hj).trans
      (hs j hj).symm), ?_⟩
    · have h := hgap i (u i) (hu i) huv.ne
      rw [abs_of_neg (sub_neg.mpr huv)] at h
      rw [rayPoint_same p t (i, false)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨j, b⟩ hj
      have heq := pick_axis (j, b) hj
      change j = i at heq
      subst j
      cases b
      · rfl
      · have h := (segment_coordinate huv hs hj).1.2
        rw [rayPoint_same p t (i, true)] at h
        simp only [↓reduceIte] at h
        linarith

private theorem neighbors_eq_of_shared_rayPoint {L : Fin 2 → Finset ℝ} {F : Set Plane}
    {edges : Finset (Plane × Plane)}
    (hedges : ∀ e ∈ edges, (e.1 = e.2 ∧ e.1 ∈ gridVertices L) ∨ IsGridEdge L e.1 e.2)
    (hF : F = ⋃ e ∈ edges, segment ℝ e.1 e.2)
    {p u v : frontierVertices edges} (hp : p.val ∈ gridVertices L)
    (hu : (frontierGraph edges).Adj p u) (hv : (frontierGraph edges).Adj p v)
    {t : ℝ} (ht : 0 < t) (hgap : ∀ i, ∀ w ∈ L i, w ≠ p.val i → t < |w - p.val i|)
    (d : Ray) (hqu : rayPoint p.val t d ∈ segment ℝ p.val u.val)
    (hqv : rayPoint p.val t d ∈ segment ℝ p.val v.val) : u = v := by
  let q := rayPoint p.val t d
  have hnear := rayPoint_no_intermediate_level ht hgap d
  have hqi : q d.1 ∉ L d.1 := fun h =>
    rayPoint_ne p.val ht d (hnear _ h right_mem_uIcc)
  obtain ⟨e, ⟨_, hgrid, hopen, _⟩, _⟩ := existsUnique_frontier_edge_of_nearby_point
    hedges hF hp (frontierGraph_adj_segment_subset hF hu hqu) hqi
    (fun j hj => rayPoint_other p.val t d j hj) hnear
  have determine {w : frontierVertices edges} (hw : (frontierGraph edges).Adj p w)
      (hqw : q ∈ segment ℝ p.val w.val) :
      e = (p.val, w.val) ∨ e = (w.val, p.val) := by
    have hne : p.val ≠ w.val := fun he => hw.1 (Subtype.ext he)
    have check (f : Plane × Plane) (hf : f ∈ edges) (hfne : f.1 ≠ f.2)
        (hqm : q ∈ segment ℝ f.1 f.2) : e = f := by
      have hg := (hedges f hf).resolve_left (fun h => hfne h.1)
      by_contra hn
      exact disjoint_left.mp (hgrid.disjoint_openSegment hg hn) hopen hqm
    rcases hw.2 with h | h
    · exact Or.inl (check _ h hne hqw)
    · rw [segment_symm] at hqw
      exact Or.inr (check _ h hne.symm hqw)
  apply Subtype.ext
  rcases determine hu hqu with he | he <;> rcases determine hv hqv with he' | he'
  · exact congrArg Prod.snd (he.symm.trans he')
  · exact (hu.1 (Subtype.ext (congrArg Prod.snd (he.symm.trans he')).symm)).elim
  · exact (hu.1 (Subtype.ext (congrArg Prod.fst (he.symm.trans he')).symm)).elim
  · exact congrArg Prod.fst (he.symm.trans he')

private def neighborSet_equiv_sampled_rays {L : Fin 2 → Finset ℝ} {F : Set Plane}
    {edges : Finset (Plane × Plane)}
    (hedges : ∀ e ∈ edges, (e.1 = e.2 ∧ e.1 ∈ gridVertices L) ∨ IsGridEdge L e.1 e.2)
    (hF : F = ⋃ e ∈ edges, segment ℝ e.1 e.2)
    {p : frontierVertices edges} (hp : p.val ∈ gridVertices L) {t : ℝ} (ht : 0 < t)
    (hgap : ∀ i, ∀ w ∈ L i, w ≠ p.val i → t < |w - p.val i|) :
    (frontierGraph edges).neighborSet p ≃ {d : Ray | rayPoint p.val t d ∈ F} := by
  classical
  have sample (w : (frontierGraph edges).neighborSet p) :
      ∃! d : Ray, rayPoint p.val t d ∈ segment ℝ p.val w.val.val := by
    have hw : (frontierGraph edges).Adj p w.val := w.property
    have hne : p.val ≠ w.val.val := fun h => hw.1 (Subtype.ext h)
    rcases hw.2 with h | h
    · exact gridEdge_sample_at_endpoint ((hedges _ h).resolve_left fun h' => hne h'.1)
        (Or.inl rfl) ht hgap
    · rw [segment_symm]
      exact gridEdge_sample_at_endpoint ((hedges _ h).resolve_left fun h' => hne.symm h'.1)
        (Or.inr rfl) ht hgap
  let f (w : (frontierGraph edges).neighborSet p) : {d : Ray | rayPoint p.val t d ∈ F} :=
    ⟨(sample w).exists.choose, frontierGraph_adj_segment_subset hF w.property
      (sample w).exists.choose_spec⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro u v h
    have hd := congrArg Subtype.val h
    change (sample u).exists.choose = (sample v).exists.choose at hd
    apply Subtype.ext
    exact neighbors_eq_of_shared_rayPoint hedges hF hp u.property v.property ht hgap _
      (sample u).exists.choose_spec (hd.symm ▸ (sample v).exists.choose_spec)
  · rintro ⟨d, hd⟩
    have hnear := rayPoint_no_intermediate_level ht hgap d
    have hqi : rayPoint p.val t d d.1 ∉ L d.1 := fun h =>
      rayPoint_ne p.val ht d (hnear _ h right_mem_uIcc)
    obtain ⟨e, ⟨he, hgrid, hopen, hend⟩, _⟩ := existsUnique_frontier_edge_of_nearby_point
      hedges hF hp hd hqi (fun j hj => rayPoint_other p.val t d j hj) hnear
    have hne : e.1 ≠ e.2 := by
      obtain ⟨_, _, i, hi, _, _⟩ := hgrid
      exact fun heq => hi.ne (congrArg (fun x : Plane => x i) heq)
    obtain ⟨u, v, hu, hv, huv⟩ := frontierGraph_edge he hne
    have hseg := openSegment_subset_segment ℝ e.1 e.2 hopen
    rw [← hu, ← hv] at hseg
    have hsome : ∃ w : (frontierGraph edges).neighborSet p,
        rayPoint p.val t d ∈ segment ℝ p.val w.val.val := by
      rcases hend with h | h
      · have hpu : p = u := Subtype.ext (h.trans hu.symm)
        subst u
        exact ⟨⟨v, huv⟩, hseg⟩
      · have hpv : p = v := Subtype.ext (h.trans hv.symm)
        subst v
        rw [segment_symm] at hseg
        exact ⟨⟨u, huv.symm⟩, hseg⟩
    obtain ⟨w, hw⟩ := hsome
    exact ⟨w, Subtype.ext ((sample w).unique (sample w).exists.choose_spec hw)⟩

private def quadrantRayTransition (a b c d : Bool) (r : Ray) : Bool :=
  if r.1 = 0 then (if r.2 then decide (b ≠ c) else decide (a ≠ d))
  else (if r.2 then decide (d ≠ c) else decide (a ≠ b))

private theorem card_quadrantRayTransition (a b c d : Bool) :
    (Finset.univ.filter fun r : Ray => quadrantRayTransition a b c d r = true).card =
      quadrantTransitionCount a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem rayTransition_of_occupancy {A B : Prop} {u v : Bool}
    (hu : u = true ↔ A) (hv : v = true ↔ B) : (¬ (A ↔ B)) ↔ decide (u ≠ v) = true := by
  rw [← hu, ← hv]
  cases u <;> cases v <;> decide

private theorem card_filled_frontier_samples {ι : Type*} {s : Finset ι}
    {p a : Plane} {c : ι → Plane} {r : ι → ℝ} {δ t : ℝ} {W : Set Plane}
    (hW : IsOpen W) (ht : 0 < t) (htδ : t < δ) (hr : ∀ j ∈ s, 0 < r j)
    (hgen : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ∀ i : Fin 2,
      Disjoint (squareEdgeCoordinates (c j) (r j) i) (squareEdgeCoordinates (c k) (r k) i))
    (hdesc : ∀ d z, InNearQuadrant p z δ d →
      (z ∈ W ↔ SquareUnionAdmitsQuadrant s p c r d))
    (hp : p ∈ frontier (closure (connectedComponentIn (closure W)ᶜ a))ᶜ) :
    {d : Ray | rayPoint p t d ∈ frontier (closure (connectedComponentIn (closure W)ᶜ a))ᶜ}.ncard =
      2 := by
  classical
  let occ (d : Fin 2 → Bool) := SquareUnionAdmitsQuadrant s p c r d
  let b₀ := decide (occ (quadrantSigns false false))
  let b₁ := decide (occ (quadrantSigns true false))
  let b₂ := decide (occ (quadrantSigns true true))
  let b₃ := decide (occ (quadrantSigns false true))
  have h₀ : b₀ = true ↔ occ (quadrantSigns false false) := decide_eq_true_iff
  have h₁ : b₁ = true ↔ occ (quadrantSigns true false) := decide_eq_true_iff
  have h₂ : b₂ = true ↔ occ (quadrantSigns true true) := decide_eq_true_iff
  have h₃ : b₃ = true ↔ occ (quadrantSigns false true) := decide_eq_true_iff
  have hδ := ht.trans htδ
  have compare {d : Fin 2 → Bool} {j i : Fin 2} {b u v : Bool}
      (hji : j ≠ i) (hs : d j = b) (hu : u = true ↔ occ d)
      (hv : v = true ↔ occ (flip d i)) :
      (rayPoint p t (j, b) ∈ frontier (closure (connectedComponentIn (closure W)ᶜ a))ᶜ) ↔
        decide (u ≠ v) = true := by
    have hi := rayPoint_other p t (j, b) i hji.symm
    have hbox : rayPoint p t (j, b) ∈ nearHalfBox p δ d i := by
      apply mem_nearHalfBox_of_ray hδ hi
      intro k hk
      have hjk : k = j := by
        fin_cases k <;> fin_cases j <;> fin_cases i <;> simp_all
      subst k
      rw [hs, show rayPoint p t (j, b) j = if b then p j + t else p j - t from
        rayPoint_same p t (j, b)]
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        exact ⟨by linarith, by linarith⟩
    exact (filled_frontier_ray_iff hW hδ hr hgen hdesc hp hbox hi).trans
      (rayTransition_of_occupancy hu hv)
  have flip_first (x y : Bool) : flip (quadrantSigns x y) 0 = quadrantSigns (!x) y := by
    funext i
    fin_cases i <;> simp [flip, quadrantSigns]
  have flip_second (x y : Bool) : flip (quadrantSigns x y) 1 = quadrantSigns x (!y) := by
    funext i
    fin_cases i <;> simp [flip, quadrantSigns]
  let B := Finset.univ.filter (fun d : Ray => quadrantRayTransition b₀ b₁ b₂ b₃ d = true)
  have hB : {d : Ray | rayPoint p t d ∈ frontier (closure (connectedComponentIn (closure W)ᶜ a))ᶜ} =
      (B : Set Ray) := by
    ext ⟨j, b⟩
    simp only [B, mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    fin_cases j <;> cases b
    · exact compare (i := 1) (by decide) rfl h₀ (by simpa [flip_second] using h₃)
    · exact compare (i := 1) (by decide) rfl h₁ (by simpa [flip_second] using h₂)
    · exact compare (i := 0) (by decide) rfl h₀ (by simpa [flip_first] using h₁)
    · exact compare (i := 0) (by decide) rfl h₃ (by simpa [flip_first] using h₂)
  rw [hB, ncard_coe_finset, card_quadrantRayTransition]
  exact filled_frontier_transition_count hW hδ hr hgen hdesc hp _ _ _ _ h₀ h₁ h₂ h₃

/-- Every vertex in the finite graph of the filled square frontier has
degree two, including vertices listed as degenerate segments. -/
theorem frontierGraph_degree_two_of_square_union {ι : Type*} (s : Finset ι)
    (c : ι → Plane) (r : ι → ℝ) (a : Plane) (hr : ∀ j ∈ s, 0 < r j)
    (hgen : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ∀ i : Fin 2,
      Disjoint (squareEdgeCoordinates (c j) (r j) i) (squareEdgeCoordinates (c k) (r k) i))
    {L : Fin 2 → Finset ℝ} {edges : Finset (Plane × Plane)}
    (hedges : ∀ e ∈ edges, (e.1 = e.2 ∧ e.1 ∈ gridVertices L) ∨ IsGridEdge L e.1 e.2)
    (hF : frontier (closure (connectedComponentIn (closure (⋃ j ∈ s, openSquare (c j) (r j)))ᶜ a))ᶜ =
      ⋃ e ∈ edges, segment ℝ e.1 e.2) :
    ∀ p, ((frontierGraph edges).neighborSet p).ncard = 2 := by
  classical
  intro p
  have hvertex : p.val ∈ edges.biUnion (fun e => {e.1, e.2}) := p.property
  obtain ⟨e, he, hpe⟩ := Finset.mem_biUnion.mp hvertex
  have hends : e.1 ∈ gridVertices L ∧ e.2 ∈ gridVertices L := by
    rcases hedges e he with ⟨h, hg⟩ | hg
    · exact ⟨hg, h ▸ hg⟩
    · exact ⟨hg.1, hg.2.1⟩
  have hpseg : p.val ∈ gridVertices L ∧ p.val ∈ segment ℝ e.1 e.2 := by
    rcases Finset.mem_insert.mp hpe with h | h
    · rw [h]
      exact ⟨hends.1, left_mem_segment ℝ _ _⟩
    · rw [Finset.mem_singleton.mp h]
      exact ⟨hends.2, right_mem_segment ℝ _ _⟩
  have hp := hF.symm ▸ (mem_iUnion.mpr ⟨e, mem_iUnion.mpr ⟨he, hpseg.2⟩⟩ :
    p.val ∈ ⋃ e ∈ edges, segment ℝ e.1 e.2)
  obtain ⟨δ, hδ, hdesc⟩ := exists_near_quadrant_description s p.val c r hr
  obtain ⟨t, ht, htδ, hgap⟩ := exists_radius_below_grid_levels L p.val hδ
  rw [Set.ncard_congr' (neighborSet_equiv_sampled_rays hedges hF hpseg.1 ht hgap)]
  exact card_filled_frontier_samples
    (isOpen_iUnion fun j => isOpen_iUnion fun _ => isOpen_openSquare (c j) (r j))
    ht htδ hr hgen hdesc hp

/-- Every compact subset of a simply connected open set has a relatively
compact filled enclosure with a two-regular grid frontier. -/
theorem exists_relativelyCompact_cycle_frontier_enclosure
    {U K : Set Plane} (hU : IsOpen U) (hsc : OMA.S_mo_510489.IsSimplyConnected U)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (V : Set Plane) (L : Fin 2 → Finset ℝ) (edges : Finset (Plane × Plane)),
      IsOpen V ∧ K ⊆ V ∧ IsCompact (closure V) ∧ closure V ⊆ U ∧
      IsConnected V ∧ IsConnected (closure V)ᶜ ∧ closure (closure V)ᶜ = Vᶜ ∧
      (∀ e ∈ edges, (e.1 = e.2 ∧ e.1 ∈ gridVertices L) ∨ IsGridEdge L e.1 e.2) ∧
      frontier V = (⋃ e ∈ edges, segment ℝ e.1 e.2) ∧
      (∀ p, ((frontierGraph edges).neighborSet p).ncard = 2) ∧
      (∃ p, ∃ w : (frontierGraph edges).Walk p p, w.IsCycle) := by
  classical
  obtain ⟨V, L, edges, ho, hKV, hc, hVU, _, hgrid, hF, s, hr, hgen, _, hW, _, _, a, ha, hV⟩ :=
    exists_relativelyCompact_segment_frontier_enclosure hU hsc hK hKU
  obtain ⟨hcon, hext⟩ := connected_filled_square_union s Prod.fst Prod.snd a hr hgen hW.isConnected ha
  have hVcon : IsConnected V := hV.symm ▸ hcon
  have hEcon : IsConnected (closure V)ᶜ := by
    rw [hV, hext]
    exact isConnected_connectedComponentIn_iff.mpr ha
  have hregular : closure (closure V)ᶜ = Vᶜ := by
    rw [show Vᶜ = closure (connectedComponentIn (closure (⋃ j ∈ s, openSquare j.1 j.2))ᶜ a)
      from by rw [hV, compl_compl]]
    rw [hV, hext]
  have hd : ∀ p, ((frontierGraph edges).neighborSet p).ncard = 2 := by
    rw [hV] at hF
    exact frontierGraph_degree_two_of_square_union s Prod.fst Prod.snd a hr hgen hgrid hF
  have hproper : V ≠ univ := by
    obtain ⟨x, hx⟩ := hEcon.nonempty
    exact fun h => hx (subset_closure (h ▸ mem_univ x))
  obtain ⟨x, hx⟩ := nonempty_frontier_iff.mpr ⟨hVcon.nonempty, hproper⟩
  rw [hF] at hx
  obtain ⟨e, he⟩ := mem_iUnion.mp hx
  obtain ⟨he, _⟩ := mem_iUnion.mp he
  let p : frontierVertices edges := ⟨e.1, Finset.mem_biUnion.mpr ⟨e, he, by simp⟩⟩
  have hp : ((frontierGraph edges).neighborSet p).Nonempty := by
    by_contra hn
    simpa [Set.not_nonempty_iff_eq_empty.mp hn] using hd p
  obtain ⟨q, hq⟩ := hp
  obtain ⟨w, hw, _⟩ := frontierGraph_exists_component_cycle (fun _ _ => hd _) hq
  exact ⟨V, L, edges, ho, hKV, hc, hVU, hVcon, hEcon, hregular, hgrid, hF, hd, p, w, hw⟩

/-- A graph cycle yields a cyclic list of distinct vertices in the plane.
The interior of each straight edge avoids the entirety of every other edge. -/
theorem frontierCycle_indexed_segments {L : Fin 2 → Finset ℝ} {F : Set Plane}
    {edges : Finset (Plane × Plane)}
    (hedges : ∀ e ∈ edges, (e.1 = e.2 ∧ e.1 ∈ gridVertices L) ∨ IsGridEdge L e.1 e.2)
    (hF : F = ⋃ e ∈ edges, segment ℝ e.1 e.2)
    {p : frontierVertices edges} {w : (frontierGraph edges).Walk p p} (hw : w.IsCycle) :
    ∃ v : Fin (w.length + 1) → Plane,
      3 ≤ w.length ∧ v 0 = v (Fin.last w.length) ∧ Function.Injective (v ∘ Fin.castSucc) ∧
      (∀ i, v i = (w.getVert i.val).val) ∧
      (∀ i : Fin w.length, v i.castSucc ≠ v i.succ ∧ segment ℝ (v i.castSucc) (v i.succ) ⊆ F) ∧
      ∀ i j : Fin w.length, i ≠ j →
        Disjoint (openSegment ℝ (v i.castSucc) (v i.succ)) (segment ℝ (v j.castSucc) (v j.succ)) := by
  let v (i : Fin (w.length + 1)) := (w.getVert i.val).val
  refine ⟨v, hw.three_le_length, ?_, ?_, fun _ => rfl, ?_, ?_⟩
  · exact congrArg Subtype.val (w.getVert_zero.trans w.getVert_length.symm)
  · intro i j he
    apply Fin.ext
    exact hw.getVert_injOn' (by change i.val ≤ w.length - 1; omega)
      (by change j.val ≤ w.length - 1; omega) (Subtype.ext he)
  · intro i
    have ha := w.adj_getVert_succ i.isLt
    exact ⟨fun h => ha.1 (Subtype.ext h), frontierGraph_adj_segment_subset hF ha⟩
  · intro i j hij
    let V := frontierVertices edges
    have ordered (k : Fin w.length) :
        ∃ (e : V × V), IsGridEdge L e.1.val e.2.val ∧
          (e = (w.getVert k.val, w.getVert (k.val + 1)) ∨
            e = (w.getVert (k.val + 1), w.getVert k.val)) := by
      have ha := w.adj_getVert_succ k.isLt
      have hne : (w.getVert k.val).val ≠ (w.getVert (k.val + 1)).val :=
        fun h => ha.1 (Subtype.ext h)
      rcases ha.2 with h | h
      · exact ⟨_, (hedges _ h).resolve_left (fun h' => hne h'.1), Or.inl rfl⟩
      · exact ⟨_, (hedges _ h).resolve_left (fun h' => hne.symm h'.1), Or.inr rfl⟩
    obtain ⟨e, he, heq⟩ := ordered i
    obtain ⟨f, hf, hfq⟩ := ordered j
    have hne : (e.1.val, e.2.val) ≠ (f.1.val, f.2.val) := by
      intro hpair
      have hEF : e = f :=
        Prod.ext (Subtype.ext (congrArg Prod.fst hpair)) (Subtype.ext (congrArg Prod.snd hpair))
      have getEdge (k : Fin w.length) (z : V × V)
          (hz : z = (w.getVert k.val, w.getVert (k.val + 1)) ∨
            z = (w.getVert (k.val + 1), w.getVert k.val)) :
          w.edges[k.val]'(by simp) = s(z.1, z.2) := by
        rw [SimpleGraph.Walk.getElem_edges]
        rcases hz with rfl | rfl
        · rfl
        · exact Sym2.eq_swap
      have helem := (getEdge i e heq).trans (hEF ▸ (getEdge j f hfq).symm)
      exact hij (Fin.ext (hw.edges_nodup.getElem_inj_iff.mp helem))
    have hdis := he.disjoint_openSegment hf hne
    change Disjoint (openSegment ℝ (w.getVert i.val).val (w.getVert (i.val + 1)).val)
      (segment ℝ (w.getVert j.val).val (w.getVert (j.val + 1)).val)
    rcases heq with rfl | rfl <;> rcases hfq with rfl | rfl
    · exact hdis
    · rwa [segment_symm]
    · rwa [openSegment_symm]
    · rwa [openSegment_symm, segment_symm]

end

end Mo510489
end BundlePart025


/- Source module: Mo510489.PolygonParametrization -/
section BundlePart026




/-!
# Parametrization of cycles of embedded arcs

Each edge has a unit interval of parameters before rescaling to the
interval of the registered statement. Straight edges give the polygonal case.
-/

namespace Mo510489

open Set
open OMA.S_mo_510489

noncomputable section

private def cyclicArcAt {n : ℕ} (v : Fin (n + 1) → Plane) (f : Fin n → Curve) (t : ℝ) : Plane :=
  if h : ⌊t⌋₊ < n then
    let i : Fin n := ⟨⌊t⌋₊, h⟩
    f i (t - i.val)
  else
    v (Fin.last n)

private theorem cyclicArcAt_on_halfOpen {n : ℕ} (v : Fin (n + 1) → Plane) (f : Fin n → Curve) (i : Fin n)
    {t : ℝ} (ht : t ∈ Ico (i.val : ℝ) (i.val + 1)) :
    cyclicArcAt v f t = f i (t - i.val) := by
  have hfloor : ⌊t⌋₊ = i.val := (Nat.floor_eq_iff
    ((Nat.cast_nonneg i.val).trans ht.1)).mpr ⟨ht.1, by simpa only [Nat.cast_succ] using ht.2⟩
  unfold cyclicArcAt
  rw [dif_pos (hfloor ▸ i.isLt)]
  simp only [hfloor]

private theorem cyclicArcAt_last {n : ℕ} (v : Fin (n + 1) → Plane) (f : Fin n → Curve) :
    cyclicArcAt v f (n : ℝ) = v (Fin.last n) := by
  simp [cyclicArcAt]

private theorem cyclicArcAt_on_closed {n : ℕ} (v : Fin (n + 1) → Plane) (f : Fin n → Curve)
    (h₀ : ∀ i, f i 0 = v i.castSucc) (h₁ : ∀ i, f i 1 = v i.succ) (i : Fin n)
    {t : ℝ} (ht : t ∈ Icc (i.val : ℝ) (i.val + 1)) :
    cyclicArcAt v f t = f i (t - i.val) := by
  rcases lt_or_eq_of_le ht.2 with hlt | rfl
  · exact cyclicArcAt_on_halfOpen v f i ⟨ht.1, hlt⟩
  · rw [add_sub_cancel_left, h₁]
    by_cases hi : i.val + 1 < n
    · let j : Fin n := ⟨i.val + 1, hi⟩
      have hj : (j.val : ℝ) = i.val + 1 := by simp [j]
      have hm : ((i.val : ℝ) + 1) ∈ Ico (j.val : ℝ) (j.val + 1) := by rw [hj]; exact ⟨le_rfl, by linarith⟩
      rw [cyclicArcAt_on_halfOpen v f j hm, ← hj, sub_self, h₀]
      exact congrArg v (Fin.ext rfl)
    · have hn : i.val + 1 = n := by omega
      have ht' : (i.val : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hn
      rw [ht', cyclicArcAt_last]
      exact congrArg v (Fin.ext hn.symm)

private theorem exists_edge_interval {n : ℕ} {t : ℝ} (ht : t ∈ Ico (0 : ℝ) n) :
    ∃ i : Fin n, t ∈ Ico (i.val : ℝ) (i.val + 1) := by
  refine ⟨⟨⌊t⌋₊, (Nat.floor_lt ht.1).mpr ht.2⟩, Nat.floor_le ht.1, ?_⟩
  simpa only [Nat.cast_succ] using Nat.lt_floor_add_one t

private theorem iUnion_edge_intervals {n : ℕ} (hn : 0 < n) :
    (⋃ i : Fin n, Icc (i.val : ℝ) (i.val + 1)) = Icc (0 : ℝ) n := by
  ext t
  constructor
  · intro ht
    obtain ⟨i, hi⟩ := mem_iUnion.mp ht
    have hin : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    exact ⟨(Nat.cast_nonneg i.val).trans hi.1, hi.2.trans hin⟩
  · intro ht
    rcases lt_or_eq_of_le ht.2 with h | rfl
    · obtain ⟨i, hi⟩ := exists_edge_interval (n := n) ⟨ht.1, h⟩
      exact mem_iUnion.mpr ⟨i, hi.1, hi.2.le⟩
    · let i : Fin n := ⟨n - 1, by omega⟩
      have h : (i.val : ℝ) + 1 = n := by exact_mod_cast (show i.val + 1 = n by dsimp [i]; omega)
      exact mem_iUnion.mpr ⟨i, by rw [← h]; exact ⟨by linarith, le_rfl⟩⟩

private theorem continuousOn_cyclicArcAt {n : ℕ} (hn : 0 < n) (v : Fin (n + 1) → Plane)
    (f : Fin n → Curve) (h₀ : ∀ i, f i 0 = v i.castSucc) (h₁ : ∀ i, f i 1 = v i.succ)
    (hf : ∀ i, Continuous (f i)) : ContinuousOn (cyclicArcAt v f) (Icc (0 : ℝ) n) := by
  rw [← iUnion_edge_intervals hn]
  apply (locallyFinite_of_finite _).continuousOn_iUnion (fun _ => isClosed_Icc)
  intro i
  have hc : Continuous fun t : ℝ => f i (t - i.val) :=
    (hf i).comp (continuous_id.sub continuous_const)
  exact hc.continuousOn.congr (fun _ ht => cyclicArcAt_on_closed v f h₀ h₁ i ht)

private theorem image_cyclicArcAt_on_edge {n : ℕ} (v : Fin (n + 1) → Plane) (f : Fin n → Curve)
    (h₀ : ∀ i, f i 0 = v i.castSucc) (h₁ : ∀ i, f i 1 = v i.succ) (i : Fin n) :
    cyclicArcAt v f '' Icc (i.val : ℝ) (i.val + 1) = f i '' interval := by
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t - i.val, ⟨by linarith [ht.1], by linarith [ht.2]⟩, (cyclicArcAt_on_closed v f h₀ h₁ i ht).symm⟩
  · rintro ⟨u, hu, rfl⟩
    have ht : (i.val : ℝ) + u ∈ Icc (i.val : ℝ) (i.val + 1) :=
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact ⟨_, ht, by rw [cyclicArcAt_on_closed v f h₀ h₁ i ht, add_sub_cancel_left]⟩

private theorem injOn_cyclicArcAt {n : ℕ} (v : Fin (n + 1) → Plane) (f : Fin n → Curve)
    (h₀ : ∀ i, f i 0 = v i.castSucc) (hf : ∀ i, Function.Injective (f i))
    (hv : Function.Injective (v ∘ Fin.castSucc))
    (hdis : ∀ i j : Fin n, i ≠ j →
      Disjoint (f i '' Ioo 0 1) (f j '' interval)) :
    InjOn (cyclicArcAt v f) (Ico (0 : ℝ) n) := by
  intro t ht u hu htu
  obtain ⟨i, hi⟩ := exists_edge_interval ht
  obtain ⟨j, hj⟩ := exists_edge_interval hu
  rw [cyclicArcAt_on_halfOpen v f i hi, cyclicArcAt_on_halfOpen v f j hj] at htu
  by_cases hij : i = j
  · subst j
    have heq := hf i htu
    linarith
  have at_start {a b : Fin n} {x y : ℝ} (ha : x ∈ Ico (a.val : ℝ) (a.val + 1))
      (hb : y ∈ Ico (b.val : ℝ) (b.val + 1)) (hne : a ≠ b)
      (hxy : f a (x - a.val) = f b (y - b.val)) : (a.val : ℝ) = x := by
    rcases lt_or_eq_of_le ha.1 with hlt | heq
    · exfalso
      have hinside : x - a.val ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith [ha.2]⟩
      have hclosed : y - b.val ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hb.1], by linarith [hb.2]⟩
      have hx := mem_image_of_mem (f a) hinside
      have hy := mem_image_of_mem (f b) hclosed
      rw [hxy] at hx
      exact disjoint_left.mp (hdis a b hne) hx hy
    · exact heq
  have hti := at_start hi hj hij htu
  have huj := at_start hj hi (Ne.symm hij) htu.symm
  rw [← hti, ← huj] at htu
  simp only [sub_self, h₀] at htu
  exact (hij (hv htu)).elim

/-- A cyclic list of embedded edges with disjoint interiors and distinct
starting vertices gives a simple parametrization on the unit interval. -/
theorem exists_cyclicArc_parametrization {n : ℕ} (hn : 0 < n) (v : Fin (n + 1) → Plane)
    (f : Fin n → Curve) (h₀ : ∀ i, f i 0 = v i.castSucc) (h₁ : ∀ i, f i 1 = v i.succ)
    (hc : ∀ i, Continuous (f i)) (hf : ∀ i, Function.Injective (f i))
    (hloop : v 0 = v (Fin.last n)) (hv : Function.Injective (v ∘ Fin.castSucc))
    (hdis : ∀ i j : Fin n, i ≠ j →
      Disjoint (f i '' Ioo 0 1) (f j '' interval)) :
    ∃ (γ : Curve) (t : Fin (n + 1) → ℝ), StrictMono t ∧ t 0 = 0 ∧ t (Fin.last n) = 1 ∧
      ContinuousOn γ interval ∧ InjOn γ (Ico 0 1) ∧ γ 0 = γ 1 ∧
      (∀ i, γ (t i) = v i) ∧
      (∀ i : Fin n, γ '' Icc (t i.castSucc) (t i.succ) = f i '' interval) ∧
      γ '' interval = ⋃ i : Fin n, f i '' interval := by
  let k : ℝ := n
  have hk : 0 < k := Nat.cast_pos.mpr hn
  let t (i : Fin (n + 1)) := (i.val : ℝ) / k
  let scale (x : ℝ) := k * x
  let γ : Curve := cyclicArcAt v f ∘ scale
  have hmono : StrictMono t := fun _ _ hi =>
    div_lt_div_of_pos_right (Nat.cast_lt.mpr hi) hk
  have hscale : StrictMono scale := fun _ _ h => mul_lt_mul_of_pos_left h hk
  have hmul (a : ℝ) : scale (a / k) = a := by
    dsimp [scale]
    field_simp [hk.ne']
  have hscale_image (a b : ℝ) : scale '' Icc (a / k) (b / k) = Icc a b := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hmul a ▸ hscale.monotone hx.1, hmul b ▸ hscale.monotone hx.2⟩
    · intro hy
      exact ⟨y / k, ⟨div_le_div_of_nonneg_right hy.1 hk.le,
        div_le_div_of_nonneg_right hy.2 hk.le⟩, hmul y⟩
  have hscale_unit : scale '' interval = Icc 0 (n : ℝ) := by
    simpa only [interval, zero_div, div_self hk.ne'] using hscale_image 0 k
  have hscale_maps : MapsTo scale interval (Icc 0 (n : ℝ)) := fun x hx =>
    hscale_unit ▸ mem_image_of_mem scale hx
  have hstart (i : Fin n) : cyclicArcAt v f (i.val : ℝ) = v i.castSucc := by
    rw [cyclicArcAt_on_halfOpen v f i ⟨le_rfl, by linarith⟩, sub_self, h₀]
  have hvertices (i : Fin (n + 1)) : γ (t i) = v i := by
    change cyclicArcAt v f (scale ((i.val : ℝ) / k)) = v i
    rw [hmul]
    by_cases hi : i.val < n
    · exact hstart ⟨i.val, hi⟩
    · have heq : i = Fin.last n := Fin.ext (by change i.val = n; have := i.isLt; omega)
      subst i
      exact cyclicArcAt_last v f
  have hzero : t 0 = 0 := by simp [t]
  have hone : t (Fin.last n) = 1 := by simp [t, k, hk.ne']
  refine ⟨γ, t, hmono, hzero, hone, ?_, ?_, ?_, hvertices, ?_, ?_⟩
  · exact (continuousOn_cyclicArcAt hn v f h₀ h₁ hc).comp
      ((continuous_const.mul continuous_id).continuousOn) hscale_maps
  · intro x hx y hy hxy
    have hmap : MapsTo scale (Ico 0 1) (Ico 0 (n : ℝ)) := fun u hu =>
      ⟨by simpa [scale] using hscale.monotone hu.1, by simpa [scale] using hscale hu.2⟩
    exact hscale.injective (injOn_cyclicArcAt v f h₀ hf hv hdis (hmap hx) (hmap hy) hxy)
  · rw [← hzero, ← hone, hvertices, hvertices, hloop]
  · intro i
    simp only [t, Fin.val_castSucc, Fin.val_succ, Nat.cast_succ]
    change (fun x => cyclicArcAt v f (scale x)) '' Icc ((i.val : ℝ) / k) ((i.val + 1) / k) = _
    rw [← image_image (f := scale) (g := cyclicArcAt v f), hscale_image, image_cyclicArcAt_on_edge v f h₀ h₁]
  · change (fun x => cyclicArcAt v f (scale x)) '' interval = _
    rw [← image_image (f := scale) (g := cyclicArcAt v f), hscale_unit, ← iUnion_edge_intervals hn, image_iUnion]
    exact iUnion_congr (image_cyclicArcAt_on_edge v f h₀ h₁)

/-- The straight-edged case of the cyclic arc parametrization. -/
theorem exists_polygon_parametrization {n : ℕ} (hn : 0 < n) (v : Fin (n + 1) → Plane)
    (hloop : v 0 = v (Fin.last n)) (hv : Function.Injective (v ∘ Fin.castSucc))
    (he : ∀ i : Fin n, v i.castSucc ≠ v i.succ)
    (hdis : ∀ i j : Fin n, i ≠ j →
      Disjoint (openSegment ℝ (v i.castSucc) (v i.succ)) (segment ℝ (v j.castSucc) (v j.succ))) :
    ∃ (γ : Curve) (t : Fin (n + 1) → ℝ), StrictMono t ∧ t 0 = 0 ∧ t (Fin.last n) = 1 ∧
      ContinuousOn γ interval ∧ InjOn γ (Ico 0 1) ∧ γ 0 = γ 1 ∧
      (∀ i, γ (t i) = v i) ∧
      (∀ i : Fin n, γ '' Icc (t i.castSucc) (t i.succ) = segment ℝ (v i.castSucc) (v i.succ)) ∧
      γ '' interval = ⋃ i : Fin n, segment ℝ (v i.castSucc) (v i.succ) := by
  let f (i : Fin n) : Curve := AffineMap.lineMap (v i.castSucc) (v i.succ)
  have hc (i : Fin n) : Continuous (f i) := by
    dsimp [f, AffineMap.lineMap_apply_module]
    fun_prop
  have hdis' (i j : Fin n) (hij : i ≠ j) : Disjoint (f i '' Ioo 0 1) (f j '' interval) := by
    simpa only [f, interval, ← openSegment_eq_image_lineMap, ← segment_eq_image_lineMap] using hdis i j hij
  simpa only [f, interval, ← segment_eq_image_lineMap] using
    exists_cyclicArc_parametrization hn v f (fun i => AffineMap.lineMap_apply_zero _ _)
      (fun i => AffineMap.lineMap_apply_one _ _) hc (fun i => AffineMap.lineMap_injective ℝ (he i)) hloop hv hdis'

/-- A cycle of the finite frontier graph is parametrized by a simple closed
polygonal curve contained in the original frontier. -/
theorem frontierCycle_has_simple_parametrization {L : Fin 2 → Finset ℝ} {F : Set Plane}
    {edges : Finset (Plane × Plane)}
    (hedges : ∀ e ∈ edges, (e.1 = e.2 ∧ e.1 ∈ gridVertices L) ∨ IsGridEdge L e.1 e.2)
    (hF : F = ⋃ e ∈ edges, segment ℝ e.1 e.2)
    {p : frontierVertices edges} {w : (frontierGraph edges).Walk p p} (hw : w.IsCycle) :
    ∃ (γ : Curve) (m : ℕ) (t : Fin (m + 1) → ℝ),
      3 ≤ m ∧ StrictMono t ∧ t 0 = 0 ∧ t (Fin.last m) = 1 ∧
      ContinuousOn γ interval ∧ InjOn γ (Ico 0 1) ∧ γ 0 = γ 1 ∧ γ '' interval ⊆ F ∧
      ∀ i : Fin m, MapsTo γ (Icc (t i.castSucc) (t i.succ))
        (segment ℝ (γ (t i.castSucc)) (γ (t i.succ))) := by
  obtain ⟨v, hm, hloop, hinj, _, he, hdis⟩ := frontierCycle_indexed_segments hedges hF hw
  obtain ⟨γ, t, ht, ht0, ht1, hc, hi, hl, hvertices, himages, himage⟩ :=
    exists_polygon_parametrization (by omega) v hloop hinj (fun i => (he i).1) hdis
  refine ⟨γ, w.length, t, hm, ht, ht0, ht1, hc, hi, hl, ?_, ?_⟩
  · rw [himage]
    exact iUnion_subset (fun i => (he i).2)
  · intro i x hx
    rw [hvertices, hvertices, ← himages]
    exact mem_image_of_mem _ hx

end

end Mo510489
end BundlePart026


/- Source module: Mo510489.PolygonCycleWinding -/
section BundlePart027


/-!
# Winding of a finite closed polygon

The logarithmic sum is a continuous lift of the constant map into the
exponential covering off the edges. It is constant on each connected side.
-/

namespace Mo510489

open Set Filter
open scoped Topology BigOperators

noncomputable section

/-- Union of all closed edges of an indexed polygon. -/
def polygonTrace {n : ℕ} (v : Fin (n + 1) → ℂ) : Set ℂ :=
  ⋃ i : Fin n, segment ℝ (v i.castSucc) (v i.succ)

/-- The winding increment, before division by the exponential period. -/
def polygonLog {n : ℕ} (v : Fin (n + 1) → ℂ) (z : ℂ) : ℂ :=
  ∑ i : Fin n, edgeLog z (v i.castSucc) (v i.succ)

theorem isClosed_complex_segment (a b : ℂ) : IsClosed (segment ℝ a b) := by
  rw [segment_eq_image_lineMap]
  exact (isCompact_Icc.image (by fun_prop)).isClosed

theorem continuousOn_edgeLog (a b : ℂ) :
    ContinuousOn (fun z => edgeLog z a b) (segment ℝ a b)ᶜ := by
  have hquot : ContinuousOn (fun z : ℂ => (b - z) / (a - z)) (segment ℝ a b)ᶜ := by
    apply (continuous_const.sub continuous_id).continuousOn.div
      (continuous_const.sub continuous_id).continuousOn
    intro z hz
    apply sub_ne_zero.mpr
    intro e
    change a = z at e
    exact hz (e ▸ left_mem_segment ℝ a b)
  refine hquot.clog (fun z hz => ?_)
  simpa using edgeQuotient_mem_slitPlane hz (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)

theorem continuousOn_polygonLog {n : ℕ} (v : Fin (n + 1) → ℂ) :
    ContinuousOn (polygonLog v) (polygonTrace v)ᶜ := by
  unfold polygonLog
  apply continuousOn_finsetSum
  intro i _
  exact (continuousOn_edgeLog _ _).mono
    (fun _ hz hzseg => hz (mem_iUnion.mpr ⟨i, hzseg⟩))

theorem exp_polygonLog_eq_one {n : ℕ} {v : Fin (n + 1) → ℂ}
    (hloop : v 0 = v (Fin.last n)) {p : ℂ} (hp : p ∉ polygonTrace v) :
    Complex.exp (polygonLog v p) = 1 := by
  by_cases hn : 0 < n
  · have hoff (i : Fin n) : p ∉ segment ℝ (v i.castSucc) (v i.succ) :=
      fun h => hp (mem_iUnion.mpr ⟨i, h⟩)
    let q (j : Fin (n + 1)) := v j - p
    have hq₁ (i : Fin n) : q i.castSucc ≠ 0 := sub_ne_zero.mpr
      (fun h => hoff i (h ▸ left_mem_segment ℝ (v i.castSucc) (v i.succ)))
    have hq₂ (i : Fin n) : q i.succ ≠ 0 := sub_ne_zero.mpr
      (fun h => hoff i (h ▸ right_mem_segment ℝ (v i.castSucc) (v i.succ)))
    have hq0 : q 0 ≠ 0 := hq₁ ⟨0, hn⟩
    have hprod : (∏ i : Fin n, q i.succ) = ∏ i : Fin n, q i.castSucc := by
      apply mul_left_cancel₀ hq0
      calc
        _ = ∏ j : Fin (n + 1), q j := (Fin.prod_univ_succ q).symm
        _ = _ := by rw [Fin.prod_univ_castSucc, ← show q 0 = q (Fin.last n) from congrArg (· - p) hloop,
          mul_comm]
    rw [polygonLog, Complex.exp_sum]
    calc
      _ = ∏ i : Fin n, q i.succ / q i.castSucc :=
        Finset.prod_congr rfl (fun i _ => Complex.exp_log (div_ne_zero (hq₂ i) (hq₁ i)))
      _ = 1 := by
        rw [Finset.prod_div_distrib, hprod, div_self (Finset.prod_ne_zero_iff.mpr fun i _ => hq₁ i)]
  · have he : n = 0 := by omega
    subst n
    simp [polygonLog]

/-- On a preconnected subset disjoint from the polygon, all winding
increments coincide. -/
theorem polygonLog_eq_on_preconnected {n : ℕ} {v : Fin (n + 1) → ℂ}
    (hloop : v 0 = v (Fin.last n)) {S : Set ℂ} (hS : IsPreconnected S)
    (hdis : S ⊆ (polygonTrace v)ᶜ) {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) :
    polygonLog v y = polygonLog v x := by
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  let lift (z : S) := polygonLog v z.val
  let exp (z : ℂ) : {w : ℂ // w ≠ 0} := ⟨Complex.exp z, Complex.exp_ne_zero z⟩
  have hc : Continuous lift := ((continuousOn_polygonLog v).mono hdis).domRestrict
  have heq : exp ∘ lift = exp ∘ (fun _ : S => polygonLog v x) := by
    funext z
    apply Subtype.ext
    change Complex.exp (polygonLog v z.val) = Complex.exp (polygonLog v x)
    rw [exp_polygonLog_eq_one hloop (hdis z.property), exp_polygonLog_eq_one hloop (hdis hx)]
  have h := Complex.isCoveringMap_exp.eq_of_comp_eq hc continuous_const heq ⟨x, hx⟩ rfl
  exact congrFun h ⟨y, hy⟩

/-- A trace that distinguishes the two connected sides by winding must
contain every frontier point approached from both sides. -/
theorem frontier_eq_polygonTrace_of_winding {n : ℕ} {v : Fin (n + 1) → ℂ}
    (hloop : v 0 = v (Fin.last n)) {V E : Set ℂ} (hV : IsOpen V)
    (hpV : IsPreconnected V) (hpE : IsPreconnected E)
    (htrace : polygonTrace v ⊆ frontier V) (hE : E ⊆ (frontier V)ᶜ)
    (happroach : frontier V ⊆ closure E) {x y : ℂ} (hx : x ∈ V) (hy : y ∈ E)
    (hwind : polygonLog v x ≠ polygonLog v y) : frontier V = polygonTrace v := by
  apply subset_antisymm _ htrace
  intro z hz
  by_contra hoff
  have hVC : V ⊆ (polygonTrace v)ᶜ :=
    fun _ hu hc => disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hV) (htrace hc) hu
  have hEC : E ⊆ (polygonTrace v)ᶜ := hE.trans (compl_subset_compl.mpr htrace)
  have hcV : z ∈ closure V := frontier_subset_closure hz
  have hcE : z ∈ closure E := happroach hz
  have hzval {S : Set ℂ} (hS : IsPreconnected S) (hsub : S ⊆ (polygonTrace v)ᶜ)
      (hzS : z ∈ closure S) {a : ℂ} (ha : a ∈ S) : polygonLog v z = polygonLog v a := by
    have : NeBot (𝓝[S] z) := mem_closure_iff_nhdsWithin_neBot.mp hzS
    have he : (fun _ : ℂ => polygonLog v a) =ᶠ[𝓝[S] z] polygonLog v :=
      eventually_mem_nhdsWithin.mono (fun _ hb => (polygonLog_eq_on_preconnected hloop hS hsub ha hb).symm)
    exact tendsto_nhds_unique (((continuousOn_polygonLog v) z hoff).mono hsub)
      (tendsto_const_nhds.congr' he)
  exact hwind ((hzval hpV hVC hcV hx).symm.trans (hzval hpE hEC hcE hy))

/-- The line through the midpoint of an oriented edge, perpendicular to it. -/
def edgeTransverse (a b : ℂ) (t : ℝ) : ℂ :=
  a + (b - a) * ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)

theorem continuous_edgeTransverse (a b : ℂ) : Continuous (edgeTransverse a b) := by
  unfold edgeTransverse
  fun_prop

theorem edgeTransverse_zero_mem_openSegment (a b : ℂ) :
    edgeTransverse a b 0 ∈ openSegment ℝ a b := by
  have h : edgeTransverse a b 0 = AffineMap.lineMap (k := ℝ) a b (1 / 2 : ℝ) := by
    unfold edgeTransverse
    rw [AffineMap.lineMap_apply_module]
    simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
      Complex.ofReal_sub, Complex.ofReal_zero, zero_mul, add_zero]
    ring
  rw [h, openSegment_eq_image_lineMap]
  exact mem_image_of_mem _ (by norm_num : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1)

theorem edgeTransverse_notMem_segment {a b : ℂ} (hab : a ≠ b) {t : ℝ} (ht : t ≠ 0) :
    edgeTransverse a b t ∉ segment ℝ a b := by
  rw [segment_eq_image_lineMap]
  rintro ⟨s, _, hs⟩
  have hline : AffineMap.lineMap (k := ℝ) a b s = a + (b - a) * (s : ℂ) := by
    rw [AffineMap.lineMap_apply_module, Complex.real_smul, Complex.real_smul,
      Complex.ofReal_sub, Complex.ofReal_one]
    ring
  rw [hline, edgeTransverse] at hs
  have heq := mul_left_cancel₀ (sub_ne_zero.mpr hab.symm) (add_left_cancel hs)
  have him := congrArg Complex.im heq
  exact ht (by simpa [Complex.mul_im] using him.symm)

/-- A finite union of closed edges is locally a single segment at an edge
midpoint missed by the other edges. Both transverse half-lines leave the union. -/
theorem eventually_edgeTransverse_notMem_finite_union {ι : Type*} {s : Finset ι}
    (A : ι → Set ℂ) (hclosed : ∀ j ∈ s, IsClosed (A j))
    {i : ι} {a b : ℂ} (hab : a ≠ b) (hAi : A i ⊆ segment ℝ a b)
    (hmiss : ∀ j ∈ s, j ≠ i → edgeTransverse a b 0 ∉ A j) :
    (∀ᶠ t : ℝ in 𝓝[>] 0, edgeTransverse a b t ∉ ⋃ j ∈ s, A j) ∧
    (∀ᶠ t : ℝ in 𝓝[<] 0, edgeTransverse a b t ∉ ⋃ j ∈ s, A j) := by
  classical
  let rest := ⋃ j ∈ s.erase i, A j
  have hrest : IsClosed rest := (s.erase i).finite_toSet.isClosed_biUnion
    (fun j hj => hclosed j (Finset.mem_erase.mp hj).2)
  have hm : edgeTransverse a b 0 ∉ rest := by
    intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    obtain ⟨hjs, hja⟩ := mem_iUnion.mp hj
    exact hmiss j (Finset.mem_erase.mp hjs).2 (Finset.mem_erase.mp hjs).1 hja
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, edgeTransverse a b t ∉ rest :=
    (continuous_edgeTransverse a b).continuousAt.eventually (hrest.isOpen_compl.mem_nhds hm)
  have off (t : ℝ) (ht : t ≠ 0) (htr : edgeTransverse a b t ∉ rest) :
      edgeTransverse a b t ∉ ⋃ j ∈ s, A j := by
    intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    obtain ⟨hjs, hja⟩ := mem_iUnion.mp hj
    by_cases heq : j = i
    · subst j
      exact edgeTransverse_notMem_segment hab ht (hAi hja)
    · exact htr (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨Finset.mem_erase.mpr ⟨heq, hjs⟩, hja⟩⟩)
  constructor
  · filter_upwards [self_mem_nhdsWithin, hnear.filter_mono nhdsWithin_le_nhds] with t ht hf
    exact off t (ne_of_gt ht) hf
  · filter_upwards [self_mem_nhdsWithin, hnear.filter_mono nhdsWithin_le_nhds] with t ht hf
    exact off t (ne_of_lt ht) hf

private def transverseQuotient (t : ℝ) : ℂ :=
  ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) / (-1 / 2 - (t : ℂ) * Complex.I)

private theorem edgeTransverse_quotient {a b : ℂ} (hab : a ≠ b) (t : ℝ) :
    (b - edgeTransverse a b t) / (a - edgeTransverse a b t) = transverseQuotient t := by
  unfold edgeTransverse transverseQuotient
  rw [show b - (a + (b - a) * ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) =
    (b - a) * ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) by ring]
  rw [show a - (a + (b - a) * ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) =
    (b - a) * ((-1 / 2 : ℂ) - (t : ℂ) * Complex.I) by ring]
  exact mul_div_mul_left _ _ (sub_ne_zero.mpr hab.symm)

private theorem transverseQuotient_zero : transverseQuotient 0 = -1 := by
  norm_num [transverseQuotient]

private theorem transverseQuotient_im (t : ℝ) :
    (transverseQuotient t).im = t / ((1 / 2 : ℝ) ^ 2 + t ^ 2) := by
  unfold transverseQuotient
  rw [Complex.div_im]
  simp [Complex.mul_im, Complex.mul_re, Complex.normSq_apply]
  ring

private theorem continuousAt_transverseQuotient : ContinuousAt transverseQuotient 0 := by
  unfold transverseQuotient
  apply ContinuousAt.div (by fun_prop) (by fun_prop)
  norm_num

private theorem tendsto_transverse_edgeLog_pos {a b : ℂ} (hab : a ≠ b) :
    Tendsto (fun t => (edgeLog (edgeTransverse a b t) a b).im)
      (𝓝[>] (0 : ℝ)) (𝓝 Real.pi) := by
  have h := continuousAt_transverseQuotient.continuousWithinAt (s := Ioi (0 : ℝ))
  have hmap : MapsTo transverseQuotient (Ioi (0 : ℝ)) {z : ℂ | 0 ≤ z.im} := fun t ht => by
    rw [mem_ofPred, transverseQuotient_im]
    exact div_nonneg ht.le (by positivity)
  have ht := h.tendsto_nhdsWithin hmap
  rw [transverseQuotient_zero] at ht
  have harg := Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
    (z := (-1 : ℂ)) (by norm_num) (by simp)
  simpa only [Function.comp_def, edgeLog, Complex.log_im, edgeTransverse_quotient hab]
    using harg.comp ht

private theorem tendsto_transverse_edgeLog_neg {a b : ℂ} (hab : a ≠ b) :
    Tendsto (fun t => (edgeLog (edgeTransverse a b t) a b).im)
      (𝓝[<] (0 : ℝ)) (𝓝 (-Real.pi)) := by
  have h := continuousAt_transverseQuotient.continuousWithinAt (s := Iio (0 : ℝ))
  have hmap : MapsTo transverseQuotient (Iio (0 : ℝ)) {z : ℂ | z.im < 0} := fun t ht => by
    rw [mem_ofPred, transverseQuotient_im]
    exact div_neg_of_neg_of_pos ht (by positivity)
  have ht := h.tendsto_nhdsWithin hmap
  rw [transverseQuotient_zero] at ht
  have harg := Complex.tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero
    (z := (-1 : ℂ)) (by norm_num) (by simp)
  simpa only [Function.comp_def, edgeLog, Complex.log_im, edgeTransverse_quotient hab]
    using harg.comp ht

/-- At an interior edge midpoint away from the other edges, the imaginary
part of the polygon's log sum has transverse limits differing by `2π`. -/
theorem polygonLog_transverse_jump {n : ℕ} (v : Fin (n + 1) → ℂ) (i : Fin n)
    (hne : v i.castSucc ≠ v i.succ)
    (hoff : ∀ j : Fin n, j ≠ i →
      edgeTransverse (v i.castSucc) (v i.succ) 0 ∉ segment ℝ (v j.castSucc) (v j.succ)) :
    ∃ k : ℝ,
      Tendsto (fun t => (polygonLog v (edgeTransverse (v i.castSucc) (v i.succ) t)).im)
        (𝓝[>] (0 : ℝ)) (𝓝 (k + Real.pi)) ∧
      Tendsto (fun t => (polygonLog v (edgeTransverse (v i.castSucc) (v i.succ) t)).im)
        (𝓝[<] (0 : ℝ)) (𝓝 (k - Real.pi)) := by
  classical
  let q := edgeTransverse (v i.castSucc) (v i.succ)
  let f (t : ℝ) : ℂ := ∑ j ∈ Finset.univ.erase i, edgeLog (q t) (v j.castSucc) (v j.succ)
  have hc : ContinuousAt f 0 := by
    apply tendsto_finsetSum
    intro j hj
    have hn := (Finset.mem_erase.mp hj).1
    have hcont := continuousOn_edgeLog (v j.castSucc) (v j.succ)
    have ho : IsOpen (segment ℝ (v j.castSucc) (v j.succ))ᶜ :=
      (isClosed_complex_segment _ _).isOpen_compl
    exact ((hcont.continuousAt (ho.mem_nhds (hoff j hn))).comp
      (continuous_edgeTransverse _ _).continuousAt).tendsto
  have hsplit (t : ℝ) :
      (polygonLog v (q t)).im = (f t).im + (edgeLog (q t) (v i.castSucc) (v i.succ)).im := by
    rw [polygonLog, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), Complex.add_im]
  have him : ContinuousAt (fun t => (f t).im) 0 := Complex.continuous_im.continuousAt.comp hc
  refine ⟨(f 0).im, ?_, ?_⟩
  · exact (him.continuousWithinAt.tendsto.add (tendsto_transverse_edgeLog_pos hne)).congr'
      (Eventually.of_forall (fun t => (hsplit t).symm))
  · rw [sub_eq_add_neg]
    exact (him.continuousWithinAt.tendsto.add (tendsto_transverse_edgeLog_neg hne)).congr'
      (Eventually.of_forall (fun t => (hsplit t).symm))

/-- If a transverse line through one cycle edge leaves the frontier on
both sides, that cycle fills the entire boundary of the enclosed region. -/
theorem frontier_eq_polygonTrace_of_transverse {n : ℕ} {v : Fin (n + 1) → ℂ}
    (hloop : v 0 = v (Fin.last n)) {V E : Set ℂ} (hV : IsOpen V)
    (hpV : IsConnected V) (hpE : IsConnected E)
    (htrace : polygonTrace v ⊆ frontier V) (hE : E ⊆ (frontier V)ᶜ)
    (happroach : frontier V ⊆ closure E) (hcover : (frontier V)ᶜ ⊆ V ∪ E)
    (i : Fin n) (hne : v i.castSucc ≠ v i.succ)
    (hoff : ∀ j : Fin n, j ≠ i →
      edgeTransverse (v i.castSucc) (v i.succ) 0 ∉ segment ℝ (v j.castSucc) (v j.succ))
    (hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, edgeTransverse (v i.castSucc) (v i.succ) t ∉ frontier V)
    (hneg : ∀ᶠ t : ℝ in 𝓝[<] 0, edgeTransverse (v i.castSucc) (v i.succ) t ∉ frontier V) :
    frontier V = polygonTrace v := by
  obtain ⟨x, hx⟩ := hpV.nonempty
  obtain ⟨y, hy⟩ := hpE.nonempty
  apply frontier_eq_polygonTrace_of_winding hloop hV hpV.isPreconnected hpE.isPreconnected
    htrace hE happroach hx hy
  intro heq
  have hconst (z : ℂ) (hz : z ∉ frontier V) : polygonLog v z = polygonLog v x := by
    rcases hcover hz with hzV | hzE
    · exact polygonLog_eq_on_preconnected hloop hpV.isPreconnected
        (fun _ hu hc => disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hV) (htrace hc) hu) hx hzV
    · rw [heq]
      exact polygonLog_eq_on_preconnected hloop hpE.isPreconnected
        (hE.trans (compl_subset_compl.mpr htrace)) hy hzE
  let g (t : ℝ) := (polygonLog v (edgeTransverse (v i.castSucc) (v i.succ) t)).im
  have htpos : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (polygonLog v x).im) :=
    tendsto_const_nhds.congr' (hpos.mono (fun t ht => (congrArg Complex.im (hconst _ ht)).symm))
  have htneg : Tendsto g (𝓝[<] (0 : ℝ)) (𝓝 (polygonLog v x).im) :=
    tendsto_const_nhds.congr' (hneg.mono (fun t ht => (congrArg Complex.im (hconst _ ht)).symm))
  obtain ⟨k, hkpos, hkneg⟩ := polygonLog_transverse_jump v i hne hoff
  have h₁ := tendsto_nhds_unique htpos hkpos
  have h₂ := tendsto_nhds_unique htneg hkneg
  linarith [Real.pi_pos]

end

end Mo510489
end BundlePart027


/- Source module: Mo510489.PolygonOuterBoundary -/
section BundlePart028



/-!
# The polygonal boundary of the filled enclosure

At an interior point of one graph edge, the entire frontier agrees locally
with that edge. The jump of winding across it distinguishes the connected
interior and exterior and forces the graph cycle to cover the frontier.
-/

namespace Mo510489

open Set
open OMA.S_mo_510489

noncomputable section

private theorem point_off_grid_of_mem_openSegment {L : Fin 2 → Finset ℝ}
    {a b x : Plane} (he : IsGridEdge L a b) (hx : x ∈ openSegment ℝ a b) :
    x ∉ gridVertices L := by
  obtain ⟨_, _, i, hi, _, hgap⟩ := he
  rw [openSegment_eq_image_lineMap] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  intro hg
  apply hgap _ (hg i)
  change (AffineMap.lineMap (k := ℝ) a b t) i ∈ Ioo (a i) (b i)
  rw [AffineMap.lineMap_apply_module]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact ⟨by nlinarith only [mul_pos ht.1 (sub_pos.mpr hi)],
    by nlinarith only [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr hi)]⟩

/-- Every cycle of a grid frontier separating a connected open interior
from a connected open exterior traces the entire boundary. -/
theorem frontierCycle_covers_frontier {L : Fin 2 → Finset ℝ} {edges : Finset (Plane × Plane)}
    (hedges : ∀ e ∈ edges, (e.1 = e.2 ∧ e.1 ∈ gridVertices L) ∨ IsGridEdge L e.1 e.2)
    {V : Set Plane} (ho : IsOpen V) (hcon : IsConnected V) (hext : IsConnected (closure V)ᶜ)
    (hregular : closure (closure V)ᶜ = Vᶜ) (hF : frontier V = ⋃ e ∈ edges, segment ℝ e.1 e.2)
    {p : frontierVertices edges} {w : (frontierGraph edges).Walk p p} (hw : w.IsCycle) :
    ∃ (γ : Curve) (m : ℕ) (t : Fin (m + 1) → ℝ),
      3 ≤ m ∧ StrictMono t ∧ t 0 = 0 ∧ t (Fin.last m) = 1 ∧
      ContinuousOn γ interval ∧ InjOn γ (Ico 0 1) ∧ γ 0 = γ 1 ∧ γ '' interval = frontier V ∧
      ∀ i : Fin m, MapsTo γ (Icc (t i.castSucc) (t i.succ))
        (segment ℝ (γ (t i.castSucc)) (γ (t i.succ))) := by
  obtain ⟨v, hm, hloop, hinj, hv, he, hdis⟩ := frontierCycle_indexed_segments hedges hF hw
  let e := Complex.orthonormalBasisOneI.repr.symm.toHomeomorph
  let aff := Complex.orthonormalBasisOneI.repr.symm.toLinearEquiv.toAffineEquiv.toAffineMap
  let z := e ∘ v
  let U := e '' V
  let E := (closure U)ᶜ
  let A (f : Plane × Plane) := e '' segment ℝ f.1 f.2
  have hs (a b : Plane) : e '' segment ℝ a b = segment ℝ (e a) (e b) :=
    image_segment ℝ aff a b
  have hs' (a b : Plane) : e '' openSegment ℝ a b = openSegment ℝ (e a) (e b) :=
    image_openSegment ℝ aff a b
  have hU : IsOpen U := e.isOpenMap V ho
  have hcu : IsConnected U := hcon.image e e.continuous.continuousOn
  have hEimage : E = e '' (closure V)ᶜ := by
    change (closure (e '' V))ᶜ = _
    rw [e.image_compl, e.image_closure]
  have hcE : IsConnected E := hEimage.symm ▸ hext.image e e.continuous.continuousOn
  have huF : frontier U = ⋃ f ∈ edges, A f := by
    change frontier (e '' V) = _
    rw [← e.image_frontier, hF, image_iUnion]
    exact iUnion_congr (fun _ => image_iUnion)
  have hc : polygonTrace z = e '' (⋃ i : Fin w.length, segment ℝ (v i.castSucc) (v i.succ)) := by
    rw [polygonTrace, image_iUnion]
    exact iUnion_congr (fun i => (hs (v i.castSucc) (v i.succ)).symm)
  have htrace : polygonTrace z ⊆ frontier U := by
    rw [hc, ← e.image_frontier]
    exact image_mono (iUnion_subset fun i => (he i).2)
  have hreg : closure E = Uᶜ := by
    rw [hEimage, ← e.image_closure, hregular, e.image_compl]
  have happroach : frontier U ⊆ closure E := by
    rw [hreg, hU.frontier_eq]
    exact fun _ hz => hz.2
  have hcover : (frontier U)ᶜ ⊆ U ∪ E := by
    intro x hx
    by_cases hu : x ∈ U
    · exact Or.inl hu
    · exact Or.inr (fun hcl => hx (hU.frontier_eq.symm ▸ ⟨hcl, hu⟩))
  let i : Fin w.length := ⟨0, by omega⟩
  let a := z i.castSucc
  let b := z i.succ
  have hab : a ≠ b := fun h => (he i).1 (e.injective h)
  obtain ⟨f, hf, hEdge, hA, hAo⟩ : ∃ f ∈ edges, IsGridEdge L f.1 f.2 ∧
      A f = segment ℝ a b ∧ e '' openSegment ℝ f.1 f.2 = openSegment ℝ a b := by
    have ha := w.adj_getVert_succ i.isLt
    have ha' : (frontierGraph edges).Adj
        (w.getVert i.castSucc.val) (w.getVert i.succ.val) := ha
    have he' : (w.getVert i.castSucc.val).val ≠ (w.getVert i.succ.val).val :=
      fun h => ha'.1 (Subtype.ext h)
    rcases ha'.2 with h | h
    · refine ⟨_, h, (hedges _ h).resolve_left (fun h' => he' h'.1), ?_, ?_⟩
      · simpa only [A, a, b, z, Function.comp_apply, hv] using hs _ _
      · simpa only [a, b, z, Function.comp_apply, hv] using hs' _ _
    · refine ⟨_, h, (hedges _ h).resolve_left (fun h' => he'.symm h'.1), ?_, ?_⟩
      · rw [segment_symm ℝ a b]
        simpa only [A, a, b, z, Function.comp_apply, hv] using hs _ _
      · rw [openSegment_symm ℝ a b]
        simpa only [a, b, z, Function.comp_apply, hv] using hs' _ _
  have hmid := edgeTransverse_zero_mem_openSegment a b
  obtain ⟨x, hx, heq⟩ : edgeTransverse a b 0 ∈ e '' openSegment ℝ f.1 f.2 := hAo.symm ▸ hmid
  have hmiss (j : Plane × Plane) (hj : j ∈ edges) (hn : j ≠ f) :
      edgeTransverse a b 0 ∉ A j := by
    rintro ⟨y, hy, hyq⟩
    have hxy := e.injective (heq.trans hyq.symm)
    subst y
    rcases hedges j hj with ⟨hjend, hjgrid⟩ | hjgrid
    · rw [← hjend, segment_same] at hy
      exact point_off_grid_of_mem_openSegment hEdge hx ((mem_singleton_iff.mp hy).symm ▸ hjgrid)
    · exact disjoint_left.mp (hEdge.disjoint_openSegment hjgrid (Ne.symm hn)) hx hy
  have hclosed (j : Plane × Plane) (_ : j ∈ edges) : IsClosed (A j) := by
    change IsClosed (e '' segment ℝ j.1 j.2)
    rw [hs]
    exact isClosed_complex_segment _ _
  obtain ⟨hpos, hneg⟩ := eventually_edgeTransverse_notMem_finite_union A hclosed hab hA.subset hmiss
  have hoff (j : Fin w.length) (hn : j ≠ i) :
      edgeTransverse a b 0 ∉ segment ℝ (z j.castSucc) (z j.succ) := by
    intro h
    have hm' : edgeTransverse a b 0 ∈ e '' openSegment ℝ (v i.castSucc) (v i.succ) := by
      rw [hs']
      exact hmid
    change edgeTransverse a b 0 ∈ segment ℝ (e (v j.castSucc)) (e (v j.succ)) at h
    rw [← hs] at h
    obtain ⟨u, hu, he'⟩ := hm'
    obtain ⟨q, hq, hq'⟩ := h
    exact disjoint_left.mp (hdis i j (Ne.symm hn)) hu (e.injective (he'.trans hq'.symm) ▸ hq)
  have hout : frontier U = polygonTrace z :=
    frontier_eq_polygonTrace_of_transverse (congrArg e hloop) hU hcu hcE htrace
      (compl_subset_compl.mpr frontier_subset_closure) happroach hcover i hab hoff
      (huF.symm ▸ hpos) (huF.symm ▸ hneg)
  have hwhole := e.injective.image_injective ((e.image_frontier V).trans (hout.trans hc))
  obtain ⟨γ, t, ht, ht0, ht1, hg, hi, hl, hvtx, himages, himage⟩ :=
    exists_polygon_parametrization (by omega) v hloop hinj (fun i => (he i).1) hdis
  refine ⟨γ, w.length, t, hm, ht, ht0, ht1, hg, hi, hl, himage.trans hwhole.symm, ?_⟩
  intro j u hu
  rw [hvtx, hvtx, ← himages]
  exact mem_image_of_mem _ hu

/-- Compact subsets of the original domain admit filled enclosures with an
entire boundary parametrized by a single simple polygonal loop. -/
theorem exists_relativelyCompact_simple_polygon_boundary
    {U K : Set Plane} (hU : IsOpen U) (hsc : OMA.S_mo_510489.IsSimplyConnected U)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ V : Set Plane, IsOpen V ∧ K ⊆ V ∧ IsCompact (closure V) ∧ closure V ⊆ U ∧
      IsConnected V ∧ IsConnected Vᶜ ∧
      ∃ (γ : Curve) (m : ℕ) (t : Fin (m + 1) → ℝ),
        3 ≤ m ∧ StrictMono t ∧ t 0 = 0 ∧ t (Fin.last m) = 1 ∧
        ContinuousOn γ interval ∧ InjOn γ (Ico 0 1) ∧ γ 0 = γ 1 ∧ γ '' interval = frontier V ∧
        ∀ i : Fin m, MapsTo γ (Icc (t i.castSucc) (t i.succ))
          (segment ℝ (γ (t i.castSucc)) (γ (t i.succ))) := by
  obtain ⟨V, _, _, ho, hKV, hVc, hVU, hcon, hext, hreg, hedges, hF, _, _, _, hw⟩ :=
    exists_relativelyCompact_cycle_frontier_enclosure hU hsc hK hKU
  exact ⟨V, ho, hKV, hVc, hVU, hcon, hreg ▸ hext.closure,
    frontierCycle_covers_frontier hedges ho hcon hext hreg hF hw⟩

end
end Mo510489
end BundlePart028

theorem OMA.solution : OMA.R_mo_510489_R2_H2_R1_H1_R1.H1 := by
  intro U ho hs K hc hsub
  exact Mo510489.exists_relativelyCompact_simple_polygon_boundary ho hs hc hsub
