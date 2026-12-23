import OMAReductions.R_Margulis_conjecture_1_1_R1
import Mathlib

/-!
# Isolation near a compact diagonal orbit

The arithmetic application is the classical isolation phenomenon of
Cassels and Swinnerton-Dyer. See Einsiedler, Lindenstrauss, Michel and
Venkatesh, Distribution of periodic torus orbits on homogeneous spaces,
https://www.ma.huji.ac.il/~elon/Publications/ELMV1.pdf#page=27 .

We prove a more general local statement for continuous SL(n, ℝ) actions
on Hausdorff spaces. A forbidden diagonal multiplicity pattern makes
stabilizer ratios dense. Renormalization of nondiagonal perturbations
would then put a whole shear ray in the closed invariant set.
The lattice case uses the characteristic polynomial derivative to rule
out the multiplicity pattern, and integral points in open cones to
prove escape along each of the shear rays.
-/

namespace Isolation
open Matrix Matrix.SpecialLinearGroup Set Filter
open scoped MatrixGroups Topology
noncomputable section

abbrev G (n : ℕ) := SL(n, ℝ)
abbrev D (n : ℕ) := diagonalSubgroup (Fin n) ℝ
abbrev Γ (n : ℕ) := Subgroup.map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ))
  (⊤ : Subgroup SL(n, ℤ))
abbrev X (n : ℕ) := G n ⧸ Γ n

variable {n : ℕ}

def diag (d : D n) (i : Fin n) : ℝ := d.val.val i i

lemma diag_mk (f : Fin n → ℝ) (hf : ∏ i, f i = 1) :
    ∃ d : D n, d.val.val = Matrix.diagonal f := by
  have hn : ∀ i, f i ≠ 0 := by
    intro i hi
    have h := Finset.prod_eq_zero (Finset.mem_univ i) hi
    exact one_ne_zero (hf.symm.trans h)
  let g : G n := ⟨Matrix.diagonal f, by rwa [det_diagonal]⟩
  have hg : g ∈ D n := by
    refine ⟨(fun i => Units.mk0 (f i) (hn i)), Subgroup.mem_top _, ?_⟩
    apply Units.ext
    rfl
  exact ⟨⟨g,hg⟩,rfl⟩

lemma diagonal_eq (d : D n) : d.val.val = Matrix.diagonal (diag d) := by
  obtain ⟨f,_,hf⟩ := d.property
  have he : Matrix.diagonal (fun i => (f i : ℝ)) = d.val.val :=
    congrArg (fun g : GeneralLinearGroup (Fin n) ℝ => g.val) hf
  rw [← he]
  congr 1
  ext i
  simp [diag, ← he]

lemma diag_mul (d e : D n) (i : Fin n) : diag (d*e) i = diag d i * diag e i := by
  change (d.val.val * e.val.val) i i = _
  rw [diagonal_eq d, diagonal_mul]
  rfl

lemma diag_one (i : Fin n) : diag (1 : D n) i = 1 := by
  change (1 : Matrix (Fin n) (Fin n) ℝ) i i = 1
  simp

lemma diag_ne (d : D n) (i : Fin n) : diag d i ≠ 0 := by
  have h : diag d i * diag d⁻¹ i = 1 := by rw [← diag_mul, mul_inv_cancel, diag_one]
  exact left_ne_zero_of_mul_eq_one h

lemma diag_inv (d : D n) (i : Fin n) : diag d⁻¹ i = (diag d i)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← diag_mul, inv_mul_cancel, diag_one]

end
end Isolation

namespace Isolation
open Matrix Matrix.SpecialLinearGroup Set Filter
open scoped MatrixGroups Topology
noncomputable section

theorem sigmaG (n : ℕ) : SigmaCompactSpace (G n) :=
  by
    have : SigmaCompactSpace (Matrix (Fin n) (Fin n) ℝ) :=
      inferInstanceAs (SigmaCompactSpace (Fin n → Fin n → ℝ))
    exact Matrix.SpecialLinearGroup.isClosedEmbedding_val.sigmaCompactSpace

theorem closedD (n : ℕ) : IsClosed (D n : Set (G n)) := by
  have hv : Continuous (fun g : G n => g.val) :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.continuous
  have he : (D n : Set (G n)) =
      {g : G n | g.val = Matrix.diagonal (fun i => g.val i i)} := by
    ext g
    change g ∈ D n ↔ g.val = Matrix.diagonal (fun i => g.val i i)
    refine ⟨fun h => diagonal_eq ⟨g,h⟩, ?_⟩
    intro h
    have hp : ∏ i, g.val i i = 1 := by
      rw [← det_diagonal, ← h]
      exact g.property
    obtain ⟨d,hd⟩ := diag_mk _ hp
    have eq : d.val = g := Subtype.ext (hd.trans h.symm)
    exact eq ▸ d.property
  rw [he]
  exact isClosed_eq hv (continuous_pi fun i => hv.matrix_elem i i).matrix_diagonal

theorem sigmaD (n : ℕ) : SigmaCompactSpace (D n) := by
  have := sigmaG n
  exact (closedD n).sigmaCompactSpace

end
end Isolation

namespace Isolation
open Matrix Matrix.SpecialLinearGroup Set Filter
open scoped MatrixGroups Topology
noncomputable section

variable {n : ℕ}

def dominant (a b : Fin n) (t : ℝ) (g : G n) : Prop :=
  a ≠ b ∧ 0 < |g.val a b| ∧ g.val a b = t * |g.val a b| ∧
  ∀ i j, i ≠ j → |g.val i j| ≤ |g.val a b|

lemma entry_zero (g : G n) (h : ∀ i j, i ≠ j → g.val i j = 0) : g ∈ D n := by
  have he : g.val = diagonal (fun i => g.val i i) := by
    ext i j
    by_cases hi : i = j
    · simp [hi]
    · simp [hi, h i j hi]
  have hp : ∏ i, g.val i i = 1 := by
    rw [← det_diagonal, ← he]
    exact g.property
  obtain ⟨d,hd⟩ := diag_mk _ hp
  have eq : d.val = g := Subtype.ext (hd.trans he.symm)
  exact eq ▸ d.property

lemma select_entry (g : G n) (hg : g ∉ D n) :
    ∃ a b : Fin n, ∃ c : Bool, dominant a b (if c then 1 else -1) g := by
  have hn : ¬ ∀ i j, i ≠ j → g.val i j = 0 := fun h => hg (entry_zero g h)
  push Not at hn
  obtain ⟨i,j,hij,hgij⟩ := hn
  let S := Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)
  have hp : (i,j) ∈ S := by simp [S,hij]
  obtain ⟨⟨a,b⟩,hab,hm⟩ := Finset.exists_max_image S
    (fun p => |g.val p.1 p.2|) ⟨_,hp⟩
  have hmax (u v : Fin n) (h : u ≠ v) : |g.val u v| ≤ |g.val a b| :=
    hm (u,v) (by simp [S,h])
  have hne : 0 < |g.val a b| := lt_of_lt_of_le (abs_pos.mpr hgij) (hmax i j hij)
  have h : a ≠ b := (Finset.mem_filter.mp hab).2
  rcases le_total 0 (g.val a b) with hsign | hsign
  · exact ⟨a,b,true,h,hne,by simp [abs_of_nonneg hsign],hmax⟩
  · exact ⟨a,b,false,h,hne,by simp [abs_of_nonpos hsign],hmax⟩

lemma select_sequence {S : Set (G n)} (hS : ∀ g ∈ S, g ∉ D n)
    (ha : 1 ∈ closure S) :
    ∃ (a b : Fin n) (t : ℝ) (g : ℕ → G n),
      t ≠ 0 ∧ (∀ k, g k ∈ S ∧ dominant a b t (g k)) ∧ Tendsto g atTop (𝓝 1) := by
  let F (a b : Fin n) (c : Bool) := {g ∈ S | dominant a b (if c then 1 else -1) g}
  have hs : S ⊆ ⋃ a, ⋃ b, ⋃ c, F a b c := by
    intro g hg
    obtain ⟨a,b,c,hc⟩ := select_entry g (hS g hg)
    exact mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨b,mem_iUnion.mpr ⟨c,hg,hc⟩⟩⟩
  have h := closure_mono hs ha
  simp only [closure_iUnion_of_finite, mem_iUnion] at h
  obtain ⟨a,b,c,h⟩ := h
  have : FirstCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (FirstCountableTopology (Fin n → Fin n → ℝ))
  have : FirstCountableTopology (G n) :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.firstCountableTopology
  obtain ⟨g,hg,ht⟩ := mem_closure_iff_seq_limit.mp h
  exact ⟨a,b,if c then 1 else -1,g,by split <;> norm_num,hg,ht⟩

lemma diag_conj (d : D n) (g : G n) (i j : Fin n) :
    (d.val * g * d.val⁻¹).val i j = diag d i * g.val i j / diag d j := by
  change ((d.val.val * g.val) * (d⁻¹).val.val) i j = _
  rw [diagonal_eq d, diagonal_eq d⁻¹, mul_diagonal, diagonal_mul, diag_inv,
    div_eq_mul_inv]

def stretch (a b : Fin n) (x : ℝ) (i : Fin n) : ℝ :=
  (if i = a then x⁻¹ else 1) * (if i = b then x else 1)

lemma stretch_d (a b : Fin n) (x : ℝ) (hx : 0 < x) :
    ∃ d : D n, ∀ i, diag d i = stretch a b x i := by
  have hp : ∏ i, stretch a b x i = 1 := by
    unfold stretch
    rw [Finset.prod_mul_distrib]
    simp [hx.ne']
  obtain ⟨d,hd⟩ := diag_mk _ hp
  exact ⟨d,fun i => by simp [diag, hd]⟩

end
end Isolation

namespace Isolation
open Matrix Matrix.SpecialLinearGroup Set Filter
open scoped MatrixGroups Topology
noncomputable section

variable {n : ℕ}

def shear {a b : Fin n} (h : a ≠ b) (t : ℝ) : G n :=
  ⟨1 + Matrix.single a b t, Matrix.det_transvection_of_ne _ _ h t⟩

lemma shear_entry {a b : Fin n} (h : a ≠ b) (t : ℝ) (i j : Fin n) :
    (shear h t).val i j =
      (if i = j then 1 else 0) + (if a = i ∧ b = j then t else 0) := by
  simp only [shear, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]

lemma shear_cont {a b : Fin n} (h : a ≠ b) : Continuous (shear h) := by
  apply Matrix.SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.continuous_iff.mpr
  apply continuous_matrix
  intro i j
  change Continuous (fun t => (shear h t).val i j)
  simp only [shear_entry]
  split_ifs <;> fun_prop

lemma shear_conj {a b : Fin n} (h : a ≠ b) (d : D n) (t : ℝ) :
    d.val * shear h t * d.val⁻¹ = shear h (t * (diag d a / diag d b)) := by
  apply Subtype.ext
  ext i j
  rw [diag_conj, shear_entry, shear_entry]
  by_cases hi : i = j
  · subst j
    have hn : ¬ (a = i ∧ b = i) := fun he => h (he.1.trans he.2.symm)
    simp [hn, diag_ne]
  by_cases hab : a = i ∧ b = j
  · obtain ⟨rfl,rfl⟩ := hab
    simp [hi]
    ring
  simp [hi,hab]

lemma stretch_bounds (a b i : Fin n) {x : ℝ} (hx : 0 < x) (hl : x ≤ 1) :
    x ≤ stretch a b x i ∧ x * stretch a b x i ≤ 1 ∧
      (i ≠ a → stretch a b x i ≤ 1) ∧ (i ≠ b → 1 ≤ stretch a b x i) := by
  have h1 : 1 ≤ x⁻¹ := by rw [one_le_inv₀ hx]; exact hl
  unfold stretch
  split_ifs with hi hj <;> simp_all [hx.ne']
  · exact hl.trans h1
  · exact mul_le_one₀ hl hx.le hl

lemma stretch_small {a b i j : Fin n} (h : ¬ (a = i ∧ b = j))
    {x z : ℝ} (hx : 0 < x) (hl : x ≤ 1) (hz : |z| ≤ x^2) :
    |stretch a b x i * z / stretch a b x j| ≤ x := by
  obtain ⟨ham,hap,hai,_⟩ := stretch_bounds a b i hx hl
  obtain ⟨hbm,_,_,hbj⟩ := stretch_bounds a b j hx hl
  rw [abs_div, abs_mul, abs_of_pos (hx.trans_le ham), abs_of_pos (hx.trans_le hbm),
    div_le_iff₀ (hx.trans_le hbm)]
  apply (mul_le_mul_of_nonneg_left hz (hx.le.trans ham)).trans
  by_cases hi : i = a
  · have hj : j ≠ b := fun hj => h ⟨hi.symm,hj.symm⟩
    calc
      _ = x * (x * stretch a b x i) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hap.trans (hbj hj)) hx.le
  · calc
      _ ≤ 1 * x^2 := mul_le_mul_of_nonneg_right (hai hi) (sq_nonneg x)
      _ ≤ _ := by rw [one_mul, sq]; exact mul_le_mul_of_nonneg_left hbm hx.le

lemma isolate_root {a b : Fin n} {t : ℝ} (g : ℕ → G n)
    (h : ∀ k, dominant a b t (g k)) (ht : Tendsto g atTop (𝓝 1)) :
    ∃ d : ℕ → D n, Tendsto (fun k => (d k).val * g k * (d k).val⁻¹)
      atTop (𝓝 (shear (h 0).1 t)) := by
  have hab := (h 0).1
  have hv : Continuous (fun g : G n => g.val) :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.continuous
  have ha (i j : Fin n) : Tendsto (fun k => (g k).val i j) atTop
      (𝓝 (if i = j then 1 else 0)) := by
    have hz := (hv.matrix_elem i j).continuousAt.tendsto.comp ht
    change Tendsto _ _ (𝓝 ((1 : Matrix (Fin n) (Fin n) ℝ) i j)) at hz
    rwa [Matrix.one_apply] at hz
  let x (k : ℕ) := Real.sqrt |(g k).val a b|
  have hx (k) : 0 < x k := Real.sqrt_pos.2 (h k).2.1
  have he (k) : (x k)^2 = |(g k).val a b| := Real.sq_sqrt (abs_nonneg _)
  have hlim : Tendsto x atTop (𝓝 0) := by
    simpa [x,hab] using (ha a b).abs.sqrt
  choose d hd using fun k => stretch_d a b (x k) (hx k)
  refine ⟨d,?_⟩
  apply Matrix.SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.isInducing.tendsto_nhds_iff.mpr
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  change Tendsto (fun k => ((d k).val * g k * (d k).val⁻¹).val i j)
    atTop (𝓝 ((shear hab t).val i j))
  simp only [diag_conj, shear_entry]
  by_cases hi : i = j
  · subst j
    have hn : ¬ (a = i ∧ b = i) := fun e => hab (e.1.trans e.2.symm)
    simpa [hn, mul_comm (diag _ _), diag_ne] using ha i i
  by_cases heq : a = i ∧ b = j
  · obtain ⟨rfl,rfl⟩ := heq
    simp only [hi, if_false, true_and, if_true, zero_add]
    apply tendsto_const_nhds.congr'
    filter_upwards with k
    simp only [hd, stretch, hab, hab.symm, if_true, if_false, mul_one, one_mul]
    rw [(h k).2.2.1, ← he]
    have := hx k
    field_simp
  simp only [hi, heq, if_false, add_zero]
  have hs : ∀ᶠ k in atTop,
      |diag (d k) i * (g k).val i j / diag (d k) j| ≤ x k := by
    filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with k hk
    rw [hd,hd]
    exact stretch_small heq (hx _) hk.le (by rw [he]; exact (h k).2.2.2 i j hi)
  refine (show Tendsto (fun k => -x k) atTop (𝓝 0) by simpa using hlim.neg).squeeze'
    hlim (hs.mono fun _ hle => (abs_le.mp hle).1) (hs.mono fun _ hle => (abs_le.mp hle).2)

end
end Isolation

namespace Isolation
open Matrix Matrix.SpecialLinearGroup Set Filter
open scoped MatrixGroups Topology
noncomputable section

variable {n : ℕ}

/-- Compactness and openness of the orbit map give repeated visits to a small translate. -/
private lemma repeats {H Y : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [SigmaCompactSpace H] [TopologicalSpace Y] [T2Space Y] [MulAction H Y] [ContinuousSMul H Y]
    (y : Y) (hc : IsCompact (MulAction.orbit H y)) (d : ℕ → H) {U : Set H} (hu : U ∈ 𝓝 1) :
    ∃ k l : ℕ, k < l ∧ ∃ u ∈ U, ∃ v ∈ U,
      ((u⁻¹ * d k)⁻¹ * (v⁻¹ * d l)) • y = y := by
  have : CompactSpace (MulAction.orbit H y) := isCompact_iff_compactSpace.mp hc
  have : ContinuousSMul H (MulAction.orbit H y) :=
    ⟨(continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  let x (k : ℕ) : MulAction.orbit H y := ⟨d k • y, d k, rfl⟩
  obtain ⟨z,hz⟩ := exists_clusterPt_of_compactSpace (Filter.map x atTop)
  have ho : IsOpenMap (fun h : H => h • z) := isOpenMap_smul_of_sigmaCompact _
  have hv : (fun h : H => h • z) '' U ∈ 𝓝 z := by simpa using ho.image_mem_nhds hu
  have hf := mapClusterPt_iff_frequently.mp (show MapClusterPt z atTop x from hz) _ hv
  obtain ⟨k,u,hu',hk⟩ := hf.exists
  obtain ⟨l,⟨v,hv',hl⟩,hkl⟩ := (hf.and_eventually (eventually_gt_atTop k)).exists
  refine ⟨k,l,hkl,u,hu',v,hv',?_⟩
  have he : u • z.val = d k • y := congrArg Subtype.val hk
  have he' : v • z.val = d l • y := congrArg Subtype.val hl
  rw [mul_smul, inv_smul_eq_iff, mul_smul, mul_smul, ← he, ← he',
    inv_smul_smul, inv_smul_smul]

private def gap (d : D n) (i j : Fin n) : ℝ :=
  Real.log (diag d i) - Real.log (diag d j)

private lemma gap_mul (u v : D n) (i j : Fin n) :
    gap (u*v) i j = gap u i j + gap v i j := by
  unfold gap
  rw [diag_mul, diag_mul, Real.log_mul (diag_ne _ _) (diag_ne _ _),
    Real.log_mul (diag_ne _ _) (diag_ne _ _)]
  ring

private lemma gap_one (i j : Fin n) : gap (1 : D n) i j = 0 := by simp [gap,diag_one]

private lemma gap_inv (u : D n) (i j : Fin n) : gap u⁻¹ i j = -gap u i j := by
  unfold gap
  rw [diag_inv, diag_inv, Real.log_inv, Real.log_inv]
  ring

private lemma continuous_gap (i j : Fin n) : Continuous fun d : D n => gap d i j := by
  have he (k : Fin n) : Continuous fun d : D n => diag d k := by
    unfold diag
    fun_prop
  exact ((he i).log (fun d => diag_ne d i)).sub ((he j).log (fun d => diag_ne d j))

private lemma gap_exp (d : D n) (i j : Fin n) :
    Real.exp (2 * gap d i j) = diag (d*d) i / diag (d*d) j := by
  rw [two_mul, ← gap_mul, gap, Real.exp_sub, Real.exp_log_eq_abs (diag_ne _ _),
    Real.exp_log_eq_abs (diag_ne _ _), diag_mul, diag_mul, abs_of_nonneg (mul_self_nonneg _),
    abs_of_nonneg (mul_self_nonneg _)]

private lemma gap_sequence (hn : 3 ≤ n) (f : Fin n → ℕ) :
    ∃ d : ℕ → D n, ∀ k i j, gap (d k) i j = k * ((f i : ℝ) - f j) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  let g (k : ℕ) (i : Fin n) : ℝ := k * (f i : ℝ)
  let h (k : ℕ) (i : Fin n) := g k i - (∑ j, g k j) / n
  have hp (k : ℕ) : ∏ i, Real.exp (h k i) = 1 := by
    unfold h
    rw [← Real.exp_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hn0, sub_self, Real.exp_zero]
  choose d hd using fun k => diag_mk _ (hp k)
  refine ⟨d, fun k i j => ?_⟩
  unfold gap diag
  rw [hd, diagonal_apply_eq, diagonal_apply_eq, Real.log_exp, Real.log_exp]
  unfold h g
  ring

private lemma gap_small (hn : 3 ≤ n) [SigmaCompactSpace (D n)]
    {Y : Type} [TopologicalSpace Y] [T2Space Y] [MulAction (G n) Y] [ContinuousSMul (G n) Y]
    (y : Y) (hc : IsCompact (MulAction.orbit (D n) y))
    (a b : Fin n) (ε : ℝ) (hε : 0 < ε) :
    ∃ d : D n, d • y = y ∧ |gap d a b| < ε ∧
      ∀ i j, i ≠ j → i ≠ a → i ≠ b → gap d i j ≠ 0 := by
  let f (i : Fin n) := if i = b then a.val else i.val
  have hf : f a = f b := by by_cases h : a = b <;> simp [f,h]
  have hn' (i j : Fin n) (hij : i ≠ j) (hi : i ≠ a) (hi' : i ≠ b) : f i ≠ f j := by
    simp [f,hi']
    split <;> omega
  obtain ⟨d,hd⟩ := gap_sequence hn f
  let δ := min ε 1 / 2
  have hδ : 0 < δ := by unfold δ; positivity
  let U := {u : D n | ∀ i j, |gap u i j| < δ}
  have ho : IsOpen U := by
    simp only [U, ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_lt (continuous_gap i j).abs continuous_const
  have hu : U ∈ 𝓝 (1 : D n) := ho.mem_nhds (by simp [U,gap_one,hδ])
  obtain ⟨k,l,hkl,u,hu',v,hv',hs⟩ := repeats y hc d hu
  let w := (u⁻¹ * d k)⁻¹ * (v⁻¹ * d l)
  have he (i j : Fin n) : gap w i j =
      ((l:ℝ)-k) * ((f i:ℝ)-f j) + gap u i j - gap v i j := by
    unfold w
    simp only [gap_mul, gap_inv, hd]
    ring
  have bound (i j : Fin n) : |gap u i j - gap v i j| < min ε 1 :=
    (abs_sub _ _).trans_lt (by
      have hh := add_lt_add (hu' i j) (hv' i j)
      unfold δ at hh
      linarith)
  refine ⟨w,hs,?_,?_⟩
  · rw [he,hf,sub_self,mul_zero,zero_add]
    exact (bound a b).trans_le (min_le_left _ _)
  · intro i j hij hi hi' he'
    have h1 : (1:ℝ) ≤ (l:ℝ) - k := by
      rw [le_sub_iff_add_le]
      exact_mod_cast (show 1+k ≤ l by omega)
    have h2 : (1:ℝ) ≤ |(f i:ℝ)-f j| := by
      rcases lt_or_gt_of_ne (hn' i j hij hi hi') with h|h
      · refine le_trans ?_ (neg_le_abs _)
        rw [neg_sub, le_sub_iff_add_le]
        exact_mod_cast (show 1 + f i ≤ f j by omega)
      · refine le_trans ?_ (le_abs_self _)
        rw [le_sub_iff_add_le]
        exact_mod_cast (show 1 + f j ≤ f i by omega)
    have h3 : (1:ℝ) ≤ |((l:ℝ)-k) * ((f i:ℝ)-f j)| := by
      rw [abs_mul]
      exact one_le_mul_of_one_le_of_one_le (h1.trans (le_abs_self _)) h2
    have h4 : ((l:ℝ)-k) * ((f i:ℝ)-f j) = -(gap u i j - gap v i j) := by
      linarith [he i j]
    rw [h4, abs_neg] at h3
    exact (not_lt_of_ge h3) ((bound i j).trans_le (min_le_right _ _))

/-- If no stabilizer has a unique repeated pair of diagonal entries, each ratio
of stabilizer entries is dense in the positive reals. -/
lemma dense_ratio {n : ℕ} (hn : 3 ≤ n) {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [MulAction (G n) Y] [ContinuousSMul (G n) Y] (y : Y) (hc : IsCompact (MulAction.orbit (D n) y))
    (hr : ∀ d : D n, d • y = y → ∀ a b : Fin n, a ≠ b → diag d a = diag d b →
      ∃ i j, i ≠ j ∧ i ≠ a ∧ i ≠ b ∧ diag d i = diag d j)
    (a b : Fin n) (hab : a ≠ b) (r : ℝ) (hr0 : 0 < r) :
    r ∈ closure {x : ℝ | ∃ d : D n, d • y = y ∧ diag d a / diag d b = x} := by
  have := sigmaD n
  let S : AddSubgroup ℝ := {
    carrier := {x : ℝ | ∃ d : D n, d • y = y ∧ gap d a b = x}
    zero_mem' := ⟨1,one_smul _ _,gap_one _ _⟩
    add_mem' := by
      rintro _ _ ⟨d,hd,rfl⟩ ⟨e,he,rfl⟩
      exact ⟨d*e,by rw [mul_smul,he,hd],gap_mul _ _ _ _⟩
    neg_mem' := by
      rintro _ ⟨d,hd,rfl⟩
      exact ⟨d⁻¹,inv_smul_eq_iff.mpr hd.symm,gap_inv _ _ _⟩ }
  have hd : Dense (S : Set ℝ) := by
    refine S.dense_of_not_isolated_zero fun ε hε => ?_
    obtain ⟨d,hs,hsmall,hrest⟩ := gap_small hn y hc a b ε hε
    have he (i j : Fin n) : gap d i j = 0 ↔ diag (d*d) i = diag (d*d) j := by
      rw [← div_eq_one_iff_eq (diag_ne (d*d) j), ← gap_exp, Real.exp_eq_one_iff]
      simp
    have hne : gap d a b ≠ 0 := by
      intro h
      obtain ⟨i,j,hij,hi,hi',hij'⟩ :=
        hr (d*d) (by rw [mul_smul,hs,hs]) a b hab ((he a b).mp h)
      exact hrest i j hij hi hi' ((he i j).mpr hij')
    have hm : gap d a b ∈ S := ⟨d,hs,rfl⟩
    refine ⟨|gap d a b|,?_,abs_pos.mpr hne,hsmall⟩
    rcases lt_or_gt_of_ne hne with h|h
    · rw [abs_of_neg h]
      exact S.neg_mem hm
    · rw [abs_of_pos h]
      exact hm
  have hm : Set.MapsTo (fun t : ℝ => Real.exp (2*t)) (S : Set ℝ)
      {x : ℝ | ∃ d : D n, d • y = y ∧ diag d a / diag d b = x} := by
    rintro _ ⟨d,hs,rfl⟩
    exact ⟨d*d,by rw [mul_smul,hs,hs],(gap_exp d a b).symm⟩
  have hv := hm.closure (by fun_prop) (hd (Real.log r / 2))
  simpa [mul_div_cancel₀, Real.exp_log hr0] using hv

end
end Isolation

namespace Isolation
open Matrix Matrix.SpecialLinearGroup Set Filter
open scoped MatrixGroups Topology
noncomputable section

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [MulAction (G n) Y] [ContinuousSMul (G n) Y]

omit [T2Space Y] in
/-- Closedness after projecting away the compact orbit coordinate.
No countability or metrizability of the target is needed. -/
lemma closed_hits {K : Set Y} (hk : IsClosed K)
    {C : Set Y} (hc : IsCompact C) :
    IsClosed {g : G n | ∃ z ∈ C, g • z ∈ K} := by
  have : CompactSpace C := isCompact_iff_compactSpace.mp hc
  let f : G n × C → Y := fun p => p.1 • p.2.val
  have hf : Continuous f := continuous_fst.smul (continuous_subtype_val.comp continuous_snd)
  have he : {g : G n | ∃ z ∈ C, g • z ∈ K} = Prod.fst '' (f ⁻¹' K) := by
    ext g
    constructor
    · rintro ⟨z,hz,hgz⟩
      exact ⟨(g,⟨z,hz⟩),hgz,rfl⟩
    · rintro ⟨⟨g,z⟩,hp,rfl⟩
      exact ⟨z.val,z.property,hp⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ (hk.preimage hf)

/-- Local rigidity for continuous actions on Hausdorff spaces.

Only a stabilizer condition and escape along the two rays of each
elementary shear subgroup are required along the compact orbit.
In particular the closed invariant set itself need not be compact. -/
theorem local_rigidity (hn : 3 ≤ n) {K : Set Y} (hk : IsClosed K)
    (hi : ∀ d : D n, ∀ z ∈ K, d • z ∈ K)
    (y : Y) (hc : IsCompact (MulAction.orbit (D n) y))
    (hr : ∀ z ∈ MulAction.orbit (D n) y,
      ∀ d : D n, d • z = z → ∀ a b : Fin n, a ≠ b → diag d a = diag d b →
        ∃ i j, i ≠ j ∧ i ≠ a ∧ i ≠ b ∧ diag d i = diag d j)
    (he : ∀ z ∈ MulAction.orbit (D n) y,
      ∀ (a b : Fin n) (h : a ≠ b) (t : ℝ), t ≠ 0 →
        ∃ r : ℝ, 0 < r ∧ shear h (t*r) • z ∉ K) :
    ∀ᶠ u : G n in 𝓝 1, u • y ∈ K → u ∈ D n := by
  by_contra h
  have hbad : 1 ∈ closure {g : G n | g • y ∈ K ∧ g ∉ D n} := by
    rw [mem_closure_iff_frequently, Filter.Frequently]
    simpa only [Set.mem_ofPred_eq, not_and, not_not] using h
  obtain ⟨a,b,t,g,ht,hg,hlim⟩ := select_sequence (fun _ h => h.2) hbad
  have hab := (hg 0).2.1
  obtain ⟨d,hd⟩ := isolate_root g (fun k => (hg k).2) hlim
  have hu : ∃ z ∈ MulAction.orbit (D n) y, shear hab t • z ∈ K := by
    apply (closed_hits hk hc).mem_of_tendsto hd
    filter_upwards with k
    refine ⟨d k • y, ⟨d k,rfl⟩, ?_⟩
    change ((d k).val * g k * (d k).val⁻¹) • ((d k).val • y) ∈ K
    rw [mul_smul,inv_smul_smul,mul_smul]
    exact hi _ _ (hg k).1.1
  obtain ⟨z,hz,huz⟩ := hu
  obtain ⟨r,hrp,hout⟩ := he z hz a b hab t ht
  have hcz : IsCompact (MulAction.orbit (D n) z) := by
    rw [MulAction.orbit_eq_iff.mpr hz]
    exact hc
  have hcl := dense_ratio hn z hcz (hr z hz) a b hab r hrp
  let F : ℝ → Y := fun x => shear hab (t*x) • z
  have hm : Set.MapsTo F {x : ℝ | ∃ d : D n, d • z = z ∧ diag d a / diag d b = x} K := by
    rintro _ ⟨e,hes,rfl⟩
    unfold F
    rw [← shear_conj, mul_smul, mul_smul]
    have hh : e.val⁻¹ • z = z := inv_smul_eq_iff.mpr hes.symm
    rw [hh]
    exact hi _ _ huz
  have hf : Continuous F :=
    ((shear_cont hab).comp (continuous_const.mul continuous_id)).smul continuous_const
  exact hout (closure_minimal hm (hk.preimage hf) hcl)

end
end Isolation

namespace Isolation
open Matrix Matrix.SpecialLinearGroup Set Filter
open scoped MatrixGroups Topology
noncomputable section

variable {n : ℕ}

lemma close_orbit {n : ℕ} [T2Space (X n)] (g : X n)
    (hg : IsCompact (closure (MulAction.orbit (D n) g)))
    (y : X n) (hy : y ∈ closure (MulAction.orbit (D n) g))
    (hc : IsClosed (MulAction.orbit (D n) y))
    (h : ∀ K : Set (X n), IsCompact K → (∀ d : D n, ∀ z ∈ K, d • z ∈ K) →
      y ∈ K → IsCompact (MulAction.orbit (D n) y) →
      ∀ᶠ u : G n in 𝓝 1, u • y ∈ K → u ∈ D n) :
    g ∈ MulAction.orbit (D n) y := by
  let K := closure (MulAction.orbit (D n) g)
  have hinv (d : D n) (z : X n) (hz : z ∈ K) : d • z ∈ K := by
    have hmap : MapsTo (fun w : X n => d.val • w)
        (MulAction.orbit (D n) g) (MulAction.orbit (D n) g) := by
      rintro _ ⟨e,rfl⟩
      exact ⟨d*e,mul_smul d.val e.val g⟩
    exact hmap.closure (continuous_const_smul _) hz
  have hsub : MulAction.orbit (D n) y ⊆ K := by
    rintro _ ⟨d,rfl⟩
    exact hinv d y hy
  have hev := h K hg hinv hy (hg.of_isClosed_subset hc hsub)
  have ho : IsOpenMap (fun u : G n => u • y) := by
    obtain ⟨A,rfl⟩ := QuotientGroup.mk_surjective y
    exact QuotientGroup.isOpenQuotientMap_mk.isOpenMap.comp (isOpenMap_mul_right A)
  have hcl : (1 : G n) ∈ closure {u : G n | u • y ∈ MulAction.orbit (D n) g} :=
    ho.preimage_closure_subset_closure_preimage (s := MulAction.orbit (D n) g)
      (show (1 : G n) • y ∈ K by rwa [one_smul])
  obtain ⟨u,hu,he⟩ := mem_closure_iff_nhds.mp hcl _ hev
  have hu' : u ∈ D n := hu (subset_closure he)
  obtain ⟨d,hd⟩ := he
  refine ⟨d⁻¹ * (⟨u,hu'⟩ : D n), ?_⟩
  change (d⁻¹ * (⟨u,hu'⟩ : D n)) • y = g
  rw [mul_smul, inv_smul_eq_iff]
  exact hd.symm

end
end Isolation

namespace Isolation
open Matrix Matrix.SpecialLinearGroup Set Filter
open scoped MatrixGroups Topology
noncomputable section
variable {n : ℕ}

instance gammaDiscrete : DiscreteTopology (Γ n) := by
  unfold Γ
  rw [← MonoidHom.range_eq_map]
  infer_instance

instance quotientT2 : T2Space (X n) := by
  let : IsClosed (Γ n : Set (G n)) := Subgroup.isClosed_of_discrete
  exact QuotientGroup.instT2Space

private def integralPoint (z : Fin n → ℤ) : Fin n → ℝ := fun i => (z i : ℝ)

private lemma integralPoint_ne {z : Fin n → ℤ} (h : z ≠ 0) : integralPoint z ≠ 0 := by
  intro he
  apply h
  funext i
  simpa [integralPoint] using congrFun he i

private lemma sl_cancel (A : G n) (v : Fin n → ℝ) :
    (A⁻¹).val *ᵥ (A.val *ᵥ v) = v := by
  have h : (A⁻¹).val * A.val = 1 := congrArg (fun B : G n => B.val) (inv_mul_cancel A)
  rw [mulVec_mulVec, h, one_mulVec]

private lemma sl_cancel' (A : G n) (v : Fin n → ℝ) :
    A.val *ᵥ ((A⁻¹).val *ᵥ v) = v := by
  simpa only [inv_inv] using sl_cancel A⁻¹ v

private lemma sl_ne (A : G n) (v : Fin n → ℝ) (hv : v ≠ 0) : A.val *ᵥ v ≠ 0 := by
  intro h
  exact hv (by rw [← sl_cancel A v, h, mulVec_zero])

private def marked (n : ℕ) : Set (X n × (Fin n → ℝ)) :=
  {p | ∃ A : G n, (A : X n) = p.1 ∧ ∃ z : Fin n → ℤ, z ≠ 0 ∧ A.val *ᵥ integralPoint z = p.2}

set_option maxHeartbeats 800000 in
private lemma marked_closed : IsClosed (marked n) := by
  have hc : IsClosed (integralPoint '' ({0}ᶜ : Set (Fin n → ℤ))) := by
    have hx : Topology.IsClosedEmbedding (@integralPoint n) :=
      Topology.IsClosedEmbedding.piMap (fun _ : Fin n => Int.isClosedEmbedding_coe_real)
    exact hx.isClosedMap _ (isClosed_discrete _)
  let f : G n × (Fin n → ℝ) → Fin n → ℝ := fun p => (p.1⁻¹).val *ᵥ p.2
  have hf : Continuous f := by
    unfold f
    have h : Continuous (fun p : G n × (Fin n → ℝ) => (p.1⁻¹).val) :=
      (show Continuous (fun A : G n => A.val) from continuous_subtype_val).comp (continuous_inv.comp continuous_fst)
    exact h.matrix_mulVec continuous_snd
  let q : G n × (Fin n → ℝ) → X n × (Fin n → ℝ) :=
    Prod.map QuotientGroup.mk id
  have hq : IsOpenQuotientMap q :=
    QuotientGroup.isOpenQuotientMap_mk.prodMap .id
  rw [← hq.isQuotientMap.isClosed_preimage]
  convert hc.preimage hf using 1
  ext ⟨A,v⟩
  change (∃ B : G n, (B : X n) = (A : X n) ∧ ∃ z : Fin n → ℤ, z ≠ 0 ∧
    B.val *ᵥ integralPoint z = v) ↔ ∃ z : Fin n → ℤ, z ≠ 0 ∧ integralPoint z = (A⁻¹).val *ᵥ v
  constructor
  · rintro ⟨B,he,z,hz,rfl⟩
    obtain ⟨U,_,hu⟩ := QuotientGroup.eq.mp he.symm
    have he' : integralPoint (U.val *ᵥ z) = (A⁻¹).val *ᵥ B.val *ᵥ integralPoint z := by
      have huh : (A⁻¹).val * B.val = U.val.map (Int.castRingHom ℝ) := congrArg (fun C : G n => C.val) hu.symm
      rw [mulVec_mulVec, huh]
      exact funext (RingHom.map_mulVec (Int.castRingHom ℝ) U.val z)
    refine ⟨U.val *ᵥ z, ?_, he'⟩
    intro h
    rw [h] at he'
    have hzero : integralPoint (0 : Fin n → ℤ) = 0 := by funext i; simp [integralPoint]
    exact sl_ne A⁻¹ _ (sl_ne B _ (integralPoint_ne hz)) (he'.symm.trans hzero)
  · rintro ⟨z,hz,h⟩
    exact ⟨A,rfl,z,hz,by rw [h, sl_cancel']⟩

/-- The union of the punctured lattices in a compact family is closed. -/
private lemma lattice_closed {K : Set (X n)} (hk : IsCompact K) :
    IsClosed {v : Fin n → ℝ | ∃ y ∈ K, (y,v) ∈ marked n} := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let f : K × (Fin n → ℝ) → X n × (Fin n → ℝ) := fun p => (p.1.val, p.2)
  have hf : Continuous f := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  convert isClosedMap_snd_of_compactSpace _ (marked_closed.preimage hf) using 1
  ext v
  constructor
  · rintro ⟨y,hy,hm⟩
    exact ⟨(⟨y,hy⟩,v),hm,rfl⟩
  · rintro ⟨⟨⟨y,hy⟩,w⟩,hm,rfl⟩
    exact ⟨y,hy,hm⟩
end
end Isolation

namespace Isolation
open Matrix Matrix.SpecialLinearGroup Set Filter
open scoped MatrixGroups Topology
noncomputable section
variable {n : ℕ}


private lemma no_coord_zero {K : Set (X n)} (hk : IsCompact K)
    (hi : ∀ d : D n, ∀ y ∈ K, d • y ∈ K)
    (A : G n) (ha : (A : X n) ∈ K) (z : Fin n → ℤ) (hz : z ≠ 0) (a : Fin n) :
    (A.val *ᵥ integralPoint z) a ≠ 0 := by
  intro h0
  let v := A.val *ᵥ integralPoint z
  have hmem : ∀ᶠ c : ℝ in 𝓝[>] 0, ∃ y ∈ K, (y,c • v) ∈ marked n := by
    filter_upwards [self_mem_nhdsWithin] with c hc
    have hcp : 0 < c := hc
    let f (i : Fin n) := if i = a then (c ^ (n-1))⁻¹ else c
    have hf : ∏ i, f i = 1 := by
      rw [← Finset.mul_prod_erase _ f (Finset.mem_univ a)]
      have hp : ∏ i ∈ Finset.univ.erase a, f i = c ^ (n-1) := by
        rw [Finset.prod_congr rfl (g := fun _ => c)
          (fun i hi => if_neg (Finset.mem_erase.mp hi).1)]
        simp [Finset.card_erase_of_mem]
      rw [hp]
      simp [f, hcp.ne']
    obtain ⟨d,hd⟩ := diag_mk f hf
    refine ⟨d • (A : X n),hi d _ ha, d.val * A,rfl,z,hz,?_⟩
    change (d.val.val * A.val) *ᵥ integralPoint z = c • v
    rw [hd, ← mulVec_mulVec]
    funext i
    rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases h : i = a
    · subst i
      simp [v,h0]
    · simp [v,f,h]
  have ht : Tendsto (fun c : ℝ => c • v) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun c : ℝ => c • v) := continuous_id.smul continuous_const
    simpa only [zero_smul] using (hc.continuousWithinAt (x := (0 : ℝ)) (s := Ioi 0)).tendsto
  obtain ⟨_,_,B,_,w,hw,he⟩ := (lattice_closed hk).mem_of_tendsto ht hmem
  exact sl_ne _ _ (integralPoint_ne hw) he

/-- A lattice point in an open homogeneous cone, found by clearing denominators. -/
private lemma cone (A : G n) (a b : Fin n) (hab : a ≠ b) (t : ℝ) (ht : t ≠ 0) :
    ∃ z : Fin n → ℤ, let v := A.val *ᵥ integralPoint z; 0 < (-v a) * (t * v b) := by
  let U := {v : Fin n → ℝ | 0 < (-(A.val *ᵥ v) a) * (t * (A.val *ᵥ v) b)}
  have hu : IsOpen U := by
    have h : Continuous (fun v => A.val *ᵥ v) := continuous_const.matrix_mulVec continuous_id
    exact isOpen_lt continuous_const (((_root_.continuous_apply a).comp h).neg.mul
      (continuous_const.mul ((_root_.continuous_apply b).comp h)))
  have hne : U.Nonempty := by
    let w : Fin n → ℝ := fun i => if i = a then -t else 1
    refine ⟨(A⁻¹).val *ᵥ w,?_⟩
    simp only [U, mem_ofPred_eq, sl_cancel', w, ↓reduceIte, if_neg hab.symm, neg_neg, mul_one]
    exact mul_self_pos.mpr ht
  have hr : DenseRange (fun u : Fin n → ℚ => fun i => (u i : ℝ)) :=
    DenseRange.piMap (fun _ : Fin n => Rat.denseRange_cast)
  obtain ⟨q,hq⟩ := hr.exists_mem_open hu hne
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) q
  choose z hz using hd
  have hn : (d.val : ℝ) ≠ 0 := by exact_mod_cast (nonZeroDivisors.ne_zero d.property)
  have he : integralPoint z = (d.val : ℝ) • (fun i => (q i : ℝ)) := by
    funext i
    have h : (z i : ℚ) = d.val • q i := hz i
    rw [zsmul_eq_mul] at h
    simpa [integralPoint] using congrArg (fun r : ℚ => (r : ℝ)) h
  refine ⟨z, ?_⟩
  rw [he, mulVec_smul]
  let w := A.val *ᵥ fun i => (q i : ℝ)
  change 0 < -(d.val * w a) * (t * (d.val * w b))
  change 0 < -w a * (t * w b) at hq
  rw [show -((d.val : ℝ) * w a) * (t * (d.val * w b)) = (d.val : ℝ)^2 * (-w a * (t * w b)) by ring]
  exact mul_pos (sq_pos_of_ne_zero hn) hq

lemma escape (_hn : 3 ≤ n) {K : Set (X n)} (hk : IsCompact K)
    (hi : ∀ d : D n, ∀ y ∈ K, d • y ∈ K) {y : X n} (hy : y ∈ K)
    (a b : Fin n) (hab : a ≠ b) (t : ℝ) (ht : t ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ u : G n, u.val = 1 + Matrix.single a b (t*r) → u • y ∉ K := by
  obtain ⟨A,rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨z,hz⟩ := cone A a b hab t ht
  let v := A.val *ᵥ integralPoint z
  change 0 < -v a * (t * v b) at hz
  have hp : t * v b ≠ 0 := right_ne_zero_of_mul hz.ne'
  have hne : z ≠ 0 := by
    intro he
    have hzero : integralPoint (0 : Fin n → ℤ) = 0 := by funext i; simp [integralPoint]
    simp [v, he, hzero] at hz
  refine ⟨-v a / (t * v b), (div_pos_iff.mpr (mul_pos_iff.mp hz)), ?_⟩
  intro u hu h
  apply no_coord_zero hk hi (u * A) h z hne a
  change ((u.val * A.val) *ᵥ integralPoint z) a = 0
  rw [hu, ← mulVec_mulVec, add_mulVec, one_mulVec, single_mulVec, Pi.add_apply,
    Function.update_self]
  change v a + t * (-v a / (t * v b)) * v b = 0
  rw [show t * (-v a / (t * v b)) * v b = (-v a / (t * v b)) * (t * v b) by ring,
    div_mul_cancel₀ _ hp, add_neg_cancel]
end
end Isolation

namespace Isolation
open Matrix Matrix.SpecialLinearGroup Set Filter
open scoped MatrixGroups Topology
noncomputable section
variable {n : ℕ}

open Polynomial

/-- Integer polynomial functions of a diagonal stabilizer still preserve the lattice. -/
private lemma poly_stable (A : G n) (d : Fin n → ℝ) (Z : Matrix (Fin n) (Fin n) ℤ)
    (h : Matrix.diagonal d * A.val = A.val * Z.map (Int.castRingHom ℝ))
    (z : Fin n → ℤ) (p : Polynomial ℤ) :
    ∃ w : Fin n → ℤ, ∀ i, (A.val *ᵥ integralPoint w) i =
      (p.map (Int.castRingHom ℝ)).eval (d i) * (A.val *ᵥ integralPoint z) i := by
  induction p using Polynomial.induction_on with
  | C m =>
    refine ⟨m • z, ?_⟩
    have hm : integralPoint (m • z) = (m : ℝ) • integralPoint z := by
      funext i
      simp [integralPoint]
    intro i
    rw [hm, mulVec_smul]
    simp
  | add p q ih jh =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨v,hv⟩ := jh
    refine ⟨u+v, ?_⟩
    have hm : integralPoint (u+v) = integralPoint u + integralPoint v := by
      funext i
      simp [integralPoint]
    intro i
    rw [hm, mulVec_add, Pi.add_apply, hu, hv, Polynomial.map_add, eval_add, add_mul]
  | monomial k m ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨Z *ᵥ u, ?_⟩
    have he : integralPoint (Z *ᵥ u) = Z.map (Int.castRingHom ℝ) *ᵥ integralPoint u :=
      funext (RingHom.map_mulVec (Int.castRingHom ℝ) Z u)
    intro i
    rw [he, mulVec_mulVec, ← h, ← mulVec_mulVec, mulVec_diagonal, hu,
      pow_succ]
    simp only [Polynomial.map_mul, Polynomial.map_X, eval_mul, eval_X]
    ring

private lemma derivative_value (d : Fin n → ℝ) (i : Fin n) :
    (derivative (Matrix.diagonal d).charpoly).eval (d i) =
      ∏ j ∈ Finset.univ.erase i, (d i - d j) := by
  rw [Matrix.charpoly_diagonal, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp [derivative_mul, eval_prod]

/-- A repeated eigenvalue cannot coexist with a simple one. -/
lemma repeated (hn : 3 ≤ n) {K : Set (X n)} (hk : IsCompact K)
    (hi : ∀ d : D n, ∀ y ∈ K, d • y ∈ K) {y : X n} (hy : y ∈ K)
    (d : D n) (hd : d • y = y) (a b : Fin n) (hab : a ≠ b) (he : diag d a = diag d b) :
    ∃ i j, i ≠ j ∧ i ≠ a ∧ i ≠ b ∧ diag d i = diag d j := by
  obtain ⟨A,rfl⟩ := QuotientGroup.mk_surjective y
  change ((d.val * A : G n) : X n) = (A : X n) at hd
  obtain ⟨Z,_,hz⟩ := QuotientGroup.eq.mp hd.symm
  have hZ : Z.val.map (Int.castRingHom ℝ) = (A⁻¹).val * (d.val.val * A.val) :=
    congrArg (fun B : G n => B.val) hz
  have hinv : A.val * (A⁻¹).val = 1 := congrArg (fun B : G n => B.val) (mul_inv_cancel A)
  have h : Matrix.diagonal (diag d) * A.val = A.val * Z.val.map (Int.castRingHom ℝ) := by
    rw [hZ, ← Matrix.mul_assoc, hinv, one_mul, ← diagonal_eq]
  have hc : Z.val.charpoly.map (Int.castRingHom ℝ) = (Matrix.diagonal (diag d)).charpoly := by
    rw [← Matrix.charpoly_map, hZ, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hinv,
      mul_one, ← diagonal_eq]
  obtain ⟨c,_,hc'⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({a,b} : Finset (Fin n)).card < Finset.univ.card by simp [hab]; omega)
  simp at hc'
  let z : Fin n → ℤ := fun _ => 1
  have hz0 : z ≠ 0 := by intro h0; simpa [z] using congrFun h0 a
  obtain ⟨w, hw⟩ := poly_stable A _ _ h z (derivative Z.val.charpoly)
  simp only [← derivative_map, hc, derivative_value] at hw
  have h0 : (A.val *ᵥ integralPoint w) a = 0 := by
    rw [hw, Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)
      (sub_eq_zero.mpr he), zero_mul]
  have hw0 : w = 0 := by
    by_contra hne
    exact no_coord_zero hk hi A hy w hne a h0
  have heq : integralPoint w = 0 := by rw [hw0]; funext i; simp [integralPoint]
  have hcz := (hw c).symm
  rw [heq,mulVec_zero,Pi.zero_apply] at hcz
  have hp := (mul_eq_zero.mp hcz).resolve_right (no_coord_zero hk hi A hy z hz0 c)
  obtain ⟨j,hj,hj'⟩ := Finset.prod_eq_zero_iff.mp hp
  exact ⟨c,j,(Finset.mem_erase.mp hj).1.symm,hc'.1,hc'.2,sub_eq_zero.mp hj'⟩
end
end Isolation

open Isolation in
theorem OMA.solution : OMA.R_Margulis_conjecture_1_1_R1.H2 := by
  intro n hn g hg y hy hc
  apply close_orbit g hg y hy hc
  intro K hk hi hyK hcy
  have hsub : MulAction.orbit (D n) y ⊆ K := by
    rintro _ ⟨d,rfl⟩
    exact hi d y hyK
  apply local_rigidity hn hk.isClosed hi y hcy
  · intro z hz
    exact repeated hn hk hi (hsub hz)
  · intro z hz a b hab t ht
    obtain ⟨r,hr,he⟩ := escape hn hk hi (hsub hz) a b hab t ht
    exact ⟨r,hr,he _ rfl⟩
