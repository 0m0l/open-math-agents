import OMAStatements.S_mo_188161

/-!
# Almost-equilateral sets via affine sections of cubes

Averaging translated balls in the quotient proves the unconditional bound
`2 ^ m * (ε / (1 + ε)) ^ k` in a codimension-`k` section of an `m`-cube.
Finite dual nets then reduce the general normed space to a cube section.
The two remaining questions concern intersections of faces with a common
fiber, and separated grid words whose boxes meet one affine section.

Source question by Mikhail Ostrovskii, https://mathoverflow.net/questions/188161.
Ostrovskii and Randrianantoanina, Problem 2.5 and Corollary 2.4,
https://arxiv.org/abs/1412.7670. For exact sets in cube sections see
Nóra Frankl, https://doi.org/10.1007/s00454-020-00272-2.
-/

-- Credit: @UlteriorAI
namespace OMA.R_mo_188161_R1

open MeasureTheory Metric
noncomputable section

/-- Some radius-`r` ball contains at least the fraction predicted by the volume ratio of a finite list
in the radius-`R` ball. Repeated entries in the list are counted separately. -/
theorem cluster_in_ball {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι]
    (q : ι → E) {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r) (hq : ∀ i, ‖q i‖ ≤ R) :
    ∃ (c : E) (s : Finset ι),
      (Fintype.card ι : ℝ) * r ^ Module.finrank ℝ E ≤
        (s.card : ℝ) * (R + r) ^ Module.finrank ℝ E ∧
      ∀ i ∈ s, dist c (q i) < r := by
  classical
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  let near (y : E) := Finset.univ.filter fun i => y ∈ ball (q i) r
  obtain ⟨c, hc⟩ := Nat.findGreatest_spec
    (P := fun b : ℕ => ∃ y : E, (near y).card = b)
    (Finset.card_le_univ (near 0)) ⟨0, rfl⟩
  have hmax (y : E) : (near y).card ≤ (near c).card := by
    rw [hc]
    exact Nat.le_findGreatest (Finset.card_le_univ (near y)) ⟨y, rfl⟩
  refine ⟨c, near c, ?_, fun i hi => (Finset.mem_filter.mp hi).2⟩
  let b (i : ι) := ball (q i) r
  let big := ball (0 : E) (R + r)
  have sub (i : ι) : b i ⊆ big := by
    intro y hy
    have h := dist_triangle y (q i) 0
    have hy' : dist y (q i) < r := hy
    change dist y 0 < R + r
    rw [dist_zero_right]
    simp only [dist_zero_right] at h
    linarith [hq i]
  let f (i : ι) := (b i).indicator (1 : E → ℝ)
  have hf (i : ι) : Integrable (f i) μ :=
    (integrable_indicator_iff measurableSet_ball).2 (integrableOn_const measure_ball_ne_top)
  have hdom : (fun y => ∑ i, f i y) ≤
      big.indicator (fun _ : E => ((near c).card : ℝ)) := by
    intro y
    have hcount : (∑ i, f i y) = ((near y).card : ℝ) := by
      simp [f, b, near, Set.indicator_apply, Finset.sum_boole]
    change (∑ i, f i y) ≤ _
    rw [hcount]
    by_cases hy : y ∈ big
    · rw [Set.indicator_of_mem hy]
      exact_mod_cast hmax y
    · rw [Set.indicator_of_notMem hy]
      have hempty : near y = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        exact hy (sub i (Finset.mem_filter.mp hi).2)
      simp [hempty]
  have hint := integral_mono (integrable_finsetSum Finset.univ fun i _ => hf i)
    ((integrable_indicator_iff measurableSet_ball).2
      (integrableOn_const (μ := μ) measure_ball_ne_top)) hdom
  have ballvol (x : E) {t : ℝ} (ht : 0 < t) :
      μ.real (ball x t) = t ^ Module.finrank ℝ E * μ.real (ball 0 1) := by
    rw [measureReal_def, Measure.addHaar_ball_of_pos μ x ht, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg ht.le _)]
    rfl
  have hpos : 0 < μ.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 zero_lt_one).ne' measure_ball_ne_top
  rw [integral_finsetSum _ fun i _ => hf i, integral_indicator_const _ measurableSet_ball] at hint
  simp only [f, b, integral_indicator_one measurableSet_ball,
    ballvol _ hr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ballvol _ (add_pos_of_nonneg_of_pos hR hr), smul_eq_mul] at hint
  apply le_of_mul_le_mul_right _ hpos
  linarith only [hint]

/-- Move a cluster of quotient images to a single affine fiber. Translation
identifies that fiber with the given subspace. -/
theorem section_family {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι]
    (S : Submodule ℝ E) (p : ι → E) {R r a b : ℝ}
    (hR : 0 ≤ R) (hr : 0 < r) (hp : ∀ i, ‖p i‖ ≤ R)
    (hd : ∀ i j, i ≠ j → a ≤ ‖p i - p j‖ ∧ ‖p i - p j‖ ≤ b) :
    ∃ (s : Finset ι) (x : s → S),
      (Fintype.card ι : ℝ) * r ^ Module.finrank ℝ (E ⧸ S) ≤
        (s.card : ℝ) * (R + r) ^ Module.finrank ℝ (E ⧸ S) ∧
      ∀ i j : s, i ≠ j → a - 2 * r ≤ ‖x i - x j‖ ∧ ‖x i - x j‖ ≤ b + 2 * r := by
  classical
  let : IsClosed (S : Set E) := S.closed_of_finiteDimensional
  obtain ⟨c, s, hsize, hnear⟩ := cluster_in_ball (fun i => S.mkQ (p i)) hR hr
    (fun i => (Submodule.Quotient.norm_mk_le S (p i)).trans (hp i))
  obtain ⟨base, hbase⟩ := Submodule.Quotient.mk_surjective S c
  have hbase' : S.mkQ base = c := hbase
  have lift (i : s) : ∃ z : E, S.mkQ z = S.mkQ (p i) - c ∧ ‖z‖ < r := by
    have hh : ‖S.mkQ (p i) - c‖ < r := by
      rw [← dist_eq_norm, dist_comm]
      exact hnear i i.property
    obtain ⟨z, hz, hzn⟩ := Submodule.Quotient.norm_mk_lt (S.mkQ (p i) - c) (sub_pos.mpr hh)
    exact ⟨z, hz, by linarith⟩
  choose z hz hzr using lift
  have mem (i : s) : p i - base - z i ∈ S := by
    apply (Submodule.Quotient.mk_eq_zero S).mp
    change S.mkQ (p i - base - z i) = 0
    rw [map_sub, map_sub, hbase', hz, sub_self]
  let x (i : s) : S := ⟨p i - base - z i, mem i⟩
  refine ⟨s, x, hsize, ?_⟩
  intro i j hij
  have hab := hd i j (fun h => hij (Subtype.ext h))
  have hdiff : ‖z i - z j‖ < 2 * r := (norm_sub_le _ _).trans_lt (by linarith [hzr i, hzr j])
  change a - 2 * r ≤ ‖(p i - base - z i) - (p j - base - z j)‖ ∧ _
  have heq : (p i - base - z i) - (p j - base - z j) = (p i - p j) - (z i - z j) := by abel
  change _ ∧ ‖(p i - base - z i) - (p j - base - z j)‖ ≤ b + 2 * r
  rw [heq]
  constructor
  · linarith [norm_sub_norm_le (p i - p j) (z i - z j)]
  · linarith [norm_sub_le (p i - p j) (z i - z j)]

/-- Codimension costs a factor of at most `(1 + 1/ε)` per lost dimension
when the ambient family is the vertex set of the cube. -/
theorem cube_section {m : ℕ} (S : Submodule ℝ (Fin m → ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset (Fin m → Bool)) (x : s → S),
      (2 : ℝ) ^ m * (ε / (1 + ε)) ^ Module.finrank ℝ ((Fin m → ℝ) ⧸ S) ≤ s.card ∧
      ∀ i j : s, i ≠ j → 1 - ε ≤ ‖x i - x j‖ ∧ ‖x i - x j‖ ≤ 1 + ε := by
  let p (u : Fin m → Bool) (j : Fin m) : ℝ := if u j then 1 else -1
  have hp (u) : ‖p u‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    cases h : u j <;> simp [p, h]
  have hd (u v : Fin m → Bool) (huv : u ≠ v) : 2 ≤ ‖p u - p v‖ ∧ ‖p u - p v‖ ≤ 2 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp huv
    have hj' : ‖(p u - p v) j‖ = 2 := by
      cases h₁ : u j <;> cases h₂ : v j <;> simp_all [p, Real.norm_eq_abs] <;> norm_num
    exact ⟨hj' ▸ norm_le_pi_norm (p u - p v) j,
      (norm_sub_le _ _).trans (by linarith [hp u, hp v])⟩
  obtain ⟨s, v, hsize, hv⟩ := section_family S p zero_le_one hε hp hd
  refine ⟨s, fun i => (2 : ℝ)⁻¹ • v i, ?_, ?_⟩
  · rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    simpa using hsize
  · intro i j hij
    change 1 - ε ≤ ‖(2 : ℝ)⁻¹ • v i - (2 : ℝ)⁻¹ • v j‖ ∧
      ‖(2 : ℝ)⁻¹ • v i - (2 : ℝ)⁻¹ • v j‖ ≤ 1 + ε
    rw [← smul_sub (2 : ℝ)⁻¹ (v i) (v j), norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹)]
    obtain ⟨hl, hu⟩ := hv i j hij
    constructor <;> linarith

/-- The requested `Fin n` family in a cube section, in the full range
where the logarithm of the volume bound is at least `log n`. -/
theorem cube_section_log {m n : ℕ} (S : Submodule ℝ (Fin m → ℝ)) {ε : ℝ}
    (hε : 0 < ε) (hn : 0 < n)
    (h : Real.log (n : ℝ) +
      (Module.finrank ℝ ((Fin m → ℝ) ⧸ S) : ℝ) * Real.log ((1 + ε) / ε)
      ≤ (m : ℝ) * Real.log 2) :
    ∃ x : Fin n → S, ∀ i j : Fin n, i ≠ j →
      1 - ε ≤ ‖x i - x j‖ ∧ ‖x i - x j‖ ≤ 1 + ε := by
  classical
  obtain ⟨s, v, hsize, hv⟩ := cube_section S hε
  have hlog : (n : ℝ) ≤ (2 : ℝ) ^ m *
      (ε / (1 + ε)) ^ Module.finrank ℝ ((Fin m → ℝ) ⧸ S) := by
    apply (Real.log_le_log_iff (by exact_mod_cast hn) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_div hε.ne' (by positivity)]
    rw [Real.log_div (by positivity) hε.ne'] at h
    linarith
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin n) (β := ↥s) (by simpa using (show n ≤ s.card by exact_mod_cast hlog.trans hsize))
  exact ⟨fun i => v (e i), fun i j hij => hv (e i) (e j) (e.injective.ne hij)⟩

/-- Find one affine fiber meeting many faces fixed on the same coordinates.
The corner bound already handles smaller sizes. For the remaining sizes, the
zonotope volume formula gives a route to `A = 3 / log (32 / 27)`. Include each
coordinate in `I` with probability one third. The expected sum of the quotient
volumes of the signed faces, divided by the projected cube volume, is
`(2/3)^k * (4/3)^(m-k)`. A single quotient fiber meets at least this many
faces for some `I`. See Gover and Krikorian, https://doi.org/10.1016/j.laa.2010.01.031. -/
def H1 : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ (m n : ℕ) (V : Submodule ℝ (Fin m → ℝ)) (r : ℝ),
    2 ≤ n → 0 < r → r < 1 →
    3 * Module.finrank ℝ ((Fin m → ℝ) ⧸ V) ≤ m →
    A * Real.log n ≤ m →
    (m : ℝ) * Real.log 2 < Real.log n +
      (Module.finrank ℝ ((Fin m → ℝ) ⧸ V) : ℝ) * Real.log ((1 + r) / r) →
    ∃ (I : Finset (Fin m)) (w : Fin n → (I → Bool)) (c : (Fin m → ℝ) ⧸ V),
      Function.Injective w ∧ ∀ i, ∃ z : Fin m → ℝ,
        V.mkQ z = c ∧ ‖z‖ ≤ 1 ∧ ∀ j : I, z j = if w i j then 1 else -1

/-- A finite grid problem on the remaining sections. The boxes of radius one
around the words meet one translate of `S`. Every pair of words uses opposite
endpoints of the grid in at least one coordinate. -/
def H2 : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∃ B : ℝ, 0 < B ∧
    ∀ (m n : ℕ) (S : Submodule ℝ (Fin m → ℝ)), 2 ≤ n →
      (¬ ∃ (l : ℕ) (V : Submodule ℝ (Fin l → ℝ)) (T : V →ₗ[ℝ] S),
        3 * Module.finrank ℝ ((Fin l → ℝ) ⧸ V) ≤ l ∧
        Module.finrank ℝ S ≤ 2 * Module.finrank ℝ V ∧
        ∀ v, ‖v‖ ≤ ‖T v‖ ∧ ‖T v‖ ≤ (1 + (q : ℝ)⁻¹) * ‖v‖) →
      B * Real.log n ≤ (Module.finrank ℝ S : ℝ) →
      ∃ (w : Fin n → Fin m → Fin (q + 1)) (a : Fin m → ℝ),
        (∀ i, ∃ y : S, ‖(y : Fin m → ℝ) + a - (fun j => ((w i j : ℕ) : ℝ))‖ ≤ 1) ∧
        ∀ i j, i ≠ j → ∃ t, ((w i t : ℕ) = 0 ∧ (w j t : ℕ) = q) ∨
          ((w j t : ℕ) = 0 ∧ (w i t : ℕ) = q)

section Geometry

/-- A finite net of the dual unit ball gives a nearly isometric linear
identification with a section of a finite-dimensional cube. -/
private theorem finite_norming (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    ∃ (m : ℕ) (S : Submodule ℝ (Fin m → ℝ)) (e : X ≃ₗ[ℝ] S),
      ∀ x, (1 - r) * ‖x‖ ≤ ‖e x‖ ∧ ‖e x‖ ≤ ‖x‖ := by
  classical
  obtain ⟨D, hD, hfin, hcover⟩ := finite_cover_balls_of_compact
    (isCompact_closedBall (0 : StrongDual ℝ X) 1) hr
  let _ := hfin.fintype
  let m := Fintype.card D
  let d : Fin m ≃ D := (Fintype.equivFin D).symm
  let T : X →ₗ[ℝ] (Fin m → ℝ) := LinearMap.pi fun i => (d i).val.toLinearMap
  have hu (x : X) : ‖T x‖ ≤ ‖x‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
    intro i
    have hnorm : ‖(d i).val‖ ≤ 1 := by simpa using hD (d i).property
    exact ((d i).val.le_opNorm x).trans (by simpa using mul_le_mul_of_nonneg_right hnorm (norm_nonneg x))
  have hl (x : X) : (1 - r) * ‖x‖ ≤ ‖T x‖ := by
    obtain ⟨g, hg, hgx⟩ := exists_dual_vector'' ℝ x
    have hgD : g ∈ closedBall (0 : StrongDual ℝ X) 1 := by simpa using hg
    obtain ⟨f, hf, hgf⟩ := Set.mem_iUnion₂.mp (hcover hgD)
    let j := d.symm ⟨f, hf⟩
    have hT : T x j = f x := by simp [T, j]
    have hdist : ‖g - f‖ < r := by simpa [dist_eq_norm] using hgf
    have hval := (g - f).le_opNorm x
    have herr : ‖(g - f) x‖ ≤ r * ‖x‖ :=
      hval.trans (mul_le_mul_of_nonneg_right hdist.le (norm_nonneg x))
    have hfx := norm_le_pi_norm (T x) j
    rw [hT] at hfx
    change ‖g x - f x‖ ≤ _ at herr
    have hgx' : ‖g x‖ = ‖x‖ := by simp [hgx]
    linarith [norm_sub_norm_le (g x) (f x)]
  have hinj : Function.Injective T := by
    apply (LinearMap.ker_eq_bot.mp ?_)
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have hz := hl x
    rw [hx, norm_zero] at hz
    exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hz (by linarith)) (norm_nonneg _))
  exact ⟨m, T.range, LinearEquiv.ofInjective T hinj, fun x => ⟨hl x, hu x⟩⟩

/-- Opposite faces in one quotient fiber give distance two exactly. -/
private theorem section_from_faces {m n : ℕ} (V : Submodule ℝ (Fin m → ℝ))
    {I : Finset (Fin m)} {w : Fin n → (I → Bool)} {c : (Fin m → ℝ) ⧸ V}
    (hw : Function.Injective w)
    (h : ∀ i, ∃ z : Fin m → ℝ, V.mkQ z = c ∧ ‖z‖ ≤ 1 ∧
      ∀ j : I, z j = if w i j then 1 else -1) :
    ∃ x : Fin n → V, ∀ i j, i ≠ j → ‖x i - x j‖ = 1 := by
  classical
  choose z hz hb hs using h
  obtain ⟨base, hbase⟩ := Submodule.Quotient.mk_surjective V c
  let y (i : Fin n) : V := ⟨z i - base, by
    apply (Submodule.Quotient.mk_eq_zero V).mp
    change V.mkQ (z i - base) = 0
    rw [map_sub, hz, show V.mkQ base = c from hbase, sub_self]⟩
  refine ⟨fun i => (2 : ℝ)⁻¹ • y i, ?_⟩
  intro i j hij
  obtain ⟨t, ht⟩ := Function.ne_iff.mp (hw.ne hij)
  have ht' : ‖(z i - z j) t.val‖ = 2 := by
    change ‖z i t - z j t‖ = 2
    rw [hs, hs]
    cases hi : w i t <;> cases hj : w j t <;> simp_all [Real.norm_eq_abs] <;> norm_num
  have heq : ‖z i - z j‖ = 2 :=
    le_antisymm ((norm_sub_le _ _).trans (by linarith [hb i, hb j])) (ht' ▸ norm_le_pi_norm _ t.val)
  have hy : ‖y i - y j‖ = 2 := by
    change ‖(z i - base) - (z j - base)‖ = 2
    rwa [sub_sub_sub_cancel_right]
  change ‖(2 : ℝ)⁻¹ • y i - (2 : ℝ)⁻¹ • y j‖ = 1
  rw [← smul_sub (2 : ℝ)⁻¹ (y i) (y j), norm_smul, hy]
  norm_num

/-- Decode the grid words by taking one point from each box in the common
affine section. A unit perturbation at each end costs at most two units. -/
private theorem section_from_words {q m n : ℕ} (hq : 0 < q)
    (S : Submodule ℝ (Fin m → ℝ)) (w : Fin n → Fin m → Fin (q + 1)) (a : Fin m → ℝ)
    (h : ∀ i, ∃ y : S, ‖(y : Fin m → ℝ) + a - (fun j => ((w i j : ℕ) : ℝ))‖ ≤ 1)
    (hpair : ∀ i j, i ≠ j → ∃ t, ((w i t : ℕ) = 0 ∧ (w j t : ℕ) = q) ∨
        ((w j t : ℕ) = 0 ∧ (w i t : ℕ) = q)) :
    ∃ x : Fin n → S, ∀ i j, i ≠ j →
      1 - 2 * (q : ℝ)⁻¹ ≤ ‖x i - x j‖ ∧ ‖x i - x j‖ ≤ 1 + 2 * (q : ℝ)⁻¹ := by
  classical
  choose y hy using h
  let z (i : Fin n) (t : Fin m) : ℝ := (w i t : ℕ)
  let err (i : Fin n) := (y i : Fin m → ℝ) + a - z i
  have herr (i) : ‖err i‖ ≤ 1 := hy i
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have zb (i t) : 0 ≤ z i t ∧ z i t ≤ q := by
    dsimp [z]
    exact ⟨Nat.cast_nonneg _, by exact_mod_cast (Nat.le_of_lt_succ (w i t).isLt)⟩
  refine ⟨fun i => (q : ℝ)⁻¹ • y i, ?_⟩
  intro i j hij
  have hword : ‖z i - z j‖ = q := by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg hq'.le).mpr
      intro t
      change |z i t - z j t| ≤ q
      obtain ⟨hi₀, hi₁⟩ := zb i t
      obtain ⟨hj₀, hj₁⟩ := zb j t
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · obtain ⟨t, ht⟩ := hpair i j hij
      have he : ‖(z i - z j) t‖ = q := by
        rcases ht with ⟨hi, hj⟩ | ⟨hj, hi⟩ <;> simp [z, hi, hj]
      exact he ▸ norm_le_pi_norm _ t
  have he : ‖err j - err i‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith [herr i, herr j])
  have hid : (y i : Fin m → ℝ) - (y j : Fin m → ℝ) =
      (z i - z j) - (err j - err i) := by dsimp [err]; abel
  have hab : (q : ℝ) - 2 ≤ ‖y i - y j‖ ∧ ‖y i - y j‖ ≤ q + 2 := by
    change _ ≤ ‖(y i : Fin m → ℝ) - (y j : Fin m → ℝ)‖ ∧
      ‖(y i : Fin m → ℝ) - (y j : Fin m → ℝ)‖ ≤ _
    rw [hid]
    constructor
    · linarith [norm_sub_norm_le (z i - z j) (err j - err i)]
    · linarith [norm_sub_le (z i - z j) (err j - err i)]
  change 1 - 2 * (q : ℝ)⁻¹ ≤ ‖(q : ℝ)⁻¹ • y i - (q : ℝ)⁻¹ • y j‖ ∧
    ‖(q : ℝ)⁻¹ • y i - (q : ℝ)⁻¹ • y j‖ ≤ 1 + 2 * (q : ℝ)⁻¹
  rw [← smul_sub (q : ℝ)⁻¹ (y i) (y j), norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hq')]
  have hl := mul_le_mul_of_nonneg_left hab.1 (inv_nonneg.mpr hq'.le)
  have hu := mul_le_mul_of_nonneg_left hab.2 (inv_nonneg.mpr hq'.le)
  rw [mul_sub, inv_mul_cancel₀ hq'.ne'] at hl
  rw [mul_add, inv_mul_cancel₀ hq'.ne'] at hu
  constructor <;> linarith

end Geometry

theorem main : H1 → H2 → type_of% @OMA.S_mo_188161.main := by
  rintro ⟨A, hA, hfaces⟩ hgrid ε hε hε₁
  obtain ⟨q, hq₁⟩ := exists_nat_ge (16 / ε)
  have hqε := (div_le_iff₀ hε).mp hq₁
  have hq : 2 ≤ q := by
    by_contra! small
    have hsmall : (q : ℝ) ≤ 1 := by exact_mod_cast (show q ≤ 1 by omega)
    nlinarith [mul_le_mul_of_nonneg_right hsmall hε.le]
  have hq' : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  let r := (q : ℝ)⁻¹
  have hr : 0 < r := inv_pos.mpr hq'
  have hrε : 16 * r ≤ ε := by
    change 16 * (q : ℝ)⁻¹ ≤ ε
    rw [← div_eq_mul_inv, div_le_iff₀ hq']
    linarith
  have hr₁ : r < 1 := by linarith
  obtain ⟨B, hB, word_case⟩ := hgrid q hq
  refine ⟨max B (2 * A), lt_of_lt_of_le hB (le_max_left _ _), ?_⟩
  intro n hn X _ _ _ _ hdim
  have hnlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  obtain ⟨m, S, e, hnorm⟩ := finite_norming X hr hr₁
  rw [e.finrank_eq] at hdim
  obtain ⟨y, hy⟩ : ∃ y : Fin n → S, ∀ i j, i ≠ j →
      1 - 2 * r ≤ ‖y i - y j‖ ∧ ‖y i - y j‖ ≤ 1 + 3 * r := by
    by_cases hsource : ∃ (l : ℕ) (V : Submodule ℝ (Fin l → ℝ)) (T : V →ₗ[ℝ] S),
      3 * Module.finrank ℝ ((Fin l → ℝ) ⧸ V) ≤ l ∧
      Module.finrank ℝ S ≤ 2 * Module.finrank ℝ V ∧
      ∀ v, ‖v‖ ≤ ‖T v‖ ∧ ‖T v‖ ≤ (1 + r) * ‖v‖
    · obtain ⟨l, V, T, hk, hd, hT⟩ := hsource
      have hVl : Module.finrank ℝ V ≤ l := by simpa using V.finrank_le
      have hscale : (Module.finrank ℝ S : ℝ) ≤ 2 * (l : ℝ) := by
        exact_mod_cast (hd.trans (Nat.mul_le_mul_left 2 hVl))
      have hl : A * Real.log n ≤ l := by
        linarith [mul_le_mul_of_nonneg_right (le_max_right B (2 * A)) hnlog]
      obtain ⟨v, hv⟩ : ∃ v : Fin n → V, ∀ i j, i ≠ j →
          1 - r ≤ ‖v i - v j‖ ∧ ‖v i - v j‖ ≤ 1 + r := by
        by_cases hcorner : Real.log n +
          (Module.finrank ℝ ((Fin l → ℝ) ⧸ V) : ℝ) * Real.log ((1 + r)/r) ≤ (l : ℝ) * Real.log 2
        · exact cube_section_log V hr (by omega) hcorner
        · obtain ⟨I, w, c, hw, hmeet⟩ := hfaces l n V r hn hr hr₁ hk hl (lt_of_not_ge hcorner)
          obtain ⟨v, hv⟩ := section_from_faces V hw hmeet
          exact ⟨v, fun i j hij => by rw [hv i j hij]; exact ⟨by linarith, by linarith⟩⟩
      refine ⟨fun i => T (v i), ?_⟩
      intro i j hij
      change 1 - 2 * r ≤ ‖T (v i) - T (v j)‖ ∧ ‖T (v i) - T (v j)‖ ≤ 1 + 3 * r
      rw [← T.map_sub]
      obtain ⟨hvl, hvu⟩ := hv i j hij
      obtain ⟨hTl, hTu⟩ := hT (v i - v j)
      constructor
      · linarith
      · nlinarith [mul_le_mul_of_nonneg_left hvu (show 0 ≤ 1 + r by linarith),
          mul_nonneg hr.le (sub_nonneg.mpr hr₁.le)]
    · have hscale := (mul_le_mul_of_nonneg_right (le_max_left B (2 * A)) hnlog).trans hdim
      obtain ⟨w, a, hboxes, hop⟩ := word_case m n S hn hsource hscale
      obtain ⟨y, hy⟩ := section_from_words (by omega : 0 < q) S w a hboxes hop
      refine ⟨y, fun i j hij => ?_⟩
      have hh : 1 - 2 * r ≤ ‖y i - y j‖ ∧ ‖y i - y j‖ ≤ 1 + 2 * r := hy i j hij
      exact ⟨hh.1, by linarith [hh.2]⟩
  refine ⟨fun i => e.symm (y i), ?_⟩
  intro i j hij
  change 1 - ε ≤ ‖e.symm (y i) - e.symm (y j)‖ ∧ ‖e.symm (y i) - e.symm (y j)‖ ≤ 1 + ε
  obtain ⟨hl, hu⟩ := hnorm (e.symm (y i) - e.symm (y j))
  simp only [map_sub, LinearEquiv.apply_symm_apply] at hl hu
  obtain ⟨hyl, hyu⟩ := hy i j hij
  constructor
  · linarith
  · by_contra! h
    have hh := mul_lt_mul_of_pos_left h (show 0 < 1 - r by linarith)
    nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hε₁.le)]

end
end OMA.R_mo_188161_R1
