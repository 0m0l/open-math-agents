import FormalConjectures.ErdosProblems.«507»

/-!
# The Heilbronn triangle upper bound

The point-line argument is based on Cohen, Pohoata and Zakharov,
Lower bounds for incidences, arXiv:2409.07658.

First we reduce the triangle problem to a packing estimate for flags.
An explicit compactly supported smoothing gives the high-low inequality.
We obtain a strict scale gain for the limiting cell counts by taking a
tangent to a monotone path and selecting stable direction increments.
Finally we compare the gain with the largest error in the dyadic sum.
-/

open Asymptotics Filter Topology Erdos507 MeasureTheory Set
open scoped EuclideanGeometry

namespace ShortPairs

/- Short pairs for the Heilbronn triangle problem -/

noncomputable def cell (r : ℝ) (p : ℝ²) : ℕ × ℕ :=
  (⌊(p 0 + 1) * r⌋₊, ⌊(p 1 + 1) * r⌋₊)

lemma coord {p : ℝ²} (hp : p ∈ Metric.closedBall (0 : ℝ²) 1) (i : Fin 2) :
    -1 ≤ p i ∧ p i ≤ 1 := by
  rw [Metric.mem_closedBall, dist_zero_right] at hp
  exact abs_le.mp (by simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le p i).trans hp)

lemma cell_width {x y r : ℝ} (hr : 0 < r) (hx : -1 ≤ x) (hy : -1 ≤ y)
    (h : ⌊(x + 1) * r⌋₊ = ⌊(y + 1) * r⌋₊) : |x - y| ≤ 1 / r := by
  have h₁ := Nat.floor_le (mul_nonneg (show 0 ≤ x + 1 by linarith) hr.le)
  have h₂ := Nat.floor_le (mul_nonneg (show 0 ≤ y + 1 by linarith) hr.le)
  have h₃ := Nat.lt_floor_add_one ((x + 1) * r)
  have h₄ := Nat.lt_floor_add_one ((y + 1) * r)
  rw [h] at h₁ h₃
  rw [abs_le, ← neg_div]
  constructor
  · rw [div_le_iff₀ hr]
    linarith
  · rw [le_div_iff₀ hr]
    linarith

lemma close {p q : ℝ²} {r : ℝ} (hr : 0 < r)
    (hp : p ∈ Metric.closedBall (0 : ℝ²) 1) (hq : q ∈ Metric.closedBall (0 : ℝ²) 1)
    (hc : cell r p = cell r q) : ‖p - q‖ ≤ 2 / r := by
  have h₀ := cell_width hr (coord hp 0).1 (coord hq 0).1 (congrArg Prod.fst hc)
  have h₁ := cell_width hr (coord hp 1).1 (coord hq 1).1 (congrArg Prod.snd hc)
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs]
  rw [show 2 / r = 2 * (1 / r) by ring]
  nlinarith [sq_le_sq₀ (abs_nonneg _) (by positivity) |>.mpr h₀,
    sq_le_sq₀ (abs_nonneg _) (by positivity) |>.mpr h₁]

lemma small_image {S : Finset ℝ²} {n : ℕ} (hn : 16 ≤ n)
    (hs : (S : Set ℝ²) ⊆ Metric.closedBall 0 1) :
    2 * (S.image (cell (Real.sqrt n / 8))).card ≤ n := by
  let r := Real.sqrt n / 8
  let T := Finset.range (⌊2 * r⌋₊ + 1)
  have hr : 0 ≤ r := by unfold r; positivity
  have hsub : S.image (cell r) ⊆ T ×ˢ T := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
    have h (i : Fin 2) : ⌊(p i + 1) * r⌋₊ ∈ T :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono
        (mul_le_mul_of_nonneg_right (by linarith [(coord (hs hp) i).2]) hr)))
    exact Finset.mem_product.mpr ⟨h 0, h 1⟩
  refine le_trans (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)) ?_
  rw [Finset.card_product, Finset.card_range]
  have hsqrt : 4 ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    norm_num
    exact hn
  have hsize : (⌊2 * r⌋₊ : ℝ) + 1 ≤ Real.sqrt n / 2 := by
    have hf := Nat.floor_le (show 0 ≤ 2 * r by positivity)
    unfold r at hf ⊢
    linarith
  suffices (2 : ℝ) * (((⌊2 * r⌋₊ : ℝ) + 1) * (⌊2 * r⌋₊ + 1 : ℝ)) ≤ n by
    exact_mod_cast this
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ n by positivity),
    mul_self_le_mul_self (by positivity) hsize]

lemma anchors {S : Finset ℝ²} {n : ℕ} (hn : 16 ≤ n) (hc : S.card = n)
    (hs : (S : Set ℝ²) ⊆ Metric.closedBall 0 1) :
    ∃ P ⊆ S, n ≤ 2 * P.card ∧ ∃ f : ℝ² → ℝ²,
      ∀ p ∈ P, f p ∈ S ∧ f p ∉ P ∧ ‖f p - p‖ ≤ 16 / Real.sqrt n := by
  classical
  let r := Real.sqrt n / 8
  let B := S.image (cell r)
  have hrep : ∀ b ∈ B, ∃ p ∈ S, cell r p = b := fun _ hb => Finset.mem_image.mp hb
  choose! g hg hcell using hrep
  let R := B.image g
  have hR : R.card ≤ B.card := Finset.card_image_le
  have hB : 2 * B.card ≤ n := small_image hn hs
  have hsize : S.card ≤ (S \ R).card + R.card := Finset.card_le_card_sdiff_add_card
  refine ⟨S \ R, Finset.sdiff_subset, by omega, g ∘ cell r, ?_⟩
  intro p hp
  have hp' := (Finset.mem_sdiff.mp hp).1
  have hb : cell r p ∈ B := Finset.mem_image_of_mem _ hp'
  have hmem : g (cell r p) ∈ R := Finset.mem_image_of_mem g hb
  refine ⟨hg _ hb, fun h => (Finset.mem_sdiff.mp h).2 hmem, ?_⟩
  have hn' : 0 < n := by omega
  have hr : 0 < r := by unfold r; positivity
  exact (close hr (hs (hg _ hb)) (hs hp') (hcell _ hb)).trans
    (by unfold r; rw [div_div_eq_mul_div]; norm_num)

/- From point-line separation to triangle area -/

def Hit (P : Finset ℝ²) (w : ℝ) : Prop :=
  ∀ u : ℝ² → ℝ², (∀ p ∈ P, ‖u p‖ = 1) →
    ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ |positiveOrientation.areaForm (u p) (q - p)| ≤ w

lemma area_nonneg (S : Finset ℝ²) : 0 ≤ minTriangleArea S := by
  apply Real.sInf_nonneg
  rintro _ ⟨p, _, _, rfl⟩
  exact abs_nonneg _

lemma min_le {S : Finset ℝ²} {a b c : ℝ²} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    minTriangleArea S ≤ |EuclideanGeometry.triangle_area a b c| := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨p, _, _, rfl⟩
    exact abs_nonneg _
  refine ⟨![a,b,c], ?_, ?_, rfl⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
  · intro i
    fin_cases i <;> simp [ha, hb, hc]

lemma base_height (a b c : ℝ²) :
    |EuclideanGeometry.triangle_area a b c| =
      ‖a - c‖ * |positiveOrientation.areaForm (NormedSpace.normalize (a - c)) (b - c)| / 2 := by
  have h : positiveOrientation.areaForm (a - c) (b - c) =
      ‖a - c‖ * positiveOrientation.areaForm (NormedSpace.normalize (a - c)) (b - c) := by
    rw [← smul_eq_mul, ← LinearMap.smul_apply, ← map_smul, NormedSpace.norm_smul_normalize]
  rw [EuclideanGeometry.triangle_area, vsub_eq_sub, vsub_eq_sub, h, abs_div, abs_mul,
    abs_norm, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]

lemma finite_transfer {n : ℕ} (hn : 16 ≤ n) {w : ℝ} (hw : 0 ≤ w)
    (h : ∀ P : Finset ℝ², (P : Set ℝ²) ⊆ Metric.closedBall 0 1 → n ≤ 2 * P.card → Hit P w) :
    ‖α n‖ ≤ 8 / Real.sqrt n * w := by
  have hα : 0 ≤ α n := by
    apply Real.sSup_nonneg
    rintro _ ⟨S, _, rfl⟩
    exact area_nonneg S
  rw [Real.norm_eq_abs, abs_of_nonneg hα]
  refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨S, ⟨hc, hs, _⟩, rfl⟩
  obtain ⟨P, hP, hsize, f, hf⟩ := anchors hn hc hs
  have hne (p) (hp : p ∈ P) : f p ≠ p := fun he => (hf p hp).2.1 (he.symm ▸ hp)
  obtain ⟨p, hp, q, hq, hpq, hdist⟩ :=
    h P (fun _ ht => hs (hP ht)) hsize (fun p => NormedSpace.normalize (f p - p))
      (fun p hp => NormedSpace.norm_normalize (sub_ne_zero.mpr (hne p hp)))
  have hfq : f p ≠ q := fun he => (hf p hp).2.1 (he.symm ▸ hq)
  refine (min_le (hf p hp).1 (hP hq) (hP hp) hfq (hne p hp) hpq.symm).trans ?_
  rw [base_height]
  calc
    _ ≤ 16 / Real.sqrt n * w / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul (hf p hp).2.2 hdist (abs_nonneg _) (by positivity))
        (by norm_num)
    _ = _ := by ring

/- Combining power bounds into a single exponent -/

lemma from_powers (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
    ‖α n‖ * (n : ℝ) ^ ((7 : ℝ) / 6) ≤ C * (n : ℝ) ^ ε) :
    ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      α ≪ (fun n ↦ upperBarrier n * (n : ℝ) ^ o n) := by
  let F (n : ℕ) := max 1 (‖α n‖ * (n : ℝ) ^ ((7 : ℝ) / 6))
  have hF (n : ℕ) : 1 ≤ F n := le_max_left _ _
  have hp (n : ℕ) : 0 < F n := zero_lt_one.trans_le (hF n)
  have hn : ∀ᶠ n : ℕ in atTop, (1 : ℝ) < n :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  refine ⟨fun n => Real.logb n (F n), tendsto_order.mpr ⟨?_, ?_⟩, ?_⟩
  · intro a ha
    filter_upwards [hn] with n hn'
    exact ha.trans_le (Real.logb_nonneg hn' (hF n))
  · intro ε hε
    have he : 0 < ε / 2 := half_pos hε
    obtain ⟨C, hC⟩ := h (ε / 2) he
    have hc : ∀ᶠ n : ℕ in atTop, C < (n : ℝ) ^ (ε / 2) :=
      ((tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop).eventually
        (eventually_gt_atTop C)
    filter_upwards [hn, hC, hc] with n hn' h₁ h₂
    apply (Real.logb_lt_iff_lt_rpow hn' (hp n)).mpr
    refine max_lt (Real.one_lt_rpow hn' hε) (h₁.trans_lt ?_)
    calc
      _ < (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) :=
        mul_lt_mul_of_pos_right h₂ (by positivity)
      _ = (n : ℝ) ^ ε := by
        rw [← Real.rpow_add (zero_lt_one.trans hn'), add_halves]
  · refine isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [hn] with n hn'
    have hn₀ := zero_lt_one.trans hn'
    dsimp only [upperBarrier]
    have hd : 0 < (n : ℝ) ^ ((7 : ℝ) / 6) := Real.rpow_pos_of_pos hn₀ _
    rw [Real.rpow_logb hn₀ hn'.ne' (hp n), one_mul, Real.norm_eq_abs (1 / _ * F n),
      abs_of_pos (mul_pos (one_div_pos.mpr hd) (hp n)), one_div, inv_mul_eq_div]
    exact (le_div_iff₀ hd).mpr (le_max_right _ _)

/- Quantitative incidence bounds imply the desired asymptotic estimate -/

lemma Hit.mono {P : Finset ℝ²} {w w' : ℝ} (h : Hit P w) (hw : w ≤ w') : Hit P w' := by
  intro u hu
  obtain ⟨p, hp, q, hq, hpq, hd⟩ := h u hu
  exact ⟨p, hp, q, hq, hpq, hd.trans hw⟩

def IncidenceBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
    ∀ P : Finset ℝ², P.card = m → (P : Set ℝ²) ⊆ Metric.closedBall 0 1 →
      Hit P (C * (m : ℝ) ^ ε / (m : ℝ) ^ ((2 : ℝ) / 3))

lemma scale_width {n m : ℕ} (hn : 0 < n) (h₁ : m ≤ n) (h₂ : n ≤ 2 * m)
    {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C) :
    C * (m : ℝ) ^ ε / (m : ℝ) ^ ((2 : ℝ) / 3) ≤
      2 * C * (n : ℝ) ^ ε / (n : ℝ) ^ ((2 : ℝ) / 3) := by
  have hm : 0 < m := by omega
  have ha : (m : ℝ) ^ ε ≤ (n : ℝ) ^ ε :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast h₁) hε.le
  have hb : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ 2 * (m : ℝ) ^ ((2 : ℝ) / 3) := by
    calc
      _ ≤ (2 * (m : ℝ)) ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast h₂) (by norm_num)
      _ = (2 : ℝ) ^ ((2 : ℝ) / 3) * (m : ℝ) ^ ((2 : ℝ) / 3) :=
        Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ _ := by
        gcongr
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by norm_num : (2 : ℝ) / 3 ≤ 1)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ C * (n : ℝ) ^ ε * (2 * (m : ℝ) ^ ((2 : ℝ) / 3)) := by gcongr
    _ = _ := by ring

lemma combine {x : ℝ} (hx : 0 < x) (C ε : ℝ) :
    8 / Real.sqrt x * (2 * C * x ^ ε / x ^ ((2 : ℝ) / 3)) * x ^ ((7 : ℝ) / 6) =
      16 * C * x ^ ε := by
  rw [Real.sqrt_eq_rpow, show (7 : ℝ) / 6 = 1 / 2 + 2 / 3 by norm_num, Real.rpow_add hx]
  have h₁ := Real.rpow_pos_of_pos hx (1 / 2)
  have h₂ := Real.rpow_pos_of_pos hx (2 / 3)
  field_simp
  ring

theorem of_incidence (h : IncidenceBound) :
    ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      α ≪ (fun n ↦ upperBarrier n * (n : ℝ) ^ o n) := by
  apply from_powers
  intro ε hε
  obtain ⟨C, hC, hinc⟩ := h ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 hinc
  refine ⟨16 * C, ?_⟩
  filter_upwards [eventually_ge_atTop 16, eventually_ge_atTop (2 * N)] with n hn hn'
  have hn₀ : 0 < n := by omega
  let w := 2 * C * (n : ℝ) ^ ε / (n : ℝ) ^ ((2 : ℝ) / 3)
  have hw : 0 ≤ w := by unfold w; positivity
  have hat : ‖α n‖ ≤ 8 / Real.sqrt n * w := by
    apply finite_transfer hn hw
    intro P hs hP
    obtain ⟨Q, hQ, hcard⟩ := Finset.exists_subset_card_eq (show n / 2 + n % 2 ≤ P.card by omega)
    have hhit := hN Q.card (by omega) Q rfl (fun _ hq => hs (hQ hq))
    intro u hu
    obtain ⟨p, hp, q, hq, hpq, hd⟩ :=
      hhit.mono (scale_width hn₀ (by omega : Q.card ≤ n) (by omega) hε hC)
        u (fun p hp => hu p (hQ hp))
    exact ⟨p, hQ hp, q, hQ hq, hpq, hd⟩
  exact (mul_le_mul_of_nonneg_right hat (by positivity : 0 ≤ (n : ℝ) ^ ((7 : ℝ) / 6))).trans
    (combine (by positivity : 0 < (n : ℝ)) C ε).le

/- Rescaling point-line pairs in phase space -/

structure Flags where
  x : ℝ² → ℝ
  y : ℝ² → ℝ
  m : ℝ² → ℝ

def Flags.gap (F : Flags) (p q : ℝ²) : ℝ :=
  F.y q - F.y p - F.m p * (F.x q - F.x p)

def Flags.bounded (F : Flags) (P : Finset ℝ²) : Prop :=
  ∀ p ∈ P, |F.x p| ≤ 1 ∧ |F.y p| ≤ 1 ∧ |F.m p| ≤ 1

def Flags.separated (F : Flags) (P : Finset ℝ²) (δ : ℝ) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, p ≠ q → δ < |F.gap p q|

def Flags.inside (F : Flags) (P : Finset ℝ²) (a b c u w : ℝ) : Prop :=
  ∀ p ∈ P, |F.x p - a| ≤ u ∧ |F.y p - b - c * (F.x p - a)| ≤ u * w ∧
    |F.m p - c| ≤ w

def Flags.regular (F : Flags) (P : Finset ℝ²) (δ s : ℝ) : Prop :=
  ∀ Q ⊆ P, ∀ a b c u w : ℝ, 0 < u → u ≤ 1 → 0 < w → w ≤ 1 → δ ≤ u * w →
    F.inside Q a b c u w → (Q.card : ℝ) ≤ 4 * (u * w) ^ s * P.card

noncomputable def Flags.zoom (F : Flags) (a b c u w : ℝ) : Flags where
  x p := (F.x p - a) / u
  y p := (F.y p - b - c * (F.x p - a)) / (u * w)
  m p := (F.m p - c) / w

lemma Flags.zoom_bounded {F : Flags} {P : Finset ℝ²} {a b c u w : ℝ}
    (hu : 0 < u) (hw : 0 < w) (h : F.inside P a b c u w) :
    (F.zoom a b c u w).bounded P := by
  intro p hp
  obtain ⟨h₁, h₂, h₃⟩ := h p hp
  simp only [zoom, abs_div, abs_of_pos hu, abs_of_pos hw, abs_of_pos (mul_pos hu hw),
    div_le_iff₀ hu, div_le_iff₀ hw, div_le_iff₀ (mul_pos hu hw), one_mul]
  exact ⟨h₁, h₂, h₃⟩

lemma Flags.zoom_gap (F : Flags) (p q : ℝ²) (a b c : ℝ) {u w : ℝ}
    (hu : 0 < u) (hw : 0 < w) :
    (F.zoom a b c u w).gap p q = F.gap p q / (u * w) := by
  simp only [gap, zoom]
  field_simp
  ring

lemma Flags.zoom_separated {F : Flags} {P Q : Finset ℝ²} {δ u w : ℝ}
    (h : F.separated P δ) (hQ : Q ⊆ P) (a b c : ℝ) (hu : 0 < u) (hw : 0 < w) :
    (F.zoom a b c u w).separated Q (δ / (u * w)) := by
  intro p hp q hq hpq
  rw [zoom_gap _ _ _ _ _ _ hu hw, abs_div, abs_of_pos (mul_pos hu hw)]
  exact div_lt_div_of_pos_right (h p (hQ hp) q (hQ hq) hpq) (mul_pos hu hw)

def RegularBound : Prop :=
  ∀ s : ℝ, 3 / 2 < s → s ≤ 2 → ∃ K : ℝ, 0 < K ∧
    ∀ (δ : ℝ), 0 < δ → δ ≤ 1 → ∀ (F : Flags) (P : Finset ℝ²),
      F.bounded P → F.separated P δ → F.regular P δ s → (P.card : ℝ) * δ ^ s ≤ K

lemma small_box {s t : ℝ} (hs' : s ≤ 2) (ht : 0 < t) (ht' : t ≤ 1)
    {P Q : Finset ℝ²} (hq : Q ⊆ P)
    (h : 4 * t ^ s * (P.card : ℝ) < Q.card) : t < 1 / 2 := by
  have hc : (Q.card : ℝ) ≤ P.card := by exact_mod_cast Finset.card_le_card hq
  by_contra! hn
  have ht₂ : (1 : ℝ) / 4 ≤ t ^ s := by
    calc
      _ ≤ t ^ (2 : ℝ) := by rw [Real.rpow_two]; nlinarith
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge ht ht' hs'
  have h₁ : 1 ≤ 4 * t ^ s := by linarith
  exact (not_lt_of_ge ((one_mul (P.card : ℝ)).symm.le.trans
    (mul_le_mul_of_nonneg_right h₁ (by positivity)))) (h.trans_le hc)

lemma zoom_mass {s δ t A B : ℝ} (hδ : 0 < δ) (ht : 0 < t) (hA : 0 ≤ A)
    (h : 4 * t ^ s * A < B) : A * δ ^ s ≤ B * (δ / t) ^ s := by
  rw [Real.div_rpow hδ.le ht.le, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  have h₁ : t ^ s * A ≤ B := by nlinarith [mul_nonneg (Real.rpow_pos_of_pos ht s).le hA]
  calc
    _ = t ^ s * A * δ ^ s := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h₁ (by positivity)

lemma remove_regularity (h : RegularBound) {s : ℝ} (hs : 3 / 2 < s) (hs' : s ≤ 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ (F : Flags) (P : Finset ℝ²),
      F.bounded P → F.separated P δ → (P.card : ℝ) * δ ^ s ≤ K := by
  obtain ⟨K, hK, hreg⟩ := h s hs hs'
  refine ⟨K, hK, ?_⟩
  suffices ∀ k : ℕ, ∀ δ : ℝ, (1 / 2 : ℝ) ^ k ≤ δ → δ ≤ 1 →
      ∀ (F : Flags) (P : Finset ℝ²), F.bounded P → F.separated P δ →
        (P.card : ℝ) * δ ^ s ≤ K by
    intro δ hδ hδ'
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
    exact this k δ hk.le hδ'
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro δ hk hδ' F P hb hsep
    have hδ : 0 < δ := lt_of_lt_of_le (by positivity) hk
    by_cases hr : F.regular P δ s
    · exact hreg δ hδ hδ' F P hb hsep hr
    unfold Flags.regular at hr
    push Not at hr
    obtain ⟨Q, hQ, a, b, c, u, w, hu, hu', hw, hw', hδuw, hin, hbad⟩ := hr
    have ht := mul_pos hu hw
    have ht' := mul_le_one₀ hu' hw.le hw'
    have hsmall := small_box hs' ht ht' hQ hbad
    refine (zoom_mass hδ ht (by positivity) hbad).trans ?_
    cases k with
    | zero => rw [pow_zero] at hk; linarith
    | succ k =>
      rw [pow_succ] at hk
      have hh : (1 / 2 : ℝ) ^ k ≤ δ / (u * w) := by
        rw [le_div_iff₀ ht]
        exact (mul_le_mul_of_nonneg_left hsmall.le (by positivity)).trans hk
      exact ih k (Nat.lt_succ_self k) _ hh ((div_le_one ht).mpr hδuw) _ _
        (Flags.zoom_bounded hu hw hin) (Flags.zoom_separated hsep hQ a b c hu hw)

/- The two coordinate charts for lines in the disk -/

lemma area_coords (a b : ℝ²) :
    positiveOrientation.areaForm a b = a 0 * b 1 - a 1 * b 0 := by
  have h := EuclideanGeometry.triangle_area_eq_det a b 0
  simp [EuclideanGeometry.triangle_area, Matrix.det_fin_three] at h
  linarith

lemma choose_chart (P : Finset ℝ²) (u : ℝ² → ℝ²) :
    ∃ Q ⊆ P, P.card ≤ 2 * Q.card ∧ ∃ i j : Fin 2,
      ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) ∧ ∀ p ∈ Q, |u p j| ≤ |u p i| := by
  classical
  let A (p : ℝ²) := |u p 1| ≤ |u p 0|
  have h := Finset.card_filter_add_card_filter_not (s := P) A
  by_cases hA : P.card ≤ 2 * (P.filter A).card
  · exact ⟨P.filter A, Finset.filter_subset _ _, hA, 0, 1, Or.inl ⟨rfl, rfl⟩,
      fun _ hp => (Finset.mem_filter.mp hp).2⟩
  · refine ⟨P.filter (fun p => ¬ A p), Finset.filter_subset _ _, by omega,
      1, 0, Or.inr ⟨rfl, rfl⟩, ?_⟩
    intro p hp
    exact le_of_not_ge (Finset.mem_filter.mp hp).2

lemma chart_nonzero {v : ℝ²} (hv : ‖v‖ = 1) {i j : Fin 2}
    (hij : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) (h : |v j| ≤ |v i|) : v i ≠ 0 := by
  intro he
  have he' : v j = 0 := abs_nonpos_iff.mp (by simpa [he] using h)
  have hv' : v = 0 := by
    ext k
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases k <;> simp [he, he']
  simp [hv'] at hv

noncomputable def chart (u : ℝ² → ℝ²) (i j : Fin 2) : Flags where
  x p := p i
  y p := p j
  m p := u p j / u p i

lemma chart_distance (u : ℝ² → ℝ²) (p q : ℝ²) (i j : Fin 2)
    (hij : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) (hu : ‖u p‖ = 1)
    (hn : u p i ≠ 0) :
    |positiveOrientation.areaForm (u p) (q - p)| ≤ |(chart u i j).gap p q| := by
  have ha : |u p i| ≤ 1 := by simpa [hu] using PiLp.norm_apply_le (u p) i
  have he : u p i * (chart u i j).gap p q =
      u p i * (q j - p j) - u p j * (q i - p i) := by
    simp only [Flags.gap, chart]
    field_simp
  have hd : |positiveOrientation.areaForm (u p) (q - p)| =
      |u p i * (chart u i j).gap p q| := by
    rw [area_coords, he]
    simp only [PiLp.sub_apply]
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact abs_sub_comm _ _
  rw [hd, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) ha

lemma flags_of_miss {P : Finset ℝ²} {δ : ℝ} (hs : (P : Set ℝ²) ⊆ Metric.closedBall 0 1)
    (h : ¬ Hit P δ) :
    ∃ (Q : Finset ℝ²) (F : Flags), P.card ≤ 2 * Q.card ∧ F.bounded Q ∧ F.separated Q δ := by
  unfold Hit at h
  push Not at h
  obtain ⟨u, hu, hg⟩ := h
  obtain ⟨Q, hQ, hc, i, j, hij, hdir⟩ := choose_chart P u
  have hn (p) (hp : p ∈ Q) := chart_nonzero (hu p (hQ hp)) hij (hdir p hp)
  refine ⟨Q, chart u i j, hc, ?_, ?_⟩
  · intro p hp
    refine ⟨abs_le.mpr (coord (hs (hQ hp)) i), abs_le.mpr (coord (hs (hQ hp)) j), ?_⟩
    simp only [chart, abs_div]
    exact (div_le_one (abs_pos.mpr (hn p hp))).mpr (hdir p hp)
  · intro p hp q hq hpq
    exact (hg p (hQ hp) q (hQ hq) hpq).trans_le
      (chart_distance u p q i j hij (hu p (hQ hp)) (hn p hp))

/- Passing from packing exponents to incidence widths -/

lemma power_identity {x : ℝ} (hx : 0 < x) (e s : ℝ) :
    x * (x ^ e / x ^ ((2 : ℝ) / 3)) ^ s = x ^ (1 + (e - 2 / 3) * s) := by
  rw [Real.rpow_add hx, Real.rpow_one, Real.rpow_mul hx.le, Real.rpow_sub hx]

lemma regular_implies_incidence (h : RegularBound) : IncidenceBound := by
  intro ε hε
  let e := min ε (1 / 4)
  have he : 0 < e := lt_min hε (by norm_num)
  have he' : e ≤ 1 / 4 := min_le_right _ _
  let s := 3 / 2 + e
  have hs : 3 / 2 < s := by unfold s; linarith
  have hs' : s ≤ 2 := by unfold s; linarith
  obtain ⟨K, _, hk⟩ := remove_regularity h hs hs'
  have hx : 0 < 1 + (e - 2 / 3) * s := by unfold s; nlinarith
  have hlarge : ∀ᶠ m : ℕ in atTop, 2 * K < (m : ℝ) ^ (1 + (e - 2 / 3) * s) :=
    ((tendsto_rpow_atTop hx).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop _)
  refine ⟨1, zero_lt_one, ?_⟩
  filter_upwards [hlarge, eventually_ge_atTop 1] with m hbig hm
  intro P hcard hP
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ := zero_lt_one.trans_le hm'
  let δ := (m : ℝ) ^ e / (m : ℝ) ^ ((2 : ℝ) / 3)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1 := (div_le_one (by positivity)).mpr
    (Real.rpow_le_rpow_of_exponent_le hm' (by linarith))
  rw [one_mul]
  refine Hit.mono (w := δ) ?_ (div_le_div_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hm' (min_le_left _ _)) (by positivity))
  by_contra hmiss
  obtain ⟨Q, F, hc, hb, hsep⟩ := flags_of_miss hP hmiss
  rw [hcard] at hc
  rw [← power_identity hm₀] at hbig
  have hbound := hk δ hδ hδ' F Q hb hsep
  have hc' : (m : ℝ) ≤ 2 * (Q.card : ℝ) := by exact_mod_cast hc
  have hmass : (m : ℝ) * δ ^ s ≤ 2 * K := calc
    _ ≤ (2 * Q.card : ℝ) * δ ^ s := mul_le_mul_of_nonneg_right hc' (by positivity)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hbound (by norm_num)
  exact hbig.not_ge hmass

theorem of_regular_bound (h : RegularBound) :
    ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      α ≪ (fun n ↦ upperBarrier n * (n : ℝ) ^ o n) :=
  of_incidence (regular_implies_incidence h)

/- Packing and the diagonal contribution to the incidence count -/

def Flags.spaced (F : Flags) (P : Finset ℝ²) (δ : ℝ) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
    δ / 2 < |F.x q - F.x p| ∨ δ / 2 < |F.y q - F.y p|

lemma spacing {F : Flags} {P : Finset ℝ²} {δ : ℝ}
    (hb : F.bounded P) (hsep : F.separated P δ) : F.spaced P δ := by
  intro p hp q hq hpq
  by_contra! h
  apply (hsep p hp q hq hpq).not_ge
  unfold Flags.gap
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  linarith [mul_le_of_le_one_left (abs_nonneg (F.x q - F.x p)) (hb p hp).2.2]

lemma packing {F : Flags} {P : Finset ℝ²} {δ : ℝ} (hδ : 0 < δ)
    (hb : F.bounded P) (hsep : F.separated P δ) :
    P.card ≤ (⌊4 / δ⌋₊ + 1) * (⌊4 / δ⌋₊ + 1) := by
  let k (x : ℝ) := ⌊(x + 1) * (2 / δ)⌋₊
  let T := Finset.range (⌊4 / δ⌋₊ + 1)
  have hr : 0 < 2 / δ := by positivity
  have hk (x : ℝ) (hx : |x| ≤ 1) : k x ∈ T := by
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    apply Nat.floor_mono
    calc
      _ ≤ 2 * (2 / δ) := mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp hx).2]) hr.le
      _ = _ := by ring
  have hwidth (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (h : k x = k y) :
      |x - y| ≤ δ / 2 := by
    refine (cell_width hr (abs_le.mp hx).1 (abs_le.mp hy).1 h).trans ?_
    rw [div_div_eq_mul_div, one_mul]
  let g (p : ℝ²) := (k (F.x p), k (F.y p))
  have hmap : Set.MapsTo g P (T ×ˢ T : Finset (ℕ × ℕ)) :=
    fun p hp => Finset.mem_product.mpr ⟨hk _ (hb p hp).1, hk _ (hb p hp).2.1⟩
  have hinj : Set.InjOn g P := by
    intro p hp q hq he
    by_contra hne
    rcases spacing hb hsep p hp q hq hne with h | h
    · exact h.not_ge (hwidth _ _ (hb q hq).1 (hb p hp).1 (congrArg Prod.fst he.symm))
    · exact h.not_ge (hwidth _ _ (hb q hq).2.1 (hb p hp).2.1 (congrArg Prod.snd he.symm))
  simpa only [T, Finset.card_product, Finset.card_range] using
    Finset.card_le_card_of_injOn g hmap hinj

lemma packing_sq {F : Flags} {P : Finset ℝ²} {δ : ℝ} (hδ : 0 < δ)
    (hb : F.bounded P) (hsep : F.separated P δ) :
    (P.card : ℝ) * δ ^ 2 ≤ (4 + δ) ^ 2 := by
  have h : (P.card : ℝ) ≤ ((⌊4 / δ⌋₊ : ℝ) + 1) ^ 2 := by
    rw [sq]
    exact_mod_cast packing hδ hb hsep
  have hf := (le_div_iff₀ hδ).mp (Nat.floor_le (show 0 ≤ 4 / δ by positivity))
  calc
    _ ≤ ((⌊4 / δ⌋₊ : ℝ) + 1) ^ 2 * δ ^ 2 := mul_le_mul_of_nonneg_right h (by positivity)
    _ = (((⌊4 / δ⌋₊ : ℝ) + 1) * δ) ^ 2 := (mul_pow _ _ _).symm
    _ ≤ _ := by gcongr; linarith

noncomputable def Flags.count (F : Flags) (P : Finset ℝ²) (δ : ℝ) : ℕ :=
  ∑ p ∈ P, (P.filter fun q => |F.gap p q| ≤ δ).card

lemma count_eq_card {F : Flags} {P : Finset ℝ²} {δ : ℝ} (hδ : 0 ≤ δ)
    (hsep : F.separated P δ) : F.count P δ = P.card := by
  classical
  have hf (p) (hp : p ∈ P) : (P.filter fun q => |F.gap p q| ≤ δ) = {p} := by
    ext q
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hq, h⟩
      exact by_contra fun hne => (hsep p hp q hq (Ne.symm hne)).not_ge h
    · rintro rfl
      exact ⟨hp, by simpa [Flags.gap]⟩
  unfold Flags.count
  calc
    _ = ∑ _p ∈ P, 1 := Finset.sum_congr rfl fun p hp => by rw [hf p hp, Finset.card_singleton]
    _ = _ := by simp

/- A lower bound obtained from pairs of point cells and line cells -/

noncomputable def Flags.intercept (F : Flags) (p : ℝ²) := F.y p - F.m p * F.x p

noncomputable def Flags.points (F : Flags) (P : Finset ℝ²) (r : ℝ) (z : ℝ²) :=
  P.filter fun p => |F.x p - F.x z| ≤ r ∧ |F.y p - F.y z| ≤ r

noncomputable def Flags.lines (F : Flags) (P : Finset ℝ²) (r : ℝ) (z : ℝ²) :=
  P.filter fun p => |F.m p - F.m z| ≤ r ∧ |F.intercept p - F.intercept z| ≤ r

noncomputable def Flags.block (F : Flags) (P : Finset ℝ²) (r : ℝ) (z : ℝ²) :=
  F.lines P r z ×ˢ F.points P r z

lemma block_gap {P : Finset ℝ²} {F : Flags} {z p q : ℝ²} {r : ℝ}
    (hb : F.bounded P) (hz : z ∈ P) (h : (p,q) ∈ F.block P (r / 16) z) :
    (p,q) ∈ P ×ˢ P ∧ |F.gap p q| ≤ r / 4 := by
  obtain ⟨hl, ht⟩ := Finset.mem_product.mp h
  obtain ⟨hp, hm, hi⟩ := Finset.mem_filter.mp hl
  obtain ⟨hq, hx, hy⟩ := Finset.mem_filter.mp ht
  refine ⟨Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩
  have he : F.gap p q = (F.y q - F.y z) - F.m p * (F.x q - F.x z) -
      (F.m p - F.m z) * F.x z - (F.intercept p - F.intercept z) := by
    unfold Flags.gap Flags.intercept
    ring
  have h₁ : |F.m p * (F.x q - F.x z)| ≤ r / 16 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hb p hp).2.2).trans hx
  have h₂ : |(F.m p - F.m z) * F.x z| ≤ r / 16 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hb z hz).1).trans hm
  rw [he]
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add ((abs_sub _ _).trans (add_le_add hy h₁)) h₂)) hi |>.trans ?_)
  linarith

lemma count_product (F : Flags) (P : Finset ℝ²) (r : ℝ) :
    F.count P r = ((P ×ˢ P).filter fun t => |F.gap t.1 t.2| ≤ r).card := by
  simp only [Flags.count, Finset.card_filter, Finset.sum_product]

noncomputable def Flags.start (F : Flags) (P Z : Finset ℝ²) (r : ℝ) : ℕ :=
  ∑ z ∈ Z, (F.lines P (r / 16) z).card * (F.points P (r / 16) z).card

lemma initial {P Z : Finset ℝ²} {F : Flags} {r : ℝ} (hb : F.bounded P) (hz : Z ⊆ P)
    (hd : (Z : Set ℝ²).PairwiseDisjoint (F.block P (r / 16))) :
    F.start P Z r ≤ F.count P (r / 4) := by
  classical
  have hs : Z.biUnion (F.block P (r / 16)) ⊆
      ((P ×ˢ P).filter fun t => |F.gap t.1 t.2| ≤ r / 4) := by
    rintro ⟨p, q⟩ h
    obtain ⟨z, hzp, hmem⟩ := Finset.mem_biUnion.mp h
    exact Finset.mem_filter.mpr (block_gap hb (hz hzp) hmem)
  rw [count_product]
  have h := Finset.card_le_card hs
  rw [Finset.card_biUnion hd] at h
  simpa only [Flags.block, Finset.card_product, Flags.start] using h

lemma disjoint_blocks {P Z : Finset ℝ²} {F : Flags} {t : ℝ}
    (h : ∀ a ∈ Z, ∀ b ∈ Z, a ≠ b →
      2 * t < |F.x a - F.x b| ∨ 2 * t < |F.y a - F.y b| ∨ 2 * t < |F.m a - F.m b|) :
    (Z : Set ℝ²).PairwiseDisjoint (F.block P t) := by
  intro a ha b hb hab
  apply Finset.disjoint_left.mpr
  rintro ⟨p,q⟩ h₁ h₂
  obtain ⟨hpa, hqa⟩ := Finset.mem_product.mp h₁
  obtain ⟨hpb, hqb⟩ := Finset.mem_product.mp h₂
  have ha' := (Finset.mem_filter.mp hqa).2
  have hb' := (Finset.mem_filter.mp hqb).2
  have hm := (Finset.mem_filter.mp hpa).2.1
  have hm' := (Finset.mem_filter.mp hpb).2.1
  have aux {x a b : ℝ} (hu : |x - a| ≤ t) (hv : |x - b| ≤ t) : |a - b| ≤ 2 * t := by
    rw [abs_le] at hu hv ⊢
    constructor <;> linarith
  rcases h a ha b hb hab with hx | hy | hs
  · exact hx.not_ge (aux ha'.1 hb'.1)
  · exact hy.not_ge (aux ha'.2 hb'.2)
  · exact hs.not_ge (aux hm hm')

/- Dyadic incidence estimates and the effect of separation -/

noncomputable def Flags.cost (F : Flags) (P : Finset ℝ²) (r : ℝ) :=
  (P.card : ℝ) * Real.sqrt ((P.sup fun z => (F.points P (32 * r) z).card : ℕ) *
    (P.sup fun z => (F.lines P (32 * r) z).card : ℕ) / (r ^ 3 : ℝ))

def HighLow : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (F : Flags) (P : Finset ℝ²), F.bounded P →
    ∃ B : ℝ → ℝ, ∀ r : ℝ, 0 < r → r ≤ 1 →
      (F.count P (r / 4) : ℝ) / r ≤ B r ∧ B r ≤ (F.count P r : ℝ) / r ∧
        (2 * r ≤ 1 → B (2 * r) ≤ B r + C * F.cost P r)

def Flags.effective (F : Flags) (P : Finset ℝ²) (δ C : ℝ) : Prop :=
  ∃ (k : ℕ) (Z : Finset ℝ²), Z ⊆ P ∧
    let r := (2 : ℝ) ^ k * δ
    r ≤ 1 ∧ (Z : Set ℝ²).PairwiseDisjoint (F.block P (r / 16)) ∧
      (P.card : ℝ) / δ + C * ∑ i ∈ Finset.range k, F.cost P (2 ^ i * δ) <
        (F.start P Z r : ℝ) / r

lemma telescope {B E : ℝ → ℝ} {C δ : ℝ} (hδ : 0 < δ)
    (h : ∀ r : ℝ, 0 < r → 2 * r ≤ 1 → B (2 * r) ≤ B r + C * E r)
    (k : ℕ) (hk : (2 : ℝ) ^ k * δ ≤ 1) :
    B (2 ^ k * δ) ≤ B δ + C * ∑ i ∈ Finset.range k, E (2 ^ i * δ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc] at hk ⊢
    have hp : 0 < (2 : ℝ) ^ k * δ := by positivity
    rw [Finset.sum_range_succ, mul_add, ← add_assoc]
    exact (h _ hp hk).trans (add_le_add_left (ih (by linarith)) _)

lemma effective_hit {C δ : ℝ} {F : Flags} {P : Finset ℝ²}
    (hδ : 0 < δ) (hb : F.bounded P) (he : F.effective P δ C)
    (B : ℝ → ℝ) (hB : ∀ r : ℝ, 0 < r → r ≤ 1 →
      (F.count P (r / 4) : ℝ) / r ≤ B r ∧ B r ≤ (F.count P r : ℝ) / r ∧
        (2 * r ≤ 1 → B (2 * r) ≤ B r + C * F.cost P r)) :
    ¬ F.separated P δ := by
  intro hsep
  obtain ⟨k, Z, hZ, hk, hd, hlt⟩ := he
  have hp : 0 < (2 : ℝ) ^ k * δ := by positivity
  have h₀ : δ ≤ 1 := by
    have hpow : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    exact le_trans (le_mul_of_one_le_left hδ.le hpow) hk
  have hu := (hB δ hδ h₀).2.1
  rw [count_eq_card hδ.le hsep] at hu
  have hl := (hB _ hp hk).1
  have hstart : (F.start P Z (2 ^ k * δ) : ℝ) ≤ F.count P (2 ^ k * δ / 4) := by
    exact_mod_cast initial hb hZ hd
  have hstep : ∀ r : ℝ, 0 < r → 2 * r ≤ 1 → B (2 * r) ≤ B r + C * F.cost P r :=
    fun r hr hr' => (hB r hr (by linarith)).2.2 hr'
  exact hlt.not_ge ((div_le_div_of_nonneg_right hstart hp.le).trans
    (hl.trans ((telescope hδ hstep k hk).trans (by gcongr))))

/- Counting lines at several resolutions -/

lemma bin_index {x z r : ℝ} {k : ℕ} (hr : 0 < r) (h : |x - z| ≤ k * r) :
    ⌊(x - z + k * r) / (2 * r)⌋₊ ∈ Finset.range (k + 1) := by
  have hx := (abs_le.mp h).2
  apply Finset.mem_range.mpr
  apply Nat.lt_succ_of_le
  have ht : (x - z + k * r) / (2 * r) ≤ k := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  simpa only [Nat.floor_natCast] using Nat.floor_mono ht

lemma bin_diameter {x y z r : ℝ} {k : ℕ} (hr : 0 < r) (hx : |x - z| ≤ k * r)
    (hy : |y - z| ≤ k * r)
    (h : ⌊(x - z + k * r) / (2 * r)⌋₊ = ⌊(y - z + k * r) / (2 * r)⌋₊) :
    |x - y| ≤ 2 * r := by
  let a := (x - z + k * r) / (2 * r)
  let b := (y - z + k * r) / (2 * r)
  have ha : 0 ≤ a := div_nonneg (by linarith [(abs_le.mp hx).1]) (by positivity)
  have hb : 0 ≤ b := div_nonneg (by linarith [(abs_le.mp hy).1]) (by positivity)
  change ⌊a⌋₊ = ⌊b⌋₊ at h
  have ht : |a - b| ≤ 1 := by
    have h₁ := Nat.floor_le ha
    have h₂ := Nat.lt_floor_add_one a
    rw [h] at h₁ h₂
    rw [abs_le]
    constructor <;> linarith [Nat.floor_le hb, Nat.lt_floor_add_one b]
  have he : a - b = (x - y) / (2 * r) := by unfold a b; ring
  rw [he, abs_div, abs_of_pos (by positivity : 0 < 2 * r), div_le_one (by positivity)] at ht
  exact ht

lemma line_cover (F : Flags) (P : Finset ℝ²) (z : ℝ²) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    (F.lines P (k * r) z).card ≤
      (P.sup fun p => (F.lines P (2 * r) p).card) * ((k + 1) * (k + 1)) := by
  classical
  let T := Finset.range (k + 1)
  let L := F.lines P (k * r) z
  let g (x y : ℝ) := ⌊(x - y + k * r) / (2 * r)⌋₊
  let key (p : ℝ²) := (g (F.m p) (F.m z), g (F.intercept p) (F.intercept z))
  have hmap (p) (hp : p ∈ L) : key p ∈ T ×ˢ T := by
    obtain ⟨_, hx, hy⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_product.mpr ⟨bin_index hr hx, bin_index hr hy⟩
  let M := P.sup fun p => (F.lines P (2 * r) p).card
  have hf (b : ℕ × ℕ) (_hb : b ∈ T ×ˢ T) : (L.filter fun p => key p = b).card ≤ M := by
    rcases (L.filter fun p => key p = b).eq_empty_or_nonempty with he | ⟨p, hp⟩
    · rw [he, Finset.card_empty]; exact Nat.zero_le _
    obtain ⟨hp', hpkey⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpP, hpx, hpy⟩ := Finset.mem_filter.mp hp'
    have hsub : (L.filter fun q => key q = b) ⊆ F.lines P (2 * r) p := by
      intro q hq
      obtain ⟨hq', hqkey⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqP, hqx, hqy⟩ := Finset.mem_filter.mp hq'
      have he := hqkey.trans hpkey.symm
      exact Finset.mem_filter.mpr ⟨hqP, bin_diameter hr hqx hpx (congrArg Prod.fst he),
        bin_diameter hr hqy hpy (congrArg Prod.snd he)⟩
    exact (Finset.card_le_card hsub).trans (Finset.le_sup (f := fun p =>
      (F.lines P (2 * r) p).card) hpP)
  simpa only [T, Finset.card_product, Finset.card_range] using
    Finset.card_le_mul_card_image_of_maps_to hmap M hf

lemma line_cover_dyadic (F : Flags) (P : Finset ℝ²) (z : ℝ²) {r : ℝ} (hr : 0 < r) (j : ℕ) :
    ((F.lines P (2 ^ j * (16 * r)) z).card : ℝ) ≤
      (P.sup fun p => (F.lines P (32 * r) p).card : ℕ) * (4 * 4 ^ j : ℝ) := by
  have h := line_cover F P z (show 0 < 16 * r by positivity) (2 ^ j)
  rw [show (2 : ℝ) * (16 * r) = 32 * r by ring, Nat.cast_pow, Nat.cast_ofNat] at h
  have h' : (2 ^ j + 1) * (2 ^ j + 1) ≤ 4 * 4 ^ j := by
    calc
      _ ≤ (2 * 2 ^ j) * (2 * 2 ^ j) := by
        have hj : 1 ≤ (2 : ℕ) ^ j := Nat.one_le_pow j _ (by decide)
        gcongr <;> omega
      _ = 4 * 4 ^ j := by rw [mul_mul_mul_comm, ← mul_pow]; norm_num
  exact_mod_cast h.trans (Nat.mul_le_mul_left _ h')

/- The finite energy calculation for smoothed incidences -/

noncomputable def Flags.weight (F : Flags) (P : Finset ℝ²) (p q : ℝ²) (r : ℝ) (J : ℕ) :=
  ∑ j ∈ Finset.range J, if q ∈ F.lines P (2 ^ j * (16 * r)) p then (1 / 8 : ℝ) ^ j else 0

lemma weight_sum (F : Flags) (P : Finset ℝ²) (p : ℝ²) {r : ℝ} (hr : 0 < r) (J : ℕ) :
    (∑ q ∈ P, F.weight P p q r J) ≤
      8 * (P.sup fun z => (F.lines P (32 * r) z).card : ℕ) := by
  let M : ℝ := (P.sup fun z => (F.lines P (32 * r) z).card : ℕ)
  have hM : 0 ≤ M := by unfold M; positivity
  unfold Flags.weight
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ j ∈ Finset.range J, (4 * M) * (1 / 2 : ℝ) ^ j := by
      apply Finset.sum_le_sum
      intro j _
      let L := F.lines P (2 ^ j * (16 * r)) p
      have hL : L ⊆ P := Finset.filter_subset _ _
      have he : (P.filter fun q => q ∈ L) = L := by
        ext q
        exact Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨hL h, h⟩⟩
      rw [← Finset.sum_filter, show (P.filter fun q => q ∈ F.lines P (2 ^ j * (16 * r)) p) = L
        from he, Finset.sum_const, nsmul_eq_mul]
      calc
        _ ≤ M * (4 * 4 ^ j) * (1 / 8 : ℝ) ^ j :=
          mul_le_mul_of_nonneg_right (line_cover_dyadic F P p hr j) (by positivity)
        _ = _ := by
          rw [show (1 / 2 : ℝ) = 4 * (1 / 8) by norm_num, mul_pow]
          ring
    _ ≤ 8 * M := by
      rw [← Finset.mul_sum]
      nlinarith [mul_le_mul_of_nonneg_left (sum_geometric_two_le J) hM]

lemma gram_norm {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (P : Finset ℝ²) (v : ℝ² → V) (A : ℝ)
    (h : ∀ p ∈ P, (∑ q ∈ P, inner ℝ (v p) (v q)) ≤ A) :
    ‖∑ p ∈ P, v p‖ ^ 2 ≤ (P.card : ℝ) * A := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simpa only [inner_sum, Finset.sum_const, nsmul_eq_mul] using
    (Finset.sum_le_sum h)

lemma point_energy {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {F : Flags} {P : Finset ℝ²} {r K : ℝ} (hr : 0 < r) (hK : 0 < K) (v : ℝ² → V)
    (h : ∀ p ∈ P, ∀ q ∈ P, inner ℝ (v p) (v q) ≤
      if q ∈ F.points P (32 * r) p then K / r ^ 2 else 0) :
    ‖∑ p ∈ P, v p‖ ^ 2 ≤ (P.card : ℝ) *
      ((P.sup fun z => (F.points P (32 * r) z).card : ℕ) * (K / r ^ 2)) := by
  apply gram_norm
  intro p hp
  refine (Finset.sum_le_sum (h p hp)).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hsub : (P.filter fun q => q ∈ F.points P (32 * r) p) ⊆ F.points P (32 * r) p :=
    fun _ hq => (Finset.mem_filter.mp hq).2
  have hc := (Finset.card_le_card hsub).trans (Finset.le_sup
    (f := fun z => (F.points P (32 * r) z).card) hp)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)

lemma line_energy {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {F : Flags} {P : Finset ℝ²} {r K : ℝ} (hr : 0 < r) (hK : 0 < K) (J : ℕ) (v : ℝ² → V)
    (h : ∀ p ∈ P, ∀ q ∈ P, inner ℝ (v p) (v q) ≤ K / r * F.weight P p q r J) :
    ‖∑ p ∈ P, v p‖ ^ 2 ≤ (P.card : ℝ) *
      (K / r * (8 * (P.sup fun z => (F.lines P (32 * r) z).card : ℕ))) := by
  apply gram_norm
  intro p hp
  refine (Finset.sum_le_sum (h p hp)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (weight_sum F P p hr J) (by positivity)

lemma energy_product {x y n m l K r : ℝ} (hr : 0 < r) (hK : 0 < K) (hn : 0 ≤ n)
    (hm : 0 ≤ m) (hl : 0 ≤ l) (hx : x ^ 2 ≤ n * (m * (K / r ^ 2)))
    (hy : y ^ 2 ≤ n * (K / r * (8 * l))) :
    x * y ≤ 3 * K * (n * Real.sqrt (m * l / r ^ 3)) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow x y, mul_pow (3 * K), mul_pow n, Real.sq_sqrt (by positivity)]
  calc
    _ ≤ n * (m * (K / r ^ 2)) * (n * (K / r * (8 * l))) :=
      mul_le_mul hx hy (sq_nonneg y) ((sq_nonneg x).trans hx)
    _ ≤ _ := by
      field_simp
      nlinarith [show 0 ≤ n ^ 2 * m * l by positivity]

/- From a localized kernel factorization to a dyadic estimate -/

def KernelBound : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (F : Flags) (P : Finset ℝ²), F.bounded P →
    ∃ W : ℝ → ℝ² → ℝ² → ℝ, ∀ r : ℝ, 0 < r → r ≤ 1 →
      (∀ p ∈ P, ∀ q ∈ P,
        (if |F.gap p q| ≤ r / 4 then (1 : ℝ) else 0) ≤ W r p q ∧
          W r p q ≤ if |F.gap p q| ≤ r then 1 else 0) ∧
      (2 * r ≤ 1 → ∃ (d J : ℕ) (X Y : ℝ² → EuclideanSpace ℝ (Fin d)),
        ∀ p ∈ P, ∀ q ∈ P,
          W (2 * r) p q / (2 * r) - W r p q / r = inner ℝ (Y p) (X q) ∧
          inner ℝ (X p) (X q) ≤ (if q ∈ F.points P (32 * r) p then K / r ^ 2 else 0) ∧
          inner ℝ (Y p) (Y q) ≤ K / r * F.weight P p q r J)

lemma count_real (F : Flags) (P : Finset ℝ²) (t : ℝ) :
    (F.count P t : ℝ) = ∑ p ∈ P, ∑ q ∈ P, if |F.gap p q| ≤ t then (1 : ℝ) else 0 := by
  simp only [Flags.count, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

lemma high_low_of_kernel (h : KernelBound) : HighLow := by
  obtain ⟨K, hK, h⟩ := h
  refine ⟨3 * K, by positivity, ?_⟩
  intro F P hb
  obtain ⟨W, hw⟩ := h F P hb
  let B (r : ℝ) := (∑ p ∈ P, ∑ q ∈ P, W r p q) / r
  refine ⟨B, ?_⟩
  intro r hr hr'
  obtain ⟨hcut, hgram⟩ := hw r hr hr'
  rw [count_real, count_real]
  refine ⟨div_le_div_of_nonneg_right ?_ hr.le, div_le_div_of_nonneg_right ?_ hr.le, ?_⟩
  · exact Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => (hcut p hp q hq).1
  · exact Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => (hcut p hp q hq).2
  intro h2
  obtain ⟨d, J, X, Y, hxy⟩ := hgram h2
  have hpair : B (2 * r) - B r = inner ℝ (∑ p ∈ P, Y p) (∑ q ∈ P, X q) := by
    unfold B
    rw [sum_inner]
    simp only [Finset.sum_div, ← Finset.sum_sub_distrib, inner_sum]
    exact Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => (hxy p hp q hq).1
  apply sub_le_iff_le_add'.mp
  rw [hpair]
  have hx := point_energy (F := F) (P := P) hr hK X fun p hp q hq => (hxy p hp q hq).2.1
  have hy := line_energy (F := F) (P := P) hr hK J Y fun p hp q hq => (hxy p hp q hq).2.2
  refine (real_inner_le_norm _ _).trans ?_
  rw [mul_comm ‖∑ p ∈ P, Y p‖]
  unfold Flags.cost
  exact energy_product hr hK (by positivity) (by positivity) (by positivity) hx hy

/- A compact cutoff with a quadratic bound on mixed differences -/

noncomputable def ramp (x : ℝ) := (max x 0) ^ 2

noncomputable def stepUp (x : ℝ) := (ramp x - 2 * ramp (x-1) + ramp (x-2)) / 2

noncomputable def window (x : ℝ) := stepUp (x+4) - stepUp (x-2)

lemma step_low {x : ℝ} (hx : x ≤ 0) : stepUp x = 0 := by
  unfold stepUp ramp
  rw [max_eq_right hx, max_eq_right (by linarith : x - 1 ≤ 0),
    max_eq_right (by linarith : x - 2 ≤ 0)]
  norm_num

lemma step_high {x : ℝ} (hx : 2 ≤ x) : stepUp x = 1 := by
  unfold stepUp ramp
  rw [max_eq_left (by linarith : 0 ≤ x), max_eq_left (by linarith : 0 ≤ x - 1),
    max_eq_left (by linarith : 0 ≤ x - 2)]
  ring

lemma step_bounds (x : ℝ) : 0 ≤ stepUp x ∧ stepUp x ≤ 1 := by
  rcases le_total x 0 with h | h
  · rw [step_low h]; norm_num
  rcases le_total 2 x with h' | h'
  · rw [step_high h']; norm_num
  unfold stepUp ramp
  rw [max_eq_left h, max_eq_right (by linarith : x - 2 ≤ 0)]
  rcases le_total x 1 with h₁ | h₁
  · rw [max_eq_right (by linarith : x - 1 ≤ 0)]
    constructor <;> nlinarith
  · rw [max_eq_left (by linarith : 0 ≤ x - 1)]
    constructor <;> nlinarith [sq_nonneg (x-2)]

lemma window_one {x : ℝ} (h : |x| ≤ 2) : window x = 1 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  unfold window
  rw [step_high (by linarith), step_low (by linarith), sub_zero]

lemma window_zero {x : ℝ} (h : 4 ≤ |x|) : window x = 0 := by
  unfold window
  rcases le_abs.mp h with h | h
  · rw [step_high (by linarith), step_high (by linarith), sub_self]
  · rw [step_low (by linarith), step_low (by linarith), sub_self]

lemma window_bounds (x : ℝ) : 0 ≤ window x ∧ window x ≤ 1 := by
  unfold window
  rcases le_total 0 x with h | h
  · rw [step_high (by linarith)]
    constructor <;> linarith [step_bounds (x-2)]
  · rw [step_low (by linarith : x - 2 ≤ 0), sub_zero]
    exact step_bounds _

lemma window_cont : Continuous window := by unfold window stepUp ramp; fun_prop

lemma ramp_remainder (x a : ℝ) :
    |ramp (x+a) - ramp x - 2 * max x 0 * a| ≤ a ^ 2 := by
  unfold ramp
  rcases le_total 0 x with h | h <;> rcases le_total 0 (x+a) with h' | h'
  · rw [max_eq_left h, max_eq_left h', abs_le]; constructor <;> nlinarith
  · rw [max_eq_left h, max_eq_right h', abs_le]
    constructor <;> nlinarith [mul_nonpos_of_nonneg_of_nonpos h h', sq_nonneg (x+a)]
  · rw [max_eq_right h, max_eq_left h', abs_le]
    constructor <;> nlinarith [mul_nonpos_of_nonpos_of_nonneg h h']
  · rw [max_eq_right h, max_eq_right h']; simpa using sq_nonneg a

lemma ramp_diff {u v R : ℝ} (hu : |u| ≤ R) (hv : |v| ≤ R) (x : ℝ) :
    |ramp (x+u+v) - ramp (x+u) - ramp (x+v) + ramp x| ≤ 6 * R ^ 2 := by
  have hr := (abs_nonneg u).trans hu
  have h₁ := (sq_le_sq.mpr (hu.trans (le_abs_self R)))
  have h₂ := (sq_le_sq.mpr (hv.trans (le_abs_self R)))
  have h₃ : (u + v) ^ 2 ≤ (2 * R) ^ 2 :=
    sq_le_sq.mpr ((abs_add_le u v).trans (by linarith [le_abs_self (2 * R)]))
  rw [add_assoc x, abs_le]
  constructor <;> linarith [abs_le.mp (ramp_remainder x u), abs_le.mp (ramp_remainder x v),
    abs_le.mp (ramp_remainder x (u+v))]

lemma step_diff {u v R : ℝ} (hu : |u| ≤ R) (hv : |v| ≤ R) (x : ℝ) :
    |stepUp (x+u+v) - stepUp (x+u) - stepUp (x+v) + stepUp x| ≤ 12 * R ^ 2 := by
  unfold stepUp
  simp only [add_sub_right_comm x u, add_sub_right_comm x v, add_sub_right_comm (x+u) v]
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (ramp_diff hu hv x), abs_le.mp (ramp_diff hu hv (x-1)),
    abs_le.mp (ramp_diff hu hv (x-2))]

lemma window_diff {u v R : ℝ} (hu : |u| ≤ R) (hv : |v| ≤ R) (x : ℝ) :
    |window (x+u+v) - window (x+u) - window (x+v) + window x| ≤ 24 * R ^ 2 := by
  unfold window
  rw [show x+u+v+4 = x+4+u+v by ring, show x+u+4 = x+4+u by ring,
    show x+v+4 = x+4+v by ring, show x+u+v-2 = x-2+u+v by ring,
    show x+u-2 = x-2+u by ring, show x+v-2 = x-2+v by ring, abs_le]
  constructor <;> linarith [abs_le.mp (step_diff hu hv (x+4)), abs_le.mp (step_diff hu hv (x-2))]

/- Inner products of compactly supported strip indicators -/

noncomputable abbrev PlaneL2 := MeasureTheory.Lp ℝ 2 (volume : Measure (ℝ × ℝ))

def stripSet (l u m b r : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ioc l u ∧ p.2 ∈ Ioc (m*p.1+b) (m*p.1+b+r)}

noncomputable def sheet (l u m b r : ℝ) : ℝ × ℝ → ℝ :=
  (stripSet l u m b r).indicator fun p => Real.sqrt (window p.1)

lemma sheet_mem (l u m b r : ℝ) : MemLp (sheet l u m b r) 2 volume := by
  have hm : MeasurableSet (stripSet l u m b r) := by
    unfold stripSet
    simp only [mem_Ioc, ofPred_and]
    exact ((measurableSet_lt (by fun_prop) (by fun_prop)).inter
      (measurableSet_le (by fun_prop) (by fun_prop))).inter
      ((measurableSet_lt (by fun_prop) (by fun_prop)).inter
      (measurableSet_le (by fun_prop) (by fun_prop)))
  have hf : volume (stripSet l u m b r) ≠ ⊤ := by
    let D := |m| * (|l| + |u|) + |b| + |r|
    apply ne_of_lt
    refine lt_of_le_of_lt (measure_mono ?_) ((isCompact_Icc (a := l) (b := u)).prod
      (isCompact_Icc (a := -D) (b := D)) |>.measure_lt_top (μ := volume))
    rintro ⟨x,y⟩ ⟨⟨hx, hx'⟩, hy, hy'⟩
    change l < x at hx
    change x ≤ u at hx'
    change m*x+b < y at hy
    change y ≤ m*x+b+r at hy'
    refine ⟨⟨hx.le,hx'⟩, ?_⟩
    have h : |x| ≤ |l| + |u| := abs_le.mpr (by
      constructor <;> linarith [le_abs_self u, neg_le_abs l, abs_nonneg l, abs_nonneg u])
    have ht := mul_le_mul_of_nonneg_left h (abs_nonneg m)
    rw [← abs_mul] at ht
    change -D ≤ y ∧ y ≤ D
    unfold D
    constructor <;> linarith [abs_le.mp ht, le_abs_self r, abs_nonneg r,
      neg_le_abs b, le_abs_self b]
  apply (memLp_indicator_const 2 hm (1 : ℝ) (Or.inr hf)).mono'
  · exact ((Real.continuous_sqrt.comp (window_cont.comp continuous_fst)).measurable.indicator hm).aestronglyMeasurable
  filter_upwards with p
  unfold sheet
  by_cases h : p ∈ stripSet l u m b r
  · rw [indicator_of_mem h, indicator_of_mem h, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr (window_bounds p.1).2
  · simp [h]

noncomputable def patch (l u m b r : ℝ) : PlaneL2 :=
  (sheet_mem l u m b r).toLp _

noncomputable def overlap (a h b r : ℝ) := max (min (a+h) (b+r) - max a b) 0

lemma patch_inner (l u m b r L U n c s : ℝ) :
    inner ℝ (patch l u m b r) (patch L U n c s) =
      ∫ x in Ioc l u ∩ Ioc L U, window x * overlap (m*x+b) r (n*x+c) s := by
  have h : inner ℝ (patch l u m b r) (patch L U n c s) =
      ∫ p, sheet l u m b r p * sheet L U n c s p := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(sheet_mem l u m b r).coeFn_toLp, (sheet_mem L U n c s).coeFn_toLp]
      with p hp hq
    rw [Real.inner_apply]
    exact congrArg₂ (· * ·) hp hq
  have hint : Integrable (fun p => sheet l u m b r p * sheet L U n c s p)
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (sheet_mem l u m b r).integrable_mul (sheet_mem L U n c s)
  rw [h, Measure.volume_eq_prod, integral_prod _ hint, ← integral_indicator
    (measurableSet_Ioc.inter measurableSet_Ioc)]
  apply integral_congr_ae
  filter_upwards with x
  let T := Ioc (m*x+b) (m*x+b+r) ∩ Ioc (n*x+c) (n*x+c+s)
  by_cases hx : x ∈ Ioc l u ∩ Ioc L U
  · rw [indicator_of_mem hx]
    have he : (fun y => sheet l u m b r (x,y) * sheet L U n c s (x,y)) =
        T.indicator (fun _ => window x) := by
      funext y
      simp only [sheet, stripSet, mem_ofPred_eq, hx.1, hx.2, true_and, T,
        indicator_apply, mem_inter_iff]
      split_ifs <;> first | exact Real.mul_self_sqrt (window_bounds x).1 | simp_all
    rw [he, show T = _ from Ioc_inter_Ioc, integral_indicator measurableSet_Ioc,
      setIntegral_const, Real.volume_real_Ioc, smul_eq_mul, mul_comm]
    rfl
  · rw [indicator_of_notMem hx]
    apply integral_eq_zero_of_ae
    filter_upwards with y
    simp only [sheet, stripSet, indicator_apply, mem_ofPred_eq, Pi.zero_apply]
    split_ifs with h₁ h₂
    · exact (hx ⟨h₁.1,h₂.1⟩).elim
    all_goals simp

/- The exact two-scale identity for a box and a strip -/

lemma overlap_measure (a h b r : ℝ) :
    overlap a h b r = volume.real (Ioc a (a+h) ∩ Ioc b (b+r)) := by
  rw [Ioc_inter_Ioc, Real.volume_real_Ioc]
  rfl

lemma overlap_comm (a h b r : ℝ) : overlap a h b r = overlap b r a h := by
  rw [overlap_measure, overlap_measure, inter_comm]

lemma overlap_shift (a h b r t : ℝ) : overlap (a+t) h (b+t) r = overlap a h b r := by
  unfold overlap
  rw [add_right_comm a t, add_right_comm b t, min_add_add_right, max_add_add_right]
  simp

lemma overlap_le (a h b r : ℝ) (hr : 0 ≤ r) : overlap a h b r ≤ r := by
  unfold overlap
  exact max_le (by linarith [min_le_right (a+h) (b+r), le_max_right a b]) hr

lemma overlap_split (a h b r : ℝ) (hr : 0 ≤ r) :
    overlap a h b (2*r) = overlap a h b r + overlap a h (b+r) r := by
  rw [overlap_measure, overlap_measure, overlap_measure, show b+2*r=b+r+r by ring,
    ← Ioc_union_Ioc_eq_Ioc (by linarith : b ≤ b+r) (by linarith : b+r ≤ b+r+r),
    inter_union_distrib_left]
  exact measureReal_union (disjoint_of_subset inter_subset_right inter_subset_right
    (Ioc_disjoint_Ioc_of_le le_rfl)) (measurableSet_Ioc.inter measurableSet_Ioc)
    (measure_ne_top_of_subset inter_subset_right (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
    (measure_ne_top_of_subset inter_subset_right (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))

noncomputable def scan (a t w h m b r : ℝ) :=
  ∫ x in a..a+w, overlap (m*x+b) r t h

lemma scan_x (a t h m b r : ℝ) :
    scan a t (2*h) (2*h) m b r =
    scan a t h (2*h) m b r + scan a t h (2*h) m (b+m*h) r := by
  have hc : Continuous (fun x => overlap (m*x+b) r t (2*h)) := by unfold overlap; fun_prop
  unfold scan
  rw [show a+2*h=a+h+h by ring, ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable a (a+h)) (hc.intervalIntegrable (a+h) (a+h+h)),
    ← intervalIntegral.integral_comp_add_right (a := a) (b := a+h) _ h]
  simp only [mul_add, add_assoc, add_comm (m*h) b]

lemma scan_y (a t h m b r : ℝ) (hh : 0 ≤ h) :
    scan a t h (2*h) m b r = scan a t h h m b r + scan a t h h m (b-h) r := by
  have hc (d : ℝ) : Continuous (fun x => overlap (m*x+d) r t h) := by unfold overlap; fun_prop
  unfold scan
  rw [← intervalIntegral.integral_add ((hc b).intervalIntegrable _ _) ((hc (b-h)).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [overlap_split _ _ _ _ hh, ← overlap_shift (m*x+(b-h)) r t h h,
    show m*x+(b-h)+h=m*x+b by ring]

lemma scan_r (a t h m b r : ℝ) (hr : 0 ≤ r) :
    scan a t h h m b (2*r) = scan a t h h m b r + scan a t h h m (b+r) r := by
  have hc (d : ℝ) : Continuous (fun x => overlap (m*x+d) r t h) := by unfold overlap; fun_prop
  unfold scan
  rw [← intervalIntegral.integral_add ((hc b).intervalIntegrable _ _) ((hc (b+r)).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [overlap_comm, overlap_split _ _ _ _ hr, overlap_comm t h (m*x+b),
    overlap_comm t h (m*x+b+r), add_assoc]

abbrev Bits := Bool × Bool × Bool

noncomputable def offset (h m r : ℝ) (i : Bits) :=
  (if i.1 then m*h else 0) - (if i.2.1 then h else 0) + (if i.2.2 then r else 0)

lemma scan_double (a t h m b r : ℝ) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    scan a t (2*h) (2*h) m b (2*r) =
      ∑ i : Bits, scan a t h h m (b + offset h m r i) r := by
  rw [scan_x]
  simp only [scan_y _ _ _ _ _ _ hh, scan_r _ _ _ _ _ _ hr, Bits, Fintype.sum_prod_type,
    Fintype.sum_bool, offset, if_true, Bool.false_eq_true, if_false, add_zero, zero_add, neg_zero,
    sub_eq_add_neg, add_assoc]
  simp only [add_comm, add_left_comm, add_assoc]

lemma offset_small {m r : ℝ} (hm : |m| ≤ 1) (hr : 0 < r) (i : Bits) :
    |offset (r/16) m r i - r/2| ≤ r := by
  have hx := abs_le.mp (show |m * (r/16)| ≤ r/16 by
    rw [abs_mul, abs_of_pos (by positivity : 0 < r/16)]
    exact mul_le_of_le_one_left (by positivity) hm)
  unfold offset
  rw [abs_le]
  split_ifs <;> constructor <;> linarith

/- Strip correlation and cancellation under changes of intercept -/

noncomputable def ray (m b r : ℝ) := patch (-4) 4 m b r
noncomputable def tile (a t h : ℝ) := patch a (a+h) 0 t h
noncomputable def tent (r x : ℝ) := max (r - |x|) 0
noncomputable def corr (r d b t : ℝ) :=
  ∫ x : ℝ, window (x+t) * tent r (d*x+b)

lemma equal_overlap (a b r : ℝ) : overlap a r b r = tent r (a-b) := by
  unfold overlap tent
  rcases le_total a b with h | h
  · rw [min_eq_left (by linarith), max_eq_right h, abs_of_nonpos (by linarith : a-b ≤ 0)]
    congr 1
    ring
  · rw [min_eq_right (by linarith), max_eq_left h, abs_of_nonneg (by linarith : 0 ≤ a-b)]
    congr 1
    ring

lemma tent_bounds {r : ℝ} (hr : 0 ≤ r) (x : ℝ) : 0 ≤ tent r x ∧ tent r x ≤ r := by
  exact ⟨le_max_right _ _, max_le (sub_le_self _ (abs_nonneg _)) hr⟩

lemma tent_out {r x : ℝ} (h : r ≤ |x|) : tent r x = 0 :=
  max_eq_right (sub_nonpos.mpr h)

lemma ray_inner (m b n c r : ℝ) :
    inner ℝ (ray m b r) (ray n c r) = corr r (m-n) (b-c) 0 := by
  unfold ray corr
  rw [patch_inner, inter_self, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · apply integral_congr_ae
    filter_upwards with x
    rw [add_zero, equal_overlap, show m*x+b-(n*x+c)=(m-n)*x+(b-c) by ring]
  · intro x hx
    have hh : 4 ≤ |x| := by
      by_contra! h
      exact hx ⟨(abs_lt.mp h).1,(abs_lt.mp h).2.le⟩
    rw [window_zero hh, zero_mul]

lemma ray_tile (a t h m b r : ℝ) (ha : |a| ≤ 1) (hh : 0 ≤ h) (hh' : h ≤ 1) :
    inner ℝ (ray m b r) (tile a t h) = scan a t h h m b r := by
  unfold ray tile scan
  have hs : Ioc a (a+h) ⊆ Ioc (-4 : ℝ) 4 :=
    Ioc_subset_Ioc (by linarith [abs_le.mp ha]) (by linarith [abs_le.mp ha])
  rw [patch_inner, inter_eq_right.mpr hs, intervalIntegral.integral_of_le (by linarith : a ≤ a+h)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  have hw := window_one (show |x| ≤ 2 by
    rw [abs_le]; constructor <;> linarith [hx.1,hx.2,abs_le.mp ha])
  dsimp only
  rw [hw, one_mul, zero_mul, zero_add]

lemma corr_int (r d b t : ℝ) :
    Integrable (fun x => window (x+t) * tent r (d*x+b)) volume := by
  have hc : Continuous (fun x => window (x+t) * tent r (d*x+b)) := by
    unfold tent
    exact (window_cont.comp (continuous_id.add continuous_const)).mul (by fun_prop)
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -4-t) (b := 4-t))
  intro x hx
  change window (x+t) * tent r (d*x+b) ≠ 0 at hx
  have hw : |x+t| < 4 := by
    by_contra! h
    exact hx (by rw [window_zero h, zero_mul])
  exact ⟨by linarith [abs_lt.mp hw], by linarith [abs_lt.mp hw]⟩

lemma bounded_integral {f : ℝ → ℝ} {a R M : ℝ} (hR : 0 ≤ R) (_hM : 0 ≤ M)
    (h : ∀ x, |f x| ≤ M) (hs : ∀ x, R ≤ |x-a| → f x = 0) :
    |∫ x, f x| ≤ 2 * R * M := by
  have hi : Integrable ((Icc (a-R) (a+R)).indicator fun _ => M) volume := by
    rw [integrable_indicator_iff measurableSet_Icc]
    exact continuous_const.integrableOn_Icc
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun x => abs_nonneg _) hi ?_).trans ?_)
  · filter_upwards with x
    by_cases hx : x ∈ Icc (a-R) (a+R)
    · rw [indicator_of_mem hx]; exact h x
    · have ht : R ≤ |x-a| := by
        by_contra! h'
        exact hx ⟨by linarith [abs_lt.mp h'], by linarith [abs_lt.mp h']⟩
      rw [indicator_of_notMem hx, hs _ ht, abs_zero]
  · rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc,
      max_eq_left (by linarith : 0 ≤ a+R-(a-R)), smul_eq_mul]
    exact le_of_eq (by ring)

lemma corr_small {r : ℝ} (hr : 0 < r) (d b : ℝ) : |corr r d b 0| ≤ 8*r := by
  unfold corr
  refine (bounded_integral (a := 0) (R := 4) (by norm_num) hr.le ?_ ?_).trans (by norm_num)
  · intro x
    rw [abs_mul, abs_of_nonneg (window_bounds _).1, abs_of_nonneg (tent_bounds hr.le _).1]
    exact (mul_le_of_le_one_left (tent_bounds hr.le _).1 (window_bounds _).2).trans
      (tent_bounds hr.le _).2
  · intro x hx
    rw [add_zero, window_zero (by simpa using hx), zero_mul]

lemma corr_out {r d b : ℝ} (h : 4 * |d| + r ≤ |b|) : corr r d b 0 = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards with x
  rw [add_zero, Pi.zero_apply]
  rcases le_total 4 |x| with hx | hx
  · rw [window_zero hx, zero_mul]
  have ht : |b| ≤ |d*x+b| + |d*x| := by
    simpa using abs_sub (d*x+b) (d*x)
  have hu := mul_le_mul_of_nonneg_left hx (abs_nonneg d)
  rw [← abs_mul] at hu
  rw [tent_out (by linarith : r ≤ |d*x+b|), mul_zero]

lemma corr_move {d : ℝ} (hd : d ≠ 0) (r b e : ℝ) :
    corr r d (b+e) 0 = corr r d b (-e/d) := by
  unfold corr
  rw [← integral_add_right_eq_self (fun x => window (x+0) * tent r (d*x+(b+e))) (-e/d)]
  simp only [add_zero]
  have he (x : ℝ) : d * (x + -e/d) + (b+e) = d*x+b := by field_simp; ring
  simp_rw [he]

lemma corr_diff {r d u v : ℝ} (hr : 0 < r) (hd : d ≠ 0)
    (hu : |u| ≤ r / |d|) (hv : |v| ≤ r / |d|) (b : ℝ) :
    |corr r d b (u+v) - corr r d b u - corr r d b v + corr r d b 0| ≤
      48 * r * (r / |d|) ^ 3 := by
  unfold corr
  rw [← integral_sub (corr_int _ _ _ _) (corr_int _ _ _ _),
    ← integral_sub ((corr_int _ _ _ _).sub' (corr_int _ _ _ _)) (corr_int _ _ _ _),
    ← integral_add (((corr_int _ _ _ _).sub' (corr_int _ _ _ _)).sub' (corr_int _ _ _ _))
      (corr_int _ _ _ _)]
  refine (bounded_integral (a := -b/d) (R := r / |d|) (M := 24 * (r / |d|)^2 * r)
    (by positivity) (by positivity) ?_ ?_).trans (le_of_eq (by ring))
  · intro x
    rw [← sub_mul, ← sub_mul, ← add_mul, add_zero, ← add_assoc x u v, abs_mul,
      abs_of_nonneg (tent_bounds hr.le _).1]
    exact mul_le_mul (window_diff hu hv x) (tent_bounds hr.le _).2 (tent_bounds hr.le _).1
      (by positivity)
  · intro x hx
    have he : d*x+b=(x - -b/d)*d := by field_simp; ring
    have ht : r ≤ |d*x+b| := by rw [he,abs_mul]; exact (div_le_iff₀ (abs_pos.mpr hd)).mp hx
    simp only [tent_out ht,mul_zero,sub_zero,add_zero]

/- Decay of the inner product of two signed strips -/

noncomputable def mixed (r d b a e : ℝ) :=
  corr r d (b+(a-e)) 0 - corr r d (b+a) 0 - corr r d (b+ -e) 0 + corr r d b 0

lemma mixed_trivial {r : ℝ} (hr : 0 < r) (d b a e : ℝ) :
    mixed r d b a e ≤ 32 * r := by
  unfold mixed
  linarith [abs_le.mp (corr_small hr d (b+(a-e))), abs_le.mp (corr_small hr d (b+a)),
    abs_le.mp (corr_small hr d (b+ -e)), abs_le.mp (corr_small hr d b)]

lemma mixed_far {r d b a e : ℝ} (ha : |a| ≤ r) (he : |e| ≤ r)
    (h : 4 * |d| + 3*r ≤ |b|) : mixed r d b a e = 0 := by
  have hh (t : ℝ) (ht : |t| ≤ 2*r) : corr r d (b+t) 0 = 0 := by
    apply corr_out
    have hb : |b| ≤ |b+t| + |t| := by simpa using abs_sub (b+t) t
    linarith
  have hr := (abs_nonneg a).trans ha
  unfold mixed
  rw [hh (a-e) (by linarith [abs_sub a e]), hh a (by linarith),
    hh (-e) (by rw [abs_neg]; linarith), corr_out (by linarith : 4 * |d| + r ≤ |b|)]
  ring

lemma mixed_angle {r d b a e : ℝ} (hr : 0 < r) (ha : |a| ≤ r) (he : |e| ≤ r)
    (hd : d ≠ 0) : mixed r d b a e ≤ 48 * r * (r / |d|) ^ 3 := by
  have hu : |-a/d| ≤ r / |d| := by
    rw [abs_div, abs_neg]
    exact div_le_div_of_nonneg_right ha (abs_nonneg _)
  have hv : |-(-e)/d| ≤ r / |d| := by
    rw [abs_div, abs_neg, abs_neg]
    exact div_le_div_of_nonneg_right he (abs_nonneg _)
  unfold mixed
  rw [corr_move hd r b (a-e), corr_move hd r b a, corr_move hd r b (-e),
    show -(a-e)/d = -a/d + -(-e)/d by ring]
  exact (le_abs_self _).trans (corr_diff hr hd hu hv b)

lemma mixed_scale {r d b a e : ℝ} (hr : 0 < r) (ha : |a| ≤ r) (he : |e| ≤ r)
    (j : ℕ) (h : j = 0 ∨ 8 * 2 ^ j * r < max |d| |b|) :
    mixed r d b a e ≤ 48 * r * (1 / 8 : ℝ) ^ j := by
  rcases h with rfl | h
  · simpa only [pow_zero, mul_one] using
      (mixed_trivial hr d b a e).trans (show 32*r ≤ 48*r by linarith)
  by_cases hb : 4 * |d| + 3*r ≤ |b|
  · rw [mixed_far ha he hb]; positivity
  have hd : 2 ^ j * r ≤ |d| := by
    have ht := mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j)) hr.le
    rcases lt_max_iff.mp h with h' | h' <;> linarith
  have hd' : 0 < |d| := (by positivity : 0 < 2 ^ j * r).trans_le hd
  refine (mixed_angle hr ha he (abs_pos.mp hd')).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hr' : r / |d| ≤ (1/2 : ℝ)^j := by
    rw [one_div, inv_pow, ← one_div, div_le_div_iff₀ hd' (by positivity)]
    linarith
  calc
    _ ≤ ((1/2 : ℝ)^j)^3 := by gcongr
    _ = _ := by rw [← pow_mul, mul_comm j, pow_mul]; norm_num

noncomputable def band (m b r a : ℝ) := ray m (b-r/2+a) r - ray m (b-r/2) r

lemma band_inner (m b n c r a e : ℝ) :
    inner ℝ (band m b r a) (band n c r e) = mixed r (m-n) (b-c) a e := by
  unfold band mixed
  simp only [inner_sub_left, inner_sub_right, ray_inner]
  rw [show b-r/2+a-(c-r/2+e) = b-c+(a-e) by ring,
    show b-r/2+a-(c-r/2) = b-c+a by ring, show b-r/2-(c-r/2+e) = b-c+ -e by ring,
    show b-r/2-(c-r/2) = b-c by ring]
  ring

lemma intercept_le {F : Flags} {P : Finset ℝ²} (hb : F.bounded P) {p : ℝ²} (hp : p ∈ P) :
    |F.intercept p| ≤ 2 := by
  obtain ⟨hx,hy,hm⟩ := hb p hp
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  linarith [mul_le_one₀ hm (abs_nonneg _) hx]

lemma band_decay {F : Flags} {P : Finset ℝ²} {r : ℝ} (hr : 0 < r)
    (hb : F.bounded P) (J : ℕ) (hJ : 4 ≤ 2 ^ J * (16*r))
    {p q : ℝ²} (hp : p ∈ P) (hq : q ∈ P) {a e : ℝ} (ha : |a| ≤ r) (he : |e| ≤ r) :
    inner ℝ (band (F.m p) (F.intercept p) r a) (band (F.m q) (F.intercept q) r e) ≤
      48 * r * F.weight P p q r (J+1) := by
  classical
  let D := max |F.m p - F.m q| |F.intercept p - F.intercept q|
  have hD : D ≤ 4 := by
    apply max_le
    · linarith [abs_sub (F.m p) (F.m q), (hb p hp).2.2, (hb q hq).2.2]
    · linarith [abs_sub (F.intercept p) (F.intercept q), intercept_le hb hp, intercept_le hb hq]
  have hex : ∃ j : ℕ, D ≤ 2 ^ j * (16*r) := ⟨J, hD.trans hJ⟩
  let j := Nat.find hex
  have hs : D ≤ 2 ^ j * (16*r) := Nat.find_spec hex
  have hj : j ≤ J := Nat.find_min' hex (hD.trans hJ)
  have hl : j = 0 ∨ 8 * 2 ^ j * r < D := by
    rcases Nat.eq_zero_or_pos j with h | h
    · exact Or.inl h
    right
    have h₁ : 2 ^ (j-1) * (16*r) < D :=
      lt_of_not_ge (Nat.find_min hex (show j-1 < j by omega))
    rw [show (2 : ℝ) ^ j = 2 ^ (j-1) * 2 by rw [← pow_succ, Nat.sub_add_cancel h]]
    linarith
  rw [band_inner]
  refine (mixed_scale hr ha he j hl).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hm : q ∈ F.lines P (2 ^ j * (16*r)) p := by
    apply Finset.mem_filter.mpr
    rw [abs_sub_comm (F.m q), abs_sub_comm (F.intercept q)]
    exact ⟨hq, max_le_iff.mp hs⟩
  unfold Flags.weight
  refine le_trans ?_ (Finset.single_le_sum (f := fun i : ℕ =>
    if q ∈ F.lines P (2 ^ i * (16*r)) p then (1/8 : ℝ)^i else 0)
      (fun _ _ => by split <;> positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  simp [hm]

/- Smooth incidence weights and point localization -/

lemma tile_bound (a t b s : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    inner ℝ (tile a t h) (tile b s h) ≤ tent h (a-b) * tent h (t-s) := by
  unfold tile
  rw [patch_inner]
  simp only [zero_mul, zero_add, equal_overlap]
  have hc : Continuous (fun x => window x * tent h (t-s)) :=
    window_cont.mul continuous_const
  have hi : IntegrableOn (fun x => window x * tent h (t-s)) (Ioc a (a+h) ∩ Ioc b (b+h)) volume :=
    hc.integrableOn_Icc.mono_set (inter_subset_left.trans Ioc_subset_Icc_self)
  have hj : IntegrableOn (fun _ : ℝ => tent h (t-s)) (Ioc a (a+h) ∩ Ioc b (b+h)) volume :=
    continuous_const.integrableOn_Icc.mono_set (inter_subset_left.trans Ioc_subset_Icc_self)
  refine (setIntegral_mono_on hi hj (measurableSet_Ioc.inter measurableSet_Ioc)
    (fun x _ => mul_le_of_le_one_left (tent_bounds hh _).1 (window_bounds x).2)).trans ?_
  rw [setIntegral_const, smul_eq_mul, ← overlap_measure, equal_overlap]

noncomputable def pointVec (F : Flags) (r : ℝ) (p : ℝ²) :=
  (1 / (r/16)^2 : ℝ) • tile (F.x p) (F.y p) (r/16)

lemma pointVec_bound {F : Flags} {P : Finset ℝ²} {r : ℝ} (hr : 0 < r) (p : ℝ²)
    {q : ℝ²} (hq : q ∈ P) :
    inner ℝ (pointVec F r p) (pointVec F r q) ≤
      if q ∈ F.points P (32*r) p then 256 / r^2 else 0 := by
  unfold pointVec
  rw [real_inner_smul_left, real_inner_smul_right]
  have ht := tile_bound (F.x p) (F.y p) (F.x q) (F.y q) (show 0 ≤ r/16 by positivity)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht
    (by positivity : 0 ≤ 1 / (r/16)^2)) (by positivity : 0 ≤ 1 / (r/16)^2)).trans ?_
  split
  · have hb := tent_bounds (show 0 ≤ r/16 by positivity)
    refine le_trans (b := 1 / (r/16)^2 * (1 / (r/16)^2 * (r/16 * (r/16)))) ?_ ?_
    · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul (hb _).2 (hb _).2 (hb _).1 (by positivity)) (by positivity)) (by positivity)
    · exact le_of_eq (by field_simp; ring)
  · rename_i hn
    simp only [Flags.points, Finset.mem_filter, hq, true_and, abs_sub_comm (F.x q),
      abs_sub_comm (F.y q)] at hn
    rcases not_and_or.mp hn with h | h
    · rw [tent_out (by linarith : r/16 ≤ |F.x p - F.x q|)]
      simp
    · rw [tent_out (by linarith : r/16 ≤ |F.y p - F.y q|)]
      simp

lemma scan_bounds {a t h m b r : ℝ} (hh : 0 ≤ h) :
    0 ≤ scan a t h h m b r ∧ scan a t h h m b r ≤ h^2 := by
  unfold scan
  have hc : Continuous (fun x => overlap (m*x+b) r t h) := by unfold overlap; fun_prop
  have hh' : a ≤ a+h := by linarith
  refine ⟨intervalIntegral.integral_nonneg hh' (fun _ _ => le_max_right _ _), ?_⟩
  refine (intervalIntegral.integral_mono_on hh' (hc.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _) (fun x _ => overlap_le _ _ _ _ hh)).trans ?_
  rw [intervalIntegral.integral_const, smul_eq_mul]
  exact le_of_eq (by ring)

lemma scan_fixed {a t h m b r c : ℝ} (hh : 0 ≤ h)
    (hc : ∀ x ∈ Icc a (a+h), overlap (m*x+b) r t h = c) :
    scan a t h h m b r = h * c := by
  unfold scan
  have he : EqOn (fun x => overlap (m*x+b) r t h) (fun _ => c) (uIcc a (a+h)) := by
    rw [uIcc_of_le (by linarith : a ≤ a+h)]
    exact hc
  rw [intervalIntegral.integral_congr he, intervalIntegral.integral_const, smul_eq_mul]
  ring

lemma scan_near {a t m b r : ℝ} (hr : 0 < r) (hm : |m| ≤ 1)
    (h : |t-(m*a+b)| ≤ r/4) :
    scan a t (r/16) (r/16) m (b-r/2) r = (r/16)^2 := by
  rw [sq]
  apply scan_fixed (by positivity)
  intro x hx
  have h₁ : |m*(x-a)| ≤ r/16 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans
      (abs_le.mpr (by constructor <;> linarith [hx.1,hx.2]))
  have h₂ := abs_le.mp h₁
  have h₃ := abs_le.mp h
  unfold overlap
  rw [min_eq_right (by linarith), max_eq_right (by linarith : m*x+(b-r/2) ≤ t),
    max_eq_left (by linarith)]
  ring

lemma scan_miss {a t m b r : ℝ} (hr : 0 < r) (hm : |m| ≤ 1)
    (h : r < |t-(m*a+b)|) :
    scan a t (r/16) (r/16) m (b-r/2) r = 0 := by
  suffices scan a t (r/16) (r/16) m (b-r/2) r = r/16 * 0 by simpa using this
  apply scan_fixed (by positivity)
  intro x hx
  have h₁ : |m*(x-a)| ≤ r/16 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans
      (abs_le.mpr (by constructor <;> linarith [hx.1,hx.2]))
  have h₂ := abs_le.mp h₁
  unfold overlap
  apply max_eq_right
  rcases lt_abs.mp h with h | h
  · linarith [min_le_left (m*x+(b-r/2)+r) (t+r/16), le_max_right (m*x+(b-r/2)) t]
  · linarith [min_le_right (m*x+(b-r/2)+r) (t+r/16), le_max_left (m*x+(b-r/2)) t]

noncomputable def smooth (F : Flags) (r : ℝ) (p q : ℝ²) :=
  scan (F.x q) (F.y q) (r/16) (r/16) (F.m p) (F.intercept p-r/2) r / (r/16)^2

lemma smooth_bounds {F : Flags} {P : Finset ℝ²} {r : ℝ} (hr : 0 < r) (hb : F.bounded P)
    {p : ℝ²} (hp : p ∈ P) (q : ℝ²) :
    (if |F.gap p q| ≤ r/4 then (1 : ℝ) else 0) ≤ smooth F r p q ∧
    smooth F r p q ≤ if |F.gap p q| ≤ r then 1 else 0 := by
  have he : F.gap p q = F.y q - (F.m p * F.x q + F.intercept p) := by
    unfold Flags.gap Flags.intercept
    ring
  have ht := scan_bounds (a := F.x q) (t := F.y q) (m := F.m p) (b := F.intercept p-r/2)
    (r := r) (show 0 ≤ r/16 by positivity)
  unfold smooth
  rw [he]
  constructor
  · split
    · rename_i h
      rw [scan_near hr (hb p hp).2.2 h, div_self (by positivity)]
    · exact div_nonneg ht.1 (by positivity)
  · split
    · exact (div_le_one (by positivity)).mpr ht.2
    · rename_i h
      rw [scan_miss hr (hb p hp).2.2 (lt_of_not_ge h), zero_div]

/- Constructing the two vectors at each scale -/

noncomputable def piece (F : Flags) (r : ℝ) (p : ℝ²) (i : Bits) :=
  band (F.m p) (F.intercept p) r (offset (r/16) (F.m p) r i - r/2)

noncomputable def lineVec (F : Flags) (r : ℝ) (p : ℝ²) :=
  (1 / (8*r) : ℝ) • ∑ i : Bits, piece F r p i

lemma card_bits : Fintype.card Bits = 8 := by simp [Bits]

lemma lineVec_bound {F : Flags} {P : Finset ℝ²} {r : ℝ} (hr : 0 < r)
    (hb : F.bounded P) (J : ℕ) (hJ : 4 ≤ 2 ^ J * (16*r))
    {p q : ℝ²} (hp : p ∈ P) (hq : q ∈ P) :
    inner ℝ (lineVec F r p) (lineVec F r q) ≤ 256 / r * F.weight P p q r (J+1) := by
  unfold lineVec
  rw [real_inner_smul_left, real_inner_smul_right, sum_inner]
  simp only [inner_sum]
  have he (i j : Bits) :
      inner ℝ (piece F r p i) (piece F r q j) ≤ 48*r*F.weight P p q r (J+1) :=
    band_decay hr hb J hJ hp hq (offset_small (hb p hp).2.2 hr i)
      (offset_small (hb q hq).2.2 hr j)
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => he i j
  simp only [Finset.sum_const, Finset.card_univ, card_bits, nsmul_eq_mul, Nat.cast_ofNat] at hs
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs
    (by positivity : 0 ≤ 1 / (8*r))) (by positivity : 0 ≤ 1 / (8*r))).trans ?_
  have hw : 0 ≤ F.weight P p q r (J+1) := by
    unfold Flags.weight
    exact Finset.sum_nonneg fun i _ => by split <;> positivity
  field_simp
  linarith

lemma piece_inner (F : Flags) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (p q : ℝ²)
    (hq : |F.x q| ≤ 1) (i : Bits) :
    inner ℝ (piece F r p i) (tile (F.x q) (F.y q) (r/16)) =
      scan (F.x q) (F.y q) (r/16) (r/16) (F.m p)
        (F.intercept p - (2*r)/2 + offset (r/16) (F.m p) r i) r -
      scan (F.x q) (F.y q) (r/16) (r/16) (F.m p) (F.intercept p-r/2) r := by
  unfold piece band
  rw [inner_sub_left, ray_tile _ _ _ _ _ _ hq (by positivity) (by linarith),
    ray_tile _ _ _ _ _ _ hq (by positivity) (by linarith)]
  congr 2
  ring

lemma exact_pair (F : Flags) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (p q : ℝ²)
    (hq : |F.x q| ≤ 1) :
    smooth F (2*r) p q / (2*r) - smooth F r p q / r =
      inner ℝ (lineVec F r p) (pointVec F r q) := by
  unfold lineVec pointVec smooth
  rw [real_inner_smul_left, real_inner_smul_right, sum_inner]
  simp_rw [piece_inner F hr hr' p q hq]
  rw [Finset.sum_sub_distrib, ← scan_double _ _ _ _ _ _ (by positivity) hr.le,
    Finset.sum_const, Finset.card_univ, card_bits, nsmul_eq_mul,
    show 2*r/16 = 2*(r/16) by ring]
  push_cast
  field_simp
  ring

/- Proof of the high-low inequality -/

lemma finite_representation (P : Finset ℝ²) (X Y : ℝ² → PlaneL2) :
    ∃ (d : ℕ) (T : PlaneL2 → EuclideanSpace ℝ (Fin d)),
      ∀ p ∈ P, ∀ q ∈ P,
        inner ℝ (T (Y p)) (T (X q)) = inner ℝ (Y p) (X q) ∧
        inner ℝ (T (X p)) (T (X q)) = inner ℝ (X p) (X q) ∧
        inner ℝ (T (Y p)) (T (Y q)) = inner ℝ (Y p) (Y q) := by
  classical
  let S := (X '' (P : Set ℝ²)) ∪ (Y '' (P : Set ℝ²))
  let V := Submodule.span ℝ S
  have : FiniteDimensional ℝ V :=
    Module.Finite.span_of_finite ℝ ((P.finite_toSet.image X).union (P.finite_toSet.image Y))
  let e := (stdOrthonormalBasis ℝ V).repr
  let T (x : PlaneL2) := if hx : x ∈ V then e ⟨x,hx⟩ else 0
  have he {u v : PlaneL2} (hu : u ∈ V) (hv : v ∈ V) : inner ℝ (T u) (T v) = inner ℝ u v := by
    unfold T
    rw [dif_pos hu, dif_pos hv, e.inner_map_map, V.coe_inner]
  have hx (p) (hp : p ∈ P) : X p ∈ V :=
    Submodule.subset_span (Or.inl (Set.mem_image_of_mem X hp))
  have hy (p) (hp : p ∈ P) : Y p ∈ V :=
    Submodule.subset_span (Or.inr (Set.mem_image_of_mem Y hp))
  exact ⟨_, T, fun p hp q hq =>
    ⟨he (hy p hp) (hx q hq), he (hx p hp) (hx q hq), he (hy p hp) (hy q hq)⟩⟩

theorem kernel_bound : KernelBound := by
  refine ⟨256, by norm_num, ?_⟩
  intro F P hb
  refine ⟨smooth F, ?_⟩
  intro r hr hr'
  refine ⟨fun _ hp q _ => smooth_bounds hr hb hp q, ?_⟩
  intro _
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (4 / (16*r)) (by norm_num : (1 : ℝ) < 2)
  have hrad := ((div_lt_iff₀ (by positivity : 0 < 16*r)).mp hJ).le
  obtain ⟨d,T,hT⟩ := finite_representation P (pointVec F r) (lineVec F r)
  refine ⟨d, J+1, T ∘ pointVec F r, T ∘ lineVec F r, ?_⟩
  intro p hp q hq
  obtain ⟨h₁,h₂,h₃⟩ := hT p hp q hq
  simp only [Function.comp_apply, h₁, h₂, h₃]
  exact ⟨exact_pair F hr hr' p q (hb q hq).1, pointVec_bound hr p hq,
    lineVec_bound hr hb J hrad hp hq⟩

theorem high_low : HighLow := high_low_of_kernel kernel_bound

/- Simultaneous regularization of a finite family of partitions -/

section
variable {A B I : Type} [DecidableEq B] [Fintype I]

def load (f : A → B) (S : Finset A) (x : A) : ℕ :=
  (S.filter fun y => f y = f x).card

lemma prune (f : I → A → B) (M : I → ℕ) (T : Finset A) (N K : ℕ)
    (h : N + ∑ i, M i * (T.image (f i)).card ≤ K * T.card) :
    ∃ Y ⊆ T, N ≤ K * Y.card ∧ ∀ i : I, ∀ x ∈ Y, M i ≤ K * load (f i) Y x := by
  classical
  let price (S : Finset A) := ∑ i, M i * (S.image (f i)).card
  let U := T.powerset.filter fun S => N + price S ≤ K * S.card
  have hT : T ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_powerset_self _, h⟩
  obtain ⟨Y, hY, hmin⟩ := U.exists_min_image Finset.card ⟨T,hT⟩
  obtain ⟨hsub, hcost⟩ := Finset.mem_filter.mp hY
  refine ⟨Y, Finset.mem_powerset.mp hsub, (Nat.le_add_right _ _).trans hcost, ?_⟩
  intro i x hx
  by_contra! hbad
  let C := Y.filter fun z => f i z = f i x
  let Z := Y \ C
  have hz : Z ⊆ Y := Finset.sdiff_subset
  have hc : x ∈ C := Finset.mem_filter.mpr ⟨hx, rfl⟩
  have hsum : Z.card + C.card = Y.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hstrict : (Z.image (f i)).card < (Y.image (f i)).card := by
    refine Finset.card_lt_card ⟨Finset.image_mono _ hz, ?_⟩
    intro hle
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp (hle (Finset.mem_image_of_mem _ hx))
    have hmem := Finset.mem_sdiff.mp hy
    exact hmem.2 (Finset.mem_filter.mpr ⟨hmem.1, he⟩)
  have hdrop : price Z + M i ≤ price Y := by
    unfold price
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add _ (fun j => M j * (Y.image (f j)).card) (Finset.mem_univ i),
      add_assoc]
    refine Nat.add_le_add (Finset.sum_le_sum fun j _ =>
      Nat.mul_le_mul_left _ (Finset.card_le_card (Finset.image_mono _ hz))) ?_
    simpa only [Nat.mul_succ] using Nat.mul_le_mul_left (M i) hstrict
  have hsave : K * C.card < M i := hbad
  have hZ : Z ∈ U := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hz.trans (Finset.mem_powerset.mp hsub)), ?_⟩
    rw [← hsum, Nat.mul_add] at hcost
    omega
  have := hmin Z hZ
  have := Finset.card_pos.mpr (show C.Nonempty from ⟨x,hc⟩)
  omega

def loss (m N : ℕ) := (m+1) * (Nat.log 2 N + 1) ^ m

theorem uniform_subset (f : I → A → B) (S : Finset A) :
    ∃ Y ⊆ S, S.card ≤ loss (Fintype.card I) S.card * Y.card ∧
      ∀ i : I, ∀ x ∈ Y, ∀ z ∈ Y,
        load (f i) S x ≤ 2 * loss (Fintype.card I) S.card * load (f i) Y z := by
  classical
  let L := Nat.log 2 S.card + 1
  let col (x : A) (i : I) : Fin L :=
    ⟨Nat.log 2 (load (f i) S x), Nat.lt_succ_of_le (Nat.log_mono_right
      (Finset.card_filter_le _ _))⟩
  obtain ⟨c, _, hmax⟩ := (Finset.univ : Finset (I → Fin L)).exists_max_image
    (fun c => (S.filter fun x => col x = c).card) ⟨fun _ => ⟨0,Nat.zero_lt_succ _⟩,Finset.mem_univ _⟩
  let T := S.filter fun x => col x = c
  have hT := Finset.filter_subset (fun x => col x = c) S
  have hsize : S.card ≤ L ^ Fintype.card I * T.card := by
    have hc := Finset.card_le_mul_card_image_of_maps_to (s := S)
      (t := Finset.univ) (f := col) (fun _ _ => Finset.mem_univ _) T.card hmax
    simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, mul_comm T.card] using hc
  let M (i : I) := 2 ^ (c i).val
  have hm (i : I) (x) (hx : x ∈ T) :
      M i ≤ load (f i) S x ∧ load (f i) S x < 2 * M i := by
    obtain ⟨hx', he⟩ := Finset.mem_filter.mp hx
    have hp : 0 < load (f i) S x := Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx', rfl⟩⟩
    unfold M
    rw [← he]
    refine ⟨Nat.pow_log_le_self 2 hp.ne', ?_⟩
    simpa only [pow_succ'] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) (load (f i) S x)
  have hcount (i : I) : M i * (T.image (f i)).card ≤ S.card := by
    have hl : M i * (T.image (f i)).card ≤
        ∑ b ∈ T.image (f i), (S.filter fun x => f i x = b).card := by
      rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro b hb
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
      exact (hm i x hx).1
    rw [Finset.sum_card_fiberwise_eq_card_filter] at hl
    exact hl.trans (Finset.card_filter_le _ _)
  have hcost : S.card + ∑ i, M i * (T.image (f i)).card ≤ loss (Fintype.card I) S.card * T.card := by
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hcount i
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
    unfold loss
    rw [mul_assoc]
    exact (Nat.add_le_add_left hsum S.card).trans
      ((show S.card + Fintype.card I * S.card = (Fintype.card I + 1) * S.card by ring).le.trans
        (Nat.mul_le_mul_left _ hsize))
  obtain ⟨Y, hy, hn, hh⟩ := prune f M T _ _ hcost
  refine ⟨Y, hy.trans hT, hn, ?_⟩
  intro i x hx z hz
  rw [mul_assoc]
  exact (hm i x (hy hx)).2.le.trans (Nat.mul_le_mul_left _ (hh i z hz))

end

/- Separated centers and joint cells -/

def apart (F : Flags) (r : ℝ) (p q : ℝ²) : Prop :=
  2 * r < |F.x p - F.x q| ∨ 2 * r < |F.y p - F.y q| ∨ 2 * r < |F.m p - F.m q|

noncomputable def Flags.joint (F : Flags) (P : Finset ℝ²) (r : ℝ) (z : ℝ²) :=
  P.filter fun p => |F.x p - F.x z| ≤ r ∧ |F.y p - F.y z| ≤ r ∧ |F.m p - F.m z| ≤ r

/- Selecting stable scales by finite descent -/

lemma stable_growth_aux (g : ℝ → ℝ) (hg : ∀ t > 0, 0 ≤ g t ∧ g t ≤ 2*t)
    {η : ℝ} (hη : 0 < η) (n : ℕ) (a : ℝ) (ha : 0 < a) (hn : g a < (n:ℝ)*(η/2)*a) :
    ∃ t : ℝ, a ≤ t ∧ t ≤ (1+4/η)^n * a ∧
      ∀ u : ℝ, t ≤ u → 2*g t ≤ g (t+u) + η*u := by
  induction n generalizing a with
  | zero =>
    norm_num at hn
    exact False.elim ((hg a ha).1.not_gt hn)
  | succ n ih =>
    by_cases h : ∀ u : ℝ, a ≤ u → 2*g a ≤ g (a+u) + η*u
    · refine ⟨a,le_rfl,le_mul_of_one_le_left ha.le (one_le_pow₀ ?_),h⟩
      exact le_add_of_nonneg_right (by positivity)
    push Not at h
    obtain ⟨u,hu,hbad⟩ := h
    have hs : 0 < a+u := by linarith
    have h₁ := (hg (a+u) hs).1
    have h₂ := (hg a ha).2
    have hu' : a+u ≤ (1+4/η)*a := by
      rw [add_mul,one_mul,add_le_add_iff_left,div_mul_eq_mul_div,le_div_iff₀ hη]
      nlinarith
    have hn' : g (a+u) < (n:ℝ)*(η/2)*(a+u) := by
      push_cast at hn
      have h₃ := mul_le_mul_of_nonneg_left hu (show 0 ≤ (n:ℝ)*(η/2) by positivity)
      nlinarith [mul_le_mul_of_nonneg_left hu hη.le]
    obtain ⟨t,ht,hupper,hgood⟩ := ih _ hs hn'
    refine ⟨t,by linarith,hupper.trans ?_,hgood⟩
    rw [pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left hu' (by positivity)

lemma stable_growth (η : ℝ) (hη : 0 < η) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ g : ℝ → ℝ, (∀ t > 0, 0 ≤ g t ∧ g t ≤ 2*t) →
      ∀ a : ℝ, 0 < a → ∃ t : ℝ, a ≤ t ∧ t ≤ R*a ∧
        ∀ u : ℝ, t ≤ u → 2*g t ≤ g (t+u) + η*u := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2 / (η/2))
  refine ⟨(1+4/η)^n,one_le_pow₀ (le_add_of_nonneg_right (by positivity)),?_⟩
  intro g hg a ha
  exact stable_growth_aux g hg hη n a ha
    ((hg a ha).2.trans_lt (mul_lt_mul_of_pos_right ((div_lt_iff₀ (by positivity)).mp hn) ha))

lemma deficit_mono {D : ℝ → ℝ} {L : ℝ}
    (hs : ∀ a b : ℝ, 0 < b → b ≤ a → a+b ≤ 1 → D a + L*b ≤ D (a+b))
    {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ 1) :
    D u - L*u ≤ D v - L*v := by
  have step {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) (ht : b ≤ 2*a) :
      D a - L*a ≤ D b - L*b := by
    rcases hab.eq_or_lt with rfl | h
    · exact le_rfl
    have hi := hs a (b-a) (by linarith) (by linarith) (by linarith)
    rw [show a+(b-a)=b by ring] at hi
    linarith
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (v/u) (by norm_num : (1:ℝ)<2)
  have hle := ((div_lt_iff₀ hu).mp hn).le
  clear hn
  induction n generalizing v with
  | zero =>
    rw [pow_zero,one_mul] at hle
    rw [le_antisymm huv hle]
  | succ n ih =>
    rw [pow_succ] at hle
    by_cases h : v ≤ 2*u
    · exact step hu huv hv h
    exact (ih (v := v/2) (by linarith) (by linarith) (by linarith)).trans
      (step (by linarith) (by linarith) hv (by linarith))

/- Simultaneous direction stability and growth control -/

section
variable {I : Type} [Nonempty I]

lemma direction_min (D : I → ℝ → ℝ) (hD : ∀ i t, 0 < t → t ≤ 1 → 0 ≤ D i t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, (∀ i t, 0 < t → t ≤ 1 → L*t ≤ D i t) ∧
      ∃ i v, 0 < v ∧ v ≤ 1 ∧ D i v - L*v < ε*v := by
  let S : Set ℝ := {z | ∃ i t, 0 < t ∧ t ≤ 1 ∧ D i t / t = z}
  have hb : BddBelow S := by
    refine ⟨0,?_⟩
    rintro z ⟨i,t,ht,ht',rfl⟩
    exact div_nonneg (hD i t ht ht') ht.le
  have hn : S.Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty I›
    exact ⟨_,i,1,zero_lt_one,le_rfl,rfl⟩
  refine ⟨sInf S,?_,?_⟩
  · intro i t ht ht'
    exact (le_div_iff₀ ht).mp (csInf_le hb ⟨i,t,ht,ht',rfl⟩)
  obtain ⟨z,⟨i,v,hv,hv',rfl⟩,hz⟩ := exists_lt_of_csInf_lt hn
    (show sInf S < sInf S + ε by linarith)
  refine ⟨i,v,hv,hv',?_⟩
  linarith [(div_lt_iff₀ hv).mp hz]

theorem stable_directions (D G : I → ℝ → ℝ) (L : I → ℝ → ℝ)
    (hD : ∀ i t, 0 < t → t ≤ 1 → 0 ≤ D i t)
    (hG : ∀ i t, 0 < t → 0 ≤ G i t ∧ G i t ≤ 2*t)
    (hs : ∀ i a b, 0 < b → b ≤ a → a+b ≤ 1 → ∃ j, D i a + D j b ≤ D i (a+b))
    (hl : ∀ i t, 0 < t → 2*t ≤ 1 → ∃ j, D i t + D j t + L i t ≤ D i (2*t))
    {η : ℝ} (hη : 0 < η) :
    ∃ i t, 0 < t ∧ 2*t ≤ 1 ∧ L i t < η*t ∧
      ∀ u : ℝ, t ≤ u → 2*G i t ≤ G i (t+u) + η*u := by
  obtain ⟨R,hR,hg⟩ := stable_growth η hη
  have hR' : 0 < R := by linarith
  obtain ⟨d,hd,i,v,hv,hv',hmin⟩ := direction_min D hD
    (by positivity : 0 < η/(2*R))
  have hstep (a b : ℝ) (hb : 0 < b) (ha : b ≤ a) (hab : a+b ≤ 1) :
      D i a + d*b ≤ D i (a+b) := by
    obtain ⟨j,hj⟩ := hs i a b hb ha hab
    exact (add_le_add_right (hd j b hb (by linarith)) _).trans hj
  obtain ⟨t,ht,hupper,hgood⟩ := hg (G i) (hG i) (v/(2*R)) (by positivity)
  have ht' := lt_of_lt_of_le (by positivity : 0 < v/(2*R)) ht
  have htv : 2*t ≤ v := by
    rw [show R * (v/(2*R)) = v/2 by field_simp] at hupper
    linarith
  have h1 := htv.trans hv'
  obtain ⟨j,hj⟩ := hl i t ht' h1
  refine ⟨i,t,ht',h1,?_,hgood⟩
  have hl' := (deficit_mono hstep (by positivity : 0 < 2*t) htv hv').trans_lt hmin
  have he : η/(2*R)*v ≤ η*t := by
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ht hη.le
  linarith [hd i t ht' (by linarith), hd j t ht' (by linarith)]

end

/- The branching inequality on a ray of regular base points -/

def BranchGain (f : ℝ → ℝ → ℝ) (x y t : ℝ) (d : ℝ → ℝ → ℝ → ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ 0 < t ∧ ∀ u : ℝ, t ≤ u →
    2 * (d x y t - d (x+t) y t) + 3*u <
      f (x+u) y + f x (y+u) - 2 * f x y

lemma horizontal_direction (d : ℝ → ℝ → ℝ → ℝ)
    (hd : ∀ x y t, 0 ≤ x → 0 ≤ y → 0 < t → t ≤ 1 → 0 ≤ d x y t)
    {η : ℝ} (hη : 0 < η) :
    ∃ x t, 0 ≤ x ∧ 0 < t ∧ t ≤ 1 ∧ d x 0 t - d (x+t) 0 t < η*t := by
  obtain ⟨L,hL,i,t,ht,ht',hm⟩ := direction_min
    (fun i : Set.Ici (0:ℝ) => d i 0)
    (fun i t ht ht' => hd i 0 t i.property le_rfl ht ht') hη
  have hh : 0 ≤ i.val + t := add_nonneg i.property ht.le
  have hv := hL ⟨_, hh⟩ t ht ht'
  refine ⟨i,t,i.property,ht,ht',?_⟩
  dsimp only at hm hv
  linarith

lemma ray_gain (f : ℝ → ℝ → ℝ) (d : ℝ → ℝ → ℝ → ℝ) {s m : ℝ}
    (hs : 3/2 < s) (hm : 0 ≤ m) (hm' : m ≤ 1)
    (hf : ∀ x y t, 0 ≤ x → 0 ≤ y → 0 < t → f x (y+t) ≤ f x y + 2*t)
    (hd : ∀ x y t, 0 ≤ x → 0 ≤ y → 0 < t → t ≤ 1 → 0 ≤ d x y t)
    (hmono : ∀ x x' y t, 0 ≤ x → x ≤ x' → 0 ≤ y → 0 < t → t ≤ 1 → d x' y t ≤ d x y t)
    (hsuper : ∀ x y a b, 0 ≤ x → 0 ≤ y → 0 < a → 0 < b → a+b ≤ 1 →
      d x y a + d x (y+a) b ≤ d x y (a+b))
    (hgood : ∀ x a b, 0 ≤ x → 0 ≤ a → 0 ≤ b →
      f x (m*x) + s*(a+b) ≤ f (x+a) (m*x+b)) :
    ∃ x y t, BranchGain f x y t d := by
  let η := (2*s-3)/4
  have hη : 0 < η := by unfold η; linarith
  rcases hm.eq_or_lt with he | hm₀
  · subst m
    obtain ⟨x,t,hx,ht,_,hl⟩ := horizontal_direction d hd hη
    refine ⟨x,0,t,hx,le_rfl,ht,?_⟩
    intro u hu
    have hu' := ht.le.trans hu
    have h₁ := hgood x u 0 hx hu' le_rfl
    have h₂ := hgood x 0 u hx le_rfl hu'
    simp only [zero_mul,add_zero,zero_add] at h₁ h₂
    have h₃ := mul_le_mul_of_nonneg_left hu hη.le
    have hp := mul_pos hη ht
    rw [zero_add]
    unfold η at *
    linarith
  let D (x : Set.Ici (0:ℝ)) := d x (m*x)
  let G (x : Set.Ici (0:ℝ)) (t : ℝ) := f x (m*x+t) - f x (m*x) - s*t
  let L (x : Set.Ici (0:ℝ)) (t : ℝ) := d x (m*x+t) t - d (x.val+t) (m*x+t) t
  have hG (x : Set.Ici (0:ℝ)) (t : ℝ) (ht : 0 < t) : 0 ≤ G x t ∧ G x t ≤ 2*t := by
    have h₁ := hgood x 0 t x.property le_rfl ht.le
    simp only [add_zero,zero_add] at h₁
    have h₂ := hf x (m*x) t x.property (mul_nonneg hm x.property) ht
    unfold G
    constructor <;> nlinarith
  have slide (x : Set.Ici (0:ℝ)) (a b : ℝ) (hb : 0 < b) (ha : b ≤ a) (hab : a+b ≤ 1) :
      ∃ j : Set.Ici (0:ℝ), D j b ≤ d (x.val+b) (m*x+a) b := by
    have ha' := hb.trans_le ha
    have hb' : b ≤ a/m := (le_div_iff₀ hm₀).mpr
      ((mul_le_of_le_one_right hb.le hm').trans ha)
    refine ⟨⟨x.val+a/m, add_nonneg x.property (div_nonneg ha'.le hm₀.le)⟩,?_⟩
    change d (x.val+a/m) (m*(x.val+a/m)) b ≤ _
    rw [show m*(x.val+a/m) = m*x.val + a by field_simp]
    exact hmono _ _ _ _ (add_nonneg x.property hb.le) (by linarith)
      (add_nonneg (mul_nonneg hm x.property) ha'.le) hb (by linarith)
  have h₁ (x : Set.Ici (0:ℝ)) (a b : ℝ) (hb : 0 < b) (ha : b ≤ a) (hab : a+b ≤ 1) :
      ∃ j, D x a + D j b ≤ D x (a+b) := by
    obtain ⟨j,hj⟩ := slide x a b hb ha hab
    have hx := x.property
    have hy := mul_nonneg hm hx
    have h₂ := hmono x (x.val+b) (m*x+a) b hx (by linarith) (by linarith) hb (by linarith)
    exact ⟨j,(add_le_add_right (hj.trans h₂) _).trans
      (hsuper x (m*x) a b hx hy (by linarith) hb hab)⟩
  have h₂ (x : Set.Ici (0:ℝ)) (t : ℝ) (ht : 0 < t) (ht' : 2*t ≤ 1) :
      ∃ j, D x t + D j t + L x t ≤ D x (2*t) := by
    obtain ⟨j,hj⟩ := slide x t t ht le_rfl (by linarith)
    have h := hsuper x (m*x) t t x.property (mul_nonneg hm x.property) ht ht (by linarith)
    refine ⟨j,?_⟩
    unfold D L at *
    rw [two_mul]
    linarith
  obtain ⟨x,t,ht,_,hl,hg⟩ := stable_directions D G L
    (fun i v hv hv' => hd i (m*i) v i.property (mul_nonneg hm i.property) hv hv') hG h₁ h₂ hη
  refine ⟨x,m*x+t,t,x.property,add_nonneg (mul_nonneg hm x.property) ht.le,ht,?_⟩
  intro u hu
  have hx := hgood x u t x.property (ht.le.trans hu) ht.le
  have hy := hg u hu
  have h₃ := mul_le_mul_of_nonneg_left hu hη.le
  have hp := mul_pos hη ht
  dsimp only [L,G,η] at hl hy h₃ hp ⊢
  rw [add_assoc (m*x.val) t u]
  linarith

/- Monotone choice of good points by level -/

def GoodLevel (g : ℝ × ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) : Prop :=
  0 ≤ p ∧ g p = t ∧ ∀ a : ℝ × ℝ, 0 ≤ a → t ≤ g (p+a)

section

variable {g : ℝ × ℝ → ℝ} {c : ℝ}
  (hg : Continuous g) (h0 : g 0 = 0) (hc : 0 < c)
  (hl : ∀ p : ℝ × ℝ, 0 ≤ p → c*(p.1+p.2) ≤ g p)

include hg hc hl in
lemma next_level {p : ℝ × ℝ} (hp : 0 ≤ p) {t : ℝ} (ht : t ≤ c) (h : g p ≤ t) :
    ∃ q, p ≤ q ∧ GoodLevel g t q := by
  let S := Set.Ici p ∩ g ⁻¹' Set.Iic t
  have hs (q) (hq : q ∈ S) : q ∈ Set.Icc (0 : ℝ × ℝ) (1,1) := by
    have hq₀ : 0 ≤ q := hp.trans hq.1
    have hq₁ := (hl q hq₀).trans ((show g q ≤ t from hq.2).trans ht)
    have hu : q.1+q.2 ≤ 1 := le_of_mul_le_mul_left (by simpa using hq₁ : c*(q.1+q.2) ≤ c*1) hc
    obtain ⟨hx,hy⟩ := (show 0 ≤ q.1 ∧ 0 ≤ q.2 from hq₀)
    exact ⟨hq₀,show q.1 ≤ 1 ∧ q.2 ≤ 1 from ⟨by linarith,by linarith⟩⟩
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset
    (isClosed_Ici.inter (isClosed_Iic.preimage hg)) (fun q hq => hs q hq)
  obtain ⟨q, hq, hmax⟩ := hS.exists_isMaxOn ⟨p,Set.mem_Ici.mpr le_rfl,h⟩
    (show Continuous fun z : ℝ × ℝ => z.1+z.2 by fun_prop).continuousOn
  have hq' : p ≤ q := hq.1
  have hgood (a : ℝ × ℝ) (ha : 0 ≤ a) : t ≤ g (q+a) := by
    by_contra! hlt
    have ha' : ∀ᶠ r : ℝ in 𝓝[>] 0, g (q+a+(r,0)) < t := by
      have hh : Continuous (fun r : ℝ => g (q+a+(r,0))) := by fun_prop
      exact (hh.continuousWithinAt.eventually (gt_mem_nhds
        (show g (q+a+((0:ℝ),0)) < t by change g (q+a+0) < t; simpa using hlt)))
    obtain ⟨r,hr,hr'⟩ := (ha'.and self_mem_nhdsWithin).exists
    have hr₀ : 0 < r := hr'
    have hs' : q+a+(r,0) ∈ S :=
      ⟨hq'.trans ((le_add_of_nonneg_right ha).trans
        (le_add_of_nonneg_right (show (0:ℝ × ℝ) ≤ (r,0) from ⟨hr₀.le,le_rfl⟩))),hr.le⟩
    have he : (q.1+a.1+r)+(q.2+a.2+0) ≤ q.1+q.2 := hmax hs'
    linarith [show 0 ≤ a.1 from ha.1,show 0 ≤ a.2 from ha.2]
  exact ⟨q,hq',hp.trans hq',le_antisymm hq.2 (by simpa using hgood 0 le_rfl),hgood⟩

include hg h0 hc hl in
lemma finite_levels (S : Finset (Set.Icc (0:ℝ) c)) :
    ∃ f : ℝ → ℝ × ℝ, Monotone f ∧ (∀ r, f r ∈ Set.Icc (0:ℝ × ℝ) (1,1)) ∧
      (∀ t ∈ S, GoodLevel g t (f t)) ∧
      ∀ t : Set.Icc (0:ℝ) c, (∀ z ∈ S, z < t) → ∀ r, g (f r) ≤ t.val := by
  classical
  induction S using Finset.induction_on_max with
  | empty =>
    exact ⟨fun _ => 0,monotone_const,fun _ => ⟨le_rfl,⟨zero_le_one,zero_le_one⟩⟩,
      by simp,fun t _ _ => h0.trans_le t.property.1⟩
  | insert t S ht ih =>
    obtain ⟨f,hf,hb,he,hu⟩ := ih
    obtain ⟨q,hq,hgq⟩ := next_level hg hc hl (hb t).1 t.property.2 (hu t ht t)
    have hq₁ := (hl q hgq.1).trans (hgq.2.1.trans_le t.property.2)
    have hs : q.1+q.2 ≤ 1 := le_of_mul_le_mul_left (by simpa using hq₁ : c*(q.1+q.2) ≤ c*1) hc
    have hq₂ : q ∈ Set.Icc (0:ℝ × ℝ) (1,1) := by
      have hx : 0 ≤ q.1 := hgq.1.1
      have hy : 0 ≤ q.2 := hgq.1.2
      exact ⟨hgq.1,show q.1 ≤ 1 ∧ q.2 ≤ 1 from ⟨by linarith,by linarith⟩⟩
    refine ⟨fun r => if r < t.val then f r else q,?_,?_,?_,?_⟩
    · intro a b hab
      dsimp only
      split_ifs with ha hb' hb''
      · exact hf hab
      · exact (hf ha.le).trans hq
      · exact False.elim (ha (hab.trans_lt hb''))
      · exact le_rfl
    · intro r
      dsimp only
      split
      · exact hb r
      · exact hq₂
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · simpa using hgq
      dsimp only
      rw [if_pos (show z.val < t.val from ht z hz)]
      exact he z hz
    · intro z hz r
      have htz : t.val ≤ z.val := (hz t (Finset.mem_insert_self _ _)).le
      dsimp only
      split
      · exact (hu t ht r).trans htz
      · exact hgq.2.1.trans_le htz

include hg h0 hc hl in
theorem monotone_levels :
    ∃ f : ℝ → ℝ × ℝ, Monotone f ∧ ∀ t ∈ Set.Icc 0 c, GoodLevel g t (f t) := by
  let K := Set.univ.pi (fun _ : ℝ => Set.Icc (0:ℝ × ℝ) (1,1))
  have hk : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  let H := K ∩ {f : ℝ → ℝ × ℝ | Monotone f}
  have hh : IsCompact H := hk.inter_right isClosed_monotone
  let U (t : Set.Icc (0:ℝ) c) := {f : ℝ → ℝ × ℝ | GoodLevel g t (f t)}
  have hc' (t : Set.Icc (0:ℝ) c) : IsClosed (U t) := by
    have he : Continuous (fun f : ℝ → ℝ × ℝ => f t) := continuous_apply _
    unfold U GoodLevel
    rw [Set.ofPred_and,Set.ofPred_and]
    refine (isClosed_le continuous_const he).inter ((isClosed_eq (hg.comp he) continuous_const).inter ?_)
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun _ =>
      isClosed_le continuous_const (hg.comp (he.add continuous_const))
  have hfin (S : Finset (Set.Icc (0:ℝ) c)) : (H ∩ ⋂ t ∈ S, U t).Nonempty := by
    obtain ⟨f,hf,hb,he,_⟩ := finite_levels hg h0 hc hl S
    exact ⟨f,⟨fun r _ => hb r,hf⟩,Set.mem_iInter₂.mpr he⟩
  obtain ⟨f,⟨_,hf⟩,he⟩ := hh.inter_iInter_nonempty U hc' hfin
  exact ⟨f,hf,fun t ht => Set.mem_iInter.mp he ⟨t,ht⟩⟩

end

/- A point of positive speed on a path of good points -/

theorem tangent_level {g : ℝ × ℝ → ℝ} {c : ℝ}
    (hg : Continuous g) (h0 : g 0 = 0) (hc : 0 < c)
    (hl : ∀ p : ℝ × ℝ, 0 ≤ p → c*(p.1+p.2) ≤ g p)
    (hu : ∀ p q : ℝ × ℝ, 0 ≤ p → p ≤ q →
      g q ≤ g p + 2*((q.1-p.1)+(q.2-p.2))) :
    ∃ (x y : ℝ → ℝ) (t a b : ℝ), 0 < t ∧ t < c ∧
      Monotone x ∧ Monotone y ∧ (∀ r ∈ Set.Icc 0 c, GoodLevel g r (x r,y r)) ∧
      HasDerivAt x a t ∧ HasDerivAt y b t ∧ 0 ≤ a ∧ 0 ≤ b ∧ 1 ≤ 2*(a+b) := by
  obtain ⟨p,hp,he⟩ := monotone_levels hg h0 hc hl
  let x (t : ℝ) := (p t).1
  let y (t : ℝ) := (p t).2
  have hx : Monotone x := fun _ _ h => (hp h).1
  have hy : Monotone y := fun _ _ h => (hp h).2
  have hn : volume (Set.Ioo 0 c) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith))
  obtain ⟨t,⟨ht,ht'⟩,dx,dy⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hn
    (ae_restrict_of_ae (hx.ae_differentiableAt.and hy.ae_differentiableAt))
  refine ⟨x,y,t,deriv x t,deriv y t,ht,ht',hx,hy,he,dx.hasDerivAt,dy.hasDerivAt,
    hx.deriv_nonneg,hy.deriv_nonneg,?_⟩
  apply ge_of_tendsto (((dx.hasDerivAt.tendsto_slope_zero_right).add
    dy.hasDerivAt.tendsto_slope_zero_right).const_mul 2)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < c-t by linarith))] with h hh hh'
  have hh₀ : 0 < h := hh
  have hh₁ : h < c-t := hh'
  have h₁ := he t ⟨ht.le,ht'.le⟩
  have h₂ := he (t+h) ⟨by linarith,by linarith⟩
  have h₃ := hu _ _ h₁.1 (hp (show t ≤ t+h by linarith))
  rw [h₁.2.1,h₂.2.1] at h₃
  simp only [smul_eq_mul,← div_eq_inv_mul]
  rw [← add_div,← mul_div_assoc,le_div_iff₀ hh₀]
  unfold x y
  linarith

/- Limits at a microscopic scale -/

noncomputable def micro : Ultrafilter ℝ := Ultrafilter.of (𝓝[>] (0:ℝ))

lemma micro_le : (micro : Filter ℝ) ≤ 𝓝[>] (0:ℝ) := Ultrafilter.of_le _

lemma micro_pos : ∀ᶠ h in (micro : Filter ℝ), 0 < h :=
  micro_le self_mem_nhdsWithin

lemma micro_zero : Tendsto (fun h : ℝ => h) (micro : Filter ℝ) (𝓝 0) :=
  tendsto_id.mono_left (micro_le.trans nhdsWithin_le_nhds)

lemma ultra_limit {ι : Type} (U : Ultrafilter ι) (f : ι → ℝ) {a b : ℝ}
    (hb : ∀ᶠ i in (U : Filter ι), a ≤ f i ∧ f i ≤ b) :
    ∃ z ∈ Set.Icc a b, Tendsto f (U : Filter ι) (𝓝 z) := by
  obtain ⟨z,hz,ht⟩ := isCompact_Icc.ultrafilter_le_nhds' (s := Set.Icc a b)
    (U.map f) hb
  exact ⟨z,hz,ht⟩

def CoordLip (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y u v, |f x y - f u v| ≤ 2*(|x-u|+|y-v|)

noncomputable def magnify (f : ℝ → ℝ → ℝ) (p q h x y : ℝ) :=
  (f (p+h*x) (q+h*y) - f p q) / h

lemma magnify_lip {f : ℝ → ℝ → ℝ} (hf : CoordLip f) (p q : ℝ) {h : ℝ} (hh : 0 < h) :
    CoordLip (magnify f p q h) := by
  intro x y u v
  unfold magnify
  rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hh,div_le_iff₀ hh]
  refine (hf _ _ _ _).trans ?_
  rw [add_sub_add_left_eq_sub,add_sub_add_left_eq_sub,← mul_sub,← mul_sub,
    abs_mul,abs_mul,abs_of_pos hh]
  exact le_of_eq (by ring)

lemma tangent_function {f : ℝ → ℝ → ℝ} (hf : CoordLip f) (p q : ℝ) :
    ∃ F : ℝ → ℝ → ℝ, CoordLip F ∧
      ∀ {x y : ℝ} {X Y : ℝ → ℝ},
        Tendsto X (micro : Filter ℝ) (𝓝 x) → Tendsto Y (micro : Filter ℝ) (𝓝 y) →
        Tendsto (fun h => magnify f p q h (X h) (Y h)) (micro : Filter ℝ) (𝓝 (F x y)) := by
  have hh (x y : ℝ) : ∃ z, Tendsto (fun h => magnify f p q h x y)
      (micro : Filter ℝ) (𝓝 z) := by
    have hb : ∀ᶠ h in (micro : Filter ℝ),
        -(2*(|x|+|y|)) ≤ magnify f p q h x y ∧ magnify f p q h x y ≤ 2*(|x|+|y|) := by
      filter_upwards [micro_pos] with h hpos
      have h₀ : magnify f p q h 0 0 = 0 := by simp [magnify]
      simpa only [h₀,sub_zero,abs_le] using magnify_lip hf p q hpos x y 0 0
    obtain ⟨z,_,hz⟩ := ultra_limit micro _ hb
    exact ⟨z,hz⟩
  choose F hF using hh
  refine ⟨F,?_,?_⟩
  · intro x y u v
    apply le_of_tendsto ((hF x y).sub (hF u v)).abs
    filter_upwards [micro_pos] with h hpos using magnify_lip hf p q hpos x y u v
  intro x y X Y hx hy
  have hz := (((hx.sub_const x).abs.add (hy.sub_const y).abs).const_mul 2)
  simp only [sub_self,abs_zero,add_zero,mul_zero] at hz
  have he : Tendsto (fun h => magnify f p q h (X h) (Y h) - magnify f p q h x y)
      (micro : Filter ℝ) (𝓝 0) := by
    apply squeeze_zero_norm' _ hz
    filter_upwards [micro_pos] with h hpos
    rw [Real.norm_eq_abs]
    exact magnify_lip hf p q hpos _ _ _ _
  simpa only [sub_add_cancel,zero_add] using he.add (hF x y)

def DirectionData (d : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ x y t, 0 ≤ x → 0 ≤ y → 0 < t → 0 ≤ d x y t ∧ d x y t ≤ t) ∧
  (∀ x x' y t, 0 ≤ x → x ≤ x' → 0 ≤ y → 0 < t → d x' y t ≤ d x y t) ∧
  (∀ x y a b, 0 ≤ x → 0 ≤ y → 0 < a → 0 < b →
    d x y a + d x (y+a) b ≤ d x y (a+b))

noncomputable def magDir (d : ℝ → ℝ → ℝ → ℝ) (p q h x y t : ℝ) :=
  d (p+h*x) (q+h*y) (h*t) / h

lemma tangent_directions {d : ℝ → ℝ → ℝ → ℝ} (hd : DirectionData d)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∃ D : ℝ → ℝ → ℝ → ℝ, DirectionData D ∧ ∀ x y t, 0 ≤ x → 0 ≤ y → 0 < t →
      Tendsto (fun h => magDir d p q h x y t) (micro : Filter ℝ) (𝓝 (D x y t)) := by
  have hh (x y t : ℝ) : ∃ z, z ∈ Set.univ ∧ (0 ≤ x → 0 ≤ y → 0 < t →
      z ∈ Set.Icc 0 t ∧ Tendsto (fun h => magDir d p q h x y t) (micro : Filter ℝ) (𝓝 z)) := by
    by_cases h : 0 ≤ x ∧ 0 ≤ y ∧ 0 < t
    · obtain ⟨hx,hy,ht⟩ := h
      have hb : ∀ᶠ r in (micro : Filter ℝ),
          0 ≤ magDir d p q r x y t ∧ magDir d p q r x y t ≤ t := by
        filter_upwards [micro_pos] with r hr
        have hv := hd.1 (p+r*x) (q+r*y) (r*t) (by positivity) (by positivity) (by positivity)
        exact ⟨div_nonneg hv.1 hr.le,(div_le_iff₀ hr).mpr (hv.2.trans_eq (mul_comm r t))⟩
      obtain ⟨z,hz⟩ := ultra_limit micro _ hb
      exact ⟨z,Set.mem_univ _,fun _ _ _ => hz⟩
    exact ⟨0,Set.mem_univ _,fun hx hy ht => (h ⟨hx,hy,ht⟩).elim⟩
  choose D hD₀ using hh
  have hD (x y t) := (hD₀ x y t).2
  refine ⟨D,⟨fun x y t hx hy ht => (hD x y t hx hy ht).1,?_,?_⟩,
    fun x y t hx hy ht => (hD x y t hx hy ht).2⟩
  · intro x x' y t hx hxx hy ht
    apply le_of_tendsto_of_tendsto (hD x' y t (hx.trans hxx) hy ht).2 (hD x y t hx hy ht).2
    filter_upwards [micro_pos] with r hr
    exact div_le_div_of_nonneg_right (hd.2.1 _ _ _ _ (by positivity)
      (by gcongr) (by positivity) (by positivity)) hr.le
  intro x y a b hx hy ha hb
  apply le_of_tendsto_of_tendsto ((hD x y a hx hy ha).2.add
    (hD x (y+a) b hx (by positivity) hb).2) (hD x y (a+b) hx hy (by positivity)).2
  filter_upwards [micro_pos] with r hr
  unfold magDir
  rw [← add_div,mul_add r y a,← add_assoc,mul_add r a b]
  exact div_le_div_of_nonneg_right (hd.2.2 _ _ _ _ (by positivity)
    (by positivity) (by positivity) (by positivity)) hr.le

/- Good levels yield a good ray after magnification -/

def Rising (f : ℝ → ℝ → ℝ) (s x y : ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → x+y+a+b ≤ 1 → f x y + s*(a+b) ≤ f (x+a) (y+b)

lemma tangent_coord {X : ℝ → ℝ} {a t k : ℝ} (ha : HasDerivAt X a t) (hk : 0 < k) :
    Tendsto (fun h => (X (t+h*k)-X t)/h) (micro : Filter ℝ) (𝓝 (a*k)) := by
  have ht : Tendsto (fun h => h*k) (micro : Filter ℝ) (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using micro_zero.mul_const k) ?_
    filter_upwards [micro_pos] with h hh using mul_pos hh hk
  apply ((ha.tendsto_slope_zero_right.comp ht).mul_const k).congr'
  filter_upwards [micro_pos] with h hh
  simp only [Function.comp_apply,smul_eq_mul]
  field_simp

def TangentOf (F f : ℝ → ℝ → ℝ) (p q : ℝ) : Prop :=
  ∀ {x y : ℝ} {X Y : ℝ → ℝ},
    Tendsto X (micro : Filter ℝ) (𝓝 x) → Tendsto Y (micro : Filter ℝ) (𝓝 y) →
    Tendsto (fun h => magnify f p q h (X h) (Y h)) (micro : Filter ℝ) (𝓝 (F x y))

lemma tangent_rising {F f : ℝ → ℝ → ℝ} {X Y : ℝ → ℝ} {t c a b s : ℝ}
    (hF : TangentOf F f (X t) (Y t)) (ht : t < c)
    (ha : HasDerivAt X a t) (hb : HasDerivAt Y b t)
    (hr : ∀ r ∈ Set.Icc t c, X r + Y r ≤ 1/2 ∧ Rising f s (X r) (Y r))
    (k u v : ℝ) (hk : 0 ≤ k) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    F (a*k) (b*k) + s*(u+v) ≤ F (a*k+u) (b*k+v) := by
  let A (h : ℝ) := (X (t+h*k)-X t)/h
  let B (h : ℝ) := (Y (t+h*k)-Y t)/h
  have hA : Tendsto A (micro : Filter ℝ) (𝓝 (a*k)) := by
    rcases hk.eq_or_lt with he | he
    · simp [A,← he]
    exact tangent_coord ha he
  have hB : Tendsto B (micro : Filter ℝ) (𝓝 (b*k)) := by
    rcases hk.eq_or_lt with he | he
    · simp [B,← he]
    exact tangent_coord hb he
  apply le_of_tendsto_of_tendsto ((hF hA hB).add_const (s*(u+v)))
    (hF (hA.add_const u) (hB.add_const v))
  have hsmall := (micro_zero.mul_const k).eventually
    (gt_mem_nhds (show (0:ℝ)*k < c-t by linarith))
  have hsmall' := (micro_zero.mul_const (u+v)).eventually
    (gt_mem_nhds (show (0:ℝ)*(u+v) < 1/2 by norm_num))
  filter_upwards [micro_pos,hsmall,hsmall'] with h hh h₁ h₂
  have hz := hr (t+h*k) ⟨by nlinarith,by linarith⟩
  have hi := hz.2 (h*u) (h*v) (by positivity) (by positivity) (by linarith [hz.1])
  have hx : X t + h * A h = X (t+h*k) := by unfold A; field_simp; ring
  have hy : Y t + h * B h = Y (t+h*k) := by unfold B; field_simp; ring
  unfold magnify
  rw [mul_add h (A h) u,mul_add h (B h) v,← add_assoc,← add_assoc,hx,hy,
    ← le_sub_iff_add_le',← sub_div,le_div_iff₀ hh]
  linarith

theorem tangent_ray {F f : ℝ → ℝ → ℝ} {X Y : ℝ → ℝ} {t c a b s : ℝ}
    {d : ℝ → ℝ → ℝ → ℝ} (hd : DirectionData d) (hs : 3/2 < s)
    (hF : TangentOf F f (X t) (Y t)) (hf : CoordLip F) (ht : t < c)
    (ha : HasDerivAt X a t) (hb : HasDerivAt Y b t)
    (ha' : 0 < a) (hb' : 0 ≤ b) (hab : b ≤ a)
    (hr : ∀ r ∈ Set.Icc t c, X r + Y r ≤ 1/2 ∧ Rising f s (X r) (Y r)) :
    ∃ x y w, BranchGain F x y w d := by
  apply ray_gain F d hs (div_nonneg hb' ha'.le) ((div_le_one ha').mpr hab)
  · intro x y z _ _ hz
    have he := (abs_le.mp (hf x (y+z) x y)).2
    rw [sub_self,abs_zero,zero_add,add_sub_cancel_left,abs_of_pos hz] at he
    linarith
  · exact fun x y w hx hy hw _ => (hd.1 x y w hx hy hw).1
  · exact fun x x' y w hx hxx hy hw _ => hd.2.1 x x' y w hx hxx hy hw
  · exact fun x y u v hx hy hu hv _ => hd.2.2 x y u v hx hy hu hv
  intro x u v hx hu hv
  have he := tangent_rising hF ht ha hb hr (x/a) u v (by positivity) hu hv
  rw [show a*(x/a) = x by field_simp,show b*(x/a) = b/a*x by ring] at he
  exact he

/- Pulling a strict gain back to the original scales -/

def LossAt (f : ℝ → ℝ → ℝ) (d : ℝ → ℝ → ℝ → ℝ) (x y t u : ℝ) : Prop :=
  f (x+u) y + f x (y+u) - 2*f x y ≤ 2*(d x y t - d (x+t) y t) + 3*u

def LocalGain (f : ℝ → ℝ → ℝ) (d : ℝ → ℝ → ℝ → ℝ) (ε : ℝ) : Prop :=
  ∃ x y t : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 < t ∧ x+y+t < ε ∧
    ∀ u : ℝ, t ≤ u → x+y+u ≤ 1 → ¬ LossAt f d x y t u

lemma loss_bounded {f : ℝ → ℝ → ℝ} {d : ℝ → ℝ → ℝ → ℝ} {s p q x y t u : ℝ}
    (hf : CoordLip f) (hd : DirectionData d)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hxy : p ≤ x) (hy : q ≤ y) (ht : 0 < t)
    (hu : t ≤ u) (hu' : x+y+u ≤ 1) (hr : Rising f s p q) (hs : 3/2 < s)
    (hl : LossAt f d x y t u) :
    (2*s-3)*u ≤ 2*t+4*((x-p)+(y-q)) := by
  have hx₀ := hp.trans hxy
  have hy₀ := hq.trans hy
  have h₁ := hr (x-p+u) (y-q) (by linarith) (by linarith) (by linarith)
  have h₂ := hr (x-p) (y-q+u) (by linarith) (by linarith) (by linarith)
  rw [← add_assoc,add_sub_cancel,add_sub_cancel] at h₁
  rw [← add_assoc q,add_sub_cancel,add_sub_cancel] at h₂
  have h₃ := (abs_le.mp (hf x y p q)).2
  rw [abs_of_nonneg (sub_nonneg.mpr hxy),abs_of_nonneg (sub_nonneg.mpr hy)] at h₃
  have h₄ := (hd.1 x y t hx₀ hy₀ ht).2
  have h₅ := (hd.1 (x+t) y t (by positivity) hy₀ ht).1
  unfold LossAt at hl
  nlinarith [mul_nonneg (by linarith : 0 ≤ s) (by linarith : 0 ≤ x-p+(y-q))]

lemma loss_scaled {f : ℝ → ℝ → ℝ} {d : ℝ → ℝ → ℝ → ℝ} {p q x y t u h : ℝ}
    (hh : 0 < h) (hl : LossAt f d (p+h*x) (q+h*y) (h*t) u) :
    LossAt (magnify f p q h) (magDir d p q h) x y t (u/h) := by
  unfold LossAt magnify magDir
  rw [mul_add h x (u/h),mul_add h y (u/h),mul_div_cancel₀ _ hh.ne',
    ← add_assoc p,← add_assoc q,mul_add h x t,← add_assoc p]
  unfold LossAt at hl
  field_simp
  linarith

lemma loss_limit {F f : ℝ → ℝ → ℝ} {D d : ℝ → ℝ → ℝ → ℝ} {p q x y t u : ℝ}
    (hF : TangentOf F f p q)
    (hD : ∀ a b w, 0 ≤ a → 0 ≤ b → 0 < w →
      Tendsto (fun h => magDir d p q h a b w) (micro : Filter ℝ) (𝓝 (D a b w)))
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 < t) {U : ℝ → ℝ}
    (hu : Tendsto U (micro : Filter ℝ) (𝓝 u))
    (hl : ∀ᶠ h in (micro : Filter ℝ), LossAt (magnify f p q h) (magDir d p q h) x y t (U h)) :
    LossAt F D x y t u := by
  have ax : Tendsto (fun _ => x) (micro : Filter ℝ) (𝓝 x) := tendsto_const_nhds
  have ay : Tendsto (fun _ => y) (micro : Filter ℝ) (𝓝 y) := tendsto_const_nhds
  exact le_of_tendsto_of_tendsto
    (((hF (ax.add hu) ay).add (hF ax (ay.add hu))).sub ((hF ax ay).const_mul 2))
    ((((hD x y t hx hy ht).sub (hD (x+t) y t (by positivity) hy ht)).const_mul 2).add
      (hu.const_mul 3)) hl

theorem pull_gain {F f : ℝ → ℝ → ℝ} {D d : ℝ → ℝ → ℝ → ℝ} {s p q ε : ℝ}
    (hf : CoordLip f) (hd : DirectionData d) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (he : p+q < ε) (hs : 3/2 < s) (hr : Rising f s p q)
    (hF : TangentOf F f p q)
    (hD : ∀ a b w, 0 ≤ a → 0 ≤ b → 0 < w →
      Tendsto (fun h => magDir d p q h a b w) (micro : Filter ℝ) (𝓝 (D a b w)))
    (hg : ∃ x y t, BranchGain F x y t D) : LocalGain f d ε := by
  obtain ⟨x,y,t,hx,hy,ht,hg⟩ := hg
  by_contra hn
  unfold LocalGain at hn
  push Not at hn
  let M := (2*t+4*(x+y))/(2*s-3)
  have hu : ∀ᶠ h in (micro : Filter ℝ), ∃ z : ℝ, (t ≤ z ∧ z ≤ M) ∧
      LossAt (magnify f p q h) (magDir d p q h) x y t z := by
    have hsmall := (micro_zero.mul_const (x+y+t)).eventually
      (gt_mem_nhds (show (0:ℝ)*(x+y+t) < ε-(p+q) by linarith))
    filter_upwards [micro_pos,hsmall] with h hh hh'
    obtain ⟨u,hu,hu',hl⟩ := hn (p+h*x) (q+h*y) (h*t)
      (by positivity) (by positivity) (by positivity) (by linarith)
    have hb := loss_bounded hf hd hp hq (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_right (by positivity)) (by positivity) hu hu' hr hs hl
    refine ⟨u/h,⟨(le_div_iff₀ hh).mpr (by linarith),?_⟩,loss_scaled hh hl⟩
    unfold M
    rw [div_le_div_iff₀ hh (by linarith)]
    linarith
  classical
  let U (h : ℝ) := if hv : ∃ z : ℝ, (t ≤ z ∧ z ≤ M) ∧
      LossAt (magnify f p q h) (magDir d p q h) x y t z then Classical.choose hv else 0
  have hU : ∀ᶠ h in (micro : Filter ℝ), (t ≤ U h ∧ U h ≤ M) ∧
      LossAt (magnify f p q h) (magDir d p q h) x y t (U h) := by
    filter_upwards [hu] with h hv
    unfold U
    rw [dif_pos hv]
    exact Classical.choose_spec hv
  obtain ⟨z,hz,hlim⟩ := ultra_limit micro U (hU.mono fun _ h => h.1)
  exact (hg z hz.1).not_ge (loss_limit hF hD hx hy ht hlim (hU.mono fun _ h => h.2))

/- An effective scale for a limiting branching function -/

lemma CoordLip.continuous {f : ℝ → ℝ → ℝ} (hf : CoordLip f) :
    Continuous (fun p : ℝ × ℝ => f p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have hx : Tendsto (fun q : ℝ × ℝ => q.1) (𝓝 p) (𝓝 p.1) := continuous_fst.continuousAt
  have hy : Tendsto (fun q : ℝ × ℝ => q.2) (𝓝 p) (𝓝 p.2) := continuous_snd.continuousAt
  have hz := (((hx.sub_const p.1).abs.add (hy.sub_const p.2).abs).const_mul 2)
  simp only [sub_self,abs_zero,add_zero,mul_zero] at hz
  have he : Tendsto (fun q : ℝ × ℝ => f q.1 q.2 - f p.1 p.2)
      (𝓝 p) (𝓝 0) := by
    apply squeeze_zero_norm' _ hz
    exact Eventually.of_forall fun q => by rw [Real.norm_eq_abs]; exact hf _ _ _ _
  unfold ContinuousAt
  simpa only [sub_add_cancel,zero_add] using he.add_const (f p.1 p.2)

lemma growth_path {f : ℝ → ℝ → ℝ} {s σ ε : ℝ} (hf : CoordLip f)
    (hf₀ : f 0 0 = 0) (hs : σ < s) (hs' : 3/2 < σ) (hs'' : s ≤ 2)
    (he : 0 < ε) (he' : ε ≤ 1)
    (hl : ∀ x y, 0 ≤ x → 0 ≤ y → x+y ≤ 1 → s*(x+y) ≤ f x y) :
    ∃ (X Y : ℝ → ℝ) (t c a b : ℝ), t < c ∧ HasDerivAt X a t ∧ HasDerivAt Y b t ∧
      0 ≤ a ∧ 0 ≤ b ∧ 1 ≤ 2*(a+b) ∧
      ∀ r ∈ Set.Icc t c, 0 ≤ X r ∧ 0 ≤ Y r ∧ X r + Y r ≤ ε/2 ∧ Rising f σ (X r) (Y r) := by
  let c := (s-σ)*(ε/2)
  let g (p : ℝ × ℝ) := max (f p.1 p.2 - σ*(p.1+p.2)) ((s-σ)*(p.1+p.2))
  have hg : Continuous g := hf.continuous.sub (continuous_const.mul
    (continuous_fst.add continuous_snd)) |>.max (continuous_const.mul
      (continuous_fst.add continuous_snd))
  have hg₀ : g 0 = 0 := by simp [g,hf₀]
  have hs₀ : 0 < s-σ := by linarith
  have hc : 0 < c := by unfold c; positivity
  have hc' : c ≤ s-σ := mul_le_of_le_one_right hs₀.le (by linarith)
  have hlo (p : ℝ × ℝ) (hp : 0 ≤ p) : c*(p.1+p.2) ≤ g p :=
    (mul_le_mul_of_nonneg_right hc' (add_nonneg hp.1 hp.2)).trans (le_max_right _ _)
  have hu (p q : ℝ × ℝ) (_hp : 0 ≤ p) (hpq : p ≤ q) :
      g q ≤ g p + 2*((q.1-p.1)+(q.2-p.2)) := by
    have hx : 0 ≤ q.1-p.1 := sub_nonneg.mpr hpq.1
    have hy : 0 ≤ q.2-p.2 := sub_nonneg.mpr hpq.2
    have h := (abs_le.mp (hf q.1 q.2 p.1 p.2)).2
    rw [abs_of_nonneg hx,abs_of_nonneg hy] at h
    have ha : f p.1 p.2 - σ*(p.1+p.2) ≤ g p := le_max_left _ _
    have hb : (s-σ)*(p.1+p.2) ≤ g p := le_max_right _ _
    apply max_le
    · linarith [mul_nonneg (show 0 ≤ σ by linarith) (add_nonneg hx hy)]
    · linarith [mul_le_mul_of_nonneg_right (show s-σ ≤ 2 by linarith) (add_nonneg hx hy)]
  obtain ⟨X,Y,t,a,b,ht,ht',_,_,hr,ha,hb,ha',hb',hab⟩ := tangent_level hg hg₀ hc hlo hu
  refine ⟨X,Y,t,c,a,b,ht',ha,hb,ha',hb',hab,?_⟩
  intro r hrr
  have h := hr r ⟨ht.le.trans hrr.1,hrr.2⟩
  have hh : (s-σ)*(X r+Y r) ≤ c :=
    (show (s-σ)*(X r+Y r) ≤ g (X r,Y r) from le_max_right _ _).trans (h.2.1.trans_le hrr.2)
  have hsum : X r + Y r ≤ ε/2 := le_of_mul_le_mul_left hh hs₀
  have hx : 0 ≤ X r := h.1.1
  have hy : 0 ≤ Y r := h.1.2
  refine ⟨hx,hy,hsum,?_⟩
  intro u v hu hv huv
  have hv₁ : f (X r) (Y r) - σ*(X r+Y r) ≤ r :=
    (show f (X r) (Y r) - σ*(X r+Y r) ≤ g (X r,Y r) from le_max_left _ _).trans_eq h.2.1
  have hv₂ := h.2.2 (u,v) ⟨hu,hv⟩
  change r ≤ max (f (X r+u) (Y r+v) - σ*(X r+u+(Y r+v))) ((s-σ)*(X r+u+(Y r+v))) at hv₂
  have hv₃ := hl (X r+u) (Y r+v) (by positivity) (by positivity) (by linarith)
  rw [max_eq_left (by linarith)] at hv₂
  linarith

lemma oriented_gain {f : ℝ → ℝ → ℝ} {d : ℝ → ℝ → ℝ → ℝ} {s ε : ℝ}
    {X Y : ℝ → ℝ} {t c a b : ℝ}
    (hf : CoordLip f) (hd : DirectionData d) (hs : 3/2 < s) (he : 0 < ε) (he' : ε ≤ 1)
    (ht : t < c) (ha : HasDerivAt X a t) (hb : HasDerivAt Y b t) (ha' : 0 < a)
    (hb' : 0 ≤ b) (hab : b ≤ a)
    (hr : ∀ r ∈ Set.Icc t c, 0 ≤ X r ∧ 0 ≤ Y r ∧ X r + Y r ≤ ε/2 ∧ Rising f s (X r) (Y r)) :
    LocalGain f d ε := by
  obtain ⟨hp,hq,hle,hr₀⟩ := hr t ⟨le_rfl,ht.le⟩
  obtain ⟨F,hfl,hF⟩ := tangent_function hf (X t) (Y t)
  obtain ⟨D,hdl,hD⟩ := tangent_directions hd hp hq
  apply pull_gain hf hd hp hq (by linarith : X t + Y t < ε) hs hr₀ (F := F) hF hD
  apply tangent_ray hdl hs (f := f) (X := X) (Y := Y) hF hfl ht ha hb ha' hb' hab
  intro r h
  obtain ⟨_,_,hl,hrr⟩ := hr r h
  exact ⟨by linarith,hrr⟩

theorem branching_gain {f : ℝ → ℝ → ℝ} {d e : ℝ → ℝ → ℝ → ℝ} {s ε : ℝ}
    (hf : CoordLip f) (hd : DirectionData d) (he : DirectionData e) (hf₀ : f 0 0 = 0)
    (hs : 3/2 < s) (hs' : s ≤ 2) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hl : ∀ x y, 0 ≤ x → 0 ≤ y → x+y ≤ 1 → s*(x+y) ≤ f x y) :
    LocalGain f d ε ∨ LocalGain (fun x y => f y x) e ε := by
  obtain ⟨σ,hσ,hσ'⟩ := exists_between hs
  obtain ⟨X,Y,t,c,a,b,ht,ha,hb,ha',hb',hab,hr⟩ := growth_path hf hf₀ hσ' hσ hs' hε hε' hl
  rcases le_total b a with h | h
  · exact Or.inl (oriented_gain hf hd hσ hε hε' ht ha hb (by linarith) hb' h hr)
  right
  have hf' : CoordLip (fun x y => f y x) := fun x y u v => by
    rw [add_comm]; exact hf y x v u
  apply oriented_gain hf' he hσ hε hε' ht hb ha (by linarith) ha' h
  intro r hrr
  obtain ⟨hx,hy,hz,hr'⟩ := hr r hrr
  refine ⟨hy,hx,by linarith,?_⟩
  intro u v hu hv huv
  rw [add_comm u v]
  exact hr' v u hv hu (by linarith)

/- Tilted grid cells and their diameters -/

noncomputable def idx (u x : ℝ) := ⌊x/u⌋

lemma idx_bounds {u : ℝ} (hu : 0 < u) (x : ℝ) :
    (idx u x : ℝ)*u ≤ x ∧ x < (idx u x : ℝ)*u + u := by
  refine ⟨(le_div_iff₀ hu).mp (Int.floor_le _),?_⟩
  simpa only [idx,add_mul,one_mul] using (div_lt_iff₀ hu).mp (Int.lt_floor_add_one (x/u))

lemma idx_close {u x y : ℝ} (hu : 0 < u) (h : idx u x = idx u y) : |x-y| ≤ u := by
  obtain ⟨hx,hx'⟩ := idx_bounds hu x
  rw [h] at hx hx'
  obtain ⟨hy,hy'⟩ := idx_bounds hu y
  rw [abs_le]
  constructor <;> linarith

lemma idx_count {A : Type} {S : Finset A} {u U : ℝ} (hu : 0 < u) (hU : 0 ≤ U)
    (f : A → ℝ) (h : ∀ p ∈ S, ∀ q ∈ S, |f p-f q| ≤ U) :
    ((S.image (fun p => idx u (f p))).card : ℝ) ≤ U/u + 2 := by
  let T := S.image (fun p => idx u (f p))
  rcases T.eq_empty_or_nonempty with he | hn
  · change (T.card : ℝ) ≤ _
    rw [he,Finset.card_empty,Nat.cast_zero]
    positivity
  let a := T.min' hn
  let b := T.max' hn
  have ha : a ∈ T := T.min'_mem hn
  have hb : b ∈ T := T.max'_mem hn
  have hab : a ≤ b := T.min'_le _ hb
  have hs : T ⊆ Finset.Icc a b := fun z hz =>
    Finset.mem_Icc.mpr ⟨T.min'_le _ hz,T.le_max' _ hz⟩
  obtain ⟨p,hp,hep⟩ := Finset.mem_image.mp ha
  obtain ⟨q,hq,heq⟩ := Finset.mem_image.mp hb
  have h₁ := (idx_bounds hu (f p)).2
  have h₂ := (idx_bounds hu (f q)).1
  rw [hep] at h₁
  rw [heq] at h₂
  have hn' : (T.card : ℝ) ≤ (b:ℝ)+1-a := by
    have hl := Finset.card_le_card hs
    rw [Int.card_Icc] at hl
    have hl' : (T.card : ℤ) ≤ b+1-a := by omega
    exact_mod_cast hl'
  apply hn'.trans
  rw [← sub_le_iff_le_add,le_div_iff₀ hu]
  linarith [(abs_le.mp (h q hq p hp)).2]

noncomputable def Flags.height (F : Flags) (w : ℝ) (p : ℝ²) :=
  F.y p - (idx w (F.m p) : ℝ)*w*F.x p

noncomputable def Flags.key (F : Flags) (u w v : ℝ) (p : ℝ²) : (ℤ × ℤ) × ℤ :=
  ((idx u (F.x p),idx w (F.m p)),idx v (F.height w p))

def Flags.near (F : Flags) (u w v : ℝ) (p q : ℝ²) : Prop :=
  |F.x q-F.x p| ≤ u ∧ |F.m q-F.m p| ≤ w ∧ |F.gap p q| ≤ v

lemma height_error {F : Flags} {w u : ℝ} {p q : ℝ²} (hw : 0 < w)
    (hm : idx w (F.m p) = idx w (F.m q)) (hx : |F.x q-F.x p| ≤ u) :
    |F.height w q - F.height w p - F.gap p q| ≤ w*u := by
  have he : F.height w q - F.height w p - F.gap p q =
      (F.m p - (idx w (F.m p) : ℝ)*w)*(F.x q-F.x p) := by
    unfold Flags.height Flags.gap
    rw [← hm]
    ring
  rw [he,abs_mul]
  obtain ⟨h₁,h₂⟩ := idx_bounds hw (F.m p)
  have h₃ : |F.m p - (idx w (F.m p) : ℝ)*w| ≤ w := by
    rw [abs_le]; constructor <;> linarith
  exact mul_le_mul h₃ hx (abs_nonneg _) hw.le

lemma key_near {F : Flags} {u w v : ℝ} {p q : ℝ²} (hu : 0 < u) (hw : 0 < w)
    (hv : 0 < v) (huw : u*w ≤ v) (h : F.key u w v p = F.key u w v q) :
    F.near u w (2*v) p q := by
  have hx := idx_close hu (congrArg (fun z => z.1.1) h.symm : idx u (F.x q) = idx u (F.x p))
  have hm : idx w (F.m p) = idx w (F.m q) := congrArg (fun z => z.1.2) h
  have hy := idx_close hv (congrArg Prod.snd h.symm :
    idx v (F.height w q) = idx v (F.height w p))
  have he := height_error hw hm hx
  refine ⟨hx,idx_close hw hm.symm,?_⟩
  rw [abs_le] at hy he ⊢
  constructor <;> linarith

lemma key_inside {F : Flags} {u w : ℝ} {P : Finset ℝ²} (hu : 0 < u) (hw : 0 < w)
    (i j k : ℤ) (h : ∀ p ∈ P, F.key u w (u*w) p = ((i,j),k)) :
    F.inside P (i*u) (k*(u*w)+j*w*(i*u)) (j*w) u w := by
  intro p hp
  have h₁ := idx_bounds hu (F.x p)
  have h₂ := idx_bounds hw (F.m p)
  have h₃ := idx_bounds (mul_pos hu hw) (F.height w p)
  have he := h p hp
  simp only [Flags.key,Prod.mk.injEq] at he
  unfold Flags.height at h₃
  unfold Flags.height at he
  rw [he.1.1] at h₁
  rw [he.1.2] at h₂
  rw [he.2,he.1.2] at h₃
  simp only [abs_le]
  have h₄ := mul_pos hu hw
  constructor
  · constructor <;> linarith
  constructor <;> constructor <;> linarith

/- Covering a phase space box with finer tilted cells -/

lemma card_fibers {A B : Type} [DecidableEq B] {S : Finset A} {M : ℝ}
    (f : A → B) (hm : 0 ≤ M)
    (h : ∀ b ∈ S.image f, ((S.filter fun p => f p = b).card : ℝ) ≤ M) :
    (S.card : ℝ) ≤ M * (S.image f).card := by
  have hh := Finset.card_le_mul_card_image (f := f) S ⌊M⌋₊
    (fun b hb => Nat.le_floor (h b hb))
  exact (show (S.card : ℝ) ≤ (⌊M⌋₊:ℝ) * (S.image f).card by exact_mod_cast hh).trans
    (mul_le_mul_of_nonneg_right (Nat.floor_le hm) (by positivity))

lemma product_image {A B C : Type} [DecidableEq B] [DecidableEq C]
    {S : Finset A} {M : ℝ} (f : A → B) (g : A → C) (hm : 0 ≤ M)
    (h : ∀ b ∈ S.image f, (((S.filter fun p => f p = b).image g).card : ℝ) ≤ M) :
    ((S.image fun p => (f p,g p)).card : ℝ) ≤ M * (S.image f).card := by
  let T := S.image fun p => (f p,g p)
  have ht : T.image Prod.fst = S.image f := by simp [T,Finset.image_image,Function.comp_def]
  rw [← ht]
  apply card_fibers Prod.fst hm
  intro b hb
  rw [ht] at hb
  refine le_trans ?_ (h b hb)
  norm_cast
  apply Finset.card_le_card_of_injOn Prod.snd
  · rintro ⟨i,j⟩ hij
    obtain ⟨hp,he⟩ := Finset.mem_filter.mp hij
    obtain ⟨p,hp',he'⟩ := Finset.mem_image.mp hp
    exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr
      ⟨hp',(congrArg Prod.fst he').trans he⟩,congrArg Prod.snd he'⟩
  intro z hz r hr he
  exact Prod.ext ((Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hr).2.symm) he

lemma key_cover {F : Flags} {P : Finset ℝ²} {u w v U W V : ℝ}
    (hu : 0 < u) (hw : 0 < w) (hv : 0 < v) (huw : u*w ≤ v)
    (hU : 0 ≤ U) (hW : 0 ≤ W) (hV : 0 ≤ V)
    (h : ∀ p ∈ P, ∀ q ∈ P, F.near U W V p q) :
    ((P.image (F.key u w v)).card : ℝ) ≤ (V/v+3)*((W/w+2)*(U/u+2)) := by
  let f (p : ℝ²) := idx u (F.x p)
  let g (p : ℝ²) := idx w (F.m p)
  let k (p : ℝ²) := (f p,g p)
  have hx : ((P.image f).card : ℝ) ≤ U/u+2 :=
    idx_count hu hU F.x (fun p hp q hq => (h q hq p hp).1)
  have hm : ((P.image k).card : ℝ) ≤ (W/w+2)*(U/u+2) := by
    refine le_trans (product_image f g (by positivity : 0 ≤ W/w+2) ?_)
      (mul_le_mul_of_nonneg_left hx (by positivity))
    intro i _
    exact idx_count hw hW F.m fun p hp q hq =>
      (h q (Finset.mem_filter.mp hq).1 p (Finset.mem_filter.mp hp).1).2.1
  refine le_trans (product_image k (fun p => idx v (F.height w p)) (by positivity : 0 ≤ V/v+3) ?_)
    (mul_le_mul_of_nonneg_left hm (by positivity))
  intro i _
  rw [show V/v + 3 = (V+v)/v+2 by field_simp; ring]
  apply idx_count hv (by positivity)
  intro q hq p hp
  obtain ⟨hp',hep⟩ := Finset.mem_filter.mp hp
  obtain ⟨hq',heq⟩ := Finset.mem_filter.mp hq
  have he := hep.trans heq.symm
  have hx' := idx_close hu (congrArg Prod.fst he.symm : idx u (F.x q) = idx u (F.x p))
  have he' := height_error hw (congrArg Prod.snd he : idx w (F.m p) = idx w (F.m q)) hx'
  have hg := (h p hp' q hq').2.2
  rw [abs_le] at he' hg ⊢
  constructor <;> linarith

/- Comparing fibers of several partitions -/

section
variable {A B : Type} [DecidableEq B]

def peak (f : A → B) (P : Finset A) := P.sup (load f P)

lemma peak_le_card (f : A → B) (P : Finset A) : peak f P ≤ P.card :=
  Finset.sup_le fun _ _ => Finset.card_filter_le _ _

lemma load_le_peak (f : A → B) {P : Finset A} {p} (hp : p ∈ P) : load f P p ≤ peak f P :=
  Finset.le_sup (f := load f P) hp

lemma peak_pos (f : A → B) {P : Finset A} (hp : P.Nonempty) : 0 < peak f P := by
  obtain ⟨p,hp⟩ := hp
  exact lt_of_lt_of_le (Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩ :
    0 < load f P p) (load_le_peak f hp)

lemma card_le_peak {P S : Finset A} (f : A → B) (hs : S ⊆ P) :
    S.card ≤ peak f P * (S.image f).card := by
  apply Finset.card_le_mul_card_image
  intro b hb
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hb
  exact (Finset.card_le_card (Finset.filter_subset_filter _ hs)).trans (load_le_peak f (hs hp))

lemma compare_fibers (f g : A → B) {P : Finset A} (hp : P.Nonempty) {K : ℕ}
    (hg : ∀ p ∈ P, peak g P ≤ K * load g P p)
    {C D : ℝ}
    (hc : ∀ S ⊆ P, (∀ p ∈ S, ∀ q ∈ S, ∃ r ∈ P, ∃ z ∈ P,
      g p = g r ∧ f r = f z ∧ g z = g q) → (S.card : ℝ) ≤ C)
    (hd : ∀ S ⊆ P, (∀ p ∈ S, ∀ q ∈ S, f p = f q ∧ g p = g q) → (S.card : ℝ) ≤ D)
    (hd₀ : 0 ≤ D) :
    (peak f P : ℝ) * peak g P ≤ D * (K * C) := by
  obtain ⟨x,hx,hmax⟩ := P.exists_max_image (load f P) hp
  let V := P.filter fun z => f z = f x
  let T := P.filter fun z => g z ∈ V.image g
  have hv : V ⊆ P := Finset.filter_subset _ _
  have ht : (T.card : ℝ) ≤ C := by
    apply hc T (Finset.filter_subset _ _)
    intro p hp q hq
    obtain ⟨r,hr,he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hp).2
    obtain ⟨z,hz,he'⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hq).2
    exact ⟨r,hv hr,z,hv hz,he.symm,
      (Finset.mem_filter.mp hr).2.trans (Finset.mem_filter.mp hz).2.symm,he'⟩
  have hV : (V.card : ℝ) ≤ D*(V.image g).card := by
    apply card_fibers g hd₀
    intro b _
    apply hd _ ((Finset.filter_subset _ _).trans hv)
    intro p hp q hq
    obtain ⟨hp',he⟩ := Finset.mem_filter.mp hp
    obtain ⟨hq',he'⟩ := Finset.mem_filter.mp hq
    exact ⟨(Finset.mem_filter.mp hp').2.trans (Finset.mem_filter.mp hq').2.symm,he.trans he'.symm⟩
  have hs : (V.image g).card * peak g P ≤ K * T.card := by
    unfold T
    rw [← Finset.sum_card_fiberwise_eq_card_filter,Finset.mul_sum,← smul_eq_mul,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro b hb
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hb
    exact hg p (hv hp)
  have hl : (peak f P : ℝ) ≤ V.card := by
    exact_mod_cast (show peak f P ≤ V.card from Finset.sup_le hmax)
  calc
    _ ≤ (D*(V.image g).card) * peak g P := by gcongr; exact hl.trans hV
    _ = D * ((V.image g).card * (peak g P : ℝ)) := mul_assoc _ _ _
    _ ≤ D * (K * (T.card : ℝ)) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hs) hd₀
    _ ≤ _ := by gcongr

end

/- Approximate submodularity for tilted rectangles -/

lemma near_chain {F : Flags} {u w v a b c : ℝ} {p q r : ℝ²}
    (h₁ : F.near u w v p q) (h₂ : F.near a b c q r) :
    F.near (u+a) (w+b) (v+c+w*a) p r := by
  have hx := h₁.1
  have hm := h₁.2.1
  have hy := h₁.2.2
  have hx' := h₂.1
  have hm' := h₂.2.1
  have hy' := h₂.2.2
  have h : F.gap p r = F.gap p q + F.gap q r + (F.m q-F.m p)*(F.x r-F.x q) := by
    unfold Flags.gap
    ring
  refine ⟨?_,?_,?_⟩
  · rw [abs_le] at hx hx' ⊢; constructor <;> linarith
  · rw [abs_le] at hm hm' ⊢; constructor <;> linarith
  rw [h]
  apply (abs_add_le _ _).trans
  apply add_le_add ((abs_add_le _ _).trans (add_le_add hy hy'))
  rw [abs_mul]
  exact mul_le_mul hm hx' (abs_nonneg _) ((abs_nonneg _).trans hm)

lemma near_weaken {F : Flags} {u w v a b c : ℝ} {p q : ℝ²} (h : F.near u w v p q)
    (hu : u ≤ a) (hw : w ≤ b) (hv : v ≤ c) : F.near a b c p q :=
  ⟨h.1.trans hu,h.2.1.trans hw,h.2.2.trans hv⟩

lemma near_three {F : Flags} {u w v : ℝ} {p q r z : ℝ²}
    (huw : u*w ≤ v) (h₁ : F.near u w (2*v) p q) (h₂ : F.near u w (2*v) q r)
    (h₃ : F.near u w (2*v) r z) : F.near (3*u) (3*w) (9*v) p z :=
  near_weaken (near_chain (near_chain h₁ h₂) h₃) (by linarith) (by linarith) (by linarith)

lemma box_content {F : Flags} {P S : Finset ℝ²} {u w v U W V : ℝ}
    (hu : 0 < u) (hw : 0 < w) (hv : 0 < v) (huw : u*w ≤ v)
    (hU : 0 ≤ U) (hW : 0 ≤ W) (hV : 0 ≤ V)
    (hs : S ⊆ P) (h : ∀ p ∈ S, ∀ q ∈ S, F.near U W V p q) :
    (S.card : ℝ) ≤ peak (F.key u w v) P * ((V/v+3)*((W/w+2)*(U/u+2))) := by
  have hi := key_cover hu hw hv huw hU hW hV h
  have h₁ := card_le_peak (F.key u w v) hs
  exact (show (S.card : ℝ) ≤ peak (F.key u w v) P * ((S.image (F.key u w v)).card : ℝ)
    by exact_mod_cast h₁).trans (mul_le_mul_of_nonneg_left hi (by positivity))

lemma nearby_content {F : Flags} {P S : Finset ℝ²} {u w v : ℝ}
    (hu : 0 < u) (hw : 0 < w) (hv : 0 < v) (huw : u*w ≤ v)
    (hs : S ⊆ P) (h : ∀ p ∈ S, ∀ q ∈ S, F.near (3*u) (3*w) (9*v) p q) :
    (S.card : ℝ) ≤ peak (F.key u w v) P * (300:ℝ) := by
  have hh := box_content hu hw hv huw (by positivity) (by positivity) (by positivity) hs h
  rw [mul_div_cancel_right₀ _ hv.ne',mul_div_cancel_right₀ _ hw.ne',
    mul_div_cancel_right₀ _ hu.ne'] at hh
  norm_num at hh
  exact hh

/- Submodularity of cell counts up to a constant and the uniformity loss -/

structure Widths where
  u : ℝ
  w : ℝ
  v : ℝ
  hu : 0 < u
  hw : 0 < w
  hv : 0 < v
  valid : u*w ≤ v

noncomputable def Widths.code (A : Widths) (F : Flags) := F.key A.u A.w A.v

def Widths.finer (A C : Widths) : Prop := A.u ≤ C.u ∧ A.w ≤ C.w ∧ A.v ≤ C.v

lemma Widths.coarse {A C : Widths} {F : Flags} {p q : ℝ²}
    (h : A.finer C) (he : A.code F p = A.code F q) :
    F.near C.u C.w (2*C.v) p q :=
  near_weaken (key_near A.hu A.hw A.hv A.valid he) h.1 h.2.1
    (mul_le_mul_of_nonneg_left h.2.2 (by norm_num))

lemma submodular {P : Finset ℝ²} (hp : P.Nonempty) (F : Flags) (A B C D : Widths)
    {K : ℕ} (hub : ∀ p ∈ P, peak (B.code F) P ≤ K * load (B.code F) P p)
    (hac : A.finer C) (hbc : B.finer C)
    (hu : min A.u B.u ≤ D.u) (hw : min A.w B.w ≤ D.w) (hv : min A.v B.v ≤ D.v) :
    (peak (A.code F) P : ℝ) * peak (B.code F) P ≤
      (peak (D.code F) P * (300:ℝ)) * (K * (peak (C.code F) P * (300:ℝ))) := by
  apply compare_fibers _ _ hp hub _ _ (by positivity)
  · intro S hs h
    apply nearby_content C.hu C.hw C.hv C.valid hs
    intro p hp q hq
    obtain ⟨r,_,z,_,h₁,h₂,h₃⟩ := h p hp q hq
    exact near_three C.valid (Widths.coarse hbc h₁) (Widths.coarse hac h₂) (Widths.coarse hbc h₃)
  intro S hs h
  apply nearby_content D.hu D.hw D.hv D.valid hs
  intro p hp q hq
  obtain ⟨h₁,h₂⟩ := h p hp q hq
  obtain ⟨ha,hb,hc⟩ := key_near A.hu A.hw A.hv A.valid h₁
  obtain ⟨ha',hb',hc'⟩ := key_near B.hu B.hw B.hv B.valid h₂
  have hx := (le_min ha ha').trans hu
  have hm := (le_min hb hb').trans hw
  have hy : |F.gap p q| ≤ 2*D.v := by
    rcases min_le_iff.mp hv with h | h <;> linarith
  exact ⟨by linarith [D.hu],by linarith [D.hw],by linarith [D.hv]⟩

/- Logarithmic growth rates along an ultrafilter -/

structure Scale (ι : Type) where
  U : Ultrafilter ι
  R : ι → ℝ
  large : Tendsto R (U : Filter ι) atTop

namespace Scale

variable {ι : Type} (L : Scale ι)

noncomputable def width (x : ℝ) (i : ι) := Real.exp (-(L.R i)*x)

lemma width_pos (x : ℝ) (i : ι) : 0 < L.width x i := Real.exp_pos _

lemma width_add (x y : ℝ) (i : ι) : L.width (x+y) i = L.width x i * L.width y i := by
  simp only [width,mul_add,Real.exp_add]

lemma width_anti {x y : ℝ} (h : x ≤ y) {i : ι} (hi : 0 < L.R i) :
    L.width y i ≤ L.width x i :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (by linarith))

lemma pos : ∀ᶠ i in (L.U : Filter ι), 0 < L.R i := L.large.eventually (eventually_gt_atTop _)

def Rate (a : ι → ℝ) (x : ℝ) : Prop :=
  (∀ᶠ i in (L.U : Filter ι), 0 < a i) ∧
  Tendsto (fun i => Real.log (a i) / L.R i) (L.U : Filter ι) (𝓝 x)

lemma rate_const {c : ℝ} (hc : 0 < c) : L.Rate (fun _ => c) 0 :=
  ⟨Eventually.of_forall fun _ => hc,tendsto_const_nhds.div_atTop L.large⟩

lemma rate_width (x : ℝ) : L.Rate (L.width x) (-x) := by
  refine ⟨Eventually.of_forall (L.width_pos x),tendsto_const_nhds.congr' ?_⟩
  filter_upwards [L.pos] with i hi
  rw [width, Real.log_exp]
  field_simp

variable {L} {a b : ι → ℝ} {x y : ℝ}

lemma Rate.mul (ha : L.Rate a x) (hb : L.Rate b y) :
    L.Rate (fun i => a i*b i) (x+y) := by
  refine ⟨ha.1.and hb.1 |>.mono fun _ h => mul_pos h.1 h.2,(ha.2.add hb.2).congr' ?_⟩
  filter_upwards [ha.1,hb.1] with i hi hj
  rw [Real.log_mul hi.ne' hj.ne',add_div]

lemma Rate.div (ha : L.Rate a x) (hb : L.Rate b y) :
    L.Rate (fun i => a i/b i) (x-y) := by
  refine ⟨ha.1.and hb.1 |>.mono fun _ h => div_pos h.1 h.2,(ha.2.sub hb.2).congr' ?_⟩
  filter_upwards [ha.1,hb.1] with i hi hj
  rw [Real.log_div hi.ne' hj.ne',sub_div]

lemma Rate.pow (ha : L.Rate a x) (y : ℝ) :
    L.Rate (fun i => a i ^ y) (y*x) := by
  refine ⟨ha.1.mono fun _ h => Real.rpow_pos_of_pos h _,(ha.2.const_mul y).congr' ?_⟩
  filter_upwards [ha.1] with i hi
  rw [Real.log_rpow hi,mul_div_assoc]

lemma Rate.le (ha : L.Rate a x) (hb : L.Rate b y)
    (h : ∀ᶠ i in (L.U : Filter ι), a i ≤ b i) : x ≤ y := by
  apply le_of_tendsto_of_tendsto ha.2 hb.2
  filter_upwards [h,ha.1,L.pos] with i hi hp hr
  exact div_le_div_of_nonneg_right (Real.log_le_log hp hi) hr.le

lemma Rate.lt (ha : L.Rate a x) (hb : L.Rate b y) (h : x < y) :
    ∀ᶠ i in (L.U : Filter ι), a i < b i := by
  filter_upwards [ha.2.eventually_lt hb.2 h,ha.1,hb.1,L.pos] with i hi hp hq hr
  exact (Real.log_lt_log_iff hp hq).mp ((div_lt_div_iff_of_pos_right hr).mp hi)

lemma Rate.squeeze {c : ι → ℝ} (ha : L.Rate a x) (hb : L.Rate b x)
    (h : ∀ᶠ i in (L.U : Filter ι), a i ≤ c i ∧ c i ≤ b i) : L.Rate c x := by
  have hp := (ha.1.and h).mono fun i hi => hi.1.trans_le hi.2.1
  refine ⟨hp,tendsto_of_tendsto_of_tendsto_of_le_of_le' ha.2 hb.2 ?_ ?_⟩
  · filter_upwards [L.pos,h,ha.1] with i hr hi h₁
    exact div_le_div_of_nonneg_right (Real.log_le_log h₁ hi.1) hr.le
  filter_upwards [L.pos,h,hp] with i hr hi h₁
  exact div_le_div_of_nonneg_right (Real.log_le_log h₁ hi.2) hr.le

lemma Rate.bounded {c : ι → ℝ} (ha : L.Rate a x) (hb : L.Rate b y)
    (h : ∀ᶠ i in (L.U : Filter ι), a i ≤ c i ∧ c i ≤ b i) :
    ∃ z, L.Rate c z := by
  have hp := (ha.1.and h).mono fun i hi => hi.1.trans_le hi.2.1
  have hlim : ∀ᶠ i in (L.U : Filter ι),
      x-1 ≤ Real.log (c i)/L.R i ∧ Real.log (c i)/L.R i ≤ y+1 := by
    filter_upwards [L.pos,h,ha.1,hp,ha.2.eventually (lt_mem_nhds (by linarith : x-1 < x)),
      hb.2.eventually (gt_mem_nhds (by linarith : y < y+1))] with i hr hi ha' hc hx hy
    exact ⟨hx.le.trans (div_le_div_of_nonneg_right (Real.log_le_log ha' hi.1) hr.le),
      (div_le_div_of_nonneg_right (Real.log_le_log hc hi.2) hr.le).trans hy.le⟩
  obtain ⟨z,_,hz⟩ := ultra_limit L.U _ hlim
  exact ⟨z,hp,hz⟩

end Scale

/- From inequalities for three coordinates to an effective incidence inequality -/

structure RankRules (H : ℝ → ℝ → ℝ → ℝ) : Prop where
  inc : ∀ x y z a b c, z ≤ x+y → c ≤ a+b → x ≤ a → y ≤ b → z ≤ c →
    H x y z ≤ H a b c ∧ H a b c ≤ H x y z + (a-x)+(b-y)+(c-z)
  submod : ∀ x y z a b c r, z ≤ x+y → c ≤ a+y → x ≤ a → z ≤ c → y ≤ b → c ≤ a+b →
    r = H a b c → r + H x y z ≤ H x b z + H a y c
  dual : ∀ x y z a b c r, z ≤ x+y → c ≤ x+b → y ≤ b → z ≤ c → x ≤ a → c ≤ a+b →
    r = H a b c → r + H x y z ≤ H a y z + H x b c

noncomputable def diagRank (H : ℝ → ℝ → ℝ → ℝ) (x y : ℝ) := H x y (x+y)

noncomputable def dirRank (H : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :=
  H x (y+t) (x+y) - diagRank H x y

noncomputable def reverseRank (H : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) := H y x z

lemma RankRules.flip {H : ℝ → ℝ → ℝ → ℝ} (h : RankRules H) : RankRules (reverseRank H) := by
  constructor
  · intro x y z a b c hz hc hx hy hzc
    obtain ⟨h₁,h₂⟩ := h.inc y x z b a c (by linarith) (by linarith) hy hx hzc
    exact ⟨h₁,by unfold reverseRank; linarith⟩
  · intro x y z a b c r hz hc hx hzc hy hc' hr
    exact h.dual y x z b a c r (by linarith) (by linarith) hx hzc hy (by linarith) hr
  · intro x y z a b c r hz hc hy hzc hx hc' hr
    exact h.submod y x z b a c r (by linarith) (by linarith) hy hzc hx (by linarith) hr

lemma RankRules.lip {H : ℝ → ℝ → ℝ → ℝ} (h : RankRules H) : CoordLip (diagRank H) := by
  have hh (x y a b : ℝ) (hx : x ≤ a) (hy : y ≤ b) :
      diagRank H x y ≤ diagRank H a b ∧
      diagRank H a b ≤ diagRank H x y + 2*((a-x)+(b-y)) := by
    obtain ⟨h₁,h₂⟩ := h.inc x y (x+y) a b (a+b) le_rfl le_rfl hx hy (add_le_add hx hy)
    exact ⟨h₁,by unfold diagRank; linarith⟩
  intro x y u v
  have h₁ := hh x y (max x u) (max y v) (le_max_left _ _) (le_max_left _ _)
  have h₂ := hh u v (max x u) (max y v) (le_max_right _ _) (le_max_right _ _)
  have h₃ : max x u ≤ u + |x-u| := max_le (by linarith [le_abs_self (x-u)])
    (by linarith [abs_nonneg (x-u)])
  have h₄ : max y v ≤ v + |y-v| := max_le (by linarith [le_abs_self (y-v)])
    (by linarith [abs_nonneg (y-v)])
  have h₅ : max x u ≤ x + |x-u| := max_le (by linarith [abs_nonneg (x-u)])
    (by linarith [neg_le_abs (x-u)])
  have h₆ : max y v ≤ y + |y-v| := max_le (by linarith [abs_nonneg (y-v)])
    (by linarith [neg_le_abs (y-v)])
  rw [abs_le]
  constructor <;> linarith

lemma RankRules.directions {H : ℝ → ℝ → ℝ → ℝ} (h : RankRules H) :
    DirectionData (dirRank H) := by
  refine ⟨?_,?_,?_⟩
  · intro x y t _ _ ht
    obtain ⟨h₁,h₂⟩ := h.inc x y (x+y) x (y+t) (x+y) le_rfl (by linarith)
      le_rfl (by linarith) le_rfl
    unfold dirRank diagRank
    constructor <;> linarith
  · intro x a y t _ hxa _ ht
    have h₁ := h.submod x y (x+y) a (y+t) (a+y) _ le_rfl le_rfl hxa (by linarith)
      (by linarith) (by linarith) rfl
    unfold dirRank diagRank
    linarith
  intro x y a b _ _ ha hb
  have h₁ := h.submod x (y+a) (x+y) x (y+a+b) (x+(y+a)) _ (by linarith) le_rfl
    le_rfl (by linarith) (by linarith) (by linarith) rfl
  unfold dirRank diagRank
  rw [← add_assoc y a b]
  linarith

def RankGain (H : ℝ → ℝ → ℝ → ℝ) (ε : ℝ) : Prop :=
  ∃ x y t : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 < t ∧ x+y+t < ε ∧
    ∀ u : ℝ, t ≤ u → x+y+u ≤ 1 →
      2*(diagRank H (x+t) y + diagRank H x (y+t) - H (x+t) (y+t) (x+y+t) - t) + 3*u <
        diagRank H (x+u) y + diagRank H x (y+u)

lemma rank_gain_of_local {H : ℝ → ℝ → ℝ → ℝ} {ε : ℝ} (h : RankRules H)
    (hg : LocalGain (diagRank H) (dirRank H) ε) : RankGain H ε := by
  obtain ⟨x,y,t,hx,hy,ht,he,hu⟩ := hg
  refine ⟨x,y,t,hx,hy,ht,he,?_⟩
  intro u hut hum
  have hh := lt_of_not_ge (hu u hut hum)
  have h₁ := (h.inc x (y+t) (x+y) x (y+t) (x+(y+t)) (by linarith)
    le_rfl le_rfl le_rfl (by linarith)).2
  unfold dirRank diagRank at hh
  unfold diagRank
  rw [show x+t+y = x+y+t by ring] at hh ⊢
  linarith

theorem rank_gain {H : ℝ → ℝ → ℝ → ℝ} {s ε : ℝ} (h : RankRules H) (h₀ : H 0 0 0 = 0)
    (hs : 3/2 < s) (hs' : s ≤ 2) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hl : ∀ x y, 0 ≤ x → 0 ≤ y → x+y ≤ 1 → s*(x+y) ≤ diagRank H x y) :
    RankGain H ε := by
  rcases branching_gain h.lip h.directions h.flip.directions
      (by simpa [diagRank] using h₀) hs hs' hε hε' hl with h₁ | h₂
  · exact rank_gain_of_local h h₁
  have he : (fun x y => diagRank H y x) = diagRank (reverseRank H) := by
    funext x y
    simp only [diagRank,reverseRank,add_comm y x]
  rw [he] at h₂
  obtain ⟨y,x,t,hy,hx,ht,he',hu⟩ := rank_gain_of_local h.flip h₂
  refine ⟨x,y,t,hx,hy,ht,by linarith,?_⟩
  intro u hut hum
  have hh := hu u hut (by linarith)
  unfold diagRank reverseRank at hh
  unfold diagRank
  simp only [add_comm,add_left_comm] at hh ⊢
  exact hh

/- The limiting dimension of a family of uniform configurations -/

noncomputable def Scale.grid {ι : Type} (L : Scale ι) (F : ι → Flags) (x y z : ℝ) (i : ι) :=
  (F i).key (L.width x i) (L.width y i) (L.width z i)

structure Model (ι : Type) where
  L : Scale ι
  F : ι → Flags
  P : ι → Finset ℝ²
  K : ι → ℕ
  N : ℝ
  pop : L.Rate (fun i => (P i).card) N
  cheap : L.Rate (fun i => K i) 0
  flat : ∀ x y z, ∀ᶠ i in (L.U : Filter ι), ∀ p ∈ P i,
    peak (L.grid F x y z i) (P i) ≤ K i * load (L.grid F x y z i) (P i) p
  bounded : ∀ᶠ i in (L.U : Filter ι), (F i).bounded (P i)
  separated : ∀ᶠ i in (L.U : Filter ι), (F i).separated (P i) (L.width 1 i)

namespace Model

variable {ι : Type} (M : Model ι)

noncomputable def mass (x y z : ℝ) (i : ι) : ℝ := peak (M.L.grid M.F x y z i) (M.P i)

lemma inhabited : ∀ᶠ i in (M.L.U : Filter ι), (M.P i).Nonempty := by
  filter_upwards [M.pop.1] with i hi
  exact Finset.card_pos.mp (by exact_mod_cast hi)

lemma mass_rate (x y z : ℝ) : ∃ r, M.L.Rate (M.mass x y z) r := by
  apply (M.L.rate_const zero_lt_one).bounded M.pop
  filter_upwards [M.inhabited] with i hi
  unfold mass
  exact ⟨by exact_mod_cast (Nat.succ_le_of_lt (peak_pos (M.L.grid M.F x y z i) hi)),by exact_mod_cast peak_le_card _ _⟩

noncomputable def dim (x y z : ℝ) := M.N - Classical.choose (M.mass_rate x y z)

lemma rate (x y z : ℝ) : M.L.Rate (M.mass x y z) (M.N - M.dim x y z) := by
  unfold dim
  rw [sub_sub_cancel]
  exact Classical.choose_spec (M.mass_rate x y z)

lemma dim_nonneg (x y z : ℝ) : 0 ≤ M.dim x y z := by
  have hh := (M.rate x y z).le M.pop (Eventually.of_forall fun i =>
    Nat.cast_le.mpr (peak_le_card _ _))
  linarith

lemma dim_zero : M.dim 0 0 0 = 0 := by
  have hh := M.pop.le ((M.rate 0 0 0).mul (M.L.rate_const (by norm_num : (0:ℝ) < 300))) (by
    filter_upwards [M.bounded] with i hi
    simp only [mass,Scale.grid,Scale.width, mul_zero,Real.exp_zero]
    apply nearby_content zero_lt_one zero_lt_one zero_lt_one (by norm_num) (Finset.Subset.refl _)
    intro p hp q hq
    obtain ⟨hx,hy,hm⟩ := hi p hp
    obtain ⟨hx',hy',hm'⟩ := hi q hq
    have ha := (abs_sub _ _).trans (add_le_add hx' hx)
    have hb := (abs_sub _ _).trans (add_le_add hm' hm)
    have hc := (abs_sub _ _).trans (add_le_add hy' hy)
    refine ⟨by linarith,by linarith,?_⟩
    unfold Flags.gap
    refine (abs_sub _ _).trans ((add_le_add hc (show |(M.F i).m p * ((M.F i).x q - (M.F i).x p)| ≤ 1*(1+1) from ?_)).trans ?_)
    · rw [abs_mul]; exact mul_le_mul hm ha (abs_nonneg _) zero_le_one
    norm_num)
  linarith [M.dim_nonneg 0 0 0]

lemma dim_inc (x y z a b c : ℝ) (hz : z ≤ x+y) (hc : c ≤ a+b)
    (hx : x ≤ a) (hy : y ≤ b) (hzc : z ≤ c) :
    M.dim x y z ≤ M.dim a b c ∧
      M.dim a b c ≤ M.dim x y z + (a-x)+(b-y)+(c-z) := by
  have key (i : ι) (hi : 0 < M.L.R i) {x y z : ℝ} (h : z ≤ x+y) :
      M.L.width x i * M.L.width y i ≤ M.L.width z i := by
    rw [← M.L.width_add]
    exact M.L.width_anti h hi
  have comp (x y z a b c : ℝ) (hz : z ≤ x+y) (hc : c ≤ a+b) (i : ι) (hi : 0 < M.L.R i)
      (hn : (M.P i).Nonempty) :
      M.mass x y z i ≤ M.mass a b c i * ((2*M.L.width z i/M.L.width c i+3)*
        ((M.L.width y i/M.L.width b i+2)*(M.L.width x i/M.L.width a i+2))) := by
    let J := M.L.grid M.F x y z i
    obtain ⟨p,hp,hmax⟩ := (M.P i).exists_max_image (load J (M.P i)) hn
    let S := (M.P i).filter fun q => J q = J p
    have hs : M.mass x y z i ≤ S.card := Nat.cast_le.mpr (Finset.sup_le hmax)
    apply hs.trans
    apply box_content (M.L.width_pos a i) (M.L.width_pos b i) (M.L.width_pos c i)
      (key i hi hc) (M.L.width_pos x i).le (M.L.width_pos y i).le
      (mul_nonneg (by norm_num) (M.L.width_pos z i).le) (Finset.filter_subset _ _)
    intro r hr q hq
    exact key_near (M.L.width_pos x i) (M.L.width_pos y i) (M.L.width_pos z i) (key i hi hz)
      ((Finset.mem_filter.mp hr).2.trans (Finset.mem_filter.mp hq).2.symm)
  have h₁ := (M.rate a b c).le ((M.rate x y z).mul (M.L.rate_const (by norm_num : (0:ℝ) < 45))) (by
    filter_upwards [M.L.pos,M.inhabited] with i hi hn
    refine (comp a b c x y z hc hz i hi hn).trans (mul_le_mul_of_nonneg_left ?_ (by
      unfold mass; positivity))
    have h (u v : ℝ) (huv : u ≤ v) : M.L.width v i / M.L.width u i ≤ 1 :=
      (div_le_one (M.L.width_pos _ _)).mpr (M.L.width_anti huv hi)
    have hp := M.L.width_pos
    rw [mul_div_assoc]
    calc
      _ ≤ ((2:ℝ)*1+3)*((1+2)*(1+2)) := by
        have hx' := h x a hx
        have hy' := h y b hy
        have hz' := h z c hzc
        have h₁ := hp z i
        have h₂ := hp y i
        have h₃ := hp x i
        have h₄ := hp c i
        have h₅ := hp b i
        have h₆ := hp a i
        gcongr
      _ = _ := by norm_num)
  have h₂ := (M.rate x y z).le ((M.rate a b c).mul ((M.L.rate_const
    (by norm_num : (0:ℝ)<45)).mul (((M.L.rate_width z).div (M.L.rate_width c)).mul
      (((M.L.rate_width y).div (M.L.rate_width b)).mul
        ((M.L.rate_width x).div (M.L.rate_width a)))))) (by
    filter_upwards [M.L.pos,M.inhabited] with i hi hn
    refine (comp x y z a b c hz hc i hi hn).trans (mul_le_mul_of_nonneg_left ?_ (by
      unfold mass; positivity))
    have h (u v : ℝ) (huv : u ≤ v) : 1 ≤ M.L.width u i / M.L.width v i :=
      (one_le_div (M.L.width_pos _ _)).mpr (M.L.width_anti huv hi)
    have hh (X Y Z : ℝ) (hx : 1 ≤ X) (hy : 1 ≤ Y) (hz : 1 ≤ Z) :
        (2*Z+3)*((Y+2)*(X+2)) ≤ 45*(Z*(Y*X)) := by
      calc
        _ ≤ (5*Z)*((3*Y)*(3*X)) := by gcongr <;> linarith
        _ = _ := by ring
    rw [mul_div_assoc]
    exact hh _ _ _ (h x a hx) (h y b hy) (h z c hzc))
  constructor <;> linarith

end Model

/- Passing the discrete submodularity inequalities to limits -/

namespace Model

variable {ι : Type} (M : Model ι)

lemma dim_sub (x y z a b c r s t : ℝ)
    (hz : z ≤ x+y) (hc : c ≤ a+b) (ht : t ≤ r+s)
    (hx : x ≤ a) (hy : y ≤ b) (hzc : z ≤ c)
    (hr : x ≤ r) (hs : y ≤ s) (hzt : z ≤ t) :
    M.dim (max a r) (max b s) (max c t) + M.dim x y z ≤ M.dim a b c + M.dim r s t := by
  have h₁ := ((M.rate a b c).mul (M.rate r s t)).le
    (((M.rate (max a r) (max b s) (max c t)).mul (M.L.rate_const
      (by norm_num : (0:ℝ)<300))).mul (M.cheap.mul ((M.rate x y z).mul
        (M.L.rate_const (by norm_num : (0:ℝ)<300))))) (by
    filter_upwards [M.L.pos,M.inhabited,M.flat r s t] with i hi hn hf
    let W (x y z : ℝ) (h : z ≤ x+y) : Widths :=
      ⟨M.L.width x i,M.L.width y i,M.L.width z i,M.L.width_pos _ _,M.L.width_pos _ _,
        M.L.width_pos _ _,by rw [← M.L.width_add]; exact M.L.width_anti h hi⟩
    have hm (a b : ℝ) : min (M.L.width a i) (M.L.width b i) ≤ M.L.width (max a b) i := by
      rcases le_total a b with h | h
      · rw [max_eq_right h]; exact min_le_right _ _
      rw [max_eq_left h]; exact min_le_left _ _
    have hmax : max c t ≤ max a r + max b s :=
      max_le (hc.trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
        (ht.trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
    exact submodular hn (M.F i) (W a b c hc) (W r s t ht) (W x y z hz)
      (W _ _ _ hmax) hf
      ⟨M.L.width_anti hx hi,M.L.width_anti hy hi,M.L.width_anti hzc hi⟩
      ⟨M.L.width_anti hr hi,M.L.width_anti hs hi,M.L.width_anti hzt hi⟩
      (hm a r) (hm b s) (hm c t))
  linarith

lemma rules : RankRules M.dim := by
  refine ⟨M.dim_inc,?_,?_⟩
  · intro x y z a b c r hz hc hx hzc hy _ hr
    have hh := M.dim_sub x y z x b z a y c hz (by linarith) hc
      le_rfl hy le_rfl hx le_rfl hzc
    rwa [max_eq_right hx,max_eq_left hy,max_eq_right hzc,← hr] at hh
  intro x y z a b c r hz hc hy hzc hx _ hr
  have hh := M.dim_sub x y z a y z x b c hz (by linarith) hc
    hx le_rfl le_rfl le_rfl hy hzc
  rwa [max_eq_left hx,max_eq_right hy,max_eq_right hzc,← hr] at hh

def Regular (s : ℝ) : Prop :=
  ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x+y ≤ 1 → ∀ᶠ i in (M.L.U : Filter ι),
    ∀ Q ⊆ M.P i, ∀ a b c : ℝ,
    (M.F i).inside Q a b c (M.L.width x i) (M.L.width y i) →
    (Q.card : ℝ) ≤ M.K i * (M.L.width (x+y) i ^ s * (M.P i).card)

lemma lower {s : ℝ} (hr : M.Regular s) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y ≤ 1) :
    s*(x+y) ≤ diagRank M.dim x y := by
  have hh := (M.rate x y (x+y)).le (M.cheap.mul (((M.L.rate_width (x+y)).pow s).mul M.pop)) (by
    filter_upwards [M.inhabited,hr x y hx hy hs] with i hn hi
    let f := M.L.grid M.F x y (x+y) i
    obtain ⟨p,hp,hmax⟩ := (M.P i).exists_max_image (load f (M.P i)) hn
    let Q := (M.P i).filter fun q => f q = f p
    have hq : M.mass x y (x+y) i ≤ Q.card := Nat.cast_le.mpr (Finset.sup_le hmax)
    refine hq.trans (hi Q (Finset.filter_subset _ _) _ _ _ (key_inside (M.L.width_pos x i) (M.L.width_pos y i) (f p).1.1 (f p).1.2 (f p).2 ?_))
    intro q hq
    have he := (Finset.mem_filter.mp hq).2
    unfold f Scale.grid at he
    rw [M.L.width_add] at he
    unfold f Scale.grid
    rw [M.L.width_add]
    exact he)
  unfold diagRank
  linarith

theorem gain {s ε : ℝ} (hr : M.Regular s) (hs : 3/2 < s) (hs' : s ≤ 2)
    (hε : 0 < ε) (hε' : ε ≤ 1) : RankGain M.dim ε :=
  rank_gain M.rules M.dim_zero hs hs' hε hε' (M.lower hr)

end Model

/- The cost of a fixed family of partitions grows subexponentially -/

lemma log_size {δ : ℝ} {P : Finset ℝ²} {F : Flags}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hb : F.bounded P) (hs : F.separated P δ)
    (hn : P.Nonempty) : Real.log P.card ≤ Real.log 25 + 2*(-Real.log δ) := by
  have hh : (P.card : ℝ)*δ^2 ≤ 25 := (packing_sq hδ hb hs).trans (by nlinarith)
  have hp : 0 < (P.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hn
  have hl := Real.log_le_log (by positivity) hh
  rw [Real.log_mul hp.ne' (by positivity),Real.log_pow] at hl
  norm_num at hl
  linarith

lemma log_cost (m : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ n : ℕ, 0 < n → Real.log n ≤ Real.log 25 + 2*R →
      Real.log (4 * (loss m n : ℝ)) / R ≤ ε := by
  let A := 3/Real.log 2+1
  let B := 4*((m:ℝ)+1)*A^m
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  have hh : Tendsto (fun R : ℝ => Real.log R/R) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hv : Tendsto (fun R : ℝ => Real.log B/R + m*(Real.log R/R)) atTop (𝓝 0) := by
    have hconst : Tendsto (fun R : ℝ => Real.log B/R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using hconst.add (hh.const_mul (m:ℝ))
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (Real.log 25),
    hv.eventually (gt_mem_nhds he)] with R hR hR' hlim
  intro n hn hlog
  have hR₀ : 0 < R := by linarith
  have hp : (2:ℝ)^Nat.log 2 n ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  have hj := Real.log_le_log (by positivity) hp
  rw [Real.log_pow] at hj
  have h₁ : (Nat.log 2 n:ℝ)+1 ≤ A*R := by
    unfold A
    rw [add_mul,one_mul,div_mul_eq_mul_div,← sub_le_iff_le_add,le_div_iff₀ h₂]
    linarith [mul_le_mul_of_nonneg_right hR h₂.le]
  have hpow : 4 * (loss m n : ℝ) ≤ B*R^m := by
    unfold loss B
    push_cast
    rw [mul_assoc (4*((m:ℝ)+1)),← mul_pow,← mul_assoc]
    gcongr
  have hpos : 0 < 4 * (loss m n : ℝ) := by unfold loss; positivity
  refine (div_le_div_of_nonneg_right (Real.log_le_log hpos hpow) hR₀.le).trans ?_
  rw [Real.log_mul hB.ne' (by positivity),Real.log_pow,add_div,mul_div_assoc]
  exact hlim.le

/- Extracting uniform samples from a failure of the packing estimate -/

def Failure (s : ℝ) : Prop :=
  ∀ B : ℝ, 0 < B → ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∃ (F : Flags) (P : Finset ℝ²),
    F.bounded P ∧ F.separated P δ ∧ F.regular P δ s ∧ B < (P.card : ℝ)*δ^s

abbrev Stages := ℕ × Finset (ℝ × ℝ × ℝ)

structure Sample (s : ℝ) (i : Stages) where
  δ : ℝ
  F : Flags
  P : Finset ℝ²
  K : ℕ
  hp : 0 < δ
  hu : δ ≤ 1
  hn : P.Nonempty
  large : (i.1:ℝ) ≤ -Real.log δ
  hk : 0 < K
  cheap : Real.log K / (-Real.log δ) ≤ 1/((i.1:ℝ)+1)
  mass : 1 ≤ (K:ℝ)*(P.card*δ^s)
  bounded : F.bounded P
  separated : F.separated P δ
  reg : ∀ Q ⊆ P, ∀ a b c u w : ℝ, 0 < u → u ≤ 1 → 0 < w → w ≤ 1 → δ ≤ u*w →
    F.inside Q a b c u w → (Q.card:ℝ) ≤ K*((u*w)^s * P.card)
  flat : ∀ j ∈ i.2, ∀ p ∈ P,
    let f := F.key (δ^j.1) (δ^j.2.1) (δ^j.2.2)
    peak f P ≤ K * load f P p

lemma sample_exists {s : ℝ} (hs : 3/2 < s) (h : Failure s) (i : Stages) :
    Nonempty (Sample s i) := by
  classical
  let m := Fintype.card i.2
  obtain ⟨R,hR⟩ := eventually_atTop.1 (log_cost m (by positivity : 0 < 1/((i.1:ℝ)+1)))
  let T := max R (i.1:ℝ)
  have ht : 0 ≤ T := le_trans (by positivity) (le_max_right _ _)
  have h₀ : 1 ≤ 25*Real.exp (2*T) := by
    linarith [Real.one_le_exp_iff.mpr (show 0 ≤ 2*T by positivity)]
  obtain ⟨δ,hp,hu,F,P,hb,hsep,hreg,hm⟩ := h _ (zero_lt_one.trans_le h₀)
  have hpw := Real.rpow_le_one hp.le hu (by linarith : 0 ≤ s)
  have hsize := hm.trans_le (mul_le_of_le_one_right (by positivity) hpw)
  have hn : P.Nonempty := Finset.card_pos.mp (by exact_mod_cast zero_lt_one.trans (h₀.trans_lt hsize))
  have hlog := log_size hp hu hb hsep hn
  have hl := Real.log_lt_log (by positivity) hsize
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_exp] at hl
  have hT : T ≤ -Real.log δ := by linarith
  let f (j : i.2) := F.key (δ^j.val.1) (δ^j.val.2.1) (δ^j.val.2.2)
  obtain ⟨Y,hy,hy',hf⟩ := uniform_subset f P
  let K := 4*loss m P.card
  have hk : 0 < K := by unfold K loss; positivity
  have hy₀ : Y.Nonempty := by
    apply Finset.card_pos.mp
    have hne := (Finset.card_pos.mpr hn).trans_le hy'
    exact Nat.pos_of_mul_pos_left hne
  have hmass : 4*(P.card : ℝ) ≤ K*(Y.card:ℝ) := by
    have hh : (P.card:ℝ) ≤ loss m P.card * (Y.card:ℝ) := by exact_mod_cast hy'
    unfold K
    push_cast
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hh (by norm_num)
  refine ⟨⟨δ,F,Y,K,hp,hu,hy₀,(le_max_right _ _).trans hT,hk,?_,?_,
    fun p hp' => hb p (hy hp'),fun p hp' q hq => hsep p (hy hp') q (hy hq),?_,?_⟩⟩
  · unfold K
    push_cast
    exact hR _ ((le_max_left _ _).trans hT) _ (Finset.card_pos.mpr hn) hlog
  · rw [← mul_assoc]
    exact (h₀.trans hm.le).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · intro Q hQ a b c u w u₀ u₁ w₀ w₁ hδ hi
    refine (hreg Q (hQ.trans hy) a b c u w u₀ u₁ w₀ w₁ hδ hi).trans ?_
    linarith [mul_le_mul_of_nonneg_left hmass (Real.rpow_pos_of_pos (mul_pos u₀ w₀) s).le]
  intro j hj p hp'
  let k : i.2 := ⟨j,hj⟩
  change peak (f k) Y ≤ K * load (f k) Y p
  apply Finset.sup_le
  intro q hq
  have hq' : load (f k) Y q ≤ load (f k) P q :=
    Finset.card_le_card (Finset.filter_subset_filter _ hy)
  exact (hq'.trans (hf k q hq p hp')).trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right (loss m P.card) (by decide : 2 ≤ 4)))

/- An ultrafilter model of increasingly large samples -/

theorem extract_model {s : ℝ} (hs : 3/2 < s) (h : Failure s) :
    ∃ M : Model Stages, s ≤ M.N ∧ M.Regular s := by
  classical
  let S (i : Stages) := Classical.choice (sample_exists hs h i)
  let U : Ultrafilter Stages := Ultrafilter.of atTop
  have hU : (U : Filter Stages) ≤ atTop := Ultrafilter.of_le _
  have ht : Tendsto (fun i : Stages => (i.1:ℝ)) (U : Filter Stages) atTop := by
    apply tendsto_natCast_atTop_atTop.comp
      (show Tendsto (fun i : Stages => i.1) (U : Filter Stages) atTop from ?_)
    exact tendsto_atTop.2 fun n => hU (eventually_atTop.2
      ⟨(n,∅),fun _ hi => hi.1⟩)
  let L : Scale Stages := ⟨U,fun i => -Real.log (S i).δ,
    tendsto_atTop_mono (fun i => (S i).large) ht⟩
  have hw (x : ℝ) (i : Stages) : L.width x i = (S i).δ ^ x := by
    simp only [Scale.width,L,neg_neg,Real.rpow_def_of_pos (S i).hp]
  have hw₁ (i : Stages) : L.width 1 i = (S i).δ := by rw [hw,Real.rpow_one]
  have hk : L.Rate (fun i => (S i).K) 0 := by
    have hlim : Tendsto (fun i : Stages => 1/((i.1:ℝ)+1)) (L.U : Filter Stages) (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) ht)
    refine ⟨Eventually.of_forall fun i => Nat.cast_pos.mpr (S i).hk,?_⟩
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim _ _
    · filter_upwards [L.pos] with i hi
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt (S i).hk)) hi.le
    exact Eventually.of_forall fun i => (S i).cheap
  have hP : ∃ N, L.Rate (fun i => (S i).P.card) N := by
    apply (L.rate_const zero_lt_one).bounded (L.rate_width (-3))
    filter_upwards [L.large.eventually (eventually_ge_atTop (Real.log 25))] with i hi
    have hpos := Finset.card_pos.mpr (S i).hn
    refine ⟨by exact_mod_cast Nat.succ_le_of_lt hpos,?_⟩
    have hl := log_size (S i).hp (S i).hu (S i).bounded (S i).separated (S i).hn
    rw [Scale.width,← Real.log_le_iff_le_exp (Nat.cast_pos.mpr hpos)]
    change Real.log 25 ≤ -Real.log (S i).δ at hi
    dsimp only [L]
    linarith
  obtain ⟨N,hN⟩ := hP
  have hm := (L.rate_const zero_lt_one).le (hk.mul (hN.mul ((L.rate_width 1).pow s))) (by
    filter_upwards with i
    rw [hw₁]
    exact (S i).mass)
  have hf : ∀ x y z, ∀ᶠ i in (L.U : Filter Stages), ∀ p ∈ (S i).P,
      peak (L.grid (fun j => (S j).F) x y z i) (S i).P ≤
        (S i).K * load (L.grid (fun j => (S j).F) x y z i) (S i).P p := by
    intro x y z
    apply hU
    filter_upwards [eventually_ge_atTop ((0,{(x,y,z)}) : Stages)] with i hi
    simp only [Scale.grid,hw]
    exact (S i).flat (x,y,z) (hi.2 (Finset.mem_singleton_self _))
  have hsep : ∀ᶠ i in (L.U : Filter Stages), (S i).F.separated (S i).P (L.width 1 i) := by
    filter_upwards with i
    rw [hw₁]
    exact (S i).separated
  let M : Model Stages := ⟨L,fun i => (S i).F,fun i => (S i).P,fun i => (S i).K,N,hN,hk,
    hf,Eventually.of_forall fun i => (S i).bounded,hsep⟩
  refine ⟨M,show s ≤ N by linarith,?_⟩
  intro x y hx hy hxy
  filter_upwards [L.pos] with i hi
  intro Q hQ a b c hin
  dsimp only [M] at hin hQ ⊢
  rw [L.width_add]
  have hle (z : ℝ) (hz : 0 ≤ z) : L.width z i ≤ 1 := by
    simpa [Scale.width] using L.width_anti hz hi
  have hδ := L.width_anti hxy hi
  rw [hw₁,L.width_add] at hδ
  exact (S i).reg Q hQ a b c _ _ (L.width_pos _ i) (hle x hx)
    (L.width_pos _ i) (hle y hy) hδ hin

/- Coordinates inside an enlarged cell -/

noncomputable def Flags.around (F : Flags) (p : ℝ²) (u w : ℝ) :=
  F.zoom (F.x p) (F.y p) (F.m p) (16*u) (16*w)

noncomputable def Flags.localSet (F : Flags) (P : Finset ℝ²) :=
  P.filter fun p => |F.x p| ≤ 1 ∧ |F.y p| ≤ 1 ∧ |F.m p| ≤ 1

lemma Flags.local_bounded (F : Flags) (P : Finset ℝ²) : F.bounded (F.localSet P) :=
  fun _ hp => (Finset.mem_filter.mp hp).2

section

variable {F : Flags} {p z q : ℝ²} {u w : ℝ} (hu : 0 < u) (hw : 0 < w)

include hu hw

lemma around_near {a b c : ℝ} :
    (F.around p u w).near a b c z q ↔ F.near (a*(16*u)) (b*(16*w)) (c*(16*u*(16*w))) z q := by
  have hu' : 0 < 16*u := by positivity
  have hw' : 0 < 16*w := by positivity
  unfold Flags.near Flags.around
  rw [Flags.zoom_gap _ _ _ _ _ _ hu' hw']
  simp only [Flags.zoom,← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hu',
    abs_of_pos hw',abs_of_pos (mul_pos hu' hw'),div_le_iff₀ hu',div_le_iff₀ hw',
    div_le_iff₀ (mul_pos hu' hw')]

lemma around_core {P : Finset ℝ²} (hq : q ∈ P) (h : F.near u w (2*(u*w)) p z)
    (h' : F.near u w (2*(u*w)) z q) :
    q ∈ (F.around p u w).localSet P := by
  obtain ⟨hx,hm,hy⟩ := near_chain h h'
  have hv := mul_pos hu hw
  refine Finset.mem_filter.mpr ⟨hq,?_⟩
  simp only [Flags.around,Flags.zoom,abs_div,abs_of_pos (by positivity : 0 < 16*u),
    abs_of_pos (by positivity : 0 < 16*w),abs_of_pos (by positivity : 0 < 16*u*(16*w)),
    div_le_iff₀ (by positivity : 0 < 16*u),div_le_iff₀ (by positivity : 0 < 16*w),
    div_le_iff₀ (by positivity : 0 < 16*u*(16*w))]
  unfold Flags.gap at hy
  exact ⟨by linarith,by linarith,by linarith⟩

lemma core_xy (h : F.near u w (2*(u*w)) p z) :
    |(F.around p u w).x z| ≤ 1/16 ∧ |(F.around p u w).m z| ≤ 1/16 := by
  simp only [Flags.around,Flags.zoom,abs_div,abs_of_pos (by positivity : 0 < 16*u),
    abs_of_pos (by positivity : 0 < 16*w),div_le_iff₀ (by positivity : 0 < 16*u),
    div_le_iff₀ (by positivity : 0 < 16*w)]
  exact ⟨by linarith [h.1],by linarith [h.2.1]⟩

lemma close_point {r R : ℝ} {P : Finset ℝ²} (hr : 0 < r) (hr₁ : r ≤ 1) (hr' : r ≤ R)
    (hq : q ∈ P) (h : F.near u w (2*(u*w)) p z)
    (he : F.key (u*r) w (u*w*r) z = F.key (u*r) w (u*w*r) q) :
    q ∈ (F.around p u w).points ((F.around p u w).localSet P) (R/16) z := by
  have hn := key_near (by positivity) hw (by positivity) (by linarith) he
  have hu' := mul_le_of_le_one_right hu.le hr₁
  have hw' := mul_le_of_le_one_right (mul_pos hu hw).le hr₁
  have hq' := around_core hu hw hq h (near_weaken hn hu' le_rfl (by linarith))
  let G := F.around p u w
  have ht : G.near (r/16) (1/16) (r/128) z q :=
    (around_near hu hw).mpr (near_weaken hn (by linarith) (by linarith) (by linarith))
  have hm := (core_xy hu hw h).2
  have he' : G.y q-G.y z = G.gap z q + G.m z*(G.x q-G.x z) := by unfold Flags.gap; ring
  refine Finset.mem_filter.mpr ⟨hq',ht.1.trans (by linarith),?_⟩
  change |G.y q-G.y z| ≤ _
  rw [he']
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  exact (add_le_add ht.2.2 (mul_le_mul hm ht.1 (abs_nonneg _) (by norm_num))).trans
    (by linarith)

lemma close_line {r R : ℝ} {P : Finset ℝ²} (hr : 0 < r) (hr₁ : r ≤ 1) (hr' : r ≤ R)
    (hq : q ∈ P) (h : F.near u w (2*(u*w)) p z)
    (he : F.key u (w*r) (u*w*r) z = F.key u (w*r) (u*w*r) q) :
    q ∈ (F.around p u w).lines ((F.around p u w).localSet P) (R/16) z := by
  have hn := key_near hu (by positivity) (by positivity) (by linarith) he
  have hw' := mul_le_of_le_one_right hw.le hr₁
  have hv' := mul_le_of_le_one_right (mul_pos hu hw).le hr₁
  have hq' := around_core hu hw hq h (near_weaken hn le_rfl hw' (by linarith))
  let G := F.around p u w
  have ht : G.near (1/16) (r/16) (r/128) z q :=
    (around_near hu hw).mpr (near_weaken hn (by linarith) (by linarith) (by linarith))
  have hx : |G.x q| ≤ 1/8 := by
    have hh : |G.x z| ≤ 1/16 := (core_xy hu hw h).1
    linarith [abs_sub_abs_le_abs_sub (G.x q) (G.x z),ht.1]
  have he' : G.intercept q-G.intercept z =
      G.gap z q - (G.m q-G.m z)*G.x q := by unfold Flags.gap Flags.intercept; ring
  refine Finset.mem_filter.mpr ⟨hq',ht.2.1.trans (by linarith),?_⟩
  change |G.intercept q-G.intercept z| ≤ _
  rw [he']
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  exact (add_le_add ht.2.2 (mul_le_mul ht.2.1 hx (abs_nonneg _) (by positivity))).trans
    (by linarith)

end

/- Point, line and joint cell upper bounds after enlargement -/

def coverCost : ℕ := 100000000000

lemma enlarged_cover {F : Flags} {P S : Finset ℝ²} {p : ℝ²} {u w a b c : ℝ}
    (hu : 0 < u) (hw : 0 < w) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a*b ≤ c) (hs : S ⊆ P)
    (h : ∀ z ∈ S, ∀ q ∈ S, (F.around p u w).near (64*a) (64*b) (128*c) z q) :
    S.card ≤ coverCost * peak (F.key (u*a) (w*b) (u*w*c)) P := by
  have hv : u*a*(w*b) ≤ u*w*c := by
    rw [mul_mul_mul_comm]
    exact mul_le_mul_of_nonneg_left hab (by positivity)
  have h' : ∀ z ∈ S, ∀ q ∈ S, F.near (1024*(u*a)) (1024*(w*b)) (32768*(u*w*c)) z q := by
    intro z hz q hq
    exact near_weaken ((around_near hu hw).mp (h z hz q hq))
      (by linarith) (by linarith) (by linarith)
  have h₁ := box_content (by positivity) (by positivity) (by positivity) hv
    (by positivity) (by positivity) (by positivity) hs h'
  rw [mul_div_cancel_right₀ _ (by positivity : u*w*c ≠ 0),
    mul_div_cancel_right₀ _ (by positivity : w*b ≠ 0),
    mul_div_cancel_right₀ _ (by positivity : u*a ≠ 0),mul_comm] at h₁
  have h₂ : ((32768:ℝ)+3)*((1024+2)*(1024+2)) ≤ coverCost := by norm_num [coverCost]
  exact_mod_cast h₁.trans (mul_le_mul_of_nonneg_right h₂ (by positivity))

lemma bounded_near {G : Flags} {Q : Finset ℝ²} (hb : G.bounded Q) {z q : ℝ²}
    (hz : z ∈ Q) (hq : q ∈ Q) : G.near 2 2 4 z q := by
  obtain ⟨hx,hy,hm⟩ := hb z hz
  obtain ⟨hx',hy',hm'⟩ := hb q hq
  have h₁ : |G.x q-G.x z| ≤ 2 := by linarith [(abs_sub _ _).trans (add_le_add hx' hx)]
  have h₂ : |G.m q-G.m z| ≤ 2 := by linarith [(abs_sub _ _).trans (add_le_add hm' hm)]
  have h₃ : |G.y q-G.y z| ≤ 2 := by linarith [(abs_sub _ _).trans (add_le_add hy' hy)]
  refine ⟨h₁,h₂,(abs_sub _ _).trans ?_⟩
  rw [abs_mul]
  exact (add_le_add h₃ (mul_le_of_le_one_left (abs_nonneg _) hm |>.trans h₁)).trans (by norm_num)

section

variable {F : Flags} {P : Finset ℝ²} {p : ℝ²} {u w : ℝ} (hu : 0 < u) (hw : 0 < w)
include hu hw

lemma local_card :
    ((F.around p u w).localSet P).card ≤ coverCost * peak (F.key u w (u*w)) P := by
  simpa only [mul_one] using enlarged_cover (P := P) (p := p) (F := F) hu hw
    zero_lt_one zero_lt_one zero_lt_one (by norm_num)
    (show (F.around p u w).localSet P ⊆ P from Finset.filter_subset _ _)
    (fun _ hz _ hq => near_weaken (bounded_near (Flags.local_bounded _ _) hz hq)
      (by norm_num) (by norm_num) (by norm_num))

lemma joint_card {R r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hR : R ≤ 2*r) (l : ℝ²) :
    let G := F.around p u w
    (G.joint (G.localSet P) (R/8) l).card ≤
      coverCost * peak (F.key (u*r) (w*r) (u*w*r)) P := by
  let G := F.around p u w
  apply enlarged_cover (p := p) hu hw hr hr hr (mul_le_of_le_one_right hr.le hr₁)
    ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  intro z hz q hq
  obtain ⟨hz',hx,hy,hm⟩ := Finset.mem_filter.mp hz
  obtain ⟨_,hx',hy',hm'⟩ := Finset.mem_filter.mp hq
  rw [abs_le] at hx hy hm hx' hy' hm'
  have h₁ : |G.x q-G.x z| ≤ 64*r := by rw [abs_le]; constructor <;> linarith
  have h₂ : |G.m q-G.m z| ≤ 64*r := by rw [abs_le]; constructor <;> linarith
  have h₃ : |G.y q-G.y z| ≤ 64*r := by rw [abs_le]; constructor <;> linarith
  have h₄ := (G.local_bounded P z hz').2.2
  refine ⟨h₁,h₂,(abs_sub _ _).trans ?_⟩
  rw [abs_mul]
  exact (add_le_add h₃ (mul_le_of_le_one_left (abs_nonneg _) h₄ |>.trans h₁)).trans (by linarith)

lemma points_card {a r : ℝ} (hr : 0 < r) (ha : a ≤ r) (l : ℝ²) :
    let G := F.around p u w
    (G.points (G.localSet P) (32*a) l).card ≤
      coverCost * peak (F.key (u*r) w (u*w*r)) P := by
  let G := F.around p u w
  have hh := enlarged_cover (F := F) (P := P) (p := p) (S := G.points (G.localSet P) (32*a) l)
    hu hw hr zero_lt_one hr (by simp) ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  simp only [mul_one] at hh
  apply hh
  intro z hz q hq
  obtain ⟨hz',hx,hy⟩ := Finset.mem_filter.mp hz
  obtain ⟨hq',hx',hy'⟩ := Finset.mem_filter.mp hq
  rw [abs_le] at hx hy hx' hy'
  have h₁ : |G.x q-G.x z| ≤ 64*r := by rw [abs_le]; constructor <;> linarith
  have h₂ := (bounded_near (G.local_bounded P) hz' hq').2.1
  have h₃ : |G.y q-G.y z| ≤ 64*r := by rw [abs_le]; constructor <;> linarith
  have h₄ := (G.local_bounded P z hz').2.2
  refine ⟨h₁,h₂.trans (by norm_num),(abs_sub _ _).trans ?_⟩
  rw [abs_mul]
  exact (add_le_add h₃ (mul_le_of_le_one_left (abs_nonneg _) h₄ |>.trans h₁)).trans (by linarith)

lemma lines_card {a r : ℝ} (hr : 0 < r) (ha : a ≤ r) (l : ℝ²) :
    let G := F.around p u w
    (G.lines (G.localSet P) (32*a) l).card ≤
      coverCost * peak (F.key u (w*r) (u*w*r)) P := by
  let G := F.around p u w
  have hh := enlarged_cover (F := F) (P := P) (p := p) (S := G.lines (G.localSet P) (32*a) l)
    hu hw zero_lt_one hr hr (by simp) ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  simp only [mul_one] at hh
  apply hh
  intro z hz q hq
  obtain ⟨hz',hm,hi⟩ := Finset.mem_filter.mp hz
  obtain ⟨hq',hm',hi'⟩ := Finset.mem_filter.mp hq
  rw [abs_le] at hm hi hm' hi'
  have h₁ := (bounded_near (G.local_bounded P) hz' hq').1
  have h₂ : |G.m q-G.m z| ≤ 64*r := by rw [abs_le]; constructor <;> linarith
  have h₃ : |G.intercept q-G.intercept z| ≤ 64*r := by rw [abs_le]; constructor <;> linarith
  have h₄ := (G.local_bounded P q hq').1
  have he : G.gap z q = G.intercept q-G.intercept z+(G.m q-G.m z)*G.x q := by
    unfold Flags.gap Flags.intercept
    ring
  refine ⟨h₁.trans (by norm_num),h₂,?_⟩
  change |G.gap z q| ≤ _
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  exact (add_le_add h₃ (mul_le_of_le_one_right (abs_nonneg _) h₄ |>.trans h₂)).trans (by linarith)

end

/- Lower bounds from a core cell inside an enlarged cell -/

lemma maximal_apart (F : Flags) (P : Finset ℝ²) (r : ℝ) (hr : 0 ≤ r) :
    ∃ Z ⊆ P, (Z : Set ℝ²).Pairwise (apart F r) ∧
      P ⊆ Z.biUnion (F.joint P (2*r)) := by
  classical
  let U := P.powerset.filter fun Z : Finset ℝ² => (Z : Set ℝ²).Pairwise (apart F r)
  have hU : (∅ : Finset ℝ²) ∈ U := by simp [U]
  obtain ⟨Z, hZ, hmax⟩ := U.exists_max_image Finset.card ⟨∅,hU⟩
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hZ
  have hs := Finset.mem_powerset.mp h₁
  refine ⟨Z, hs, h₂, ?_⟩
  intro p hp
  by_contra h
  have hfar (q) (hq : q ∈ Z) : apart F r p q := by
    by_contra hno
    unfold apart at hno
    push Not at hno
    exact h (Finset.mem_biUnion.mpr ⟨q,hq,Finset.mem_filter.mpr ⟨hp,hno⟩⟩)
  have hnot : p ∉ Z := by
    intro hz
    have h' := hfar p hz
    simp [apart] at h'
    linarith
  have hnew : insert p Z ∈ U := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hp hs), ?_⟩
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with hpa | haZ <;> rcases Finset.mem_insert.mp hb with hpb | hbZ
    · exact (hab (hpa.trans hpb.symm)).elim
    · rw [hpa]; exact hfar _ hbZ
    · rw [hpb]
      unfold apart
      rw [abs_sub_comm, abs_sub_comm (F.y a), abs_sub_comm (F.m a)]
      exact hfar _ haZ
    · exact h₂ haZ hbZ hab
  have := hmax _ hnew
  rw [Finset.card_insert_of_notMem hnot] at this
  omega

lemma block_lower {G : Flags} {T Q : Finset ℝ²} {R : ℝ} (hR : 0 < R)
    (hT : T ⊆ Q) {A B D K : ℕ}
    (ha : ∀ p ∈ T, A ≤ K * (G.points Q (R/16) p).card)
    (hb : ∀ p ∈ T, B ≤ K * (G.lines Q (R/16) p).card)
    (hd : ∀ p ∈ T, (G.joint Q (R/8) p).card ≤ D) :
    ∃ Z ⊆ Q, (Z : Set ℝ²).PairwiseDisjoint (G.block Q (R/16)) ∧
      T.card * (A * B) ≤ D * (K^2 * G.start Q Z R) := by
  obtain ⟨Z,hz,hdis,hcov⟩ := maximal_apart G T (R/16) (by positivity)
  refine ⟨Z,hz.trans hT,disjoint_blocks (fun _ hp _ hq hne => hdis hp hq hne),?_⟩
  rw [show 2*(R/16)=R/8 by ring] at hcov
  have h₁ : T.card ≤ Z.card * D := by
    refine (Finset.card_le_card hcov).trans (Finset.card_biUnion_le.trans ?_)
    rw [← smul_eq_mul,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro z h
    exact (Finset.card_le_card (Finset.filter_subset_filter _ hT)).trans (hd z (hz h))
  have h₂ : Z.card * (A * B) ≤ K^2 * G.start Q Z R := by
    unfold Flags.start
    rw [← smul_eq_mul,← Finset.sum_const,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro z h
    exact (Nat.mul_le_mul (ha z (hz h)) (hb z (hz h))).trans_eq (by ring)
  refine (Nat.mul_le_mul_right _ h₁).trans ?_
  rw [mul_comm Z.card D,mul_assoc]
  exact Nat.mul_le_mul_left _ h₂

def FlatAt (P : Finset ℝ²) (f : ℝ² → (ℤ × ℤ) × ℤ) (K : ℕ) : Prop :=
  ∀ p ∈ P, peak f P ≤ K * load f P p

lemma core_mass {P : Finset ℝ²} {F : Flags} {u w r R : ℝ} {K : ℕ}
    (hn : P.Nonempty) (hu : 0 < u) (hw : 0 < w) (hr : 0 < r) (hr₁ : r ≤ 1)
    (hr' : r ≤ R) (hr₂ : R ≤ 2*r)
    (ha : FlatAt P (F.key (u*r) w (u*w*r)) K)
    (hb : FlatAt P (F.key u (w*r) (u*w*r)) K) :
    ∃ p : ℝ², let G := F.around p u w
              let Q := G.localSet P
              Q.Nonempty ∧ ∃ Z ⊆ Q, (Z : Set ℝ²).PairwiseDisjoint (G.block Q (R/16)) ∧
                Q.card * (peak (F.key (u*r) w (u*w*r)) P * peak (F.key u (w*r) (u*w*r)) P) ≤
                  coverCost * (coverCost * peak (F.key (u*r) (w*r) (u*w*r)) P *
                    (K^2 * G.start Q Z R)) := by
  let f := F.key u w (u*w)
  obtain ⟨p,hp,hmax⟩ := P.exists_max_image (load f P) hn
  let T := P.filter fun z => f z = f p
  let G := F.around p u w
  let Q := G.localSet P
  have hT : T ⊆ P := Finset.filter_subset _ _
  have ht (z) (hz : z ∈ T) : F.near u w (2*(u*w)) p z :=
    key_near hu hw (by positivity) le_rfl (Finset.mem_filter.mp hz).2.symm
  have hsub : T ⊆ Q := fun z hz => around_core hu hw (hT hz) (ht z hz)
    (key_near hu hw (by positivity) le_rfl rfl)
  have hq : Q.card ≤ coverCost*T.card :=
    (local_card hu hw).trans (Nat.mul_le_mul_left _ (Finset.sup_le hmax))
  have haa (z) (hz : z ∈ T) :
      peak (F.key (u*r) w (u*w*r)) P ≤ K*(G.points Q (R/16) z).card := by
    refine (ha z (hT hz)).trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
    intro q hq
    obtain ⟨hq',hh⟩ := Finset.mem_filter.mp hq
    exact close_point hu hw hr hr₁ hr' hq' (ht z hz) hh.symm
  have hbb (z) (hz : z ∈ T) :
      peak (F.key u (w*r) (u*w*r)) P ≤ K*(G.lines Q (R/16) z).card := by
    refine (hb z (hT hz)).trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
    intro q hq
    obtain ⟨hq',hh⟩ := Finset.mem_filter.mp hq
    exact close_line hu hw hr hr₁ hr' hq' (ht z hz) hh.symm
  obtain ⟨Z,hz,hd,hb'⟩ := block_lower (hr.trans_le hr') hsub haa hbb
    (fun z _ => joint_card hu hw hr hr₁ hr₂ z)
  refine ⟨p,⟨p,hsub (Finset.mem_filter.mpr ⟨hp,rfl⟩)⟩,Z,hz,hd,?_⟩
  exact (Nat.mul_le_mul_right _ hq).trans ((mul_assoc _ _ _).le.trans
    (Nat.mul_le_mul_left _ hb'))

/- Bounding the full error sum by one dyadic scale -/

def Controls (C : ℝ) : Prop :=
  ∀ (G : Flags) (Q : Finset ℝ²) (d : ℝ), 0 < d → G.bounded Q → G.separated Q d →
    ¬ G.effective Q d C

lemma controls_exist : ∃ C, 0 < C ∧ Controls C := by
  obtain ⟨C,hC,h⟩ := high_low
  refine ⟨C,hC,?_⟩
  intro G Q d hd hb hsep he
  obtain ⟨B,hB⟩ := h G Q hb
  exact effective_hit hd hb he B hB hsep

noncomputable def occupancy (F : Flags) (P : Finset ℝ²) (u w v : ℝ) : ℝ :=
  peak (F.key u w v) P

lemma occupancy_pos {P : Finset ℝ²} (hn : P.Nonempty) (F : Flags) (u w v : ℝ) :
    0 < occupancy F P u w v := Nat.cast_pos.mpr (peak_pos _ hn)

noncomputable def energyTerm (A B q : ℝ) :=
  Real.sqrt ((coverCost*A)*(coverCost*B)/q^3)

lemma cost_bound {F : Flags} {P : Finset ℝ²} {p : ℝ²} {u w q b : ℝ}
    (hu : 0 < u) (hw : 0 < w) (hq : 0 < q) (hb : q ≤ b) :
    let G := F.around p u w
    let Q := G.localSet P
    G.cost Q q ≤ Q.card * energyTerm (occupancy F P (u*b) w (u*w*b))
      (occupancy F P u (w*b) (u*w*b)) q := by
  let G := F.around p u w
  let Q := G.localSet P
  have h₁ : (Q.sup fun z => (G.points Q (32*q) z).card : ℕ) ≤
      coverCost * peak (F.key (u*b) w (u*w*b)) P :=
    Finset.sup_le fun z _ => points_card hu hw (hq.trans_le hb) hb z
  have h₂ : (Q.sup fun z => (G.lines Q (32*q) z).card : ℕ) ≤
      coverCost * peak (F.key u (w*b) (u*w*b)) P :=
    Finset.sup_le fun z _ => lines_card hu hw (hq.trans_le hb) hb z
  dsimp only [Flags.cost,energyTerm,occupancy]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.sqrt_le_sqrt
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.mul_le_mul h₁ h₂

lemma dyadic_ceiling {r d : ℝ} (hd : 0 < d) (hr : d ≤ r) (hr' : 2*r ≤ 1) :
    ∃ k : ℕ, 0 < k ∧ r ≤ 2^k*d ∧ 2^k*d ≤ 2*r ∧ (k:ℝ) ≤ -Real.log d / Real.log 2 := by
  obtain ⟨n,h₁,h₂⟩ := exists_nat_pow_near ((one_le_div hd).mpr hr) (by norm_num : (1:ℝ)<2)
  have h₃ := (le_div_iff₀ hd).mp h₁
  have h₄ := (div_lt_iff₀ hd).mp h₂
  have h₅ : (2:ℝ)^(n+1)*d ≤ 2*r := by rw [pow_succ',mul_assoc]; linarith
  refine ⟨n+1,Nat.succ_pos _,h₄.le,h₅,?_⟩
  have h₆ := Real.log_le_log (by positivity) (h₅.trans hr')
  rw [Real.log_mul (by positivity) hd.ne',Real.log_pow,Real.log_one] at h₆
  rw [le_div_iff₀ (Real.log_pos (by norm_num))]
  linarith

lemma max_cost {G : Flags} {Q Z : Finset ℝ²} {d C : ℝ} {k : ℕ}
    (hc : Controls C) (hC : 0 < C) (hd : 0 < d) (hk : 0 < k)
    (hb : G.bounded Q) (hs : G.separated Q d) (hz : Z ⊆ Q) (hr : 2^k*d ≤ 1)
    (hdis : (Z : Set ℝ²).PairwiseDisjoint (G.block Q (2^k*d/16))) :
    ∃ q : ℝ, d ≤ q ∧ q ≤ 2^k*d ∧
      (G.start Q Z (2^k*d) : ℝ) ≤
        ((Q.card:ℝ)/d + C*(k * G.cost Q q))*(2^k*d) := by
  obtain ⟨j,hj,hmax⟩ := (Finset.range k).exists_max_image (fun i => G.cost Q (2^i*d))
    ⟨0,Finset.mem_range.mpr hk⟩
  refine ⟨2^j*d,le_mul_of_one_le_left hd.le (one_le_pow₀ (by norm_num)),
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
      (Finset.mem_range.mp hj).le) hd.le,?_⟩
  have ht : (∑ i ∈ Finset.range k, G.cost Q (2^i*d)) ≤ k * G.cost Q (2^j*d) := by
    simpa only [Finset.card_range,nsmul_eq_mul] using
      (Finset.sum_le_card_nsmul (Finset.range k) (fun i => G.cost Q (2^i*d)) _ hmax)
  rw [← div_le_iff₀ (by positivity)]
  refine le_trans (b := (Q.card:ℝ)/d + C * ∑ i ∈ Finset.range k, G.cost Q (2^i*d)) ?_
    (add_le_add_right (mul_le_mul_of_nonneg_left ht hC.le) _)
  exact le_of_not_gt fun h => hc G Q d hd hb hs ⟨k,Z,hz,hr,hdis,h⟩

/- A necessary inequality for a finite separated configuration -/

noncomputable def expense (C K J r d L A B q : ℝ) :=
  (coverCost:ℝ)*(coverCost*J*(K^2*((1/d + C*(L * energyTerm A B q))*(2*r))))

lemma normalize_expense {N A B C D d E L K k R r S T : ℝ}
    (hn : 0 < N) (hc : 0 < C) (hd : 0 < d) (hr : 0 < R)
    (hk : 0 ≤ k) (he : 0 ≤ E) (hj : 0 ≤ D)
    (hk' : k ≤ L) (hr' : R ≤ 2*r)
    (hl : N*(A*B) ≤ (coverCost:ℝ)*(coverCost*D*(K^2*S)))
    (hs : S ≤ (N/d+C*(k*T))*R) (ht : T ≤ N*E) :
    A*B ≤ (coverCost:ℝ)*(coverCost*D*(K^2*((1/d+C*(L*E))*(2*r)))) := by
  have hL := hk.trans hk'
  have hs' : S ≤ N*((1/d+C*(L*E))*(2*r)) := by
    calc
      _ ≤ (N/d+C*(k*T))*R := hs
      _ ≤ (N/d+C*(L*(N*E)))*(2*r) := by
        apply mul_le_mul _ hr' hr.le (by positivity)
        exact add_le_add_right (mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left ht hk).trans (mul_le_mul_of_nonneg_right hk' (by positivity)))
          hc.le) _
      _ = _ := by ring
  apply le_of_mul_le_mul_left _ hn
  refine hl.trans ?_
  have h := mul_le_mul_of_nonneg_left hs' (show 0 ≤
    (coverCost:ℝ)*(coverCost*D)*K^2 by positivity)
  linarith

lemma finite_obstruction {P : Finset ℝ²} {F : Flags} {u w r δ C : ℝ} {K : ℕ}
    (hC : 0 < C) (hc : Controls C) (hn : P.Nonempty)
    (hu : 0 < u) (hw : 0 < w) (hr : 0 < r) (hr₁ : 2*r ≤ 1) (hδ : 0 < δ)
    (hstart : δ/(16*u*(16*w)) ≤ r) (hs : F.separated P δ)
    (ha : FlatAt P (F.key (u*r) w (u*w*r)) K)
    (hb : FlatAt P (F.key u (w*r) (u*w*r)) K) :
    let d := δ/(16*u*(16*w))
    ∃ q : ℝ, d ≤ q ∧ q ≤ 2*r ∧ ∀ b : ℝ, q ≤ b →
      occupancy F P (u*r) w (u*w*r) * occupancy F P u (w*r) (u*w*r) ≤
        expense C K (occupancy F P (u*r) (w*r) (u*w*r)) r d (-Real.log d / Real.log 2)
          (occupancy F P (u*b) w (u*w*b)) (occupancy F P u (w*b) (u*w*b)) q := by
  let d := δ/(16*u*(16*w))
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨k,hk,h₁,h₂,h₃⟩ := dyadic_ceiling hd hstart hr₁
  have hle : r ≤ 1 := by linarith
  obtain ⟨p,hq,Z,hz,hdis,hl⟩ := core_mass hn hu hw hr hle h₁ h₂ ha hb
  let G := F.around p u w
  let Q := G.localSet P
  have hsep : G.separated Q d := Flags.zoom_separated hs (Finset.filter_subset _ _)
    _ _ _ (by positivity) (by positivity)
  obtain ⟨q,hq₁,hq₂,hs'⟩ := max_cost hc hC hd hk (G.local_bounded P) hsep hz
    (h₂.trans hr₁) hdis
  refine ⟨q,hq₁,hq₂.trans h₂,?_⟩
  intro b hb'
  have he := cost_bound (P := P) (F := F) (p := p) hu hw (hd.trans_le hq₁) hb'
  have hN : 0 < (Q.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hq)
  unfold expense
  refine normalize_expense hN hC hd (by positivity) (by positivity)
    (Real.sqrt_nonneg _) (by unfold occupancy; positivity) h₃ h₂ ?_ hs' he
  unfold occupancy
  exact_mod_cast hl

/- The two competing exponents in the incidence estimate -/

namespace Scale

variable {ι : Type} {L : Scale ι} {a b : ι → ℝ} {x y : ℝ}

lemma Rate.natpow (ha : L.Rate a x) (k : ℕ) : L.Rate (fun i => a i ^ k) (k*x) := by
  simpa only [Real.rpow_natCast] using ha.pow (k:ℝ)

lemma Rate.sqrt (ha : L.Rate a x) : L.Rate (fun i => Real.sqrt (a i)) (x/2) := by
  simpa only [Real.sqrt_eq_rpow,show (1:ℝ)/2*x=x/2 by ring] using ha.pow (1/2)

lemma Rate.maximum (ha : L.Rate a x) (hb : L.Rate b y) :
    L.Rate (fun i => max (a i) (b i)) (max x y) := by
  refine ⟨ha.1.mono fun _ h => h.trans_le (le_max_left _ _),(ha.2.max hb.2).congr' ?_⟩
  filter_upwards [ha.1,hb.1,L.pos] with i hi hj hr
  rcases le_total (a i) (b i) with h | h
  · rw [max_eq_right h,max_eq_right (div_le_div_of_nonneg_right (Real.log_le_log hi h) hr.le)]
  rw [max_eq_left h,max_eq_left (div_le_div_of_nonneg_right (Real.log_le_log hj h) hr.le)]

lemma Rate.add (ha : L.Rate a x) (hb : L.Rate b y) :
    L.Rate (fun i => a i + b i) (max x y) := by
  have h := ha.maximum hb
  have h₂ := (L.rate_const (by norm_num : (0:ℝ)<2)).mul h
  rw [zero_add] at h₂
  apply h.squeeze h₂
  filter_upwards [ha.1,hb.1] with i hi hj
  have h₁ := le_max_left (a i) (b i)
  have h₂ := le_max_right (a i) (b i)
  exact ⟨max_le (by linarith) (by linarith),by linarith⟩

lemma rate_R (L : Scale ι) : L.Rate L.R 0 := by
  have h : Tendsto (fun r : ℝ => Real.log r/r) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  exact ⟨L.pos,h.comp L.large⟩

lemma Rate.logarithm (ha : L.Rate a x) (hx : x < 0) :
    L.Rate (fun i => -Real.log (a i) / Real.log 2) 0 := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₁ := (L.rate_const (by linarith : 0 < -x/2)).mul L.rate_R
  have h₃ := (L.rate_const (by linarith : 0 < -x+1)).mul L.rate_R
  rw [add_zero] at h₁ h₃
  have h : L.Rate (fun i => -Real.log (a i)) 0 := by
    apply h₁.squeeze h₃
    filter_upwards [L.pos,ha.2.eventually (lt_mem_nhds (by linarith : x-1 < x)),
      ha.2.eventually (gt_mem_nhds (by linarith : x < x/2))] with i hi hl hu
    rw [lt_div_iff₀ hi] at hl
    rw [div_lt_iff₀ hi] at hu
    constructor <;> linarith
  simpa only [sub_zero] using h.div (L.rate_const h₂)

lemma rate_expense {C : ℝ} {K J r d A B q : ι → ℝ} {j t z a b u : ℝ}
    (hC : 0 < C) (hK : L.Rate K 0) (hJ : L.Rate J j) (hr : L.Rate r (-t))
    (hd : L.Rate d (-z)) (hz : 0 < z)
    (ha : L.Rate A a) (hb : L.Rate B b) (hq : L.Rate q (-u)) :
    L.Rate (fun i => expense C (K i) (J i) (r i) (d i) (-Real.log (d i)/Real.log 2)
      (A i) (B i) (q i)) (j + (max z ((a+b+3*u)/2) - t)) := by
  have hc := L.rate_const (by norm_num [coverCost] : 0 < (coverCost:ℝ))
  have he : L.Rate (fun i => energyTerm (A i) (B i) (q i)) ((a+b+3*u)/2) := by
    have h := (((hc.mul ha).mul (hc.mul hb)).div (hq.natpow 3)).sqrt
    norm_num only [Nat.cast_ofNat,zero_add,mul_neg,sub_neg_eq_add] at h
    exact h
  have he' := (L.rate_const hC).mul ((hd.logarithm (by linarith)).mul he)
  have h₁ := ((L.rate_const zero_lt_one).div hd).add he'
  have h₂ := h₁.mul ((L.rate_const (by norm_num : (0:ℝ)<2)).mul hr)
  have h := hc.mul ((hc.mul hJ).mul ((hK.natpow 2).mul h₂))
  simp only [mul_zero,zero_add,zero_sub,neg_neg,← sub_eq_add_neg] at h
  exact h

end Scale

/- Choosing and evaluating the worst intermediate scale -/

namespace Model

variable {ι : Type} (M : Model ι)

noncomputable def small (x y : ℝ) (i : ι) :=
  M.L.width 1 i / (16*M.L.width x i*(16*M.L.width y i))

lemma small_rate (x y : ℝ) : M.L.Rate (M.small x y) (-(1-x-y)) := by
  have h := M.L.rate_const (by norm_num : (0:ℝ)<16)
  have hh := (M.L.rate_width 1).div ((h.mul (M.L.rate_width x)).mul (h.mul (M.L.rate_width y)))
  rw [show -1-(0 + -x+(0 + -y)) = -(1-x-y) by ring] at hh
  exact hh

def Charge (C x y t : ℝ) (i : ι) (q : ℝ) : Prop :=
  M.small x y i ≤ q ∧ q ≤ 2*M.L.width t i ∧
    ∀ v : ℝ, q ≤ M.L.width v i →
      M.mass (x+t) y (x+y+t) i * M.mass x (y+t) (x+y+t) i ≤
        expense C (M.K i) (M.mass (x+t) (y+t) (x+y+t) i) (M.L.width t i)
          (M.small x y i) (-Real.log (M.small x y i)/Real.log 2)
          (M.mass (x+v) y (x+y+v) i) (M.mass x (y+v) (x+y+v) i) q

lemma has_charge {C x y t : ℝ} (hC : 0 < C) (hc : Controls C)
    (ht : 0 < t) (he : x+y+t < 1) :
    ∀ᶠ i in (M.L.U : Filter ι), ∃ q, M.Charge C x y t i q := by
  have hr := ((M.L.rate_const (by norm_num : (0:ℝ)<2)).mul (M.L.rate_width t)).lt
    (M.L.rate_const zero_lt_one) (by linarith)
  have hd := (M.small_rate x y).lt (M.L.rate_width t) (by linarith)
  filter_upwards [hr,hd,M.flat (x+t) y (x+y+t),M.flat x (y+t) (x+y+t),
    M.separated,M.inhabited] with i hr' hd' ha hb hs hn
  simp only [Scale.grid,M.L.width_add] at ha hb
  obtain ⟨q,hq,hq',hall⟩ := finite_obstruction hC hc hn (M.L.width_pos x i)
    (M.L.width_pos y i) (M.L.width_pos t i) hr'.le (M.L.width_pos 1 i) hd'.le hs ha hb
  refine ⟨q,hq,hq',?_⟩
  intro v hv
  simp only [mass,Scale.grid,M.L.width_add]
  exact hall _ hv

lemma worst_rate {C x y t : ℝ} (hC : 0 < C) (hc : Controls C)
    (ht : 0 < t) (he : x+y+t < 1) :
    ∃ (q : ι → ℝ) (u : ℝ), t ≤ u ∧ x+y+u ≤ 1 ∧ M.L.Rate q (-u) ∧
      ∀ᶠ i in (M.L.U : Filter ι), M.Charge C x y t i (q i) := by
  classical
  let q (i : ι) := if h : ∃ z, M.Charge C x y t i z then Classical.choose h else 0
  have hh : ∀ᶠ i in (M.L.U : Filter ι), M.Charge C x y t i (q i) := by
    filter_upwards [M.has_charge hC hc ht he] with i hi
    unfold q
    rw [dif_pos hi]
    exact Classical.choose_spec hi
  have hm := (M.L.rate_const (by norm_num : (0:ℝ)<2)).mul (M.L.rate_width t)
  obtain ⟨a,ha⟩ := (M.small_rate x y).bounded (c := q) hm
    (hh.mono fun _ h => ⟨h.1,h.2.1⟩)
  have h₁ := (M.small_rate x y).le ha (hh.mono fun _ h => h.1)
  have h₂ := ha.le hm (hh.mono fun _ h => h.2.1)
  exact ⟨q,-a,by linarith,by linarith,by rwa [neg_neg],hh⟩

lemma necessary {C x y t : ℝ} (hC : 0 < C) (hc : Controls C)
    (ht : 0 < t) (he : x+y+t < 1) :
    ∃ u : ℝ, t ≤ u ∧ x+y+u ≤ 1 ∧ ∀ v : ℝ, v < u →
      (M.N-diagRank M.dim (x+t) y) + (M.N-diagRank M.dim x (y+t)) ≤
        (M.N-M.dim (x+t) (y+t) (x+y+t)) +
        (max (1-x-y) (((M.N-diagRank M.dim (x+v) y) +
          (M.N-diagRank M.dim x (y+v)) + 3*u)/2) - t) := by
  obtain ⟨q,u,hu,hu',hq,hh⟩ := M.worst_rate hC hc ht he
  refine ⟨u,hu,hu',?_⟩
  intro v hv
  have hsmall := hq.lt (M.L.rate_width v) (by linarith)
  have h₁ := (M.rate (x+t) y (x+y+t)).mul (M.rate x (y+t) (x+y+t))
  have h₂ := Scale.rate_expense hC M.cheap (M.rate (x+t) (y+t) (x+y+t))
    (M.L.rate_width t) (M.small_rate x y) (by linarith)
    (M.rate (x+v) y (x+y+v)) (M.rate x (y+v) (x+y+v)) hq
  unfold diagRank
  rw [show x+t+y=x+y+t by ring,← add_assoc x y t,show x+v+y=x+y+v by ring,← add_assoc x y v]
  apply h₁.le h₂
  filter_upwards [hh,hsmall] with i hi hs using hi.2.2 v hs.le

end Model

/- Contradiction with the effective scale and the final packing bound -/

lemma final_estimate {A B D E J N x y t u : ℝ} (hN : 3/2 < N)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 < t) (he : x+y+t < 1/16)
    (ha : A ≤ 2*(x+t+y)) (hb : B ≤ 2*(x+(y+t))) (hj : 0 ≤ J)
    (h : N-A + (N-B) ≤ N-J + (max (1-x-y) ((N-D + (N-E) + 3*u)/2) - t)) :
    D + E ≤ 2*(A + B - J - t) + 3*u := by
  rcases le_total (1-x-y) ((N-D + (N-E) + 3*u)/2) with h₃ | h₃
  · rw [max_eq_right h₃] at h
    linarith only [h]
  rw [max_eq_left h₃] at h
  linarith


lemma strict_gain_contradiction {H : ℝ → ℝ → ℝ → ℝ} {N x y t u : ℝ}
    (hN : 3/2 < N) (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 < t) (he : x+y+t < 1/16)
    (hlip : CoordLip (diagRank H)) (hzero : H 0 0 0 = 0)
    (hnon : 0 ≤ H (x+t) (y+t) (x+y+t))
    (hgain : 2*(diagRank H (x+t) y + diagRank H x (y+t) - H (x+t) (y+t) (x+y+t) - t) + 3*u <
        diagRank H (x+u) y + diagRank H x (y+u))
    (hcost : ∀ v : ℝ, v < u →
      (N-diagRank H (x+t) y) + (N-diagRank H x (y+t)) ≤
        (N-H (x+t) (y+t) (x+y+t)) +
        (max (1-x-y) (((N-diagRank H (x+v) y) +
          (N-diagRank H x (y+v)) + 3*u)/2) - t)) : False := by
  let f := diagRank H
  have hf : CoordLip f := hlip
  have hf₀ : f 0 0 = 0 := by unfold f diagRank; rw [add_zero]; exact hzero
  have h₁ := (abs_le.mp (hf (x+t) y 0 0)).2
  have h₂ := (abs_le.mp (hf x (y+t) 0 0)).2
  rw [hf₀,sub_zero,sub_zero,sub_zero,abs_of_nonneg (by positivity : 0 ≤ x+t),
    abs_of_nonneg hy] at h₁
  rw [hf₀,sub_zero,sub_zero,sub_zero,abs_of_nonneg hx,
    abs_of_nonneg (by positivity : 0 ≤ y+t)] at h₂
  have bad (v : ℝ) (hv : v < u) :
      f (x+v) y + f x (y+v) ≤
        2*(f (x+t) y + f x (y+t) - H (x+t) (y+t) (x+y+t) - t) + 3*u := by
    exact final_estimate hN hx hy ht he h₁ h₂ hnon (hcost v hv)
  have ha : Continuous (fun v : ℝ => f (x+v) y) :=
    hf.continuous.comp (show Continuous (fun v : ℝ => (x+v,y)) by fun_prop)
  have hb : Continuous (fun v : ℝ => f x (y+v)) :=
    hf.continuous.comp (show Continuous (fun v : ℝ => (x,y+v)) by fun_prop)
  have hlim : Tendsto (fun v : ℝ => f (x+v) y + f x (y+v)) (𝓝[<] u)
      (𝓝 (f (x+u) y + f x (y+u))) := (ha.add hb).continuousWithinAt
  have hend := le_of_tendsto hlim (show ∀ᶠ v in 𝓝[<] u, f (x+v) y + f x (y+v) ≤
      2*(f (x+t) y + f x (y+t) - H (x+t) (y+t) (x+y+t) - t) + 3*u from
    eventually_mem_nhdsWithin.mono fun v hv => bad v hv)
  exact hgain.not_ge hend

lemma Model.impossible {ι : Type} (M : Model ι) {s : ℝ} (hs : 3/2 < s) (hs' : s ≤ 2)
    (hN : s ≤ M.N) (hr : M.Regular s) : False := by
  obtain ⟨C,hC,hc⟩ := controls_exist
  obtain ⟨x,y,t,hx,hy,ht,he,hgain⟩ :=
    M.gain hr hs hs' (by norm_num : (0:ℝ) < 1/16) (by norm_num)
  obtain ⟨u,hu,hu',hcost⟩ := M.necessary hC hc ht (by linarith : x+y+t < 1)
  exact strict_gain_contradiction (H := M.dim) (u := u) (hs.trans_le hN) hx hy ht he
    M.rules.lip M.dim_zero (M.dim_nonneg _ _ _) (hgain u hu hu') hcost

theorem regular_bound : RegularBound := by
  intro s hs hs'
  by_contra hn
  have h : Failure s := by
    intro B hB
    by_contra hm
    apply hn
    refine ⟨B,hB,?_⟩
    intro δ hδ hδ' F P hb hsep hr
    exact le_of_not_gt fun hgt => hm ⟨δ,hδ,hδ',F,P,hb,hsep,hr,hgt⟩
  obtain ⟨M,hN,hr⟩ := extract_model hs h
  exact M.impossible hs hs' hN hr

end ShortPairs

theorem OMA.solution : type_of% @Erdos507.erdos_507.variants.upper_cpz24 :=
  ShortPairs.of_regular_bound ShortPairs.regular_bound
