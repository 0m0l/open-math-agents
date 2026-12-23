import OMAReductions.R_arxiv_2504_16678_R1_H3_R1_H3_R1
import Mathlib

/-!
# Finite Alexandrov-Fenchel inequality for `|det|`, with equality case

Credit: @bigdegenenergy

The inequality is proved by the Bochner method, by induction on the number of slots with a
positive weight. The planar base case is the kernel `-|t - t'|`. In the equality case a null
vector is a null vector of every planar form, and a descent on flats shows that it is zero.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_arxiv_2504_16678_R1_H3_R1_H3_R1_H4

open OMA.S_arxiv_2504_16678

def rows {n : ℕ} {ι : Type} (u : ι → Space n) (f : Fin n → ι) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i => u (f i)
noncomputable def rowMap {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : Space n →ₗ[ℝ] ℝ where
  toFun v := (M.updateRow i v).det
  map_add' v w := Matrix.det_updateRow_add M i v w
  map_smul' r v := by simpa using Matrix.det_updateRow_smul M i r v
/-! ### The kernel `|t - t'|` -/

/-- The kernel `min (t i) (t j) - a` is positive semidefinite, and its null vectors have zero sum
on every level set of `t`. -/
lemma min_kernel {ι : Type} (H t : ι → ℝ) (S : Finset ι) : ∀ a : ℝ, (∀ i ∈ S, a ≤ t i) →
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, H i * H j * (min (t i) (t j) - a) ∧
    ((∀ i ∈ S, a < t i) → ∑ i ∈ S, ∑ j ∈ S, H i * H j * (min (t i) (t j) - a) = 0 →
      ∀ s, ∑ i ∈ S with t i = s, H i = 0) := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    intro a ha
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨i₀, hi₀, hmin⟩ := S.exists_min_image t hne
    set b := t i₀ with hb
    set S' := S.filter (fun i => b < t i) with hS'
    have hss : S' ⊂ S := by
      refine Finset.filter_ssubset.2 ⟨i₀, hi₀, by simp [hb]⟩
    have hsplit : ∑ i ∈ S, ∑ j ∈ S, H i * H j * (min (t i) (t j) - a) =
        ∑ i ∈ S, ∑ j ∈ S, H i * H j * (min (t i) (t j) - b) + (b - a) * (∑ i ∈ S, H i) ^ 2 := by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hzero : ∀ i ∈ S, i ∉ S' → t i = b := fun i hi hi' => by
      have h1 := hmin i hi
      have h2 : ¬ b < t i := fun h => hi' (Finset.mem_filter.2 ⟨hi, h⟩)
      exact le_antisymm (not_lt.1 h2) h1
    have hred : ∑ i ∈ S, ∑ j ∈ S, H i * H j * (min (t i) (t j) - b) =
        ∑ i ∈ S', ∑ j ∈ S', H i * H j * (min (t i) (t j) - b) := by
      symm
      rw [← Finset.sum_subset hss.1 (fun i hi hi' => ?_)]
      · refine Finset.sum_congr rfl fun i hi => ?_
        refine Finset.sum_subset hss.1 fun j hj hj' => ?_
        rw [hzero j hj hj', min_eq_right (hmin i (hss.1 hi))]; ring
      · refine Finset.sum_eq_zero fun j hj => ?_
        rw [hzero i hi hi', min_eq_left (hmin j hj)]; ring
    obtain ⟨hn, hz⟩ := ih S' hss b (fun i hi => (Finset.mem_filter.1 hi).2.le)
    have hab : a ≤ b := ha i₀ hi₀
    have hsq : 0 ≤ (b - a) * (∑ i ∈ S, H i) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    rw [hsplit, hred]
    refine ⟨by linarith, fun hlt h0 s => ?_⟩
    have hab' : 0 < b - a := by linarith [hlt i₀ hi₀]
    have hS0 : ∑ i ∈ S, H i = 0 := by
      have : (b - a) * (∑ i ∈ S, H i) ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_left hab'.ne')
    have hcl := hz (fun i hi => (Finset.mem_filter.1 hi).2) (by linarith)
    have hsum' : ∑ i ∈ S', H i = 0 := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := S') (t := S'.image t) (g := t)
        (fun i hi => Finset.mem_image_of_mem t hi)]
      exact Finset.sum_eq_zero fun s _ => hcl s
    by_cases hs : s = b
    · subst hs
      have h1 := Finset.sum_filter_add_sum_filter_not S (fun i => t i = b) H
      have h2 : S.filter (fun i => ¬ t i = b) = S' := by
        refine Finset.filter_congr fun i hi => ?_
        exact ⟨fun h => lt_of_le_of_ne (hmin i hi) (Ne.symm h), fun h => h.ne'⟩
      rw [h2, hsum', hS0, add_zero] at h1
      exact h1
    · rw [← hcl s]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext i
      simp only [hS', Finset.mem_filter]
      constructor
      · rintro ⟨hi, rfl⟩
        exact ⟨⟨hi, lt_of_le_of_ne (hmin i hi) (Ne.symm hs)⟩, rfl⟩
      · rintro ⟨⟨hi, -⟩, h⟩
        exact ⟨hi, h⟩

/-- `-|t i - t j|` is positive semidefinite on vectors of sum zero. -/
lemma abs_kernel {ι : Type} [Fintype ι] (H t : ι → ℝ) (hH : ∑ i, H i = 0) :
    0 ≤ -∑ i, ∑ j, H i * H j * |t i - t j| ∧
    (-∑ i, ∑ j, H i * H j * |t i - t j| = 0 → ∀ s, ∑ i with t i = s, H i = 0) := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, ∀ i, a < t i := by
    rcases isEmpty_or_nonempty ι with h | h
    · exact ⟨0, fun i => h.elim i⟩
    · obtain ⟨i, hi⟩ := Finite.exists_min t
      exact ⟨t i - 1, fun j => by linarith [hi j]⟩
  have key : -∑ i, ∑ j, H i * H j * |t i - t j| =
      2 * ∑ i, ∑ j, H i * H j * (min (t i) (t j) - a) := by
    have h1 : ∀ i j, H i * H j * |t i - t j| = H i * (t i - a) * H j + H i * (H j * (t j - a)) -
        2 * (H i * H j * (min (t i) (t j) - a)) := by
      intro i j
      rcases le_total (t i) (t j) with h | h
      · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
      · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
    simp only [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hH,
      ← Finset.sum_mul, mul_zero, zero_mul, Finset.sum_const_zero]
    ring
  obtain ⟨h1, h2⟩ := min_kernel H t Finset.univ a (fun i _ => (ha i).le)
  rw [key]
  exact ⟨by linarith, fun h s => h2 (fun i _ => ha i) (by linarith) s⟩

/-- The determinant with first rows `v`, `w` and the other rows `u ∘ p`. -/
noncomputable def phi {m : ℕ} {ι : Type} (u : ι → Space (m + 2)) (p : Fin m → ι)
    (v w : Space (m + 2)) : ℝ :=
  Matrix.det (Matrix.of (Fin.cons v (Fin.cons w (fun k => u (p k)) : Fin (m + 1) → Space (m + 2)) :
    Fin (m + 2) → Space (m + 2)))

lemma phi_right {m : ℕ} {ι : Type} (u : ι → Space (m + 2)) (p : Fin m → ι) (v : Space (m + 2)) :
    ∃ L : Space (m + 2) →ₗ[ℝ] ℝ, ∀ w, phi u p v w = L w := by
  refine ⟨rowMap (Matrix.of (Fin.cons v (Fin.cons 0 (fun k => u (p k)) :
    Fin (m + 1) → Space (m + 2)) : Fin (m + 2) → Space (m + 2))) 1, fun w => ?_⟩
  show Matrix.det _ = Matrix.det _
  congr 1
  ext a b
  refine Fin.cases ?_ (fun a => Fin.cases ?_ (fun a => ?_) a) a
  · simp [Matrix.updateRow_apply]
  · simp [Matrix.updateRow_apply]
  · have : (a.succ.succ : Fin (m + 2)) ≠ 1 := by
      intro h; exact Fin.succ_ne_zero a (Fin.succ_injective _ (by simpa using h))
    simp [Matrix.updateRow_apply, this]

lemma phi_self {m : ℕ} {ι : Type} (u : ι → Space (m + 2)) (p : Fin m → ι) (v : Space (m + 2)) :
    phi u p v v = 0 :=
  Matrix.det_zero_of_row_eq (i := 0) (j := 1) (by simp) (by
    funext b
    simp only [Matrix.of_apply]
    rw [← Fin.succ_zero_eq_one]; simp)

lemma phi_mem {m : ℕ} {ι : Type} (u : ι → Space (m + 2)) (p : Fin m → ι) (v : Space (m + 2))
    (k : Fin m) : phi u p v (u (p k)) = 0 := by
  refine Matrix.det_zero_of_row_eq (i := 1) (j := k.succ.succ) ?_ ?_
  · intro h; exact Fin.succ_ne_zero k (Fin.succ_injective _ (by simpa using h.symm))
  · funext b
    simp only [Matrix.of_apply]
    rw [← Fin.succ_zero_eq_one]; simp

lemma phi_swap {m : ℕ} {ι : Type} (u : ι → Space (m + 2)) (p : Fin m → ι) (v w : Space (m + 2)) :
    phi u p v w = - phi u p w v := by
  have h01 : (0 : Fin (m + 2)) ≠ 1 := by simp
  have : (Matrix.of (Fin.cons v (Fin.cons w (fun k => u (p k)) : Fin (m + 1) → Space (m + 2)) :
      Fin (m + 2) → Space (m + 2))) =
      (Matrix.of (Fin.cons w (Fin.cons v (fun k => u (p k)) : Fin (m + 1) → Space (m + 2)) :
      Fin (m + 2) → Space (m + 2))).submatrix (Equiv.swap 0 1) id := by
    ext a b
    refine Fin.cases ?_ (fun a => Fin.cases ?_ (fun a => ?_) a) a
    · rw [Matrix.submatrix_apply, Equiv.swap_apply_left, ← Fin.succ_zero_eq_one]; simp
    · rw [Matrix.submatrix_apply, Fin.succ_zero_eq_one, Equiv.swap_apply_right,
        ← Fin.succ_zero_eq_one]; simp
    · rw [Matrix.submatrix_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)]
      · simp
      · intro h; exact Fin.succ_ne_zero a (Fin.succ_injective _ (by simpa using h))
  unfold phi
  rw [this, Matrix.det_permute, Equiv.Perm.sign_swap h01]; simp

lemma phi_indep {m : ℕ} {ι : Type} (u : ι → Space (m + 2)) (p : Fin m → ι) (v w : Space (m + 2)) :
    phi u p v w ≠ 0 ↔ LinearIndependent ℝ
      (Fin.cons v (Fin.cons w (fun k => u (p k)) : Fin (m + 1) → Space (m + 2)) :
        Fin (m + 2) → Space (m + 2)) := by
  unfold phi
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_rows_iff_isUnit]
  rfl

/-- Plücker relation. -/
lemma phi_plucker {m : ℕ} {ι : Type} (u : ι → Space (m + 2)) (p : Fin m → ι)
    (ξ η v w : Space (m + 2)) (h : phi u p ξ η ≠ 0) :
    phi u p ξ η * phi u p v w = phi u p v η * phi u p ξ w - phi u p ξ v * phi u p w η := by
  have hli := (phi_indep u p ξ η).1 h
  have htop := hli.span_eq_top_of_card_eq_finrank' (by simp)
  have hv : v ∈ Submodule.span ℝ (Set.range
      (Fin.cons ξ (Fin.cons η (fun k => u (p k)) : Fin (m + 1) → Space (m + 2)) :
        Fin (m + 2) → Space (m + 2))) := by rw [htop]; trivial
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hv
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hr
  simp only [Fin.cons_zero, Fin.cons_succ] at hr
  have hlin : ∀ y, phi u p v y = r 0 * phi u p ξ y + r (Fin.succ 0) * phi u p η y := by
    intro y
    obtain ⟨L, hL⟩ := phi_right u p y
    have h1 : L v = r 0 * L ξ + r (Fin.succ 0) * L η := by
      rw [← hr, map_add, map_add, map_smul, map_smul, map_sum]
      have : ∑ k : Fin m, L (r k.succ.succ • u (p k)) = 0 :=
        Finset.sum_eq_zero fun k _ => by rw [map_smul, ← hL, phi_mem, smul_zero]
      rw [this, add_zero]; rfl
    rw [phi_swap, phi_swap u p ξ, phi_swap u p η, hL, hL, hL, h1]; ring
  have h2 := hlin w
  have h3 := hlin η
  have h4 := hlin ξ
  rw [phi_self] at h3 h4
  rw [phi_swap u p η ξ] at h4
  rw [phi_swap u p ξ v, h4, h3, h2, phi_swap u p w η]; ring

lemma sum_cons2 {m : ℕ} {ι : Type} [Fintype ι] (G : (Fin (m + 2) → ι) → ℝ) :
    ∑ f, G f = ∑ p : Fin m → ι, ∑ i, ∑ j, G (Fin.cons i (Fin.cons j p : Fin (m + 1) → ι)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (m + 2) => ι)).sum_comp, Fintype.sum_prod_type]
  have : ∀ i : ι, ∑ f' : Fin (m + 1) → ι, G (Fin.cons i f') =
      ∑ p : Fin m → ι, ∑ j, G (Fin.cons i (Fin.cons j p : Fin (m + 1) → ι)) := by
    intro i
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => ι)).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    rfl
  calc _ = ∑ i : ι, ∑ f' : Fin (m + 1) → ι, G (Fin.cons i f') := rfl
    _ = _ := by rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_comm]

/-! ### Symmetric forms -/

noncomputable def BF {ι : Type} [Fintype ι] (M : ι → ι → ℝ) (x y : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * y j * M i j

lemma BF_comm {ι : Type} [Fintype ι] (M : ι → ι → ℝ) (hM : ∀ i j, M i j = M j i) (x y : ι → ℝ) :
    BF M x y = BF M y x := by
  unfold BF
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hM]; ring

lemma BF_line {ι : Type} [Fintype ι] (M : ι → ι → ℝ) (x y z : ι → ℝ) (s : ℝ) :
    BF M (fun i => x i + s * y i) z = BF M x z + s * BF M y z := by
  unfold BF
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma BF_line_sq {ι : Type} [Fintype ι] (M : ι → ι → ℝ) (hM : ∀ i j, M i j = M j i)
    (x y : ι → ℝ) (s : ℝ) :
    BF M (fun i => x i + s * y i) (fun i => x i + s * y i) =
      BF M x x + 2 * s * BF M x y + s ^ 2 * BF M y y := by
  rw [BF_line, BF_comm M hM x, BF_comm M hM y, BF_line, BF_line, BF_comm M hM y x]; ring

lemma BF_nonneg {ι : Type} [Fintype ι] (M : ι → ι → ℝ) (h0 : ∀ i j, 0 ≤ M i j) (x y : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) : 0 ≤ BF M x y :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hx i) (hy j)) (h0 i j)

lemma BF_zero {ι : Type} [Fintype ι] (M : ι → ι → ℝ) (h0 : ∀ i j, 0 ≤ M i j) (x y : ι → ℝ)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (h : BF M x y = 0) : ∀ i j, M i j = 0 := by
  intro i j
  have hn : ∀ i j, 0 ≤ x i * y j * M i j := fun i j =>
    mul_nonneg (mul_nonneg (hx i).le (hy j).le) (h0 i j)
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => hn i j).1 h i
    (Finset.mem_univ i)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hn i j).1 h1 j (Finset.mem_univ j)
  exact (mul_eq_zero.1 h2).resolve_left (mul_pos (hx i) (hy j)).ne'

/-- `M` is nonpositive on the orthogonal complement of every positive vector. -/
def Hyp {ι : Type} [Fintype ι] (M : ι → ι → ℝ) : Prop :=
  ∀ y : ι → ℝ, (∀ i, 0 < y i) → ∀ x, BF M x y = 0 → BF M x x ≤ 0

lemma hyp_of_functional {ι : Type} [Fintype ι] (M : ι → ι → ℝ) (hM : ∀ i j, M i j = M j i)
    (h0 : ∀ i j, 0 ≤ M i j) (α : ι → ℝ) (hα : ∀ i, 0 ≤ α i)
    (h : ∀ x, ∑ i, x i * α i = 0 → BF M x x ≤ 0) : Hyp M := by
  intro y hy x hxy
  by_cases hℓ : ∑ i, y i * α i = 0
  · apply h
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hy i).le (hα i)).1 hℓ
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [(mul_eq_zero.1 (this i hi)).resolve_left (hy i).ne', mul_zero]
  · set s := -(∑ i, x i * α i) / ∑ i, y i * α i with hs
    have h1 := h (fun i => x i + s * y i) (by
      simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      rw [hs]; field_simp; ring)
    rw [BF_line_sq M hM, hxy] at h1
    have h2 := mul_nonneg (sq_nonneg s) (BF_nonneg M h0 y y (fun i => (hy i).le) fun i => (hy i).le)
    linarith

lemma hyp_kernel {ι : Type} [Fintype ι] (M : ι → ι → ℝ) (hM : ∀ i j, M i j = M j i)
    (h0 : ∀ i j, 0 ≤ M i j) (h : Hyp M) (y : ι → ℝ) (hy : ∀ i, 0 < y i) (x : ι → ℝ)
    (hxy : BF M x y = 0) (hxx : BF M x x = 0) (z : ι → ℝ) : BF M x z = 0 := by
  by_cases hyy : BF M y y = 0
  · have := BF_zero M h0 y y hy hy hyy
    simp [BF, this]
  set s := -(BF M z y) / BF M y y with hs
  set w : ι → ℝ := fun i => z i + s * y i with hw
  have hwy : BF M w y = 0 := by
    rw [hw, BF_line, hs]; field_simp; ring
  have hxw : BF M x w = BF M x z := by
    rw [BF_comm M hM, hw, BF_line, BF_comm M hM y x, hxy, BF_comm M hM z x]; ring
  have key : ∀ a : ℝ, 2 * a * BF M x w + a ^ 2 * BF M w w ≤ 0 := by
    intro a
    have h1 := h y hy (fun i => x i + a * w i) (by rw [BF_line, hxy, hwy]; ring)
    rw [BF_line_sq M hM, hxx] at h1
    linarith
  rw [← hxw]
  have hww : BF M w w ≤ 0 := h y hy w hwy
  by_contra hne
  have hpos : 0 < BF M x w ^ 2 := by positivity
  have h1 := key (BF M x w / (1 - BF M w w))
  have hd : 0 < 1 - BF M w w := by linarith
  have h2 : 2 * (BF M x w / (1 - BF M w w)) * BF M x w +
      (BF M x w / (1 - BF M w w)) ^ 2 * BF M w w =
      BF M x w ^ 2 * (2 - BF M w w) / (1 - BF M w w) ^ 2 := by
    field_simp; ring
  rw [h2] at h1
  have : 0 < BF M x w ^ 2 * (2 - BF M w w) / (1 - BF M w w) ^ 2 := by
    apply div_pos (mul_pos hpos (by linarith)) (by positivity)
  linarith

/-- Spectral step of the Bochner method. -/
lemma bochner {ι : Type} [Fintype ι] (M : ι → ι → ℝ) (hM : ∀ i j, M i j = M j i)
    (h0 : ∀ i j, 0 ≤ M i j) (p : ι → ℝ) (hp : ∀ i, 0 < p i) (D : ι → ℝ)
    (hD : ∀ i, D i = ∑ j, M i j * p j)
    (hB : ∀ x, BF M x x ≤ ∑ i, p i * (∑ j, M i j * x j) ^ 2 / D i)
    (hconn : ∀ i j, D i ≠ 0 → D j ≠ 0 → ∃ k, M i k ≠ 0 ∧ M j k ≠ 0) :
    ∀ x, ∑ i, x i * D i = 0 → BF M x x ≤ 0 := by
  classical
  have hD0 : ∀ i, 0 ≤ D i := fun i => by
    rw [hD]; exact Finset.sum_nonneg fun j _ => mul_nonneg (h0 i j) (hp j).le
  have hDz : ∀ i, D i = 0 → ∀ j, M i j = 0 := by
    intro i hi j
    rw [hD] at hi
    have := (Finset.sum_eq_zero_iff_of_nonneg
      fun j _ => mul_nonneg (h0 i j) (hp j).le).1 hi j (Finset.mem_univ j)
    exact (mul_eq_zero.1 this).resolve_right (hp j).ne'
  set s : ι → ℝ := fun i => Real.sqrt (D i / p i) with hs
  have hs2 : ∀ i, s i * s i = D i / p i := fun i =>
    Real.mul_self_sqrt (div_nonneg (hD0 i) (hp i).le)
  have hsz : ∀ i, s i = 0 ↔ D i = 0 := by
    intro i
    rw [← mul_self_eq_zero, hs2, div_eq_zero_iff]
    exact ⟨fun h => h.resolve_right (hp i).ne', Or.inl⟩
  have hMs : ∀ i j, M i j = s i * (M i j / (s i * s j)) * s j := by
    intro i j
    by_cases hi : s i = 0
    · rw [hDz i ((hsz i).1 hi) j]; simp
    by_cases hj : s j = 0
    · rw [hM, hDz j ((hsz j).1 hj) i]; simp
    field_simp
  set N : Matrix ι ι ℝ := Matrix.of fun i j => M i j / (s i * s j) with hN
  have hNsymm : N.IsHermitian := by
    ext i j
    simp only [hN, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    rw [hM j i, mul_comm (s j)]
  -- the form of `N` at `v` is the form of `M` at `v / s`
  have hNform : ∀ v : ι → ℝ, ∑ i, v i * (N.mulVec v) i = BF M (fun i => v i / s i) (fun i => v i / s i) := by
    intro v
    unfold BF
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hN, Matrix.of_apply]
    rw [div_mul_div_comm]; ring
  have hNv : ∀ (v : ι → ℝ) i, ∑ j, M i j * (v j / s j) = s i * (N.mulVec v) i := by
    intro v i
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hN, Matrix.of_apply]
    by_cases hi : s i = 0
    · rw [hDz i ((hsz i).1 hi) j]; simp
    field_simp
  -- eigenvalues
  set b := hNsymm.eigenvectorBasis with hb
  set lam := hNsymm.eigenvalues with hlam
  have heig : ∀ a i, (N.mulVec (fun j => b a j)) i = lam a * b a i := by
    intro a i
    have := congrFun (hNsymm.mulVec_eigenvectorBasis a) i
    simpa using this
  have hnorm : ∀ a, ∑ i, b a i * b a i = 1 := by
    intro a
    have h := b.orthonormal.1 a
    have h2 : inner ℝ (b a) (b a) = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, h]; norm_num
    rw [PiLp.inner_apply] at h2
    simp only [← sq]; simpa using h2
  have hval : ∀ a, BF M (fun i => b a i / s i) (fun i => b a i / s i) = lam a := by
    intro a
    rw [← hNform (fun i => b a i)]
    simp only [heig]
    calc ∑ i, b a i * (lam a * b a i) = lam a * ∑ i, b a i * b a i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = lam a := by rw [hnorm, mul_one]
  have hsq : ∀ a, lam a ≤ lam a ^ 2 := by
    intro a
    have h1 := hB (fun i => b a i / s i)
    rw [hval] at h1
    refine h1.trans ?_
    calc ∑ i, p i * (∑ j, M i j * (b a j / s j)) ^ 2 / D i
        ≤ ∑ i, lam a ^ 2 * (b a i * b a i) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [hNv (fun j => b a j) i, heig]
          by_cases hi : D i = 0
          · rw [hi, div_zero]; exact mul_nonneg (sq_nonneg _) (mul_self_nonneg _)
          · have h3 : p i * (s i * (lam a * b a i)) ^ 2 / D i =
                (s i * s i) * p i / D i * (lam a ^ 2 * (b a i * b a i)) := by ring
            rw [h3, hs2, div_mul_cancel₀ _ (hp i).ne', div_self hi, one_mul]
      _ = lam a ^ 2 := by rw [← Finset.mul_sum, hnorm, mul_one]
  -- Perron identity
  have hperron : ∀ x : ι → ℝ, ∑ i, D i / p i * x i ^ 2 - BF M x x =
      (1 / 2) * ∑ i, ∑ j, M i j * (p i * p j) * (x i / p i - x j / p j) ^ 2 := by
    intro x
    have e1 : ∑ i, D i / p i * x i ^ 2 = ∑ i, ∑ j, M i j * (p j / p i) * x i ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hD, Finset.sum_div, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    have e2 : ∑ i, ∑ j, M i j * (p j / p i) * x i ^ 2 =
        ∑ i, ∑ j, M i j * (p i / p j) * x j ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hM]
    have e3 : ∑ i, ∑ j, M i j * (p i * p j) * (x i / p i - x j / p j) ^ 2 =
        ∑ i, ∑ j, M i j * (p j / p i) * x i ^ 2 + ∑ i, ∑ j, M i j * (p i / p j) * x j ^ 2 -
          2 * BF M x x := by
      unfold BF
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have := (hp i).ne'; have := (hp j).ne'
      field_simp
      ring
    rw [e3, ← e2, ← e1]; ring
  have hDx : ∀ a, ∑ i, D i / p i * (b a i / s i) ^ 2 ≤ 1 := by
    intro a
    rw [← hnorm a]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : s i = 0
    · rw [hi]; simpa using mul_self_nonneg (b a i)
    · rw [← hs2]; apply le_of_eq; field_simp
  have hterm : ∀ (x : ι → ℝ) i j, 0 ≤ M i j * (p i * p j) * (x i / p i - x j / p j) ^ 2 := fun x i j =>
    mul_nonneg (mul_nonneg (h0 i j) (mul_pos (hp i) (hp j)).le) (sq_nonneg _)
  -- an eigenvector of positive eigenvalue is proportional to `s * p`
  have hpar : ∀ a, 0 < lam a → ∃ r : ℝ, ∀ i, b a i = r * (s i * p i) := by
    intro a ha
    have h1 : 1 ≤ lam a := by nlinarith [hsq a]
    set x : ι → ℝ := fun i => b a i / s i with hx
    have h2 := hperron x
    have h3 : 0 ≤ ∑ i, ∑ j, M i j * (p i * p j) * (x i / p i - x j / p j) ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hterm x i j
    have h4 : ∑ i, ∑ j, M i j * (p i * p j) * (x i / p i - x j / p j) ^ 2 = 0 := by
      have h5 := hDx a
      have h6 : BF M x x = lam a := hval a
      have h7 : ∑ i, D i / p i * x i ^ 2 ≤ 1 := h5
      linarith
    have h5 : ∀ i j, M i j ≠ 0 → x i / p i = x j / p j := by
      intro i j hij
      have h6 := (Finset.sum_eq_zero_iff_of_nonneg
        fun i _ => Finset.sum_nonneg fun j _ => hterm x i j).1 h4 i (Finset.mem_univ i)
      have h7 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hterm x i j).1 h6 j (Finset.mem_univ j)
      have h8 := (mul_eq_zero.1 h7).resolve_left
        (mul_ne_zero hij (mul_pos (hp i) (hp j)).ne')
      exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h8)
    have hbz : ∀ i, s i = 0 → b a i = 0 := by
      intro i hi
      have h6 := heig a i
      have h7 : (N.mulVec (fun j => b a j)) i = 0 := by
        rw [Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun j _ => ?_
        simp only [hN, Matrix.of_apply, hi, zero_mul, div_zero]
      rw [h7] at h6
      exact (mul_eq_zero.1 h6.symm).resolve_left ha.ne'
    by_cases hex : ∃ i₀, D i₀ ≠ 0
    · obtain ⟨i₀, hi₀⟩ := hex
      refine ⟨x i₀ / p i₀, fun i => ?_⟩
      by_cases hi : s i = 0
      · rw [hbz i hi, hi]; ring
      · obtain ⟨k, hk1, hk2⟩ := hconn i₀ i hi₀ fun h => hi ((hsz i).2 h)
        rw [h5 i₀ k hk1, ← h5 i k hk2]
        have := (hp i).ne'
        simp only [hx]; field_simp
    · push Not at hex
      exact ⟨0, fun i => by rw [hbz i ((hsz i).2 (hex i))]; ring⟩
  intro x hx
  set v : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i => s i * x i) with hv
  have hvi : ∀ i, v i = s i * x i := fun i => rfl
  have hform : BF M x x = ∑ i, v i * (N.mulVec (fun j => v j)) i := by
    unfold BF
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hN, Matrix.of_apply, hvi]
    conv_lhs => rw [hMs i j]
    ring
  have hinner : ∀ w y : EuclideanSpace ℝ ι, inner ℝ w y = ∑ i, w i * y i := by
    intro w y
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  set Nv : EuclideanSpace ℝ ι := WithLp.toLp 2 (N.mulVec (fun j => v j)) with hNvdef
  have hexp : BF M x x = ∑ a, lam a * (inner ℝ v (b a)) ^ 2 := by
    have h1 : BF M x x = inner ℝ v Nv := by rw [hform, hinner]
    rw [h1, ← b.sum_inner_mul_inner v Nv]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h2 : inner ℝ (b a) Nv = lam a * inner ℝ v (b a) := by
      rw [hinner, hinner, Finset.mul_sum]
      calc ∑ i, b a i * Nv i = ∑ i, ∑ j, b a i * (N i j * v j) :=
            Finset.sum_congr rfl fun i _ => by
              show b a i * (N.mulVec (fun j => v j)) i = _
              rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
        _ = ∑ j, v j * (N.mulVec (fun i => b a i)) j := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            have : N i j = N j i := by simpa using (hNsymm.apply i j).symm
            rw [this]; ring
        _ = _ := Finset.sum_congr rfl fun j _ => by rw [heig]; ring
    rw [h2]; ring
  rw [hexp]
  refine Finset.sum_nonpos fun a _ => ?_
  rcases le_or_gt (lam a) 0 with h | h
  · exact mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg _)
  · obtain ⟨r, hr⟩ := hpar a h
    have : inner ℝ v (b a) = 0 := by
      rw [hinner]
      calc ∑ i, v i * b a i = r * ∑ i, x i * D i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hvi, hr]
            have h3 := hs2 i
            rw [eq_div_iff (hp i).ne'] at h3
            rw [← h3]; ring
        _ = 0 := by rw [hx, mul_zero]
    rw [this]; simp

/-! ### Mixed `|det|` forms -/

/-- Entries of the mixed form with weights `c` on the last `m` slots. -/
noncomputable def Mx {m : ℕ} {ι : Type} [Fintype ι] (u : ι → Space (m + 2)) (c : Fin m → ι → ℝ)
    (i j : ι) : ℝ :=
  ∑ p : Fin m → ι, |phi u p (u i) (u j)| * ∏ k, c k (p k)

lemma Mx_comm {m : ℕ} {ι : Type} [Fintype ι] (u : ι → Space (m + 2)) (c : Fin m → ι → ℝ)
    (i j : ι) : Mx u c i j = Mx u c j i :=
  Finset.sum_congr rfl fun p _ => by rw [phi_swap, abs_neg]

lemma Mx_nonneg {m : ℕ} {ι : Type} [Fintype ι] (u : ι → Space (m + 2)) (c : Fin m → ι → ℝ)
    (hc : ∀ k i, 0 ≤ c k i) (i j : ι) : 0 ≤ Mx u c i j :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun k _ => hc k _)

lemma prod_update_single {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (c : Fin m → ι → ℝ)
    (k₀ : Fin m) (a : ι) (p : Fin m → ι) :
    ∏ k, Function.update c k₀ (Pi.single a 1) k (p k) =
      if p k₀ = a then ∏ k ∈ Finset.univ.erase k₀, c k (p k) else 0 := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀)]
  have h : ∏ k ∈ Finset.univ.erase k₀, Function.update c k₀ (Pi.single a 1) k (p k) =
      ∏ k ∈ Finset.univ.erase k₀, c k (p k) :=
    Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [h, Function.update_self, Pi.single_apply]
  split_ifs <;> simp

/-- Expansion along a slot. -/
lemma Mx_expand {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → Space (m + 2))
    (c : Fin m → ι → ℝ) (k₀ : Fin m) (i j : ι) :
    Mx u c i j = ∑ a, c k₀ a * Mx u (Function.update c k₀ (Pi.single a 1)) i j := by
  unfold Mx
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [prod_update_single]
  rw [Finset.sum_eq_single (p k₀)]
  · rw [if_pos rfl, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀)]; ring
  · intro a _ ha; rw [if_neg (Ne.symm ha)]; ring
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Exchange of the second row with a later row. -/
lemma phi_exchange {m : ℕ} {ι : Type} (u : ι → Space (m + 2)) (p : Fin m → ι) (k₀ : Fin m)
    (a : ι) (v : Space (m + 2)) :
    phi u (Function.update p k₀ a) v (u (p k₀)) = - phi u p v (u a) := by
  have hne : (1 : Fin (m + 2)) ≠ k₀.succ.succ := by
    intro h; exact Fin.succ_ne_zero k₀ (Fin.succ_injective _ (by simpa using h.symm))
  have : (Matrix.of (Fin.cons v (Fin.cons (u (p k₀)) (fun k => u (Function.update p k₀ a k)) :
      Fin (m + 1) → Space (m + 2)) : Fin (m + 2) → Space (m + 2))) =
      (Matrix.of (Fin.cons v (Fin.cons (u a) (fun k => u (p k)) : Fin (m + 1) → Space (m + 2)) :
      Fin (m + 2) → Space (m + 2))).submatrix (Equiv.swap 1 k₀.succ.succ) id := by
    ext x y
    refine Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => ?_) x) x
    · rw [Matrix.submatrix_apply, Equiv.swap_apply_of_ne_of_ne (by simp)
        (Fin.succ_ne_zero _).symm]; simp
    · rw [Matrix.submatrix_apply, Fin.succ_zero_eq_one, Equiv.swap_apply_left,
        ← Fin.succ_zero_eq_one]; simp
    · by_cases hx : x = k₀
      · subst hx
        rw [Matrix.submatrix_apply, Equiv.swap_apply_right, ← Fin.succ_zero_eq_one]; simp
      · rw [Matrix.submatrix_apply, Equiv.swap_apply_of_ne_of_ne]
        · simp [Function.update_of_ne hx]
        · intro h; exact Fin.succ_ne_zero x (Fin.succ_injective _ (by simpa using h))
        · intro h; exact hx (Fin.succ_injective _ (Fin.succ_injective _ h))
  unfold phi
  rw [this, Matrix.det_permute, Equiv.Perm.sign_swap hne]; simp

/-- The second slot and slot `k₀` can be exchanged. -/
lemma Mx_slot {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → Space (m + 2))
    (c : Fin m → ι → ℝ) (k₀ : Fin m) (i a : ι) :
    ∑ j, Mx u (Function.update c k₀ (Pi.single a 1)) i j * c k₀ j = Mx u c i a := by
  unfold Mx
  simp only [prod_update_single, Finset.sum_mul]
  rw [← Fintype.sum_prod_type' (f := fun (j : ι) (p : Fin m → ι) => |phi u p (u i) (u j)| *
    (if p k₀ = a then ∏ k ∈ Finset.univ.erase k₀, c k (p k) else 0) * c k₀ j)]
  symm
  refine Finset.sum_of_injOn (fun p => (p k₀, Function.update p k₀ a)) ?_ ?_ ?_ ?_
  · intro p _ p' _ h
    simp only [Prod.mk.injEq] at h
    funext k
    by_cases hk : k = k₀
    · rw [hk]; exact h.1
    · have := congrFun h.2 k
      rwa [Function.update_of_ne hk, Function.update_of_ne hk] at this
  · intro p _; simp
  · rintro ⟨j, p⟩ _ hnot
    have : p k₀ ≠ a := by
      intro h
      apply hnot
      refine ⟨Function.update p k₀ j, by simp, ?_⟩
      simp [← h]
    simp [this]
  · intro p _
    simp only [Function.update_self, if_true]
    rw [phi_exchange, abs_neg, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀)]
    have : ∏ k ∈ Finset.univ.erase k₀, c k (Function.update p k₀ a k) =
        ∏ k ∈ Finset.univ.erase k₀, c k (p k) :=
      Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [this]; ring

/-- Slots in `S` carry positive weights. The other slots carry a point mass. -/
def Good {m : ℕ} {ι : Type} [DecidableEq ι] (c : Fin m → ι → ℝ) (S : Finset (Fin m)) : Prop :=
  (∀ k ∈ S, ∀ i, 0 < c k i) ∧ ∀ k ∉ S, ∃ a, c k = Pi.single a 1

lemma Good.nonneg {m : ℕ} {ι : Type} [DecidableEq ι] {c : Fin m → ι → ℝ} {S : Finset (Fin m)}
    (h : Good c S) (k : Fin m) (i : ι) : 0 ≤ c k i := by
  by_cases hk : k ∈ S
  · exact (h.1 k hk i).le
  · obtain ⟨a, ha⟩ := h.2 k hk
    rw [ha, Pi.single_apply]; split_ifs <;> norm_num

lemma Good.update {m : ℕ} {ι : Type} [DecidableEq ι] {c : Fin m → ι → ℝ} {S : Finset (Fin m)}
    {k₀ : Fin m} (hk₀ : k₀ ∉ S) (h : Good c (insert k₀ S)) (a : ι) :
    Good (Function.update c k₀ (Pi.single a 1)) S := by
  refine ⟨fun k hk i => ?_, fun k hk => ?_⟩
  · have hne : k ≠ k₀ := fun h => hk₀ (h ▸ hk)
    rw [Function.update_of_ne hne]
    exact h.1 k (Finset.mem_insert_of_mem hk) i
  · by_cases hne : k = k₀
    · subst hne; exact ⟨a, Function.update_self _ _ _⟩
    · rw [Function.update_of_ne hne]
      exact h.2 k fun h' => (Finset.mem_insert.1 h').elim hne hk

lemma Mx_ne_zero {m : ℕ} {ι : Type} [Fintype ι] (u : ι → Space (m + 2)) (c : Fin m → ι → ℝ)
    (hc : ∀ k i, 0 ≤ c k i) (i j : ι) :
    Mx u c i j ≠ 0 ↔ ∃ p : Fin m → ι, phi u p (u i) (u j) ≠ 0 ∧ ∀ k, c k (p k) ≠ 0 := by
  constructor
  · intro h
    obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact ⟨p, abs_ne_zero.1 (left_ne_zero_of_mul hp), fun k =>
      Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hp) k (Finset.mem_univ k)⟩
  · rintro ⟨p, h1, h2⟩
    refine (Finset.sum_pos' (fun p _ => mul_nonneg (abs_nonneg _)
      (Finset.prod_nonneg fun k _ => hc k _)) ⟨p, Finset.mem_univ p, ?_⟩).ne'
    exact mul_pos (abs_pos.2 h1) (Finset.prod_pos fun k _ => lt_of_le_of_ne (hc k _) (h2 k).symm)

/-- Exchange step for bases. -/
lemma extend_row {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → Space (m + 2))
    (c : Fin m → ι → ℝ) (S : Finset (Fin m)) (h : Good c S) (i j : ι) (p : Fin m → ι)
    (hp : phi u p (u i) (u j) ≠ 0) (hcp : ∀ k, c k (p k) ≠ 0) (l : ι)
    (Z : Submodule ℝ (Space (m + 2))) (hi : u i ∈ Z) (hZ : ∀ k ∉ S, u (p k) ∈ Z) (hl : u l ∉ Z) :
    Mx u c i l ≠ 0 := by
  rw [Mx_ne_zero u c h.nonneg]
  have hli := (phi_indep u p (u i) (u j)).1 hp
  have htop := hli.span_eq_top_of_card_eq_finrank' (by simp)
  have hv : u l ∈ Submodule.span ℝ (Set.range
      (Fin.cons (u i) (Fin.cons (u j) (fun k => u (p k)) : Fin (m + 1) → Space (m + 2)) :
        Fin (m + 2) → Space (m + 2))) := by rw [htop]; trivial
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hv
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hr
  simp only [Fin.cons_zero, Fin.cons_succ] at hr
  by_cases hb : r (Fin.succ 0) = 0
  · obtain ⟨k₁, hk₁S, hk₁⟩ : ∃ k ∈ S, r k.succ.succ ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hl
      rw [← hr, hb, zero_smul, zero_add]
      refine Z.add_mem (Z.smul_mem _ hi) (Z.sum_mem fun k _ => ?_)
      by_cases hk : k ∈ S
      · rw [hcon k hk, zero_smul]; exact Z.zero_mem
      · exact Z.smul_mem _ (hZ k hk)
    refine ⟨Function.update p k₁ j, ?_, fun k => ?_⟩
    · obtain ⟨L, hL⟩ := phi_right u (Function.update p k₁ j) (u i)
      have h1 : ∀ k, k ≠ k₁ → L (u (p k)) = 0 := by
        intro k hk
        have := phi_mem u (Function.update p k₁ j) (u i) k
        rwa [Function.update_of_ne hk, hL] at this
      have h2 : L (u l) = r k₁.succ.succ * L (u (p k₁)) := by
        rw [← hr, hb, zero_smul, zero_add, map_add, map_smul, ← hL (u i), phi_self, smul_zero,
          zero_add, map_sum, Finset.sum_eq_single k₁]
        · rw [map_smul]; rfl
        · intro k _ hk; rw [map_smul, h1 k hk, smul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hL, h2, ← hL, phi_exchange]
      exact mul_ne_zero hk₁ (neg_ne_zero.2 hp)
    · by_cases hk : k = k₁
      · subst hk; exact (h.1 k hk₁S _).ne'
      · rw [Function.update_of_ne hk]; exact hcp k
  · refine ⟨p, ?_, hcp⟩
    obtain ⟨L, hL⟩ := phi_right u p (u i)
    have h2 : L (u l) = r (Fin.succ 0) * L (u j) := by
      rw [← hr, map_add, map_add, map_smul, map_smul, ← hL (u i), phi_self, smul_zero, zero_add,
        map_sum, Finset.sum_eq_zero, add_zero]
      · rfl
      · intro k _; rw [map_smul, ← hL, phi_mem, smul_zero]
    rw [hL, h2, ← hL]
    exact mul_ne_zero hb hp

lemma exists_notMem {m : ℕ} {ι : Type} (u : ι → Space (m + 2))
    (hsp : Submodule.span ℝ (Set.range u) = ⊤) (W : Submodule ℝ (Space (m + 2)))
    (hW : Module.finrank ℝ W < m + 2) : ∃ i, u i ∉ W := by
  by_contra hcon
  push Not at hcon
  have h1 : (⊤ : Submodule ℝ (Space (m + 2))) ≤ W := by
    rw [← hsp, Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hcon i
  rw [top_le_iff.1 h1, finrank_top, Module.finrank_fin_fun] at hW
  exact lt_irrefl _ hW

/-- Planar case: all slots carry point masses. -/
lemma planar_hyp {m : ℕ} {ι : Type} [Fintype ι] (u : ι → Space (m + 2)) (q : Fin m → ι) :
    Hyp (fun i j => |phi u q (u i) (u j)|) := by
  classical
  have hsymm : ∀ i j, |phi u q (u i) (u j)| = |phi u q (u j) (u i)| := fun i j => by
    rw [phi_swap, abs_neg]
  obtain ⟨ξ, hξ⟩ : ∃ ξ : Space (m + 2), ∀ i j, phi u q (u i) (u j) ≠ 0 → phi u q ξ (u j) ≠ 0 := by
    obtain ⟨ξ, hξ⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
      (fun x : {x : ι × ι // phi u q (u x.1) (u x.2) ≠ 0} =>
        (phi_right u q (u x.1.2)).choose)
      (fun x => ⟨u x.1.1, by
        rw [← (phi_right u q (u x.1.2)).choose_spec, phi_swap]; exact neg_ne_zero.2 x.2⟩)
    refine ⟨ξ, fun i j h => ?_⟩
    have := hξ ⟨(i, j), h⟩
    rw [← (phi_right u q (u j)).choose_spec] at this
    rw [phi_swap]; exact neg_ne_zero.2 this
  refine hyp_of_functional _ hsymm (fun i j => abs_nonneg _) (fun i => |phi u q ξ (u i)|)
    (fun i => abs_nonneg _) fun x hx => ?_
  by_cases hall : ∀ j, phi u q ξ (u j) = 0
  · have : ∀ i j, phi u q (u i) (u j) = 0 := fun i j => by
      by_contra h; exact hξ i j h (hall j)
    simp [BF, this]
  push Not at hall
  obtain ⟨j₀, hj₀⟩ := hall
  set A : ι → ℝ := fun i => phi u q ξ (u i) with hA
  set t : ι → ℝ := fun i => phi u q (u i) (u j₀) / (A i * A j₀) with ht
  have hphi : ∀ i j, |phi u q (u i) (u j)| = |A i| * |A j| * |t i - t j| := by
    intro i j
    by_cases hi : A i = 0
    · have : phi u q (u i) (u j) = 0 := by
        by_contra h
        refine hξ j i ?_ hi
        rw [phi_swap]; exact neg_ne_zero.2 h
      rw [this, hi]; simp
    by_cases hj : A j = 0
    · have : phi u q (u i) (u j) = 0 := by
        by_contra h; exact hξ i j h hj
      rw [this, hj]; simp
    have h1 := phi_plucker u q ξ (u j₀) (u i) (u j) hj₀
    have h2 : A j₀ * (A i * A j * (t i - t j)) =
        phi u q (u i) (u j₀) * A j - A i * phi u q (u j) (u j₀) := by
      simp only [ht]
      have : A j₀ ≠ 0 := hj₀
      field_simp
    rw [mul_left_cancel₀ hj₀ (h1.trans h2.symm), abs_mul, abs_mul]
  have h := (abs_kernel (fun i => x i * |A i|) t hx).1
  have : BF (fun i j => |phi u q (u i) (u j)|) x x =
      ∑ i, ∑ j, x i * |A i| * (x j * |A j|) * |t i - t j| := by
    unfold BF
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    show x i * x j * |phi u q (u i) (u j)| = _
    rw [hphi]; ring
  rw [this]; linarith

lemma BF_expand {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → Space (m + 2))
    (c : Fin m → ι → ℝ) (k₀ : Fin m) (x y : ι → ℝ) :
    BF (Mx u c) x y =
      ∑ a, c k₀ a * BF (Mx u (Function.update c k₀ (Pi.single a 1))) x y := by
  unfold BF
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun _ => Finset.univ) (by simp)]
  symm
  rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Eq.symm ?_
  rw [Finset.sum_comm]
  have : ∀ i j, x i * y j * Mx u c i j =
      ∑ a, c k₀ a * (x i * y j * Mx u (Function.update c k₀ (Pi.single a 1)) i j) := by
    intro i j
    rw [Mx_expand u c k₀ i j, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  simp only [this]
  calc _ = ∑ i, ∑ a, ∑ j, c k₀ a * (x i * y j * Mx u (Function.update c k₀ (Pi.single a 1)) i j) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- The mixed form is hyperbolic. -/
lemma mixed_hyp {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → Space (m + 2))
    (hsp : Submodule.span ℝ (Set.range u) = ⊤) (S : Finset (Fin m)) :
    ∀ c : Fin m → ι → ℝ, Good c S → Hyp (Mx u c) := by
  induction S using Finset.induction_on with
  | empty =>
    intro c hc
    choose q hq using fun k => hc.2 k (Finset.notMem_empty k)
    have : Mx u c = fun i j => |phi u q (u i) (u j)| := by
      funext i j
      unfold Mx
      rw [Finset.sum_eq_single q]
      · simp [hq]
      · intro p _ hp
        obtain ⟨k, hk⟩ := Function.ne_iff.1 hp
        rw [Finset.prod_eq_zero (Finset.mem_univ k), mul_zero]
        rw [hq, Pi.single_apply, if_neg hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [this]; exact planar_hyp u q
  | insert k₀ S hk₀ ih =>
    intro c hc
    set T : ι → ι → ι → ℝ := fun a => Mx u (Function.update c k₀ (Pi.single a 1)) with hT
    have hTg := fun a => hc.update hk₀ a
    have hTh : ∀ a, Hyp (T a) := fun a => ih _ (hTg a)
    have hTc : ∀ a i j, T a i j = T a j i := fun a => Mx_comm u _
    have hT0 : ∀ a i j, 0 ≤ T a i j := fun a => Mx_nonneg u _ (hTg a).nonneg
    set p : ι → ℝ := c k₀ with hpdef
    have hp : ∀ i, 0 < p i := hc.1 k₀ (Finset.mem_insert_self _ _)
    have hMc := Mx_comm u c
    have hM0 := Mx_nonneg u c hc.nonneg
    set D : ι → ℝ := fun i => ∑ j, Mx u c i j * p j with hD
    have hslot : ∀ (x : ι → ℝ) a, BF (T a) x p = ∑ j, Mx u c a j * x j := by
      intro x a
      unfold BF
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hMc a i, ← Mx_slot u c k₀ i a, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    refine hyp_of_functional _ hMc hM0 D
      (fun i => Finset.sum_nonneg fun j _ => mul_nonneg (hM0 i j) (hp j).le) ?_
    refine bochner _ hMc hM0 p hp D (fun i => rfl) (fun x => ?_) (fun i i' hi hi' => ?_)
    · rw [BF_expand u c k₀ x x]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (hp a).le
      show BF (T a) x x ≤ (∑ j, Mx u c a j * x j) ^ 2 / D a
      rw [← hslot x a]
      have hDa : D a = BF (T a) p p := (hslot p a).symm
      rw [hDa]
      by_cases hz : BF (T a) p p = 0
      · have := BF_zero _ (hT0 a) p p hp hp hz
        simp [BF, this]
      · have hpos : 0 < BF (T a) p p :=
          lt_of_le_of_ne (BF_nonneg _ (hT0 a) p p (fun i => (hp i).le) fun i => (hp i).le) (Ne.symm hz)
        have h1 := hTh a p hp (fun i => x i + (-(BF (T a) x p) / BF (T a) p p) * p i) (by
          rw [BF_line]; field_simp; ring)
        rw [BF_line_sq _ (hTc a)] at h1
        have h2 : BF (T a) x x + 2 * (-(BF (T a) x p) / BF (T a) p p) * BF (T a) x p +
            (-(BF (T a) x p) / BF (T a) p p) ^ 2 * BF (T a) p p =
            BF (T a) x x - BF (T a) x p ^ 2 / BF (T a) p p := by
          field_simp; ring
        rw [h2] at h1; linarith
    · obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
      obtain ⟨j', -, hj'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi'
      obtain ⟨f, hf, hfc⟩ := (Mx_ne_zero u c hc.nonneg i j).1 (left_ne_zero_of_mul hj)
      obtain ⟨f', hf', hfc'⟩ := (Mx_ne_zero u c hc.nonneg i' j').1 (left_ne_zero_of_mul hj')
      have hff : ∀ k ∉ insert k₀ S, f k = f' k := by
        intro k hk
        obtain ⟨a, ha⟩ := hc.2 k hk
        have h1 := hfc k
        have h2 := hfc' k
        rw [ha, Pi.single_apply] at h1 h2
        have h1' : f k = a := by by_contra h; simp [h] at h1
        have h2' : f' k = a := by by_contra h; simp [h] at h2
        rw [h1', h2']
      let G : Fin (m + 1) → Space (m + 2) :=
        Fin.cons (u i') (fun k => if k = k₀ then u i else u (f k))
      set Z : Submodule ℝ (Space (m + 2)) := Submodule.span ℝ (Set.range G) with hZ
      have hG : ∀ k, G k ∈ Z := fun k => Submodule.subset_span ⟨k, rfl⟩
      have hZfr : Module.finrank ℝ Z < m + 2 := by
        have := finrank_range_le_card (R := ℝ) G
        rw [Set.finrank, Fintype.card_fin] at this
        exact Nat.lt_succ_of_le this
      obtain ⟨l, hl⟩ := exists_notMem u hsp Z hZfr
      have hi'Z : u i' ∈ Z := by simpa [G] using hG 0
      have hiZ : u i ∈ Z := by simpa [G] using hG k₀.succ
      have hfZ : ∀ k ∉ insert k₀ S, u (f k) ∈ Z := by
        intro k hk
        have hne : k ≠ k₀ := fun h => hk (h ▸ Finset.mem_insert_self _ _)
        simpa [G, hne] using hG k.succ
      exact ⟨l, extend_row u c _ hc i j f hf hfc l Z hiZ hfZ hl,
        extend_row u c _ hc i' j' f' hf' hfc' l Z hi'Z (fun k hk => hff k hk ▸ hfZ k hk) hl⟩

/-- A null vector of a mixed form is a null vector of every planar form. -/
lemma mixed_kernel {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → Space (m + 2))
    (hsp : Submodule.span ℝ (Set.range u) = ⊤) (x : ι → ℝ) (S : Finset (Fin m)) :
    ∀ c : Fin m → ι → ℝ, Good c S → (∀ z, BF (Mx u c) x z = 0) →
      ∀ q : Fin m → ι, (∀ k ∉ S, c k = Pi.single (q k) 1) →
        ∀ j, ∑ i, x i * |phi u q (u i) (u j)| = 0 := by
  induction S using Finset.induction_on with
  | empty =>
    intro c hc hx q hq j
    have h := hx (Pi.single j 1)
    unfold BF at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single j]
    · rw [Pi.single_eq_same, mul_one]
      congr 1
      unfold Mx
      rw [Finset.sum_eq_single q]
      · simp [hq]
      · intro p _ hp
        obtain ⟨k, hk⟩ := Function.ne_iff.1 hp
        rw [Finset.prod_eq_zero (Finset.mem_univ k), mul_zero]
        rw [hq k (Finset.notMem_empty k), Pi.single_apply, if_neg hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k _ hk; rw [Pi.single_eq_of_ne hk]; ring
    · intro h; exact absurd (Finset.mem_univ _) h
  | insert k₀ S hk₀ ih =>
    intro c hc hx q hq j
    have hTg := fun a => hc.update hk₀ a
    have hTh := fun a => mixed_hyp u hsp S _ (hTg a)
    have hp : ∀ i, 0 < c k₀ i := hc.1 k₀ (Finset.mem_insert_self _ _)
    have h1 : ∀ a, BF (Mx u (Function.update c k₀ (Pi.single a 1))) x (c k₀) = 0 := by
      intro a
      rw [← hx (Pi.single a 1)]
      unfold BF
      refine Finset.sum_congr rfl fun i _ => ?_
      have e : ∑ j, x i * (Pi.single a 1 : ι → ℝ) j * Mx u c i j = x i * Mx u c i a := by
        rw [Finset.sum_eq_single a (fun k _ hk => by rw [Pi.single_eq_of_ne hk]; ring)
          (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, mul_one]
      rw [e, ← Mx_slot u c k₀ i a, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h2 : ∀ a, BF (Mx u (Function.update c k₀ (Pi.single a 1))) x x ≤ 0 := fun a =>
      hTh a (c k₀) hp x (h1 a)
    have h3 := hx x
    rw [BF_expand u c k₀] at h3
    have h4 := (Finset.sum_eq_zero_iff_of_nonpos fun a _ =>
      mul_nonpos_of_nonneg_of_nonpos (hp a).le (h2 a)).1 h3 (q k₀) (Finset.mem_univ _)
    have h5 := (mul_eq_zero.1 h4).resolve_left (hp _).ne'
    refine ih _ (hTg (q k₀)) (fun z => hyp_kernel _ (Mx_comm u _)
      (Mx_nonneg u _ (hTg (q k₀)).nonneg) (hTh (q k₀)) (c k₀) hp x (h1 _) h5 z) q
      (fun k hk => ?_) j
    by_cases hne : k = k₀
    · subst hne; exact Function.update_self _ _ _
    · rw [Function.update_of_ne hne]
      exact hq k fun h' => (Finset.mem_insert.1 h').elim hne hk

/-- Null vectors of all planar forms vanish: descent on flats. -/
lemma abs_descent {m : ℕ} {ι : Type} [Fintype ι] (u : ι → Space (m + 2))
    (hsp : Submodule.span ℝ (Set.range u) = ⊤) (x : ι → ℝ)
    (hbase : ∀ (q : Fin m → ι) j, ∑ i, x i * |phi u q (u i) (u j)| = 0) :
    ∀ r : ℕ, r ≤ m + 1 → ∀ W : Submodule ℝ (Space (m + 2)),
      Submodule.span ℝ {v | v ∈ Set.range u ∧ v ∈ W} = W →
      Module.finrank ℝ W + r = m + 2 → ∀ l : Space (m + 2) →ₗ[ℝ] ℝ,
      Module.finrank ℝ (Submodule.span ℝ {v | v ∈ Set.range u ∧ v ∈ W ∧ l v = 0}) + 1 =
        Module.finrank ℝ W → ∀ T : Finset ι, (∀ i, i ∈ T ↔ u i ∈ W) →
      ∑ i ∈ T, x i * |l (u i)| = 0 := by
  classical
  intro r
  induction r with
  | zero =>
    intro _ W hW hfr l hl T hT
    obtain ⟨f, hf, hfs, hfl⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ
      {v | v ∈ Set.range u ∧ v ∈ W ∧ l v = 0}
    have hfr' : Module.finrank ℝ
        (Submodule.span ℝ {v | v ∈ Set.range u ∧ v ∈ W ∧ l v = 0}) = m + 1 := by omega
    have hf' : ∀ k, ∃ i, u i = f k := fun k => (hf k).1
    choose q' hq' using hf'
    set q : Fin (m + 1) → ι := fun k => q' (Fin.cast hfr'.symm k) with hq
    have hqi : LinearIndependent ℝ (fun k => u (q k)) := by
      have hcomp : (fun k => u (q k)) = f ∘ Fin.cast hfr'.symm := by
        funext k; simp [hq, hq']
      rw [hcomp]; exact hfl.comp _ (Fin.cast_injective _)
    have hql : ∀ k, l (u (q k)) = 0 := fun k => by
      simp only [hq, hq']; exact (hf _).2.2
    have hWtop : W = ⊤ := Submodule.eq_top_of_finrank_eq (by
      rw [Module.finrank_fin_fun]; omega)
    obtain ⟨i₁, hi₁⟩ := exists_notMem u hsp (Submodule.span ℝ (Set.range fun k => u (q k))) (by
      have := finrank_range_le_card (R := ℝ) (fun k => u (q k))
      rw [Set.finrank, Fintype.card_fin] at this
      exact Nat.lt_succ_of_le this)
    set p : Fin m → ι := fun k => q k.succ with hp
    have hqc : (Fin.cons (u (q 0)) (fun k => u (p k)) : Fin (m + 1) → Space (m + 2)) =
        fun k => u (q k) := by
      funext k; refine Fin.cases ?_ (fun k => ?_) k <;> simp [hp]
    have hli : LinearIndependent ℝ (Fin.cons (u i₁) (fun k => u (q k)) :
        Fin (m + 2) → Space (m + 2)) := linearIndependent_finCons.2 ⟨hqi, hi₁⟩
    have hphi1 : phi u p (u i₁) (u (q 0)) ≠ 0 := by
      rw [phi_indep, hqc]; exact hli
    have htop := hli.span_eq_top_of_card_eq_finrank' (by simp)
    obtain ⟨L, hL⟩ := phi_right u p (u (q 0))
    have hL' : ∀ v, phi u p v (u (q 0)) = -L v := fun v => by rw [phi_swap, hL]
    have hLq : ∀ k, L (u (q k)) = 0 := by
      intro k
      rw [← hL]
      refine Fin.cases (phi_self u p _) (fun k => phi_mem u p _ k) k
    have hprop : ∀ v, L v * l (u i₁) = L (u i₁) * l v := by
      intro v
      have hv : v ∈ Submodule.span ℝ (Set.range (Fin.cons (u i₁) (fun k => u (q k)) :
        Fin (m + 2) → Space (m + 2))) := by rw [htop]; trivial
      obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hv
      rw [Fin.sum_univ_succ] at hr
      simp only [Fin.cons_zero, Fin.cons_succ] at hr
      have h1 : L v = r 0 * L (u i₁) := by
        rw [← hr, map_add, map_sum, map_smul, Finset.sum_eq_zero, add_zero]; · rfl
        intro k _; rw [map_smul, hLq, smul_zero]
      have h2 : l v = r 0 * l (u i₁) := by
        rw [← hr, map_add, map_sum, map_smul, Finset.sum_eq_zero, add_zero]; · rfl
        intro k _; rw [map_smul, hql, smul_zero]
      rw [h1, h2]; ring
    have hTu : T = Finset.univ := by ext i; simp [hT, hWtop]
    rw [hTu]
    have hLne : L (u i₁) ≠ 0 := by
      intro h; apply hphi1; rw [hL', h, neg_zero]
    have h1 : |L (u i₁)| * ∑ i, x i * |l (u i)| = |l (u i₁)| * ∑ i, x i * |phi u p (u i) (u (q 0))| := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h2 : |L (u i)| * |l (u i₁)| = |L (u i₁)| * |l (u i)| := by
        rw [← abs_mul, ← abs_mul, hprop]
      rw [hL', abs_neg]
      linear_combination (-(x i)) * h2
    rw [hbase, mul_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_left (abs_ne_zero.2 hLne)
  | succ r ih =>
    intro hr V hV hfr μ hμ T hT
    set U := Submodule.span ℝ {v | v ∈ Set.range u ∧ v ∈ V ∧ μ v = 0} with hU
    have hUV : U ≤ V := Submodule.span_le.2 fun v hv => hv.2.1
    have hUμ : ∀ v ∈ U, μ v = 0 := by
      have : U ≤ LinearMap.ker μ := Submodule.span_le.2 fun v hv => hv.2.2
      exact fun v hv => this hv
    obtain ⟨i₀, hi₀⟩ := exists_notMem u hsp V (by omega)
    set W := V ⊔ Submodule.span ℝ {u i₀} with hW
    have hVW : V ≤ W := le_sup_left
    have hi₀W : u i₀ ∈ W := (le_sup_right : _ ≤ W) (Submodule.mem_span_singleton_self _)
    have hWfr : Module.finrank ℝ W = Module.finrank ℝ V + 1 := by
      have h1 := Submodule.finrank_add_le_finrank_add_finrank V (Submodule.span ℝ {u i₀})
      have h2 : Module.finrank ℝ (Submodule.span ℝ {u i₀}) ≤ 1 := by
        simpa using finrank_span_le_card (R := ℝ) ({u i₀} : Set (Space (m + 2)))
      have h3 := Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_of_ne hVW fun h => hi₀ (h ▸ hi₀W))
      have h1' : Module.finrank ℝ W ≤ Module.finrank ℝ V + Module.finrank ℝ (Submodule.span ℝ {u i₀}) := h1
      omega
    have hWspan : Submodule.span ℝ {v | v ∈ Set.range u ∧ v ∈ W} = W := by
      apply le_antisymm
      · rw [Submodule.span_le]; exact fun v hv => hv.2
      · refine sup_le ?_ ?_
        · conv_lhs => rw [← hV]
          exact Submodule.span_mono fun v hv => ⟨hv.1, hVW hv.2⟩
        · rw [Submodule.span_singleton_le_iff_mem]
          exact Submodule.subset_span ⟨⟨i₀, rfl⟩, hi₀W⟩
    obtain ⟨B, hB0, hBV⟩ : ∃ B : Space (m + 2) →ₗ[ℝ] ℝ, B (u i₀) ≠ 0 ∧ ∀ v ∈ V, B v = 0 := by
      obtain ⟨B, h1, h2⟩ := Submodule.exists_le_ker_of_notMem hi₀
      exact ⟨B, h1, fun v hv => h2 hv⟩
    have hBW : ∀ v ∈ W, B v = 0 → v ∈ V := by
      intro v hv hBv
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
      obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hb
      rw [map_add, hBV a ha, zero_add, map_smul, smul_eq_mul] at hBv
      rw [(mul_eq_zero.1 hBv).resolve_right hB0, zero_smul, add_zero]; exact ha
    obtain ⟨ε, hε⟩ := Infinite.exists_notMem_finset
      (Finset.univ.image fun k : ι => -μ (u k) / B (u k))
    set A : Space (m + 2) →ₗ[ℝ] ℝ := μ + ε • B with hA
    have hAv : ∀ v, A v = μ v + ε * B v := fun v => rfl
    have hAW : ∀ k, u k ∈ W → A (u k) = 0 → u k ∈ U := by
      intro k hk hAk
      rw [hAv] at hAk
      by_cases hBk : B (u k) = 0
      · rw [hBk, mul_zero, add_zero] at hAk
        exact Submodule.subset_span ⟨⟨k, rfl⟩, hBW _ hk hBk, hAk⟩
      · exfalso
        apply hε
        refine Finset.mem_image.2 ⟨k, Finset.mem_univ k, ?_⟩
        rw [div_eq_iff hBk]; linarith
    have hAU : ∀ v ∈ U, A v = 0 := fun v hv => by
      rw [hAv, hUμ v hv, hBV v (hUV hv)]; ring
    obtain ⟨k₀, hk₀V, hk₀μ⟩ : ∃ k, u k ∈ V ∧ μ (u k) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have : V ≤ U := by
        conv_lhs => rw [← hV]
        rw [Submodule.span_le]
        rintro _ ⟨⟨k, rfl⟩, hk⟩
        exact Submodule.subset_span ⟨⟨k, rfl⟩, hk, hcon k hk⟩
      have := Submodule.finrank_mono this
      omega
    have hAk₀ : A (u k₀) ≠ 0 := by rw [hAv, hBV _ hk₀V, mul_zero, add_zero]; exact hk₀μ
    have hAi₀ : A (u i₀) ≠ 0 := fun h => hi₀ (hUV (hAW i₀ hi₀W h))
    -- the claim one level up for the functional vanishing on `U` and `u j`
    have hup : ∀ j, u j ∈ W → A (u j) ≠ 0 →
        ∑ i with u i ∈ W, x i * |A (u j) * B (u i) - B (u j) * A (u i)| = 0 := by
      intro j hj hAj
      have hF : ∀ v, (A (u j) • B - B (u j) • A) v = A (u j) * B v - B (u j) * A v := fun v => rfl
      have := ih (by omega) W hWspan (by omega) (A (u j) • B - B (u j) • A) ?_
        (Finset.univ.filter fun i => u i ∈ W) (by simp)
      · simpa only [hF] using this
      set Y := Submodule.span ℝ
        {v | v ∈ Set.range u ∧ v ∈ W ∧ (A (u j) • B - B (u j) • A) v = 0} with hY
      have hUY : U ≤ Y := by
        rw [hU, Submodule.span_le]
        rintro v ⟨hv1, hv2, hv3⟩
        refine Submodule.subset_span ⟨hv1, hVW hv2, ?_⟩
        rw [hF, hAv v, hv3, hBV v hv2]; ring
      have hjY : u j ∈ Y := Submodule.subset_span ⟨⟨j, rfl⟩, hj, by rw [hF]; ring⟩
      have h1 := Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_of_ne hUY fun h => hAj (hAU _ (h ▸ hjY)))
      have hYW : Y ≤ W := Submodule.span_le.2 fun v hv => hv.2.1
      have hYk : ∀ v ∈ Y, A (u j) * B v - B (u j) * A v = 0 := by
        have : Y ≤ LinearMap.ker (A (u j) • B - B (u j) • A) :=
          Submodule.span_le.2 fun v hv => hv.2.2
        exact fun v hv => this hv
      have h2 := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hYW fun h => by
        have e1 := hYk (u k₀) (h ▸ hVW hk₀V)
        have e2 := hYk (u i₀) (h ▸ hi₀W)
        rw [hBV _ hk₀V, mul_zero, zero_sub, neg_eq_zero] at e1
        have e3 := (mul_eq_zero.1 e1).resolve_right hAk₀
        rw [e3, zero_mul, sub_zero] at e2
        exact (mul_ne_zero hAj hB0) e2)
      omega
    set t : ι → ℝ := fun k => B (u k) / A (u k) with ht
    set X : ι → ℝ := fun k => if u k ∈ W then x k * |A (u k)| else 0 with hX
    have hXz : ∀ k, ¬ (u k ∈ W ∧ A (u k) ≠ 0) → X k = 0 := by
      intro k hk
      simp only [hX]
      split_ifs with h
      · have : A (u k) = 0 := by by_contra h'; exact hk ⟨h, h'⟩
        rw [this]; simp
      · rfl
    have hFz : ∀ j, u j ∈ W → A (u j) ≠ 0 → ∑ k, X k * |t k - t j| = 0 := by
      intro j hj hAj
      have h1 := hup j hj hAj
      rw [Finset.sum_filter] at h1
      have h2 : |A (u j)| * ∑ k, X k * |t k - t j| = 0 := by
        rw [← h1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : u k ∈ W
        · simp only [hX, if_pos hk]
          by_cases hAk : A (u k) = 0
          · have hUk := hAW k hk hAk
            rw [hAk, hBV _ (hUV hUk)]; simp
          · have h3 : A (u j) * B (u k) - B (u j) * A (u k) =
                A (u j) * A (u k) * (t k - t j) := by
              simp only [ht]; field_simp
            rw [h3, abs_mul, abs_mul]; ring
        · simp only [hX, if_neg hk]; ring
      exact (mul_eq_zero.1 h2).resolve_left (abs_ne_zero.2 hAj)
    set S : Finset ι := Finset.univ.filter fun k => u k ∈ W ∧ A (u k) ≠ 0 with hS
    have hSm : ∀ k, k ∈ S ↔ u k ∈ W ∧ A (u k) ≠ 0 := fun k => by simp [hS]
    have hi₀S : i₀ ∈ S := (hSm _).2 ⟨hi₀W, hAi₀⟩
    have hk₀S : k₀ ∈ S := (hSm _).2 ⟨hVW hk₀V, hAk₀⟩
    obtain ⟨a, haS, ha⟩ := S.exists_min_image t ⟨i₀, hi₀S⟩
    obtain ⟨b, hbS, hb⟩ := S.exists_max_image t ⟨i₀, hi₀S⟩
    have hti : t i₀ ≠ t k₀ := by
      simp only [ht]
      rw [hBV _ hk₀V, zero_div]
      exact div_ne_zero hB0 hAi₀
    have hab : t a < t b := by
      rcases lt_or_gt_of_ne hti with h | h
      · exact (ha _ hi₀S).trans_lt (h.trans_le (hb _ hk₀S))
      · exact (ha _ hk₀S).trans_lt (h.trans_le (hb _ hi₀S))
    have hXsum : ∑ k, X k = 0 := by
      have h1 := hFz a ((hSm a).1 haS).1 ((hSm a).1 haS).2
      have h2 := hFz b ((hSm b).1 hbS).1 ((hSm b).1 hbS).2
      have h3 : (∑ k, X k) * (t b - t a) = 0 := by
        rw [Finset.sum_mul, ← add_zero (0 : ℝ)]
        nth_rewrite 1 [← h1]
        rw [← h2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k ∈ S
        · rw [abs_of_nonneg (by linarith [ha k hk]), abs_of_nonpos (by linarith [hb k hk])]; ring
        · rw [hXz k fun h => hk ((hSm k).2 h)]; ring
      exact (mul_eq_zero.1 h3).resolve_right (by linarith)
    have hquad : ∑ i, ∑ j, X i * X j * |t i - t j| = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : u j ∈ W ∧ A (u j) ≠ 0
      · have := hFz j hj.1 hj.2
        calc ∑ i, X i * X j * |t i - t j| = X j * ∑ i, X i * |t i - t j| := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
          _ = 0 := by rw [this, mul_zero]
      · exact Finset.sum_eq_zero fun i _ => by rw [hXz j hj]; ring
    have hcl := (abs_kernel X t hXsum).2 (by rw [hquad, neg_zero]) 0
    rw [← hcl]
    refine Finset.sum_subset_zero_on_sdiff ?_ ?_ ?_
    · intro k hk
      have hkV := (hT k).1 hk
      simp [ht, hBV _ hkV]
    · intro k hk
      rw [Finset.mem_sdiff, Finset.mem_filter, hT] at hk
      apply hXz
      rintro ⟨hkW, hAk⟩
      have : B (u k) / A (u k) = 0 := hk.1.2
      exact hk.2 (hBW _ hkW ((div_eq_zero_iff.1 this).resolve_right hAk))
    · intro k hk
      have hkV := (hT k).1 hk
      simp only [hX, if_pos (hVW hkV)]
      rw [hAv, hBV _ hkV, mul_zero, add_zero]

/-- The finite Alexandrov-Fenchel inequality with equality case. -/
lemma even_part (m : ℕ) (ι : Type) [Fintype ι] (u : ι → Space (m + 2))
    (hind : ∀ i j, i ≠ j → LinearIndependent ℝ ![u i, u j])
    (hsp : Submodule.span ℝ (Set.range u) = ⊤)
    (c₀ : ι → ℝ) (c : Fin m → ι → ℝ) (hc₀ : ∀ i, 0 < c₀ i) (hc : ∀ k i, 0 < c k i) (e : ι → ℝ)
    (h0 : ∑ f : Fin (m + 2) → ι, |(rows u f).det| *
        (e (f 0) * (c₀ (f 1) * ∏ k : Fin m, c k (f k.succ.succ))) = 0) :
      ∑ f : Fin (m + 2) → ι, |(rows u f).det| *
        (e (f 0) * (e (f 1) * ∏ k : Fin m, c k (f k.succ.succ))) ≤ 0 ∧
      (∑ f : Fin (m + 2) → ι, |(rows u f).det| *
        (e (f 0) * (e (f 1) * ∏ k : Fin m, c k (f k.succ.succ))) = 0 → e = 0) := by
  classical
  have hBF : ∀ x y : ι → ℝ, ∑ f : Fin (m + 2) → ι, |(rows u f).det| *
        (x (f 0) * (y (f 1) * ∏ k : Fin m, c k (f k.succ.succ))) = BF (Mx u c) x y := by
    intro x y
    rw [sum_cons2, Finset.sum_comm]
    unfold BF Mx
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hrow : rows u (Fin.cons i (Fin.cons j p : Fin (m + 1) → ι)) =
        Matrix.of (Fin.cons (u i) (Fin.cons (u j) (fun k => u (p k)) :
          Fin (m + 1) → Space (m + 2)) : Fin (m + 2) → Space (m + 2)) := by
      ext a b
      refine Fin.cases ?_ (fun a => Fin.cases ?_ (fun a => ?_) a) a <;> simp [rows]
    have hd : (rows u (Fin.cons i (Fin.cons j p : Fin (m + 1) → ι))).det = phi u p (u i) (u j) := by
      rw [hrow]; rfl
    have e1 : (Fin.cons i (Fin.cons j p : Fin (m + 1) → ι) : Fin (m + 2) → ι) 1 = j := by
      rw [← Fin.succ_zero_eq_one]; simp
    rw [hd, e1]
    simp only [Fin.cons_zero, Fin.cons_succ]
    ring
  rw [hBF] at h0
  rw [hBF]
  have hgood : Good c Finset.univ := ⟨fun k _ => hc k, fun k hk => absurd (Finset.mem_univ k) hk⟩
  have hH := mixed_hyp u hsp Finset.univ c hgood
  refine ⟨hH c₀ hc₀ e h0, fun hz => ?_⟩
  have hker := hyp_kernel _ (Mx_comm u c) (Mx_nonneg u c hgood.nonneg) hH c₀ hc₀ e h0 hz
  have hbase : ∀ (q : Fin m → ι) j, ∑ i, e i * |phi u q (u i) (u j)| = 0 := fun q j =>
    mixed_kernel u hsp e Finset.univ c hgood hker q
      (fun k hk => absurd (Finset.mem_univ k) hk) j
  funext i
  have hne : u i ≠ 0 := by
    by_cases h : ∃ j, i ≠ j
    · obtain ⟨j, hj⟩ := h
      exact (hind i j hj).ne_zero 0
    · push Not at h
      intro h0
      have h1 : (⊤ : Submodule ℝ (Space (m + 2))) ≤ ⊥ := by
        rw [← hsp, Submodule.span_le]; rintro _ ⟨j, rfl⟩; rw [← h j, h0]; exact Submodule.zero_mem _
      have h2 := congrArg (fun W : Submodule ℝ (Space (m + 2)) => Module.finrank ℝ W) (le_bot_iff.1 h1)
      simp at h2
  obtain ⟨l, hl, -⟩ := Submodule.exists_le_ker_of_notMem
    (p := (⊥ : Submodule ℝ (Space (m + 2)))) (v := u i) (by simpa using hne)
  have hempty : Submodule.span ℝ {v | v ∈ Set.range u ∧ v ∈ Submodule.span ℝ {u i} ∧ l v = 0} = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro v ⟨-, hv, hlv⟩
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hv
    rw [map_smul, smul_eq_mul] at hlv
    rw [(mul_eq_zero.1 hlv).resolve_right hl, zero_smul]
  have h := abs_descent u hsp e hbase (m + 1) le_rfl (Submodule.span ℝ {u i}) (by
      apply le_antisymm
      · rw [Submodule.span_le]; exact fun v hv => hv.2
      · exact Submodule.span_mono (by
          rintro _ rfl; exact ⟨⟨i, rfl⟩, Submodule.mem_span_singleton_self _⟩))
    (by rw [finrank_span_singleton hne]; omega) l
    (by rw [hempty, finrank_bot, finrank_span_singleton hne]) {i} (fun j => by
      rw [Finset.mem_singleton]
      constructor
      · rintro rfl; exact Submodule.mem_span_singleton_self _
      · intro hj
        by_contra hne'
        obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hj
        exact ((LinearIndependent.pair_iff' hne).1 (hind i j (Ne.symm hne'))) r hr)
  rw [Finset.sum_singleton] at h
  exact (mul_eq_zero.1 h).resolve_right (abs_ne_zero.2 hl)

end OMA.P_arxiv_2504_16678_R1_H3_R1_H3_R1_H4

theorem OMA.solution : OMA.R_arxiv_2504_16678_R1_H3_R1_H3_R1.H4 := by
  intro m ι _ u hind hsp c₀ c hc₀ hc e h0
  exact OMA.P_arxiv_2504_16678_R1_H3_R1_H3_R1_H4.even_part m ι u hind hsp c₀ c hc₀ hc e h0
