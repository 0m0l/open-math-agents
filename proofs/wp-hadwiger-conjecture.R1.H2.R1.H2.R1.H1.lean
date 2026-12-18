import OMAReductions.R_wp_hadwiger_conjecture_R1_H2_R1_H2_R1

/-!
For the tetrahedral case, remove a fixed mass at a vertex.
For a pyramid or prism, choose a vertex by comparing coordinates
with one quarter and rescale the residual point by four thirds.
-/

namespace PolyhedralCovers

open OMA.S_wp_hadwiger_conjecture

variable {n m : ℕ}

private lemma cover {ι : Type} [Fintype ι] {K : Set (Fin n → ℝ)}
    (hcard : Fintype.card ι ≤ m) {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (v : ι → Fin n → ℝ)
    (h : ∀ x ∈ K, ∃ i, ∃ y ∈ K, r • y + v i = x) : CoveredBy K m := by
  classical
  let e : ι ↪ Fin m := (Function.Embedding.nonempty_of_card_le (by simpa using hcard)).some
  refine ⟨fun _ => r, Function.extend e v 0, fun _ => ⟨hr, hr'⟩, ?_⟩
  intro x hx
  obtain ⟨i, y, hy, he⟩ := h x hx
  refine Set.mem_iUnion.mpr ⟨e i, y, hy, ?_⟩
  simpa only [e.injective.extend_apply] using he

private lemma affine {K : Set (Fin n → ℝ)} (f : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ))
    (h : CoveredBy K m) : CoveredBy (f '' K) m := by
  obtain ⟨s, v, hs, hcov⟩ := h
  refine ⟨s, fun i => f (v i) - s i • f 0, hs, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨i, y, hy, he⟩ := Set.mem_iUnion.mp (hcov hx)
  refine Set.mem_iUnion.mpr ⟨i, f y, ⟨y, hy, rfl⟩, ?_⟩
  have hf (u z : Fin n → ℝ) : f (u + z) = f.linear u + f z := f.map_vadd z u
  change s i • y + v i = x at he
  dsimp only
  rw [← he, hf, map_smul, show f y = f.linear y + f 0 by simpa using hf y 0, smul_add]
  abel

private lemma hull (F : Finset (Fin n → ℝ)) (hc : F.card ≤ m) (hne : F.Nonempty) :
    CoveredBy (convexHull ℝ (F : Set (Fin n → ℝ))) m := by
  classical
  let a : ℝ := 1 / (F.card + 1 : ℝ)
  have ha : 0 < a := by unfold a; positivity
  have hp : 0 < (F.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  have hr : 0 < 1 - a := sub_pos.mpr ((div_lt_one (by positivity : 0 < (F.card : ℝ) + 1)).mpr
    (by linarith))
  apply cover (ι := ↥F) (by simpa using hc) hr (by linarith) (fun i => a • i.val)
  intro x hx
  obtain ⟨w, hw, hw1, hwx⟩ := Finset.mem_convexHull.mp hx
  have hle : ∑ _i ∈ F, a ≤ ∑ i ∈ F, w i := by
    rw [hw1, Finset.sum_const, nsmul_eq_mul]
    unfold a
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨j, hj, hjw⟩ := Finset.exists_le_of_sum_le hne hle
  let u (i : Fin n → ℝ) := (w i - if i = j then a else 0) / (1 - a)
  have hu (i) (hi : i ∈ F) : 0 ≤ u i := by
    apply div_nonneg _ hr.le
    split_ifs with h
    · subst i
      exact sub_nonneg.mpr hjw
    · simpa using hw i hi
  have hu1 : ∑ i ∈ F, u i = 1 := by
    unfold u
    rw [← Finset.sum_div, Finset.sum_sub_distrib, hw1]
    simp [hj, hr.ne']
  refine ⟨⟨j, hj⟩, ∑ i ∈ F, u i • i,
    (convex_convexHull ℝ (F : Set (Fin n → ℝ))).sum_mem hu hu1
      (fun i hi => subset_convexHull ℝ _ hi), ?_⟩
  simp only [Finset.centerMass, hw1, inv_one, one_smul, id_eq] at hwx
  have he (i : Fin n → ℝ) :
      (1 - a) • u i • i = w i • i - if i = j then a • i else 0 := by
    rw [smul_smul, show (1 - a) * u i = w i - (if i = j then a else 0) by
      unfold u; exact mul_div_cancel₀ _ hr.ne', sub_smul, ite_smul, zero_smul]
  rw [Finset.smul_sum]
  simp_rw [he]
  rw [Finset.sum_sub_distrib, hwx]
  simp [hj]


private lemma quarters {ι : Type} [Fintype ι] {K : Set (Fin 3 → ℝ)}
    (hc : Fintype.card ι ≤ 7) (v : ι → Fin 3 → ℝ)
    (h : ∀ x ∈ K, ∃ i, (fun j => (4 * x j - v i j) / 3) ∈ K) :
    CoveredBy K 7 := by
  apply cover hc (show (0 : ℝ) < 3 / 4 by norm_num) (by norm_num)
    (fun i => (1 / 4 : ℝ) • v i)
  intro x hx
  obtain ⟨i, hi⟩ := h x hx
  refine ⟨i, _, hi, ?_⟩
  ext j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma interval (x t : ℝ) (hx : 0 ≤ x) (ht : x ≤ t) (hl : 1 / 2 ≤ t) :
    ∃ b : Bool, 0 ≤ (4 * x - (if b then 1 else 0)) / 3 ∧
      (4 * x - (if b then 1 else 0)) / 3 ≤ (4 * t - 1) / 3 := by
  by_cases h : 1 ≤ 4 * x
  · exact ⟨true, by simp only [↓reduceIte]; constructor <;> linarith⟩
  · exact ⟨false, by simp only [↓reduceIte, Bool.false_eq_true]; constructor <;> linarith⟩

private lemma pyramid :
    CoveredBy {x : Fin 3 → ℝ | 0 ≤ x 2 ∧ x 2 ≤ 1 ∧
      0 ≤ x 0 ∧ x 0 ≤ 1 - x 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 - x 2} 7 := by
  let v : Option (Bool × Bool) → Fin 3 → ℝ
    | none => ![0, 0, 1]
    | some (b,c) => ![if b then 1 else 0, if c then 1 else 0, 0]
  apply quarters (by simp) v
  rintro x ⟨hz, hz', hx, hx', hy, hy'⟩
  by_cases h : 1 ≤ 4 * x 2
  · refine ⟨none, ?_⟩
    simp [v]
    (repeat' apply And.intro) <;> linarith
  · have ht : 1 / 2 ≤ 1 - x 2 := by linarith
    obtain ⟨b, hb, hb'⟩ := interval _ _ hx hx' ht
    obtain ⟨c, hc, hc'⟩ := interval _ _ hy hy' ht
    refine ⟨some (b,c), ?_⟩
    simp [v]
    (repeat' apply And.intro) <;> linarith

private lemma prism :
    CoveredBy {x : Fin 3 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 ∧
      0 ≤ x 2 ∧ x 2 ≤ 1} 7 := by
  let v : (Option Bool × Bool) → Fin 3 → ℝ
    | (none,b) => ![0, 0, if b then 1 else 0]
    | (some false,b) => ![1, 0, if b then 1 else 0]
    | (some true,b) => ![0, 1, if b then 1 else 0]
  apply quarters (by simp) v
  rintro x ⟨hx, hy, hxy, hz, hz'⟩
  obtain ⟨b, hb, hb'⟩ := interval _ _ hz hz' (by norm_num)
  by_cases h : 1 ≤ 4 * x 0
  · refine ⟨(some false,b), ?_⟩
    simp [v]
    (repeat' apply And.intro) <;> linarith
  by_cases h' : 1 ≤ 4 * x 1
  · refine ⟨(some true,b), ?_⟩
    simp [v]
    (repeat' apply And.intro) <;> linarith
  · refine ⟨(none,b), ?_⟩
    simp [v]
    (repeat' apply And.intro) <;> linarith

end PolyhedralCovers

open PolyhedralCovers

theorem OMA.solution : OMA.R_wp_hadwiger_conjecture_R1_H2_R1_H2_R1.H1 := by
  classical
  rintro K (⟨p, rfl⟩ | ⟨f, rfl⟩ | ⟨f, rfl⟩)
  · let F := Finset.univ.image p
    have he : (F : Set (Fin 3 → ℝ)) = Set.range p := by simp [F]
    rw [← he]
    exact hull F (Finset.card_image_le.trans (by simp)) (Finset.univ_nonempty.image p)
  · exact affine f pyramid
  · exact affine f prism
