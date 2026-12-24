import OMAReductions.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
The Hodge form depends only on the density. The top product at a generic point ξ is a sum over
pairs (P, S) of k-tuples of rays with ξ in the open cone of (P, S). Fix S and group the tuples P by
their span F. The projection of ξ to F along the span of S is a generic point η of F, and the group
is a constant times the density at η on F.
-/

namespace OMA.P_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1

open OMA.S_arxiv_2504_16678

/-- The matrix with rows u (f i). -/
def rows {n : ℕ} {ι : Type} (u : ι → Space n) (f : Fin n → ι) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i => u (f i)

/-- The sign of the coordinate of ξ at u (f i) in the basis u ∘ f (Cramer rule). -/
noncomputable def vsign {n : ℕ} {ι : Type} (u : ι → Space n) (ξ : Space n) (f : Fin n → ι)
    (i : Fin n) : ℝ :=
  Real.sign (((rows u f).updateRow i ξ).det * (rows u f).det)

/-- ξ lies in no hyperplane spanned by members of the family. -/
def generic {n : ℕ} {ι : Type} (u : ι → Space n) (ξ : Space n) : Prop :=
  ∀ (f : Fin n → ι) (i : Fin n), (rows u f).det ≠ 0 → ((rows u f).updateRow i ξ).det ≠ 0

/-- The top product of the masses in the list l (of length n), evaluated at ξ. -/
noncomputable def topProduct {n : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n) (ξ : Space n)
    (l : List (Space n → ℝ)) : ℝ :=
  ∑ f : Fin n → ι, |(rows u f).det| *
    ∏ i : Fin n, (l.getD i.val 0) (vsign u ξ f i • u (f i))

/-- The two rays on the line of u i. -/
def ray {n : ℕ} {ι : Type} (u : ι → Space n) (p : ι × Bool) : Space n :=
  if p.2 then u p.1 else -u p.1

open Classical in
/-- The density at η of the product of the masses in the list l on the flat F. -/
noncomputable def density {n : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n)
    (F : Submodule ℝ (Space n)) (η : Space n) (l : List (Space n → ℝ)) : ℝ :=
  ∑ f : Fin l.length → ι × Bool,
    if Submodule.span ℝ (Set.range fun i => ray u (f i)) = F ∧
        ∃ t : Fin l.length → ℝ, (∀ i, 0 < t i) ∧ η = ∑ i, t i • ray u (f i) then
      Real.sqrt (Matrix.det (Matrix.of fun i j => dot (ray u (f i)) (ray u (f j)))) *
        ∏ i, l.get i (ray u (f i))
    else 0

/-- The density of x * tail is zero at every generic point of every flat of the right
dimension. -/
def cycleZero {n k : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n)
    (x : List (ℝ × (Fin k → Space n → ℝ))) (tail : List (Space n → ℝ)) : Prop :=
  ∀ F : Submodule ℝ (Space n), Module.finrank ℝ F = k + tail.length →
    ∀ η ∈ F, (∀ T : Set ι, Submodule.span ℝ (u '' T) < F → η ∉ Submodule.span ℝ (u '' T)) →
      (x.map fun a => a.1 * density u F η (List.ofFn a.2 ++ tail)).sum = 0

/-- The Hodge value of a combination of products of masses. -/
noncomputable def massHodge {n k : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n) (ξ : Space n)
    (x : List (ℝ × (Fin k → Space n → ℝ))) (tail : List (Space n → ℝ)) : ℝ :=
  (x.map fun a => (x.map fun b => (-1 : ℝ) ^ k * a.1 * b.1 *
    topProduct u ξ ((List.ofFn a.2).map (fun w v => w (-v)) ++ (List.ofFn b.2 ++ tail))).sum).sum

/-- The density of the class x * tail at the point η of the flat F. -/
noncomputable def classDensity {n k : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n)
    (F : Submodule ℝ (Space n)) (η : Space n) (x : List (ℝ × (Fin k → Space n → ℝ)))
    (tail : List (Space n → ℝ)) : ℝ :=
  (x.map fun a => a.1 * density u F η (List.ofFn a.2 ++ tail)).sum

/-- The bilinear Hodge form. -/
noncomputable def form {n k : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n) (ξ : Space n)
    (x y : List (ℝ × (Fin k → Space n → ℝ))) : ℝ :=
  (x.map fun a => (y.map fun b => (-1 : ℝ) ^ k * a.1 * b.1 *
    topProduct u ξ ((List.ofFn a.2).map (fun w v => w (-v)) ++ (List.ofFn b.2 ++ []))).sum).sum

/-! ### Reflection of densities -/

lemma ray_not {n : ℕ} {ι : Type} (u : ι → Space n) (p : ι × Bool) :
    ray u (p.1, !p.2) = -ray u p := by
  rcases p with ⟨i, b⟩
  cases b <;> simp [ray]

lemma dot_neg_neg {n : ℕ} (a b : Space n) : dot (-a) (-b) = dot a b := by
  simp [dot]

/-- The density as a function of a tuple of masses. -/
noncomputable def densF {n r : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n)
    (F : Submodule ℝ (Space n)) (η : Space n) (g : Fin r → Space n → ℝ) : ℝ := by
  classical
  exact ∑ f : Fin r → ι × Bool,
    if Submodule.span ℝ (Set.range fun i => ray u (f i)) = F ∧
        ∃ t : Fin r → ℝ, (∀ i, 0 < t i) ∧ η = ∑ i, t i • ray u (f i) then
      Real.sqrt (Matrix.det (Matrix.of fun i j => dot (ray u (f i)) (ray u (f j)))) *
        ∏ i, g i (ray u (f i))
    else 0

lemma density_eq_densF {n r : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n)
    (F : Submodule ℝ (Space n)) (η : Space n) (l : List (Space n → ℝ)) (h : r = l.length) :
    density u F η l = densF u F η (fun i : Fin r => l.get (Fin.cast h i)) := by
  subst h
  unfold density densF
  refine Finset.sum_congr rfl fun f _ => ?_
  congr 1

lemma densF_neg {n r : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n)
    (F : Submodule ℝ (Space n)) (η : Space n) (g g' : Fin r → Space n → ℝ)
    (h : ∀ i p, g' i (ray u p) = g i (-ray u p)) :
    densF u F η g' = densF u F (-η) g := by
  classical
  unfold densF
  let e : (Fin r → ι × Bool) ≃ (Fin r → ι × Bool) :=
    Equiv.arrowCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl ι) Equiv.boolNot)
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun f _ => ?_
  have he : ∀ i, ray u (e f i) = -ray u (f i) := fun i => ray_not u (f i)
  have hs : Submodule.span ℝ (Set.range fun i => ray u (e f i)) =
      Submodule.span ℝ (Set.range fun i => ray u (f i)) := by
    have : (Set.range fun i => ray u (e f i)) = -(Set.range fun i => ray u (f i)) := by
      ext v
      simp only [he, Set.mem_range, Set.mem_neg]
      exact ⟨fun ⟨i, hi⟩ => ⟨i, by rw [← hi, neg_neg]⟩, fun ⟨i, hi⟩ => ⟨i, by rw [hi, neg_neg]⟩⟩
    rw [this, Submodule.span_neg]
  have hc : (∃ t : Fin r → ℝ, (∀ i, 0 < t i) ∧ η = ∑ i, t i • ray u (e f i)) ↔
      ∃ t : Fin r → ℝ, (∀ i, 0 < t i) ∧ -η = ∑ i, t i • ray u (f i) := by
    refine exists_congr fun t => and_congr_right fun _ => ?_
    simp only [he, smul_neg, Finset.sum_neg_distrib]
    exact neg_eq_iff_eq_neg.symm
  have hg : (Matrix.of fun i j => dot (ray u (e f i)) (ray u (e f j))) =
      Matrix.of fun i j => dot (ray u (f i)) (ray u (f j)) := by
    ext i j
    simp only [Matrix.of_apply, he, dot_neg_neg]
  have hp : ∏ i, g' i (ray u (e f i)) = ∏ i, g i (ray u (f i)) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [h, he, neg_neg]
  simp only [hs, hc, hg, hp]

/-- Reflection of all masses in a product. -/
def flip {n k : ℕ} (a : ℝ × (Fin k → Space n → ℝ)) : ℝ × (Fin k → Space n → ℝ) :=
  (a.1, fun i v => a.2 i (-v))

lemma density_flip {n k : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n)
    (F : Submodule ℝ (Space n)) (η : Space n) (g : Fin k → Space n → ℝ)
    (tail : List (Space n → ℝ)) (ht : ∀ w ∈ tail, ∀ j, w (-u j) = w (u j)) :
    density u F η (List.ofFn (fun i v => g i (-v)) ++ tail) =
      density u F (-η) (List.ofFn g ++ tail) := by
  have h1 : k + tail.length = (List.ofFn (fun i v => g i (-v)) ++ tail).length := by simp
  have h2 : k + tail.length = (List.ofFn g ++ tail).length := by simp
  rw [density_eq_densF u F η _ h1, density_eq_densF u F (-η) _ h2]
  refine densF_neg u F η _ _ fun i p => ?_
  simp only [List.get_eq_getElem, Fin.val_cast]
  by_cases hi : i.val < k
  · rw [List.getElem_append_left (by simpa using hi), List.getElem_append_left (by simpa using hi)]
    simp
  · rw [List.getElem_append_right (by simpa using hi),
      List.getElem_append_right (by simpa using hi)]
    have hq : ∀ (m1 m2 : ℕ) (h1 : m1 < tail.length) (h2 : m2 < tail.length), m1 = m2 →
        ∀ j, tail[m1] (-u j) = tail[m2] (u j) := by
      rintro m _ h1 h2 rfl j
      exact ht _ (List.getElem_mem h1) j
    rcases p with ⟨j, b⟩
    cases b
    · have hr : ray u (j, false) = -u j := by simp [ray]
      rw [hr, neg_neg]
      exact hq _ _ _ _ (by simp) j
    · have hr : ray u (j, true) = u j := by simp [ray]
      rw [hr]
      exact (hq _ _ _ _ (by simp) j).symm

lemma classDensity_append {n k : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n)
    (F : Submodule ℝ (Space n)) (η : Space n) (x y : List (ℝ × (Fin k → Space n → ℝ)))
    (tail : List (Space n → ℝ)) :
    classDensity u F η (x ++ y) tail = classDensity u F η x tail + classDensity u F η y tail := by
  simp [classDensity]

lemma classDensity_flip {n k : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n)
    (F : Submodule ℝ (Space n)) (η : Space n) (x : List (ℝ × (Fin k → Space n → ℝ)))
    (tail : List (Space n → ℝ)) (ht : ∀ w ∈ tail, ∀ j, w (-u j) = w (u j)) :
    classDensity u F η (x.map flip) tail = classDensity u F (-η) x tail := by
  unfold classDensity
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  show a.1 * _ = _
  congr 1
  exact density_flip u F η a.2 tail ht

/-- A class with zero density has zero density at the reflected points. -/
lemma classDensity_zero_neg {n k : ℕ} {ι : Type} [Fintype ι] {u : ι → Space n}
    {x : List (ℝ × (Fin k → Space n → ℝ))} {tail : List (Space n → ℝ)}
    (h : cycleZero u x tail) (F : Submodule ℝ (Space n))
    (hF : Module.finrank ℝ F = k + tail.length) (η : Space n) (hη : η ∈ F)
    (hg : ∀ T : Set ι, Submodule.span ℝ (u '' T) < F → η ∉ Submodule.span ℝ (u '' T)) :
    classDensity u F (-η) x tail = 0 :=
  h F hF (-η) (F.neg_mem hη) fun T hT hm => hg T hT (by simpa using Submodule.neg_mem _ hm)

/-! ### The top product as a sum over tuples of rays -/

open Classical in
lemma topProduct_rays {n : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n) (ξ : Space n)
    (hξ : generic u ξ) (l : List (Space n → ℝ)) :
    topProduct u ξ l = ∑ f : Fin n → ι × Bool,
      (if ∃ t : Fin n → ℝ, (∀ i, 0 < t i) ∧ ξ = ∑ i, t i • ray u (f i) then
        |(Matrix.of fun i => ray u (f i) : Matrix (Fin n) (Fin n) ℝ).det| else 0) *
        ∏ i : Fin n, (l.getD i.val 0) (ray u (f i)) := by
  rw [← (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => ι) (fun _ => Bool)).symm.sum_comp,
    Fintype.sum_prod_type]
  unfold topProduct
  refine Finset.sum_congr rfl fun f _ => ?_
  have hray : ∀ (b : Fin n → Bool) (i : Fin n),
      ray u (f i, b i) = (if b i then (1 : ℝ) else -1) • u (f i) := by
    intro b i
    cases h : b i <;> simp [ray]
  have hdet : ∀ b : Fin n → Bool,
      (Matrix.of fun i => ray u (f i, b i) : Matrix (Fin n) (Fin n) ℝ).det =
        (∏ i, (if b i then (1 : ℝ) else -1)) * (rows u f).det := by
    intro b
    rw [← Matrix.det_mul_column]
    congr 1
    ext i j
    simp only [Matrix.of_apply, hray, rows, Pi.smul_apply, smul_eq_mul]
  have habs : ∀ b : Fin n → Bool,
      |(Matrix.of fun i => ray u (f i, b i) : Matrix (Fin n) (Fin n) ℝ).det| = |(rows u f).det| := by
    intro b
    rw [hdet, abs_mul, Finset.abs_prod, Finset.prod_eq_one, one_mul]
    intro i _
    cases b i <;> simp
  show _ = ∑ b : Fin n → Bool,
      (if ∃ t : Fin n → ℝ, (∀ i, 0 < t i) ∧ ξ = ∑ i, t i • ray u (f i, b i) then
        |(Matrix.of fun i => ray u (f i, b i) : Matrix (Fin n) (Fin n) ℝ).det| else 0) *
        ∏ i : Fin n, (l.getD i.val 0) (ray u (f i, b i))
  simp only [habs]
  by_cases hd : (rows u f).det = 0
  · simp [hd]
  obtain ⟨c, hc⟩ : ∃ c : Fin n → ℝ, ξ = ∑ i, c i • u (f i) := by
    refine ⟨Matrix.vecMul ξ (rows u f)⁻¹, ?_⟩
    have h1 : Matrix.vecMul (Matrix.vecMul ξ (rows u f)⁻¹) (rows u f) = ξ := by
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (Ne.isUnit hd), Matrix.vecMul_one]
    conv_lhs => rw [← h1]
    rw [Matrix.vecMul_eq_sum]
    rfl
  have hupd : ∀ i, ((rows u f).updateRow i ξ).det = c i * (rows u f).det := by
    intro i
    rw [hc]
    exact Matrix.det_updateRow_sum (rows u f) i c
  have hc0 : ∀ i, c i ≠ 0 := fun i h => hξ f i hd (by rw [hupd, h, zero_mul])
  have hli : LinearIndependent ℝ fun i => u (f i) :=
    Matrix.linearIndependent_rows_of_det_ne_zero hd
  have hvs : ∀ i, vsign u ξ f i = if 0 < c i then 1 else -1 := by
    intro i
    unfold vsign
    rw [hupd]
    have hp : 0 < (rows u f).det * (rows u f).det := mul_self_pos.2 hd
    split_ifs with h
    · exact Real.sign_of_pos (by rw [mul_assoc]; exact mul_pos h hp)
    · exact Real.sign_of_neg (by
        rw [mul_assoc]; exact mul_neg_of_neg_of_pos (lt_of_le_of_ne (not_lt.1 h) (hc0 i)) hp)
  rw [Finset.sum_eq_single (fun i => decide (0 < c i))]
  · rw [if_pos]
    · congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      have h9 : ray u (f i, decide (0 < c i)) =
          (if decide (0 < c i) then (1 : ℝ) else -1) • u (f i) :=
        hray (fun i => decide (0 < c i)) i
      show _ = (l.getD i.val 0) (ray u (f i, decide (0 < c i)))
      rw [h9, hvs]
      simp
    · refine ⟨fun i => |c i|, fun i => abs_pos.2 (hc0 i), ?_⟩
      conv_lhs => rw [hc]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hray (fun i => decide (0 < c i)) i, smul_smul]
      congr 1
      by_cases h : 0 < c i
      · simp [h, abs_of_pos h]
      · simp [h, abs_of_nonpos (not_lt.1 h)]
  · intro b _ hb
    rw [if_neg, zero_mul]
    rintro ⟨t, ht, he⟩
    apply hb
    funext i
    have h2 : ∑ i, (c i - t i * (if b i then (1 : ℝ) else -1)) • u (f i) = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [← hc, sub_eq_zero, he]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hray, smul_smul]
    have h3 := Fintype.linearIndependent_iff.1 hli _ h2 i
    have h4 := ht i
    cases hbi : b i
    · rw [hbi] at h3
      symm
      simp only [decide_eq_false_iff_not, not_lt]
      simp at h3
      linarith
    · rw [hbi] at h3
      symm
      simp only [decide_eq_true_eq]
      simp at h3
      linarith
  · intro h
    exact absurd (Finset.mem_univ _) h

/-! ### Generic points avoid proper spans -/

lemma generic_notMem {n : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n) (ξ : Space n)
    (hξ : generic u ξ) (hsp : Submodule.span ℝ (Set.range u) = ⊤) (W : Set ι)
    (hW : Submodule.span ℝ (u '' W) ≠ ⊤) : ξ ∉ Submodule.span ℝ (u '' W) := by
  classical
  intro hmem
  obtain ⟨B, hBW, -, hB, hBli⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty ℝ u) (Set.empty_subset W)
  obtain ⟨E, -, hBE, hE, hEli⟩ := exists_linearIndepOn_extension hBli (Set.subset_univ B)
  have hEtop : Submodule.span ℝ (u '' E) = ⊤ := by
    apply top_unique
    rw [← hsp, ← Set.image_univ]
    exact Submodule.span_le.2 hE
  have hErange : (Set.range fun e : E => u e) = u '' E := by
    ext v; simp
  let bas : Module.Basis E ℝ (Space n) := Module.Basis.mk hEli (by rw [hErange, hEtop])
  have hcard : Fintype.card E = n := by
    have := Module.finrank_eq_card_basis bas
    rw [Module.finrank_fin_fun] at this
    exact this.symm
  let e : Fin n ≃ E := (Fintype.equivFinOfCardEq hcard).symm
  have hli : LinearIndependent ℝ fun i => u (e i) := hEli.comp e e.injective
  have hdet : (rows u fun i => (e i : ι)).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 hli)).ne_zero
  obtain ⟨x, hxE, hxB⟩ : ∃ x ∈ E, x ∉ B := by
    by_contra h
    push Not at h
    apply hW
    apply top_unique
    rw [← hEtop]
    exact Submodule.span_mono (Set.image_mono fun y hy => hBW (h y hy))
  obtain ⟨i, hi⟩ := e.surjective ⟨x, hxE⟩
  refine hξ (fun i => (e i : ι)) i hdet ?_
  let φ : Space n →ₗ[ℝ] ℝ :=
    { toFun := fun v => ((rows u fun i => (e i : ι)).updateRow i v).det
      map_add' := fun v w => Matrix.det_updateRow_add _ i v w
      map_smul' := fun r v => by simpa using Matrix.det_updateRow_smul _ i r v }
  have hle : Submodule.span ℝ (u '' W) ≤ LinearMap.ker φ := by
    refine (Submodule.span_le.2 hB).trans (Submodule.span_le.2 ?_)
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨j, hj⟩ := e.surjective ⟨y, hBE hy⟩
    have hij : j ≠ i := by
      rintro rfl
      rw [hj] at hi
      exact hxB (by have := congrArg Subtype.val hi; simp only at this; rwa [← this])
    have h := Matrix.det_updateRow_eq_zero (M := rows u fun i => (e i : ι)) hij
    have hr : (rows u fun i => (e i : ι)) j = u y := by
      show u (e j) = u y
      rw [hj]
    rw [hr] at h
    exact h
  exact hle hmem

/-! ### Change of basis in a flat -/

/-- The determinant of the family (P, S). -/
noncomputable def pairDet {k : ℕ} (P S : Fin k → Space (2 * k)) : ℝ :=
  (Matrix.of fun (a : Fin k ⊕ Fin k) (b : Fin k ⊕ Fin k) => Sum.elim P S a
    ((finSumFinEquiv.trans (finCongr (two_mul k).symm)) b)).det

noncomputable def gram {n k : ℕ} (P : Fin k → Space n) : ℝ :=
  Real.sqrt (Matrix.det (Matrix.of fun i j => dot (P i) (P j)))

lemma exists_coeff {n k : ℕ} (P P₀ : Fin k → Space n)
    (h : ∀ i, P i ∈ Submodule.span ℝ (Set.range P₀)) :
    ∃ A : Matrix (Fin k) (Fin k) ℝ, ∀ i, P i = ∑ j, A i j • P₀ j := by
  have h' : ∀ i, ∃ c : Fin k → ℝ, ∑ j, c j • P₀ j = P i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun ℝ).1 (h i)
  choose A hA using h'
  exact ⟨A, fun i => (hA i).symm⟩

lemma pairDet_coeff {k : ℕ} (P P₀ S : Fin k → Space (2 * k)) (A : Matrix (Fin k) (Fin k) ℝ)
    (h : ∀ i, P i = ∑ j, A i j • P₀ j) : pairDet P S = A.det * pairDet P₀ S := by
  have h1 : A.det = (Matrix.fromBlocks A 0 0 (1 : Matrix (Fin k) (Fin k) ℝ)).det := by
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
  unfold pairDet
  rw [h1, ← Matrix.det_mul]
  congr 1
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  rcases a with i | i
  · simp [h]
  · simp [Matrix.one_apply]

lemma gram_coeff {n k : ℕ} (P P₀ : Fin k → Space n) (A : Matrix (Fin k) (Fin k) ℝ)
    (h : ∀ i, P i = ∑ j, A i j • P₀ j) : gram P = |A.det| * gram P₀ := by
  have h1 : (Matrix.of fun i j => dot (P i) (P j)) =
      A * (Matrix.of fun i j => dot (P₀ i) (P₀ j)) * A.transpose := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, dot, h,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine (Finset.sum_comm).trans ?_
    refine (Finset.sum_comm).trans ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  unfold gram
  rw [h1, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    show ∀ a b : ℝ, a * b * a = a ^ 2 * b from fun a b => by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

lemma gram_pos {n k : ℕ} (P : Fin k → Space n) (hP : LinearIndependent ℝ P) : 0 < gram P := by
  have hM : (Matrix.of fun i j => dot (P i) (P j)) =
      (Matrix.of P : Matrix (Fin k) (Fin n) ℝ) * (Matrix.of P).transpose := by
    ext i j
    simp [Matrix.mul_apply, dot]
  have hdet : (Matrix.of fun i j => dot (P i) (P j)).det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    rw [hM, ← Matrix.vecMul_vecMul, ← Matrix.mulVec_transpose, Matrix.transpose_transpose] at hv0
    have h1 : dotProduct (Matrix.vecMul v (Matrix.of P)) (Matrix.vecMul v (Matrix.of P)) = 0 := by
      have h2 := congrArg (fun w => dotProduct v w) hv0
      simp only [dotProduct_zero] at h2
      rwa [Matrix.dotProduct_mulVec] at h2
    have h3 := dotProduct_self_eq_zero.1 h1
    rw [Matrix.vecMul_eq_sum] at h3
    exact hv (funext fun i => Fintype.linearIndependent_iff.1 hP v h3 i)
  have hnn : 0 ≤ (Matrix.of fun i j => dot (P i) (P j)).det := by
    rw [hM]
    have := (Matrix.posSemidef_self_mul_conjTranspose
      (Matrix.of P : Matrix (Fin k) (Fin n) ℝ)).det_nonneg
    simpa using this
  exact Real.sqrt_pos.2 (lt_of_le_of_ne hnn hdet.symm)

lemma pairDet_indep {k : ℕ} (P S : Fin k → Space (2 * k)) (h : pairDet P S ≠ 0) :
    LinearIndependent ℝ (Sum.elim P S) := by
  have h1 := Matrix.linearIndependent_rows_of_det_ne_zero h
  rw [Fintype.linearIndependent_iff] at h1 ⊢
  intro g hg i
  refine h1 g ?_ i
  funext b
  have h2 := congrFun hg ((finSumFinEquiv.trans (finCongr (two_mul k).symm)) b)
  simpa using h2

/-! ### One flat -/

open Classical in
/-- The weight of a pair of tuples of rays. -/
noncomputable def pw {k : ℕ} (ξ : Space (2 * k)) (P S : Fin k → Space (2 * k)) : ℝ :=
  if ∃ t r : Fin k → ℝ, (∀ i, 0 < t i) ∧ (∀ i, 0 < r i) ∧ ξ = ∑ i, t i • P i + ∑ i, r i • S i
  then |pairDet P S| else 0

lemma ray_mem {n : ℕ} {ι : Type} (u : ι → Space n) (p : ι × Bool) (W : Set ι) (h : p.1 ∈ W) :
    ray u p ∈ Submodule.span ℝ (u '' W) := by
  have := Submodule.subset_span (R := ℝ) (Set.mem_image_of_mem u h)
  unfold ray
  split_ifs
  · exact this
  · exact Submodule.neg_mem _ this

open Classical in
lemma flat_sum {k : ℕ} {ι : Type} [Fintype ι] (u : ι → Space (2 * k)) (ξ : Space (2 * k))
    (hξ : generic u ξ) (S : Fin k → ι × Bool) (F : Submodule ℝ (Space (2 * k))) :
    ∃ (c : ℝ) (η : Space (2 * k)), (c ≠ 0 → Module.finrank ℝ F = k ∧ η ∈ F ∧
      ∀ T : Set ι, Submodule.span ℝ (u '' T) < F → η ∉ Submodule.span ℝ (u '' T)) ∧
      ∀ g : Fin k → Space (2 * k) → ℝ,
        ∑ P : Fin k → ι × Bool with Submodule.span ℝ (Set.range fun i => ray u (P i)) = F,
          pw ξ (fun i => ray u (P i)) (fun i => ray u (S i)) * ∏ i, g i (ray u (P i)) =
        c * densF u F η g := by
  by_cases hex : ∃ P₀ : Fin k → ι × Bool, Submodule.span ℝ (Set.range fun i => ray u (P₀ i)) = F ∧
      pw ξ (fun i => ray u (P₀ i)) (fun i => ray u (S i)) ≠ 0
  swap
  · refine ⟨0, 0, fun h => absurd rfl h, fun g => ?_⟩
    rw [zero_mul]
    refine Finset.sum_eq_zero fun P hP => ?_
    have : pw ξ (fun i => ray u (P i)) (fun i => ray u (S i)) = 0 := by
      by_contra h
      exact hex ⟨P, (Finset.mem_filter.1 hP).2, h⟩
    rw [this, zero_mul]
  obtain ⟨P₀, hF, hne⟩ := hex
  have hcone : ∃ t r : Fin k → ℝ, (∀ i, 0 < t i) ∧ (∀ i, 0 < r i) ∧
      ξ = ∑ i, t i • ray u (P₀ i) + ∑ i, r i • ray u (S i) := by
    by_contra h
    exact hne (if_neg h)
  have hdet : pairDet (fun i => ray u (P₀ i)) (fun i => ray u (S i)) ≠ 0 := by
    intro h
    apply hne
    unfold pw
    rw [h, abs_zero, ite_self]
  have hli := pairDet_indep _ _ hdet
  have hliP : LinearIndependent ℝ fun i => ray u (P₀ i) := hli.comp Sum.inl Sum.inl_injective
  have hdis : Disjoint F (Submodule.span ℝ (Set.range fun i => ray u (S i))) := by
    have := (linearIndependent_sum.1 hli).2.2
    rw [← hF]
    exact this
  obtain ⟨t₀, r₀, ht₀, hr₀, he⟩ := hcone
  have hg0 := gram_pos _ hliP
  have hηF : ∑ i, t₀ i • ray u (P₀ i) ∈ F := by
    rw [← hF]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hfin : Module.finrank ℝ F = k := by
    rw [← hF, finrank_span_eq_card hliP, Fintype.card_fin]
  have hsp : Submodule.span ℝ (Set.range u) = ⊤ := by
    have h1 : Submodule.span ℝ (Set.range (Sum.elim (fun i => ray u (P₀ i))
        (fun i => ray u (S i)))) = ⊤ := by
      apply hli.span_eq_top_of_card_eq_finrank'
      rw [Module.finrank_fin_fun, Fintype.card_sum, Fintype.card_fin]
      omega
    apply top_unique
    rw [← h1, Submodule.span_le]
    rintro _ ⟨i | i, rfl⟩
    · simpa using ray_mem u (P₀ i) Set.univ (Set.mem_univ _)
    · simpa using ray_mem u (S i) Set.univ (Set.mem_univ _)
  refine ⟨|pairDet (fun i => ray u (P₀ i)) (fun i => ray u (S i))| / gram fun i => ray u (P₀ i),
    ∑ i, t₀ i • ray u (P₀ i), fun _ => ⟨hfin, hηF, fun T hT hm => ?_⟩, fun g => ?_⟩
  · have hS : Submodule.span ℝ (u '' (Set.range fun i => (S i).1)) =
        Submodule.span ℝ (Set.range fun i => u (S i).1) := by
      congr 1
      ext v
      simp
    have hW : Submodule.span ℝ (u '' (T ∪ Set.range fun i => (S i).1)) ≠ ⊤ := by
      intro htop
      rw [Set.image_union, Submodule.span_union] at htop
      have h1 := Submodule.finrank_add_le_finrank_add_finrank (Submodule.span ℝ (u '' T))
        (Submodule.span ℝ (u '' (Set.range fun i => (S i).1)))
      rw [htop, finrank_top, Module.finrank_fin_fun] at h1
      have h2 := Submodule.finrank_lt_finrank_of_lt hT
      have h3 : Module.finrank ℝ (Submodule.span ℝ (u '' (Set.range fun i => (S i).1))) ≤ k := by
        rw [hS]
        simpa [Set.finrank] using finrank_range_le_card (R := ℝ) fun i => u (S i).1
      omega
    refine generic_notMem u ξ hξ hsp _ hW ?_
    rw [he]
    refine Submodule.add_mem _ (Submodule.span_mono (Set.image_mono Set.subset_union_left) hm) ?_
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (ray_mem u (S i) _ (Or.inr ⟨i, rfl⟩))
  · unfold densF
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    by_cases hP : Submodule.span ℝ (Set.range fun i => ray u (P i)) = F
    swap
    · rw [if_neg hP, if_neg fun h => hP h.1, mul_zero]
    rw [if_pos hP]
    have hiff : (∃ t r : Fin k → ℝ, (∀ i, 0 < t i) ∧ (∀ i, 0 < r i) ∧
        ξ = ∑ i, t i • ray u (P i) + ∑ i, r i • ray u (S i)) ↔
        ∃ t : Fin k → ℝ, (∀ i, 0 < t i) ∧
          ∑ i, t₀ i • ray u (P₀ i) = ∑ i, t i • ray u (P i) := by
      constructor
      · rintro ⟨t, r, ht, hr, h⟩
        refine ⟨t, ht, ?_⟩
        have hPF : ∑ i, t i • ray u (P i) ∈ F := by
          rw [← hP]
          exact Submodule.sum_mem _ fun i _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
        have h1 : ∑ i, t₀ i • ray u (P₀ i) - ∑ i, t i • ray u (P i) =
            ∑ i, r i • ray u (S i) - ∑ i, r₀ i • ray u (S i) := by
          rw [sub_eq_sub_iff_add_eq_add, ← he, h, add_comm]
        have h2 : ∑ i, r i • ray u (S i) - ∑ i, r₀ i • ray u (S i) ∈
            Submodule.span ℝ (Set.range fun i => ray u (S i)) :=
          Submodule.sub_mem _
            (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
            (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
        rw [← h1] at h2
        exact sub_eq_zero.1 (Submodule.disjoint_def.1 hdis _ (F.sub_mem hηF hPF) h2)
      · rintro ⟨t, ht, h⟩
        exact ⟨t, r₀, ht, hr₀, by rw [he, h]⟩
    unfold pw
    by_cases hc : ∃ t : Fin k → ℝ, (∀ i, 0 < t i) ∧
          ∑ i, t₀ i • ray u (P₀ i) = ∑ i, t i • ray u (P i)
    swap
    · rw [if_neg fun h => hc (hiff.1 h), if_neg fun h => hc h.2, zero_mul, mul_zero]
    rw [if_pos (hiff.2 hc), if_pos ⟨hP, hc⟩]
    obtain ⟨A, hA⟩ := exists_coeff (fun i => ray u (P i)) (fun i => ray u (P₀ i)) fun i => by
      rw [hF, ← hP]
      exact Submodule.subset_span ⟨i, rfl⟩
    rw [pairDet_coeff _ _ _ A hA, abs_mul]
    have h5 := gram_coeff _ _ A hA
    unfold gram at h5 hg0 ⊢
    rw [h5]
    field_simp

/-! ### The main lemma -/

lemma list_sum_comm {α β : Type*} (l : List α) (s : Finset β) (F : α → β → ℝ) :
    (l.map fun a => ∑ i ∈ s, F a i).sum = ∑ i ∈ s, (l.map fun a => F a i).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

lemma list_swap {α β : Type*} (l : List α) (m : List β) (F : α → β → ℝ) :
    (l.map fun a => (m.map fun b => F a b).sum).sum =
      (m.map fun b => (l.map fun a => F a b).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, List.sum_map_add]

lemma list_sum_mul {α : Type*} (l : List α) (F G : α → ℝ) (c : ℝ) (h : ∀ a, F a = c * G a) :
    (l.map F).sum = c * (l.map G).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, h]; ring

lemma topProduct_pairs {k : ℕ} {ι : Type} [Fintype ι] (u : ι → Space (2 * k))
    (ξ : Space (2 * k)) (hξ : generic u ξ) (g h : Fin k → Space (2 * k) → ℝ) :
    topProduct u ξ (List.ofFn g ++ List.ofFn h) = ∑ P : Fin k → ι × Bool, ∑ S : Fin k → ι × Bool,
      pw ξ (fun i => ray u (P i)) (fun i => ray u (S i)) *
        ((∏ i, g i (ray u (P i))) * ∏ i, h i (ray u (S i))) := by
  classical
  obtain ⟨e, he⟩ : ∃ e : Fin k ⊕ Fin k ≃ Fin (2 * k),
    e = finSumFinEquiv.trans (finCongr (two_mul k).symm) := ⟨_, rfl⟩
  have hl : ∀ i, (e (Sum.inl i)).val = i.val := fun i => by rw [he]; simp
  have hr : ∀ i, (e (Sum.inr i)).val = k + i.val := fun i => by rw [he]; simp; omega
  rw [topProduct_rays u ξ hξ,
    ← ((Equiv.sumArrowEquivProdArrow (Fin k) (Fin k) (ι × Bool)).symm.trans
      (Equiv.arrowCongr e (Equiv.refl _))).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun S _ => ?_
  obtain ⟨f, hf⟩ : ∃ f : Fin (2 * k) → ι × Bool, f = ((Equiv.sumArrowEquivProdArrow (Fin k) (Fin k)
    (ι × Bool)).symm.trans (Equiv.arrowCongr e (Equiv.refl _))) (P, S) := ⟨_, rfl⟩
  rw [← hf]
  have hfl : ∀ i, f (e (Sum.inl i)) = P i := fun i => by rw [hf]; simp [Equiv.arrowCongr]
  have hfr : ∀ i, f (e (Sum.inr i)) = S i := fun i => by rw [hf]; simp [Equiv.arrowCongr]
  have hsum : ∀ t : Fin (2 * k) → ℝ, ∑ i, t i • ray u (f i) =
      ∑ i, t (e (Sum.inl i)) • ray u (P i) + ∑ i, t (e (Sum.inr i)) • ray u (S i) := by
    intro t
    rw [← e.sum_comp, Fintype.sum_sum_type]
    simp only [hfl, hfr]
  congr 1
  · unfold pw
    have hiff : (∃ t : Fin (2 * k) → ℝ, (∀ i, 0 < t i) ∧ ξ = ∑ i, t i • ray u (f i)) ↔
        ∃ t r : Fin k → ℝ, (∀ i, 0 < t i) ∧ (∀ i, 0 < r i) ∧
          ξ = ∑ i, t i • ray u (P i) + ∑ i, r i • ray u (S i) := by
      constructor
      · rintro ⟨t, ht, h⟩
        exact ⟨fun i => t (e (Sum.inl i)), fun i => t (e (Sum.inr i)), fun i => ht _, fun i => ht _,
          by rw [h, hsum]⟩
      · rintro ⟨t, r, ht, hr', h⟩
        refine ⟨fun i => Sum.elim t r (e.symm i), fun i => ?_, ?_⟩
        · show 0 < Sum.elim t r (e.symm i)
          rcases e.symm i with j | j
          · exact ht j
          · exact hr' j
        · rw [h, hsum]
          simp
    have hd : (Matrix.of fun i => ray u (f i) : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ).det =
        pairDet (fun i => ray u (P i)) (fun i => ray u (S i)) := by
      rw [← Matrix.det_submatrix_equiv_self e]
      unfold pairDet
      rw [← he]
      congr 1
      ext a b
      rcases a with i | i
      · simp [hfl]
      · simp [hfr]
    rw [hd]
    exact if_congr hiff rfl rfl
  · rw [← e.prod_comp, Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [hfl, hl, List.getD_append _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp)]
      simp
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [hfr, hr, List.getD_append_right _ _ _ _ (by simp),
        List.getD_eq_getElem _ _ (by simp)]
      simp

lemma pw_swap {k : ℕ} (ξ : Space (2 * k)) (P S : Fin k → Space (2 * k)) :
    pw ξ P S = pw ξ S P := by
  classical
  have hd : |pairDet P S| = |pairDet S P| := by
    unfold pairDet
    rw [← Matrix.abs_det_submatrix_equiv_equiv (Equiv.sumComm (Fin k) (Fin k)) (Equiv.refl _)
      (Matrix.of fun (a : Fin k ⊕ Fin k) (b : Fin k ⊕ Fin k) => Sum.elim S P a
        ((finSumFinEquiv.trans (finCongr (two_mul k).symm)) b))]
    congr 2
    ext a b
    rcases a with i | i <;> simp
  unfold pw
  rw [hd]
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨t, r, ht, hr, h⟩
    exact ⟨r, t, hr, ht, by rw [h, add_comm]⟩
  · rintro ⟨t, r, ht, hr, h⟩
    exact ⟨r, t, hr, ht, by rw [h, add_comm]⟩

lemma topProduct_swap {k : ℕ} {ι : Type} [Fintype ι] (u : ι → Space (2 * k))
    (ξ : Space (2 * k)) (hξ : generic u ξ) (g h : Fin k → Space (2 * k) → ℝ) :
    topProduct u ξ (List.ofFn g ++ List.ofFn h) = topProduct u ξ (List.ofFn h ++ List.ofFn g) := by
  rw [topProduct_pairs u ξ hξ, topProduct_pairs u ξ hξ, Finset.sum_comm]
  refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun S _ => ?_
  rw [pw_swap]
  ring

/-- A class with zero density pairs to zero with every product. -/
lemma core {k : ℕ} {ι : Type} [Fintype ι] (u : ι → Space (2 * k)) (ξ : Space (2 * k))
    (hξ : generic u ξ) (x : List (ℝ × (Fin k → Space (2 * k) → ℝ))) (hx : cycleZero u x [])
    (h : Fin k → Space (2 * k) → ℝ) :
    (x.map fun a => a.1 * topProduct u ξ (List.ofFn a.2 ++ List.ofFn h)).sum = 0 := by
  classical
  have hdens : ∀ (F : Submodule ℝ (Space (2 * k))) (η : Space (2 * k)),
      Module.finrank ℝ F = k → η ∈ F →
      (∀ T : Set ι, Submodule.span ℝ (u '' T) < F → η ∉ Submodule.span ℝ (u '' T)) →
      (x.map fun a => a.1 * densF u F η a.2).sum = 0 := by
    intro F η hF hη hg
    rw [← hx F (by simpa using hF) η hη hg]
    congr 1
    refine List.map_congr_left fun a _ => ?_
    congr 1
    rw [density_eq_densF u F η _ (show k = (List.ofFn a.2 ++ []).length by simp)]
    congr 1
    funext i
    simp
  have e1 : ∀ a : ℝ × (Fin k → Space (2 * k) → ℝ),
      a.1 * topProduct u ξ (List.ofFn a.2 ++ List.ofFn h) =
      ∑ S : Fin k → ι × Bool, a.1 * ((∏ i, h i (ray u (S i))) * ∑ P : Fin k → ι × Bool,
        pw ξ (fun i => ray u (P i)) (fun i => ray u (S i)) * ∏ i, a.2 i (ray u (P i))) := by
    intro a
    rw [topProduct_pairs u ξ hξ, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    ring
  simp only [e1]
  rw [list_sum_comm]
  refine Finset.sum_eq_zero fun S _ => ?_
  rw [list_sum_mul x _ (fun a => a.1 * ∑ P : Fin k → ι × Bool,
    pw ξ (fun i => ray u (P i)) (fun i => ray u (S i)) * ∏ i, a.2 i (ray u (P i)))
    (∏ i, h i (ray u (S i))) fun a => by ring]
  refine mul_eq_zero_of_right _ ?_
  choose c η hc hs using flat_sum u ξ hξ S
  obtain ⟨I, hI⟩ : ∃ I : Finset (Submodule ℝ (Space (2 * k))), I = Finset.univ.image
    fun P : Fin k → ι × Bool => Submodule.span ℝ (Set.range fun i => ray u (P i)) := ⟨_, rfl⟩
  have e2 : ∀ a : ℝ × (Fin k → Space (2 * k) → ℝ),
      a.1 * ∑ P : Fin k → ι × Bool,
        pw ξ (fun i => ray u (P i)) (fun i => ray u (S i)) * ∏ i, a.2 i (ray u (P i)) =
      ∑ F ∈ I, a.1 * (c F * densF u F (η F) a.2) := by
    intro a
    rw [← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin k → ι × Bool))) (t := I)
      (g := fun P : Fin k → ι × Bool => Submodule.span ℝ (Set.range fun i => ray u (P i)))
      (fun P _ => by rw [hI]; exact Finset.mem_image_of_mem _ (Finset.mem_univ P))]
    exact Finset.sum_congr rfl fun F _ => hs F a.2
  simp only [e2]
  rw [list_sum_comm]
  refine Finset.sum_eq_zero fun F _ => ?_
  rw [list_sum_mul x _ (fun a => a.1 * densF u F (η F) a.2) (c F) fun a => by ring]
  by_cases h0 : c F = 0
  · rw [h0, zero_mul]
  · obtain ⟨h1, h2, h3⟩ := hc F h0
    rw [hdens F (η F) h1 h2 h3, mul_zero]

theorem result (k : ℕ) (ι : Type) [Fintype ι] (u : ι → Space (2 * k)) (ξ : Space (2 * k))
    (hξ : generic u ξ) (x : List (ℝ × (Fin k → Space (2 * k) → ℝ))) (hx : cycleZero u x [])
    (y : List (ℝ × (Fin k → Space (2 * k) → ℝ))) : form u ξ x y = 0 ∧ form u ξ y x = 0 := by
  have hr : ∀ g : Fin k → Space (2 * k) → ℝ,
      (List.ofFn g).map (fun (w : Space (2 * k) → ℝ) v => w (-v)) = List.ofFn fun i v => g i (-v) := by
    intro g
    rw [List.map_ofFn]
    rfl
  have hfx : cycleZero u (x.map flip) [] := by
    intro F hF η hη hg
    show classDensity u F η (x.map flip) [] = 0
    rw [classDensity_flip u F η x [] (by intro w hw; simp at hw)]
    exact classDensity_zero_neg hx F hF η hη hg
  constructor
  · unfold form
    simp only [hr, List.append_nil]
    rw [list_swap]
    refine List.sum_eq_zero fun z hz => ?_
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hz
    have h := core u ξ hξ _ hfx b.2
    rw [List.map_map] at h
    rw [list_sum_mul x _ _ ((-1 : ℝ) ^ k * b.1) fun a => ?_, h, mul_zero]
    simp only [Function.comp_apply, flip]
    ring
  · unfold form
    simp only [hr, List.append_nil]
    refine List.sum_eq_zero fun z hz => ?_
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hz
    have h := core u ξ hξ x hx (fun i v => b.2 i (-v))
    rw [list_sum_mul x _ _ ((-1 : ℝ) ^ k * b.1) fun a => ?_, h, mul_zero]
    rw [topProduct_swap u ξ hξ]
    ring

end OMA.P_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro k ι _ u ξ hξ x hx y
  exact OMA.P_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1.result k ι u ξ hξ x hx y
