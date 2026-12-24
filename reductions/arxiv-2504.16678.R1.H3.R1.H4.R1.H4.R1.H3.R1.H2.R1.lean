import OMAReductions.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1
import Mathlib

/-!
Normalisation and splitting of the centrally symmetric middle-degree Hodge-Riemann relations.

-- Credit: @bigdegenenergy

* The positive even mass c₀ is removed. Replace u i by c₀ (u i) • u i and divide each mass by
  c₀ (u i) on the line of u i. This changes no density, no top product and no balancing condition,
  and it turns c₀ into the constant mass 1.
* The definite relation is split. H1 is the inequality alone. H2 is nondegeneracy: a primitive
  symmetric class that is orthogonal to every primitive symmetric class is zero. A primitive class
  of Hodge value zero is orthogonal to all primitive classes by H1 (Cauchy-Schwarz).
-/

namespace OMA.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1

open OMA.S_arxiv_2504_16678

/-- The matrix with rows u (f i). -/
private def rows {n : ℕ} {ι : Type} (u : ι → Space n) (f : Fin n → ι) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i => u (f i)

/-- The sign of the coordinate of ξ at u (f i) in the basis u ∘ f (Cramer rule). -/
private noncomputable def vsign {n : ℕ} {ι : Type} (u : ι → Space n) (ξ : Space n) (f : Fin n → ι)
    (i : Fin n) : ℝ :=
  Real.sign (((rows u f).updateRow i ξ).det * (rows u f).det)

/-- ξ lies in no hyperplane spanned by members of the family. -/
private def generic {n : ℕ} {ι : Type} (u : ι → Space n) (ξ : Space n) : Prop :=
  ∀ (f : Fin n → ι) (i : Fin n), (rows u f).det ≠ 0 → ((rows u f).updateRow i ξ).det ≠ 0

/-- The top product of the masses in the list l (of length n), evaluated at ξ. -/
private noncomputable def topProduct {n : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n) (ξ : Space n)
    (l : List (Space n → ℝ)) : ℝ :=
  ∑ f : Fin n → ι, |(rows u f).det| *
    ∏ i : Fin n, (l.getD i.val 0) (vsign u ξ f i • u (f i))

/-- The two rays on the line of u i. -/
private def ray {n : ℕ} {ι : Type} (u : ι → Space n) (p : ι × Bool) : Space n :=
  if p.2 then u p.1 else -u p.1

open Classical in
/-- The density at η of the product of the masses in the list l on the flat F. -/
private noncomputable def density {n : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n)
    (F : Submodule ℝ (Space n)) (η : Space n) (l : List (Space n → ℝ)) : ℝ :=
  ∑ f : Fin l.length → ι × Bool,
    if Submodule.span ℝ (Set.range fun i => ray u (f i)) = F ∧
        ∃ t : Fin l.length → ℝ, (∀ i, 0 < t i) ∧ η = ∑ i, t i • ray u (f i) then
      Real.sqrt (Matrix.det (Matrix.of fun i j => dot (ray u (f i)) (ray u (f j)))) *
        ∏ i, l.get i (ray u (f i))
    else 0

/-- The density of x * tail is zero at every generic point of every flat of the right
dimension. -/
private def cycleZero {n k : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n)
    (x : List (ℝ × (Fin k → Space n → ℝ))) (tail : List (Space n → ℝ)) : Prop :=
  ∀ F : Submodule ℝ (Space n), Module.finrank ℝ F = k + tail.length →
    ∀ η ∈ F, (∀ T : Set ι, Submodule.span ℝ (u '' T) < F → η ∉ Submodule.span ℝ (u '' T)) →
      (x.map fun a => a.1 * density u F η (List.ofFn a.2 ++ tail)).sum = 0

/-- The Hodge value of a combination of products of masses. -/
private noncomputable def massHodge {n k : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n) (ξ : Space n)
    (x : List (ℝ × (Fin k → Space n → ℝ))) (tail : List (Space n → ℝ)) : ℝ :=
  (x.map fun a => (x.map fun b => (-1 : ℝ) ^ k * a.1 * b.1 *
    topProduct u ξ ((List.ofFn a.2).map (fun w v => w (-v)) ++ (List.ofFn b.2 ++ tail))).sum).sum

/-- The density of the class x * tail at the point η of the flat F. -/
private noncomputable def classDensity {n k : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n)
    (F : Submodule ℝ (Space n)) (η : Space n) (x : List (ℝ × (Fin k → Space n → ℝ)))
    (tail : List (Space n → ℝ)) : ℝ :=
  (x.map fun a => a.1 * density u F η (List.ofFn a.2 ++ tail)).sum

/-- x is a combination of products of balanced masses, it has centrally symmetric density, and its
product with the constant mass 1 is zero. -/
private def primitiveSym {k : ℕ} {ι : Type} [Fintype ι] (u : ι → Space (2 * k))
    (x : List (ℝ × (Fin k → Space (2 * k) → ℝ))) : Prop :=
  (∀ a ∈ x, ∀ i, ∑ j, (a.2 i (u j) - a.2 i (-u j)) • u j = 0) ∧
  (∀ (F : Submodule ℝ (Space (2 * k))) (η : Space (2 * k)),
    classDensity u F (-η) x [] = classDensity u F η x []) ∧
  cycleZero u x [fun _ => 1]

/-- The Hodge-Riemann inequality for the constant mass 1. -/
def H1 : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (ι : Type) [Fintype ι], 2 * k < Fintype.card ι →
    ∀ (u : ι → Space (2 * k)),
    (∀ i j, i ≠ j → LinearIndependent ℝ ![u i, u j]) → Submodule.span ℝ (Set.range u) = ⊤ →
    ∀ ξ : Space (2 * k), generic u ξ →
    ∀ x : List (ℝ × (Fin k → Space (2 * k) → ℝ)), primitiveSym u x → 0 ≤ massHodge u ξ x []

/-- Nondegeneracy of the Hodge form on primitive symmetric classes for the constant mass 1.
Additivity of the Hodge value at (x, y) says that x and y are orthogonal. -/
def H2 : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (ι : Type) [Fintype ι], 2 * k < Fintype.card ι →
    ∀ (u : ι → Space (2 * k)),
    (∀ i j, i ≠ j → LinearIndependent ℝ ![u i, u j]) → Submodule.span ℝ (Set.range u) = ⊤ →
    ∀ ξ : Space (2 * k), generic u ξ →
    ∀ x : List (ℝ × (Fin k → Space (2 * k) → ℝ)), primitiveSym u x →
      (∀ y : List (ℝ × (Fin k → Space (2 * k) → ℝ)), primitiveSym u y →
        massHodge u ξ (x ++ y) [] = massHodge u ξ x [] + massHodge u ξ y []) →
      cycleZero u x []

/-! ### Cauchy-Schwarz -/

/-- The bilinear Hodge form. -/
private noncomputable def form {n k : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n) (ξ : Space n)
    (x y : List (ℝ × (Fin k → Space n → ℝ))) : ℝ :=
  (x.map fun a => (y.map fun b => (-1 : ℝ) ^ k * a.1 * b.1 *
    topProduct u ξ ((List.ofFn a.2).map (fun w v => w (-v)) ++ (List.ofFn b.2 ++ []))).sum).sum

private def scal {n k : ℕ} (t : ℝ) (x : List (ℝ × (Fin k → Space n → ℝ))) :
    List (ℝ × (Fin k → Space n → ℝ)) := x.map fun a => (t * a.1, a.2)

lemma form_append_left {n k : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n) (ξ : Space n)
    (x x' y : List (ℝ × (Fin k → Space n → ℝ))) :
    form u ξ (x ++ x') y = form u ξ x y + form u ξ x' y := by
  simp [form]

lemma form_append_right {n k : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n) (ξ : Space n)
    (x y y' : List (ℝ × (Fin k → Space n → ℝ))) :
    form u ξ x (y ++ y') = form u ξ x y + form u ξ x y' := by
  unfold form
  induction x with
  | nil => simp
  | cons a x ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [List.map_append, List.sum_append]
    ring

lemma sum_map_scal {α : Type*} (l : List α) (f g : α → ℝ) (t : ℝ) (h : ∀ a, f a = t * g a) :
    (l.map f).sum = t * (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, h]; ring

lemma form_scal_left {n k : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n) (ξ : Space n) (t : ℝ)
    (x y : List (ℝ × (Fin k → Space n → ℝ))) :
    form u ξ (scal t x) y = t * form u ξ x y := by
  unfold form scal
  rw [List.map_map]
  refine sum_map_scal x _ _ t fun a => ?_
  refine sum_map_scal y _ _ t fun b => ?_
  dsimp only
  ring

lemma form_scal_right {n k : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n) (ξ : Space n) (t : ℝ)
    (x y : List (ℝ × (Fin k → Space n → ℝ))) :
    form u ξ x (scal t y) = t * form u ξ x y := by
  unfold form scal
  refine sum_map_scal x _ _ t fun a => ?_
  rw [List.map_map]
  refine sum_map_scal y _ _ t fun b => ?_
  simp only [Function.comp_apply]
  ring

lemma classDensity_append {n k : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n)
    (F : Submodule ℝ (Space n)) (η : Space n) (x y : List (ℝ × (Fin k → Space n → ℝ)))
    (tail : List (Space n → ℝ)) :
    classDensity u F η (x ++ y) tail = classDensity u F η x tail + classDensity u F η y tail := by
  simp [classDensity]

lemma classDensity_scal {n k : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n)
    (F : Submodule ℝ (Space n)) (η : Space n) (t : ℝ) (x : List (ℝ × (Fin k → Space n → ℝ)))
    (tail : List (Space n → ℝ)) :
    classDensity u F η (scal t x) tail = t * classDensity u F η x tail := by
  unfold classDensity scal
  rw [List.map_map]
  refine sum_map_scal x _ _ t fun a => ?_
  simp only [Function.comp_apply]
  ring

lemma primitiveSym_add {k : ℕ} {ι : Type} [Fintype ι] (u : ι → Space (2 * k))
    (x y : List (ℝ × (Fin k → Space (2 * k) → ℝ))) (t : ℝ)
    (hx : primitiveSym u x) (hy : primitiveSym u y) : primitiveSym u (x ++ scal t y) := by
  refine ⟨fun a ha i => ?_, fun F η => ?_, fun F hF η hη hg => ?_⟩
  · rcases List.mem_append.1 ha with ha | ha
    · exact hx.1 a ha i
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      exact hy.1 b hb i
  · rw [classDensity_append, classDensity_append, classDensity_scal, classDensity_scal,
      hx.2.1, hy.2.1]
  · have a1 : classDensity u F η x [fun _ => 1] = 0 := hx.2.2 F hF η hη hg
    have a2 : classDensity u F η y [fun _ => 1] = 0 := hy.2.2 F hF η hη hg
    show classDensity u F η (x ++ scal t y) [fun _ => 1] = 0
    rw [classDensity_append, classDensity_scal, a1, a2]
    ring

lemma linear_zero (b q : ℝ) (h : ∀ t : ℝ, 0 ≤ t * b + t * t * q) (hq : 0 ≤ q) : b = 0 := by
  have h1 := h (-b / (q + 1))
  have hp : 0 < q + 1 := by linarith
  have e : -b / (q + 1) * b + -b / (q + 1) * (-b / (q + 1)) * q = -(b / (q + 1)) ^ 2 := by
    field_simp
    ring
  rw [e] at h1
  have h2 : b / (q + 1) = 0 := by
    have := sq_nonneg (b / (q + 1))
    exact pow_eq_zero_iff (two_ne_zero) |>.1 (by linarith)
  rcases div_eq_zero_iff.1 h2 with h3 | h3
  · exact h3
  · linarith

/-- The definite relation for the constant mass 1. -/
lemma unit_case (h1 : H1) (h2 : H2) {k : ℕ} (hk : 2 ≤ k) {ι : Type} [Fintype ι]
    (hcard : 2 * k < Fintype.card ι) (u : ι → Space (2 * k))
    (hind : ∀ i j, i ≠ j → LinearIndependent ℝ ![u i, u j])
    (hsp : Submodule.span ℝ (Set.range u) = ⊤) (ξ : Space (2 * k)) (hξ : generic u ξ)
    (x : List (ℝ × (Fin k → Space (2 * k) → ℝ))) (hx : primitiveSym u x) :
    0 ≤ massHodge u ξ x [] ∧ (massHodge u ξ x [] = 0 → cycleZero u x []) := by
  refine ⟨h1 k hk ι hcard u hind hsp ξ hξ x hx, fun h0 => ?_⟩
  refine h2 k hk ι hcard u hind hsp ξ hξ x hx fun y hy => ?_
  have e : ∀ z : List (ℝ × (Fin k → Space (2 * k) → ℝ)), massHodge u ξ z [] = form u ξ z z :=
    fun z => rfl
  have hq := h1 k hk ι hcard u hind hsp ξ hξ y hy
  have hb : form u ξ x y + form u ξ y x = 0 := by
    refine linear_zero _ (form u ξ y y) (fun t => ?_) (by rw [← e]; exact hq)
    have h3 := h1 k hk ι hcard u hind hsp ξ hξ _ (primitiveSym_add u x y t hx hy)
    rw [e, form_append_left, form_append_right, form_append_right, form_scal_left,
      form_scal_left, form_scal_right, form_scal_right, ← e x, h0] at h3
    linarith
  rw [e, e, e, form_append_left, form_append_right, form_append_right]
  linarith

/-! ### Rescaling of the family -/

/-- w' is the mass w after the vector u i is replaced by s i • u i. -/
private def Rel {n : ℕ} {ι : Type} (u : ι → Space n) (s : ι → ℝ) (w' w : Space n → ℝ) : Prop :=
  ∀ p : ι × Bool, w' (ray (fun i => s i • u i) p) = (s p.1)⁻¹ * w (ray u p)

lemma ray_smul {n : ℕ} {ι : Type} (u : ι → Space n) (s : ι → ℝ) (p : ι × Bool) :
    ray (fun i => s i • u i) p = s p.1 • ray u p := by
  rcases p with ⟨i, b⟩
  cases b <;> simp [ray]

lemma ray_neg {n : ℕ} {ι : Type} (u : ι → Space n) (p : ι × Bool) :
    -ray u p = ray u (p.1, !p.2) := by
  rcases p with ⟨i, b⟩
  cases b <;> simp [ray]

lemma Rel.neg {n : ℕ} {ι : Type} {u : ι → Space n} {s : ι → ℝ} {w' w : Space n → ℝ}
    (h : Rel u s w' w) : Rel u s (fun v => w' (-v)) (fun v => w (-v)) := by
  intro p
  show w' (-ray _ p) = _ * w (-ray _ p)
  rw [ray_neg, ray_neg]
  exact h (p.1, !p.2)

open Classical in
/-- The rescaled mass. -/
private noncomputable def resc {n : ℕ} {ι : Type} (u : ι → Space n) (s : ι → ℝ) (w : Space n → ℝ) :
    Space n → ℝ := fun v =>
  if h : ∃ p : ι × Bool, ray (fun i => s i • u i) p = v then
    (s h.choose.1)⁻¹ * w (ray u h.choose) else 0

lemma ray_inj {n : ℕ} {ι : Type} (u : ι → Space n)
    (hne : ∀ i, u i ≠ 0) (hind : ∀ i j, i ≠ j → LinearIndependent ℝ ![u i, u j])
    (p q : ι × Bool) (h : ray u p = ray u q) : p = q := by
  rcases p with ⟨i, b⟩
  rcases q with ⟨j, c⟩
  by_cases hij : i = j
  · subst hij
    have h2 : ∀ v : Space n, v = -v → v = 0 := fun v hv => self_eq_neg.1 hv
    cases b <;> cases c
    · rfl
    · exact absurd (h2 (u i) (by simpa [ray] using h.symm)) (hne i)
    · exact absurd (h2 (u i) (by simpa [ray] using h)) (hne i)
    · rfl
  · exfalso
    have hl := (LinearIndependent.pair_iff' (hne i)).1 (hind i j hij)
    cases b <;> cases c
    · exact hl 1 (by simpa [ray] using h)
    · exact hl (-1) (by simpa [ray] using h)
    · exact hl (-1) (by simp only [ray] at h; simp at h; rw [h]; simp)
    · exact hl 1 (by simpa [ray] using h)

lemma resc_rel {n : ℕ} {ι : Type} (u : ι → Space n) (s : ι → ℝ)
    (hinj : ∀ p q : ι × Bool, ray (fun i => s i • u i) p = ray (fun i => s i • u i) q → p = q)
    (w : Space n → ℝ) : Rel u s (resc u s w) w := by
  intro p
  have h : ∃ q : ι × Bool, ray (fun i => s i • u i) q = ray (fun i => s i • u i) p := ⟨p, rfl⟩
  unfold resc
  rw [dif_pos h, hinj _ _ h.choose_spec]

/-- The density as a function of a tuple of masses. -/
private noncomputable def densF {n r : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n)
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

lemma span_range_smul {n : ℕ} {α : Type*} (v : α → Space n) (c : α → ℝ) (hc : ∀ i, c i ≠ 0) :
    Submodule.span ℝ (Set.range fun i => c i • v i) = Submodule.span ℝ (Set.range v) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have h : v i = (c i)⁻¹ • (c i • v i) := by rw [smul_smul, inv_mul_cancel₀ (hc i), one_smul]
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

lemma dot_smul_smul {n : ℕ} (a b : ℝ) (v w : Space n) :
    dot (a • v) (b • w) = a * (b * dot v w) := by
  unfold dot
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma densF_smul {n r : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n) (s : ι → ℝ)
    (hs : ∀ i, 0 < s i) (F : Submodule ℝ (Space n)) (η : Space n)
    (g' g : Fin r → Space n → ℝ) (h : ∀ i, Rel u s (g' i) (g i)) :
    densF (fun i => s i • u i) F η g' = densF u F η g := by
  classical
  unfold densF
  refine Finset.sum_congr rfl fun f _ => ?_
  have hsp : Submodule.span ℝ (Set.range fun i => ray (fun i => s i • u i) (f i)) =
      Submodule.span ℝ (Set.range fun i => ray u (f i)) := by
    simp only [ray_smul]
    exact span_range_smul (fun i => ray u (f i)) (fun i => s (f i).1) fun i => (hs _).ne'
  have hc : (∃ t : Fin r → ℝ, (∀ i, 0 < t i) ∧
      η = ∑ i, t i • ray (fun i => s i • u i) (f i)) ↔
      ∃ t : Fin r → ℝ, (∀ i, 0 < t i) ∧ η = ∑ i, t i • ray u (f i) := by
    simp only [ray_smul]
    constructor
    · rintro ⟨t, ht, he⟩
      refine ⟨fun i => t i * s (f i).1, fun i => mul_pos (ht i) (hs _), ?_⟩
      rw [he]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_smul]
    · rintro ⟨t, ht, he⟩
      refine ⟨fun i => t i * (s (f i).1)⁻¹, fun i => mul_pos (ht i) (inv_pos.2 (hs _)), ?_⟩
      rw [he]
      exact Finset.sum_congr rfl fun i _ => by
        rw [smul_smul, mul_assoc, inv_mul_cancel₀ (hs _).ne', mul_one]
  have hP : 0 < ∏ i, s (f i).1 := Finset.prod_pos fun i _ => hs _
  have hdet : Matrix.det (Matrix.of fun i j =>
      dot (ray (fun i => s i • u i) (f i)) (ray (fun i => s i • u i) (f j))) =
      (∏ i, s (f i).1) ^ 2 *
        Matrix.det (Matrix.of fun i j => dot (ray u (f i)) (ray u (f j))) := by
    simp only [ray_smul, dot_smul_smul]
    have e1 := Matrix.det_mul_column (fun i => s (f i).1)
      (Matrix.of fun i j => s (f j).1 * dot (ray u (f i)) (ray u (f j)))
    have e2 := Matrix.det_mul_row (fun i => s (f i).1)
      (Matrix.of fun i j => dot (ray u (f i)) (ray u (f j)))
    simp only [Matrix.of_apply] at e1 e2
    rw [e1, e2]
    ring
  have hprod : ∏ i, g' i (ray (fun i => s i • u i) (f i)) =
      (∏ i, s (f i).1)⁻¹ * ∏ i, g i (ray u (f i)) := by
    rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => h i (f i)
  have hval : Real.sqrt (Matrix.det (Matrix.of fun i j =>
      dot (ray (fun i => s i • u i) (f i)) (ray (fun i => s i • u i) (f j)))) *
        ∏ i, g' i (ray (fun i => s i • u i) (f i)) =
      Real.sqrt (Matrix.det (Matrix.of fun i j => dot (ray u (f i)) (ray u (f j)))) *
        ∏ i, g i (ray u (f i)) := by
    rw [hdet, hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hP.le]
    field_simp
  simp only [hsp, hc, hval]

lemma density_smul {n : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n) (s : ι → ℝ)
    (hs : ∀ i, 0 < s i) (F : Submodule ℝ (Space n)) (η : Space n)
    (l' l : List (Space n → ℝ)) (h : List.Forall₂ (Rel u s) l' l) :
    density (fun i => s i • u i) F η l' = density u F η l := by
  rw [density_eq_densF _ F η l' h.length_eq.symm, density_eq_densF u F η l rfl]
  exact densF_smul u s hs F η _ _ fun i => (List.forall₂_iff_get.1 h).2 i.val _ _

lemma rel_zero {n : ℕ} {ι : Type} (u : ι → Space n) (s : ι → ℝ) : Rel u s 0 0 := by
  intro p
  simp

lemma rel_getD {n : ℕ} {ι : Type} (u : ι → Space n) (s : ι → ℝ) (l' l : List (Space n → ℝ))
    (h : List.Forall₂ (Rel u s) l' l) : ∀ m, Rel u s (l'.getD m 0) (l.getD m 0) := by
  induction h with
  | nil => intro m; simpa using rel_zero u s
  | cons h _ ih =>
    intro m
    cases m with
    | zero => simpa using h
    | succ m => simpa using ih m

lemma rows_det {n : ℕ} {ι : Type} (u : ι → Space n) (s : ι → ℝ) (f : Fin n → ι) :
    (rows (fun i => s i • u i) f).det = (∏ i, s (f i)) * (rows u f).det := by
  rw [← Matrix.det_mul_column]
  rfl

lemma rows_update_det {n : ℕ} {ι : Type} (u : ι → Space n) (s : ι → ℝ) (hs : ∀ i, 0 < s i)
    (f : Fin n → ι) (i : Fin n) (ξ : Space n) : ∃ c : ℝ, 0 < c ∧
    ((rows (fun i => s i • u i) f).updateRow i ξ).det = c * ((rows u f).updateRow i ξ).det := by
  refine ⟨∏ a, (if a = i then 1 else s (f a)), Finset.prod_pos fun a _ => ?_, ?_⟩
  · split_ifs
    · exact one_pos
    · exact hs _
  · rw [← Matrix.det_mul_column]
    congr 1
    ext a b
    by_cases ha : a = i
    · subst ha
      simp
    · simp [ha, rows]

lemma sign_pos_mul (c r : ℝ) (hc : 0 < c) : Real.sign (c * r) = Real.sign r := by
  rcases lt_trichotomy r 0 with h | h | h
  · rw [Real.sign_of_neg h, Real.sign_of_neg (mul_neg_of_pos_of_neg hc h)]
  · rw [h, mul_zero]
  · rw [Real.sign_of_pos h, Real.sign_of_pos (mul_pos hc h)]

lemma vsign_smul {n : ℕ} {ι : Type} (u : ι → Space n) (s : ι → ℝ) (hs : ∀ i, 0 < s i)
    (ξ : Space n) (f : Fin n → ι) (i : Fin n) :
    vsign (fun i => s i • u i) ξ f i = vsign u ξ f i := by
  unfold vsign
  obtain ⟨c, hc, he⟩ := rows_update_det u s hs f i ξ
  have hP : 0 < ∏ i, s (f i) := Finset.prod_pos fun i _ => hs _
  rw [he, rows_det, mul_mul_mul_comm]
  exact sign_pos_mul _ _ (mul_pos hc hP)

lemma generic_smul {n : ℕ} {ι : Type} (u : ι → Space n) (s : ι → ℝ) (hs : ∀ i, 0 < s i)
    (ξ : Space n) (hξ : generic u ξ) : generic (fun i => s i • u i) ξ := by
  intro f i h
  obtain ⟨c, hc, he⟩ := rows_update_det u s hs f i ξ
  rw [he]
  rw [rows_det] at h
  exact mul_ne_zero hc.ne' (hξ f i (right_ne_zero_of_mul h))

lemma topProduct_smul {n : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n) (s : ι → ℝ)
    (hs : ∀ i, 0 < s i) (ξ : Space n) (hξ : generic u ξ)
    (l' l : List (Space n → ℝ)) (h : List.Forall₂ (Rel u s) l' l) :
    topProduct (fun i => s i • u i) ξ l' = topProduct u ξ l := by
  unfold topProduct
  refine Finset.sum_congr rfl fun f _ => ?_
  have hP : 0 < ∏ i, s (f i) := Finset.prod_pos fun i _ => hs _
  rw [rows_det, abs_mul, abs_of_pos hP]
  by_cases hd : (rows u f).det = 0
  · simp [hd]
  have hprod : ∏ i : Fin n, (l'.getD i.val 0) (vsign (fun i => s i • u i) ξ f i • (s (f i) • u (f i)))
      = (∏ i, s (f i))⁻¹ * ∏ i : Fin n, (l.getD i.val 0) (vsign u ξ f i • u (f i)) := by
    rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [vsign_smul u s hs]
    have hr := rel_getD u s l' l h i.val
    rcases Real.sign_apply_eq_of_ne_zero _ (mul_ne_zero (hξ f i hd) hd) with hv | hv
    · have hv' : vsign u ξ f i = -1 := hv
      rw [hv']
      simpa [ray] using hr (f i, false)
    · have hv' : vsign u ξ f i = 1 := hv
      rw [hv']
      simpa [ray] using hr (f i, true)
  rw [hprod]
  field_simp

lemma forall₂_ofFn {α β : Type*} {R : α → β → Prop} : ∀ {k : ℕ} (f : Fin k → α) (g : Fin k → β),
    (∀ i, R (f i) (g i)) → List.Forall₂ R (List.ofFn f) (List.ofFn g)
  | 0, _, _, _ => by simp
  | k + 1, f, g, h => by
    rw [List.ofFn_succ, List.ofFn_succ]
    exact List.Forall₂.cons (h 0) (forall₂_ofFn _ _ fun i => h i.succ)

lemma forall₂_append' {α β : Type*} {R : α → β → Prop} {a c : List α} {b d : List β}
    (h : List.Forall₂ R a b) (h' : List.Forall₂ R c d) : List.Forall₂ R (a ++ c) (b ++ d) := by
  induction h with
  | nil => exact h'
  | cons h _ ih => exact List.Forall₂.cons h ih

lemma forall₂_neg {n : ℕ} {ι : Type} {u : ι → Space n} {s : ι → ℝ} {l' l : List (Space n → ℝ)}
    (h : List.Forall₂ (Rel u s) l' l) :
    List.Forall₂ (Rel u s) (l'.map (fun w v => w (-v))) (l.map (fun w v => w (-v))) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons h _ ih => exact List.Forall₂.cons h.neg ih

/-- The rescaled combination. -/
private noncomputable def rescale {n k : ℕ} {ι : Type} (u : ι → Space n) (s : ι → ℝ)
    (x : List (ℝ × (Fin k → Space n → ℝ))) : List (ℝ × (Fin k → Space n → ℝ)) :=
  x.map fun a => (a.1, fun i => resc u s (a.2 i))

theorem main : H1 → H2 → OMA.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1.H2 := by
  intro h1 h2 k hk ι _ hcard u hind hsp ξ hξ c₀ hc₀ x hx hsym hz
  have hz : cycleZero u x [c₀] := hz
  have hsym : ∀ (F : Submodule ℝ (Space (2 * k))) (η : Space (2 * k)),
    classDensity u F (-η) x [] = classDensity u F η x [] := hsym
  have hξ : generic u ξ := hξ
  show 0 ≤ massHodge u ξ x [] ∧ (massHodge u ξ x [] = 0 → cycleZero u x [])
  obtain ⟨s, hsdef⟩ : ∃ s : ι → ℝ, s = fun i => c₀ (u i) := ⟨_, rfl⟩
  have hs : ∀ i, 0 < s i := fun i => by rw [hsdef]; exact (hc₀ i).2
  have hne : ∀ i, u i ≠ 0 := by
    intro i
    have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
    obtain ⟨j, hj⟩ := exists_ne i
    have := (hind i j hj.symm).ne_zero 0
    simpa using this
  have hne' : ∀ i, s i • u i ≠ 0 := fun i => smul_ne_zero (hs i).ne' (hne i)
  have hind' : ∀ i j, i ≠ j → LinearIndependent ℝ ![s i • u i, s j • u j] := by
    intro i j hij
    rw [LinearIndependent.pair_iff' (hne' i)]
    intro a ha
    refine (LinearIndependent.pair_iff' (hne i)).1 (hind i j hij) ((s j)⁻¹ * (a * s i)) ?_
    rw [mul_smul, mul_smul, ha, smul_smul, inv_mul_cancel₀ (hs j).ne', one_smul]
  have hsp' : Submodule.span ℝ (Set.range fun i => s i • u i) = ⊤ := by
    rw [span_range_smul u s fun i => (hs i).ne', hsp]
  have hrel : ∀ w : Space (2 * k) → ℝ, Rel u s (resc u s w) w :=
    resc_rel u s (ray_inj _ hne' hind')
  have hone : Rel u s (fun _ => 1) c₀ := by
    rintro ⟨i, b⟩
    have hb : c₀ (ray u (i, b)) = s i := by
      cases b
      · simpa [ray, hsdef] using (hc₀ i).1
      · simp [ray, hsdef]
    show (1 : ℝ) = (s i)⁻¹ * c₀ (ray u (i, b))
    rw [hb, inv_mul_cancel₀ (hs i).ne']
  have hcd : ∀ (tail' tail : List (Space (2 * k) → ℝ)), List.Forall₂ (Rel u s) tail' tail →
      ∀ F η, classDensity (fun i => s i • u i) F η (rescale u s x) tail' =
        classDensity u F η x tail := by
    intro tail' tail ht F η
    unfold classDensity rescale
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun a _ => ?_
    show a.1 * _ = _
    congr 1
    exact density_smul u s hs F η _ _
      (forall₂_append' (forall₂_ofFn _ _ fun i => hrel (a.2 i)) ht)
  have himg : ∀ T : Set ι, Submodule.span ℝ ((fun i => s i • u i) '' T) =
      Submodule.span ℝ (u '' T) := by
    intro T
    have := span_range_smul (fun i : T => u i) (fun i : T => s i) fun i => (hs i).ne'
    rw [Set.image_eq_range, Set.image_eq_range]
    exact this
  have hprim : primitiveSym (fun i => s i • u i) (rescale u s x) := by
    refine ⟨fun a ha i => ?_, fun F η => ?_, fun F hF η hη hg => ?_⟩
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      rw [← hx b hb i]
      refine Finset.sum_congr rfl fun j _ => ?_
      have e1 : resc u s (b.2 i) (s j • u j) = (s j)⁻¹ * b.2 i (u j) := by
        simpa [ray] using hrel (b.2 i) (j, true)
      have e2 : resc u s (b.2 i) (-(s j • u j)) = (s j)⁻¹ * b.2 i (-u j) := by
        simpa [ray] using hrel (b.2 i) (j, false)
      show (resc u s (b.2 i) (s j • u j) - resc u s (b.2 i) (-(s j • u j))) • s j • u j = _
      rw [e1, e2, smul_smul]
      congr 1
      have := (hs j).ne'
      field_simp
    · rw [hcd [] [] List.Forall₂.nil, hcd [] [] List.Forall₂.nil, hsym]
    · show classDensity (fun i => s i • u i) F η (rescale u s x) [fun _ => 1] = 0
      rw [hcd [fun _ => 1] [c₀] (List.Forall₂.cons hone List.Forall₂.nil)]
      refine hz F hF η hη fun T hT => ?_
      have := hg T
      rw [himg T] at this
      exact this hT
  have hhodge : massHodge (fun i => s i • u i) ξ (rescale u s x) [] = massHodge u ξ x [] := by
    unfold massHodge rescale
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun a _ => ?_
    simp only [Function.comp_apply]
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun b _ => ?_
    show (-1 : ℝ) ^ k * a.1 * b.1 * _ = _
    congr 1
    exact topProduct_smul u s hs ξ hξ _ _ (forall₂_append'
      (forall₂_neg (forall₂_ofFn _ _ fun i => hrel (a.2 i)))
      (forall₂_append' (forall₂_ofFn _ _ fun i => hrel (b.2 i)) List.Forall₂.nil))
  obtain ⟨hp, hq⟩ := unit_case h1 h2 hk hcard (fun i => s i • u i) hind' hsp' ξ
    (generic_smul u s hs ξ hξ) (rescale u s x) hprim
  rw [hhodge] at hp hq
  refine ⟨hp, fun h0 F hF η hη hg => ?_⟩
  have hc := hq h0 F hF η hη fun T hT => by
    rw [himg T] at hT ⊢
    exact hg T hT
  have hc' : classDensity (fun i => s i • u i) F η (rescale u s x) [] = 0 := hc
  rw [hcd [] [] List.Forall₂.nil] at hc'
  exact hc'

end OMA.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1
