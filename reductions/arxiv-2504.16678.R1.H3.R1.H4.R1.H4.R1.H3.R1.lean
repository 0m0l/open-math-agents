import OMAReductions.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1
import Mathlib

/-!
Splitting of the middle-degree finite Hodge-Riemann relations (n = 2 * k) by central symmetry.

-- Credit: @bigdegenenergy

Central reflection acts on combinations of products of balanced masses. It commutes with
multiplication by an even ample mass, so the symmetric part and the antisymmetric part of a
primitive class are primitive. The two parts are orthogonal for the Hodge form, because the top
product does not change when the generic point ξ is replaced by -ξ.
* H1: the top product of n balanced masses is the same at ξ and at -ξ.
* H2: the Hodge-Riemann relations for classes with centrally symmetric density.
* H3: the Hodge-Riemann relations for classes with centrally antisymmetric density.
-/

namespace OMA.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1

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

/-- The top product of n balanced masses is the same at ξ and at -ξ. -/
def H1 : Prop :=
  ∀ (n : ℕ) (ι : Type) [Fintype ι] (u : ι → Space n) (ξ : Space n), generic u ξ →
    ∀ l : List (Space n → ℝ), l.length = n →
      (∀ w ∈ l, ∑ j, (w (u j) - w (-u j)) • u j = 0) →
      topProduct u (-ξ) l = topProduct u ξ l

/-- Middle-degree Hodge-Riemann relations for classes with centrally symmetric density. -/
def H2 : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (ι : Type) [Fintype ι], 2 * k < Fintype.card ι →
    ∀ (u : ι → Space (2 * k)),
    (∀ i j, i ≠ j → LinearIndependent ℝ ![u i, u j]) → Submodule.span ℝ (Set.range u) = ⊤ →
    ∀ ξ : Space (2 * k), generic u ξ →
    ∀ (c₀ : Space (2 * k) → ℝ),
      (∀ i, c₀ (-u i) = c₀ (u i) ∧ 0 < c₀ (u i)) →
    ∀ x : List (ℝ × (Fin k → Space (2 * k) → ℝ)),
      (∀ a ∈ x, ∀ i, ∑ j, (a.2 i (u j) - a.2 i (-u j)) • u j = 0) →
      (∀ (F : Submodule ℝ (Space (2 * k))) (η : Space (2 * k)),
        classDensity u F (-η) x [] = classDensity u F η x []) →
      cycleZero u x [c₀] →
      0 ≤ massHodge u ξ x [] ∧ (massHodge u ξ x [] = 0 → cycleZero u x [])

/-- Middle-degree Hodge-Riemann relations for classes with centrally antisymmetric density. -/
def H3 : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (ι : Type) [Fintype ι], 2 * k < Fintype.card ι →
    ∀ (u : ι → Space (2 * k)),
    (∀ i j, i ≠ j → LinearIndependent ℝ ![u i, u j]) → Submodule.span ℝ (Set.range u) = ⊤ →
    ∀ ξ : Space (2 * k), generic u ξ →
    ∀ (c₀ : Space (2 * k) → ℝ),
      (∀ i, c₀ (-u i) = c₀ (u i) ∧ 0 < c₀ (u i)) →
    ∀ x : List (ℝ × (Fin k → Space (2 * k) → ℝ)),
      (∀ a ∈ x, ∀ i, ∑ j, (a.2 i (u j) - a.2 i (-u j)) • u j = 0) →
      (∀ (F : Submodule ℝ (Space (2 * k))) (η : Space (2 * k)),
        classDensity u F (-η) x [] = -classDensity u F η x []) →
      cycleZero u x [c₀] →
      0 ≤ massHodge u ξ x [] ∧ (massHodge u ξ x [] = 0 → cycleZero u x [])

/-! ### Reflection of densities -/

lemma ray_not {n : ℕ} {ι : Type} (u : ι → Space n) (p : ι × Bool) :
    ray u (p.1, !p.2) = -ray u p := by
  rcases p with ⟨i, b⟩
  cases b <;> simp [ray]

lemma dot_neg_neg {n : ℕ} (a b : Space n) : dot (-a) (-b) = dot a b := by
  simp [dot]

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
private def flip {n k : ℕ} (a : ℝ × (Fin k → Space n → ℝ)) : ℝ × (Fin k → Space n → ℝ) :=
  (a.1, fun i v => a.2 i (-v))

/-- Reflection of all masses in a product, with the opposite coefficient. -/
private def nflip {n k : ℕ} (a : ℝ × (Fin k → Space n → ℝ)) : ℝ × (Fin k → Space n → ℝ) :=
  (-a.1, fun i v => a.2 i (-v))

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

lemma classDensity_nflip {n k : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n)
    (F : Submodule ℝ (Space n)) (η : Space n) (x : List (ℝ × (Fin k → Space n → ℝ)))
    (tail : List (Space n → ℝ)) (ht : ∀ w ∈ tail, ∀ j, w (-u j) = w (u j)) :
    classDensity u F η (x.map nflip) tail = -classDensity u F (-η) x tail := by
  rw [← classDensity_flip u F η x tail ht]
  unfold classDensity
  induction x with
  | nil => simp
  | cons a x ih =>
    simp only [List.map_cons, List.sum_cons, ih, neg_add]
    congr 1
    show -a.1 * _ = -(a.1 * _)
    rw [neg_mul]
    rfl

/-- A class with zero density has zero density at the reflected points. -/
lemma classDensity_zero_neg {n k : ℕ} {ι : Type} [Fintype ι] {u : ι → Space n}
    {x : List (ℝ × (Fin k → Space n → ℝ))} {tail : List (Space n → ℝ)}
    (h : cycleZero u x tail) (F : Submodule ℝ (Space n))
    (hF : Module.finrank ℝ F = k + tail.length) (η : Space n) (hη : η ∈ F)
    (hg : ∀ T : Set ι, Submodule.span ℝ (u '' T) < F → η ∉ Submodule.span ℝ (u '' T)) :
    classDensity u F (-η) x tail = 0 :=
  h F hF (-η) (F.neg_mem hη) fun T hT hm => hg T hT (by simpa using Submodule.neg_mem _ hm)

/-! ### Reflection of the Hodge form -/

/-- The bilinear Hodge form. -/
private noncomputable def form {n k : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n) (ξ : Space n)
    (x y : List (ℝ × (Fin k → Space n → ℝ))) : ℝ :=
  (x.map fun a => (y.map fun b => (-1 : ℝ) ^ k * a.1 * b.1 *
    topProduct u ξ ((List.ofFn a.2).map (fun w v => w (-v)) ++ (List.ofFn b.2 ++ []))).sum).sum

lemma vsign_neg {n : ℕ} {ι : Type} (u : ι → Space n) (ξ : Space n) (f : Fin n → ι) (i : Fin n) :
    vsign u (-ξ) f i = -vsign u ξ f i := by
  unfold vsign
  have h : ((rows u f).updateRow i (-ξ)).det = -((rows u f).updateRow i ξ).det := by
    have := Matrix.det_updateRow_smul (rows u f) i (-1 : ℝ) ξ
    simpa using this
  rw [h, neg_mul, Real.sign_neg]

lemma topProduct_map_neg {n : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n) (ξ : Space n)
    (l : List (Space n → ℝ)) :
    topProduct u ξ (l.map (fun w v => w (-v))) = topProduct u (-ξ) l := by
  unfold topProduct
  refine Finset.sum_congr rfl fun f _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have h : (l.map (fun (w : Space n → ℝ) v => w (-v))).getD i.val 0 =
      (fun v => (l.getD i.val 0) (-v)) :=
    List.getD_map (n := i.val) l 0 (fun (w : Space n → ℝ) v => w (-v))
  rw [h, vsign_neg, neg_smul]

lemma balanced_neg {n : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n) (w : Space n → ℝ)
    (h : ∑ j, (w (u j) - w (-u j)) • u j = 0) :
    ∑ j, (w (-u j) - w (- -u j)) • u j = 0 := by
  rw [← neg_eq_zero, ← Finset.sum_neg_distrib, ← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [neg_neg, ← neg_smul, neg_sub]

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

lemma sum_map_neg' {α : Type*} (l : List α) (f g : α → ℝ) (h : ∀ a, f a = -g a) :
    (l.map f).sum = -(l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, h]; ring

lemma form_nflip_left {n k : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n) (ξ : Space n)
    (x y : List (ℝ × (Fin k → Space n → ℝ))) :
    form u ξ (x.map nflip) y = -form u ξ (x.map flip) y := by
  unfold form
  rw [List.map_map, List.map_map]
  refine sum_map_neg' x _ _ fun a => ?_
  refine sum_map_neg' y _ _ fun b => ?_
  simp only [flip, nflip]
  ring

lemma form_nflip_right {n k : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n) (ξ : Space n)
    (x y : List (ℝ × (Fin k → Space n → ℝ))) :
    form u ξ x (y.map nflip) = -form u ξ x (y.map flip) := by
  unfold form
  refine sum_map_neg' x _ _ fun a => ?_
  rw [List.map_map, List.map_map]
  refine sum_map_neg' y _ _ fun b => ?_
  simp only [Function.comp_apply, flip, nflip]
  ring

lemma form_flip (h1 : H1) {k : ℕ} {ι : Type} [Fintype ι] (u : ι → Space (2 * k))
    (ξ : Space (2 * k)) (hξ : generic u ξ) (x y : List (ℝ × (Fin k → Space (2 * k) → ℝ)))
    (hx : ∀ a ∈ x, ∀ i, ∑ j, (a.2 i (u j) - a.2 i (-u j)) • u j = 0)
    (hy : ∀ a ∈ y, ∀ i, ∑ j, (a.2 i (u j) - a.2 i (-u j)) • u j = 0) :
    form u ξ (x.map flip) (y.map flip) = form u ξ x y := by
  unfold form
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun a ha => ?_
  simp only [Function.comp_apply]
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun b hb => ?_
  simp only [Function.comp_apply]
  show (-1 : ℝ) ^ k * a.1 * b.1 * _ = _
  congr 1
  have hl : (List.ofFn (flip a).2).map (fun (w : Space (2 * k) → ℝ) v => w (-v)) ++
      (List.ofFn (flip b).2 ++ []) =
      ((List.ofFn a.2).map (fun (w : Space (2 * k) → ℝ) v => w (-v)) ++
        (List.ofFn b.2 ++ [])).map (fun (w : Space (2 * k) → ℝ) v => w (-v)) := by
    simp only [List.map_append, List.map_ofFn, List.map_nil]
    rfl
  rw [hl, topProduct_map_neg]
  refine h1 (2 * k) ι u ξ hξ _ (by simp; omega) fun w hw => ?_
  rcases List.mem_append.1 hw with hw | hw
  · obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.1 hw
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hw₀
    exact balanced_neg u _ (hx a ha i)
  · rw [List.append_nil] at hw
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hw
    exact hy b hb i

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1.H3 := by
  intro h1 h2 h3 k hk ι _ hcard u hind hsp ξ hξ c₀ hc₀ x hx hz
  have hz : cycleZero u x [c₀] := hz
  have hc : ∀ w ∈ [c₀], ∀ j, w (-u j) = w (u j) := by
    intro w hw j
    rw [List.mem_singleton.1 hw]
    exact (hc₀ j).1
  have hnil : ∀ w ∈ ([] : List (Space (2 * k) → ℝ)), ∀ j, w (-u j) = w (u j) := by
    intro w hw
    simp at hw
  have hbs : ∀ a ∈ x ++ x.map flip, ∀ i, ∑ j, (a.2 i (u j) - a.2 i (-u j)) • u j = 0 := by
    intro a ha i
    rcases List.mem_append.1 ha with ha | ha
    · exact hx a ha i
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      exact balanced_neg u _ (hx b hb i)
  have hbd : ∀ a ∈ x ++ x.map nflip, ∀ i, ∑ j, (a.2 i (u j) - a.2 i (-u j)) • u j = 0 := by
    intro a ha i
    rcases List.mem_append.1 ha with ha | ha
    · exact hx a ha i
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      exact balanced_neg u _ (hx b hb i)
  obtain ⟨ps, qs⟩ := h2 k hk ι hcard u hind hsp ξ hξ c₀ hc₀ (x ++ x.map flip) hbs
    (fun F η => by
      rw [classDensity_append, classDensity_append, classDensity_flip u F _ x [] hnil,
        classDensity_flip u F _ x [] hnil, neg_neg, add_comm])
    (fun F hF η hη hg => by
      show classDensity u F η (x ++ x.map flip) [c₀] = 0
      rw [classDensity_append, classDensity_flip u F η x _ hc,
        classDensity_zero_neg hz F hF η hη hg, add_zero]
      exact hz F hF η hη hg)
  obtain ⟨pd, qd⟩ := h3 k hk ι hcard u hind hsp ξ hξ c₀ hc₀ (x ++ x.map nflip) hbd
    (fun F η => by
      rw [classDensity_append, classDensity_append, classDensity_nflip u F _ x [] hnil,
        classDensity_nflip u F _ x [] hnil, neg_neg]
      ring)
    (fun F hF η hη hg => by
      show classDensity u F η (x ++ x.map nflip) [c₀] = 0
      rw [classDensity_append, classDensity_nflip u F η x _ hc,
        classDensity_zero_neg hz F hF η hη hg, neg_zero, add_zero]
      exact hz F hF η hη hg)
  have hff := form_flip h1 u ξ hξ x x hx hx
  have es : massHodge u ξ (x ++ x.map flip) [] = form u ξ x x + form u ξ x (x.map flip) +
      (form u ξ (x.map flip) x + form u ξ (x.map flip) (x.map flip)) := by
    show form u ξ (x ++ x.map flip) (x ++ x.map flip) = _
    rw [form_append_left, form_append_right, form_append_right]
  have ed : massHodge u ξ (x ++ x.map nflip) [] = form u ξ x x - form u ξ x (x.map flip) -
      form u ξ (x.map flip) x + form u ξ (x.map flip) (x.map flip) := by
    show form u ξ (x ++ x.map nflip) (x ++ x.map nflip) = _
    rw [form_append_left, form_append_right, form_append_right, form_nflip_left, form_nflip_left,
      form_nflip_right, form_nflip_right]
    ring
  have key : massHodge u ξ (x ++ x.map flip) [] + massHodge u ξ (x ++ x.map nflip) [] =
      4 * form u ξ x x := by
    rw [es, ed, hff]; ring
  show 0 ≤ form u ξ x x ∧ (form u ξ x x = 0 → cycleZero u x [])
  refine ⟨by linarith, fun h0 => ?_⟩
  have zs := qs (by linarith)
  have zd := qd (by linarith)
  intro F hF η hη hg
  have a1 : classDensity u F η (x ++ x.map flip) [] = 0 := zs F hF η hη hg
  have a2 : classDensity u F η (x ++ x.map nflip) [] = 0 := zd F hF η hη hg
  rw [classDensity_append, classDensity_flip u F η x [] hnil] at a1
  rw [classDensity_append, classDensity_nflip u F η x [] hnil] at a2
  show classDensity u F η x [] = 0
  linarith

end OMA.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1
