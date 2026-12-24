import OMAReductions.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1
import Mathlib

/-!
Parity normal form for the middle-degree Hodge-Riemann inequality with the constant mass 1.

-- Credit: @bigdegenenergy

Every mass is the sum of an even mass and an odd mass. The odd part of a balanced mass is a linear
dependence of the family. Expand every product and keep the terms with an even number of odd
factors. If the density of x is centrally symmetric, then the kept part has the same density as x.
* H1: the Hodge form depends only on the density. A class with zero density at generic points
  pairs to zero with every class, on both sides.
* H2: the inequality in dimension 4 (k = 2) for combinations of products of even masses and an
  even number of odd masses (linear dependences). The form has no reflection.
* H3: the same inequality for k at least 3.
-/

namespace OMA.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1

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

/-- The bilinear Hodge form. -/
private noncomputable def form {n k : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n) (ξ : Space n)
    (x y : List (ℝ × (Fin k → Space n → ℝ))) : ℝ :=
  (x.map fun a => (y.map fun b => (-1 : ℝ) ^ k * a.1 * b.1 *
    topProduct u ξ ((List.ofFn a.2).map (fun w v => w (-v)) ++ (List.ofFn b.2 ++ []))).sum).sum

/-- Every product in x has only even masses and odd masses, the number of odd masses is even, and
every odd mass is a linear dependence of the family u. -/
private def parityForm {n k : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n)
    (x : List (ℝ × (Fin k → Space n → ℝ))) : Prop :=
  ∀ a ∈ x, ∃ S : Finset (Fin k), Even S.card ∧ ∀ i,
    (i ∈ S → (∀ v, a.2 i (-v) = -a.2 i v) ∧ ∑ j, a.2 i (u j) • u j = 0) ∧
    (i ∉ S → ∀ v, a.2 i (-v) = a.2 i v)

/-- The Hodge value without reflection. -/
private noncomputable def plainHodge {n k : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n)
    (ξ : Space n) (x : List (ℝ × (Fin k → Space n → ℝ))) : ℝ :=
  (x.map fun a => (x.map fun b => (-1 : ℝ) ^ k * a.1 * b.1 *
    topProduct u ξ (List.ofFn a.2 ++ List.ofFn b.2)).sum).sum

/-- The Hodge form depends only on the density. -/
def H1 : Prop :=
  ∀ (k : ℕ) (ι : Type) [Fintype ι] (u : ι → Space (2 * k)) (ξ : Space (2 * k)), generic u ξ →
    ∀ x : List (ℝ × (Fin k → Space (2 * k) → ℝ)), cycleZero u x [] →
    ∀ y : List (ℝ × (Fin k → Space (2 * k) → ℝ)), form u ξ x y = 0 ∧ form u ξ y x = 0

/-- The Hodge-Riemann inequality in dimension 4 for combinations in parity form. -/
def H2 : Prop :=
  ∀ (ι : Type) [Fintype ι], 2 * 2 < Fintype.card ι → ∀ (u : ι → Space (2 * 2)),
    (∀ i j, i ≠ j → LinearIndependent ℝ ![u i, u j]) → Submodule.span ℝ (Set.range u) = ⊤ →
    ∀ ξ : Space (2 * 2), generic u ξ →
    ∀ x : List (ℝ × (Fin 2 → Space (2 * 2) → ℝ)), parityForm u x →
      cycleZero u x [fun _ => 1] → 0 ≤ plainHodge u ξ x

/-- The Hodge-Riemann inequality in dimension 2 * k, for k at least 3, in parity form. -/
def H3 : Prop :=
  ∀ (k : ℕ), 3 ≤ k → ∀ (ι : Type) [Fintype ι], 2 * k < Fintype.card ι →
    ∀ (u : ι → Space (2 * k)),
    (∀ i j, i ≠ j → LinearIndependent ℝ ![u i, u j]) → Submodule.span ℝ (Set.range u) = ⊤ →
    ∀ ξ : Space (2 * k), generic u ξ →
    ∀ x : List (ℝ × (Fin k → Space (2 * k) → ℝ)), parityForm u x →
      cycleZero u x [fun _ => 1] → 0 ≤ plainHodge u ξ x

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

/-! ### Bilinearity -/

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

lemma classDensity_scal {n k : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n)
    (F : Submodule ℝ (Space n)) (η : Space n) (t : ℝ) (x : List (ℝ × (Fin k → Space n → ℝ)))
    (tail : List (Space n → ℝ)) :
    classDensity u F η (scal t x) tail = t * classDensity u F η x tail := by
  unfold classDensity scal
  rw [List.map_map]
  refine sum_map_scal x _ _ t fun a => ?_
  simp only [Function.comp_apply]
  ring

/-! ### Parity expansion -/

/-- The product with the odd part of the masses in S and the even part of the other masses. -/
private noncomputable def par {n k : ℕ} (a : ℝ × (Fin k → Space n → ℝ)) (S : Finset (Fin k)) :
    ℝ × (Fin k → Space n → ℝ) :=
  (a.1, fun i v => if i ∈ S then (a.2 i v - a.2 i (-v)) / 2 else (a.2 i v + a.2 i (-v)) / 2)

private def evens (k : ℕ) : Finset (Finset (Fin k)) :=
  (Finset.univ : Finset (Fin k)).powerset.filter fun S => Even S.card

/-- The terms with an even number of odd factors. -/
private noncomputable def expand {n k : ℕ} (x : List (ℝ × (Fin k → Space n → ℝ))) :
    List (ℝ × (Fin k → Space n → ℝ)) :=
  x.flatMap fun a => (evens k).toList.map (par a)

lemma prod_parity {k : ℕ} (p q : Fin k → ℝ) :
    ∑ S ∈ evens k, ∏ i, (if i ∈ S then (p i - q i) / 2 else (p i + q i) / 2) =
      (∏ i, p i + ∏ i, q i) / 2 := by
  classical
  have hp : ∏ i, p i = ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
      ∏ i, (if i ∈ S then (p i - q i) / 2 else (p i + q i) / 2) := by
    have h := Finset.prod_add (fun i => (p i - q i) / 2) (fun i => (p i + q i) / 2)
      (Finset.univ : Finset (Fin k))
    rw [show ∏ i, p i = ∏ i, ((p i - q i) / 2 + (p i + q i) / 2) from
      Finset.prod_congr rfl fun i _ => by ring, h]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_ite]
    congr 1
    · exact Finset.prod_congr (by ext; simp) fun _ _ => rfl
    · exact Finset.prod_congr (by ext; simp) fun _ _ => rfl
  have hq : ∏ i, q i = ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
      (-1 : ℝ) ^ S.card * ∏ i, (if i ∈ S then (p i - q i) / 2 else (p i + q i) / 2) := by
    have h := Finset.prod_add (fun i => -((p i - q i) / 2)) (fun i => (p i + q i) / 2)
      (Finset.univ : Finset (Fin k))
    rw [show ∏ i, q i = ∏ i, (-((p i - q i) / 2) + (p i + q i) / 2) from
      Finset.prod_congr rfl fun i _ => by ring, h]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_ite, Finset.prod_neg, mul_assoc]
    congr 2
    · exact Finset.prod_congr (by ext; simp) fun _ _ => rfl
    · exact Finset.prod_congr (by ext; simp) fun _ _ => rfl
  rw [hp, hq, ← Finset.sum_add_distrib, Finset.sum_div, evens, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hS : Even S.card
  · rw [if_pos hS, hS.neg_one_pow]; ring
  · rw [if_neg hS, (Nat.not_even_iff_odd.1 hS).neg_one_pow]; ring

open Classical in
lemma density_split {n k : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n)
    (F : Submodule ℝ (Space n)) (η : Space n) (g : Fin k → Space n → ℝ)
    (tail : List (Space n → ℝ)) :
    density u F η (List.ofFn g ++ tail) = ∑ f : Fin (k + tail.length) → ι × Bool,
      (if Submodule.span ℝ (Set.range fun i => ray u (f i)) = F ∧
        ∃ t : Fin (k + tail.length) → ℝ, (∀ i, 0 < t i) ∧ η = ∑ i, t i • ray u (f i) then
      Real.sqrt (Matrix.det (Matrix.of fun i j => dot (ray u (f i)) (ray u (f j)))) *
        ∏ j, tail.get j (ray u (f (Fin.natAdd k j)))
      else 0) * ∏ i, g i (ray u (f (Fin.castAdd tail.length i))) := by
  have h2 : k + tail.length = (List.ofFn g ++ tail).length := by simp
  rw [density_eq_densF u F η _ h2]
  unfold densF
  refine Finset.sum_congr rfl fun f _ => ?_
  have hp : ∏ i : Fin (k + tail.length), (List.ofFn g ++ tail).get (Fin.cast h2 i) (ray u (f i)) =
      (∏ i, g i (ray u (f (Fin.castAdd tail.length i)))) *
        ∏ j, tail.get j (ray u (f (Fin.natAdd k j))) := by
    rw [Fin.prod_univ_add]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      congr 1
      simp [List.getElem_append_left]
    · refine Finset.prod_congr rfl fun i _ => ?_
      congr 1
      have hq : ∀ (m1 m2 : ℕ) (h1 : m1 < tail.length) (h2 : m2 < tail.length), m1 = m2 →
          tail[m1] = tail[m2] := by
        rintro m _ h1 h2 rfl
        rfl
      simp only [List.get_eq_getElem, Fin.val_cast, Fin.val_natAdd]
      rw [List.getElem_append_right (by simp)]
      refine congrFun (hq _ _ _ _ ?_) _
      rw [List.length_ofFn]
      omega
  rw [hp]
  split_ifs
  · ring
  · ring

lemma density_par {n k : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n)
    (F : Submodule ℝ (Space n)) (η : Space n) (a : ℝ × (Fin k → Space n → ℝ))
    (tail : List (Space n → ℝ)) :
    ∑ S ∈ evens k, density u F η (List.ofFn (par a S).2 ++ tail) =
      (density u F η (List.ofFn a.2 ++ tail) + density u F η (List.ofFn (flip a).2 ++ tail)) / 2 := by
  simp only [density_split]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Finset.mul_sum, ← mul_add, mul_div_assoc]
  congr 1
  exact prod_parity (fun i => a.2 i (ray u (f (Fin.castAdd tail.length i))))
    (fun i => a.2 i (-ray u (f (Fin.castAdd tail.length i))))

lemma classDensity_expand {n k : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n)
    (F : Submodule ℝ (Space n)) (η : Space n) (x : List (ℝ × (Fin k → Space n → ℝ)))
    (tail : List (Space n → ℝ)) (ht : ∀ w ∈ tail, ∀ j, w (-u j) = w (u j)) :
    classDensity u F η (expand x) tail =
      (classDensity u F η x tail + classDensity u F (-η) x tail) / 2 := by
  rw [← classDensity_flip u F η x tail ht]
  induction x with
  | nil => simp [classDensity, expand]
  | cons a x ih =>
    have e1 : expand (a :: x) = (evens k).toList.map (par a) ++ expand x := by
      simp [expand]
    have e2 : classDensity u F η ((evens k).toList.map (par a)) tail =
        a.1 * ((density u F η (List.ofFn a.2 ++ tail) +
          density u F η (List.ofFn (flip a).2 ++ tail)) / 2) := by
      rw [← density_par, Finset.mul_sum, ← Finset.sum_map_toList]
      unfold classDensity
      rw [List.map_map]
      rfl
    have e3 : ∀ (b : ℝ × (Fin k → Space n → ℝ)) (z : List (ℝ × (Fin k → Space n → ℝ))),
        classDensity u F η (b :: z) tail =
          b.1 * density u F η (List.ofFn b.2 ++ tail) + classDensity u F η z tail := by
      intro b z
      simp [classDensity]
    rw [e1, classDensity_append, ih, e2, List.map_cons, e3, e3]
    show _ = (_ + (a.1 * _ + _)) / 2
    ring

lemma expand_parity {n k : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n)
    (x : List (ℝ × (Fin k → Space n → ℝ)))
    (hx : ∀ a ∈ x, ∀ i, ∑ j, (a.2 i (u j) - a.2 i (-u j)) • u j = 0) :
    parityForm u (expand x) := by
  intro b hb
  obtain ⟨a, ha, hb⟩ := List.mem_flatMap.1 hb
  obtain ⟨S, hS, rfl⟩ := List.mem_map.1 hb
  have hS' : Even S.card := (Finset.mem_filter.1 (Finset.mem_toList.1 hS)).2
  refine ⟨S, hS', fun i => ⟨fun hi => ⟨fun v => ?_, ?_⟩, fun hi v => ?_⟩⟩
  · simp only [par, if_pos hi, neg_neg]
    ring
  · have h := congrArg (fun v => (2⁻¹ : ℝ) • v) (hx a ha i)
    simp only [smul_zero, Finset.smul_sum, smul_smul] at h
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [par, if_pos hi]
    congr 1
    ring
  · simp only [par, if_neg hi, neg_neg]
    ring

/-! ### Removal of the reflection -/

lemma topProduct_unreflect {k : ℕ} {ι : Type} [Fintype ι] (u : ι → Space (2 * k))
    (ξ : Space (2 * k)) (g h : Fin k → Space (2 * k) → ℝ) (S : Finset (Fin k)) (hS : Even S.card)
    (h1 : ∀ i ∈ S, ∀ v, g i (-v) = -g i v) (h2 : ∀ i, i ∉ S → ∀ v, g i (-v) = g i v) :
    topProduct u ξ ((List.ofFn g).map (fun w v => w (-v)) ++ (List.ofFn h ++ [])) =
      topProduct u ξ (List.ofFn g ++ List.ofFn h) := by
  classical
  obtain ⟨σ, hσ⟩ : ∃ σ : ℕ → ℝ, σ = fun m =>
    if hm : m < k then (if (⟨m, hm⟩ : Fin k) ∈ S then -1 else 1) else 1 := ⟨_, rfl⟩
  have hprod : ∏ i : Fin (2 * k), σ i = 1 := by
    rw [Fin.prod_univ_eq_prod_range σ (2 * k), two_mul, Finset.prod_range_add]
    have e2 : ∏ m ∈ Finset.range k, σ (k + m) = 1 :=
      Finset.prod_eq_one fun m _ => by rw [hσ]; simp
    have e1 : ∏ m ∈ Finset.range k, σ m = 1 := by
      rw [← Fin.prod_univ_eq_prod_range σ k]
      have : ∀ i : Fin k, σ i = if i ∈ S then -1 else 1 := fun i => by rw [hσ]; simp
      simp only [this]
      rw [Finset.prod_ite]
      simp [hS.neg_one_pow]
    rw [e1, e2, one_mul]
  have key : ∀ (m : ℕ) (v : Space (2 * k)),
      (((List.ofFn g).map (fun (w : Space (2 * k) → ℝ) v => w (-v)) ++
        (List.ofFn h ++ [])).getD m 0) v = σ m * ((List.ofFn g ++ List.ofFn h).getD m 0) v := by
    intro m v
    rw [List.append_nil, hσ]
    by_cases hm : m < k
    · rw [List.getD_append _ _ _ _ (by simpa using hm), List.getD_append _ _ _ _ (by simpa using hm),
        List.getD_eq_getElem _ _ (by simpa using hm), List.getD_eq_getElem _ _ (by simpa using hm)]
      simp only [List.getElem_map, List.getElem_ofFn, dif_pos hm]
      by_cases hi : (⟨m, hm⟩ : Fin k) ∈ S
      · rw [if_pos hi, h1 _ hi]; ring
      · rw [if_neg hi, h2 _ hi]; ring
    · rw [List.getD_append_right _ _ _ _ (by simpa using hm),
        List.getD_append_right _ _ _ _ (by simpa using hm)]
      simp [dif_neg hm]
  unfold topProduct
  refine Finset.sum_congr rfl fun f _ => ?_
  congr 1
  simp only [key]
  rw [Finset.prod_mul_distrib, hprod, one_mul]

lemma form_eq_plain {k : ℕ} {ι : Type} [Fintype ι] (u : ι → Space (2 * k)) (ξ : Space (2 * k))
    (x : List (ℝ × (Fin k → Space (2 * k) → ℝ))) (hx : parityForm u x) :
    form u ξ x x = plainHodge u ξ x := by
  unfold form plainHodge
  congr 1
  refine List.map_congr_left fun a ha => ?_
  congr 1
  refine List.map_congr_left fun b _ => ?_
  obtain ⟨S, hS, h⟩ := hx a ha
  rw [topProduct_unreflect u ξ a.2 b.2 S hS (fun i hi => ((h i).1 hi).1) fun i hi => (h i).2 hi]

/-! ### The reduction -/

theorem main : H1 → H2 → H3 →
    OMA.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 h3 k hk ι _ hcard u hind hsp ξ hξ x hx
  have hbal : ∀ a ∈ x, ∀ i, ∑ j, (a.2 i (u j) - a.2 i (-u j)) • u j = 0 := hx.1
  have hsym : ∀ (F : Submodule ℝ (Space (2 * k))) (η : Space (2 * k)),
    classDensity u F (-η) x [] = classDensity u F η x [] := hx.2.1
  have hz : cycleZero u x [fun _ => 1] := hx.2.2
  have hξ : generic u ξ := hξ
  show 0 ≤ form u ξ x x
  have hpar := expand_parity u x hbal
  have hprim : cycleZero u (expand x) [fun _ => 1] := by
    intro F hF η hη hg
    show classDensity u F η (expand x) [fun _ => 1] = 0
    rw [classDensity_expand u F η x _ (by intro w hw j; rw [List.mem_singleton.1 hw]),
      classDensity_zero_neg hz F hF η hη hg]
    have : classDensity u F η x [fun _ => 1] = 0 := hz F hF η hη hg
    rw [this]; simp
  have hzero : cycleZero u (expand x ++ scal (-1) x) [] := by
    intro F hF η hη hg
    show classDensity u F η (expand x ++ scal (-1) x) [] = 0
    rw [classDensity_append, classDensity_scal,
      classDensity_expand u F η x [] (by intro w hw; simp at hw), hsym]
    ring
  have hl := (h1 k ι u ξ hξ _ hzero (expand x)).1
  have hr := (h1 k ι u ξ hξ _ hzero x).2
  rw [form_append_left, form_scal_left] at hl
  rw [form_append_right, form_scal_right] at hr
  have he : form u ξ x x = plainHodge u ξ (expand x) := by
    rw [← form_eq_plain u ξ _ hpar]; linarith
  rw [he]
  rcases Nat.lt_or_ge k 3 with hk3 | hk3
  · obtain rfl : k = 2 := by omega
    exact h2 ι hcard u hind hsp ξ hξ _ hpar hprim
  · exact h3 k hk3 ι hcard u hind hsp ξ hξ _ hpar hprim

end OMA.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1
