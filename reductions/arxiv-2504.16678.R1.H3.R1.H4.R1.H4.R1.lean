import OMAReductions.R_arxiv_2504_16678_R1_H3_R1_H4_R1
import Mathlib

/-!
Decomposition of the higher-degree finite Hodge-Riemann relations for balanced masses
(Wannerer, arXiv:2504.16678, Conjecture 1.8, degrees 2 <= k <= n / 2).

-- Credit: @bigdegenenergy

For a finite spanning family u : ι → Space n (4 <= n), linear algebra gives n <= Fintype.card ι.
When Fintype.card ι = n (the Boolean parallelotope subalgebra), u is a basis of Space n, so
Minkowski balance forces every generator mass to be even on u, and the Cramer-rule sign vsign
cancels out of topProduct and massHodge. We prove this Boolean linear-algebraic and sign-removal
reduction here and split into four regimes:
* H1: four-dimensional Boolean parallelotope Hodge-Riemann (n = 4, k = 2, card = 4), with even
  masses and sign-free top product.
* H2: higher-dimensional Boolean parallelotope Hodge-Riemann (5 <= n, card = n), with even
  masses and sign-free top product.
* H3: middle-degree overcomplete arrangements (n = 2 * k, n < card), with empty cone tail.
* H4: mixed-tail overcomplete arrangements (2 * k < n, n < card), with nonempty cone tail.
-/

namespace OMA.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1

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

/-- Sign-free top product for masses that are even on u. -/
private noncomputable def evenTop {n : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n)
    (l : List (Space n → ℝ)) : ℝ :=
  ∑ f : Fin n → ι, |(rows u f).det| *
    ∏ i : Fin n, (l.getD i.val 0) (u (f i))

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

/-- Sign-free and reflection-free Hodge value for masses that are even on u. -/
private noncomputable def evenHodge {n k : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n)
    (x : List (ℝ × (Fin k → Space n → ℝ))) (tail : List (Space n → ℝ)) : ℝ :=
  (x.map fun a => (x.map fun b => (-1 : ℝ) ^ k * a.1 * b.1 *
    evenTop u (List.ofFn a.2 ++ (List.ofFn b.2 ++ tail))).sum).sum

/-- Four-dimensional Boolean parallelotope Hodge-Riemann relation (n = 4, k = 2, card = 4),
reduced to linearly independent spanning vectors and even masses. -/
def H1 : Prop :=
  ∀ (ι : Type) [Fintype ι], Fintype.card ι = 4 → ∀ (u : ι → Space 4),
    LinearIndependent ℝ u → Submodule.span ℝ (Set.range u) = ⊤ →
    ∀ (c₀ : Space 4 → ℝ), (∀ i, c₀ (-u i) = c₀ (u i) ∧ 0 < c₀ (u i)) →
    ∀ x : List (ℝ × (Fin 2 → Space 4 → ℝ)),
      (∀ a ∈ x, ∀ i j, a.2 i (-u j) = a.2 i (u j)) →
      cycleZero u x [c₀] →
      0 ≤ evenHodge u x [] ∧ (evenHodge u x [] = 0 → cycleZero u x [])

/-- Higher-dimensional Boolean parallelotope Hodge-Riemann relations (5 <= n, card = n),
reduced to linearly independent spanning vectors and even masses. -/
def H2 : Prop :=
  ∀ (n k : ℕ), 5 ≤ n → 2 ≤ k → 2 * k ≤ n → ∀ (ι : Type) [Fintype ι],
    Fintype.card ι = n → ∀ (u : ι → Space n),
    LinearIndependent ℝ u → Submodule.span ℝ (Set.range u) = ⊤ →
    ∀ (c₀ : Space n → ℝ) (c : Fin (n - 2 * k) → Space n → ℝ),
      (∀ i, c₀ (-u i) = c₀ (u i) ∧ 0 < c₀ (u i)) →
      (∀ j i, c j (-u i) = c j (u i) ∧ 0 < c j (u i)) →
    ∀ x : List (ℝ × (Fin k → Space n → ℝ)),
      (∀ a ∈ x, ∀ i j, a.2 i (-u j) = a.2 i (u j)) →
      cycleZero u x (c₀ :: List.ofFn c) →
      0 ≤ evenHodge u x (List.ofFn c) ∧
        (evenHodge u x (List.ofFn c) = 0 → cycleZero u x [])

/-- Middle-degree finite Hodge-Riemann relations for overcomplete arrangements
(n = 2 * k, n < card). -/
def H3 : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (ι : Type) [Fintype ι], 2 * k < Fintype.card ι →
    ∀ (u : ι → Space (2 * k)),
    (∀ i j, i ≠ j → LinearIndependent ℝ ![u i, u j]) → Submodule.span ℝ (Set.range u) = ⊤ →
    ∀ ξ : Space (2 * k), generic u ξ →
    ∀ (c₀ : Space (2 * k) → ℝ),
      (∀ i, c₀ (-u i) = c₀ (u i) ∧ 0 < c₀ (u i)) →
    ∀ x : List (ℝ × (Fin k → Space (2 * k) → ℝ)),
      (∀ a ∈ x, ∀ i, ∑ j, (a.2 i (u j) - a.2 i (-u j)) • u j = 0) →
      cycleZero u x [c₀] →
      0 ≤ massHodge u ξ x [] ∧ (massHodge u ξ x [] = 0 → cycleZero u x [])

/-- Mixed-tail finite Hodge-Riemann relations for overcomplete arrangements
(2 * k < n, n < card). -/
def H4 : Prop :=
  ∀ (n k : ℕ), 2 ≤ k → 2 * k < n → ∀ (ι : Type) [Fintype ι], n < Fintype.card ι →
    ∀ (u : ι → Space n),
    (∀ i j, i ≠ j → LinearIndependent ℝ ![u i, u j]) → Submodule.span ℝ (Set.range u) = ⊤ →
    ∀ ξ : Space n, generic u ξ →
    ∀ (c₀ : Space n → ℝ) (c : Fin (n - 2 * k) → Space n → ℝ),
      (∀ i, c₀ (-u i) = c₀ (u i) ∧ 0 < c₀ (u i)) →
      (∀ j i, c j (-u i) = c j (u i) ∧ 0 < c j (u i)) →
    ∀ x : List (ℝ × (Fin k → Space n → ℝ)),
      (∀ a ∈ x, ∀ i, ∑ j, (a.2 i (u j) - a.2 i (-u j)) • u j = 0) →
      cycleZero u x (c₀ :: List.ofFn c) →
      0 ≤ massHodge u ξ x (List.ofFn c) ∧
        (massHodge u ξ x (List.ofFn c) = 0 → cycleZero u x [])

lemma dim_le_card {n : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n)
    (hsp : Submodule.span ℝ (Set.range u) = ⊤) : n ≤ Fintype.card ι := by
  have h1 := finrank_range_le_card (R := ℝ) u
  rw [Set.finrank, hsp, finrank_top, Module.finrank_fin_fun] at h1
  exact h1

lemma linearIndependent_of_card_eq {n : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n)
    (hcard : Fintype.card ι = n) (hsp : Submodule.span ℝ (Set.range u) = ⊤) :
    LinearIndependent ℝ u := by
  refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ ?_
  · rw [hsp]
  · rw [hcard, Module.finrank_fin_fun]

lemma even_of_balanced {n : ℕ} {ι : Type} [Fintype ι] {u : ι → Space n}
    (hli : LinearIndependent ℝ u) {w : Space n → ℝ}
    (hw : ∑ j, (w (u j) - w (-u j)) • u j = 0) (j : ι) :
    w (-u j) = w (u j) := by
  have h0 : w (u j) - w (-u j) = 0 := Fintype.linearIndependent_iff.1 hli _ hw j
  linarith

lemma vsign_cases {n : ℕ} {ι : Type} (u : ι → Space n) (ξ : Space n) (hξ : generic u ξ)
    (f : Fin n → ι) (h : (rows u f).det ≠ 0) (i : Fin n) :
    vsign u ξ f i = 1 ∨ vsign u ξ f i = -1 :=
  (Real.sign_apply_eq_of_ne_zero _ (mul_ne_zero (hξ f i h) h)).symm

lemma getD_even {n : ℕ} {ι : Type} (u : ι → Space n) (l : List (Space n → ℝ))
    (hl : ∀ w ∈ l, ∀ j, w (-u j) = w (u j)) :
    ∀ (m : ℕ) (j : ι), (l.getD m 0) (-u j) = (l.getD m 0) (u j) := by
  induction l with
  | nil =>
    intro m j
    simp
  | cons w ws ih =>
    intro m j
    cases m with
    | zero =>
      simp only [List.getD_cons_zero]
      exact hl w List.mem_cons_self j
    | succ m' =>
      simp only [List.getD_cons_succ]
      exact ih (fun w' hw' => hl w' (List.mem_cons_of_mem _ hw')) m' j

lemma getD_refl_append_apply {n : ℕ} {ι : Type} (u : ι → Space n)
    (l₁ l₂ : List (Space n → ℝ)) (hl₁ : ∀ w ∈ l₁, ∀ j, w (-u j) = w (u j)) :
    ∀ (m : ℕ) (j : ι),
      ((l₁.map (fun w v => w (-v)) ++ l₂).getD m 0) (u j) =
        ((l₁ ++ l₂).getD m 0) (u j) := by
  induction l₁ with
  | nil =>
    intro m j
    simp
  | cons w ws ih =>
    intro m j
    cases m with
    | zero =>
      simp only [List.map_cons, List.cons_append, List.getD_cons_zero]
      exact hl₁ w List.mem_cons_self j
    | succ m' =>
      simp only [List.map_cons, List.cons_append, List.getD_cons_succ]
      exact ih (fun w' hw' => hl₁ w' (List.mem_cons_of_mem _ hw')) m' j

lemma topProduct_eq_evenTop {n : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n)
    (ξ : Space n) (hξ : generic u ξ) (l : List (Space n → ℝ))
    (hl : ∀ w ∈ l, ∀ j, w (-u j) = w (u j)) :
    topProduct u ξ l = evenTop u l := by
  unfold topProduct evenTop
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hd : (rows u f).det = 0
  · simp [hd]
  · congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rcases vsign_cases u ξ hξ f hd i with hs | hs
    · rw [hs, one_smul]
    · rw [hs, neg_one_smul]
      exact getD_even u l hl i.val (f i)

lemma massHodge_eq_evenHodge {n k : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n)
    (ξ : Space n) (hξ : generic u ξ)
    (x : List (ℝ × (Fin k → Space n → ℝ)))
    (hx : ∀ a ∈ x, ∀ i j, a.2 i (-u j) = a.2 i (u j))
    (tail : List (Space n → ℝ))
    (htail : ∀ w ∈ tail, ∀ j, w (-u j) = w (u j)) :
    massHodge u ξ x tail = evenHodge u x tail := by
  unfold massHodge evenHodge
  congr 1
  refine List.map_congr_left fun a ha => ?_
  congr 1
  refine List.map_congr_left fun b hb => ?_
  congr 1
  have ha_ev : ∀ w ∈ List.ofFn a.2, ∀ j, w (-u j) = w (u j) := by
    intro w hw j
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hw
    exact hx a ha i j
  have hbt_ev : ∀ w ∈ List.ofFn b.2 ++ tail, ∀ j, w (-u j) = w (u j) := by
    intro w hw j
    rcases List.mem_append.1 hw with hw | hw
    · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hw
      exact hx b hb i j
    · exact htail w hw j
  have hall_ev : ∀ w ∈ (List.ofFn a.2).map (fun w v => w (-v)) ++ (List.ofFn b.2 ++ tail),
      ∀ j, w (-u j) = w (u j) := by
    intro w hw j
    rcases List.mem_append.1 hw with hw | hw
    · obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.1 hw
      show w₀ (- -u j) = w₀ (-u j)
      rw [neg_neg]
      exact (ha_ev w₀ hw₀ j).symm
    · exact hbt_ev w hw j
  rw [topProduct_eq_evenTop u ξ hξ _ hall_ev]
  unfold evenTop
  refine Finset.sum_congr rfl fun f _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  exact getD_refl_append_apply u (List.ofFn a.2) (List.ofFn b.2 ++ tail) ha_ev i.val (f i)

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2504_16678_R1_H3_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4 n k hk hkn ι _ u hind hsp ξ hξ c₀ c hc₀ hc x hx hz
  have hcard_ge : n ≤ Fintype.card ι := dim_le_card u hsp
  by_cases hcard : Fintype.card ι = n
  · have hli : LinearIndependent ℝ u := linearIndependent_of_card_eq u hcard hsp
    have hx_ev : ∀ a ∈ x, ∀ i j, a.2 i (-u j) = a.2 i (u j) :=
      fun a ha i j => even_of_balanced hli (hx a ha i) j
    have hc_ev : ∀ w ∈ List.ofFn c, ∀ j, w (-u j) = w (u j) := by
      intro w hw j
      obtain ⟨r, rfl⟩ := (List.mem_ofFn' _ _).1 hw
      exact (hc r j).1
    have hmh : massHodge u ξ x (List.ofFn c) = evenHodge u x (List.ofFn c) :=
      massHodge_eq_evenHodge u ξ hξ x hx_ev (List.ofFn c) hc_ev
    change 0 ≤ massHodge u ξ x (List.ofFn c) ∧
      (massHodge u ξ x (List.ofFn c) = 0 → cycleZero u x [])
    rw [hmh]
    by_cases hn5 : 5 ≤ n
    · exact h2 n k hn5 hk hkn ι hcard u hli hsp c₀ c hc₀ hc x hx_ev hz
    · have hn4 : n = 4 := by omega
      have hk2 : k = 2 := by omega
      subst hn4
      subst hk2
      have hcnil : List.ofFn c = [] :=
        List.eq_nil_of_length_eq_zero (by rw [List.length_ofFn])
      have hz' : cycleZero u x [c₀] := by
        have hz0 : cycleZero u x (c₀ :: List.ofFn c) := hz
        rwa [hcnil] at hz0
      rw [hcnil]
      exact h1 ι hcard u hli hsp c₀ hc₀ x hx_ev hz'
  · have hcard_gt : n < Fintype.card ι := by omega
    by_cases hmid : 2 * k = n
    · have hn_eq : n = 2 * k := hmid.symm
      subst hn_eq
      have hcnil : List.ofFn c = [] :=
        List.eq_nil_of_length_eq_zero (by rw [List.length_ofFn]; omega)
      have hz' : cycleZero u x [c₀] := by
        have hz0 : cycleZero u x (c₀ :: List.ofFn c) := hz
        rwa [hcnil] at hz0
      change 0 ≤ massHodge u ξ x (List.ofFn c) ∧
        (massHodge u ξ x (List.ofFn c) = 0 → cycleZero u x [])
      rw [hcnil]
      exact h3 k hk ι hcard_gt u hind hsp ξ hξ c₀ hc₀ x hx hz'
    · have hlt : 2 * k < n := by omega
      exact h4 n k hk hlt ι hcard_gt u hind hsp ξ hξ c₀ c hc₀ hc x hx hz

end OMA.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1
