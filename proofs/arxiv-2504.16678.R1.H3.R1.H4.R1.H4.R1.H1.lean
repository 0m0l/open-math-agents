import OMAReductions.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H1

open OMA.S_arxiv_2504_16678

def rows {n : ℕ} {ι : Type} (u : ι → Space n) (f : Fin n → ι) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i => u (f i)

noncomputable def evenTop {n : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n)
    (l : List (Space n → ℝ)) : ℝ :=
  ∑ f : Fin n → ι, |(rows u f).det| *
    ∏ i : Fin n, (l.getD i.val 0) (u (f i))

def ray {n : ℕ} {ι : Type} (u : ι → Space n) (p : ι × Bool) : Space n :=
  if p.2 then u p.1 else -u p.1

open Classical in
noncomputable def density {n : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n)
    (F : Submodule ℝ (Space n)) (η : Space n) (l : List (Space n → ℝ)) : ℝ :=
  ∑ f : Fin l.length → ι × Bool,
    if Submodule.span ℝ (Set.range fun i => ray u (f i)) = F ∧
        ∃ t : Fin l.length → ℝ, (∀ i, 0 < t i) ∧ η = ∑ i, t i • ray u (f i) then
      Real.sqrt (Matrix.det (Matrix.of fun i j => dot (ray u (f i)) (ray u (f j)))) *
        ∏ i, l.get i (ray u (f i))
    else 0

def cycleZero {n k : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n)
    (x : List (ℝ × (Fin k → Space n → ℝ))) (tail : List (Space n → ℝ)) : Prop :=
  ∀ F : Submodule ℝ (Space n), Module.finrank ℝ F = k + tail.length →
    ∀ η ∈ F, (∀ T : Set ι, Submodule.span ℝ (u '' T) < F → η ∉ Submodule.span ℝ (u '' T)) →
      (x.map fun a => a.1 * density u F η (List.ofFn a.2 ++ tail)).sum = 0

noncomputable def evenHodge {n k : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n)
    (x : List (ℝ × (Fin k → Space n → ℝ))) (tail : List (Space n → ℝ)) : ℝ :=
  (x.map fun a => (x.map fun b => (-1 : ℝ) ^ k * a.1 * b.1 *
    evenTop u (List.ofFn a.2 ++ (List.ofFn b.2 ++ tail))).sum).sum

/-! List sum helpers -/

lemma list_sum_comm {α β : Type*} [Fintype β] (l : List α) (G : α → β → ℝ) :
    (l.map (fun a => ∑ f, G a f)).sum = ∑ f, (l.map (fun a => G a f)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

lemma list_sum_add {α : Type*} (l : List α) (F G : α → ℝ) :
    (l.map (fun a => F a + G a)).sum = (l.map F).sum + (l.map G).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

lemma list_sum_mul {α : Type*} (l : List α) (F : α → ℝ) (r : ℝ) :
    (l.map (fun a => F a * r)).sum = (l.map F).sum * r := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

lemma list_const_mul {α : Type*} (l : List α) (r : ℝ) (F : α → ℝ) :
    (l.map (fun a => r * F a)).sum = r * (l.map F).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-! Algebraic sum-of-squares identity on the four-element Boolean algebra -/

lemma bool4_sos {g₀ g₁ g₂ g₃ a₀₁ a₀₂ a₀₃ a₁₂ a₁₃ a₂₃ : ℝ}
    (hg₀ : 0 < g₀) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) (hg₃ : 0 < g₃)
    (h012 : g₂ * a₀₁ + g₁ * a₀₂ + g₀ * a₁₂ = 0)
    (h013 : g₃ * a₀₁ + g₁ * a₀₃ + g₀ * a₁₃ = 0)
    (h023 : g₃ * a₀₂ + g₂ * a₀₃ + g₀ * a₂₃ = 0)
    (h123 : g₃ * a₁₂ + g₂ * a₁₃ + g₁ * a₂₃ = 0) :
    0 ≤ a₀₁ * a₂₃ + a₀₂ * a₁₃ + a₀₃ * a₁₂ ∧
    (a₀₁ * a₂₃ + a₀₂ * a₁₃ + a₀₃ * a₁₂ = 0 →
      a₀₁ = 0 ∧ a₀₂ = 0 ∧ a₀₃ = 0 ∧ a₁₂ = 0 ∧ a₁₃ = 0 ∧ a₂₃ = 0) := by
  set B₀₁ := g₂ * g₃ * a₀₁
  set B₀₂ := g₁ * g₃ * a₀₂
  set B₀₃ := g₁ * g₂ * a₀₃
  set B₁₂ := g₀ * g₃ * a₁₂
  set B₁₃ := g₀ * g₂ * a₁₃
  set B₂₃ := g₀ * g₁ * a₂₃
  have e1 : B₀₁ + B₀₂ + B₁₂ = 0 := by linear_combination g₃ * h012
  have e2 : B₀₁ + B₀₃ + B₁₃ = 0 := by linear_combination g₂ * h013
  have e3 : B₀₂ + B₀₃ + B₂₃ = 0 := by linear_combination g₁ * h023
  have e4 : B₁₂ + B₁₃ + B₂₃ = 0 := by linear_combination g₀ * h123
  have h23 : B₂₃ = B₀₁ := by linarith
  have h13 : B₁₃ = B₀₂ := by linarith
  have h12 : B₁₂ = B₀₃ := by linarith
  have hkey : (g₀ * g₁ * g₂ * g₃) * (a₀₁ * a₂₃ + a₀₂ * a₁₃ + a₀₃ * a₁₂) =
      B₀₁ ^ 2 + B₀₂ ^ 2 + B₀₃ ^ 2 := by
    calc (g₀ * g₁ * g₂ * g₃) * (a₀₁ * a₂₃ + a₀₂ * a₁₃ + a₀₃ * a₁₂)
        = B₀₁ * B₂₃ + B₀₂ * B₁₃ + B₀₃ * B₁₂ := by
          simp only [B₀₁, B₀₂, B₀₃, B₁₂, B₁₃, B₂₃]; ring
      _ = B₀₁ ^ 2 + B₀₂ ^ 2 + B₀₃ ^ 2 := by rw [h23, h13, h12]; ring
  have hg : 0 < g₀ * g₁ * g₂ * g₃ := by positivity
  have hsq : 0 ≤ B₀₁ ^ 2 + B₀₂ ^ 2 + B₀₃ ^ 2 := by positivity
  refine ⟨by nlinarith, fun hz => ?_⟩
  rw [hz, mul_zero] at hkey
  have hb01 : B₀₁ = 0 := by nlinarith [sq_nonneg B₀₁, sq_nonneg B₀₂, sq_nonneg B₀₃]
  have hb02 : B₀₂ = 0 := by nlinarith [sq_nonneg B₀₁, sq_nonneg B₀₂, sq_nonneg B₀₃]
  have hb03 : B₀₃ = 0 := by nlinarith [sq_nonneg B₀₁, sq_nonneg B₀₂, sq_nonneg B₀₃]
  have hb23 : B₂₃ = 0 := by linarith
  have hb13 : B₁₃ = 0 := by linarith
  have hb12 : B₁₂ = 0 := by linarith
  exact ⟨(mul_eq_zero.1 hb01).resolve_left (mul_pos hg₂ hg₃).ne',
    (mul_eq_zero.1 hb02).resolve_left (mul_pos hg₁ hg₃).ne',
    (mul_eq_zero.1 hb03).resolve_left (mul_pos hg₁ hg₂).ne',
    (mul_eq_zero.1 hb12).resolve_left (mul_pos hg₀ hg₃).ne',
    (mul_eq_zero.1 hb13).resolve_left (mul_pos hg₀ hg₂).ne',
    (mul_eq_zero.1 hb23).resolve_left (mul_pos hg₀ hg₁).ne'⟩

/-! Finite tuple sum expansions -/

lemma sum_fin1 {α : Type*} [Fintype α] (G : (Fin 1 → α) → ℝ) :
    ∑ f : Fin 1 → α, G f = ∑ i₀ : α, G ![i₀] := by
  rw [← (Fin.consEquiv (fun _ : Fin 1 => α)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i₀ _ => ?_
  rw [Fintype.sum_unique]
  rfl

lemma sum_fin2 {α : Type*} [Fintype α] (G : (Fin 2 → α) → ℝ) :
    ∑ f : Fin 2 → α, G f = ∑ i₀ : α, ∑ i₁ : α, G ![i₀, i₁] := by
  rw [← (Fin.consEquiv (fun _ : Fin 2 => α)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i₀ _ => ?_
  rw [sum_fin1]
  refine Finset.sum_congr rfl fun i₁ _ => rfl

lemma sum_fin3 {α : Type*} [Fintype α] (G : (Fin 3 → α) → ℝ) :
    ∑ f : Fin 3 → α, G f = ∑ i₀ : α, ∑ i₁ : α, ∑ i₂ : α, G ![i₀, i₁, i₂] := by
  rw [← (Fin.consEquiv (fun _ : Fin 3 => α)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i₀ _ => ?_
  rw [sum_fin2]
  refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => rfl

lemma sum_fin4 {α : Type*} [Fintype α] (G : (Fin 4 → α) → ℝ) :
    ∑ f : Fin 4 → α, G f =
      ∑ i₀ : α, ∑ i₁ : α, ∑ i₂ : α, ∑ i₃ : α, G ![i₀, i₁, i₂, i₃] := by
  rw [← (Fin.consEquiv (fun _ : Fin 4 => α)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i₀ _ => ?_
  rw [sum_fin3]
  refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ =>
    Finset.sum_congr rfl fun i₃ _ => rfl

/-! Evaluating evenTop and evenHodge on a 4-element basis -/

def distinct4 (i₀ i₁ i₂ i₃ : Fin 4) : Prop :=
  i₀ ≠ i₁ ∧ i₀ ≠ i₂ ∧ i₀ ≠ i₃ ∧ i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃

instance (i₀ i₁ i₂ i₃ : Fin 4) : Decidable (distinct4 i₀ i₁ i₂ i₃) := by
  unfold distinct4; infer_instance

lemma inj_of_distinct4 {i₀ i₁ i₂ i₃ : Fin 4} (h : distinct4 i₀ i₁ i₂ i₃) :
    Function.Injective (![i₀, i₁, i₂, i₃] : Fin 4 → Fin 4) := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := h
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all

def perm4Sum (A₀ A₁ B₀ B₁ : Fin 4 → ℝ) : ℝ :=
  ∑ i₀ : Fin 4, ∑ i₁ : Fin 4, ∑ i₂ : Fin 4, ∑ i₃ : Fin 4,
    if distinct4 i₀ i₁ i₂ i₃ then A₀ i₀ * A₁ i₁ * B₀ i₂ * B₁ i₃ else 0

lemma perm4Sum_eq (A₀ A₁ B₀ B₁ : Fin 4 → ℝ) :
    perm4Sum A₀ A₁ B₀ B₁ =
      (A₀ 0 * A₁ 1 + A₀ 1 * A₁ 0) * (B₀ 2 * B₁ 3 + B₀ 3 * B₁ 2) +
      (A₀ 2 * A₁ 3 + A₀ 3 * A₁ 2) * (B₀ 0 * B₁ 1 + B₀ 1 * B₁ 0) +
      (A₀ 0 * A₁ 2 + A₀ 2 * A₁ 0) * (B₀ 1 * B₁ 3 + B₀ 3 * B₁ 1) +
      (A₀ 1 * A₁ 3 + A₀ 3 * A₁ 1) * (B₀ 0 * B₁ 2 + B₀ 2 * B₁ 0) +
      (A₀ 0 * A₁ 3 + A₀ 3 * A₁ 0) * (B₀ 1 * B₁ 2 + B₀ 2 * B₁ 1) +
      (A₀ 1 * A₁ 2 + A₀ 2 * A₁ 1) * (B₀ 0 * B₁ 3 + B₀ 3 * B₁ 0) := by
  unfold perm4Sum
  simp [Fin.sum_univ_four, distinct4]
  ring

noncomputable def alpha {ι : Type} (u : ι → Space 4) (e : Fin 4 ≃ ι)
    (x : List (ℝ × (Fin 2 → Space 4 → ℝ))) (p q : Fin 4) : ℝ :=
  (x.map fun a => a.1 * (a.2 0 (u (e p)) * a.2 1 (u (e q)) +
    a.2 0 (u (e q)) * a.2 1 (u (e p)))).sum

lemma alpha_symm {ι : Type} (u : ι → Space 4) (e : Fin 4 ≃ ι)
    (x : List (ℝ × (Fin 2 → Space 4 → ℝ))) (p q : Fin 4) :
    alpha u e x p q = alpha u e x q p := by
  unfold alpha
  congr 1
  exact List.map_congr_left fun a _ => by ring

lemma evenTop_four {ι : Type} [Fintype ι] (u : ι → Space 4) (e : Fin 4 ≃ ι)
    (a b : Fin 2 → Space 4 → ℝ) :
    evenTop u (List.ofFn a ++ List.ofFn b) =
      |(rows u e).det| * perm4Sum (fun k => a 0 (u (e k))) (fun k => a 1 (u (e k)))
        (fun k => b 0 (u (e k))) (fun k => b 1 (u (e k))) := by
  unfold evenTop perm4Sum
  rw [← (Equiv.arrowCongr (Equiv.refl (Fin 4)) e).sum_comp]
  rw [sum_fin4, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i₀ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i₂ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i₃ _ => ?_
  have hfun : (Equiv.arrowCongr (Equiv.refl (Fin 4)) e) ![i₀, i₁, i₂, i₃] =
      e ∘ ![i₀, i₁, i₂, i₃] := by
    funext k; simp [Equiv.arrowCongr]
  rw [hfun]
  by_cases hd : distinct4 i₀ i₁ i₂ i₃
  · rw [if_pos hd]
    have hinj := inj_of_distinct4 hd
    let π : Equiv.Perm (Fin 4) := Equiv.ofBijective ![i₀, i₁, i₂, i₃]
      ⟨hinj, Finite.surjective_of_injective hinj⟩
    have hsub : rows u (e ∘ ![i₀, i₁, i₂, i₃]) =
        (rows u e).submatrix π (Equiv.refl (Fin 4)) := by
      ext r c; rfl
    have hdet : |(rows u (e ∘ ![i₀, i₁, i₂, i₃])).det| = |(rows u e).det| := by
      rw [hsub, Matrix.abs_det_submatrix_equiv_equiv]
    rw [hdet]
    congr 1
    rw [Fin.prod_univ_four]
    rfl
  · rw [if_neg hd, mul_zero]
    have hdup : ∃ r s : Fin 4, r ≠ s ∧
        (![i₀, i₁, i₂, i₃] : Fin 4 → Fin 4) r = (![i₀, i₁, i₂, i₃] : Fin 4 → Fin 4) s := by
      by_contra hcon
      push Not at hcon
      exact hd ⟨hcon 0 1 (by decide), hcon 0 2 (by decide), hcon 0 3 (by decide),
        hcon 1 2 (by decide), hcon 1 3 (by decide), hcon 2 3 (by decide)⟩
    obtain ⟨r, s, hrs, heq⟩ := hdup
    have hdet0 : (rows u (e ∘ ![i₀, i₁, i₂, i₃])).det = 0 := by
      refine Matrix.det_zero_of_row_eq hrs ?_
      funext c
      simp [rows, heq]
    rw [hdet0, abs_zero, zero_mul]

lemma evenHodge_four {ι : Type} [Fintype ι] (u : ι → Space 4) (e : Fin 4 ≃ ι)
    (x : List (ℝ × (Fin 2 → Space 4 → ℝ))) :
    evenHodge u x [] = |(rows u e).det| * (2 *
      (alpha u e x 0 1 * alpha u e x 2 3 +
       alpha u e x 0 2 * alpha u e x 1 3 +
       alpha u e x 0 3 * alpha u e x 1 2)) := by
  unfold evenHodge
  have hin : ∀ a : ℝ × (Fin 2 → Space 4 → ℝ),
      (x.map fun b => (-1 : ℝ) ^ 2 * a.1 * b.1 *
        evenTop u (List.ofFn a.2 ++ (List.ofFn b.2 ++ []))).sum =
      |(rows u e).det| * (
        (a.1 * (a.2 0 (u (e 0)) * a.2 1 (u (e 1)) + a.2 0 (u (e 1)) * a.2 1 (u (e 0)))) * alpha u e x 2 3 +
        (a.1 * (a.2 0 (u (e 2)) * a.2 1 (u (e 3)) + a.2 0 (u (e 3)) * a.2 1 (u (e 2)))) * alpha u e x 0 1 +
        (a.1 * (a.2 0 (u (e 0)) * a.2 1 (u (e 2)) + a.2 0 (u (e 2)) * a.2 1 (u (e 0)))) * alpha u e x 1 3 +
        (a.1 * (a.2 0 (u (e 1)) * a.2 1 (u (e 3)) + a.2 0 (u (e 3)) * a.2 1 (u (e 1)))) * alpha u e x 0 2 +
        (a.1 * (a.2 0 (u (e 0)) * a.2 1 (u (e 3)) + a.2 0 (u (e 3)) * a.2 1 (u (e 0)))) * alpha u e x 1 2 +
        (a.1 * (a.2 0 (u (e 1)) * a.2 1 (u (e 2)) + a.2 0 (u (e 2)) * a.2 1 (u (e 1)))) * alpha u e x 0 3) := by
    intro a
    have h1 : (x.map fun b => (-1 : ℝ) ^ 2 * a.1 * b.1 *
        evenTop u (List.ofFn a.2 ++ (List.ofFn b.2 ++ []))) =
        x.map fun b => |(rows u e).det| * (
          (a.1 * (a.2 0 (u (e 0)) * a.2 1 (u (e 1)) + a.2 0 (u (e 1)) * a.2 1 (u (e 0)))) *
            (b.1 * (b.2 0 (u (e 2)) * b.2 1 (u (e 3)) + b.2 0 (u (e 3)) * b.2 1 (u (e 2)))) +
          (a.1 * (a.2 0 (u (e 2)) * a.2 1 (u (e 3)) + a.2 0 (u (e 3)) * a.2 1 (u (e 2)))) *
            (b.1 * (b.2 0 (u (e 0)) * b.2 1 (u (e 1)) + b.2 0 (u (e 1)) * b.2 1 (u (e 0)))) +
          (a.1 * (a.2 0 (u (e 0)) * a.2 1 (u (e 2)) + a.2 0 (u (e 2)) * a.2 1 (u (e 0)))) *
            (b.1 * (b.2 0 (u (e 1)) * b.2 1 (u (e 3)) + b.2 0 (u (e 3)) * b.2 1 (u (e 1)))) +
          (a.1 * (a.2 0 (u (e 1)) * a.2 1 (u (e 3)) + a.2 0 (u (e 3)) * a.2 1 (u (e 1)))) *
            (b.1 * (b.2 0 (u (e 0)) * b.2 1 (u (e 2)) + b.2 0 (u (e 2)) * b.2 1 (u (e 0)))) +
          (a.1 * (a.2 0 (u (e 0)) * a.2 1 (u (e 3)) + a.2 0 (u (e 3)) * a.2 1 (u (e 0)))) *
            (b.1 * (b.2 0 (u (e 1)) * b.2 1 (u (e 2)) + b.2 0 (u (e 2)) * b.2 1 (u (e 1)))) +
          (a.1 * (a.2 0 (u (e 1)) * a.2 1 (u (e 2)) + a.2 0 (u (e 2)) * a.2 1 (u (e 1)))) *
            (b.1 * (b.2 0 (u (e 0)) * b.2 1 (u (e 3)) + b.2 0 (u (e 3)) * b.2 1 (u (e 0))))) := by
      refine List.map_congr_left fun b _ => ?_
      rw [List.append_nil, evenTop_four u e a.2 b.2, perm4Sum_eq]
      ring
    rw [h1, list_const_mul]
    congr 1
    simp only [list_sum_add, list_const_mul]
    rfl
  rw [List.map_congr_left fun a _ => hin a, list_const_mul]
  congr 1
  simp only [list_sum_add, list_sum_mul]
  unfold alpha
  ring

/-! Gram determinant positivity -/

noncomputable def gr {r n : ℕ} (a : Fin r → Space n) : ℝ :=
  Matrix.det (Matrix.of fun i j => dot (a i) (a j))

lemma dot_add_left {n : ℕ} (u v x : Space n) : dot (u + v) x = dot u x + dot v x := by
  simp [dot, add_mul, Finset.sum_add_distrib]

lemma dot_smul_left {n : ℕ} (r : ℝ) (u x : Space n) : dot (r • u) x = r * dot u x := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma dot_sum_left {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Space n) (x : Space n) :
    dot (∑ i ∈ s, f i) x = ∑ i ∈ s, dot (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dot]
  | insert a s ha ih => rw [Finset.sum_insert ha, dot_add_left, ih, Finset.sum_insert ha]

lemma dot_add_right {n : ℕ} (u x y : Space n) : dot u (x + y) = dot u x + dot u y := by
  simp [dot, mul_add, Finset.sum_add_distrib]

lemma dot_smul_right {n : ℕ} (r : ℝ) (u x : Space n) : dot u (r • x) = r * dot u x := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma dot_sum_right {n : ℕ} {ι : Type*} (u : Space n) (s : Finset ι) (f : ι → Space n) :
    dot u (∑ i ∈ s, f i) = ∑ i ∈ s, dot u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dot]
  | insert a s ha ih => rw [Finset.sum_insert ha, dot_add_right, ih, Finset.sum_insert ha]

lemma gr_pos {r n : ℕ} (a : Fin r → Space n) (ha : LinearIndependent ℝ a) :
    0 < Real.sqrt (gr a) := by
  have hnonneg : 0 ≤ gr a := by
    have h : (Matrix.of fun i j => dot (a i) (a j)) =
        Matrix.of a * (Matrix.of a).conjTranspose := by
      ext i j; simp [Matrix.mul_apply, dot]
    unfold gr; rw [h]
    exact (Matrix.posSemidef_self_mul_conjTranspose _).det_nonneg
  have hne : gr a ≠ 0 := by
    intro h0
    obtain ⟨c, hc, hc0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    apply hc
    have h1 : ∀ j, dot (∑ i, c i • a i) (a j) = 0 := fun j => by
      rw [dot_sum_left]
      refine Eq.trans ?_ (congrFun hc0 j)
      simp only [dot_smul_left]; rfl
    have h2 : dot (∑ i, c i • a i) (∑ i, c i • a i) = 0 := by
      rw [dot_sum_right]
      exact Finset.sum_eq_zero fun j _ => by rw [dot_smul_right, h1 j, mul_zero]
    have h3 : ∑ i, c i • a i = 0 := by
      funext k
      by_contra hk
      have hpos : 0 < dot (∑ i, c i • a i) (∑ i, c i • a i) :=
        Finset.sum_pos' (fun j _ => mul_self_nonneg _)
          ⟨k, Finset.mem_univ k, mul_self_pos.2 hk⟩
      linarith
    funext i
    exact Fintype.linearIndependent_iff.1 ha c h3 i
  exact Real.sqrt_pos.2 (lt_of_le_of_ne hnonneg hne.symm)

/-! Coordinate extraction and 3-plane primitivity relations -/

lemma mem_of_coord_ne_zero {ι : Type} [Fintype ι] {u : ι → Space 4} (e : Fin 4 ≃ ι)
    (hv_li : LinearIndependent ℝ (u ∘ e)) {T : Set ι} {c : Fin 4 → ℝ}
    (hmem : ∑ k : Fin 4, c k • u (e k) ∈ Submodule.span ℝ (u '' T))
    {m : Fin 4} (hcm : c m ≠ 0) : e m ∈ T := by
  by_contra hem
  let W : Submodule ℝ (Space 4) :=
    Submodule.span ℝ (Set.range fun k : {k : Fin 4 // k ≠ m} => u (e k.1))
  have hsub : Submodule.span ℝ (u '' T) ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨idx, hidx, rfl⟩
    have hne : e.symm idx ≠ m := by
      intro h; apply hem; rw [← h, Equiv.apply_symm_apply]; exact hidx
    have heq : u idx = u (e (e.symm idx)) := by rw [Equiv.apply_symm_apply]
    rw [heq]
    exact Submodule.subset_span ⟨⟨e.symm idx, hne⟩, rfl⟩
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hsub hmem)
  have hd' : ∑ k : Fin 4, (if h : k ≠ m then d ⟨k, h⟩ else 0) • u (e k) =
      ∑ k : Fin 4, c k • u (e k) := by
    rw [← hd]
    symm
    refine Finset.sum_of_injOn (fun k : {k : Fin 4 // k ≠ m} => k.1)
      (fun a _ b _ hab => Subtype.ext hab)
      (fun _ _ => Finset.mem_univ _)
      (fun k _ hk => ?_)
      (fun k _ => by simp [k.2])
    by_cases hkm : k ≠ m
    · exact absurd ⟨⟨k, hkm⟩, Finset.mem_univ _, rfl⟩ hk
    · rw [dif_neg hkm, zero_smul]
  have hdiff : ∑ k : Fin 4, ((if h : k ≠ m then d ⟨k, h⟩ else 0) - c k) • u (e k) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, hd', sub_self]
  have hm0 := Fintype.linearIndependent_iff.1 hv_li _ hdiff m
  simp only [ne_eq, not_true_eq_false, dite_false, zero_sub, neg_eq_zero] at hm0
  exact hcm hm0

lemma sum_three_basis {V : Type*} [AddCommGroup V] [Module ℝ V] (v : Fin 4 → V)
    {p q r : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    v p + v q + v r =
      ∑ k : Fin 4, (if k = p ∨ k = q ∨ k = r then (1 : ℝ) else 0) • v k := by
  classical
  have hset : (Finset.univ.filter fun k : Fin 4 => k = p ∨ k = q ∨ k = r) = {p, q, r} := by
    ext k; simp
  have hnot_pq : p ∉ ({q, r} : Finset (Fin 4)) := by simp [hpq, hpr]
  have hnot_qr : q ∉ ({r} : Finset (Fin 4)) := by simp [hqr]
  simp only [ite_smul, one_smul, zero_smul, ← Finset.sum_filter, hset]
  rw [Finset.sum_insert hnot_pq, Finset.sum_insert hnot_qr, Finset.sum_singleton, add_assoc]

def distinct3 (i₀ i₁ i₂ : Fin 3) : Prop :=
  i₀ ≠ i₁ ∧ i₀ ≠ i₂ ∧ i₁ ≠ i₂

instance (i₀ i₁ i₂ : Fin 3) : Decidable (distinct3 i₀ i₁ i₂) := by
  unfold distinct3; infer_instance

lemma inj_of_distinct3 {i₀ i₁ i₂ : Fin 3} (h : distinct3 i₀ i₁ i₂) :
    Function.Injective (![i₀, i₁, i₂] : Fin 3 → Fin 3) := by
  obtain ⟨h01, h02, h12⟩ := h
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all

def perm3Sum (A₀ A₁ C : Fin 3 → ℝ) : ℝ :=
  ∑ i₀ : Fin 3, ∑ i₁ : Fin 3, ∑ i₂ : Fin 3,
    if distinct3 i₀ i₁ i₂ then A₀ i₀ * A₁ i₁ * C i₂ else 0

lemma perm3Sum_eq (A₀ A₁ C : Fin 3 → ℝ) :
    perm3Sum A₀ A₁ C =
      C 2 * (A₀ 0 * A₁ 1 + A₀ 1 * A₁ 0) +
      C 1 * (A₀ 0 * A₁ 2 + A₀ 2 * A₁ 0) +
      C 0 * (A₀ 1 * A₁ 2 + A₀ 2 * A₁ 1) := by
  unfold perm3Sum
  simp [Fin.sum_univ_three, distinct3]
  ring

lemma fin3_cover {ip iq ir : Fin 3} (hpq : ip ≠ iq) (hpr : ip ≠ ir) (hqr : iq ≠ ir) :
    ∀ i : Fin 3, i = ip ∨ i = iq ∨ i = ir := by
  intro i
  fin_cases ip <;> fin_cases iq <;> fin_cases ir <;> fin_cases i <;> tauto

open Classical in
lemma prim_triple {ι : Type} [Fintype ι] (u : ι → Space 4) (e : Fin 4 ≃ ι)
    (hv_li : LinearIndependent ℝ (u ∘ e))
    (c₀ : Space 4 → ℝ)
    (x : List (ℝ × (Fin 2 → Space 4 → ℝ)))
    (hz : cycleZero u x [c₀])
    {p q r : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    c₀ (u (e r)) * alpha u e x p q +
      c₀ (u (e q)) * alpha u e x p r +
      c₀ (u (e p)) * alpha u e x q r = 0 := by
  set v : Fin 4 → Space 4 := u ∘ e
  let idx₃ : Fin 3 → Fin 4 := ![p, q, r]
  have hidx_inj : Function.Injective idx₃ := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [idx₃]
  let w₃ : Fin 3 → Space 4 := v ∘ idx₃
  have hw₃_li : LinearIndependent ℝ w₃ := hv_li.comp idx₃ hidx_inj
  let F : Submodule ℝ (Space 4) := Submodule.span ℝ (Set.range w₃)
  have hF_dim : Module.finrank ℝ F = 2 + ([c₀] : List (Space 4 → ℝ)).length := by
    have h1 := finrank_span_eq_card hw₃_li
    simpa [F] using h1
  let η : Space 4 := v p + v q + v r
  have hη_mem : η ∈ F := by
    have hpF : v p ∈ F := Submodule.subset_span ⟨0, rfl⟩
    have hqF : v q ∈ F := Submodule.subset_span ⟨1, rfl⟩
    have hrF : v r ∈ F := Submodule.subset_span ⟨2, rfl⟩
    exact F.add_mem (F.add_mem hpF hqF) hrF
  have hη_gen : ∀ T : Set ι, Submodule.span ℝ (u '' T) < F → η ∉ Submodule.span ℝ (u '' T) := by
    intro T hlt hmem
    have hη_eq := sum_three_basis v hpq hpr hqr
    rw [show η = v p + v q + v r from rfl, hη_eq] at hmem
    have hep : e p ∈ T := mem_of_coord_ne_zero e hv_li hmem (m := p) (by simp)
    have heq : e q ∈ T := mem_of_coord_ne_zero e hv_li hmem (m := q) (by simp)
    have her : e r ∈ T := mem_of_coord_ne_zero e hv_li hmem (m := r) (by simp)
    have hF_le : F ≤ Submodule.span ℝ (u '' T) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact Submodule.subset_span ⟨e p, hep, rfl⟩
      · exact Submodule.subset_span ⟨e q, heq, rfl⟩
      · exact Submodule.subset_span ⟨e r, her, rfl⟩
    exact (not_le_of_gt hlt) hF_le
  have hzF := hz F hF_dim η hη_mem hη_gen
  -- Evaluate density u F η (List.ofFn a.2 ++ [c₀]) for each a
  let S₃ : Finset (Fin 3 → Fin 3) :=
    Finset.univ.filter fun π : Fin 3 → Fin 3 => distinct3 (π 0) (π 1) (π 2)
  let φ : (Fin 3 → Fin 3) → (Fin 3 → ι × Bool) :=
    fun π i => (e (idx₃ (π i)), true)
  have hdens : ∀ a : ℝ × (Fin 2 → Space 4 → ℝ),
      density u F η (List.ofFn a.2 ++ [c₀]) =
        Real.sqrt (gr w₃) *
          (c₀ (v r) * (a.2 0 (v p) * a.2 1 (v q) + a.2 0 (v q) * a.2 1 (v p)) +
           c₀ (v q) * (a.2 0 (v p) * a.2 1 (v r) + a.2 0 (v r) * a.2 1 (v p)) +
           c₀ (v p) * (a.2 0 (v q) * a.2 1 (v r) + a.2 0 (v r) * a.2 1 (v q))) := by
    intro a
    have hof3 : List.ofFn a.2 ++ [c₀] = [a.2 0, a.2 1, c₀] := by
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
      rfl
    rw [hof3]
    unfold density
    change (∑ f : Fin 3 → ι × Bool,
      if Submodule.span ℝ (Set.range fun i : Fin 3 => ray u (f i)) = F ∧
          ∃ t : Fin 3 → ℝ, (∀ i, 0 < t i) ∧ η = ∑ i : Fin 3, t i • ray u (f i) then
        Real.sqrt (Matrix.det (Matrix.of fun i j : Fin 3 => dot (ray u (f i)) (ray u (f j)))) *
          ∏ i : Fin 3, ([a.2 0, a.2 1, c₀] : List (Space 4 → ℝ)).get i (ray u (f i))
      else 0) = _
    have hbij : ∑ π ∈ S₃,
        Real.sqrt (gr w₃) *
          (a.2 0 (w₃ (π 0)) * a.2 1 (w₃ (π 1)) * c₀ (w₃ (π 2))) =
        ∑ f : Fin 3 → ι × Bool,
          if Submodule.span ℝ (Set.range fun i : Fin 3 => ray u (f i)) = F ∧
              ∃ t : Fin 3 → ℝ, (∀ i, 0 < t i) ∧ η = ∑ i : Fin 3, t i • ray u (f i) then
            Real.sqrt (Matrix.det (Matrix.of fun i j : Fin 3 =>
              dot (ray u (f i)) (ray u (f j)))) *
              ∏ i : Fin 3, ([a.2 0, a.2 1, c₀] : List (Space 4 → ℝ)).get i (ray u (f i))
          else 0 := by
      refine Finset.sum_of_injOn φ ?_ (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro π₁ _ π₂ _ hφ
        funext i
        have hi := congrFun hφ i
        simp only [φ, Prod.mk.injEq, and_true] at hi
        exact hidx_inj (e.injective hi)
      · intro f _ hfnot
        rw [if_neg]
        rintro ⟨_, t, ht, hsum⟩
        apply hfnot
        let g : Fin 3 → Fin 4 := fun i => e.symm (f i).1
        let b : Fin 3 → Bool := fun i => (f i).2
        have hray : ∀ i : Fin 3,
            ray u (f i) = (if b i then (1 : ℝ) else -1) • v (g i) := by
          intro i
          unfold ray
          have heg : u (f i).1 = v (g i) := by simp [v, g]
          cases hbi : (f i).2 <;> simp [b, hbi, heg]
        have hrhs : ∑ i : Fin 3, t i • ray u (f i) =
            ∑ k : Fin 4, (∑ i : Fin 3,
              if g i = k then t i * (if b i then 1 else -1) else 0) • v k := by
          have h1 : ∀ i : Fin 3,
              t i • ray u (f i) =
              ∑ k : Fin 4,
                (if g i = k then t i * (if b i then 1 else -1) else 0) • v k := by
            intro i
            rw [hray i, smul_smul, Finset.sum_eq_single (g i)]
            · simp
            · intro k _ hk; rw [if_neg (Ne.symm hk), zero_smul]
            · intro h; exact absurd (Finset.mem_univ _) h
          simp only [h1]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => by rw [Finset.sum_smul]
        have hlhs := sum_three_basis v hpq hpr hqr
        rw [show η = v p + v q + v r from rfl, hlhs, hrhs] at hsum
        have hcoord : ∀ k : Fin 4,
            (if k = p ∨ k = q ∨ k = r then (1 : ℝ) else 0) =
              ∑ i : Fin 3,
                if g i = k then t i * (if b i then 1 else -1) else 0 := by
          intro k
          have hdiff : ∑ m : Fin 4,
              ((if m = p ∨ m = q ∨ m = r then (1 : ℝ) else 0) -
                ∑ i : Fin 3,
                  if g i = m then t i * (if b i then 1 else -1) else 0) • v m = 0 := by
            simp only [sub_smul, Finset.sum_sub_distrib, hsum, sub_self]
          have hk0 := Fintype.linearIndependent_iff.1 hv_li _ hdiff k
          linarith
        have hex : ∀ m : Fin 4, (m = p ∨ m = q ∨ m = r) → ∃ i : Fin 3, g i = m := by
          intro m hm
          by_contra hno
          push Not at hno
          have hm1 := hcoord m
          rw [if_pos hm, Finset.sum_eq_zero fun i _ => if_neg (hno i)] at hm1
          norm_num at hm1
        obtain ⟨ip, hip⟩ := hex p (Or.inl rfl)
        obtain ⟨iq, hiq⟩ := hex q (Or.inr (Or.inl rfl))
        obtain ⟨ir, hir⟩ := hex r (Or.inr (Or.inr rfl))
        have hipq : ip ≠ iq := fun h => hpq (by rw [← hip, ← hiq, h])
        have hipr : ip ≠ ir := fun h => hpr (by rw [← hip, ← hir, h])
        have hiqr : iq ≠ ir := fun h => hqr (by rw [← hiq, ← hir, h])
        have hcov := fin3_cover hipq hipr hiqr
        have hginj : Function.Injective g := by
          intro i j hij
          rcases hcov i with rfl | rfl | rfl <;> rcases hcov j with rfl | rfl | rfl <;>
            simp_all
        have hbtrue : ∀ i : Fin 3, b i = true := by
          intro i
          have hmem : g i = p ∨ g i = q ∨ g i = r := by
            rcases hcov i with rfl | rfl | rfl
            · exact Or.inl hip
            · exact Or.inr (Or.inl hiq)
            · exact Or.inr (Or.inr hir)
          have hci := hcoord (g i)
          rw [if_pos hmem, Finset.sum_eq_single i
            (fun j _ hj => if_neg fun h => hj (hginj h))
            (fun h => absurd (Finset.mem_univ _) h), if_pos rfl] at hci
          have hti : 0 < t i := ht i
          cases hbi : b i
          · rw [hbi] at hci; simp at hci; linarith
          · rfl
        let π : Fin 3 → Fin 3 := fun i =>
          if g i = p then 0 else if g i = q then 1 else 2
        have hπ_idx : ∀ i : Fin 3, idx₃ (π i) = g i := by
          intro i
          rcases hcov i with rfl | rfl | rfl
          · simp [π, hip, idx₃]
          · simp [π, hiq, hpq.symm, idx₃]
          · simp [π, hir, hpr.symm, hqr.symm, idx₃]
        have hπ_inj : Function.Injective π := by
          intro i j hij
          apply hginj
          rw [← hπ_idx i, ← hπ_idx j, hij]
        have hπS : π ∈ S₃ := by
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          exact ⟨fun h => absurd (hπ_inj h) (by decide),
            fun h => absurd (hπ_inj h) (by decide),
            fun h => absurd (hπ_inj h) (by decide)⟩
        refine ⟨π, hπS, ?_⟩
        funext i
        apply Prod.ext
        · simp only [φ, hπ_idx i, g, Equiv.apply_symm_apply]
        · simp only [φ]; exact (hbtrue i).symm
      · intro π hπ
        have hd3 : distinct3 (π 0) (π 1) (π 2) := (Finset.mem_filter.1 hπ).2
        have hπ_eq : (![π 0, π 1, π 2] : Fin 3 → Fin 3) = π := by
          funext i; fin_cases i <;> rfl
        have hπ_inj : Function.Injective π := by
          rw [← hπ_eq]; exact inj_of_distinct3 hd3
        have hπ_surj : Function.Surjective π := Finite.surjective_of_injective hπ_inj
        let πe : Equiv.Perm (Fin 3) := Equiv.ofBijective π ⟨hπ_inj, hπ_surj⟩
        have hray_φ : ∀ j : Fin 3, ray u (φ π j) = w₃ (πe j) := fun _ => rfl
        have hcond_true : Submodule.span ℝ (Set.range fun i : Fin 3 => ray u (φ π i)) = F ∧
            ∃ t : Fin 3 → ℝ, (∀ i, 0 < t i) ∧ η = ∑ i : Fin 3, t i • ray u (φ π i) := by
          constructor
          · have hrng : (Set.range fun j : Fin 3 => ray u (φ π j)) = Set.range w₃ :=
              πe.surjective.range_comp w₃
            rw [hrng]
          · refine ⟨fun _ => 1, fun _ => zero_lt_one, ?_⟩
            simp only [one_smul, hray_φ]
            rw [Equiv.sum_comp πe w₃, Fin.sum_univ_three]
            simp only [Fin.isValue, w₃, idx₃, Function.comp_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val_two, η]
            abel
        rw [if_pos hcond_true]
        have hgram : Matrix.det (Matrix.of fun i j : Fin 3 =>
            dot (ray u (φ π i)) (ray u (φ π j))) = gr w₃ := by
          have hsub : (Matrix.of fun i j : Fin 3 =>
              dot (ray u (φ π i)) (ray u (φ π j))) =
              (Matrix.of fun i j : Fin 3 => dot (w₃ i) (w₃ j)).submatrix πe πe := by
            ext i j; rfl
          rw [hsub, Matrix.det_submatrix_equiv_self]; rfl
        rw [hgram]
        congr 1
        rw [Fin.prod_univ_three]
        rfl
    rw [← hbij, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_filter, sum_fin3]
    have hsimp : (∑ i₀ : Fin 3, ∑ i₁ : Fin 3, ∑ i₂ : Fin 3,
        if distinct3 (![i₀, i₁, i₂] 0) (![i₀, i₁, i₂] 1) (![i₀, i₁, i₂] 2) then
          a.2 0 (w₃ (![i₀, i₁, i₂] 0)) * a.2 1 (w₃ (![i₀, i₁, i₂] 1)) *
            c₀ (w₃ (![i₀, i₁, i₂] 2))
        else 0) = perm3Sum (fun k => a.2 0 (w₃ k)) (fun k => a.2 1 (w₃ k))
          (fun k => c₀ (w₃ k)) := rfl
    rw [hsimp, perm3Sum_eq]
    rfl
  have hz2 : (x.map fun a => Real.sqrt (gr w₃) *
      (a.1 * (c₀ (v r) * (a.2 0 (v p) * a.2 1 (v q) + a.2 0 (v q) * a.2 1 (v p)) +
        c₀ (v q) * (a.2 0 (v p) * a.2 1 (v r) + a.2 0 (v r) * a.2 1 (v p)) +
        c₀ (v p) * (a.2 0 (v q) * a.2 1 (v r) + a.2 0 (v r) * a.2 1 (v q))))).sum = 0 := by
    rw [← hzF]
    congr 1
    refine List.map_congr_left fun a _ => ?_
    rw [hdens a]; ring
  rw [list_const_mul] at hz2
  have hsum0 := (mul_eq_zero.1 hz2).resolve_left (gr_pos w₃ hw₃_li).ne'
  have hlin : (x.map fun a =>
      a.1 * (c₀ (v r) * (a.2 0 (v p) * a.2 1 (v q) + a.2 0 (v q) * a.2 1 (v p)) +
        c₀ (v q) * (a.2 0 (v p) * a.2 1 (v r) + a.2 0 (v r) * a.2 1 (v p)) +
        c₀ (v p) * (a.2 0 (v q) * a.2 1 (v r) + a.2 0 (v r) * a.2 1 (v q)))).sum =
      c₀ (v r) * alpha u e x p q + c₀ (v q) * alpha u e x p r +
        c₀ (v p) * alpha u e x q r := by
    have hsplit : (x.map fun a =>
        a.1 * (c₀ (v r) * (a.2 0 (v p) * a.2 1 (v q) + a.2 0 (v q) * a.2 1 (v p)) +
          c₀ (v q) * (a.2 0 (v p) * a.2 1 (v r) + a.2 0 (v r) * a.2 1 (v p)) +
          c₀ (v p) * (a.2 0 (v q) * a.2 1 (v r) + a.2 0 (v r) * a.2 1 (v q)))) =
        x.map fun a =>
          c₀ (v r) * (a.1 * (a.2 0 (v p) * a.2 1 (v q) + a.2 0 (v q) * a.2 1 (v p))) +
          c₀ (v q) * (a.1 * (a.2 0 (v p) * a.2 1 (v r) + a.2 0 (v r) * a.2 1 (v p))) +
          c₀ (v p) * (a.1 * (a.2 0 (v q) * a.2 1 (v r) + a.2 0 (v r) * a.2 1 (v q))) :=
      List.map_congr_left fun a _ => by ring
    rw [hsplit, list_sum_add, list_sum_add, list_const_mul, list_const_mul, list_const_mul]
    rfl
  rwa [hlin] at hsum0

/-! Vanishing of alpha implies cycleZero u x [] -/

open Classical in
noncomputable def W2 {ι : Type} (u : ι → Space 4) (F : Submodule ℝ (Space 4)) (η : Space 4)
    (f : Fin 2 → ι × Bool) : ℝ :=
  if Submodule.span ℝ (Set.range fun i : Fin 2 => ray u (f i)) = F ∧
      ∃ t : Fin 2 → ℝ, (∀ i, 0 < t i) ∧ η = ∑ i : Fin 2, t i • ray u (f i) then
    Real.sqrt (Matrix.det (Matrix.of fun i j : Fin 2 => dot (ray u (f i)) (ray u (f j))))
  else 0

open Classical in
lemma W2_swap {ι : Type} (u : ι → Space 4) (F : Submodule ℝ (Space 4)) (η : Space 4)
    (f : Fin 2 → ι × Bool) :
    W2 u F η (Equiv.arrowCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.refl (ι × Bool)) f) =
      W2 u F η f := by
  unfold W2
  let sw : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  let swF : (Fin 2 → ι × Bool) ≃ (Fin 2 → ι × Bool) :=
    Equiv.arrowCongr sw (Equiv.refl (ι × Bool))
  change (if Submodule.span ℝ (Set.range fun i : Fin 2 => ray u (swF f i)) = F ∧
      ∃ t : Fin 2 → ℝ, (∀ i, 0 < t i) ∧ η = ∑ i : Fin 2, t i • ray u (swF f i) then
    Real.sqrt (Matrix.det (Matrix.of fun i j : Fin 2 => dot (ray u (swF f i)) (ray u (swF f j))))
  else 0) = _
  have hrng : (Set.range fun i : Fin 2 => ray u (swF f i)) =
      Set.range fun i : Fin 2 => ray u (f i) := by
    have hc : (fun i : Fin 2 => ray u (swF f i)) = (fun i => ray u (f i)) ∘ sw.symm := by
      funext i; simp [swF, Equiv.arrowCongr]
    rw [hc]; exact sw.symm.surjective.range_comp _
  have hex : (∃ t : Fin 2 → ℝ, (∀ i, 0 < t i) ∧ η = ∑ i, t i • ray u (swF f i)) ↔
      (∃ t : Fin 2 → ℝ, (∀ i, 0 < t i) ∧ η = ∑ i, t i • ray u (f i)) := by
    constructor
    · rintro ⟨t, ht, hs⟩
      refine ⟨t ∘ sw, fun i => ht _, ?_⟩
      rw [hs, ← Equiv.sum_comp sw]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [swF, Equiv.arrowCongr]
    · rintro ⟨t, ht, hs⟩
      refine ⟨t ∘ sw.symm, fun i => ht _, ?_⟩
      rw [hs, ← Equiv.sum_comp sw.symm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [swF, Equiv.arrowCongr]
  rw [hrng, hex]
  split_ifs
  · congr 1
    have hsub : (Matrix.of fun i j : Fin 2 => dot (ray u (swF f i)) (ray u (swF f j))) =
        (Matrix.of fun i j : Fin 2 => dot (ray u (f i)) (ray u (f j))).submatrix
          sw.symm sw.symm := by
      ext i j; simp [swF, Equiv.arrowCongr]
    rw [hsub, Matrix.det_submatrix_equiv_self]
  · rfl

open Classical in
lemma W2_diag {ι : Type} (u : ι → Space 4) (F : Submodule ℝ (Space 4))
    (hF : Module.finrank ℝ F = 2) (η : Space 4) (f : Fin 2 → ι × Bool)
    (hf01 : (f 0).1 = (f 1).1) : W2 u F η f = 0 := by
  unfold W2
  rw [if_neg]
  rintro ⟨hspan, -⟩
  have hle : Submodule.span ℝ (Set.range fun i : Fin 2 => ray u (f i)) ≤
      Submodule.span ℝ ({u (f 0).1} : Set (Space 4)) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hfi : (f i).1 = (f 0).1 := by
      rcases i with ⟨_ | _ | n, hn⟩
      · rfl
      · exact hf01.symm
      · omega
    dsimp only
    unfold ray
    rw [hfi]
    cases (f i).2
    · exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self _)
    · exact Submodule.mem_span_singleton_self _
  rw [hspan] at hle
  have hfr1 := Submodule.finrank_mono hle
  have hfr2 : Module.finrank ℝ (Submodule.span ℝ ({u (f 0).1} : Set (Space 4))) ≤ 1 := by
    simpa using finrank_span_le_card (R := ℝ) ({u (f 0).1} : Set (Space 4))
  omega

lemma sum_pair_symm_zero {ι : Type} [Fintype ι] (u : ι → Space 4) (e : Fin 4 ≃ ι)
    (x : List (ℝ × (Fin 2 → Space 4 → ℝ)))
    (hα : ∀ p q : Fin 4, p ≠ q → alpha u e x p q = 0)
    (W : (Fin 2 → ι × Bool) → ℝ)
    (hW_sw : ∀ f : Fin 2 → ι × Bool,
      W (Equiv.arrowCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.refl (ι × Bool)) f) = W f)
    (hW_diag : ∀ f : Fin 2 → ι × Bool, (f 0).1 = (f 1).1 → W f = 0) :
    ∑ f : Fin 2 → ι × Bool,
      (x.map fun a => W f * (a.1 * (a.2 0 (u (f 0).1) * a.2 1 (u (f 1).1)))).sum = 0 := by
  let sw : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  let swF : (Fin 2 → ι × Bool) ≃ (Fin 2 → ι × Bool) :=
    Equiv.arrowCongr sw (Equiv.refl (ι × Bool))
  let term : (Fin 2 → ι × Bool) → ℝ := fun f =>
    (x.map fun a => W f * (a.1 * (a.2 0 (u (f 0).1) * a.2 1 (u (f 1).1)))).sum
  change ∑ f : Fin 2 → ι × Bool, term f = 0
  have hswap : ∑ f : Fin 2 → ι × Bool, term f = ∑ f : Fin 2 → ι × Bool, term (swF f) := by
    rw [← Equiv.sum_comp swF]
  have h2 : (∑ f : Fin 2 → ι × Bool, term f) + (∑ f : Fin 2 → ι × Bool, term (swF f)) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun f _ => ?_
    have hsw0 : (swF f 0).1 = (f 1).1 := by simp [swF, Equiv.arrowCongr, sw]
    have hsw1 : (swF f 1).1 = (f 0).1 := by simp [swF, Equiv.arrowCongr, sw]
    have hWf : W (swF f) = W f := hW_sw f
    dsimp only [term]
    rw [hWf, hsw0, hsw1, ← list_sum_add]
    have hfactor : (x.map fun a =>
        W f * (a.1 * (a.2 0 (u (f 0).1) * a.2 1 (u (f 1).1))) +
          W f * (a.1 * (a.2 0 (u (f 1).1) * a.2 1 (u (f 0).1)))) =
        x.map fun a => W f * (a.1 * (a.2 0 (u (f 0).1) * a.2 1 (u (f 1).1) +
          a.2 0 (u (f 1).1) * a.2 1 (u (f 0).1))) :=
      List.map_congr_left fun a _ => by ring
    rw [hfactor, list_const_mul]
    have hcomb : (x.map fun a =>
        a.1 * (a.2 0 (u (f 0).1) * a.2 1 (u (f 1).1) +
          a.2 0 (u (f 1).1) * a.2 1 (u (f 0).1))).sum =
        alpha u e x (e.symm (f 0).1) (e.symm (f 1).1) := by
      unfold alpha
      simp only [Equiv.apply_symm_apply]
    rw [hcomb]
    by_cases hne : e.symm (f 0).1 = e.symm (f 1).1
    · rw [hW_diag f (e.symm.injective hne), zero_mul]
    · rw [hα _ _ hne, mul_zero]
  linarith

open Classical in
lemma cycleZero_of_alpha_zero {ι : Type} [Fintype ι] (u : ι → Space 4) (e : Fin 4 ≃ ι)
    (x : List (ℝ × (Fin 2 → Space 4 → ℝ)))
    (hx_ev : ∀ a ∈ x, ∀ i j, a.2 i (-u j) = a.2 i (u j))
    (hα : ∀ p q : Fin 4, p ≠ q → alpha u e x p q = 0) :
    cycleZero u x [] := by
  intro F hF η _ _
  simp only [List.length_nil, add_zero] at hF
  have h1 : (x.map fun a => a.1 * density u F η (List.ofFn a.2 ++ [])) =
      x.map fun a => ∑ f : Fin 2 → ι × Bool,
        W2 u F η f * (a.1 * (a.2 0 (u (f 0).1) * a.2 1 (u (f 1).1))) := by
    refine List.map_congr_left fun a ha => ?_
    have hof : List.ofFn a.2 = [a.2 0, a.2 1] := by
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
      rfl
    rw [List.append_nil, hof]
    unfold density W2
    change a.1 * (∑ f : Fin 2 → ι × Bool,
      if Submodule.span ℝ (Set.range fun i : Fin 2 => ray u (f i)) = F ∧
          ∃ t : Fin 2 → ℝ, (∀ i, 0 < t i) ∧ η = ∑ i : Fin 2, t i • ray u (f i) then
        Real.sqrt (Matrix.det (Matrix.of fun i j : Fin 2 => dot (ray u (f i)) (ray u (f j)))) *
          ∏ i : Fin 2, ([a.2 0, a.2 1] : List (Space 4 → ℝ)).get i (ray u (f i))
      else 0) = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    split_ifs with hc
    · rw [Fin.prod_univ_two]
      have hg0 : ([a.2 0, a.2 1] : List (Space 4 → ℝ)).get 0 = a.2 0 := rfl
      have hg1 : ([a.2 0, a.2 1] : List (Space 4 → ℝ)).get 1 = a.2 1 := rfl
      rw [hg0, hg1]
      have hr0 : a.2 0 (ray u (f 0)) = a.2 0 (u (f 0).1) := by
        unfold ray; cases (f 0).2 <;> [exact hx_ev a ha 0 (f 0).1; rfl]
      have hr1 : a.2 1 (ray u (f 1)) = a.2 1 (u (f 1).1) := by
        unfold ray; cases (f 1).2 <;> [exact hx_ev a ha 1 (f 1).1; rfl]
      rw [hr0, hr1]; ring
    · ring
  rw [h1, list_sum_comm]
  exact sum_pair_symm_zero u e x hα (W2 u F η) (W2_swap u F η) (W2_diag u F hF η)

end OMA.P_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H1

open OMA.P_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H1 in
theorem OMA.solution : OMA.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1.H1 := by
  intro ι _ hcard u hli _ c₀ hc₀ x hx_ev hz
  let e : Fin 4 ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  have hv_li : LinearIndependent ℝ (u ∘ e) := hli.comp e e.injective
  have hdet_ne : (rows u e).det ≠ 0 := by
    have h1 : rows u e = Matrix.of (u ∘ e) := rfl
    rw [h1, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
      ← Matrix.linearIndependent_rows_iff_isUnit]
    exact hv_li
  have hdet_pos : 0 < |(rows u e).det| := abs_pos.2 hdet_ne
  have heh := evenHodge_four u e x
  have h012 := prim_triple u e hv_li c₀ x hz (p := 0) (q := 1) (r := 2)
    (by decide) (by decide) (by decide)
  have h013 := prim_triple u e hv_li c₀ x hz (p := 0) (q := 1) (r := 3)
    (by decide) (by decide) (by decide)
  have h023 := prim_triple u e hv_li c₀ x hz (p := 0) (q := 2) (r := 3)
    (by decide) (by decide) (by decide)
  have h123 := prim_triple u e hv_li c₀ x hz (p := 1) (q := 2) (r := 3)
    (by decide) (by decide) (by decide)
  obtain ⟨hpos_q, hzero_q⟩ := bool4_sos (hc₀ (e 0)).2 (hc₀ (e 1)).2 (hc₀ (e 2)).2 (hc₀ (e 3)).2
    h012 h013 h023 h123
  change 0 ≤ evenHodge u x [] ∧ (evenHodge u x [] = 0 → cycleZero u x [])
  rw [heh]
  refine ⟨mul_nonneg hdet_pos.le (by linarith), fun h0 => ?_⟩
  have hq0 : alpha u e x 0 1 * alpha u e x 2 3 +
      alpha u e x 0 2 * alpha u e x 1 3 +
      alpha u e x 0 3 * alpha u e x 1 2 = 0 := by
    have h2 := (mul_eq_zero.1 h0).resolve_left hdet_pos.ne'
    linarith
  obtain ⟨ha01, ha02, ha03, ha12, ha13, ha23⟩ := hzero_q hq0
  refine cycleZero_of_alpha_zero u e x hx_ev fun p q hpq => ?_
  fin_cases p <;> fin_cases q
  · exact absurd rfl hpq
  · exact ha01
  · exact ha02
  · exact ha03
  · rw [alpha_symm]; exact ha01
  · exact absurd rfl hpq
  · exact ha12
  · exact ha13
  · rw [alpha_symm]; exact ha02
  · rw [alpha_symm]; exact ha12
  · exact absurd rfl hpq
  · exact ha23
  · rw [alpha_symm]; exact ha03
  · rw [alpha_symm]; exact ha13
  · rw [alpha_symm]; exact ha23
  · exact absurd rfl hpq
