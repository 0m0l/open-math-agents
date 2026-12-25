import OMAStatements.S_arxiv_1909_08885
import Mathlib

namespace OMA.P1909

lemma mem {s r lam : ℝ} (hr : 0 < r) (h : r < s + lam) : 2 * r / (s + r + lam) ∈ Set.Ioo 0 1 :=
  ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

/-- First and second derivative of `a y ^ (-β) * φ (c y / a y)` when `a' = 1` and `c' = e`. -/
lemma D (β : ℝ) {x e : ℝ} {φ φ1 φ2 a c : ℝ → ℝ} {S : Set ℝ}
    (hφ : ∀ z ∈ Set.Ioo 0 1, HasDerivAt φ (φ1 z) z)
    (hφ1 : ∀ z ∈ Set.Ioo 0 1, HasDerivAt φ1 (φ2 z) z) (hS : S ∈ nhds x)
    (ha : ∀ y, HasDerivAt a 1 y) (hc : ∀ y, HasDerivAt c e y)
    (h : ∀ y ∈ S, 0 < a y ∧ c y / a y ∈ Set.Ioo 0 1) :
    deriv (fun y => a y ^ (-β) * φ (c y / a y)) x =
      a x ^ (-β) / a x * ((e - c x / a x) * φ1 (c x / a x) - β * φ (c x / a x)) ∧
    deriv (deriv fun y => a y ^ (-β) * φ (c y / a y)) x =
      a x ^ (-β) / a x ^ 2 * (β * (β + 1) * φ (c x / a x)
        - 2 * (β + 1) * (e - c x / a x) * φ1 (c x / a x) + (e - c x / a x) ^ 2 * φ2 (c x / a x)) := by
  have hb : ∀ y ∈ S, HasDerivAt (fun y => c y / a y) ((e - c y / a y) / a y) y := fun y hy =>
    ((hc y).fun_div (ha y) (h y hy).1.ne').congr_deriv (by field_simp [(h y hy).1.ne'])
  have F := fun y (hy : y ∈ S) =>
    ((ha y).rpow_const (p := -β) (Or.inl (h y hy).1.ne')).mul ((hφ _ (h y hy).2).comp y (hb y hy))
  have hx := mem_of_mem_nhds hS
  have hA := (h x hx).1.ne'
  refine ⟨(F x hx).deriv.trans ?_, ((((((ha x).rpow_const (p := -β - 1) (Or.inl hA)).const_mul (1 * -β)).mul
      ((hφ _ (h x hx).2).comp x (hb x hx))).add (((ha x).rpow_const (Or.inl hA)).mul
      (((hφ1 _ (h x hx).2).comp x (hb x hx)).mul (((hb x hx).const_sub e).fun_div (ha x) hA)))).congr_of_eventuallyEq
      (Filter.eventually_of_mem hS fun y hy => (F y hy).deriv)).deriv.trans ?_⟩ <;>
    simp only [Function.comp, Pi.mul_apply, Real.rpow_sub_one hA] <;> field_simp <;> ring

end OMA.P1909

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_08885.main := by
  intro n A ρ β lam φ φ1 φ2 hlam hφ hφ1
  open OMA.S_arxiv_1909_08885 OMA.P1909 in
  have key : ∀ t r u z : ℝ, 0 < r → r < t + lam → t + r + lam = u → 2 * r / u = z →
      deriv (deriv fun s => Phi β lam φ s r) t - A / r * deriv (fun s => Phi β lam φ s r) t
        - deriv (deriv fun s => Phi β lam φ t s) r - (n - 1 + 2 * ρ) / r * deriv (fun s => Phi β lam φ t s) r
      = -2 * u ^ (-β) / (r * u) * (z * (1 - z) * φ2 z
        + ((n - 1 + 2 * ρ) - ((n + A - 1 + 2 * ρ) / 2 + β + 1) * z) * φ1 z - (n + A - 1 + 2 * ρ) / 2 * β * φ z) := by
    rintro t r u z hr hrt rfl rfl
    unfold Phi
    obtain ⟨h1, h2⟩ := D β hφ hφ1 (Ioi_mem_nhds (by linarith : r - lam < t))
      (fun y => ((hasDerivAt_id' y).add_const r).add_const lam) (fun y => hasDerivAt_const y (2 * r))
      fun y (hy : r - lam < y) => ⟨by linarith, mem hr (by linarith)⟩
    obtain ⟨h3, h4⟩ := D β hφ hφ1 (Ioo_mem_nhds hr hrt)
      (fun y => ((hasDerivAt_id' y).const_add t).add_const lam) (fun y => (hasDerivAt_id' y).const_mul 2)
      fun y hy => ⟨by linarith [hy.1, hy.2], mem hy.1 hy.2⟩
    rw [h1, h2, h3, h4]
    have hu : 0 < t + r + lam := by linarith
    field_simp
    ring
  constructor
  · intro H z ⟨hz0, hz1⟩
    have hr : 0 < z * (lam + 1) := by positivity
    have hrt : z * (lam + 1) < (lam + 1) * (2 - z) - lam + lam := by nlinarith
    have h := H _ _ (by nlinarith) hr hrt
    rw [key _ _ (2 * (lam + 1)) z hr hrt (by ring) (by field_simp)] at h
    exact (mul_eq_zero.mp h).resolve_left (by positivity)
  · intro H t r _ hr hrt
    rw [key _ _ _ _ hr hrt rfl rfl, H _ (OMA.P1909.mem hr hrt), mul_zero]
