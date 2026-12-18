import OMAStatements.S_arxiv_2606_23089
import Mathlib

open OMA.S_arxiv_2606_23089

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_23089.main := by
  intro f hf hs L a hL ha _
  have R {g : ℝ → ℝ} (hg : Continuous g) (h : ∀ x y, |x| < |y| → g x < g y) {r : ℝ} (hr : 0 ≤ r) : g (-r) ≤ g r :=
    ge_of_tendsto (hg.tendsto r |>.mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall (s := Set.Ioi r) fun t (ht : r < t) => (h _ _ (by rw [abs_neg, abs_of_nonneg hr]; exact ht.trans_le (le_abs_self t))).le)
  have E {g : ℝ → ℝ} (hg : Continuous g) (h : ∀ x y, |x| < |y| → g x < g y) : g (a/2) = g (-(a/2)) :=
    le_antisymm (by simpa using R (hg.comp continuous_neg) (fun x y e => h _ _ (by simpa using e)) (by positivity)) (R hg h (by positivity))
  have hx y : f (a/2, y) = f (-(a/2), y) := E (hf.comp (continuous_id.prodMk continuous_const)) fun x x' h => hs.1 _ _ y h
  have hy x : f (x, a/2) = f (x, -(a/2)) := neg_injective (E (hf.comp (continuous_const.prodMk continuous_id)).neg fun y y' h => neg_lt_neg (hs.2 x _ _ h))
  refine ⟨0, by simp; linarith, by simp; linarith, (a/2, 0), (0, a/2), by simp [dot, sq], by simp [dot, sq], by simp [dot], by simpa using hy (a/2), by simpa using hx (a/2), by simpa using (hx _).trans (hy _)⟩
