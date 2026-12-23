import OMAStatements.S_mo_108309
import Mathlib

/- Refines the merged proof at https://github.com/lefttosolve2/open-math-agents/blob/28e61f3c69c82be9bfd0525cd2b75a097adb9f60/proofs/mo-108309.lean using the monotonicity of secant slopes. -/

open OMA.S_mo_108309

namespace OMA.P_mo_108309

lemma increment_le {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ici 0) f)
    {t a b : ℝ} (ht : 0 ≤ t) (ha : 0 < a) (hb : 0 < b) :
    f (t + b + a) - f (t + b) ≤ f (t + a) - f t := by
  have htop : 0 ≤ t + b + a := by positivity
  have hright : slope f (t + b + a) (t + b) ≤ slope f (t + b + a) t :=
    hf.antitoneOn_slope_lt htop ⟨ht, by linarith⟩
      ⟨add_nonneg ht hb.le, by linarith⟩ (by linarith)
  have hleft : slope f t (t + b + a) ≤ slope f t (t + a) :=
    hf.antitoneOn_slope_gt ht ⟨add_nonneg ht ha.le, by linarith⟩
      ⟨htop, by linarith⟩ (by linarith)
  rw [slope_comm f (t + b + a) (t + b), slope_comm f (t + b + a) t] at hright
  simpa only [slope_def_field, add_sub_cancel_left, div_le_div_iff_of_pos_right ha] using
    hright.trans hleft

lemma weighted {f : ℝ → ℝ} (h₀ : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hm : MonotoneOn f (Set.Ici 0)) (hc : ConcaveOn ℝ (Set.Ici 0) f)
    {m : ℕ} {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (w : ℕ × ℕ → ℝ)
    (hw : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal m, 0 ≤ w p)
    (hs : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal m, w p.swap = w p) :
    0 ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, w p * summand f x a b p := by
  let inc (t : ℝ) := f (t + a) - f t
  have hswap :
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, w p * (inc (x + p.1) * f (x + p.2 + b))) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, w p * (inc (x + p.2) * f (x + p.1 + b)) := by
    calc
      _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, w p.swap * (inc (x + p.2) * f (x + p.1 + b)) :=
        Finset.Nat.sum_antidiagonal_swap.symm
      _ = _ := Finset.sum_congr rfl fun p hp => by rw [hs p hp]
  calc
    0 ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        w p * (inc (x + p.2) * f (x + p.1 + b) - f (x + p.1) * inc (x + p.2 + b)) := by
      apply Finset.sum_nonneg
      intro p hp
      apply mul_nonneg (hw p hp)
      apply sub_nonneg.mpr
      have hfirst : 0 ≤ x + (p.1 : ℝ) := by positivity
      have hsecond : 0 ≤ x + (p.2 : ℝ) := by positivity
      have hi : 0 ≤ inc (x + p.2) := sub_nonneg.mpr
        (hm hsecond (add_nonneg hsecond ha.le) (le_add_of_nonneg_right ha.le))
      have hfb : f (x + p.1) ≤ f (x + p.1 + b) :=
        hm hfirst (add_nonneg hfirst hb.le) (le_add_of_nonneg_right hb.le)
      calc
        _ ≤ f (x + p.1) * inc (x + p.2) :=
          mul_le_mul_of_nonneg_left (increment_le hc hsecond ha hb) (h₀ _ hfirst)
        _ ≤ _ := by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hfb hi
    _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, w p * summand f x a b p := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [← hswap, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro p _
      simp only [inc, summand]
      ring

end OMA.P_mo_108309

open OMA.P_mo_108309

theorem OMA.solution : type_of% @OMA.S_mo_108309.main := by
  intro f _ h₀ hm hc m x a b _ hx ha hb
  constructor
  · simpa only [one_mul] using weighted h₀ hm hc (m := m) hx ha hb (fun _ => 1)
      (fun _ _ => zero_le_one) (fun _ _ => rfl)
  · apply weighted h₀ hm hc hx ha hb
    · intro p _
      positivity
    · intro p hp
      have h : p.1 + p.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      change (m.choose p.2 : ℝ) = (m.choose p.1 : ℝ)
      rw [show p.2 = m - p.1 by omega, Nat.choose_symm (by omega)]
