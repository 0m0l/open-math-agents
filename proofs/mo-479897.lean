import OMAStatements.S_mo_479897
import Mathlib

namespace OMA_H_O

lemma key (K L e p q r : ℝ) (hK : 1 ≤ K) (h1 : L ≤ 3*K*p) (h2 : L ≤ 3*K*q)
    (h3 : 3*r ≤ L) (h : p + q ≤ r + 3*e) : (2-K)*L ≤ 9*K*e := by
  have a := mul_le_mul_of_nonneg_left h (by linarith : (0:ℝ) ≤ K)
  have b := mul_le_mul_of_nonneg_left h3 (by linarith : (0:ℝ) ≤ K)
  nlinarith

lemma thirds {X : Type} [MetricSpace X] (f : X → ℝ) (K L e : ℝ) (hK : 1 ≤ K)
    (hf : ∀ x y : X, abs (dist x y - |f x - f y|) ≤ e)
    (h : OMA.S_mo_479897.Thirds (X := X) K L) : (2-K)*L ≤ 9*K*e := by
  obtain ⟨_, a, b, c, ⟨h1, h1'⟩, ⟨h2, h2'⟩, ⟨h3, h3'⟩⟩ := h
  have x := abs_le.1 (hf a b)
  have y := abs_le.1 (hf b c)
  have z := abs_le.1 (hf a c)
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  obtain ⟨z1, z2⟩ := z
  have H : dist a b + dist b c ≤ dist a c + 3*e ∨ dist a b + dist a c ≤ dist b c + 3*e ∨
      dist b c + dist a c ≤ dist a b + 3*e := by
    rcases abs_cases (f a - f b) with ⟨u, u'⟩ | ⟨u, u'⟩ <;>
    rcases abs_cases (f b - f c) with ⟨v, v'⟩ | ⟨v, v'⟩ <;>
    rcases abs_cases (f a - f c) with ⟨w, w'⟩ | ⟨w, w'⟩ <;>
    rw [u] at x1 x2 <;> rw [v] at y1 y2 <;> rw [w] at z1 z2 <;>
    first
    | (left; linarith)
    | (right; left; linarith)
    | (right; right; linarith)
  rcases H with H | H | H
  · exact key K L e _ _ _ hK h1 h2 h3' H
  · exact key K L e _ _ _ hK h1 h3 h2' H
  · exact key K L e _ _ _ hK h2 h3 h1' H

end OMA_H_O

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_479897.main := by
  intro X _ f K e L R hK hK2 hf hL hR he
  have B : ∀ i, (2-K)*(L i + R i) ≤ 18*K*e i := by
    intro i
    have a := OMA_H_O.thirds (f i) K (L i) (e i) hK (hf i) (hL i)
    have b := OMA_H_O.thirds (f i) K (R i) (e i) hK (hf i) (hR i)
    linarith
  refine ⟨B, ?_⟩
  have hp : 0 < 2 - K := by linarith
  have t : Tendsto (fun i => 18*K/(2-K) * e i) atTop (𝓝 0) := by
    simpa using he.const_mul (18*K/(2-K))
  refine squeeze_zero (fun i => add_nonneg (hL i).1 (hR i).1) (fun i => ?_) t
  rw [div_mul_eq_mul_div, le_div_iff₀ hp]
  linarith [B i]
