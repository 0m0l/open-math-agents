import OMAReductions.R_oeis_a380354_R1
import Mathlib

/-!
Credit: @Zihanbubu
Source: OEIS A380354
Compare @flash631's board notes on finite preimages for a short prefix.
Use a longer prefix to absorb an entire interval. The new infinite
estimate is on products of the ratios phi(z)/z, not on preimage sets.
The two finite tests are also left as goals.
-/
namespace OMA.R_oeis_a380354_R1_H2_R1
open OMA.S_oeis_a380354

def H1 : Prop := ∀ n : ℕ, 187 ≤ n → n < 220 → a n = 20 ∨ a n = 64

def H2 : Prop := ∀ x : ℕ, x ≤ 100000 →
  let y := ((List.range 220).map (Nat.nth Nat.Prime)).foldr
    (fun p t => Nat.totient (p+t)) x
  y = 20 ∨ y = 64

def H3 : Prop := ∀ n : ℕ, 220 ≤ n →
  let L := ((List.range n).drop 220).map (Nat.nth Nat.Prime)
  ∃ w : ℕ → ℝ, w 0 = 1 ∧ ∀ (i p : ℕ) (s : List ℕ), L.drop i = p :: s →
    let z := p + s.foldr (fun q t => Nat.totient (q+t)) 0
    w (i+1) = w i * ((Nat.totient z : ℝ) / z) ∧
      w (i+1) * p ≤ 2000 * ((49:ℝ)/50)^i

lemma envelope (L : List ℕ) (w : ℕ → ℝ) (hw : w 0 = 1)
    (h : ∀ (i p : ℕ) (s : List ℕ), L.drop i = p :: s →
      let z := p + s.foldr (fun q t => Nat.totient (q+t)) 0
      w (i+1) = w i * ((Nat.totient z : ℝ) / z) ∧
      w (i+1) * p ≤ 2000 * ((49:ℝ)/50)^i) :
    L.foldr (fun q t => Nat.totient (q+t)) 0 ≤ 100000 := by
  have bound (s : List ℕ) (i : ℕ) (e : L.drop i = s) :
      w i * (s.foldr (fun q t => Nat.totient (q+t)) 0 : ℕ) ≤
        100000 * ((49:ℝ)/50)^i := by
    induction s generalizing i with
    | nil => simp only [List.foldr_nil,Nat.cast_zero,mul_zero]; positivity
    | cons p s ih =>
      let x := s.foldr (fun q t => Nat.totient (q+t)) 0
      obtain ⟨step,cost⟩ := h i p s e
      have tail := ih (i+1) (by rw [List.drop_add_one_eq_tail_drop,e];rfl)
      change w (i+1) * (x : ℝ) ≤ _ at tail
      have trans : w i * (Nat.totient (p+x) : ℝ) = w (i+1) * ((p:ℝ)+x) := by
        rw [← Nat.cast_add,step]
        by_cases hz : p+x = 0
        · change _ = w i * ((Nat.totient (p+x) : ℝ) / (p+x:ℕ)) * (p+x:ℕ)
          simp [hz]
        · change _ = w i * ((Nat.totient (p+x) : ℝ) / (p+x:ℕ)) * (p+x:ℕ)
          rw [mul_assoc, div_mul_cancel₀ _ (by exact_mod_cast hz)]
      change w i * (Nat.totient (p+x) : ℝ) ≤ _
      rw [trans,mul_add]
      rw [pow_succ] at tail
      linarith only [cost,tail]
  have r := bound L 0 (by simp)
  rw [hw,one_mul,pow_zero,mul_one] at r
  exact_mod_cast r

theorem main : H1 → H2 → H3 → OMA.R_oeis_a380354_R1.H2 := by
  intro small absorb decay n hn
  by_cases h : n < 220
  · exact small n hn h
  obtain ⟨w,hw,hd⟩ := decay n (by omega)
  have H := absorb _ (envelope _ w hw hd)
  unfold a
  rw [← List.take_append_drop 220 (List.range n),List.map_append,List.foldr_append,
      List.take_range,min_eq_left (by omega : 220 ≤ n)]
  exact H

end OMA.R_oeis_a380354_R1_H2_R1
