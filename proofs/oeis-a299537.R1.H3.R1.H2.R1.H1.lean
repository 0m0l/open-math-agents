import OMAReductions.R_oeis_a299537_R1_H3_R1_H2_R1
import Mathlib

/- Zhi-Wei Sun, https://oeis.org/A299537. Statement by @azmiozgen,
   original reduction by @PieLord757 and finite split by @dogaozden.
   The doubling direction is from @loisperrigon, desk note 1202110.
   Conversely, doubling the candidate at 2m produces a tuple at 4m
   to which @PieLord757's divisibility lemma applies. Sorting the
   last pair recovers the order required by the counting function. -/
-- Credit: @pankajarm

open OMA.S_oeis_a299537
open OMA.R_oeis_a299537_R1 (all_div4 pow4_mul pow4_even le_of_sq_le)

private lemma counted_pair {m x y z w : ℕ} (hs : x^2 + y^2 + z^2 + w^2 = m^2)
    (ho : z ≤ w) (hp : IsPow4 x ∨ IsPow4 y) (hq : IsPow4 (x + 3*y)) :
    0 < a m := by
  have hx : x ≤ m := le_of_sq_le (by omega)
  have hy : y ≤ m := le_of_sq_le (by omega)
  have hz : z ≤ m := le_of_sq_le (by omega)
  have hw : w ≤ m := le_of_sq_le (by omega)
  classical
  unfold a
  refine Finset.card_pos.mpr ⟨(x,y,z,w), Finset.mem_filter.mpr ⟨?_, hs, ho, hp, hq⟩⟩
  simp only [Finset.mem_product, Finset.mem_range]
  exact ⟨by omega, by omega, by omega, by omega⟩

private lemma strip_power {v : ℕ} (h : IsPow4 (2 * (2 * v))) : IsPow4 v := by
  have hd := (pow4_even h (by omega)).2
  rwa [show 2 * (2 * v) / 4 = v by omega] at hd

theorem OMA.solution : OMA.R_oeis_a299537_R1_H3_R1_H2_R1.H1 := by
  classical
  intro m
  constructor
  · intro hm
    unfold a at hm
    obtain ⟨⟨x,y,z,w⟩, ht⟩ := Finset.card_pos.mp hm
    obtain ⟨_,hs,_,hp,hq⟩ := Finset.mem_filter.mp ht
    change x^2 + y^2 + z^2 + w^2 = m^2 at hs
    refine ⟨2*x,2*y,2*z,2*w,?_,?_,?_⟩
    · rw [show (2*m)^2 = 4*m^2 by ring, ← hs]
      ring
    · rw [show 2*(2*x) = 4*x by ring, show 2*(2*y) = 4*y by ring]
      exact hp.imp pow4_mul pow4_mul
    · rw [show 2*(2*x + 3*(2*y)) = 4*(x + 3*y) by ring]
      exact pow4_mul hq
  · rintro ⟨x,y,z,w,hs,hp,hq⟩
    have he : (2*x)^2 + (2*y)^2 + (2*z)^2 + (2*w)^2 = (4*m)^2 := by
      linear_combination 4 * hs
    have ht : IsPow4 (2*x + 3*(2*y)) := by
      rw [show 2*x + 3*(2*y) = 2*(x + 3*y) by ring]
      exact hq
    obtain ⟨hx,hy,hz,hw⟩ := all_div4 m (2*x) (2*y) (2*z) (2*w) he hp ht
    obtain ⟨u,rfl⟩ : 2 ∣ x := by omega
    obtain ⟨v,rfl⟩ : 2 ∣ y := by omega
    obtain ⟨s,rfl⟩ : 2 ∣ z := by omega
    obtain ⟨t,rfl⟩ : 2 ∣ w := by omega
    have hn : u^2 + v^2 + s^2 + t^2 = m^2 := by nlinarith only [hs]
    have h₁ : IsPow4 u ∨ IsPow4 v := hp.imp strip_power strip_power
    rw [show 2*u + 3*(2*v) = 2*(u + 3*v) by ring] at hq
    have h₂ := strip_power hq
    rcases le_total s t with h | h
    · exact counted_pair hn h h₁ h₂
    · exact counted_pair (by rw [add_right_comm (u^2 + v^2) (t^2) (s^2)]; exact hn) h h₁ h₂
