import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1
import Mathlib

/-!
# Divisibility of uniform residue counts via the first moment modulo `p²`

Given a prime `p` with `p² ∣ N`, a subset `S ⊆ ZMod N` whose residue-class populations
`w i = |{x ∈ S : x ≡ i (mod p)}|` are pairwise congruent modulo `p`, and whose directed
first moment over `P = {(x, y) ∈ S × S : x - y ≡ 1 (mod p)}` equals `|P|` in `ZMod (p²)`,
proves `p ∣ w i` for every `i : ZMod p`.
-/

namespace MomentDiv

open Finset

private lemma mul_p_eq_zero_of_castHom_zero {p : ℕ} [NeZero p] (hp : p.Prime)
    {y : ZMod (p ^ 2)} (hy : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) y = 0) :
    (p : ZMod (p ^ 2)) * y = 0 := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hcast : ((y.val : ℕ) : ZMod p) = 0 := by
    rw [← map_natCast (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)),
      ZMod.natCast_zmod_val]
    exact hy
  have hdvd : p ∣ y.val := (ZMod.natCast_eq_zero_iff y.val p).mp hcast
  obtain ⟨k, hk⟩ := hdvd
  rw [← ZMod.natCast_zmod_val y, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  refine ⟨k, ?_⟩
  rw [hk, sq, mul_assoc]

private lemma val_sub_pred_val {p : ℕ} [NeZero p] (hp : p.Prime) (i : ZMod p) :
    (i.val : ZMod (p ^ 2)) - ((i - 1).val : ZMod (p ^ 2)) =
      if i = 0 then 1 - (p : ZMod (p ^ 2)) else 1 := by
  have hp1 : 1 ≤ p := hp.one_le
  by_cases hi : i = 0
  · subst hi
    rw [if_pos rfl, ZMod.val_zero, Nat.cast_zero, zero_sub, zero_sub]
    have hneg1 : (-1 : ZMod p).val = p - 1 := by
      have h1 : ((-1 : ZMod p) : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
        rw [Nat.cast_sub hp1, Nat.cast_one, ZMod.natCast_self, zero_sub]
      rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [hneg1, Nat.cast_sub hp1, Nat.cast_one]
    ring
  · rw [if_neg hi]
    have hpos : 0 < i.val := Nat.pos_of_ne_zero fun h => hi ((ZMod.val_eq_zero i).mp h)
    have hlt : i.val < p := i.val_lt
    have hpred : (i - 1).val = i.val - 1 := by
      have h1 : i - 1 = ((i.val - 1 : ℕ) : ZMod p) := by
        rw [Nat.cast_sub hpos, Nat.cast_one, ZMod.natCast_zmod_val]
      rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [hpred, Nat.cast_sub hpos, Nat.cast_one]
    ring

theorem moment_dvd_card :
    ∀ (N p : ℕ) [NeZero N] [NeZero p], p.Prime →
      ∀ (S : Finset (ZMod N)) (d : p ∣ N) (d2 : p ^ 2 ∣ N),
      let f := ZMod.castHom d (ZMod p)
      let g := ZMod.castHom d2 (ZMod (p ^ 2))
      let P := (S ×ˢ S).filter fun z => f z.1 - f z.2 = 1
      (∀ i j : ZMod p, (S.filter fun x => f x = i).card % p = (S.filter fun x => f x = j).card % p) →
      (∑ z ∈ P, (g z.1 - g z.2)) = (P.card : ZMod (p ^ 2)) →
      ∀ i : ZMod p, p ∣ (S.filter fun x => f x = i).card := by
  intro N p _ _ hp S d d2 f g P hmod hmom
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  let A : ZMod p → Finset (ZMod N) := fun i => S.filter fun x => f x = i
  let w : ZMod p → ℕ := fun i => (A i).card
  let U : ZMod p → ZMod (p ^ 2) := fun i => ∑ x ∈ A i, g x
  have hfiber : ∀ i : ZMod p,
      P.filter (fun z => f z.1 = i) = A i ×ˢ A (i - 1) := by
    intro i
    ext ⟨x, y⟩
    simp only [P, A, mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨hx, hy⟩, hdiff⟩, hfx⟩
      refine ⟨⟨hx, hfx⟩, ⟨hy, ?_⟩⟩
      rw [hfx] at hdiff
      linear_combination -hdiff
    · rintro ⟨⟨hx, hfx⟩, ⟨hy, hfy⟩⟩
      refine ⟨⟨⟨hx, hy⟩, ?_⟩, hfx⟩
      rw [hfx, hfy]
      ring
  have hPcard : P.card = ∑ i : ZMod p, w i * w (i - 1) := by
    rw [card_eq_sum_card_fiberwise (s := P) (t := univ) (f := fun z => f z.1)
      (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun i _ => ?_
    rw [hfiber i, card_product]
  have hsumP : ∑ z ∈ P, (g z.1 - g z.2) =
      ∑ i : ZMod p, U i * ((w (i - 1) : ZMod (p ^ 2)) - (w (i + 1) : ZMod (p ^ 2))) := by
    rw [← sum_fiberwise_of_maps_to (s := P) (t := univ) (g := fun z => f z.1)
      (fun _ _ => mem_univ _)]
    have hstep : ∀ i : ZMod p,
        ∑ z ∈ P.filter (fun z => f z.1 = i), (g z.1 - g z.2) =
          (w (i - 1) : ZMod (p ^ 2)) * U i - (w i : ZMod (p ^ 2)) * U (i - 1) := by
      intro i
      rw [hfiber i, sum_product]
      simp_rw [sum_sub_distrib]
      have h1 : ∑ x ∈ A i, ∑ _y ∈ A (i - 1), g x = (w (i - 1) : ZMod (p ^ 2)) * U i := by
        simp only [sum_const, nsmul_eq_mul, ← mul_sum, w, U]
      have h2 : ∑ _x ∈ A i, ∑ y ∈ A (i - 1), g y = (w i : ZMod (p ^ 2)) * U (i - 1) := by
        simp only [sum_const, nsmul_eq_mul, w, U]
      rw [h1, h2]
    simp_rw [hstep, sum_sub_distrib]
    have hshift :
        ∑ i : ZMod p, (w i : ZMod (p ^ 2)) * U (i - 1) =
          ∑ i : ZMod p, (w (i + 1) : ZMod (p ^ 2)) * U i := by
      rw [← Fintype.sum_equiv (Equiv.addRight (1 : ZMod p)) _ _ (fun _ => rfl)]
      refine sum_congr rfl fun i _ => ?_
      change (w (i + 1) : ZMod (p ^ 2)) * U ((i + 1) - 1) = _
      rw [add_sub_cancel_right]
    rw [hshift, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => by ring
  have hU_mul_p : ∀ i : ZMod p,
      (p : ZMod (p ^ 2)) * U i = (p : ZMod (p ^ 2)) * ((i.val : ZMod (p ^ 2)) * (w i : ZMod (p ^ 2))) := by
    intro i
    dsimp [U, w]
    rw [mul_sum]
    have hterm : ∀ x ∈ A i, (p : ZMod (p ^ 2)) * g x = (p : ZMod (p ^ 2)) * (i.val : ZMod (p ^ 2)) := by
      intro x hx
      have hfx : f x = i := (mem_filter.mp hx).2
      have hcomp : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) (g x) = i := by
        have hc := ZMod.castHom_comp (dvd_pow_self p (by decide : 2 ≠ 0)) d2
        have h1 := congrArg (fun φ => φ x) hc
        change ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) (g x) = f x at h1
        exact h1.trans hfx
      have hzero : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
          (g x - (i.val : ZMod (p ^ 2))) = 0 := by
        rw [map_sub, hcomp, map_natCast, ZMod.natCast_zmod_val, sub_self]
      have hmul0 := mul_p_eq_zero_of_castHom_zero hp hzero
      rw [mul_sub, sub_eq_zero] at hmul0
      exact hmul0
    rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
    ring
  have hw_diff : ∀ i : ZMod p,
      ∃ q : ZMod (p ^ 2),
        (w (i - 1) : ZMod (p ^ 2)) - (w (i + 1) : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) * q := by
    intro i
    refine ⟨((w (i - 1) / p : ℕ) : ZMod (p ^ 2)) - ((w (i + 1) / p : ℕ) : ZMod (p ^ 2)), ?_⟩
    have h1 : w (i - 1) = p * (w (i - 1) / p) + w (i - 1) % p := (Nat.div_add_mod _ _).symm
    have h2 : w (i + 1) = p * (w (i + 1) / p) + w (i + 1) % p := (Nat.div_add_mod _ _).symm
    have hm : w (i - 1) % p = w (i + 1) % p := hmod (i - 1) (i + 1)
    have h1c : (w (i - 1) : ZMod (p ^ 2)) =
        (p : ZMod (p ^ 2)) * ((w (i - 1) / p : ℕ) : ZMod (p ^ 2)) + ((w (i - 1) % p : ℕ) : ZMod (p ^ 2)) := by
      conv_lhs => rw [h1]
      push_cast; ring
    have h2c : (w (i + 1) : ZMod (p ^ 2)) =
        (p : ZMod (p ^ 2)) * ((w (i + 1) / p : ℕ) : ZMod (p ^ 2)) + ((w (i + 1) % p : ℕ) : ZMod (p ^ 2)) := by
      conv_lhs => rw [h2]
      push_cast; ring
    rw [h1c, h2c, hm]
    ring
  have hreplace :
      ∑ i : ZMod p, U i * ((w (i - 1) : ZMod (p ^ 2)) - (w (i + 1) : ZMod (p ^ 2))) =
        ∑ i : ZMod p, ((i.val : ZMod (p ^ 2)) * (w i : ZMod (p ^ 2))) *
          ((w (i - 1) : ZMod (p ^ 2)) - (w (i + 1) : ZMod (p ^ 2))) := by
    refine sum_congr rfl fun i _ => ?_
    obtain ⟨q, hq⟩ := hw_diff i
    rw [hq, ← mul_assoc, mul_comm (U i), hU_mul_p i]
    ring
  have htel :
      ∑ i : ZMod p, ((i.val : ZMod (p ^ 2)) * (w i : ZMod (p ^ 2))) *
          ((w (i - 1) : ZMod (p ^ 2)) - (w (i + 1) : ZMod (p ^ 2))) =
        (P.card : ZMod (p ^ 2)) -
          (p : ZMod (p ^ 2)) * (w 0 : ZMod (p ^ 2)) * (w (-1) : ZMod (p ^ 2)) := by
    have hsplit :
        ∑ i : ZMod p, ((i.val : ZMod (p ^ 2)) * (w i : ZMod (p ^ 2))) *
            ((w (i - 1) : ZMod (p ^ 2)) - (w (i + 1) : ZMod (p ^ 2))) =
          (∑ i : ZMod p, (i.val : ZMod (p ^ 2)) * (w i : ZMod (p ^ 2)) * (w (i - 1) : ZMod (p ^ 2))) -
          (∑ i : ZMod p, (i.val : ZMod (p ^ 2)) * (w i : ZMod (p ^ 2)) * (w (i + 1) : ZMod (p ^ 2))) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun i _ => by ring
    have hshift2 :
        ∑ i : ZMod p, (i.val : ZMod (p ^ 2)) * (w i : ZMod (p ^ 2)) * (w (i + 1) : ZMod (p ^ 2)) =
          ∑ i : ZMod p, ((i - 1).val : ZMod (p ^ 2)) * (w (i - 1) : ZMod (p ^ 2)) * (w i : ZMod (p ^ 2)) := by
      rw [← Fintype.sum_equiv (Equiv.subRight (1 : ZMod p)) _ _ (fun _ => rfl)]
      refine sum_congr rfl fun i _ => ?_
      change ((i - 1).val : ZMod (p ^ 2)) * (w (i - 1) : ZMod (p ^ 2)) * (w ((i - 1) + 1) : ZMod (p ^ 2)) = _
      rw [sub_add_cancel]
    rw [hsplit, hshift2, ← sum_sub_distrib]
    have hcomb : ∀ i : ZMod p,
        (i.val : ZMod (p ^ 2)) * (w i : ZMod (p ^ 2)) * (w (i - 1) : ZMod (p ^ 2)) -
          ((i - 1).val : ZMod (p ^ 2)) * (w (i - 1) : ZMod (p ^ 2)) * (w i : ZMod (p ^ 2)) =
        (w i : ZMod (p ^ 2)) * (w (i - 1) : ZMod (p ^ 2)) -
          if i = 0 then (p : ZMod (p ^ 2)) * (w i : ZMod (p ^ 2)) * (w (i - 1) : ZMod (p ^ 2)) else 0 := by
      intro i
      have hfactor :
          (i.val : ZMod (p ^ 2)) * (w i : ZMod (p ^ 2)) * (w (i - 1) : ZMod (p ^ 2)) -
            ((i - 1).val : ZMod (p ^ 2)) * (w (i - 1) : ZMod (p ^ 2)) * (w i : ZMod (p ^ 2)) =
          ((i.val : ZMod (p ^ 2)) - ((i - 1).val : ZMod (p ^ 2))) *
            ((w i : ZMod (p ^ 2)) * (w (i - 1) : ZMod (p ^ 2))) := by ring
      rw [hfactor, val_sub_pred_val hp i]
      split_ifs <;> ring
    simp_rw [hcomb, sum_sub_distrib, sum_ite_eq']
    simp [hPcard, Nat.cast_sum, Nat.cast_mul]
  rw [hsumP, hreplace, htel] at hmom
  have hzero : (p : ZMod (p ^ 2)) * (w 0 : ZMod (p ^ 2)) * (w (-1) : ZMod (p ^ 2)) = 0 := by
    linear_combination -hmom
  have hprod0 : ((p * (w 0 * w (-1)) : ℕ) : ZMod (p ^ 2)) = 0 := by
    push_cast
    linear_combination hzero
  have hdvd2 : p ^ 2 ∣ p * (w 0 * w (-1)) := (ZMod.natCast_eq_zero_iff _ _).mp hprod0
  have hdvd1 : p ∣ w 0 * w (-1) := by
    rw [sq] at hdvd2
    exact (mul_dvd_mul_iff_left hp.ne_zero).mp hdvd2
  have h0_or_m1 : p ∣ w 0 ∨ p ∣ w (-1) := hp.dvd_mul.mp hdvd1
  intro i
  rcases h0_or_m1 with h0 | hm1
  · exact Nat.dvd_of_mod_eq_zero ((hmod i 0).trans (Nat.mod_eq_zero_of_dvd h0))
  · exact Nat.dvd_of_mod_eq_zero ((hmod i (-1)).trans (Nat.mod_eq_zero_of_dvd hm1))

end MomentDiv

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1.H3 := MomentDiv.moment_dvd_card
