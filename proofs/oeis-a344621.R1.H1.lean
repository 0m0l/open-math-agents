import OMAReductions.R_oeis_a344621_R1
import Mathlib

/-!
# Three simultaneous quadratic nonresidues

Li and Wang give exact counts (doi:10.1142/S1793042126500247).
Here a second moment over all shifts, restricted to the orbit of
one shift, gives a short elementary positivity bound. This proves
only the unrestricted assertion. The short interval is separate.
-/

namespace PythChars

open Finset

variable {p : ℕ} [Fact p.Prime]

open Polynomial in
theorem few (d : ℕ) (hd : 0 < d) (c : ZMod p) :
    ((univ : Finset (ZMod p)).filter (fun x => x ^ d = c)).card ≤ d := by
  let f : (ZMod p)[X] := X ^ d - C c
  have hf : f ≠ 0 := X_pow_sub_C_ne_zero hd c
  have hdeg : f.natDegree = d := natDegree_X_pow_sub_C
  refine le_trans (card_le_card ?_) (le_trans f.roots.toFinset_card_le
    ((card_roots' f).trans hdeg.le))
  intro x hx
  rw [Multiset.mem_toFinset, mem_roots hf]
  simp [IsRoot, f, (mem_filter.mp hx).2]

private theorem correlation (hp : 3120 < p) (a b : ZMod p) :
    ∑ u, quadraticChar (ZMod p) (a-u) * quadraticChar (ZMod p) (b-u) =
      (if b = a then (p : ℤ) else 0) - 1 := by
  by_cases hab : b = a
  · subst b
    have h (u : ZMod p) :
        quadraticChar (ZMod p) (a-u) * quadraticChar (ZMod p) (a-u) =
          1 - if u = a then 1 else 0 := by
      by_cases hu : u = a
      · simp [hu]
      · rw [← sq, quadraticChar_sq_one (sub_ne_zero.mpr (Ne.symm hu)), if_neg hu, sub_zero]
    simp_rw [h]
    simp [sum_sub_distrib, ZMod.card]
  have hne := sub_ne_zero.mpr (Ne.symm hab)
  let invE : ZMod p ≃ ZMod p := ⟨Inv.inv, Inv.inv, inv_inv, inv_inv⟩
  let σ := ((Equiv.subLeft b).trans invE).trans
    ((Equiv.mulLeft₀ (a-b) hne).trans (Equiv.addLeft 1))
  have hs (u : ZMod p) : σ u = 1 + (a-b) * (b-u)⁻¹ := rfl
  have h (u : ZMod p) :
      quadraticChar (ZMod p) (a-u) * quadraticChar (ZMod p) (b-u) =
        quadraticChar (ZMod p) (σ u) - if u = b then 1 else 0 := by
    by_cases hu : u = b
    · simp [hu, hs]
    have hn := sub_ne_zero.mpr (Ne.symm hu)
    have heq : (a-u)*(b-u) = σ u * (b-u)^2 := by
      rw [hs, sq, add_mul, one_mul, mul_assoc (a-b), inv_mul_cancel_left₀ hn]
      ring
    rw [if_neg hu, sub_zero, ← map_mul, heq, map_mul, quadraticChar_sq_one' hn, mul_one]
  simp_rw [h]
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  rw [sum_sub_distrib, σ.sum_comp, quadraticChar_sum_zero hchar, if_neg hab]
  simp

private def twist (e d : ℕ) (u : ZMod p) : ℤ :=
  ∑ x, quadraticChar (ZMod p) x ^ e * quadraticChar (ZMod p) (x ^ d - u)

private theorem twist_total (hp : 3120 < p) (e d : ℕ) (hd : 0 < d) :
    ∑ u : ZMod p, twist e d u ^ 2 ≤ d * (p : ℤ)^2 := by
  let w (x : ZMod p) := quadraticChar (ZMod p) x ^ e
  let f (x u : ZMod p) := w x * quadraticChar (ZMod p) (x ^ d - u)
  have hw (x : ZMod p) : |w x| ≤ 1 := by
    unfold w
    rw [abs_pow]
    apply pow_le_one₀ (abs_nonneg _)
    by_cases h : x = 0
    · simp [h]
    rcases quadraticChar_dichotomy h with h | h <;> simp [h]
  have hpairs (x y : ZMod p) :
      (∑ u, f x u * f y u) + w x * w y ≤ if y ^ d = x ^ d then (p : ℤ) else 0 := by
    have hh (u) : f x u * f y u = w x * w y *
        (quadraticChar (ZMod p) (x^d-u) * quadraticChar (ZMod p) (y^d-u)) := by
      unfold f
      ring
    simp_rw [hh]
    rw [← mul_sum, correlation hp, mul_sub, mul_one, sub_add_cancel]
    split
    · have hxy : w x * w y ≤ 1 := calc
        _ ≤ |w x * w y| := le_abs_self _
        _ = |w x| * |w y| := abs_mul _ _
        _ ≤ 1 * 1 := mul_le_mul (hw x) (hw y) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul _
      exact mul_le_of_le_one_left (by positivity) hxy
    · rw [mul_zero]
  have hu (u : ZMod p) : twist e d u ^ 2 = ∑ x, ∑ y, f x u * f y u :=
    (sq _).trans (sum_mul_sum univ univ (fun x => f x u) (fun y => f y u))
  have hk : (∑ u : ZMod p, twist e d u ^ 2) + (∑ x, w x)^2 ≤ d * (p : ℤ)^2 := by
    simp_rw [hu]
    rw [sum_comm, sq, sum_mul_sum, ← sum_add_distrib]
    calc
      _ ≤ ∑ _x : ZMod p, (d : ℤ) * p := by
        apply sum_le_sum
        intro x _
        rw [sum_comm, ← sum_add_distrib]
        refine (sum_le_sum (fun y _ => hpairs x y)).trans ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast few d hd (x^d)) (by positivity)
      _ = _ := by simp [ZMod.card]; ring
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans hk

private theorem twist_rescale (e d : ℕ) (x c : ZMod p) (hx : x ≠ 0) :
    twist e d (x^d * c) ^ 2 = twist e d c ^ 2 := by
  have hh : twist e d (x^d * c) = quadraticChar (ZMod p) x ^ e *
      quadraticChar (ZMod p) (x ^ d) * twist e d c := by
    unfold twist
    rw [mul_sum]
    symm
    refine Fintype.sum_equiv (Equiv.mulLeft₀ x hx) _ _ ?_
    intro z
    change _ = quadraticChar (ZMod p) (x*z) ^ e *
      quadraticChar (ZMod p) ((x*z)^d-x^d*c)
    rw [map_mul, mul_pow, mul_pow x, ← mul_sub, map_mul]
    ring
  rw [hh, mul_pow, mul_pow, quadraticChar_sq_one (pow_ne_zero d hx), ← pow_mul,
    Nat.mul_comm e, pow_mul, quadraticChar_sq_one hx, one_pow, one_mul, one_mul]

private theorem twist_orbit (e d : ℕ) (hd : 0 < d) (c : ZMod p) (hc : c ≠ 0) :
    ((p : ℤ)-1) * twist e d c ^ 2 ≤ d * ∑ u : ZMod p, twist e d u ^ 2 := by
  calc
    _ = ∑ x : ZMod p, (twist e d c ^ 2 -
          if x = 0 then twist e d c ^ 2 else 0) := by
      simp [sum_sub_distrib, ZMod.card, sub_mul]
    _ ≤ ∑ x : ZMod p, twist e d (x ^ d * c) ^ 2 := by
      apply sum_le_sum
      intro x _
      by_cases hx : x = 0
      · rw [if_pos hx, sub_self]
        exact sq_nonneg _
      rw [if_neg hx, sub_zero, twist_rescale e d x c hx]
    _ ≤ _ := by
      rw [← sum_fiberwise univ (fun x : ZMod p => x^d * c), mul_sum]
      apply sum_le_sum
      intro u _
      calc
        _ = ∑ _x ∈ univ.filter (fun x : ZMod p => x ^ d * c = u), twist e d u ^ 2 := by
          refine sum_congr rfl fun x hx => ?_
          rw [(mem_filter.mp hx).2]
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          have hh : (univ.filter (fun x : ZMod p => x ^ d * c = u)).card ≤ d := by
            refine le_trans (card_le_card ?_) (few d hd (u / c))
            intro x hx
            exact mem_filter.mpr ⟨mem_univ _, (eq_div_iff hc).mpr (mem_filter.mp hx).2⟩
          exact_mod_cast hh

/-- Bounding the second moment over all shifts, then restricting to
the orbit of one nonzero shift under d-th powers. -/
theorem moment (hp : 3120 < p) (e d : ℕ) (hd : 0 < d) (hd' : d ≤ 4)
    (c : ZMod p) (hc : c ≠ 0) :
    12 * |∑ s : ZMod p, quadraticChar (ZMod p) s ^ e *
      quadraticChar (ZMod p) (s ^ d - c)| ≤ (p : ℤ) := by
  have h := (twist_orbit e d hd c hc).trans
    (mul_le_mul_of_nonneg_left (twist_total hp e d hd) (Int.natCast_nonneg d))
  have hd2 : (d : ℤ) ^ 2 ≤ 16 := by
    have := Int.natCast_nonneg d
    have hd4 : (d : ℤ) ≤ 4 := by exact_mod_cast hd'
    nlinarith
  have hb : (12 * |twist e d c|)^2 ≤ (p : ℤ)^2 := by
    rw [mul_pow, sq_abs]
    have h₁ := mul_le_mul_of_nonneg_right hd2 (sq_nonneg (p : ℤ))
    have h₂ := mul_le_mul_of_nonneg_right (show 2304 ≤ (p : ℤ)-1 by omega)
      (sq_nonneg (twist e d c))
    linarith only [h, h₁, h₂]
  exact le_of_sq_le_sq hb (Int.natCast_nonneg p)

end PythChars


namespace PythChars
variable {p : ℕ} [Fact p.Prime]

private def score (s : ZMod p) : ℤ :=
  (1 - quadraticChar (ZMod p) (2*s)) *
  (1 - quadraticChar (ZMod p) (s^2-1)) *
  (1 - quadraticChar (ZMod p) (s^2+1))

private theorem rangeC (s : ZMod p) :
    0 ≤ 1 - quadraticChar (ZMod p) s ∧ 1 - quadraticChar (ZMod p) s ≤ 2 := by
  by_cases h : s = 0
  · rw [h, quadraticChar_zero]
    omega
  have := quadraticChar_dichotomy h
  omega

private theorem score_upper (hp : 3120 < p) (s : ZMod p)
    (bad : ¬ (¬IsSquare (2*s) ∧ ¬IsSquare (s^2-1) ∧ ¬IsSquare (s^2+1))) :
    score s ≤ 8 * ((if s^1 = 0 then 1 else 0) +
      (if s^2 = 1 then 1 else 0) + (if s^2 = -1 then 1 else 0)) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    have h : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
    exact Ring.two_ne_zero h
  have low : score s ≤ 8 := by
    unfold score
    have := rangeC (2*s)
    have h := rangeC (s^2-1)
    have g := rangeC (s^2+1)
    have h4 := mul_le_mul this.2 h.2 h.1 (by decide)
    exact (mul_le_mul h4 g.2 g.1 (by decide)).trans (by decide)
  by_cases h : s = 0 ∨ s^2 = 1 ∨ s^2 = -1
  · rw [pow_one]
    split_ifs <;> first | omega | tauto
  push Not at h
  have hA := quadraticChar_one_iff_isSquare (mul_ne_zero h2 h.1)
  have hB := quadraticChar_one_iff_isSquare (sub_ne_zero.mpr h.2.1)
  have hC := quadraticChar_one_iff_isSquare (sub_ne_zero.mpr h.2.2)
  rw [sub_neg_eq_add] at hC
  simp only [pow_one, if_neg h.1, if_neg h.2.1, if_neg h.2.2, score]
  by_cases ha : IsSquare (2*s)
  · simp [hA.mpr ha]
  by_cases hb : IsSquare (s^2-1)
  · simp [hB.mpr hb]
  have hc : IsSquare (s^2+1) := by by_contra hn; exact bad ⟨ha,hb,hn⟩
  simp [hC.mpr hc]

private theorem total_upper (hp : 3120 < p)
    (bad : ¬ ∃ s : ZMod p, ¬IsSquare (2*s) ∧ ¬IsSquare (s^2-1) ∧ ¬IsSquare (s^2+1)) :
    ∑ s : ZMod p, score s ≤ 40 := by
  have hh := Finset.sum_le_sum (s := Finset.univ)
    (fun s _ => score_upper hp s (fun h => bad ⟨s,h⟩))
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_one] at hh
  have h1 := few 1 (by decide) (0 : ZMod p)
  have h2 := few 2 (by decide) (1 : ZMod p)
  have h3 := few 2 (by decide) (-1 : ZMod p)
  omega

private def sigma (e d : ℕ) (c : ZMod p) : ℤ :=
  ∑ s : ZMod p, quadraticChar (ZMod p) s ^ e * quadraticChar (ZMod p) (s ^ d - c)

private theorem score_sum (hp : 3120 < p) :
    ∑ s : ZMod p, score s =
    (p : ℤ) - sigma 0 2 (1:ZMod p) - sigma 0 2 (-1:ZMod p) + sigma 0 4 (1:ZMod p)
    + quadraticChar (ZMod p) 2 *
      (sigma 1 2 (1:ZMod p) + sigma 1 2 (-1:ZMod p) - sigma 1 4 (1:ZMod p)) := by
  let χ := quadraticChar (ZMod p)
  have he (s : ZMod p) : score s =
      1 - χ (s^2-1) - χ (s^2- -1) + χ (s^4-1) +
        χ 2 * (χ s * χ (s^2-1) + χ s * χ (s^2- -1) - χ s * χ (s^4-1) - χ s) := by
    change (1 - χ (2*s)) * (1 - χ (s^2-1)) * (1 - χ (s^2+1)) = _
    rw [show s^4-1 = (s^2-1)*(s^2+1) by ring, map_mul, map_mul, sub_neg_eq_add]
    ring
  have hz : ∑ s, χ s = 0 := quadraticChar_sum_zero (by rw [ZMod.ringChar_zmod_n]; omega)
  simp_rw [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hz, sub_zero, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    ZMod.card, mul_one, sigma, pow_zero, pow_one, one_mul]
  rfl

theorem existence (hp : 3120 < p) :
    ∃ s : ZMod p, ¬IsSquare (2*s) ∧ ¬IsSquare (s^2-1) ∧ ¬IsSquare (s^2+1) := by
  by_contra hb
  have hh := total_upper hp hb
  rw [score_sum hp] at hh
  have b (e d : ℕ) (hd : 0 < d) (hd' : d ≤ 4) (c : ZMod p) (hc : c ≠ 0) :
       -(p : ℤ) ≤ 12 * sigma e d c ∧ 12 * sigma e d c ≤ (p : ℤ) := by
    apply abs_le.mp
    rw [abs_mul, abs_of_nonneg (by decide : (0:ℤ) ≤ 12)]
    exact moment hp e d hd hd' c hc
  have h₁ := b 0 2 (by decide) (by decide) 1 one_ne_zero
  have h₂ := b 0 2 (by decide) (by decide) (-1) (neg_ne_zero.mpr one_ne_zero)
  have h₃ := b 0 4 (by decide) (by decide) 1 one_ne_zero
  have h₄ := b 1 2 (by decide) (by decide) 1 one_ne_zero
  have h₅ := b 1 2 (by decide) (by decide) (-1) (neg_ne_zero.mpr one_ne_zero)
  have h₆ := b 1 4 (by decide) (by decide) 1 one_ne_zero
  have h : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  rcases quadraticChar_dichotomy (Ring.two_ne_zero h) with e | e <;> rw [e] at hh <;> omega

end PythChars

theorem OMA.solution : OMA.R_oeis_a344621_R1.H1 := by
  intro p h hp
  let : Fact p.Prime := ⟨h⟩
  exact PythChars.existence hp
