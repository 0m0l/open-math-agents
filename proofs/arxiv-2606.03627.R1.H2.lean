import OMAReductions.R_arxiv_2606_03627_R1
import Mathlib

-- Step arxiv-2606.03627.R1.H2: the global L2 extension estimate with exponent 1/2 + e.
-- Proof: Plancherel on F_p^4 (orthogonality of the standard additive character, via
-- AddChar.sum_mulShift) gives sum over x of |extension j f x|^2 = p^4 * (sum |f|^2) / |S_j|^2.
-- Multiplying both coordinate pairs by a + b i with a^2 + b^2 = k / j maps S_j injectively into
-- S_k, so all spheres of nonzero radius have the same size; with |S_0| <= 2 p^3 and the
-- partition of F_p^4 by the value of the form this gives |S_j| >= p^3 / 2, and the estimate
-- follows once p^(2 e) >= 2.

namespace OMA.P_Arxiv260603627R1H2

open OMA.S_arxiv_2606_03627

lemma char_eq {p : ℕ} [NeZero p] (t : ZMod p) : character t = ZMod.stdAddChar t := by
  unfold character
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]

lemma sum_char_dot {p : ℕ} [NeZero p] [Fact p.Prime] (y y' : VectorSpace p) :
    ∑ x : VectorSpace p, ZMod.stdAddChar (∑ i, x i * (y i - y' i)) =
      if y = y' then (p : ℂ) ^ 4 else 0 := by
  have h1 : ∀ x : VectorSpace p, ZMod.stdAddChar (∑ i, x i * (y i - y' i)) =
      ∏ i, ZMod.stdAddChar (x i * (y i - y' i)) := by
    intro x
    simp only [Fin.sum_univ_four, Fin.prod_univ_four, AddChar.map_add_eq_mul]
  simp_rw [h1]
  rw [show (∑ x : VectorSpace p, ∏ i, ZMod.stdAddChar (x i * (y i - y' i))) =
      ∏ i, ∑ t : ZMod p, ZMod.stdAddChar (t * (y i - y' i)) from
      (Fintype.prod_sum (fun i (t : ZMod p) => ZMod.stdAddChar (t * (y i - y' i)))).symm]
  simp_rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), ZMod.card]
  split_ifs with hw
  · subst hw
    simp
  · obtain ⟨i, hi⟩ : ∃ i, y i - y' i ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not, sub_eq_zero] at h
      exact hw (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma plancherel {p : ℕ} [NeZero p] [Fact p.Prime] (S : Finset (VectorSpace p))
    (f : VectorSpace p → ℂ) :
    ∑ x : VectorSpace p, ‖∑ y ∈ S, f y * character (∑ i, x i * y i)‖ ^ 2 =
      (p : ℝ) ^ 4 * ∑ y ∈ S, ‖f y‖ ^ 2 := by
  simp only [Complex.sq_norm]
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.mul_conj]
  calc ∑ x : VectorSpace p, (∑ y ∈ S, f y * character (∑ i, x i * y i)) *
        (starRingEnd ℂ) (∑ y ∈ S, f y * character (∑ i, x i * y i))
      = ∑ x : VectorSpace p, ∑ y ∈ S, ∑ y' ∈ S, f y * (starRingEnd ℂ) (f y') *
          ZMod.stdAddChar (∑ i, x i * (y i - y' i)) := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [map_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun y' _ => ?_))
        rw [map_mul, char_eq, char_eq, ← AddChar.map_neg_eq_conj]
        have : ∑ i, x i * (y i - y' i) = (∑ i, x i * y i) + -(∑ i, x i * y' i) := by
          simp only [mul_sub, Finset.sum_sub_distrib]
          ring
        rw [this, AddChar.map_add_eq_mul]
        ring
    _ = ∑ y ∈ S, ∑ y' ∈ S, f y * (starRingEnd ℂ) (f y') *
          ∑ x : VectorSpace p, ZMod.stdAddChar (∑ i, x i * (y i - y' i)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun y' _ => ?_)
        rw [Finset.mul_sum]
    _ = ∑ y ∈ S, f y * (starRingEnd ℂ) (f y) * (p : ℂ) ^ 4 := by
        refine Finset.sum_congr rfl (fun y hy => ?_)
        simp_rw [sum_char_dot]
        simp [mul_ite, hy]
    _ = (p : ℂ) ^ 4 * ∑ y ∈ S, f y * (starRingEnd ℂ) (f y) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        ring

lemma card_sq_eq_le_two {p : ℕ} [Fact p.Prime] (c : ZMod p) :
    (Finset.univ.filter (fun z : ZMod p => z ^ 2 = c)).card ≤ 2 := by
  by_cases h : ∃ z0 : ZMod p, z0 ^ 2 = c
  · obtain ⟨z0, hz0⟩ := h
    calc (Finset.univ.filter (fun z : ZMod p => z ^ 2 = c)).card
        ≤ ({z0, -z0} : Finset (ZMod p)).card := by
          apply Finset.card_le_card
          intro z hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
          have : z ^ 2 = z0 ^ 2 := by rw [hz, hz0]
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with h1 | h1 <;> simp [h1]
      _ ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  · simp only [not_exists] at h
    have : (Finset.univ.filter (fun z : ZMod p => z ^ 2 = c)) = ∅ := by
      ext z
      simp [h z]
    rw [this]
    simp

lemma card_sphere_le {p : ℕ} [NeZero p] [Fact p.Prime] (j : ZMod p) :
    ((sphere j).card : ℝ) ≤ 2 * (p : ℝ) ^ 3 := by
  have h := Finset.card_le_mul_card_image (sphere j) 2
    (f := fun y : VectorSpace p => (y 0, y 1, y 2)) ?_
  · have h2 : ((sphere j).image (fun y : VectorSpace p => (y 0, y 1, y 2))).card ≤ p ^ 3 := by
      calc _ ≤ (Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).card := Finset.card_le_univ _
        _ = p ^ 3 := by simp [Finset.card_univ, ZMod.card]; ring
    have : (sphere j).card ≤ 2 * p ^ 3 := h.trans (Nat.mul_le_mul_left 2 h2)
    exact_mod_cast this
  · intro w _
    calc ((sphere j).filter (fun y : VectorSpace p => (y 0, y 1, y 2) = w)).card
        ≤ (Finset.univ.filter
            (fun z : ZMod p => z ^ 2 = j - (w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2))).card := by
          apply Finset.card_le_card_of_injOn (fun y => y 3)
          · intro y hy
            simp only [Finset.coe_filter, sphere, Finset.mem_filter, Finset.mem_univ, true_and,
              Set.mem_setOf_eq] at hy ⊢
            obtain ⟨hy1, hy2⟩ := hy
            rw [Fin.sum_univ_four] at hy1
            rw [← hy2]
            linear_combination hy1
          · intro y hy y' hy' h
            simp only [Finset.coe_filter, sphere, Finset.mem_filter, Finset.mem_univ, true_and,
              Set.mem_setOf_eq] at hy hy'
            have e := hy.2.trans hy'.2.symm
            simp only [Prod.mk.injEq] at e
            funext i
            fin_cases i
            · exact e.1
            · exact e.2.1
            · exact e.2.2
            · exact h
      _ ≤ 2 := card_sq_eq_le_two _

/-- Multiplying both coordinate pairs by `a + b i` with `a ^ 2 + b ^ 2 = k / j` maps the sphere
of radius `j` injectively into the sphere of radius `k`. -/
lemma card_sphere_mono {p : ℕ} [NeZero p] [Fact p.Prime] (j k : ZMod p) (hj : j ≠ 0)
    (hk : k ≠ 0) : (sphere j).card ≤ (sphere k).card := by
  obtain ⟨a, b, hab⟩ := ZMod.sq_add_sq p (k / j)
  have hc : a ^ 2 + b ^ 2 ≠ 0 := by rw [hab]; exact div_ne_zero hk hj
  apply Finset.card_le_card_of_injOn
    (fun y : VectorSpace p => ![a * y 0 - b * y 1, b * y 0 + a * y 1,
      a * y 2 - b * y 3, b * y 2 + a * y 3])
  · intro y hy
    simp only [Finset.coe_filter, sphere, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_setOf_eq, Finset.mem_coe] at hy ⊢
    rw [Fin.sum_univ_four] at hy ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    have hjk : k = (a ^ 2 + b ^ 2) * j := by rw [hab]; field_simp
    rw [hjk, ← hy]
    ring
  · intro y _ y' _ h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2 h3
    have e0 : y 0 = y' 0 := mul_left_cancel₀ hc (by linear_combination a * h0 + b * h1)
    have e1 : y 1 = y' 1 := mul_left_cancel₀ hc (by linear_combination -b * h0 + a * h1)
    have e2 : y 2 = y' 2 := mul_left_cancel₀ hc (by linear_combination a * h2 + b * h3)
    have e3 : y 3 = y' 3 := mul_left_cancel₀ hc (by linear_combination -b * h2 + a * h3)
    funext i
    fin_cases i
    · exact e0
    · exact e1
    · exact e2
    · exact e3

lemma card_sphere_ge {p : ℕ} [NeZero p] [Fact p.Prime] (hp3 : 3 ≤ p) (j : ZMod p)
    (hj : j ≠ 0) : (p : ℝ) ^ 3 / 2 ≤ ((sphere j).card : ℝ) := by
  have hpart : (Finset.univ : Finset (VectorSpace p)).card =
      ∑ k : ZMod p, (sphere k).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun y : VectorSpace p => ∑ i, y i ^ 2)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    rfl
  have hcard : (Finset.univ : Finset (VectorSpace p)).card = p ^ 4 := by
    simp [Finset.card_univ, ZMod.card]
  rw [hcard, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))] at hpart
  have hle : ∑ k ∈ Finset.univ.erase (0 : ZMod p), (sphere k).card ≤
      ∑ k ∈ Finset.univ.erase (0 : ZMod p), (sphere j).card :=
    Finset.sum_le_sum (fun k hk => card_sphere_mono k j (Finset.ne_of_mem_erase hk) hj)
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    ZMod.card, smul_eq_mul] at hle
  have h0 := card_sphere_le (p := p) (0 : ZMod p)
  have hP : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hpart' : ((p : ℝ) ^ 4) ≤ ((sphere (0 : ZMod p)).card : ℝ) +
      ((p : ℝ) - 1) * ((sphere j).card : ℝ) := by
    have h1 : p ^ 4 ≤ (sphere (0 : ZMod p)).card + (p - 1) * (sphere j).card := by omega
    have h2 : ((p ^ 4 : ℕ) : ℝ) ≤ (((sphere (0 : ZMod p)).card + (p - 1) * (sphere j).card : ℕ) : ℝ) := by
      exact_mod_cast h1
    push_cast [Nat.cast_sub (by omega : 1 ≤ p)] at h2
    linarith
  nlinarith

theorem h2 : OMA.R_arxiv_2606_03627_R1.H2 := by
  intro e he
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : ℕ, ∀ p : ℕ, p₀ ≤ p → (2 : ℝ) ≤ (p : ℝ) ^ (2 * e) := by
    have h := (tendsto_rpow_atTop (by linarith : 0 < 2 * e)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h.eventually_ge_atTop 2)
    exact ⟨N, fun p hp => hN p hp⟩
  refine ⟨p₀, fun p hp => ?_⟩
  have := Fact.mk hp
  intro hgt hge j hj f
  have hP3 : (3 : ℝ) ≤ p := by exact_mod_cast hgt
  have hP0 : (0 : ℝ) < p := by linarith
  have h2e : (2 : ℝ) ≤ (p : ℝ) ^ (2 * e) := hp₀ p hge
  have hs := card_sphere_ge (p := p) (by omega) j hj
  set s : ℝ := ((sphere j).card : ℝ) with hsdef
  set Q : ℝ := ∑ y ∈ sphere j, ‖f y‖ ^ 2 with hQ
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg (fun y _ => sq_nonneg _)
  have hs0 : 0 < s := by
    have : (0 : ℝ) < (p : ℝ) ^ 3 / 2 := by positivity
    linarith
  have hext : ∑ x : VectorSpace p, ‖extension j f x‖ ^ 2 = (p : ℝ) ^ 4 * Q / s ^ 2 := by
    unfold extension
    simp only [norm_div, Complex.norm_natCast, div_pow]
    rw [← Finset.sum_div, plancherel]
  rw [hext]
  set B : ℝ := (p : ℝ) ^ (1 / 2 + e) with hB
  have hB0 : 0 ≤ B := by positivity
  have hBB : B ^ 2 = (p : ℝ) * (p : ℝ) ^ (2 * e) := by
    rw [hB, sq, ← Real.rpow_add hP0, show 1 / 2 + e + (1 / 2 + e) = 1 + 2 * e by ring,
      Real.rpow_add hP0, Real.rpow_one]
  rw [show B * Real.sqrt (Q / s) = Real.sqrt (B ^ 2 * (Q / s)) by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hB0]]
  apply Real.sqrt_le_sqrt
  rw [hBB, div_le_iff₀ (by positivity)]
  have hkey : (p : ℝ) ^ 4 ≤ (p : ℝ) * (p : ℝ) ^ (2 * e) * s := by
    have : (p : ℝ) ^ 3 ≤ (p : ℝ) ^ (2 * e) * s := by nlinarith
    nlinarith
  have : (p : ℝ) * (p : ℝ) ^ (2 * e) * (Q / s) * s ^ 2 = (p : ℝ) * (p : ℝ) ^ (2 * e) * s * Q := by
    field_simp
  rw [this]
  nlinarith

end OMA.P_Arxiv260603627R1H2

theorem OMA.solution : OMA.R_arxiv_2606_03627_R1.H2 :=
  OMA.P_Arxiv260603627R1H2.h2
