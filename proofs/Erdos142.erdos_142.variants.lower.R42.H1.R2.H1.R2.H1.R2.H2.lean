import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H1_R2_H1_R2_H1_R2
import Mathlib

/-! Chebyshev bounds and finite averaging give a prime-rich translate of a dyadic set. -/

-- Credit: @simondev-yt-bot


open Filter

private theorem dyadic_log_bounds (j N : ℕ) (hN : N = 2 ^ j) :
    Real.log (N : ℝ) = (j : ℝ) * Real.log 2 ∧
    Real.log (4 * (N : ℝ)) = ((j : ℝ) + 2) * Real.log 2 ∧
    Real.log (4 * (N : ℝ) + 1) ≤ ((j : ℝ) + 3) * Real.log 2 := by
  have hcast : (N : ℝ) = (2 : ℝ) ^ j := by rw [hN, Nat.cast_pow]; norm_num
  have hp : 1 ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  refine ⟨by rw [hcast, Real.log_pow], ?_, ?_⟩
  · rw [hcast, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add, Real.log_pow]
    push_cast
    ring
  · calc
      Real.log (4 * (N : ℝ) + 1) ≤ Real.log ((2 : ℝ) ^ (j + 3)) := by
        apply Real.log_le_log (by positivity)
        rw [hcast, pow_add]
        norm_num
        linarith
      _ = ((j : ℝ) + 3) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring

private theorem card_primes_between (N M : ℕ) (hNM : N ≤ M) :
    ((Finset.Ioc N M).filter Nat.Prime).card + Nat.primeCounting N = Nat.primeCounting M := by
  have hsub : Nat.primesLE N ⊆ Nat.primesLE M := by
    intro p hp
    obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hle.trans hNM, hprime⟩
  have heq : (Finset.Ioc N M).filter Nat.Prime = Nat.primesLE M \ Nat.primesLE N := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hprime⟩
      exact ⟨⟨hhi, hprime⟩, fun h => (not_le_of_gt hlo) h.1⟩
    · rintro ⟨⟨hhi, hprime⟩, hn⟩
      exact ⟨⟨lt_of_not_ge (fun h => hn ⟨h, hprime⟩), hhi⟩, hprime⟩
  have hcard := Finset.card_le_card hsub
  rw [heq, Finset.card_sdiff_of_subset hsub,
    ← Nat.primesLE_card_eq_primeCounting N, ← Nat.primesLE_card_eq_primeCounting M]
  omega

/-- Chebyshev bounds imply a reciprocal-logarithmic prime density in a dyadic window. -/
theorem dyadic_prime_interval :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j → ((2 ^ j : ℕ) : ℝ) ≤
      2 * (((Finset.Ioc (2 ^ j : ℕ) (4 * 2 ^ j)).filter Nat.Prime).card : ℝ) *
        ((j : ℝ) + 1) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have heps : 0 < Real.log 2 / 2 := by positivity
  have hpow : Tendsto (fun j : ℕ => (2 : ℝ) ^ j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨J, hJ⟩ := eventually_atTop.mp
    (hpow.eventually (Chebyshev.eventually_primeCounting_le heps))
  refine ⟨max J 12, fun j hj => ?_⟩
  have h12 : 12 ≤ j := (le_max_right J 12).trans hj
  have hjR : (12 : ℝ) ≤ j := by exact_mod_cast h12
  let N : ℕ := 2 ^ j
  let P := (Finset.Ioc N (4 * N)).filter Nat.Prime
  change (N : ℝ) ≤ 2 * (P.card : ℝ) * ((j : ℝ) + 1)
  obtain ⟨hlogN, hlog4N, hlog4Np⟩ := dyadic_log_bounds j N rfl
  have hij : 0 < (j : ℝ) := by linarith
  have hsmall : 2 * (j + 3) ≤ N := by
    have aux : ∀ k : ℕ, 4 ≤ k → 2 * (k + 3) ≤ 2 ^ k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => decide
      | succ k hk ih =>
        rw [pow_succ]
        omega
    exact aux j (by omega)
  have hsmallR : (2 : ℝ) * ((j : ℝ) + 3) ≤ (N : ℝ) := by exact_mod_cast hsmall
  have hcast : (N : ℝ) = (2 : ℝ) ^ j := by simp [N]
  have hu0 := hJ j ((le_max_left J 12).trans hj)
  change (Nat.primeCounting ⌊(2 : ℝ) ^ j⌋₊ : ℝ) ≤
    (Real.log 4 + Real.log 2 / 2) * (2 : ℝ) ^ j / Real.log ((2 : ℝ) ^ j) at hu0
  rw [← hcast, Nat.floor_natCast, hlogN] at hu0
  have hlog_four : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hu : (Nat.primeCounting N : ℝ) * (j : ℝ) ≤ (5 / 2 : ℝ) * (N : ℝ) := by
    have h := (le_div_iff₀ (mul_pos hij hlog)).mp hu0
    rw [hlog_four] at h
    apply (mul_le_mul_iff_left₀ hlog).mp
    calc
      (Nat.primeCounting N : ℝ) * (j : ℝ) * Real.log 2 =
          (Nat.primeCounting N : ℝ) * ((j : ℝ) * Real.log 2) := by ring
      _ ≤ (2 * Real.log 2 + Real.log 2 / 2) * (N : ℝ) := h
      _ = ((5 / 2 : ℝ) * (N : ℝ)) * Real.log 2 := by ring
  have hl0 := Chebyshev.pi_ge (4 * N)
  push_cast at hl0
  rw [hlog4N] at hl0
  have hlargeDenom : 0 < ((j : ℝ) + 2) * Real.log 2 := by positivity
  have hl1 := (div_le_iff₀ hlargeDenom).mp hl0
  have hl : (7 / 2 : ℝ) * (N : ℝ) ≤ (Nat.primeCounting (4 * N) : ℝ) * ((j : ℝ) + 2) := by
    apply (mul_le_mul_iff_left₀ hlog).mp
    calc
      ((7 / 2 : ℝ) * (N : ℝ)) * Real.log 2 ≤
          (4 * (N : ℝ) - ((j : ℝ) + 3)) * Real.log 2 :=
        mul_le_mul_of_nonneg_right (by linarith) hlog.le
      _ = 4 * (N : ℝ) * Real.log 2 - ((j : ℝ) + 3) * Real.log 2 := by ring
      _ ≤ 4 * (N : ℝ) * Real.log 2 - Real.log (4 * (N : ℝ) + 1) :=
        sub_le_sub_left hlog4Np _
      _ ≤ (Nat.primeCounting (4 * N) : ℝ) * (((j : ℝ) + 2) * Real.log 2) := hl1
      _ = (Nat.primeCounting (4 * N) : ℝ) * ((j : ℝ) + 2) * Real.log 2 := by ring
  have hl' : 3 * (N : ℝ) ≤ (Nat.primeCounting (4 * N) : ℝ) * (j : ℝ) := by
    apply (mul_le_mul_iff_left₀ (by positivity : 0 < (j : ℝ) + 2)).mp
    calc
      (3 * (N : ℝ)) * ((j : ℝ) + 2) = (N : ℝ) * (3 * ((j : ℝ) + 2)) := by ring
      _ ≤ (N : ℝ) * ((7 / 2 : ℝ) * (j : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ((7 / 2 : ℝ) * (N : ℝ)) * (j : ℝ) := by ring
      _ ≤ ((Nat.primeCounting (4 * N) : ℝ) * ((j : ℝ) + 2)) * (j : ℝ) :=
        mul_le_mul_of_nonneg_right hl hij.le
      _ = (Nat.primeCounting (4 * N) : ℝ) * (j : ℝ) * ((j : ℝ) + 2) := by ring
  have hcount : (P.card : ℝ) + (Nat.primeCounting N : ℝ) =
      (Nat.primeCounting (4 * N) : ℝ) := by
    exact_mod_cast (card_primes_between N (4 * N) (by omega))
  rw [← hcount] at hl'
  calc
    (N : ℝ) ≤ 2 * (P.card : ℝ) * (j : ℝ) := by nlinarith
    _ ≤ 2 * (P.card : ℝ) * ((j : ℝ) + 1) := by gcongr; linarith

open scoped BigOperators

private theorem best_prime_translate {N : ℕ} (hN : 0 < N) (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 N) :
    ∃ (t : ℕ) (P : Finset ℕ),
      (∀ p ∈ P, p.Prime ∧ p ≤ 4 * N ∧ ∃ s ∈ S, p = t + s) ∧
      S.card * ((Finset.Ioc N (4 * N)).filter Nat.Prime).card ≤ 4 * N * P.card := by
  let Q := (Finset.Ioc N (4 * N)).filter Nat.Prime
  let shifts := Finset.range (4 * N)
  let shift (x : ℕ × ℕ) := x.2 - x.1
  let fiber (t : ℕ) := (S ×ˢ Q).filter (fun x => shift x = t)
  have hprime (p : ℕ) (hp : p ∈ Q) : p.Prime ∧ N < p ∧ p ≤ 4 * N := by
    have hp' : p ∈ (Finset.Ioc N (4 * N)).filter Nat.Prime := hp
    obtain ⟨hi, hp⟩ := Finset.mem_filter.mp hp'
    exact ⟨hp, Finset.mem_Ioc.mp hi⟩
  have hmaps : ∀ x ∈ S ×ˢ Q, shift x ∈ shifts := by
    intro x hx
    obtain ⟨hs, hp⟩ := Finset.mem_product.mp hx
    have hs₁ := (Finset.mem_Icc.mp (hS hs)).1
    have hp₄ := (hprime x.2 hp).2.2
    change x.2 - x.1 ∈ Finset.range (4 * N)
    exact Finset.mem_range.mpr (by omega)
  have hsum : ∑ t ∈ shifts, (fiber t).card = S.card * Q.card := by
    change (∑ t ∈ shifts, ((S ×ˢ Q).filter (fun x => shift x = t)).card) = _
    rw [Finset.sum_card_fiberwise_eq_card_filter (S ×ˢ Q) shifts shift,
      Finset.filter_eq_self.mpr hmaps, Finset.card_product]
  have hnonempty : shifts.Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨t, _, hmax⟩ := Finset.exists_max_image shifts (fun u => (fiber u).card) hnonempty
  have hfiber (x : ℕ × ℕ) (hx : x ∈ fiber t) :
      x.1 ∈ S ∧ x.2 ∈ Q ∧ t + x.1 = x.2 := by
    have hx' : x ∈ (S ×ˢ Q).filter (fun z => shift z = t) := hx
    obtain ⟨hmem, hshift⟩ := Finset.mem_filter.mp hx'
    obtain ⟨hs, hp⟩ := Finset.mem_product.mp hmem
    refine ⟨hs, hp, ?_⟩
    have hsN := (Finset.mem_Icc.mp (hS hs)).2
    have hNp := (hprime x.2 hp).2.1
    change x.2 - x.1 = t at hshift
    omega
  let P := (fiber t).image Prod.snd
  have hinj : Set.InjOn Prod.snd (↑(fiber t) : Set (ℕ × ℕ)) := by
    intro x hx y hy hxy
    have hx' := (hfiber x hx).2.2
    have hy' := (hfiber y hy).2.2
    exact Prod.ext (by omega) hxy
  have hP : P.card = (fiber t).card := Finset.card_image_of_injOn hinj
  refine ⟨t, P, ?_, ?_⟩
  · intro p hp
    have hp' : p ∈ (fiber t).image Prod.snd := hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp'
    obtain ⟨hs, hq, htrans⟩ := hfiber x hx
    have hpinfo := hprime x.2 hq
    exact ⟨hpinfo.1, hpinfo.2.2, x.1, hs, htrans.symm⟩
  · change S.card * Q.card ≤ 4 * N * P.card
    calc
      S.card * Q.card = ∑ u ∈ shifts, (fiber u).card := hsum.symm
      _ ≤ ∑ _ ∈ shifts, (fiber t).card := Finset.sum_le_sum hmax
      _ = shifts.card * (fiber t).card := Finset.sum_const_nat (fun _ _ => rfl)
      _ = 4 * N * P.card := by simp only [shifts, Finset.card_range, hP]

private theorem prime_interval_nonempty {N : ℕ} (hN : 0 < N) :
    ((Finset.Ioc N (4 * N)).filter Nat.Prime).Nonempty := by
  obtain ⟨p, hp, hNp, hp2N⟩ := Nat.exists_prime_lt_and_le_two_mul N hN.ne'
  exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hNp, by omega⟩, hp⟩⟩

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R2_H1_R2_H1_R2.H2 := by
  obtain ⟨J, hJ⟩ := dyadic_prime_interval
  let D : ℝ := 8 + 4 * ((2 ^ J : ℕ) : ℝ)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hD8 : (8 : ℝ) ≤ D := by
    change (8 : ℝ) ≤ 8 + 4 * ((2 ^ J : ℕ) : ℝ)
    exact le_add_of_nonneg_right (by positivity)
  refine ⟨D, hD, fun j S hS => ?_⟩
  let N : ℕ := 2 ^ j
  let Q := (Finset.Ioc N (4 * N)).filter Nat.Prime
  have hN : 0 < N := by dsimp [N]; positivity
  obtain ⟨t, P, hmembers, hcount⟩ := best_prime_translate hN S hS
  refine ⟨t, P, hmembers, ?_⟩
  have hcountR : (S.card : ℝ) * (Q.card : ℝ) ≤ 4 * (N : ℝ) * (P.card : ℝ) := by
    exact_mod_cast hcount
  have hQ : 0 < (Q.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (prime_interval_nonempty hN)
  have hscale : 4 * (N : ℝ) ≤ D * (Q.card : ℝ) * ((j : ℝ) + 1) := by
    by_cases hj : J ≤ j
    · have hjbound : (N : ℝ) ≤ 2 * (Q.card : ℝ) * ((j : ℝ) + 1) := hJ j hj
      calc
        4 * (N : ℝ) ≤ 4 * (2 * (Q.card : ℝ) * ((j : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hjbound (by norm_num)
        _ = 8 * (Q.card : ℝ) * ((j : ℝ) + 1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hD8 (by positivity)) (by positivity)
    · have hpow : N ≤ (2 ^ J : ℕ) := Nat.pow_le_pow_right (by decide) (by omega)
      have hpowR : (N : ℝ) ≤ ((2 ^ J : ℕ) : ℝ) := by exact_mod_cast hpow
      have hDlarge : 4 * (N : ℝ) ≤ D := by dsimp [D]; linarith
      have hQone : (1 : ℝ) ≤ (Q.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr (prime_interval_nonempty hN)
      have hjone : (1 : ℝ) ≤ (j : ℝ) + 1 := le_add_of_nonneg_left (by positivity)
      have hprod : (1 : ℝ) ≤ (Q.card : ℝ) * ((j : ℝ) + 1) := by
        simpa only [one_mul] using mul_le_mul hQone hjone (by norm_num) (by positivity)
      calc
        4 * (N : ℝ) ≤ D := hDlarge
        _ = D * 1 := (mul_one D).symm
        _ ≤ D * ((Q.card : ℝ) * ((j : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hprod hD
        _ = _ := by ring
  have hcancel : (S.card : ℝ) * (Q.card : ℝ) ≤
      (D * (P.card : ℝ) * ((j : ℝ) + 1)) * (Q.card : ℝ) := calc
    _ ≤ 4 * (N : ℝ) * (P.card : ℝ) := hcountR
    _ ≤ (D * (Q.card : ℝ) * ((j : ℝ) + 1)) * (P.card : ℝ) :=
      mul_le_mul_of_nonneg_right hscale (by positivity)
    _ = _ := by ring
  exact (mul_le_mul_iff_left₀ hQ).mp hcancel
