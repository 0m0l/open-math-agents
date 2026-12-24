import OMAStatements.S_mo_159412
import Mathlib.Analysis.SpecificLimits.Basic

open OMA.S_mo_159412
open Filter Topology

namespace OMA.P_mo_159412

lemma units_not_countable [Fact (Nat.Prime 2)] : ¬ Countable (ℤ_[2])ˣ := by
  classical
  intro hc
  obtain ⟨f, hf⟩ := countable_iff_exists_surjective.mp hc
  let r (n : ℕ) : ℝ := (1 / 2) ^ (n + 1)
  have hr (n : ℕ) : r (n + 1) < r n := by
    change (1 / 2 : ℝ) ^ (n + 1 + 1) < (1 / 2 : ℝ) ^ (n + 1)
    rw [pow_succ (1 / 2 : ℝ) (n + 1)]
    have hp : 0 < (1 / 2 : ℝ) ^ (n + 1) := by positivity
    linarith
  have hr0 (n : ℕ) : 0 ≤ r n := by
    dsimp [r]
    positivity
  let a : ℕ → ℤ_[2] := fun n =>
    Nat.rec 1 (fun k x =>
      if dist x (f k : ℤ_[2]) ≤ r (k + 1) then x + (2 : ℤ_[2]) ^ (k + 1) else x) n
  have ha0 : a 0 = 1 := rfl
  have ha (n : ℕ) : a (n + 1) =
      if dist (a n) (f n : ℤ_[2]) ≤ r (n + 1)
      then a n + (2 : ℤ_[2]) ^ (n + 1) else a n := rfl
  have hshift (n : ℕ) : dist (a n + (2 : ℤ_[2]) ^ (n + 1)) (a n) = r n := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_pow]
    have hp : ‖(2 : ℤ_[2])‖ = 1 / 2 := by
      simpa [one_div] using (PadicInt.norm_p (p := 2))
    rw [hp]
  have hstep (n : ℕ) : dist (a (n + 1)) (a n) ≤ r n := by
    rw [ha]
    split
    · exact (hshift n).le
    · simpa only [dist_self] using hr0 n
  have havoid (n : ℕ) : r (n + 1) < dist (a (n + 1)) (f n : ℤ_[2]) := by
    rw [ha]
    split
    · rename_i hnear
      by_contra! hclose
      have hb := IsUltrametricDist.dist_triangle_max
        (x := a n + (2 : ℤ_[2]) ^ (n + 1)) (y := (f n : ℤ_[2])) (z := a n)
      rw [hshift] at hb
      rw [dist_comm (f n : ℤ_[2]) (a n)] at hb
      exact (not_le_of_gt (hr n)) (hb.trans (max_le hclose hnear))
    · exact lt_of_not_ge ‹¬ dist (a n) (f n : ℤ_[2]) ≤ r (n + 1)›
  have hranti : Antitone r := antitone_nat_of_succ_le fun n => (hr n).le
  have htail (n m : ℕ) (h : n ≤ m) : dist (a m) (a n) ≤ r n := by
    induction h with
    | refl => simpa only [dist_self] using hr0 n
    | @step m hm ih =>
      exact (IsUltrametricDist.dist_triangle_max (x := a (m + 1))
        (y := a m) (z := a n)).trans (max_le ((hstep m).trans (hranti hm)) ih)
  have hr_lim : Tendsto r atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)
    simpa [r, pow_succ] using h.mul_const (1 / 2 : ℝ)
  have hcauchy : CauchySeq a := cauchySeq_of_le_tendsto_0' r
    (fun n m h => by rw [dist_comm]; exact htail n m h) hr_lim
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hlim (n : ℕ) : dist x (a n) ≤ r n :=
    Metric.isClosed_closedBall.mem_of_tendsto hx
      (eventually_atTop.2 ⟨n, fun m hm => htail n m hm⟩)
  have hnear : ‖x - 1‖ < 1 := by
    have h := hlim 0
    rw [ha0, dist_eq_norm] at h
    exact h.trans_lt (by norm_num [r])
  have hxunit : IsUnit x := by
    apply PadicInt.isUnit_iff.mpr
    have hlt : ‖x - 1‖ < ‖(1 : ℤ_[2])‖ := by simpa using hnear
    have h := PadicInt.norm_add_eq_max_of_ne hlt.ne
    rw [max_eq_right hlt.le] at h
    simpa using h
  obtain ⟨u, hu⟩ := hxunit
  obtain ⟨n, hn⟩ := hf u
  have he : (f n : ℤ_[2]) = x := by rw [hn, hu]
  have hfar := havoid n
  rw [he, dist_comm] at hfar
  exact (not_le_of_gt hfar) (hlim (n + 1))

end OMA.P_mo_159412

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159412.main) := by
  intro h
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let I : Ideal ℤ := Ideal.span {(2 : ℤ)}
  letI : I.IsPrime :=
    (Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)).mpr
      (Nat.prime_iff_prime_int.mp Nat.prime_two)
  let A := Localization.AtPrime I
  haveI : Countable A := (IsLocalization.mk'_surjective I.primeCompl (S := A)).countable
  haveI : Countable Aˣ := Units.val_injective.countable
  obtain ⟨e⟩ : Nonempty (Aˣ ≃* (ℤ_[2])ˣ) := h 2
  exact OMA.P_mo_159412.units_not_countable e.surjective.countable
