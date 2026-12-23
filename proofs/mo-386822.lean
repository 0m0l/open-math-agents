import OMAStatements.S_mo_386822
import Mathlib
open Polynomial OMA.S_mo_386822

namespace OMA_Helpers

variable {R : Type} [CommRing R] {r : ℕ} {D : R[X]}

lemma rem (hm : D.Monic) (hd : D.natDegree = r + 1) (P : R[X])
    (hp : P.natDegree ≤ r + 1) :
    P %ₘ D = P - D * C (P.coeff (r+1)) := by
  refine (div_modByMonic_unique (C (P.coeff (r+1))) _ hm ⟨sub_add_cancel _ _, ?_⟩).2
  apply degree_lt_degree
  rw [hd, Nat.lt_succ_iff, natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [coeff_sub, coeff_mul_C]
  by_cases h : n = r+1
  · have hc : D.coeff (r+1) = 1 := hd ▸ hm.coeff_natDegree
    rw [h, hc, one_mul, sub_self]
  · rw [coeff_eq_zero_of_natDegree_lt (show P.natDegree < n by omega),
        coeff_eq_zero_of_natDegree_lt (show D.natDegree < n by omega), zero_mul, sub_self]

variable [Nontrivial R]

lemma tailId (hm : D.Monic) (hd : D.natDegree = r + 1) (F : R[X]) (N : ℕ) :
    D.eval 1 * seg D r N F + shadow D (X ^ N * F) = shadow D F := by
  induction N with
  | zero => simp [seg]
  | succ n ih =>
    let P := X ^ n * F
    have hdeg := natDegree_modByMonic_lt P hm (by intro h; simp [h] at hd)
    have he : (X * P) %ₘ D = (X * (P %ₘ D)) %ₘ D := by
      refine (div_modByMonic_unique ((X * (P %ₘ D)) /ₘ D + X * (P /ₘ D)) _ hm
        ⟨?_, degree_modByMonic_lt _ hm⟩).2
      rw [mul_add, ← add_assoc, modByMonic_add_div, show D * (X * (P /ₘ D)) =
        X * (D * (P /ₘ D)) by ring, ← mul_add, modByMonic_add_div]
    rw [show seg D r (n+1) F = seg D r n F + push D r P from Finset.sum_range_succ _ _,
        pow_succ', mul_assoc, ← ih]
    change _ + shadow D (X * P) = _
    unfold shadow push
    rw [he, rem hm hd (X * (P %ₘ D)) ((natDegree_mul_le).trans (by rw [natDegree_X]; omega)),
      coeff_X_mul, eval_sub, eval_mul, eval_mul, eval_X, eval_C]
    unfold P
    ring

lemma base (hm : D.Monic) (hd : D.natDegree = r + 1) (N : ℕ)
    (hv : D ∣ X ^ N) (F : R[X]) :
    D.eval 1 * seg D r N 1 = 1 ∧
    seg D r N F = shadow D F * seg D r N 1 ∧
    (F.natDegree ≤ r → seg D r N F = F.eval 1 * seg D r N 1) := by
  have t (P : R[X]) : D.eval 1 * seg D r N P = shadow D P := by
    simpa [shadow, (modByMonic_eq_zero_iff_dvd hm).mpr (dvd_mul_of_dvd_left hv P)]
      using tailId hm hd P N
  have small (P : R[X]) (h : P.natDegree ≤ r) : shadow D P = P.eval 1 := by
    unfold shadow
    rw [(modByMonic_eq_self_iff hm).mpr (degree_lt_degree (by omega))]
  have b := t 1
  rw [small 1 (by simp), eval_one] at b
  have f : seg D r N F = shadow D F * seg D r N 1 := by
    rw [← t, mul_comm (D.eval 1), mul_assoc, b, mul_one]
  exact ⟨b, f, fun h => by rw [f, small F h]⟩

lemma dataPoly (a : R) (e : List R) :
    let P := X * splitPoly a e
    P.natDegree ≤ e.length + 1 ∧ P.coeff (e.length+1) = a ^ e.length ∧
      P.coeff e.length = a ^ (e.length-1) * e.sum := by
  induction e with
  | nil => simp [splitPoly]
  | cons b e ih =>
    let P := X * splitPoly a e
    obtain ⟨hb, ht, hs⟩ := ih
    change P.natDegree ≤ e.length + 1 at hb
    change P.coeff (e.length+1) = _ at ht
    change P.coeff e.length = _ at hs
    have hz : P.coeff (e.length+1+1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have he : X * splitPoly a (b :: e) = C a * (X * P) + C b * P := by
      simp only [P, splitPoly, List.map_cons, List.prod_cons, lin]
      ring
    dsimp only [List.length_cons, List.sum_cons]
    rw [he]
    refine ⟨natDegree_add_le _ _ |>.trans (max_le ?_ ?_), ?_, ?_⟩
    · exact natDegree_mul_le.trans (by rw [natDegree_C, zero_add]; exact natDegree_mul_le.trans (by rw [natDegree_X]; omega))
    · exact natDegree_mul_le.trans (by rw [natDegree_C]; omega)
    · rw [coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_mul, hz, ht, pow_succ]
      ring
    · rw [coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_mul, ht, hs, Nat.add_sub_cancel]
      cases e with
      | nil => simp [mul_comm]
      | cons c e => simp only [List.length_cons, Nat.add_sub_cancel, pow_succ]; ring

lemma rel (e : List R) : (relation e).Monic ∧ (relation e).natDegree = e.length + 1 ∧
    (relation e).coeff e.length = e.sum := by
  obtain ⟨hb, ht, hs⟩ := dataPoly 1 e
  simp only [one_pow, one_mul] at ht hs
  have hd : (relation e).natDegree = e.length + 1 :=
    le_antisymm hb (le_natDegree_of_ne_zero (ht ▸ one_ne_zero))
  exact ⟨by rw [Monic.def, leadingCoeff, hd]; exact ht, hd, hs⟩

lemma discEq (e : List R) (d : ℕ) (l : R) (hr : 2 ≤ e.length) (hd : 2 ≤ d) :
    disc e d l = (↑(d-1) : R) ^ (e.length-1) * ((e.length : R) * l - d * e.sum) := by
  obtain ⟨hm, hn, hc⟩ := rel e
  obtain ⟨hb, ht, hs⟩ := dataPoly (↑(d-1) : R) (e.map (l - ·))
  simp only [List.length_map] at hb ht hs
  have sm (v : List R) : (v.map (l - ·)).sum = (v.length : R) * l - v.sum := by
    induction v with
    | nil => simp
    | cons x v ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih,
        Nat.cast_add, Nat.cast_one]; ring
  unfold disc push
  rw [rem hm hn _ hb, coeff_sub, coeff_mul_C, hc, ht, hs, sm,
    show (↑(d-1) : R) ^ e.length = (↑(d-1) : R) ^ (e.length-1) * ↑(d-1) by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)],
    Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  ring

lemma hyper (e : List R) (d N : ℕ) (l : R) (hr : 2 ≤ e.length)
    (hv : relation e ∣ X ^ N) :
    hyperSeg (relation e) e.length N d l =
      (d + l) * seg (relation e) e.length N 1 := by
  obtain ⟨hm, hn, _⟩ := rel e
  have h : (lin (d : R) l).natDegree ≤ e.length := by
    refine natDegree_add_le _ _ |>.trans (max_le (natDegree_mul_le.trans ?_) ?_)
    · rw [natDegree_C, natDegree_X]; omega
    · simp
  simpa [hyperSeg, lin] using (base hm hn N hv _).2.2 h

open TrivSqZeroExt in
lemma orderH (n k : ℕ) : (k : PicModel n) * hyperplane n = 0 ↔ n ∣ k := by
  unfold hyperplane
  rw [← inl_natCast, inl_mul_inr, smul_eq_mul, mul_one, ← inr_zero,
    inr_injective.eq_iff, ZMod.natCast_eq_zero_iff]

end OMA_Helpers
open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_386822.main := by
  refine ⟨fun R _ _ r N D F hm hd => ⟨tailId hm hd F N, fun hv => base hm hd N hv F⟩, ?_, ?_⟩
  · intro R _ _ e d N l u hr hd hv
    refine ⟨hyper e d N l hr hv, discEq e d l hr hd, ?_⟩
    rw [hyper e d N l hr hv, hyper e d N u hr hv, discEq e d l hr hd, discEq e d u hr hd]
    simp only [delta, Nat.cast_mul, Nat.cast_pow]
    ring
  · intro r d hr hd n e h S
    have hn : 1 < n := by
      have hp : 0 < (d-1)^(r-1) := pow_pos (by omega) _
      unfold n delta
      nlinarith
    let : Fact (1 < n) := ⟨hn⟩
    have he : e.length = r := List.length_replicate ..
    have hv : relation e = X ^ (r+1) := by
      simp [relation, splitPoly, e, lin, List.prod_replicate, pow_succ']
    have hh (l : PicModel n) : S l = d + l := by
      have ht := hyper e d (r+1) l (by omega) (by rw [hv])
      have hb := (base (rel e).1 (rel e).2.1 (r+1) (by rw [hv]) 1).1
      rw [he, hv, eval_pow, eval_X, one_pow, one_mul] at hb
      rw [he, hv, hb, mul_one] at ht
      simpa only [S, hv] using ht
    have dc (l : PicModel n) : disc e d l = n * l := by
      rw [discEq e d l (by omega) hd, he, show e.sum = 0 by simp [e, List.sum_replicate]]
      change _ = ((↑(r * (d-1)^(r-1)) : PicModel n) * l)
      rw [Nat.cast_mul, Nat.cast_pow]
      ring
    refine ⟨TrivSqZeroExt.inr_mul_inr _ _ _, (dc h).trans ((orderH n n).mpr dvd_rfl),
      (dc 0).trans (mul_zero _), fun k => ?_⟩
    rw [hh, hh, add_zero, add_sub_cancel_left]
    exact orderH n k
