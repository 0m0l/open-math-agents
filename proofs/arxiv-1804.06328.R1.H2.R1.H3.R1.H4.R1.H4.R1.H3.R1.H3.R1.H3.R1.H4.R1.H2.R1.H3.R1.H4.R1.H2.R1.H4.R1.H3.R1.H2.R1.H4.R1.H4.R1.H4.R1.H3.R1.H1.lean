import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1
import Mathlib

/-!
# Prime-filtered Parseval energy bound in a single residue class

Given `p ∣ N` (`p` prime) and a subset `E ⊆ S` carrying all unit Fourier coefficients of `S`,
splitting `ZMod N` into units `U` and `p`-multiples `W` (disjoint since `p ∣ N`) yields
`∑_{y ∈ W} ‖∑_{x ∈ E} χ_N(y, x)‖² ≥ (N / p) * |E|` from the diagonal `x = y`, so
`∑_{u ∈ U} ‖∑_{x ∈ E} χ_N(u, x)‖² ≤ ((p - 1) / p) * N * |E|`, giving
`p * φ(N) ≤ (p - 1) * |S| * |E|`.
-/

namespace FilteredEnergy

open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Finset

private lemma chi_natCast_mul_left {N : ℕ} [NeZero N] (k : ℕ) (y x : ZMod N) :
    chi N ((k : ZMod N) * y) x = (chi N y x) ^ k := by
  rw [← nsmul_eq_mul, chi_nsmul_left]

private lemma sum_chi_mul_p_nonneg {N p : ℕ} [NeZero N] (hpN : p ∣ N) (d : ZMod N) :
    let M := N / p
    let emb : Fin M → ZMod N := fun k => ((p * k.val : ℕ) : ZMod N)
    ∑ k : Fin M, chi N (emb k) d =
      if chi N (p : ZMod N) d = 1 then (M : ℂ) else 0 := by
  intro M emb
  set ζ : ℂ := chi N (p : ZMod N) d
  have hterm : ∀ k : Fin M, chi N (emb k) d = ζ ^ k.val := by
    intro k
    dsimp [emb, ζ]
    rw [Nat.cast_mul, mul_comm, chi_natCast_mul_left]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun k => ζ ^ k) M]
  have hpow : ζ ^ M = 1 := by
    dsimp [ζ]
    rw [← chi_natCast_mul_left, ← Nat.cast_mul, Nat.div_mul_cancel hpN, ZMod.natCast_self,
      chi_zero_left]
  split_ifs with h1
  · simp [h1]
  · have hmg := mul_geom_sum ζ M
    rw [hpow, sub_self] at hmg
    exact (mul_eq_zero.mp hmg).resolve_left (sub_ne_zero.mpr h1)

private lemma mul_p_energy_lower {N p : ℕ} [NeZero N] (hp : p.Prime) (hpN : p ∣ N)
    (E : Finset (ZMod N)) :
    let M := N / p
    let emb : Fin M → ZMod N := fun k => ((p * k.val : ℕ) : ZMod N)
    let W : Finset (ZMod N) := univ.image emb
    ((M : ℝ) * E.card) ≤ ∑ y ∈ W, ‖∑ x ∈ E, chi N y x‖ ^ 2 := by
  intro M emb W
  have hpM : p * M = N := Nat.mul_div_cancel' hpN
  have hinj : Function.Injective emb := by
    intro k1 k2 heq
    dsimp [emb] at heq
    have hmod := (ZMod.natCast_eq_natCast_iff (p * k1.val) (p * k2.val) N).mp heq
    change (p * k1.val) % N = (p * k2.val) % N at hmod
    have hlt1 : p * k1.val < N := by rw [← hpM]; exact Nat.mul_lt_mul_of_pos_left k1.isLt hp.pos
    have hlt2 : p * k2.val < N := by rw [← hpM]; exact Nat.mul_lt_mul_of_pos_left k2.isLt hp.pos
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hp.pos hmod)
  have hsumC :
      (∑ y ∈ W, (‖∑ x ∈ E, chi N y x‖ ^ 2 : ℂ)) =
        ∑ x ∈ E, ∑ z ∈ E, if chi N (p : ZMod N) (x - z) = 1 then (M : ℂ) else 0 := by
    rw [sum_image (fun a _ b _ h => hinj h)]
    have hnorm : ∀ k : Fin M,
        (‖∑ x ∈ E, chi N (emb k) x‖ ^ 2 : ℂ) =
          ∑ x ∈ E, ∑ z ∈ E, chi N (emb k) (x - z) := by
      intro k
      have hsq : (‖∑ x ∈ E, chi N (emb k) x‖ ^ 2 : ℂ) =
          (∑ x ∈ E, chi N (emb k) x) * starRingEnd ℂ (∑ z ∈ E, chi N (emb k) z) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [hsq, map_sum, sum_mul]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [starRingEnd_apply, star_chi, ← chi_add_right, sub_eq_add_neg]
    simp_rw [hnorm]
    calc
      ∑ k : Fin M, ∑ x ∈ E, ∑ z ∈ E, chi N (emb k) (x - z)
          = ∑ x ∈ E, ∑ k : Fin M, ∑ z ∈ E, chi N (emb k) (x - z) := sum_comm
      _ = ∑ x ∈ E, ∑ z ∈ E, ∑ k : Fin M, chi N (emb k) (x - z) :=
            sum_congr rfl fun _ _ => sum_comm
      _ = ∑ x ∈ E, ∑ z ∈ E, if chi N (p : ZMod N) (x - z) = 1 then (M : ℂ) else 0 :=
            sum_congr rfl fun x _ => sum_congr rfl fun z _ => sum_chi_mul_p_nonneg hpN (x - z)
  have hsumR :
      ∑ y ∈ W, ‖∑ x ∈ E, chi N y x‖ ^ 2 =
        ∑ x ∈ E, ∑ z ∈ E, if chi N (p : ZMod N) (x - z) = 1 then (M : ℝ) else 0 := by
    have hre := congrArg Complex.re hsumC
    simp only [Complex.re_sum] at hre
    have hlhs : ∑ y ∈ W, ((‖∑ x ∈ E, chi N y x‖ ^ 2 : ℂ)).re =
        ∑ y ∈ W, ‖∑ x ∈ E, chi N y x‖ ^ 2 := by
      refine sum_congr rfl fun y _ => ?_
      norm_cast
    have hrhs :
        ∑ x ∈ E, ∑ z ∈ E, (if chi N (p : ZMod N) (x - z) = 1 then (M : ℂ) else 0).re =
        ∑ x ∈ E, ∑ z ∈ E, if chi N (p : ZMod N) (x - z) = 1 then (M : ℝ) else 0 := by
      refine sum_congr rfl fun x _ => sum_congr rfl fun z _ => ?_
      split_ifs <;> simp
    rw [hlhs, hrhs] at hre
    exact hre
  rw [hsumR]
  have hdiag : (M : ℝ) * E.card = ∑ x ∈ E, (M : ℝ) := by
    rw [sum_const, nsmul_eq_mul, mul_comm]
  rw [hdiag]
  refine sum_le_sum fun x hx => ?_
  have hterm_diag : (M : ℝ) = if chi N (p : ZMod N) (x - x) = 1 then (M : ℝ) else 0 := by
    simp [sub_self, chi_zero_right]
  calc
    (M : ℝ) = if chi N (p : ZMod N) (x - x) = 1 then (M : ℝ) else 0 := hterm_diag
    _ ≤ ∑ z ∈ E, if chi N (p : ZMod N) (x - z) = 1 then (M : ℝ) else 0 :=
      single_le_sum (f := fun z => if chi N (p : ZMod N) (x - z) = 1 then (M : ℝ) else 0)
        (fun z _ => by split_ifs <;> positivity) hx

theorem solve :
    ∀ (N l p : ℕ) [NeZero N], l.Prime → l ∣ N → p.Prime → p ∣ N →
      ∀ S T : Finset (ZMod N), IsFormallyDual S T → S.card = T.card → S.card * T.card = N →
      (∀ u : (ZMod N)ˣ, nu T ↑u = 1) →
      ∀ c : ZMod N, (∀ u : (ZMod N)ˣ,
        (∑ x ∈ S, chi N ↑u x) = ∑ x ∈ S with x.val % l = c.val % l, chi N ↑u x) →
      p * N.totient ≤ (p - 1) * S.card * (S.filter fun x => x.val % l = c.val % l).card := by
  intro N l p _ _ _ hp hpN S T hd same sz ut c focus
  let E : Finset (ZMod N) := S.filter fun x => x.val % l = c.val % l
  let U : Finset (ZMod N) := univ.image (fun u : (ZMod N)ˣ => (u : ZMod N))
  let M : ℕ := N / p
  let emb : Fin M → ZMod N := fun k => ((p * k.val : ℕ) : ZMod N)
  let W : Finset (ZMod N) := univ.image emb
  have hU_card : U.card = N.totient := by
    rw [card_image_of_injective _ Units.val_injective, card_univ, ZMod.card_units_eq_totient]
  have hdisj : Disjoint U W := by
    rw [disjoint_left]
    intro y hyU hyW
    obtain ⟨u, _, rfl⟩ := mem_image.mp hyU
    obtain ⟨k, _, hk⟩ := mem_image.mp hyW
    have : NeZero p := ⟨hp.ne_zero⟩
    have : Nontrivial (ZMod p) := ⟨0, 1, fun e => hp.ne_one (ZMod.one_eq_zero_iff.mp e.symm)⟩
    let φ := ZMod.castHom hpN (ZMod p)
    have hunit : IsUnit (φ (u : ZMod N)) := u.isUnit.map φ
    have hzero : φ (u : ZMod N) = 0 := by
      rw [← hk]
      dsimp [emb]
      rw [map_natCast, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    exact hunit.ne_zero hzero
  have hU_energy : ∑ y ∈ U, (T.card : ℝ) * ‖∑ x ∈ E, chi N y x‖ ^ 2 = (N.totient : ℝ) * S.card ^ 2 := by
    rw [← hU_card, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun y hy => ?_
    obtain ⟨u, _, rfl⟩ := mem_image.mp hy
    rw [← focus u, hd.2.2, ut, Nat.cast_one, mul_one]
  have hW_energy : (T.card : ℝ) * ((M : ℝ) * E.card) ≤
      ∑ y ∈ W, (T.card : ℝ) * ‖∑ x ∈ E, chi N y x‖ ^ 2 := by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (mul_p_energy_lower hp hpN E) (Nat.cast_nonneg _)
  have htot :
      ∑ y ∈ U, (T.card : ℝ) * ‖∑ x ∈ E, chi N y x‖ ^ 2 +
        ∑ y ∈ W, (T.card : ℝ) * ‖∑ x ∈ E, chi N y x‖ ^ 2 ≤
      (T.card : ℝ) * ((N : ℝ) * E.card) := by
    rw [← sum_union hdisj, ← sum_norm_sq_chi_eq, mul_sum]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
  have hreal : (N.totient : ℝ) * S.card ^ 2 + (T.card : ℝ) * ((M : ℝ) * E.card) ≤
      (T.card : ℝ) * ((N : ℝ) * E.card) := by
    linarith
  have hnat : N.totient * S.card ^ 2 + T.card * (M * E.card) ≤ T.card * (N * E.card) := by
    exact_mod_cast hreal
  have hpM : p * M = N := Nat.mul_div_cancel' hpN
  have hmul_p := Nat.mul_le_mul_left p hnat
  have hrew : p * (T.card * (M * E.card)) = T.card * (N * E.card) := by
    calc
      p * (T.card * (M * E.card)) = T.card * ((p * M) * E.card) := by ring
      _ = T.card * (N * E.card) := by rw [hpM]
  have hsub : p * N.totient * S.card ^ 2 ≤ (p - 1) * T.card * (N * E.card) := by
    have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.one_le).symm
    have h1 : p * (N.totient * S.card ^ 2) + T.card * (N * E.card) ≤
        p * (T.card * (N * E.card)) := by
      rw [mul_add, hrew] at hmul_p
      exact hmul_p
    have h2 : p * (T.card * (N * E.card)) =
        (p - 1) * T.card * (N * E.card) + T.card * (N * E.card) := by
      conv_lhs => rw [hp1]
      ring
    rw [h2] at h1
    have h3 := Nat.le_of_add_le_add_right h1
    simpa [mul_assoc] using h3
  have hs_pos : 0 < S.card := hd.1.card_pos
  have hN_eq : S.card ^ 2 = N := by rw [sq, same]; rwa [same] at sz
  rw [← same] at hsub
  have hsub' : (p * N.totient) * S.card ^ 2 ≤ ((p - 1) * S.card * E.card) * S.card ^ 2 := by
    have hmul_eq := congrArg (fun z : ℕ => (p - 1) * S.card * (z * E.card)) hN_eq
    nlinarith only [hsub, hmul_eq]
  exact Nat.le_of_mul_le_mul_right hsub' (pow_pos hs_pos 2)

end FilteredEnergy

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1.H1 := FilteredEnergy.solve
