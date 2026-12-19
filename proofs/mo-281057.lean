import OMAStatements.S_mo_281057
import Mathlib.Tactic

/-!
# Proof of mo-281057

Proves `OMA.S_mo_281057.main` by placing `m = (mZ, mh)` at the CAT(0) midpoint
parameter `t = (b * p.2) / (a * q.2 + b * p.2)` with height `mh = (p.2 * q.2 * n) / (a * q.2 + b * p.2)`.
Factoring `n` out of `K` reduces the two endpoint identities to `ring` after substituting `n ^ 2`,
and reduces the CAT(-1) comparison `K r m ≤ (a * K r p + b * K r q) / n` directly to the
CAT(0) inequality at `r.1`.
-/

namespace OMA.Proof.mo_281057

open OMA.S_mo_281057

private lemma K_ge_one {Z : Type*} [MetricSpace Z] (p q : Cone Z) : 1 ≤ K p q := by
  have hp : (0 : ℝ) < p.2 := p.2.2
  have hq : (0 : ℝ) < q.2 := q.2.2
  unfold K
  rw [one_le_div (by positivity)]
  nlinarith [sq_nonneg (dist p.1 q.1), sq_nonneg ((p.2 : ℝ) - (q.2 : ℝ))]

end OMA.Proof.mo_281057

open OMA.Proof.mo_281057 OMA.S_mo_281057 in
theorem OMA.solution : type_of% @OMA.S_mo_281057.main := by
  intro Z _ hcat0 p q a b ha hb hab
  dsimp only
  have hp : (0 : ℝ) < p.2 := p.2.2
  have hq : (0 : ℝ) < q.2 := q.2.2
  set S : ℝ := a * q.2 + b * p.2
  have hS_pos : 0 < S := by
    rcases lt_or_eq_of_le ha with ha_pos | rfl
    · positivity
    · have hb_pos : 0 < b := by linarith
      positivity
  set normSq : ℝ := a ^ 2 + 2 * a * b * K p q + b ^ 2
  have hKpq : 1 ≤ K p q := K_ge_one p q
  have hnorm_pos : 0 < normSq := by
    have h1 : (a + b) ^ 2 ≤ normSq := by
      dsimp [normSq]
      nlinarith [mul_nonneg ha hb]
    have h2 : 0 < (a + b) ^ 2 := sq_pos_of_pos hab
    linarith
  set n : ℝ := Real.sqrt normSq
  have hn_pos : 0 < n := Real.sqrt_pos.mpr hnorm_pos
  have hn_sq : n ^ 2 = normSq := Real.sq_sqrt hnorm_pos.le
  let t : ℝ := (b * p.2) / S
  have ht0 : 0 ≤ t := div_nonneg (mul_nonneg hb hp.le) hS_pos.le
  have ht1 : t ≤ 1 := (div_le_one hS_pos).mpr (by dsimp [S]; nlinarith)
  obtain ⟨mZ, hm1, hm2, hm3⟩ := hcat0 p.1 q.1 t ht0 ht1
  let mh : ℝ := (p.2 * q.2 * n) / S
  have hmh_pos : 0 < mh := by positivity
  have hK_pq_val : 2 * (p.2 : ℝ) * q.2 * K p q =
      dist p.1 q.1 ^ 2 + (p.2 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2 := by
    unfold K
    field_simp [hp.ne', hq.ne']
  have hn_val : 2 * (p.2 : ℝ) * q.2 * n ^ 2 =
      2 * (p.2 : ℝ) * q.2 * (a ^ 2 + b ^ 2) +
        2 * a * b * (dist p.1 q.1 ^ 2 + (p.2 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2) := by
    rw [hn_sq]
    dsimp [normSq]
    linear_combination (2 * a * b) * hK_pq_val
  refine ⟨⟨mZ, ⟨mh, hmh_pos⟩⟩, ?_, ?_, ?_⟩
  · have hstep : K p ⟨mZ, ⟨mh, hmh_pos⟩⟩ =
        ((t * dist p.1 q.1) ^ 2 + (p.2 : ℝ) ^ 2 + mh ^ 2) / (2 * p.2 * mh) := by
      unfold K; dsimp only; rw [hm1]
    rw [hstep]
    have hlhs : ((t * dist p.1 q.1) ^ 2 + (p.2 : ℝ) ^ 2 + mh ^ 2) / (2 * p.2 * mh) =
        (b ^ 2 * (p.2 : ℝ) ^ 2 * dist p.1 q.1 ^ 2 + (p.2 : ℝ) ^ 2 * S ^ 2 +
          (p.2 : ℝ) ^ 2 * (q.2 : ℝ) ^ 2 * n ^ 2) /
          (2 * (p.2 : ℝ) ^ 2 * q.2 * S * n) := by
      dsimp only [t, mh]
      field_simp [hp.ne', hq.ne', hS_pos.ne', hn_pos.ne']
    rw [hlhs, div_eq_div_iff (by positivity) hn_pos.ne']
    have hnum : b ^ 2 * (p.2 : ℝ) ^ 2 * dist p.1 q.1 ^ 2 + (p.2 : ℝ) ^ 2 * S ^ 2 +
        (p.2 : ℝ) ^ 2 * (q.2 : ℝ) ^ 2 * n ^ 2 =
        2 * (p.2 : ℝ) ^ 2 * q.2 * S * (a + b * K p q) := by
      have hscaled : (p.2 : ℝ) ^ 2 * (q.2 : ℝ) ^ 2 * n ^ 2 =
          (p.2 : ℝ) * (q.2 : ℝ) * (p.2 * q.2 * (a ^ 2 + b ^ 2) +
            a * b * (dist p.1 q.1 ^ 2 + (p.2 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2)) := by
        linear_combination ((p.2 : ℝ) * q.2 / 2) * hn_val
      rw [hscaled]
      have hKb : 2 * (p.2 : ℝ) ^ 2 * q.2 * S * (a + b * K p q) =
          2 * (p.2 : ℝ) ^ 2 * q.2 * S * a + (p.2 : ℝ) * S * b * (2 * p.2 * q.2 * K p q) := by ring
      rw [hKb, hK_pq_val]
      dsimp only [S]
      ring
    rw [hnum]
    ring
  · have hstep : K q ⟨mZ, ⟨mh, hmh_pos⟩⟩ =
        (((1 - t) * dist p.1 q.1) ^ 2 + (q.2 : ℝ) ^ 2 + mh ^ 2) / (2 * q.2 * mh) := by
      unfold K; dsimp only; rw [hm2]
    rw [hstep]
    have h1mt : 1 - t = (a * q.2) / S := by
      dsimp only [t]
      field_simp [hS_pos.ne']
      dsimp only [S]
      ring
    rw [h1mt]
    have hlhs : (((a * q.2 / S) * dist p.1 q.1) ^ 2 + (q.2 : ℝ) ^ 2 + mh ^ 2) / (2 * q.2 * mh) =
        (a ^ 2 * (q.2 : ℝ) ^ 2 * dist p.1 q.1 ^ 2 + (q.2 : ℝ) ^ 2 * S ^ 2 +
          (p.2 : ℝ) ^ 2 * (q.2 : ℝ) ^ 2 * n ^ 2) /
          (2 * (p.2 : ℝ) * (q.2 : ℝ) ^ 2 * S * n) := by
      dsimp only [mh]
      field_simp [hp.ne', hq.ne', hS_pos.ne', hn_pos.ne']
    rw [hlhs, div_eq_div_iff (by positivity) hn_pos.ne']
    have hnum : a ^ 2 * (q.2 : ℝ) ^ 2 * dist p.1 q.1 ^ 2 + (q.2 : ℝ) ^ 2 * S ^ 2 +
        (p.2 : ℝ) ^ 2 * (q.2 : ℝ) ^ 2 * n ^ 2 =
        2 * (p.2 : ℝ) * (q.2 : ℝ) ^ 2 * S * (a * K p q + b) := by
      have hscaled : (p.2 : ℝ) ^ 2 * (q.2 : ℝ) ^ 2 * n ^ 2 =
          (p.2 : ℝ) * (q.2 : ℝ) * (p.2 * q.2 * (a ^ 2 + b ^ 2) +
            a * b * (dist p.1 q.1 ^ 2 + (p.2 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2)) := by
        linear_combination ((p.2 : ℝ) * q.2 / 2) * hn_val
      rw [hscaled]
      have hKa : 2 * (p.2 : ℝ) * (q.2 : ℝ) ^ 2 * S * (a * K p q + b) =
          (q.2 : ℝ) * S * a * (2 * p.2 * q.2 * K p q) + 2 * (p.2 : ℝ) * (q.2 : ℝ) ^ 2 * S * b := by ring
      rw [hKa, hK_pq_val]
      dsimp only [S]
      ring
    rw [hnum]
    ring
  · intro r
    have hr : (0 : ℝ) < r.2 := r.2.2
    have hcat := hm3 r.1
    have h1mt : 1 - t = (a * q.2) / S := by
      dsimp only [t]
      field_simp [hS_pos.ne']
      dsimp only [S]
      ring
    have hcat_scaled : S ^ 2 * dist r.1 mZ ^ 2 ≤
        (a * q.2 * S) * dist r.1 p.1 ^ 2 + (b * p.2 * S) * dist r.1 q.1 ^ 2 -
          a * b * p.2 * q.2 * dist p.1 q.1 ^ 2 := by
      have h0 : S ^ 2 * dist r.1 mZ ^ 2 ≤
          S ^ 2 * ((1 - t) * dist r.1 p.1 ^ 2 + t * dist r.1 q.1 ^ 2 -
            t * (1 - t) * dist p.1 q.1 ^ 2) :=
        mul_le_mul_of_nonneg_left hcat (sq_nonneg S)
      rw [h1mt] at h0
      have hrhs : S ^ 2 * ((a * q.2 / S) * dist r.1 p.1 ^ 2 + (b * p.2 / S) * dist r.1 q.1 ^ 2 -
          (b * p.2 / S) * (a * q.2 / S) * dist p.1 q.1 ^ 2) =
          (a * q.2 * S) * dist r.1 p.1 ^ 2 + (b * p.2 * S) * dist r.1 q.1 ^ 2 -
            a * b * p.2 * q.2 * dist p.1 q.1 ^ 2 := by
        field_simp [hS_pos.ne']
      linarith
    have hKr_eq : K r ⟨mZ, ⟨mh, hmh_pos⟩⟩ =
        (S ^ 2 * dist r.1 mZ ^ 2 + S ^ 2 * (r.2 : ℝ) ^ 2 +
          (p.2 : ℝ) ^ 2 * (q.2 : ℝ) ^ 2 * n ^ 2) /
          (2 * (r.2 : ℝ) * p.2 * q.2 * S * n) := by
      unfold K; dsimp only [mh]
      field_simp [hr.ne', hp.ne', hq.ne', hS_pos.ne', hn_pos.ne']
    rw [hKr_eq, div_le_div_iff₀ (by positivity) hn_pos]
    have hKrp : 2 * (r.2 : ℝ) * p.2 * K r p = dist r.1 p.1 ^ 2 + (r.2 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
      unfold K; field_simp [hr.ne', hp.ne']
    have hKrq : 2 * (r.2 : ℝ) * q.2 * K r q = dist r.1 q.1 ^ 2 + (r.2 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2 := by
      unfold K; field_simp [hr.ne', hq.ne']
    have htarget : 2 * (r.2 : ℝ) * p.2 * q.2 * S * (a * K r p + b * K r q) =
        S * (a * q.2 * (2 * r.2 * p.2 * K r p) + b * p.2 * (2 * r.2 * q.2 * K r q)) := by ring
    have hcancel_n : S ^ 2 * dist r.1 mZ ^ 2 + S ^ 2 * (r.2 : ℝ) ^ 2 +
        (p.2 : ℝ) ^ 2 * (q.2 : ℝ) ^ 2 * n ^ 2 ≤
        2 * (r.2 : ℝ) * p.2 * q.2 * S * (a * K r p + b * K r q) := by
      rw [htarget, hKrp, hKrq]
      have hscaled : (p.2 : ℝ) ^ 2 * (q.2 : ℝ) ^ 2 * n ^ 2 =
          (p.2 : ℝ) * (q.2 : ℝ) * (p.2 * q.2 * (a ^ 2 + b ^ 2) +
            a * b * (dist p.1 q.1 ^ 2 + (p.2 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2)) := by
        linear_combination ((p.2 : ℝ) * q.2 / 2) * hn_val
      rw [hscaled]
      have hid : S * (a * q.2 * (dist r.1 p.1 ^ 2 + (r.2 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) +
            b * p.2 * (dist r.1 q.1 ^ 2 + (r.2 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2)) =
          ((a * q.2 * S) * dist r.1 p.1 ^ 2 + (b * p.2 * S) * dist r.1 q.1 ^ 2 -
            a * b * p.2 * q.2 * dist p.1 q.1 ^ 2) +
          S ^ 2 * (r.2 : ℝ) ^ 2 +
          (p.2 : ℝ) * (q.2 : ℝ) * (p.2 * q.2 * (a ^ 2 + b ^ 2) +
            a * b * (dist p.1 q.1 ^ 2 + (p.2 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2)) := by
        dsimp only [S]
        ring
      linarith
    calc
      (S ^ 2 * dist r.1 mZ ^ 2 + S ^ 2 * (r.2 : ℝ) ^ 2 +
          (p.2 : ℝ) ^ 2 * (q.2 : ℝ) ^ 2 * n ^ 2) * n
          ≤ (2 * (r.2 : ℝ) * p.2 * q.2 * S * (a * K r p + b * K r q)) * n :=
            mul_le_mul_of_nonneg_right hcancel_n hn_pos.le
      _ = (a * K r p + b * K r q) * (2 * (r.2 : ℝ) * p.2 * q.2 * S * n) := by ring
