import OMAReductions.R_mo_270785_R1

/-!
Proof of `H1`: `a p ≡ -1 (mod p)` for a prime `p > r`.

Work in `ZMod p`. Put `b m = a m / m!` for `m < p`, `B = ∑_{m<p} b m X^m`, `g = ∑_{k<r} X^k/k!`,
`G = ∑_{k<r} X^(k+1)/(k+1)!` (so `G' = g`, `G = X U` with `U(0) = 1`) and the truncated exponential
`E = ∑_{m<p} G^m/m!`. The recurrence says that `R = B' + g B` has no terms below `X^(p-1)`, and
`a p = -(p-1)! · [X^(p-1)] (g B)`. Since `E' = g (E - G^(p-1)/(p-1)!)`,
`(E B)' = E R - g G^(p-1) B/(p-1)!`; the coefficient of `X^(p-1)` on the left is `p · [X^p](E B) = 0`,
and on the right it is `[X^(p-1)] (g B) - 1/(p-1)!`. With Wilson's theorem this gives `a p = -1`.
-/

namespace OMA.P_mo_270785_R1_H1

open Polynomial Finset

variable {p : ℕ} [hp : Fact p.Prime]

theorem fact_ne {k : ℕ} (hk : k < p) : ((k.factorial : ℕ) : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff, hp.out.dvd_factorial]
  omega

theorem cast_ne {k : ℕ} (hk0 : 0 < k) (hk : k < p) : ((k : ℕ) : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  have := Nat.le_of_dvd hk0 h
  omega

theorem succ_mul_inv_fact {k : ℕ} (hk : k + 1 < p) :
    ((k + 1 : ℕ) : ZMod p) * (((k + 1).factorial : ℕ) : ZMod p)⁻¹ =
      ((k.factorial : ℕ) : ZMod p)⁻¹ := by
  rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ (cast_ne (by omega) hk), one_mul]

/-- `G = ∑_{k<r} X^(k+1)/(k+1)!`. -/
noncomputable def GG (p r : ℕ) : (ZMod p)[X] :=
  ∑ k ∈ range r, C ((((k + 1).factorial : ℕ) : ZMod p)⁻¹) * X ^ (k + 1)

/-- `g = ∑_{k<r} X^k/k!` (the polynomial of the reduction). -/
noncomputable def gg (p r : ℕ) : (ZMod p)[X] :=
  ∑ k ∈ range r, C (((k.factorial : ℕ) : ZMod p)⁻¹) * X ^ k

/-- `U = G / X`. -/
noncomputable def UU (p r : ℕ) : (ZMod p)[X] :=
  ∑ k ∈ range r, C ((((k + 1).factorial : ℕ) : ZMod p)⁻¹) * X ^ k

/-- The truncated exponential `E = ∑_{m<p} G^m/m!`. -/
noncomputable def EE (p r : ℕ) : (ZMod p)[X] :=
  ∑ m ∈ range p, C (((m.factorial : ℕ) : ZMod p)⁻¹) * GG p r ^ m

/-- `b m = a m / m!`. -/
noncomputable def bb (p : ℕ) (a : ℕ → ℤ) (m : ℕ) : ZMod p :=
  (a m : ZMod p) * ((m.factorial : ℕ) : ZMod p)⁻¹

/-- `B = ∑_{m<p} b m X^m`. -/
noncomputable def BB (p : ℕ) (a : ℕ → ℤ) : (ZMod p)[X] :=
  ∑ m ∈ range p, C (bb p a m) * X ^ m

theorem GG_eq (r : ℕ) : GG p r = X * UU p r := by
  unfold GG UU
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  ring

theorem eval_UU {r : ℕ} (hr : 1 ≤ r) : (UU p r).eval 0 = 1 := by
  unfold UU
  rw [eval_finsetSum]
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    simp [zero_pow hk]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

theorem eval_gg {r : ℕ} (hr : 1 ≤ r) : (gg p r).eval 0 = 1 := by
  unfold gg
  rw [eval_finsetSum]
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    simp [zero_pow hk]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

theorem eval_GG (r : ℕ) : (GG p r).eval 0 = 0 := by
  rw [GG_eq]
  simp

theorem eval_EE (r : ℕ) : (EE p r).eval 0 = 1 := by
  unfold EE
  rw [eval_finsetSum]
  simp only [eval_mul, eval_C, eval_pow, eval_GG]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro m _ hm
    simp [zero_pow hm]
  · intro h
    exact absurd (Finset.mem_range.mpr hp.out.pos) h

theorem deriv_GG {r : ℕ} (hrp : r < p) : derivative (GG p r) = gg p r := by
  unfold GG gg
  rw [derivative_sum]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk' : k + 1 < p := by
    have := Finset.mem_range.mp hk
    omega
  rw [derivative_C_mul_X_pow, Nat.add_sub_cancel,
    mul_comm ((((k + 1).factorial : ℕ) : ZMod p)⁻¹) ((k + 1 : ℕ) : ZMod p), succ_mul_inv_fact hk']

theorem deriv_partial {r : ℕ} (hrp : r < p) (n : ℕ) (hn : n < p) :
    derivative (∑ m ∈ range (n + 1), C (((m.factorial : ℕ) : ZMod p)⁻¹) * GG p r ^ m) =
      gg p r * ∑ m ∈ range n, C (((m.factorial : ℕ) : ZMod p)⁻¹) * GG p r ^ m := by
  rw [derivative_sum, Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, mul_one, derivative_C, add_zero]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have hm' : m + 1 < p := by
    have := Finset.mem_range.mp hm
    omega
  have e : (((m + 1).factorial : ℕ) : ZMod p)⁻¹ * ((m : ZMod p) + 1) =
      ((m.factorial : ℕ) : ZMod p)⁻¹ := by
    rw [mul_comm]
    exact_mod_cast succ_mul_inv_fact hm'
  rw [derivative_C_mul, derivative_pow_succ, deriv_GG hrp, ← e, C_mul]
  ring

theorem deriv_EE {r : ℕ} (hrp : r < p) :
    derivative (EE p r) =
      gg p r * (EE p r - C ((((p - 1).factorial : ℕ) : ZMod p)⁻¹) * GG p r ^ (p - 1)) := by
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.one_le
  have h := deriv_partial hrp (p - 1) (by omega)
  rw [hp1] at h
  have hs := Finset.sum_range_succ
    (fun m => C (((m.factorial : ℕ) : ZMod p)⁻¹) * GG p r ^ m) (p - 1)
  rw [hp1] at hs
  unfold EE
  rw [h, hs]
  ring

theorem coeff_BB (a : ℕ → ℤ) (n : ℕ) :
    (BB p a).coeff n = if n < p then bb p a n else 0 := by
  unfold BB
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

theorem coeff_gg (r n : ℕ) :
    (gg p r).coeff n = if n < r then ((n.factorial : ℕ) : ZMod p)⁻¹ else 0 := by
  unfold gg
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

theorem coeff_gB {r : ℕ} (hr : 1 ≤ r) (a : ℕ → ℤ) (j : ℕ) (hj : j < p) :
    (gg p r * BB p a).coeff j =
      ∑ k ∈ range (min j (r - 1) + 1), ((k.factorial : ℕ) : ZMod p)⁻¹ * bb p a (j - k) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_gg, coeff_BB]
  have hset : range (min j (r - 1) + 1) = (range (j + 1)).filter (fun k => k < r) := by
    ext k
    simp only [mem_range, mem_filter]
    omega
  rw [hset, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have : j - k < p := by omega
  rw [if_pos this]
  split_ifs <;> simp

/-- The recurrence divided by `j!`. -/
theorem rec_core {r : ℕ} (a : ℕ → ℤ)
    (hrec : ∀ n, a (n + 1) = -∑ k ∈ Finset.range (min n (r - 1) + 1), (n.choose k : ℤ) * a (n - k))
    (j : ℕ) (hj : j < p) :
    (a (j + 1) : ZMod p) * ((j.factorial : ℕ) : ZMod p)⁻¹ =
      -∑ k ∈ range (min j (r - 1) + 1), ((k.factorial : ℕ) : ZMod p)⁻¹ * bb p a (j - k) := by
  have h := congrArg (fun z : ℤ => (z : ZMod p)) (hrec j)
  push_cast at h
  rw [h, neg_mul, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hkj : k ≤ j := by
    have := mem_range.mp hk
    omega
  have hc : (j.choose k : ZMod p) * ((k.factorial : ℕ) : ZMod p) * (((j - k).factorial : ℕ) : ZMod p) =
      ((j.factorial : ℕ) : ZMod p) := by
    have := congrArg (Nat.cast : ℕ → ZMod p) (Nat.choose_mul_factorial_mul_factorial hkj)
    push_cast at this
    exact this
  have hjf : ((j.factorial : ℕ) : ZMod p) ≠ 0 := fact_ne hj
  have hk0 : ((k.factorial : ℕ) : ZMod p) ≠ 0 := fact_ne (by omega)
  have hjk0 : (((j - k).factorial : ℕ) : ZMod p) ≠ 0 := fact_ne (by omega)
  have hch : (j.choose k : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_mul] at hc
    exact hjf hc.symm
  unfold bb
  rw [← hc]
  field_simp

theorem R_coeff_low {r : ℕ} (hr : 2 ≤ r) (a : ℕ → ℤ)
    (hrec : ∀ n, a (n + 1) = -∑ k ∈ Finset.range (min n (r - 1) + 1), (n.choose k : ℤ) * a (n - k))
    (j : ℕ) (hj : j + 1 < p) :
    (derivative (BB p a) + gg p r * BB p a).coeff j = 0 := by
  rw [coeff_add, coeff_derivative, coeff_BB, if_pos hj, coeff_gB (by omega) a j (by omega)]
  have h := rec_core (p := p) a hrec j (by omega)
  have e1 : ((j : ZMod p) + 1) * (((j + 1).factorial : ℕ) : ZMod p)⁻¹ =
      ((j.factorial : ℕ) : ZMod p)⁻¹ := by
    exact_mod_cast succ_mul_inv_fact hj
  unfold bb at h ⊢
  rw [← e1] at h
  linear_combination h

theorem R_coeff_top (r : ℕ) (a : ℕ → ℤ) :
    (derivative (BB p a) + gg p r * BB p a).coeff (p - 1) = (gg p r * BB p a).coeff (p - 1) := by
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.one_le
  rw [coeff_add, coeff_derivative, coeff_BB, hp1, if_neg (lt_irrefl p), zero_mul, zero_add]

theorem key {r : ℕ} (hr : 2 ≤ r) (hrp : r < p) (a : ℕ → ℤ) (h0 : a 0 = 1)
    (hrec : ∀ n, a (n + 1) = -∑ k ∈ Finset.range (min n (r - 1) + 1), (n.choose k : ℤ) * a (n - k)) :
    (gg p r * BB p a).coeff (p - 1) = -1 := by
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.one_le
  set R := derivative (BB p a) + gg p r * BB p a with hR
  have hdvd : X ^ (p - 1) ∣ R := by
    rw [X_pow_dvd_iff]
    intro d hd
    exact R_coeff_low hr a hrec d (by omega)
  obtain ⟨R', hR'⟩ := hdvd
  have hRtop : R.coeff (p - 1) = (gg p r * BB p a).coeff (p - 1) := R_coeff_top r a
  have hR'0 : R.coeff (p - 1) = R'.coeff 0 := by
    rw [hR', coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self]
  have hzero : (derivative (EE p r * BB p a)).coeff (p - 1) = 0 := by
    rw [coeff_derivative]
    have : ((p - 1 : ℕ) : ZMod p) + 1 = 0 := by
      have e : ((p - 1 : ℕ) : ZMod p) + 1 = ((p - 1 + 1 : ℕ) : ZMod p) := by push_cast; ring
      rw [e, hp1, ZMod.natCast_self]
    rw [this, mul_zero]
  have hexp : derivative (EE p r * BB p a) =
      EE p r * R - C ((((p - 1).factorial : ℕ) : ZMod p)⁻¹) *
        (X ^ (p - 1) * (UU p r ^ (p - 1) * gg p r * BB p a)) := by
    rw [derivative_mul, deriv_EE hrp, hR, GG_eq, mul_pow]
    ring
  have h1 : (EE p r * R).coeff (p - 1) = R'.coeff 0 := by
    rw [hR', show EE p r * (X ^ (p - 1) * R') = X ^ (p - 1) * (EE p r * R') by ring,
      coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, mul_coeff_zero, coeff_zero_eq_eval_zero,
      eval_EE, one_mul]
  have h2 : (C ((((p - 1).factorial : ℕ) : ZMod p)⁻¹) *
      (X ^ (p - 1) * (UU p r ^ (p - 1) * gg p r * BB p a))).coeff (p - 1) =
        (((p - 1).factorial : ℕ) : ZMod p)⁻¹ := by
    rw [coeff_C_mul, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero]
    simp only [eval_mul, eval_pow, eval_UU (by omega : 1 ≤ r), eval_gg (by omega : 1 ≤ r)]
    rw [← coeff_zero_eq_eval_zero, coeff_BB, if_pos hp.out.pos]
    unfold bb
    simp [h0]
  rw [hexp, coeff_sub, h1, h2] at hzero
  rw [← hRtop, hR'0]
  have hw : (((p - 1).factorial : ℕ) : ZMod p) = -1 := ZMod.wilsons_lemma (p := p)
  rw [hw] at hzero
  have : ((-1 : ZMod p))⁻¹ = -1 := by simp
  rw [this] at hzero
  linear_combination hzero

theorem H1_holds : OMA.R_mo_270785_R1.H1 := by
  intro r hr a h0 hrec q hq hrq
  have := Fact.mk hq
  have hq1 : q - 1 + 1 = q := Nat.sub_add_cancel hq.one_le
  have hc := key (p := q) hr hrq a h0 hrec
  rw [coeff_gB (by omega) a (q - 1) (by omega)] at hc
  have h := rec_core (p := q) a hrec (q - 1) (by omega)
  rw [hc, hq1, ZMod.wilsons_lemma (p := q)] at h
  have hap : (a q : ZMod q) = -1 := by
    have : ((-1 : ZMod q))⁻¹ = -1 := by simp
    rw [this] at h
    linear_combination -h
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd (a q + 1) q).mp
  push_cast
  rw [hap]
  ring

end OMA.P_mo_270785_R1_H1

theorem OMA.solution : OMA.R_mo_270785_R1.H1 := OMA.P_mo_270785_R1_H1.H1_holds
