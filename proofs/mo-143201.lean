import OMAStatements.S_mo_143201
import Mathlib

open OMA.S_mo_143201

namespace OMA.P_mo_143201

open Polynomial

variable {p : ℕ} [Fact p.Prime]

lemma pprime : p.Prime := Fact.out

lemma inv_p_lt_one : (p : ℝ)⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ (by exact_mod_cast (pprime (p := p)).one_lt)

lemma usub (a b : ℤ_[p]) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg]
  simpa using IsUltrametricDist.norm_add_le_max a (-b)

lemma norm_le_inv_of_lt_one {z : ℤ_[p]} (h : ‖z‖ < 1) : ‖z‖ ≤ (p : ℝ)⁻¹ := by
  have := (PadicInt.norm_le_pow_iff_norm_lt_pow_add_one z (-1)).2 (by simpa using h)
  simpa [zpow_neg, zpow_one] using this

lemma toZMod_eq_iff {a b : ℤ_[p]} :
    PadicInt.toZMod a = PadicInt.toZMod b ↔ ‖a - b‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZMod,
    IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]

lemma norm_sub_one {w : ℤ_[p]} (h : ‖w‖ < 1) : ‖w - 1‖ = 1 := by
  refine le_antisymm (PadicInt.norm_le_one _) ?_
  by_contra hlt
  push Not at hlt
  have : ‖w - (w - 1)‖ < 1 := (usub _ _).trans_lt (max_lt h hlt)
  simp at this

lemma p_mul_small (t : ℤ_[p]) : ‖(p : ℤ_[p]) * t‖ < 1 := by
  rw [norm_mul, PadicInt.norm_p]
  calc (p : ℝ)⁻¹ * ‖t‖ ≤ (p : ℝ)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (by positivity)
    _ < 1 := by rw [mul_one]; exact inv_p_lt_one

lemma poly_lip (g : ℤ_[p][X]) (a b : ℤ_[p]) : ‖g.eval a - g.eval b‖ ≤ ‖a - b‖ := by
  obtain ⟨c, hc⟩ := Polynomial.sub_dvd_eval_sub a b g
  rw [hc, norm_mul]
  calc ‖a - b‖ * ‖c‖ ≤ ‖a - b‖ * 1 :=
        mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (norm_nonneg _)
    _ = _ := mul_one _

/-- `T` is approximately affine with multiplier `lam` on the residue disc of `x`. -/
def Aff (T : ℤ_[p] → ℤ_[p]) (x lam : ℤ_[p]) : Prop :=
  ‖T x - x‖ < 1 ∧ ∀ a b : ℤ_[p], ‖a - x‖ < 1 → ‖b - x‖ < 1 →
    ‖T a - T b - lam * (a - b)‖ ≤ (p : ℝ)⁻¹ * ‖a - b‖

lemma Aff.lip {T : ℤ_[p] → ℤ_[p]} {x lam : ℤ_[p]} (h : Aff T x lam) {a b : ℤ_[p]}
    (ha : ‖a - x‖ < 1) (hb : ‖b - x‖ < 1) : ‖T a - T b‖ ≤ ‖a - b‖ := by
  have e : T a - T b = (T a - T b - lam * (a - b)) + lam * (a - b) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · calc _ ≤ (p : ℝ)⁻¹ * ‖a - b‖ := h.2 a b ha hb
      _ ≤ 1 * ‖a - b‖ := mul_le_mul_of_nonneg_right inv_p_lt_one.le (norm_nonneg _)
      _ = _ := one_mul _
  · rw [norm_mul]
    calc _ ≤ 1 * ‖a - b‖ := mul_le_mul_of_nonneg_right (PadicInt.norm_le_one _) (norm_nonneg _)
      _ = _ := one_mul _

lemma Aff.mem {T : ℤ_[p] → ℤ_[p]} {x lam : ℤ_[p]} (h : Aff T x lam) {a : ℤ_[p]}
    (ha : ‖a - x‖ < 1) : ‖T a - x‖ < 1 := by
  have e : T a - x = (T a - T x) + (T x - x) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ h.1)
  exact (h.lip ha (by simp)).trans_lt ha

lemma Aff.comp {T1 T2 : ℤ_[p] → ℤ_[p]} {x l1 l2 : ℤ_[p]} (h1 : Aff T1 x l1)
    (h2 : Aff T2 x l2) : Aff (T2 ∘ T1) x (l2 * l1) := by
  refine ⟨h2.mem h1.1, fun a b ha hb => ?_⟩
  have ha' := h1.mem ha
  have hb' := h1.mem hb
  simp only [Function.comp]
  have e : T2 (T1 a) - T2 (T1 b) - l2 * l1 * (a - b) =
      (T2 (T1 a) - T2 (T1 b) - l2 * (T1 a - T1 b)) + l2 * (T1 a - T1 b - l1 * (a - b)) := by
    ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · calc _ ≤ (p : ℝ)⁻¹ * ‖T1 a - T1 b‖ := h2.2 _ _ ha' hb'
      _ ≤ (p : ℝ)⁻¹ * ‖a - b‖ := mul_le_mul_of_nonneg_left (h1.lip ha hb) (by positivity)
  · rw [norm_mul]
    calc _ ≤ 1 * ((p : ℝ)⁻¹ * ‖a - b‖) :=
          mul_le_mul (PadicInt.norm_le_one _) (h1.2 a b ha hb) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _

lemma aff_id (x : ℤ_[p]) : Aff id x 1 :=
  ⟨by simp, fun a b _ _ => by
    simp only [id, one_mul, sub_self, norm_zero]
    positivity⟩

lemma Aff.iterate {T : ℤ_[p] → ℤ_[p]} {x lam : ℤ_[p]} (h : Aff T x lam) :
    ∀ n : ℕ, Aff T^[n] x (lam ^ n)
  | 0 => by simpa using aff_id x
  | n + 1 => by
      rw [Function.iterate_succ, pow_succ]
      exact h.comp (h.iterate n)

lemma aff_poly (g : ℤ_[p][X]) (x : ℤ_[p]) (hx : ‖g.eval x - x‖ < 1) :
    Aff (fun z => g.eval z) x (g.derivative.eval x) := by
  refine ⟨hx, fun a b ha hb => ?_⟩
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion g b (a - b)
  have hab : ‖a - b‖ < 1 := by
    have e : a - b = (a - x) - (b - x) := by ring
    rw [e]
    exact (usub _ _).trans_lt (max_lt ha hb)
  have e : g.eval a - g.eval b - g.derivative.eval x * (a - b) =
      (g.derivative.eval b - g.derivative.eval x) * (a - b) + k * (a - b) * (a - b) := by
    have : g.eval a = g.eval (b + (a - b)) := by congr 1; ring
    rw [this, hk]
    ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply norm_le_inv_of_lt_one
    exact (poly_lip _ b x).trans_lt hb
  · rw [norm_mul, norm_mul]
    have h1 : ‖k‖ * ‖a - b‖ ≤ (p : ℝ)⁻¹ :=
      (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans
        (norm_le_inv_of_lt_one hab)
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

lemma key1 {T : ℤ_[p] → ℤ_[p]} {x mu : ℤ_[p]} (h : Aff T x mu) (hmu : ‖mu - 1‖ < 1)
    {v : ℕ} (hv : ¬ p ∣ v) (hTv : T^[v] x = x) : T x = x := by
  have hmem : ∀ i, ‖T^[i] x - x‖ < 1 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [Function.iterate_succ_apply']; exact h.mem ih
  have hd0 : ∀ i, ‖T^[i+1] x - T^[i] x‖ ≤ ‖T x - x‖ := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      refine le_trans ?_ ih
      rw [Function.iterate_succ_apply' T (i+1), Function.iterate_succ_apply' T i]
      exact h.lip (h.mem (hmem i)) (hmem i)
  have hstep : ∀ i, ‖(T^[i+1+1] x - T^[i+1] x) - (T^[i+1] x - T^[i] x)‖ ≤
      (p : ℝ)⁻¹ * ‖T x - x‖ := by
    intro i
    have e2 : T^[i+1+1] x = T (T^[i+1] x) := Function.iterate_succ_apply' T (i+1) x
    have e1 : T^[i+1] x = T (T^[i] x) := Function.iterate_succ_apply' T i x
    have hab : ‖T^[i+1] x - T^[i] x‖ ≤ ‖T x - x‖ := hd0 i
    have hamem : ‖T^[i+1] x - x‖ < 1 := hmem (i+1)
    have hbmem : ‖T^[i] x - x‖ < 1 := hmem i
    rw [e2]
    generalize T^[i+1] x = a at e1 hab hamem
    generalize T^[i] x = b at e1 hab hbmem
    have e : T a - a - (a - b) = (T a - T b - mu * (a - b)) + (mu - 1) * (a - b) := by
      rw [e1]; ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact (h.2 a b hamem hbmem).trans (mul_le_mul_of_nonneg_left hab (by positivity))
    · rw [norm_mul]
      exact mul_le_mul (norm_le_inv_of_lt_one hmu) hab (norm_nonneg _) (by positivity)
  have hacc : ∀ i, ‖(T^[i+1] x - T^[i] x) - (T x - x)‖ ≤ (p : ℝ)⁻¹ * ‖T x - x‖ := by
    intro i
    induction i with
    | zero =>
      simp only [zero_add, Function.iterate_one, Function.iterate_zero_apply, sub_self,
        norm_zero]
      positivity
    | succ i ih =>
      have e : (T^[i+1+1] x - T^[i+1] x) - (T x - x) =
          ((T^[i+1+1] x - T^[i+1] x) - (T^[i+1] x - T^[i] x)) +
            ((T^[i+1] x - T^[i] x) - (T x - x)) := by ring
      rw [e]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hstep i) ih)
  have hsum : ∑ i ∈ Finset.range v, (T^[i+1] x - T^[i] x) = 0 := by
    have := Finset.sum_range_sub (fun i => T^[i] x) v
    rw [this, hTv]
    simp
  have hsum2 : ∑ i ∈ Finset.range v, ((T^[i+1] x - T^[i] x) - (T x - x)) =
      -((v : ℤ_[p]) * (T x - x)) := by
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hle : ‖(v : ℤ_[p]) * (T x - x)‖ ≤ (p : ℝ)⁻¹ * ‖T x - x‖ := by
    rw [← norm_neg, ← hsum2]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
      (fun i _ => hacc i)
  have hv1 : ‖(v : ℤ_[p])‖ = 1 := by
    refine le_antisymm (PadicInt.norm_le_one _) ?_
    by_contra hlt
    push Not at hlt
    apply hv
    have := (toZMod_eq_iff (a := (v : ℤ_[p])) (b := 0)).2 (by simpa using hlt)
    rw [map_natCast, map_zero] at this
    exact (ZMod.natCast_eq_zero_iff v p).1 this
  rw [norm_mul, hv1, one_mul] at hle
  by_contra hne
  have hpos : 0 < ‖T x - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have := mul_lt_of_lt_one_left hpos (inv_p_lt_one (p := p))
  linarith

lemma key {T : ℤ_[p] → ℤ_[p]} {x lam : ℤ_[p]} (h : Aff T x lam) {N : ℕ} (hN : 0 < N)
    (hTN : T^[N] x = x) :
    ∃ s e : ℕ, s ∣ (p - 1) ∧ Function.minimalPeriod T x = s * p ^ e := by
  have hper : Function.IsPeriodicPt T N x := hTN
  obtain ⟨M, hM⟩ : ∃ M, Function.minimalPeriod T x = M := ⟨_, rfl⟩
  have hMpos : 0 < M := hM ▸ hper.minimalPeriod_pos hN
  have hTM : T^[M] x = x := hM ▸ Function.iterate_minimalPeriod
  rw [hM]
  by_cases hfix : T x = x
  · refine ⟨1, 0, one_dvd _, ?_⟩
    rw [← hM, Function.minimalPeriod_eq_one_iff_isFixedPt.2 hfix]
    simp
  have hAM := h.iterate M
  have hlamM : ‖lam ^ M - 1‖ < 1 := by
    have h1 := hAM.2 (T x) x h.1 (by simp)
    have e1 : T^[M] (T x) = T x := by
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hTM]
    rw [e1, hTM] at h1
    have e2 : T x - x - lam ^ M * (T x - x) = -((lam ^ M - 1) * (T x - x)) := by ring
    rw [e2, norm_neg, norm_mul] at h1
    have hpos : 0 < ‖T x - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hfix)
    have : ‖lam ^ M - 1‖ ≤ (p : ℝ)⁻¹ := le_of_mul_le_mul_right h1 hpos
    exact this.trans_lt inv_p_lt_one
  have hres : (PadicInt.toZMod lam) ^ M = 1 := by
    have := (toZMod_eq_iff (a := lam ^ M) (b := 1)).2 hlamM
    simpa using this
  obtain ⟨s, hs⟩ : ∃ s, s = orderOf (PadicInt.toZMod lam) := ⟨_, rfl⟩
  have hsM : s ∣ M := hs ▸ orderOf_dvd_of_pow_eq_one hres
  have hne : PadicInt.toZMod lam ≠ 0 := by
    intro h0
    rw [h0, zero_pow hMpos.ne'] at hres
    exact zero_ne_one hres
  have hsp : s ∣ p - 1 := hs ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hne)
  have hp2 := (pprime (p := p)).two_le
  have hspos : 0 < s := Nat.pos_of_dvd_of_pos hsp (by omega)
  have hpow : (PadicInt.toZMod lam) ^ s = 1 := by rw [hs]; exact pow_orderOf_eq_one _
  obtain ⟨u, hu⟩ := hsM
  have hupos : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hu
    omega
  obtain ⟨e, v, hpv, huv⟩ := Nat.exists_eq_pow_mul_and_not_dvd hupos p (pprime (p := p)).ne_one
  have hmu : ‖lam ^ (s * p ^ e) - 1‖ < 1 := by
    apply toZMod_eq_iff.1
    rw [map_pow, map_one, pow_mul, hpow, one_pow]
  have hA2 := h.iterate (s * p ^ e)
  have hsv : s * p ^ e * v = M := by rw [hu, huv]; ring
  have hfix2 : (T^[s * p ^ e])^[v] x = x := by
    rw [← Function.iterate_mul, hsv, hTM]
  have hfx := key1 hA2 hmu hpv hfix2
  have hdvd : M ∣ s * p ^ e := by
    rw [← hM]
    exact Function.IsPeriodicPt.minimalPeriod_dvd (f := T) (n := s * p ^ e) hfx
  have hv1 : v = 1 := by
    rw [← hsv] at hdvd
    have h' : s * p ^ e * v ∣ s * p ^ e * 1 := by rwa [mul_one]
    exact Nat.dvd_one.1 ((Nat.mul_dvd_mul_iff_left
      (Nat.mul_pos hspos (pow_pos (pprime (p := p)).pos e))).1 h')
  exact ⟨s, e, hsp, by rw [← hsv, hv1, mul_one]⟩

lemma part1 (f : ℤ_[p][X]) (x : ℤ_[p]) (n : ℕ)
    (hn : IsMinimalPeriod (fun z => f.eval z) x n) :
    ∃ r s e : ℕ, 1 ≤ r ∧ r ≤ p ∧ s ∣ (p - 1) ∧ n = r * s * p ^ e := by
  have : NeZero p := ⟨(pprime (p := p)).ne_zero⟩
  obtain ⟨hn1, hnx, hmin⟩ := hn
  have hMP : Function.minimalPeriod (fun z => f.eval z) x = n := by
    have hper : Function.IsPeriodicPt (fun z => f.eval z) n x := hnx
    have hle := hper.minimalPeriod_le (by omega)
    have hpos := hper.minimalPeriod_pos (by omega)
    by_contra hne
    exact hmin _ hpos (lt_of_le_of_ne hle hne) Function.iterate_minimalPeriod
  let φ := (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
  let G : ZMod p → ZMod p := fun c => (f.map φ).eval c
  have hsc : Function.Semiconj φ (fun z => f.eval z) G := by
    intro z
    show φ (f.eval z) = (f.map φ).eval (φ z)
    rw [Polynomial.eval_map, Polynomial.eval₂_hom]
  have hiter : ∀ i, φ ((fun z => f.eval z)^[i] x) = G^[i] (φ x) :=
    fun i => (hsc.iterate_right i) x
  obtain ⟨r, hr⟩ : ∃ r, Function.minimalPeriod G (φ x) = r := ⟨_, rfl⟩
  have hGn : Function.IsPeriodicPt G n (φ x) := by
    show G^[n] (φ x) = φ x
    rw [← hiter, hnx]
  have hrdvd : r ∣ n := hr ▸ hGn.minimalPeriod_dvd
  have hrpos : 0 < r := hr ▸ hGn.minimalPeriod_pos (by omega)
  have hrp : r ≤ p := by
    have : Function.minimalPeriod G (φ x) ≤ Fintype.card (ZMod p) :=
      Function.minimalPeriod_le_card
    rw [ZMod.card, hr] at this
    exact this
  let g : ℤ_[p][X] := f.comp^[r] X
  have hg : ∀ z, g.eval z = (fun z => f.eval z)^[r] z := by
    intro z
    simp only [g]
    rw [Polynomial.iterate_comp_eval, Polynomial.eval_X]
  have hTx : ‖(fun z => f.eval z)^[r] x - x‖ < 1 := by
    apply toZMod_eq_iff.1
    show φ ((fun z => f.eval z)^[r] x) = φ x
    rw [hiter, ← hr]
    exact Function.iterate_minimalPeriod
  have hA : Aff ((fun z => f.eval z)^[r]) x (g.derivative.eval x) := by
    have := aff_poly g x (by rw [hg]; exact hTx)
    have e : (fun z => g.eval z) = (fun z => f.eval z)^[r] := funext hg
    rwa [e] at this
  obtain ⟨s, e, hs, hm⟩ := key hA (N := n / r)
    (Nat.div_pos (Nat.le_of_dvd (by omega) hrdvd) hrpos) (by
      rw [← Function.iterate_mul, Nat.mul_div_cancel' hrdvd]; exact hnx)
  have hm2 : Function.minimalPeriod ((fun z => f.eval z)^[r]) x = n / r := by
    rw [Function.minimalPeriod_iterate_eq_div_gcd hrpos.ne', hMP, Nat.gcd_eq_right hrdvd]
  refine ⟨r, s, e, hrpos, hrp, hs, ?_⟩
  rw [hm2] at hm
  obtain ⟨c, hc⟩ := hrdvd
  rw [hc, Nat.mul_div_cancel_left _ hrpos] at hm
  rw [hc, hm, mul_assoc]

lemma part2 (q : ℕ) (hq : q.Prime) (hpq : p < q) (f : ℤ_[p][X]) (x : ℤ_[p]) :
    ¬ IsMinimalPeriod (fun z => f.eval z) x q := by
  intro h
  obtain ⟨r, s, e, hr1, hrp, hs, hq'⟩ := part1 f x q h
  have hp2 := (pprime (p := p)).two_le
  have hsle : s ≤ p - 1 := Nat.le_of_dvd (by omega) hs
  have hr : r = 1 := by
    rcases (Nat.dvd_prime hq).1 (⟨s * p ^ e, by rw [hq', mul_assoc]⟩ : r ∣ q) with h | h
    · exact h
    · omega
  have hs1 : s = 1 := by
    rcases (Nat.dvd_prime hq).1 (⟨r * p ^ e, by rw [hq']; ring⟩ : s ∣ q) with h | h
    · exact h
    · omega
  have he : e = 0 := by
    by_contra he
    have hpq' : p ∣ q := dvd_trans (dvd_pow_self p he) ⟨r * s, by rw [hq']; ring⟩
    rcases (Nat.dvd_prime hq).1 hpq' with h | h
    · omega
    · omega
  rw [hr, hs1, he] at hq'
  simp at hq'
  rw [hq'] at hq
  exact Nat.not_prime_one hq

lemma cm_iff (z y : ℤ_[p]) :
    chaoticMap p (z : ℚ_[p]) = (y : ℚ_[p]) ↔ z ^ p - z = (p : ℤ_[p]) * y := by
  unfold chaoticMap
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (pprime (p := p)).ne_zero
  rw [div_eq_iff hp0]
  constructor
  · intro h
    apply PadicInt.ext
    push_cast
    rw [h]
    ring
  · intro h
    have := congrArg (fun w : ℤ_[p] => (w : ℚ_[p])) h
    push_cast at this
    rw [this]
    ring

lemma fermat_norm (z y : ℤ_[p]) : ‖z ^ p - z - (p : ℤ_[p]) * y‖ < 1 := by
  have := (toZMod_eq_iff (a := z ^ p - z - (p : ℤ_[p]) * y) (b := 0)).1 (by
    rw [map_sub, map_sub, map_mul, map_pow, map_natCast, ZMod.natCast_self, zero_mul,
      sub_zero, ZMod.pow_card, sub_self, map_zero])
  simpa using this

lemma branch (a y : ℤ_[p]) :
    ∃! z : ℤ_[p], chaoticMap p (z : ℚ_[p]) = (y : ℚ_[p]) ∧ ‖z - a‖ < 1 := by
  let P : ℤ_[p][X] := X ^ p - X - C ((p : ℤ_[p]) * y)
  have hev : ∀ z : ℤ_[p], Polynomial.aeval z P = z ^ p - z - (p : ℤ_[p]) * y := by
    intro z
    simp [P]
  have hder : ∀ z : ℤ_[p], Polynomial.aeval z (Polynomial.derivative P) =
      (p : ℤ_[p]) * z ^ (p - 1) - 1 := by
    intro z
    simp [P, Polynomial.derivative_X_pow]
  have hd1 : ∀ z : ℤ_[p], ‖Polynomial.aeval z (Polynomial.derivative P)‖ = 1 := by
    intro z
    rw [hder]
    exact norm_sub_one (p_mul_small _)
  have hnorm : ‖Polynomial.aeval a P‖ < ‖Polynomial.aeval a (Polynomial.derivative P)‖ ^ 2 := by
    rw [hd1, hev, one_pow]
    exact fermat_norm a y
  obtain ⟨z, hz0, hza, -, huniq⟩ := hensels_lemma (R := ℤ_[p]) (F := P) (a := a) hnorm
  rw [hd1] at hza huniq
  refine ⟨z, ⟨(cm_iff z y).2 ?_, hza⟩, ?_⟩
  · rw [hev] at hz0
    exact sub_eq_zero.1 hz0
  · rintro z' ⟨h1, h2⟩
    apply huniq z' _ h2
    rw [hev, (cm_iff z' y).1 h1, sub_self]

lemma contr (z₁ z₂ y₁ y₂ : ℤ_[p]) (h : ‖z₁ - z₂‖ < 1)
    (h1 : chaoticMap p (z₁ : ℚ_[p]) = (y₁ : ℚ_[p]))
    (h2 : chaoticMap p (z₂ : ℚ_[p]) = (y₂ : ℚ_[p])) :
    ‖z₁ - z₂‖ = (p : ℝ)⁻¹ * ‖y₁ - y₂‖ := by
  rw [cm_iff] at h1 h2
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion (X ^ p - X : ℤ_[p][X]) z₂ (z₁ - z₂)
  rw [show z₂ + (z₁ - z₂) = z₁ by ring] at hk
  simp only [eval_sub, eval_pow, eval_X, derivative_sub, derivative_X_pow, derivative_X,
    eval_mul, eval_C, eval_one] at hk
  have e : (p : ℤ_[p]) * (y₁ - y₂) =
      (z₁ - z₂) * ((p : ℤ_[p]) * z₂ ^ (p - 1) + k * (z₁ - z₂) - 1) := by
    linear_combination -h1 + h2 + hk
  have hw : ‖(p : ℤ_[p]) * z₂ ^ (p - 1) + k * (z₁ - z₂)‖ < 1 := by
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (p_mul_small _) ?_)
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)) h
  have := congrArg norm e
  rw [norm_mul, norm_mul, norm_sub_one hw, PadicInt.norm_p, mul_one] at this
  exact this.symm

noncomputable def br (a y : ℤ_[p]) : ℤ_[p] := Classical.choose (branch a y).exists

lemma br_spec (a y : ℤ_[p]) :
    chaoticMap p (br a y : ℚ_[p]) = (y : ℚ_[p]) ∧ ‖br a y - a‖ < 1 :=
  Classical.choose_spec (branch a y).exists

lemma part4 (k : ℕ) (hk : 1 ≤ k) :
    ∃ z : ℤ_[p], IsMinimalPeriod (chaoticMap p) (z : ℚ_[p]) k ∧
      ∀ j : ℕ, ∃ w : ℤ_[p], (chaoticMap p)^[j] (z : ℚ_[p]) = (w : ℚ_[p]) := by
  obtain ⟨K, hK⟩ : ∃ K : NNReal, K = (p : NNReal)⁻¹ := ⟨_, rfl⟩
  have hKr : (K : ℝ) = (p : ℝ)⁻¹ := by simp [hK]
  have hK1 : K < 1 := by
    rw [hK]
    apply inv_lt_one_of_one_lt₀
    exact_mod_cast (pprime (p := p)).one_lt
  have hlip : ∀ a : ℤ_[p], LipschitzWith K (br a) := by
    intro a
    apply LipschitzWith.of_dist_le_mul
    intro y₁ y₂
    rw [dist_eq_norm, dist_eq_norm, hKr]
    have h1 := br_spec a y₁
    have h2 := br_spec a y₂
    have hlt : ‖br a y₁ - br a y₂‖ < 1 := by
      have e : br a y₁ - br a y₂ = (br a y₁ - a) - (br a y₂ - a) := by ring
      rw [e]
      exact (usub _ _).trans_lt (max_lt h1.2 h2.2)
    exact (contr _ _ _ _ hlt h1.1 h2.1).le
  let G : ℤ_[p] → ℤ_[p] := br 1 ∘ (br 0)^[k-1]
  have hG : ContractingWith (K ^ k) G := by
    refine ⟨pow_lt_one₀ (by positivity) hK1 (by omega), ?_⟩
    have := (hlip 1).comp ((hlip 0).iterate (k-1))
    rw [← pow_succ'] at this
    rwa [show k - 1 + 1 = k by omega] at this
  obtain ⟨z, hzdef⟩ : ∃ z, z = ContractingWith.fixedPoint G hG := ⟨_, rfl⟩
  have hz : G z = z := by rw [hzdef]; exact hG.fixedPoint_isFixedPt
  have hit : ∀ (i : ℕ) (w : ℤ_[p]),
      (chaoticMap p)^[i] ((((br 0)^[i] w : ℤ_[p])) : ℚ_[p]) = (w : ℚ_[p]) := by
    intro i
    induction i with
    | zero => intro w; simp
    | succ i ih =>
      intro w
      rw [Function.iterate_succ_apply (chaoticMap p), Function.iterate_succ_apply' (br 0),
        (br_spec 0 _).1, ih]
  have hz1 : ‖z - 1‖ < 1 := by
    have := (br_spec 1 ((br 0)^[k-1] z)).2
    have e : br 1 ((br 0)^[k-1] z) = G z := rfl
    rwa [e, hz] at this
  have hfz : chaoticMap p (z : ℚ_[p]) = (((br 0)^[k-1] z : ℤ_[p]) : ℚ_[p]) := by
    have := (br_spec 1 ((br 0)^[k-1] z)).1
    have e : br 1 ((br 0)^[k-1] z) = G z := rfl
    rwa [e, hz] at this
  have horb : ∀ m, 1 ≤ m → m ≤ k →
      (chaoticMap p)^[m] (z : ℚ_[p]) = (((br 0)^[k-m] z : ℤ_[p]) : ℚ_[p]) := by
    intro m hm1 hmk
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    rw [Function.iterate_succ_apply, hfz]
    have e : k - 1 = j + (k - (j + 1)) := by omega
    rw [e, Function.iterate_add_apply, hit]
  refine ⟨z, ⟨hk, ?_, ?_⟩, ?_⟩
  · rw [horb k hk le_rfl, Nat.sub_self, Function.iterate_zero_apply]
  · intro m hm1 hmk heq
    rw [horb m hm1 hmk.le] at heq
    have heq' : (br 0)^[k-m] z = z := PadicInt.ext heq
    obtain ⟨j, hj⟩ : ∃ j, k - m = j + 1 := ⟨k - m - 1, by omega⟩
    rw [hj, Function.iterate_succ_apply'] at heq'
    have h0 := (br_spec 0 ((br 0)^[j] z)).2
    rw [heq'] at h0
    have : ‖(1 : ℤ_[p])‖ < 1 := by
      have e : (1 : ℤ_[p]) = (z - 0) - (z - 1) := by ring
      rw [e]
      exact (usub _ _).trans_lt (max_lt h0 hz1)
    simp at this
  · intro j
    induction j with
    | zero => exact ⟨z, rfl⟩
    | succ j ih =>
      obtain ⟨w, hw⟩ := ih
      obtain ⟨c, hc⟩ := (PadicInt.norm_lt_one_iff_dvd (w ^ p - w)).1
        (by simpa using fermat_norm w 0)
      exact ⟨c, by rw [Function.iterate_succ_apply', hw, cm_iff]; exact hc⟩

end OMA.P_mo_143201

theorem OMA.solution : type_of% @OMA.S_mo_143201.main := by
  refine ⟨fun p _ f x n h => OMA.P_mo_143201.part1 f x n h,
    fun p q _ hq hpq f x => OMA.P_mo_143201.part2 q hq hpq f x,
    fun p _ => ⟨fun a y => OMA.P_mo_143201.branch _ y,
      fun z₁ z₂ y₁ y₂ h h1 h2 => OMA.P_mo_143201.contr z₁ z₂ y₁ y₂ h h1 h2⟩,
    fun p _ k hk => OMA.P_mo_143201.part4 k hk⟩
