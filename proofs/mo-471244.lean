import OMAStatements.S_mo_471244
import Mathlib

namespace OMA_H_S
open OMA.S_mo_471244

def ext {r : ℕ} (v : Fin r → ℝ) (n : ℕ) : ℝ := if h : n < r then v ⟨n, h⟩ else 0

lemma sos (f c : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (-(c i) * f i ^ 2) + 2 * ∑ i ∈ Finset.range n, f i * f (i+1)
    = -(∑ i ∈ Finset.range n, (c i - 2) * f i ^ 2) - ∑ i ∈ Finset.range n, (f i - f (i+1))^2
      - f 0 ^ 2 + f n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    linear_combination ih

lemma quad {r : ℕ} (b : Fin r → ℕ) (v : Fin r → ℝ) :
    hjQuad b v = ∑ i : Fin r, (-(b i : ℝ) * v i ^ 2) + 2 * ∑ i : Fin r, v i * ext v (i.1+1) := by
  have key : ∀ i j : Fin r, v i * hjMatrix b i j * v j =
      (if i = j then -(b i : ℝ) * v i ^ 2 else 0) + (if i.1 + 1 = j.1 then v i * v j else 0)
      + (if j.1 + 1 = i.1 then v j * v i else 0) := by
    intro i j
    unfold hjMatrix
    simp only [Matrix.of_apply]
    by_cases h : i = j
    · subst h
      simp
      ring
    · have h' : i.1 ≠ j.1 := fun e => h (Fin.ext e)
      by_cases h1 : i.1 + 1 = j.1
      · have h2 : ¬ j.1 + 1 = i.1 := by omega
        simp [h, h1, h2]
      · by_cases h2 : j.1 + 1 = i.1
        · simp [h, h1, h2]; ring
        · simp [h, h1, h2]
  have nb : ∀ i : Fin r, (∑ j : Fin r, if i.1 + 1 = j.1 then v i * v j else 0) = v i * ext v (i.1+1) := by
    intro i
    unfold ext
    split_ifs with h
    · rw [Finset.sum_eq_single (⟨i.1+1, h⟩ : Fin r)]
      · simp
      · intro j _ hj
        rw [if_neg]
        intro e
        exact hj (Fin.ext e.symm)
      · simp
    · rw [mul_zero]
      apply Finset.sum_eq_zero
      intro j _
      rw [if_neg]
      have := j.2
      omega
  unfold hjQuad
  simp only [key, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j : Fin r => if j.1 + 1 = i.1 then v j * v i else 0)]
  simp only [nb, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

lemma neg {r : ℕ} (b : Fin r → ℕ) (hb : ∀ i, 2 ≤ b i) (v : Fin r → ℝ) :
    hjQuad b v ≤ 0 ∧ (hjQuad b v = 0 → v = 0) := by
  let c : ℕ → ℝ := fun n => if h : n < r then (b ⟨n, h⟩ : ℝ) else 2
  have e : hjQuad b v = ∑ i ∈ Finset.range r, (-(c i) * ext v i ^ 2)
      + 2 * ∑ i ∈ Finset.range r, ext v i * ext v (i+1) := by
    rw [quad, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
    simp [c, ext]
  have hr : ext v r = 0 := by simp [ext]
  rw [sos, hr] at e
  have h1 : 0 ≤ ∑ i ∈ Finset.range r, (c i - 2) * ext v i ^ 2 := by
    apply Finset.sum_nonneg
    intro i hi
    have hi' := Finset.mem_range.1 hi
    have : (2:ℝ) ≤ c i := by
      simp only [c, dif_pos hi']
      exact_mod_cast hb _
    exact mul_nonneg (by linarith) (sq_nonneg _)
  have h2 : 0 ≤ ∑ i ∈ Finset.range r, (ext v i - ext v (i+1))^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h3 := sq_nonneg (ext v 0)
  refine ⟨by nlinarith, fun h => ?_⟩
  have z2 : ∑ i ∈ Finset.range r, (ext v i - ext v (i+1))^2 = 0 := by nlinarith
  have z3 : ext v 0 = 0 := by
    have : ext v 0 ^ 2 = 0 := by nlinarith
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at z2
  have all : ∀ n, n < r → ext v n = 0 := by
    intro n
    induction n with
    | zero => intro _; exact z3
    | succ n ih =>
      intro hn
      have := z2 n (Finset.mem_range.2 (by omega))
      have := pow_eq_zero_iff (two_ne_zero) |>.1 this
      have := ih (by omega)
      linarith
  funext i
  have := all i.1 i.2
  simpa [ext] using this

end OMA_H_S

open OMA.S_mo_471244 in
theorem OMA.solution : type_of% @OMA.S_mo_471244.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d hd
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 4 := ⟨d - 4, by omega⟩
    have h2 : 2 * fermatGenus (k+4) = (k+3) * (k+2) := by
      unfold fermatGenus
      have : 2 ∣ (k+3) * (k+2) := by
        have := (Nat.even_mul_succ_self (k+2)).two_dvd
        rwa [mul_comm] at this
      exact Nat.mul_div_cancel' this
    constructor
    · have : 6 ≤ (k+3)*(k+2) := Nat.mul_le_mul (by omega : 3 ≤ k+3) (by omega : 2 ≤ k+2)
      omega
    · have : (2:ℤ) * (fermatGenus (k+4) : ℤ) = ((k:ℤ)+3) * ((k:ℤ)+2) := by exact_mod_cast h2
      rw [this]
      push_cast
      ring
  · intro K _ _ d hd ζ hζ
    have : NeZero d := ⟨by omega⟩
    have hz : ζ ≠ 0 := hζ.ne_zero (by omega)
    have pw : ∀ a : ZMod d, ζ ^ a.val = 1 → a = 0 := by
      intro a ha
      have := (hζ.pow_eq_one_iff_dvd _).1 ha
      have := Nat.eq_zero_of_dvd_of_lt this (ZMod.val_lt a)
      exact (ZMod.val_eq_zero a).1 this
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro g hg
      have mk : ∀ x y z : K, x^d + y^d + z^d = 0 → x ≠ 0 → y ≠ 0 → z ≠ 0 → g = 0 := by
        intro x y z h hx hy hz'
        obtain ⟨c, hc⟩ := hg ⟨![x,y,z], by simpa using h, Or.inl (by simpa using hx)⟩
        have c0 := hc 0
        have c1 := hc 1
        have c2 := hc 2
        simp [fermatAct] at c0 c1 c2
        have hc1 : (c:K) = 1 := by
          have : (1:K) * z = c * z := by rw [one_mul]; exact c2
          exact (mul_right_cancel₀ hz' this).symm
        try simp only [hc1, one_mul] at c0 c1
        have a := pw g.1 (c0.resolve_right hx)
        have b := pw g.2 (c1.resolve_right hy)
        exact Prod.ext a b
      have ex : ∃ x y : K, x ≠ 0 ∧ y ≠ 0 ∧ x^d + y^d + 1 = 0 := by
        by_cases h2 : ((1:K) + 1) = 0
        · -- characteristic two
          have h3 : ζ ≠ 1 := hζ.ne_one (by omega)
          have hs : (1:K) + ζ ≠ 0 := by
            intro h
            apply h3
            linear_combination h - h2
          obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (ζ : K) (show 0 < d by omega)
          obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (-1 - ζ : K) (show 0 < d by omega)
          refine ⟨x, y, ?_, ?_, by rw [hx, hy]; ring⟩
          · intro h
            rw [h, zero_pow (by omega)] at hx
            exact hz hx.symm
          · intro h
            rw [h, zero_pow (by omega)] at hy
            apply hs
            linear_combination hy
        · obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (-1 - 1 : K) (show 0 < d by omega)
          refine ⟨1, y, one_ne_zero, ?_, by rw [hy, one_pow]; ring⟩
          intro h
          rw [h, zero_pow (by omega)] at hy
          apply h2
          linear_combination hy
      obtain ⟨x, y, hx, hy, h⟩ := ex
      exact mk x y 1 (by rwa [one_pow]) hx hy one_ne_zero
    · intro g p
      have e : ∀ (n : ℕ) (x : K), (ζ ^ n * x)^d = x^d := by
        intro n x
        rw [mul_pow, ← pow_mul, mul_comm n, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
      funext i
      fin_cases i <;> simp [fermatQuot, fermatAct, e]
    · intro p
      simpa [fermatQuot] using p.2.1
    · intro p q hp hq ⟨c, hc⟩
      have c0 := hc 0
      have c1 := hc 1
      have c2 := hc 2
      simp [fermatQuot] at c0 c1 c2
      set u : K := p.1 2 / q.1 2 with hu
      have hu0 : u ≠ 0 := div_ne_zero hp hq
      have hcu : (c:K) = u^d := by
        rw [hu, div_pow, c2, mul_div_cancel_right₀ _ (pow_ne_zero _ hq)]
      have root : ∀ x y : K, x^d = (c:K) * y^d → ∃ a : ZMod d, ζ ^ a.val * y = u⁻¹ * x := by
        intro x y h
        by_cases hy : y = 0
        · subst hy
          rw [zero_pow (by omega), mul_zero] at h
          have := pow_eq_zero_iff (by omega : d ≠ 0) |>.1 h
          exact ⟨0, by simp [this]⟩
        · have : (u⁻¹ * x / y)^d = 1 := by
            rw [div_pow, mul_pow, inv_pow, h, hcu, ← mul_assoc,
              inv_mul_cancel₀ (pow_ne_zero _ hu0), one_mul, div_self (pow_ne_zero _ hy)]
          obtain ⟨i, hi, e⟩ := hζ.eq_pow_of_pow_eq_one this
          refine ⟨(i : ZMod d), ?_⟩
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi, e, div_mul_cancel₀ _ hy]
      obtain ⟨a, ha⟩ := root _ _ c0
      obtain ⟨b, hb⟩ := root _ _ c1
      refine ⟨(a,b), Units.mk0 u⁻¹ (inv_ne_zero hu0), fun i => ?_⟩
      fin_cases i
      · simpa [fermatAct] using ha
      · simpa [fermatAct] using hb
      · simp [fermatAct, hu]
        field_simp
  · intro r b _ hb
    have q0 : hjQuad b 0 = 0 := by simp [hjQuad]
    refine ⟨fun v => (OMA_H_S.neg b hb v).1, fun v => ⟨(OMA_H_S.neg b hb v).2, fun h => h ▸ q0⟩, ?_, ?_⟩
    · intro hdet
      obtain ⟨v, hv, h⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
      apply hv
      apply (OMA_H_S.neg b hb v).2
      have : hjQuad b v = ∑ i, v i * (hjMatrix b).mulVec v i := by
        unfold hjQuad
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
      rw [this, h]
      simp
    · intro i
      have : (2:ℝ) ≤ b i := by exact_mod_cast hb i
      simp [hjMatrix]
      have := hb i
      omega
  · norm_num
  · intro a b
    refine ⟨⟨fun h => ?_, fun h x y hx hy => ?_⟩, fun g hg => by omega⟩
    · have h1 := h 0 1 le_rfl zero_le_one
      have h2 := h 1 0 zero_le_one le_rfl
      simp [fiberForm] at h1 h2
      exact ⟨h1, h2⟩
    · unfold fiberForm
      exact add_nonneg (mul_nonneg h.1 hy) (mul_nonneg h.2 hx)
