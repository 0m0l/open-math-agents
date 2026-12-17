import OMAReductions.R_mo_244828_R1
import Mathlib

namespace OMA.P244828

open OMA.S_mo_244828 Filter Topology
open scoped Matrix

abbrev Pt := Fin 3 → ℤ

/-! ### Part 1: character sums -/

theorem zmod2_cases (s : ZMod 2) : s = 0 ∨ s = 1 := by
  fin_cases s
  · left; rfl
  · right; rfl

theorem signBit_add_one (s : ZMod 2) : signBit (s + 1) = - signBit s := by
  rcases zmod2_cases s with rfl | rfl
  · have : ((0 : ZMod 2) + 1) = 1 := by decide
    rw [this]; unfold signBit; norm_num
  · have : ((1 : ZMod 2) + 1) = 0 := by decide
    rw [this]; unfold signBit; norm_num

theorem char_sum {ι : Type} [Fintype ι] [DecidableEq ι] (r : ι → ZMod 2) (hr : r ≠ 0) :
    (∑ b : ι → ZMod 2, signBit (∑ y, r y * b y)) = 0 := by
  obtain ⟨y0, hy0⟩ : ∃ y0, r y0 ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hr (funext hc)
  have hr1 : r y0 = 1 := by
    rcases zmod2_cases (r y0) with h | h
    · exact absurd h hy0
    · exact h
  set S := ∑ b : ι → ZMod 2, signBit (∑ y, r y * b y) with hS
  have hshift : ∀ b : ι → ZMod 2,
      (∑ y, r y * ((b + Pi.single y0 (1 : ZMod 2) : ι → ZMod 2)) y) = (∑ y, r y * b y) + 1 := by
    intro b
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single y0]
    · simp [hr1]
    · intro y _ hy
      simp [Pi.single_apply, hy]
    · intro h; exact absurd (Finset.mem_univ y0) h
  have h2 : S = -S := by
    have := Equiv.sum_comp (Equiv.addRight (Pi.single y0 (1 : ZMod 2) : ι → ZMod 2))
      (fun b => signBit (∑ y, r y * b y))
    simp only [Equiv.coe_addRight] at this
    calc S = ∑ b : ι → ZMod 2, signBit (∑ y, r y * ((b + Pi.single y0 (1 : ZMod 2) : ι → ZMod 2)) y) := by
          rw [hS, this]
      _ = ∑ b : ι → ZMod 2, -signBit (∑ y, r y * b y) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [hshift, signBit_add_one]
      _ = -S := by rw [Finset.sum_neg_distrib]
  linarith

theorem part1 {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (ZMod 2)) (i : ι)
    [Decidable (M i = 0)] :
    (if M i = 0 then (1 : ℝ) else 0) =
      (∑ b : ι → ZMod 2, signBit ((M *ᵥ b) i)) / (Fintype.card (ι → ZMod 2) : ℝ) := by
  have hmv : ∀ b : ι → ZMod 2, (M *ᵥ b) i = ∑ y, M i y * b y := fun b => rfl
  simp only [hmv]
  have hc : (Fintype.card (ι → ZMod 2) : ℝ) ≠ 0 := by
    have : 0 < Fintype.card (ι → ZMod 2) := Fintype.card_pos
    exact_mod_cast this.ne'
  split_ifs with h
  · have : ∀ b : ι → ZMod 2, signBit (∑ y, M i y * b y) = 1 := by
      intro b
      have : (∑ y, M i y * b y) = 0 := by
        refine Finset.sum_eq_zero fun y _ => ?_
        rw [show M i y = 0 from congrFun h y, zero_mul]
      rw [this]; unfold signBit; simp
    simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact (div_self hc).symm
  · rw [char_sum (M i) h, zero_div]

/-! ### Part 2 -/

theorem part2 (p : ℝ) (l r : ZMod 2) :
    (∑ a : Fin 3, weight p a * (if backwardBit a l r = 1 then 1 else 0)) =
      if l = 0 ∧ r = 0 then 0 else if l = r then 1-p else (1+p)/2 := by
  have h11 : ((1 : ZMod 2) + 1) = 0 := by decide
  have h10 : ((1 : ZMod 2)) ≠ 0 := by decide
  rcases zmod2_cases l with rfl | rfl <;> rcases zmod2_cases r with rfl | rfl <;>
    simp [Fin.sum_univ_three, weight, backwardBit, h11, h10] <;> ring

/-! ### Part 3 -/

noncomputable def Q (p : ℝ) (n : ℕ) (y : Pt) : ℝ := if y = 0 then 0 else avoid p n y

theorem avoid_zero (p : ℝ) (x : Pt) : avoid p 0 x = 1 := rfl

theorem avoid_succ (p : ℝ) (n : ℕ) (x : Pt) : avoid p (n+1) x =
    (∑ k : Fin 3, ((1-p)/2 * (Q p n (x + Pi.single k 1) + Q p n (x - Pi.single k 1)) +
      p * Q p n (x + Pi.single k 1) * Q p n (x - Pi.single k 1))) / 3 := rfl

theorem phi_le_one {p a b : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : (1-p)/2*(a+b) + p*a*b ≤ 1 := by
  nlinarith [mul_le_mul ha1 hb1 hb0 zero_le_one]

theorem phi_nonneg {p a b : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) :
    0 ≤ (1-p)/2*(a+b) + p*a*b := by
  have := mul_nonneg ha0 hb0
  have : 0 ≤ (1-p)/2*(a+b) := mul_nonneg (by linarith) (by linarith)
  nlinarith

theorem phi_mono {p a b a' b' : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (haa : a ≤ a') (hbb : b ≤ b') :
    (1-p)/2*(a+b) + p*a*b ≤ (1-p)/2*(a'+b') + p*a'*b' := by
  have h1 := mul_le_mul haa hbb hb0 (ha0.trans haa)
  nlinarith

theorem phi_lt_one {p a b : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (h : a < 1 ∨ b < 1) : (1-p)/2*(a+b) + p*a*b < 1 := by
  rcases h with h | h
  · nlinarith [mul_le_mul_of_nonneg_left hb1 ha0]
  · nlinarith [mul_le_mul_of_nonneg_right ha1 hb0]

theorem bounds {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ n x, 0 ≤ avoid p n x ∧ avoid p n x ≤ 1 := by
  intro n
  induction n with
  | zero => intro x; rw [avoid_zero]; norm_num
  | succ n ih =>
    intro x
    have hQ : ∀ y, 0 ≤ Q p n y ∧ Q p n y ≤ 1 := by
      intro y; unfold Q; split_ifs
      · norm_num
      · exact ih y
    rw [avoid_succ, Fin.sum_univ_three]
    have a0 := phi_nonneg hp0 hp1 (hQ (x + Pi.single 0 1)).1 (hQ (x - Pi.single 0 1)).1
    have a1 := phi_nonneg hp0 hp1 (hQ (x + Pi.single 1 1)).1 (hQ (x - Pi.single 1 1)).1
    have a2 := phi_nonneg hp0 hp1 (hQ (x + Pi.single 2 1)).1 (hQ (x - Pi.single 2 1)).1
    have b0 := phi_le_one hp0 hp1 (hQ (x + Pi.single 0 1)).1 (hQ (x + Pi.single 0 1)).2
      (hQ (x - Pi.single 0 1)).1 (hQ (x - Pi.single 0 1)).2
    have b1 := phi_le_one hp0 hp1 (hQ (x + Pi.single 1 1)).1 (hQ (x + Pi.single 1 1)).2
      (hQ (x - Pi.single 1 1)).1 (hQ (x - Pi.single 1 1)).2
    have b2 := phi_le_one hp0 hp1 (hQ (x + Pi.single 2 1)).1 (hQ (x + Pi.single 2 1)).2
      (hQ (x - Pi.single 2 1)).1 (hQ (x - Pi.single 2 1)).2
    constructor <;> linarith

theorem Q_bounds {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ) (y : Pt) :
    0 ≤ Q p n y ∧ Q p n y ≤ 1 := by
  unfold Q; split_ifs
  · norm_num
  · exact bounds hp0 hp1 n y

theorem avoid_succ_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ n x, avoid p (n+1) x ≤ avoid p n x := by
  intro n
  induction n with
  | zero => intro x; rw [avoid_zero]; exact (bounds hp0 hp1 1 x).2
  | succ n ih =>
    intro x
    have hQ : ∀ y, Q p (n+1) y ≤ Q p n y := by
      intro y; unfold Q; split_ifs
      · exact le_refl _
      · exact ih y
    rw [avoid_succ p (n+1), avoid_succ p n]
    have := fun y => (Q_bounds hp0 hp1 (n+1) y).1
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply Finset.sum_le_sum
    intro k _
    exact phi_mono hp0 hp1 (this _) (this _) (hQ _) (hQ _)

/-- the ℓ¹ norm -/
def nrm (y : Pt) : ℕ := (y 0).natAbs + (y 1).natAbs + (y 2).natAbs

theorem avoid_lt_one_of {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ) (x : Pt) (k : Fin 3)
    (h : Q p n (x + Pi.single k 1) < 1 ∨ Q p n (x - Pi.single k 1) < 1) :
    avoid p (n+1) x < 1 := by
  rw [avoid_succ]
  have hB := Q_bounds hp0 hp1 n
  have hlt : (∑ j : Fin 3, ((1-p)/2 * (Q p n (x + Pi.single j 1) + Q p n (x - Pi.single j 1)) +
      p * Q p n (x + Pi.single j 1) * Q p n (x - Pi.single j 1))) < ∑ _j : Fin 3, (1:ℝ) := by
    apply Finset.sum_lt_sum
    · intro j _
      exact phi_le_one hp0 hp1 (hB _).1 (hB _).2 (hB _).1 (hB _).2
    · exact ⟨k, Finset.mem_univ _, phi_lt_one hp0 hp1 (hB _).1 (hB _).2 (hB _).1 (hB _).2 h⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hlt
  norm_num at hlt
  linarith

theorem Q_lt_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ n : ℕ, ∀ y : Pt, nrm y ≤ n → Q p n y < 1 := by
  intro n
  induction n with
  | zero =>
    intro y hy
    have : y = 0 := by
      unfold nrm at hy
      funext i; fin_cases i <;> simp <;> omega
    simp [Q, this]
  | succ n ih =>
    intro y hy
    by_cases hy0 : y = 0
    · simp [Q, hy0]
    · rw [Q, if_neg hy0]
      unfold nrm at hy
      have hc : y 0 ≠ 0 ∨ y 1 ≠ 0 ∨ y 2 ≠ 0 := by
        by_contra hc
        push Not at hc
        apply hy0
        funext i; fin_cases i
        · exact hc.1
        · exact hc.2.1
        · exact hc.2.2
      rcases hc with h | h | h
      · rcases lt_or_gt_of_ne h with h' | h'
        · exact avoid_lt_one_of hp0 hp1 n y 0 (Or.inl (ih _ (by
            unfold nrm; simp [Pi.single_apply]; omega)))
        · exact avoid_lt_one_of hp0 hp1 n y 0 (Or.inr (ih _ (by
            unfold nrm; simp [Pi.single_apply]; omega)))
      · rcases lt_or_gt_of_ne h with h' | h'
        · exact avoid_lt_one_of hp0 hp1 n y 1 (Or.inl (ih _ (by
            unfold nrm; simp [Pi.single_apply]; omega)))
        · exact avoid_lt_one_of hp0 hp1 n y 1 (Or.inr (ih _ (by
            unfold nrm; simp [Pi.single_apply]; omega)))
      · rcases lt_or_gt_of_ne h with h' | h'
        · exact avoid_lt_one_of hp0 hp1 n y 2 (Or.inl (ih _ (by
            unfold nrm; simp [Pi.single_apply]; omega)))
        · exact avoid_lt_one_of hp0 hp1 n y 2 (Or.inr (ih _ (by
            unfold nrm; simp [Pi.single_apply]; omega)))

/-! cosine bump on a box -/

noncomputable def th (R : ℕ) : ℝ := Real.pi / (2 * ((R:ℝ) + 1))

noncomputable def f1 (R : ℕ) (j : ℤ) : ℝ :=
  if -(R:ℤ) ≤ j ∧ j ≤ R then Real.cos (th R * j) else 0

theorem th_pos (R : ℕ) : 0 < th R := by unfold th; positivity

theorem th_mul (R : ℕ) : th R * ((R:ℝ) + 1) = Real.pi / 2 := by
  unfold th; field_simp

theorem f1_eq (R : ℕ) (j : ℤ) (h1 : -(R:ℤ) - 1 ≤ j) (h2 : j ≤ R + 1) :
    f1 R j = Real.cos (th R * j) := by
  unfold f1
  split_ifs with h
  · rfl
  · have : j = R + 1 ∨ j = -(R:ℤ) - 1 := by omega
    rcases this with rfl | rfl
    · push_cast; rw [th_mul]; simp
    · push_cast
      rw [show th R * (-(R:ℝ) - 1) = -(Real.pi / 2) by rw [← th_mul]; ring]
      simp

theorem f1_nonneg (R : ℕ) (j : ℤ) : 0 ≤ f1 R j := by
  unfold f1
  split_ifs with h
  · apply Real.cos_nonneg_of_mem_Icc
    have h1 : (-(R:ℝ)) ≤ (j:ℝ) := by exact_mod_cast h.1
    have h2 : (j:ℝ) ≤ (R:ℝ) := by exact_mod_cast h.2
    have ht := th_pos R
    have hm := th_mul R
    constructor <;> nlinarith
  · exact le_refl _

theorem f1_le_one (R : ℕ) (j : ℤ) : f1 R j ≤ 1 := by
  unfold f1
  split_ifs
  · exact Real.cos_le_one _
  · norm_num

theorem f1_zero (R : ℕ) : f1 R 0 = 1 := by
  unfold f1; simp

theorem f1_rec (R : ℕ) (j : ℤ) (h1 : -(R:ℤ) ≤ j) (h2 : j ≤ R) :
    f1 R (j + 1) + f1 R (j - 1) = 2 * Real.cos (th R) * f1 R j := by
  rw [f1_eq R (j+1) (by omega) (by omega), f1_eq R (j-1) (by omega) (by omega),
    f1_eq R j (by omega) (by omega)]
  push_cast
  rw [mul_add, mul_sub, mul_one, Real.cos_add, Real.cos_sub]
  ring

theorem f1_out (R : ℕ) (j : ℤ) (h : ¬ (-(R:ℤ) ≤ j ∧ j ≤ R)) : f1 R j = 0 := by
  unfold f1; rw [if_neg h]

noncomputable def psi0 (R : ℕ) (d : Pt) : ℝ := f1 R (d 0) * f1 R (d 1) * f1 R (d 2)

theorem psi0_nonneg (R : ℕ) (d : Pt) : 0 ≤ psi0 R d := by
  unfold psi0
  have := f1_nonneg R (d 0); have := f1_nonneg R (d 1); have := f1_nonneg R (d 2)
  positivity

theorem psi0_le_one (R : ℕ) (d : Pt) : psi0 R d ≤ 1 := by
  unfold psi0
  have a0 := f1_nonneg R (d 0); have a1 := f1_nonneg R (d 1); have a2 := f1_nonneg R (d 2)
  have b0 := f1_le_one R (d 0); have b1 := f1_le_one R (d 1); have b2 := f1_le_one R (d 2)
  have : f1 R (d 0) * f1 R (d 1) ≤ 1 := by nlinarith
  nlinarith [mul_nonneg a0 a1]

theorem psi0_rec (R : ℕ) (d : Pt) :
    6 * Real.cos (th R) * psi0 R d ≤
      psi0 R (d + Pi.single 0 1) + psi0 R (d - Pi.single 0 1) +
      psi0 R (d + Pi.single 1 1) + psi0 R (d - Pi.single 1 1) +
      psi0 R (d + Pi.single 2 1) + psi0 R (d - Pi.single 2 1) := by
  have e1 : ∀ e : Pt, 0 ≤ psi0 R e := psi0_nonneg R
  by_cases h0 : -(R:ℤ) ≤ d 0 ∧ d 0 ≤ R
  · by_cases h1 : -(R:ℤ) ≤ d 1 ∧ d 1 ≤ R
    · by_cases h2 : -(R:ℤ) ≤ d 2 ∧ d 2 ≤ R
      · have r0 := f1_rec R (d 0) h0.1 h0.2
        have r1 := f1_rec R (d 1) h1.1 h1.2
        have r2 := f1_rec R (d 2) h2.1 h2.2
        unfold psi0
        simp [Pi.single_apply]
        apply le_of_eq
        linear_combination (-(f1 R (d 1) * f1 R (d 2))) * r0 - (f1 R (d 0) * f1 R (d 2)) * r1
          - (f1 R (d 0) * f1 R (d 1)) * r2
      · have : psi0 R d = 0 := by unfold psi0; rw [f1_out R _ h2, mul_zero]
        rw [this, mul_zero]
        have := e1 (d + Pi.single 0 1); have := e1 (d - Pi.single 0 1)
        have := e1 (d + Pi.single 1 1); have := e1 (d - Pi.single 1 1)
        have := e1 (d + Pi.single 2 1); have := e1 (d - Pi.single 2 1)
        linarith
    · have : psi0 R d = 0 := by unfold psi0; rw [f1_out R _ h1, mul_zero, zero_mul]
      rw [this, mul_zero]
      have := e1 (d + Pi.single 0 1); have := e1 (d - Pi.single 0 1)
      have := e1 (d + Pi.single 1 1); have := e1 (d - Pi.single 1 1)
      have := e1 (d + Pi.single 2 1); have := e1 (d - Pi.single 2 1)
      linarith
  · have : psi0 R d = 0 := by unfold psi0; rw [f1_out R _ h0, zero_mul, zero_mul]
    rw [this, mul_zero]
    have := e1 (d + Pi.single 0 1); have := e1 (d - Pi.single 0 1)
    have := e1 (d + Pi.single 1 1); have := e1 (d - Pi.single 1 1)
    have := e1 (d + Pi.single 2 1); have := e1 (d - Pi.single 2 1)
    linarith

theorem phi_le {p a b u v c : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hau : a ≤ 1 - u) (hbv : b ≤ 1 - v) (hu : 0 ≤ u) (hv : 0 ≤ v) (huc : u ≤ c) (hvc : v ≤ c)
    (hc1 : c ≤ 1) :
    (1-p)/2*(a+b) + p*a*b ≤ 1 - (1 + p - p*c) * (u+v)/2 := by
  have hm := phi_mono hp0 hp1 ha hb hau hbv
  have h1 : u * v ≤ c * u := by nlinarith
  have h2 : u * v ≤ c * v := by nlinarith
  nlinarith

theorem cos_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (R : ℕ) (hR : 4 / p ≤ (R:ℝ)) :
    1 + p/4 ≤ (1 + p/2) * Real.cos (th R) := by
  have hc := @Real.one_sub_sq_div_two_le_cos (th R)
  have ht := th_pos R
  have hth : th R ≤ p / 2 := by
    unfold th
    have hpi := Real.pi_le_four
    have hR1 : 4 / p + 1 ≤ (R:ℝ) + 1 := by linarith
    have h4 : 0 < 4 / p := by positivity
    rw [div_le_iff₀ (by positivity)]
    have : 4 ≤ p * ((R:ℝ) + 1) := by
      have := (div_le_iff₀ hp0).1 (le_trans (le_of_lt (lt_add_one (4/p))) hR1)
      linarith
    nlinarith
  have hsq : th R ^ 2 ≤ p / 3 := by
    have : th R ^ 2 ≤ (p/2)^2 := by gcongr
    nlinarith
  nlinarith

theorem key {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (z : Pt) : ∃ n, avoid p n z ≤ 1/2 := by
  obtain ⟨R, hR⟩ : ∃ R : ℕ, 4 / p ≤ (R:ℝ) := exists_nat_ge _
  have hlam := cos_bound hp0 hp1 R hR
  have hlam0 : 0 ≤ Real.cos (th R) := by nlinarith
  set lam := Real.cos (th R) with hlamdef
  let ψ : Pt → ℝ := fun x => psi0 R (x - z)
  have hψ0 : ∀ x, 0 ≤ ψ x := fun x => psi0_nonneg R _
  have hψ1 : ∀ x, ψ x ≤ 1 := fun x => psi0_le_one R _
  have hψz : ψ z = 1 := by
    show psi0 R (z - z) = 1
    rw [sub_self]; unfold psi0; simp [f1_zero]
  have hψrec : ∀ x, 6 * lam * ψ x ≤
      ψ (x + Pi.single 0 1) + ψ (x - Pi.single 0 1) + ψ (x + Pi.single 1 1) +
      ψ (x - Pi.single 1 1) + ψ (x + Pi.single 2 1) + ψ (x - Pi.single 2 1) := by
    intro x
    have := psi0_rec R (x - z)
    simp only [ψ]
    rw [show x + Pi.single 0 1 - z = x - z + Pi.single 0 1 by abel,
      show x - Pi.single 0 1 - z = x - z - Pi.single 0 1 by abel,
      show x + Pi.single 1 1 - z = x - z + Pi.single 1 1 by abel,
      show x - Pi.single 1 1 - z = x - z - Pi.single 1 1 by abel,
      show x + Pi.single 2 1 - z = x - z + Pi.single 2 1 by abel,
      show x - Pi.single 2 1 - z = x - z - Pi.single 2 1 by abel]
    exact this
  -- the box
  let S : Finset Pt := Fintype.piFinset fun i => Finset.Icc (z i - R) (z i + R)
  have hSne : S.Nonempty := ⟨z, by simp [S]⟩
  set N := nrm z + 3 * R
  have hpos : ∀ x ∈ S, 0 < 1 - Q p N x := by
    intro x hx
    simp only [S, Fintype.mem_piFinset, Finset.mem_Icc] at hx
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
    have := Q_lt_one hp0 hp1 N x (by unfold nrm; simp only [N, nrm]; omega)
    linarith
  set ε := S.inf' hSne (fun x => 1 - Q p N x)
  have hε : 0 < ε := (Finset.lt_inf'_iff hSne).2 hpos
  have hout : ∀ x, x ∉ S → ψ x = 0 := by
    intro x hx
    simp only [S, Fintype.mem_piFinset, Finset.mem_Icc, not_forall] at hx
    obtain ⟨i, hi⟩ := hx
    simp only [ψ, psi0]
    fin_cases i
    · rw [f1_out R ((x - z) 0) (by simp at hi ⊢; omega)]; ring
    · rw [f1_out R ((x - z) 1) (by simp at hi ⊢; omega)]; ring
    · rw [f1_out R ((x - z) 2) (by simp at hi ⊢; omega)]; ring
  set ε' := min ε (1/2)
  have hε'0 : 0 < ε' := lt_min hε (by norm_num)
  let c : ℕ → ℝ := fun k => min (ε' * (1 + p/4)^k) (1/2)
  have hc0 : ∀ k, 0 ≤ c k := fun k => le_min (by positivity) (by norm_num)
  have hc1 : ∀ k, c k ≤ 1/2 := fun k => min_le_right _ _
  have hcs : ∀ k, c (k+1) ≤ (1 + p/4) * c k := by
    intro k
    simp only [c]
    rcases le_total (ε' * (1 + p/4)^k) (1/2) with h | h
    · rw [min_eq_left h]
      calc min (ε' * (1 + p/4)^(k+1)) (1/2) ≤ ε' * (1 + p/4)^(k+1) := min_le_left _ _
        _ = (1 + p/4) * (ε' * (1 + p/4)^k) := by ring
    · rw [min_eq_right h]
      calc min (ε' * (1 + p/4)^(k+1)) (1/2) ≤ 1/2 := min_le_right _ _
        _ ≤ (1 + p/4) * (1/2) := by nlinarith
  -- one step of the comparison
  have hstep : ∀ k, (∀ x, Q p (N+k) x ≤ 1 - c k * ψ x) →
      ∀ x, avoid p (N+k+1) x ≤ 1 - (1 + p/4) * c k * ψ x := by
    intro k hk x
    rw [avoid_succ, Fin.sum_univ_three]
    have hB := Q_bounds hp0 hp1 (N+k)
    have g : ∀ j : Fin 3, (1-p)/2 * (Q p (N+k) (x + Pi.single j 1) + Q p (N+k) (x - Pi.single j 1))
        + p * Q p (N+k) (x + Pi.single j 1) * Q p (N+k) (x - Pi.single j 1) ≤
        1 - (1 + p - p * c k) * (c k * ψ (x + Pi.single j 1) + c k * ψ (x - Pi.single j 1)) / 2 := by
      intro j
      exact phi_le hp0 hp1 (hB _).1 (hB _).1 (hk _) (hk _)
        (mul_nonneg (hc0 k) (hψ0 _)) (mul_nonneg (hc0 k) (hψ0 _))
        (by nlinarith [hψ1 (x + Pi.single j 1), hc0 k])
        (by nlinarith [hψ1 (x - Pi.single j 1), hc0 k])
        ((hc1 k).trans (by norm_num))
    have g0 := g 0; have g1 := g 1; have g2 := g 2
    have hr := hψrec x
    have hA : 0 ≤ (1 + p - p * c k) * c k := mul_nonneg (by nlinarith [hc1 k]) (hc0 k)
    have hB2 : (1 + p/4) * c k * ψ x ≤ (1 + p - p * c k) * c k * lam * ψ x := by
      have h1 : (1 + p/4) ≤ (1 + p - p * c k) * lam := by
        nlinarith [mul_le_mul_of_nonneg_right (show 1 + p/2 ≤ 1 + p - p * c k by nlinarith [hc1 k]) hlam0]
      have h2 : 0 ≤ c k * ψ x := mul_nonneg (hc0 k) (hψ0 x)
      nlinarith
    have hB3 : (1 + p - p * c k) * c k * (6 * lam * ψ x) ≤ (1 + p - p * c k) * c k *
        (ψ (x + Pi.single 0 1) + ψ (x - Pi.single 0 1) + ψ (x + Pi.single 1 1) +
        ψ (x - Pi.single 1 1) + ψ (x + Pi.single 2 1) + ψ (x - Pi.single 2 1)) :=
      mul_le_mul_of_nonneg_left hr hA
    nlinarith
  have hind : ∀ k, ∀ x, Q p (N+k) x ≤ 1 - c k * ψ x := by
    intro k
    induction k with
    | zero =>
      intro x
      have hc00 : c 0 ≤ ε := by
        simp only [c, pow_zero, mul_one]
        exact (min_le_left _ _).trans (min_le_left _ _)
      by_cases hx : x ∈ S
      · have h1 : ε ≤ 1 - Q p N x := Finset.inf'_le _ hx
        have h2 : c 0 * ψ x ≤ ε := by nlinarith [hψ1 x, hψ0 x, hc0 0]
        simp only [Nat.add_zero]
        linarith
      · rw [hout x hx, mul_zero, sub_zero]
        exact (Q_bounds hp0 hp1 _ x).2
    | succ k ih =>
      intro x
      have hs := hstep k ih x
      have hcs' := hcs k
      unfold Q
      split_ifs with hx0
      · nlinarith [hψ1 x, hψ0 x, hc1 (k+1), hc0 (k+1)]
      · have : c (k+1) * ψ x ≤ (1 + p/4) * c k * ψ x :=
          mul_le_mul_of_nonneg_right hcs' (hψ0 x)
        show avoid p (N+k+1) x ≤ _
        linarith
  -- reaching level 1/2
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 1 / (2 * ε') < (1 + p/4)^k :=
    pow_unbounded_of_one_lt _ (by linarith)
  have hck : c k = 1/2 := by
    simp only [c]
    apply min_eq_right
    rw [div_lt_iff₀ (by positivity)] at hk
    linarith
  refine ⟨N + k + 1, ?_⟩
  have := hstep k (hind k) z
  rw [hψz, hck] at this
  linarith

theorem part3 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun n => avoid p n 0) atTop (𝓝 0) := by
  have hanti : ∀ x, Antitone (fun n => avoid p n x) :=
    fun x => antitone_nat_of_succ_le (fun n => avoid_succ_le hp0 hp1 n x)
  have hbdd : ∀ x, BddBelow (Set.range fun n => avoid p n x) :=
    fun x => ⟨0, by rintro _ ⟨n, rfl⟩; exact (bounds hp0 hp1 n x).1⟩
  let L : Pt → ℝ := fun x => ⨅ n, avoid p n x
  have hT : ∀ x, Tendsto (fun n => avoid p n x) atTop (𝓝 (L x)) :=
    fun x => tendsto_atTop_ciInf (hanti x) (hbdd x)
  have hL0 : ∀ x, 0 ≤ L x := fun x => le_ciInf fun n => (bounds hp0 hp1 n x).1
  have hLle : ∀ x n, L x ≤ avoid p n x := fun x n => ciInf_le (hbdd x) n
  have hhalf : ∀ z, L z ≤ 1/2 := by
    intro z
    obtain ⟨n, hn⟩ := key hp0 hp1 z
    exact (hLle z n).trans hn
  let QL : Pt → ℝ := fun y => if y = 0 then 0 else L y
  have hQT : ∀ y, Tendsto (fun n => Q p n y) atTop (𝓝 (QL y)) := by
    intro y
    by_cases hy : y = 0
    · simp only [Q, QL, hy, if_true]
      exact tendsto_const_nhds
    · simp only [Q, QL, hy, if_false]
      exact hT y
  have hfix : ∀ x, L x ≤ (∑ k : Fin 3, ((1-p)/2 * (QL (x + Pi.single k 1) + QL (x - Pi.single k 1))
      + p * QL (x + Pi.single k 1) * QL (x - Pi.single k 1))) / 3 := by
    intro x
    have h1 : Tendsto (fun n => avoid p (n+1) x) atTop
        (𝓝 ((∑ k : Fin 3, ((1-p)/2 * (QL (x + Pi.single k 1) + QL (x - Pi.single k 1))
          + p * QL (x + Pi.single k 1) * QL (x - Pi.single k 1))) / 3)) := by
      simp only [avoid_succ]
      refine Tendsto.div_const (tendsto_finset_sum _ fun k _ => ?_) 3
      exact (((hQT _).add (hQT _)).const_mul _).add (((hQT _).const_mul p).mul (hQT _))
    exact ge_of_tendsto h1 (Eventually.of_forall fun n => hLle x (n+1))
  have hMb : BddAbove (Set.range L) := ⟨1/2, by rintro _ ⟨x, rfl⟩; exact hhalf x⟩
  set M := ⨆ x, L x with hMdef
  have hLM : ∀ x, L x ≤ M := fun x => le_ciSup hMb x
  have hM0 : 0 ≤ M := (hL0 0).trans (hLM 0)
  have hMh : M ≤ 1/2 := ciSup_le hhalf
  have hQM : ∀ y, 0 ≤ QL y ∧ QL y ≤ M := by
    intro y
    by_cases hy : y = 0
    · simp only [QL, hy, if_true]; exact ⟨le_refl _, hM0⟩
    · simp only [QL, hy, if_false]; exact ⟨hL0 y, hLM y⟩
  have hstep : ∀ x, L x ≤ (1-p)*M + p*M^2 := by
    intro x
    refine (hfix x).trans ?_
    rw [Fin.sum_univ_three]
    have g := fun k : Fin 3 => phi_mono hp0 hp1 (hQM (x + Pi.single k 1)).1
      (hQM (x - Pi.single k 1)).1 (hQM (x + Pi.single k 1)).2 (hQM (x - Pi.single k 1)).2
    have g0 := g 0; have g1 := g 1; have g2 := g 2
    nlinarith
  have hMM : M ≤ (1-p)*M + p*M^2 := ciSup_le hstep
  have hM : M = 0 := by
    have e1 : p * M * (1 - M) ≤ 0 := by nlinarith
    have e2 : p * M * (1/2) ≤ p * M * (1 - M) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hp0.le hM0)
    have e3 : p * M ≤ 0 := by linarith
    have e4 : M ≤ 0 := by
      by_contra hc
      push Not at hc
      have := mul_pos hp0 hc
      linarith
    linarith
  have hL00 : L 0 = 0 := le_antisymm (hM ▸ hLM 0) (hL0 0)
  have := hT 0
  rwa [hL00] at this

end OMA.P244828

theorem A1Anc.rootMain : type_of% @OMA.S_mo_244828.main := by
  intro p hp0 hp1
  refine ⟨fun t => ?_, fun l r => OMA.P244828.part2 p l r, OMA.P244828.part3 p hp0 hp1⟩
  unfold OMA.S_mo_244828.extinctBy OMA.S_mo_244828.dualMean
  refine Finset.sum_congr rfl fun h _ => ?_
  congr 1
  exact OMA.P244828.part1 (OMA.S_mo_244828.transfer h) 0

theorem OMA.solution : OMA.R_mo_244828_R1.H3 := by
  intro p h0 h1 _
  exact (A1Anc.rootMain p h0 h1).2.2
