import OMAReductions.R_oeis_a392241_R1_H2_R1
import Mathlib

private lemma w_lt_of_lt (w : ℕ → ℕ+) (hstep : ∀ n : Fin 999999999, w n < w (n.val + 1)) :
    ∀ a b : ℕ, a < b → b ≤ 999999999 → (w a : ℕ) < (w b : ℕ) := by
  intro a b hab hble
  induction b with
  | zero => omega
  | succ b ih =>
    have hlast : (w b : ℕ) < (w (b + 1) : ℕ) := hstep ⟨b, by omega⟩
    by_cases heq : a = b
    · subst heq; exact hlast
    · exact lt_trans (ih (by omega) (by omega)) hlast

private lemma prod_ico_lt (w : ℕ → ℕ+) (hstep : ∀ n : Fin 999999999, w n < w (n.val + 1)) :
    ∀ m i k : ℕ, 0 < m → i + m ≤ k → k + m ≤ 1000000000 →
      ((∏ t ∈ Finset.Ico i (i + m), w t : ℕ+) : ℕ) <
        ((∏ t ∈ Finset.Ico k (k + m), w t : ℕ+) : ℕ) := by
  intro m
  induction m with
  | zero => intro _ _ h; omega
  | succ m ih =>
    intro i k _ him hkm
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simp only [Nat.add_zero, Nat.Ico_succ_singleton, Finset.prod_singleton]
      exact w_lt_of_lt w hstep i k (by omega) (by omega)
    · have hi_le : i ≤ i + m := by omega
      have hk_le : k ≤ k + m := by omega
      rw [show i + (m + 1) = i + m + 1 by omega, show k + (m + 1) = k + m + 1 by omega,
        Finset.prod_Ico_succ_top hi_le, Finset.prod_Ico_succ_top hk_le, PNat.mul_coe, PNat.mul_coe]
      have h1 : ((∏ t ∈ Finset.Ico i (i + m), w t : ℕ+) : ℕ) <
          ((∏ t ∈ Finset.Ico k (k + m), w t : ℕ+) : ℕ) :=
        ih i k hmpos (by omega) (by omega)
      have h2 : (w (i + m) : ℕ) < (w (k + m) : ℕ) :=
        w_lt_of_lt w hstep (i + m) (k + m) (by omega) (by omega)
      exact Nat.mul_lt_mul'' h1 h2

private lemma prod_ico_mono_right (w : ℕ → ℕ+) :
    ∀ d k base : ℕ, k ≤ base →
      ((∏ t ∈ Finset.Ico k base, w t : ℕ+) : ℕ) ≤
        ((∏ t ∈ Finset.Ico k (base + d), w t : ℕ+) : ℕ) := by
  intro d
  induction d with
  | zero => intro _ _ _; simp
  | succ d ih =>
    intro k base hkb
    rw [show base + (d + 1) = (base + d) + 1 by omega,
      Finset.prod_Ico_succ_top (by omega : k ≤ base + d), PNat.mul_coe]
    exact le_trans (ih k base hkb) (Nat.le_mul_of_pos_right _ (w (base + d)).pos)

theorem OMA.solution : OMA.R_oeis_a392241_R1_H2_R1.H1 := by
  intro w ⟨_, hstep, _, _, _⟩ i j k l hij hjk hkl hl hlen heq
  set m := j - i
  set d := (l - k) - m
  have hj_eq : j = i + m := by omega
  have hl_eq : l = (k + m) + d := by omega
  have hlt1 : ((∏ t ∈ Finset.Ico i (i + m), w t : ℕ+) : ℕ) <
      ((∏ t ∈ Finset.Ico k (k + m), w t : ℕ+) : ℕ) :=
    prod_ico_lt w hstep m i k (by omega) (by omega) (by omega)
  have hle2 : ((∏ t ∈ Finset.Ico k (k + m), w t : ℕ+) : ℕ) ≤
      ((∏ t ∈ Finset.Ico k ((k + m) + d), w t : ℕ+) : ℕ) :=
    prod_ico_mono_right w d k (k + m) (by omega)
  have hcoe_eq : ((∏ t ∈ Finset.Ico i j, w t : ℕ+) : ℕ) =
      ((∏ t ∈ Finset.Ico k l, w t : ℕ+) : ℕ) := congrArg PNat.val heq
  rw [hj_eq, hl_eq] at hcoe_eq
  omega
