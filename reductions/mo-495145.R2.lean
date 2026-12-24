import OMAStatements.S_mo_495145
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Nat.Log

-- Reduction mo-495145.R2 of Lower bounds on positive sine-polynomials
-- Credit: @circinus-tm
-- The first step concerns a real algebraic set alone. The second asks
-- about the distance from that set to the complex exponential graph.
-- Compare He and Jian, A Quantitative Strengthening of Schanuel's
-- Conjecture, 2612.05839v1, Thm. 1.6(ii), the assertion on distance.

namespace OMA.R_mo_495145_R2

open OMA.S_mo_495145

/-- At binary scale H, a small polynomial value gives a nearby real zero.
    This is a purely semialgebraic error bound. -/
def H1 : Prop :=
  ∀ (n : ℕ) (p : MvPolynomial (Fin n ⊕ Fin n) ℤ),
    ∃ A a : ℕ, ∀ H : ℕ, A ≤ H → ∀ u v : Fin n → ℝ,
      (∀ i, |u i| ≤ (2 : ℝ) ^ H) → (∀ i, |v i| ≤ (2 : ℝ) ^ H) →
      |p.eval₂ (Int.castRingHom ℝ) (Sum.elim u v)| ≤ 1 / (3 : ℝ) ^ (H ^ a) →
      ∃ s t : Fin n → ℝ, p.eval₂ (Int.castRingHom ℝ) (Sum.elim s t) = 0 ∧
        (∀ i, |s i - u i| ≤ 1 / (3 : ℝ) ^ H) ∧ (∀ i, |t i - v i| ≤ 1 / (3 : ℝ) ^ H)

/-- If an integer hypersurface approaches the complex exponential graph
    this closely in a fixed strip, it meets the graph somewhere. The four
    coordinate blocks are Im Z, Im W, Re Z, Re W, in that order. -/
def H2 : Prop :=
  ∀ (n : ℕ) (q : MvPolynomial ((Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n)) ℤ),
    ∃ B b : ℕ, ∀ H : ℕ, B ≤ H → ∀ z : Fin n → ℂ,
      (∀ i, |(z i).im| ≤ (2 : ℝ) ^ H) → (∀ i, |(z i).re| ≤ 1) →
      ∀ u v s t : Fin n → ℝ,
      q.eval₂ (Int.castRingHom ℝ) (Sum.elim (Sum.elim u v) (Sum.elim s t)) = 0 →
      (∀ i, |u i - (z i).im| ≤ 1 / (3 : ℝ) ^ (H ^ b)) →
      (∀ i, |v i - (Complex.exp (z i)).im| ≤ 1 / (3 : ℝ) ^ (H ^ b)) →
      (∀ i, |s i - (z i).re| ≤ 1 / (3 : ℝ) ^ (H ^ b)) →
      (∀ i, |t i - (Complex.exp (z i)).re| ≤ 1 / (3 : ℝ) ^ (H ^ b)) →
      ∃ w : Fin n → ℂ, q.eval₂ (Int.castRingHom ℝ)
        (Sum.elim (Sum.elim (fun i => (w i).im) (fun i => (Complex.exp (w i)).im))
          (Sum.elim (fun i => (w i).re) (fun i => (Complex.exp (w i)).re))) = 0

theorem primrec_log_two : Nat.Primrec (fun r : ℕ => Nat.log 2 (r + 1)) := by
  have pow : Primrec₂ (fun x y : ℕ => x ^ y) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  apply Primrec.nat_iff.mp
  refine Primrec.of_graph ⟨_, Primrec.succ, fun r => Nat.log_le_self 2 (r + 1)⟩ ?_
  have h : PrimrecRel fun r k : ℕ => 2 ^ k ≤ r + 1 ∧ r + 1 < 2 ^ (k + 1) :=
    PrimrecPred.and
      (Primrec.nat_le.comp (pow.comp (Primrec.const 2) Primrec.snd) (Primrec.succ.comp Primrec.fst))
      (Primrec.nat_lt.comp (Primrec.succ.comp Primrec.fst)
        (pow.comp (Primrec.const 2) (Primrec.succ.comp Primrec.snd)))
  exact h.of_eq fun r k => (Nat.log_eq_iff (Or.inr ⟨by decide, Nat.succ_ne_zero r⟩)).symm

theorem primrec_denom (B a b : ℕ) :
    Nat.Primrec (fun r : ℕ => 3 ^ ((((Nat.log 2 (r + 1) + B) ^ b + (Nat.log 2 (r + 1) + B)) ^ a))) := by
  have pow : Primrec₂ (fun x y : ℕ => x ^ y) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have h := Primrec.nat_add.comp (Primrec.nat_iff.mpr primrec_log_two) (Primrec.const B)
  exact Primrec.nat_iff.mp (pow.comp (Primrec.const 3)
    (pow.comp (Primrec.nat_add.comp (pow.comp h (Primrec.const b)) h) (Primrec.const a)))

theorem lift_polynomial {n : ℕ} (p : MvPolynomial (Fin n ⊕ Fin n) ℤ) :
    ∃ q : MvPolynomial ((Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n)) ℤ, ∀ u v s t : Fin n → ℝ,
      q.eval₂ (Int.castRingHom ℝ) (Sum.elim (Sum.elim u v) (Sum.elim s t)) = 0 ↔
      p.eval₂ (Int.castRingHom ℝ) (Sum.elim u v) = 0 ∧ (∀ i, s i = 0) := by
  refine ⟨MvPolynomial.rename Sum.inl p ^ 2 +
    ∑ i : Fin n, MvPolynomial.X (Sum.inr (Sum.inl i)) ^ 2, ?_⟩
  intro u v s t
  rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_rename,
    MvPolynomial.eval₂_sum]
  simp only [MvPolynomial.eval₂_X_pow, Sum.elim_inr, Sum.elim_inl]
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg (s i)),
    Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (s i)]
  simp [Function.comp_def]


theorem binary_bound (x : ℝ) (k : ℕ) (hk : Nat.log 2 (Nat.floor x + 1) + 1 ≤ k) :
    x ≤ (2 : ℝ) ^ k := by
  refine (Nat.lt_succ_floor x).le.trans ?_
  exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Nat.floor x + 1)).le.trans
    (Nat.pow_le_pow_right (by decide) hk)

theorem main : H1 → H2 → type_of% @OMA.S_mo_495145.main := by
  intro hAlg hExp n p hp
  obtain ⟨q, hq⟩ := lift_polynomial p
  obtain ⟨A, a, ha⟩ := hAlg n p
  obtain ⟨B, b, hb⟩ := hExp n q
  let C := A + B + 1
  refine ⟨_, primrec_denom C a b, fun _ => pow_pos (by decide) _, ?_⟩
  intro x
  let H := Nat.log 2 (Nat.floor ‖x‖ + 1) + C
  let K := H ^ b + H
  have hAH : A ≤ K := by unfold K H C; omega
  have hBH : B ≤ H := by unfold H C; omega
  have hX (i : Fin n) : |x i| ≤ (2 : ℝ) ^ H := by
    have hc : |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    exact hc.trans (binary_bound _ H (by unfold H C; omega))
  have hXK (i : Fin n) : |x i| ≤ (2 : ℝ) ^ K :=
    (hX i).trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _))
  have hY (i : Fin n) : |Real.sin (x i)| ≤ (2 : ℝ) ^ K :=
    (Real.abs_sin_le_one _).trans (one_le_pow₀ (by norm_num))
  change 1 / ((3 ^ (K ^ a) : ℕ) : ℝ) < sineEval p x
  push_cast
  by_contra! hsmall
  have habs : |sineEval p x| ≤ 1 / (3 : ℝ) ^ (K ^ a) := by
    rw [abs_of_pos (hp x)]
    exact hsmall
  obtain ⟨u, v, huv, hu, hv⟩ :=
    ha K hAH (fun i => x i) (fun i => Real.sin (x i)) hXK hY habs
  have hprec : 1 / (3 : ℝ) ^ K ≤ 1 / (3 : ℝ) ^ (H ^ b) :=
    one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _))
  let z : Fin n → ℂ := fun i => ⟨0, x i⟩
  have hreal (i : Fin n) : (z i).re = 0 := rfl
  have him (i : Fin n) : (z i).im = x i := rfl
  have hz (i : Fin n) : (Complex.exp (z i)).im = Real.sin (x i) := by
    rw [Complex.exp_im, hreal, him, Real.exp_zero, one_mul]
  have hcoord (i : Fin n) : |v i - (Complex.exp (z i)).im| ≤ 1 / (3 : ℝ) ^ (H ^ b) := by
    rw [hz]
    exact (hv i).trans hprec
  obtain ⟨w, hw⟩ := hb H hBH z hX (fun i => by simp [hreal]) u v
    (fun i => (z i).re) (fun i => (Complex.exp (z i)).re)
    ((hq _ _ _ _).mpr ⟨huv, hreal⟩) (fun i => (hu i).trans hprec) hcoord
    (fun i => by rw [sub_self, abs_zero]; positivity)
    (fun i => by rw [sub_self, abs_zero]; positivity)
  obtain ⟨hzero, hwre⟩ := (hq _ _ _ _).mp hw
  have hsin : (fun i => (Complex.exp (w i)).im) = (fun i => Real.sin (w i).im) := by
    funext i
    rw [Complex.exp_im, hwre, Real.exp_zero, one_mul]
  rw [hsin] at hzero
  exact (hp (WithLp.toLp 2 fun i => (w i).im)).ne' hzero

end OMA.R_mo_495145_R2
