import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

/-!
# Kernel of multiplication by n, by an x-coordinate induction

The x-coordinates of (n+1)P and (n-1)P have sum and product given by x(nP) and x(P). Together
with the doubling formula and the coprimality of Φ n and ΨSq n, strong induction on n shows that
n • P is affine with x = Φ n / ΨSq n when ΨSq n does not vanish at x, and is 0 otherwise.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1

open scoped Classical
open WeierstrassCurve Polynomial

/-- Sum and product of the x-coordinates of (n+1)P and (n-1)P, as identities of polynomials. -/
def H1 : Prop :=
  ∀ (R : Type) [CommRing R] (W : WeierstrassCurve R) (n : ℤ),
    W.Φ (n + 1) * W.ΨSq (n - 1) + W.Φ (n - 1) * W.ΨSq (n + 1) =
      2 * W.Φ n * X * (W.Φ n + X * W.ΨSq n) + C W.b₂ * X * W.Φ n * W.ΨSq n +
        C W.b₄ * (W.Φ n + X * W.ΨSq n) * W.ΨSq n + C W.b₆ * W.ΨSq n ^ 2 ∧
    W.Φ (n + 1) * W.Φ (n - 1) =
      W.Φ n ^ 2 * X ^ 2 - C W.b₄ * W.Φ n * X * W.ΨSq n -
        C W.b₆ * (W.Φ n + X * W.ΨSq n) * W.ΨSq n - C W.b₈ * W.ΨSq n ^ 2

/-- The x-coordinates of P + Q and P - Q, and the doubling formula. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] (W : WeierstrassCurve K), W.IsElliptic →
    (∀ (x₁ y₁ x₂ y₂ : K) (h₁ : W.toAffine.Nonsingular x₁ y₁)
        (h₂ : W.toAffine.Nonsingular x₂ y₂), x₁ ≠ x₂ →
      ∃ (x₃ y₃ : K) (h₃ : W.toAffine.Nonsingular x₃ y₃) (x₄ y₄ : K)
        (h₄ : W.toAffine.Nonsingular x₄ y₄),
        Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂ = Affine.Point.some x₃ y₃ h₃ ∧
        Affine.Point.some x₁ y₁ h₁ - Affine.Point.some x₂ y₂ h₂ = Affine.Point.some x₄ y₄ h₄ ∧
        (x₁ - x₂) ^ 2 * (x₃ + x₄) =
          2 * x₁ * x₂ * (x₁ + x₂) + W.b₂ * x₁ * x₂ + W.b₄ * (x₁ + x₂) + W.b₆) ∧
    ∀ (x y : K) (h : W.toAffine.Nonsingular x y),
      (W.Ψ₂Sq.eval x = 0 → (2 : ℤ) • Affine.Point.some x y h = 0) ∧
      (W.Ψ₂Sq.eval x ≠ 0 → ∃ (y' : K) (h' : W.toAffine.Nonsingular
          ((W.Φ 2).eval x / W.Ψ₂Sq.eval x) y'), (2 : ℤ) • Affine.Point.some x y h =
            Affine.Point.some _ y' h')

/-- Φ n and ΨSq n have no common root. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] (W : WeierstrassCurve K), W.IsElliptic →
    ∀ n : ℕ, 1 ≤ n → ∀ x : K, ¬((W.Φ n).eval x = 0 ∧ (W.ΨSq n).eval x = 0)

lemma sq_sub (R : Type) [CommRing R] (W : WeierstrassCurve R) (m : ℤ) :
    (W.Φ m - X * W.ΨSq m) ^ 2 = W.ΨSq (m + 1) * W.ΨSq (m - 1) := by
  simp only [WeierstrassCurve.Φ, WeierstrassCurve.ΨSq]
  have h1 : Even (m + 1) ↔ ¬Even m := Int.even_add_one
  have h2 : Even (m - 1) ↔ ¬Even m := Int.even_sub_one
  by_cases hm : Even m <;> simp only [hm, h1, h2, if_true, if_false, not_true, not_false_iff] <;> ring

theorem main : H1 → H2 → H3 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  unfold H1 H2 H3 OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1.H1
  intro HC HP HD K _ W hW n hn x y h
  set P := Affine.Point.some x y h with hPdef
  let A : ℕ → Prop := fun m => ((W.ΨSq m).eval x = 0 → (m : ℤ) • P = 0) ∧
    ((W.ΨSq m).eval x ≠ 0 → ∃ (y' : K) (h' : W.toAffine.Nonsingular
      ((W.Φ m).eval x / (W.ΨSq m).eval x) y'), (m : ℤ) • P = Affine.Point.some _ y' h')
  have xof : ∀ m : ℕ, A m → ∀ a b (hb : W.toAffine.Nonsingular a b),
      (m : ℤ) • P = Affine.Point.some a b hb →
        (W.ΨSq m).eval x ≠ 0 ∧ a = (W.Φ m).eval x / (W.ΨSq m).eval x := by
    intro m hA a b hb e
    by_cases hs : (W.ΨSq m).eval x = 0
    · exact absurd (e.symm.trans (hA.1 hs)) (Affine.Point.some_ne_zero _)
    · obtain ⟨y', h', e'⟩ := hA.2 hs
      rw [e'] at e
      exact ⟨hs, (Affine.Point.some.inj e).1.symm⟩
  have zof : ∀ m : ℕ, A m → (m : ℤ) • P = 0 → (W.ΨSq m).eval x = 0 := by
    intro m hA e
    by_contra hs
    obtain ⟨y', h', e'⟩ := hA.2 hs
    exact Affine.Point.some_ne_zero _ (e'.symm.trans e)
  have mkA0 : ∀ m : ℕ, (W.ΨSq m).eval x = 0 → (m : ℤ) • P = 0 → A m :=
    fun m hs e => ⟨fun _ => e, fun hs' => absurd hs hs'⟩
  have mkA1 : ∀ (m : ℕ) (a b : K) (hb : W.toAffine.Nonsingular a b), (W.ΨSq m).eval x ≠ 0 →
      (m : ℤ) • P = Affine.Point.some a b hb → a = (W.Φ m).eval x / (W.ΨSq m).eval x → A m := by
    intro m a b hb hs e ha
    subst ha
    exact ⟨fun hs' => absurd hs' hs, fun _ => ⟨b, hb, e⟩⟩
  have A1 : A 1 := by
    refine mkA1 1 x y h (by simp) (by simp [hPdef]) (by simp)
  have A2 : A 2 := by
    have := HP K W hW
    obtain ⟨_, hd⟩ := this
    show (_ → _) ∧ (_ → _)
    simp only [Nat.cast_ofNat, ΨSq_two]
    exact hd x y h
  have hψ2 : W.Ψ₂Sq.eval x = 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ := by
    simp [WeierstrassCurve.Ψ₂Sq]
  have hφ2 : (W.Φ 2).eval x = x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈ := by
    simp [Φ_two]
  have step : ∀ m : ℕ, 1 ≤ m → A m → A (m + 1) → A (m + 2) := by
    intro m hm Am Am1
    have hc := HC K W ((m + 1 : ℕ) : ℤ)
    have i2 : ((m + 1 : ℕ) : ℤ) + 1 = ((m + 2 : ℕ) : ℤ) := by push_cast; ring
    have i0 : ((m + 1 : ℕ) : ℤ) - 1 = ((m : ℕ) : ℤ) := by push_cast; ring
    have hE := sq_sub K W ((m + 1 : ℕ) : ℤ)
    rw [i2, i0] at hc hE
    obtain ⟨hC, hC2⟩ := hc
    have hC' := congrArg (eval x) hC
    have hC2' := congrArg (eval x) hC2
    have hE' := congrArg (eval x) hE
    simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_C, eval_X, eval_ofNat] at hC' hC2' hE'
    have hD0 := HD K W hW m hm x
    have hD1 := HD K W hW (m + 1) (by omega) x
    have e2 : ((m + 2 : ℕ) : ℤ) • P = ((m + 1 : ℕ) : ℤ) • P + P := by
      rw [show ((m + 2 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) + 1 by push_cast; ring, add_zsmul, one_zsmul]
    have e0 : ((m : ℕ) : ℤ) • P = ((m + 1 : ℕ) : ℤ) • P - P := by
      rw [show ((m + 1 : ℕ) : ℤ) = ((m : ℕ) : ℤ) + 1 by push_cast; ring, add_zsmul, one_zsmul,
        add_sub_cancel_right]
    have e2' : ((m + 2 : ℕ) : ℤ) • P = ((m : ℕ) : ℤ) • P + (2 : ℤ) • P := by
      rw [← add_zsmul]; congr 1
    set s0 := (W.ΨSq ((m : ℕ) : ℤ)).eval x with hs0
    set s1 := (W.ΨSq ((m + 1 : ℕ) : ℤ)).eval x with hs1
    set s2 := (W.ΨSq ((m + 2 : ℕ) : ℤ)).eval x with hs2
    set f0 := (W.Φ ((m : ℕ) : ℤ)).eval x with hf0
    set f1 := (W.Φ ((m + 1 : ℕ) : ℤ)).eval x with hf1
    set f2 := (W.Φ ((m + 2 : ℕ) : ℤ)).eval x with hf2
    by_cases h1 : s1 = 0
    · have Q1 : ((m + 1 : ℕ) : ℤ) • P = 0 := Am1.1 h1
      have hf1 : f1 ≠ 0 := fun hf => hD1 ⟨hf, h1⟩
      rw [h1] at hE' hC'
      have hss : s2 * s0 = f1 ^ 2 := by linear_combination -hE'
      have hs2 : s2 ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hss; exact hf1 (pow_eq_zero_iff two_ne_zero |>.1 hss.symm)
      have hs0 : s0 ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hss; exact hf1 (pow_eq_zero_iff two_ne_zero |>.1 hss.symm)
      have e0n : ((m : ℕ) : ℤ) • P = Affine.Point.some x (W.toAffine.negY x y)
          ((WeierstrassCurve.Affine.nonsingular_neg ..).mpr h) := by
        rw [e0, Q1, zero_sub]; rfl
      have hx0 : x = f0 / s0 := (xof m Am _ _ _ e0n).2
      have hf0x : f0 = x * s0 := by rw [hx0]; field_simp
      have hkey : f2 * s0 = x * s2 * s0 := by
        rw [hf0x] at hC'; linear_combination hC' - 2 * x * hss
      have hx2 : x = f2 / s2 := by
        rw [eq_div_iff hs2]; exact mul_right_cancel₀ hs0 (by linear_combination -hkey)
      refine mkA1 (m + 2) x y h hs2 ?_ hx2
      rw [e2, Q1, zero_add]
    · obtain ⟨y1, hy1, Q1⟩ := Am1.2 h1
      set x1 := f1 / s1 with hx1def
      have hf1x : f1 = x1 * s1 := by rw [hx1def]; field_simp
      by_cases hx : x1 = x
      · by_cases h0 : s0 = 0
        · have Q0 : ((m : ℕ) : ℤ) • P = 0 := Am.1 h0
          have hf0 : f0 ≠ 0 := fun hf => hD0 ⟨hf, h0⟩
          rw [h0] at hC'
          rw [hf1x, hx] at hC' hC2'
          have hc1 : f0 * s2 = s1 ^ 2 * W.Ψ₂Sq.eval x := by
            rw [hψ2]; linear_combination hC'
          have hc2 : f2 * f0 = s1 ^ 2 * (W.Φ 2).eval x := by
            rw [hφ2]; linear_combination hC2'
          rw [Q0, zero_add] at e2'
          have hA2 := A2
          simp only [A, Nat.cast_ofNat, ΨSq_two] at hA2
          by_cases hp : W.Ψ₂Sq.eval x = 0
          · have hs2 : s2 = 0 := by
              rw [hp, mul_zero] at hc1
              exact (mul_eq_zero.1 hc1).resolve_left hf0
            exact mkA0 (m + 2) hs2 (e2'.trans (hA2.1 hp))
          · obtain ⟨y', h', e2p⟩ := hA2.2 hp
            have hs2 : s2 ≠ 0 := by
              intro hz; rw [hz, mul_zero] at hc1
              exact hp ((mul_eq_zero.1 hc1.symm).resolve_left (pow_ne_zero 2 h1))
            refine mkA1 (m + 2) _ _ h' hs2 (e2'.trans e2p) ?_
            rw [div_eq_div_iff hp hs2]
            have hz : f0 * ((W.Φ 2).eval x * s2 - f2 * W.Ψ₂Sq.eval x) = 0 := by
              linear_combination (W.Φ 2).eval x * hc1 - W.Ψ₂Sq.eval x * hc2
            have := (mul_eq_zero.1 hz).resolve_left hf0
            linear_combination this
        · obtain ⟨y0, hy0, Q0⟩ := Am.2 h0
          have hs2 : s2 = 0 := by
            rw [hf1x, hx] at hE'
            have : s2 * s0 = 0 := by linear_combination -hE'
            exact (mul_eq_zero.1 this).resolve_right h0
          refine mkA0 (m + 2) hs2 ?_
          rcases (Affine.Point.X_eq_iff (h₁ := hy1) (h₂ := h)).1 hx with hq | hq
          · exfalso
            have : ((m : ℕ) : ℤ) • P = 0 := by rw [e0, Q1, hq]; exact sub_self _
            exact Affine.Point.some_ne_zero _ (Q0.symm.trans this)
          · rw [e2, Q1, hq]; exact neg_add_cancel _
      · obtain ⟨x3, y3, h3, x4, y4, h4, ep, em, hsum⟩ := (HP K W hW).1 x1 y1 x y hy1 h hx
        have e0' : ((m : ℕ) : ℤ) • P = Affine.Point.some x4 y4 h4 := by rw [e0, Q1]; exact em
        obtain ⟨h0', hx4'⟩ := xof m Am _ _ _ e0'
        have h0 : s0 ≠ 0 := h0'
        have hx4 : x4 = f0 / s0 := hx4'
        have hf0x : f0 = x4 * s0 := by rw [hx4]; field_simp
        have hD : f1 - x * s1 ≠ 0 := by
          intro hz; apply hx; rw [hx1def, div_eq_iff h1]; linear_combination hz
        have hs2 : s2 ≠ 0 := by
          intro hz; apply hD
          have : (f1 - x * s1) ^ 2 = 0 := by rw [hE', hz, zero_mul]
          exact pow_eq_zero_iff two_ne_zero |>.1 this
        have hkey : s2 * s0 * x3 = f2 * s0 := by
          rw [hf0x, hf1x] at hC'
          rw [hf1x] at hE'
          linear_combination s1 ^ 2 * hsum - (x3 + x4) * hE' - hC'
        refine mkA1 (m + 2) x3 y3 h3 hs2 ?_ ?_
        · rw [e2, Q1]; exact ep
        · rw [eq_div_iff hs2]
          exact mul_right_cancel₀ h0 (by linear_combination hkey)
  have hall : ∀ m : ℕ, 1 ≤ m → A m ∧ A (m + 1) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact ⟨A1, A2⟩
    | succ k hk ih => exact ⟨ih.2, step k hk ih.1 ih.2⟩
  have An := (hall n hn).1
  exact ⟨zof n An, An.1⟩

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
