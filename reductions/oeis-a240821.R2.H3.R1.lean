import OMAReductions.R_oeis_a240821_R2

/-!
# Mortality bands for the Hofstadter--Huber recurrence

The proof forces a nonpositive lookup at a first candidate index affine in the
two lags. For the lower band the index is ⌈(8*n+19*k)/3⌉, and for the upper
band it is ⌊(5*n+16*k)/2⌋+1. For gaps one through four it is
⌊(18*k+10*n)/5⌋+1 above a fixed small threshold. Earlier recurrence evaluations
are certified as exact integer identities. The finite cases below the two
cutoffs are left explicitly in the remaining hypotheses.

Integer evaluation interface adapted from Air-crypto's checked reduction R2
(PR #168935). The new cases are proved here, not assumed.
Credit: @Hiphex.
-/

namespace DottyHofstadter
open OMA.S_oeis_a240821
open OMA.S_oeis_a240821

-- Integer evaluation interface adapted from Air-crypto, project reduction PR #168935.
namespace IntegerEvaluation

theorem seed {f : ℕ → ℕ} {n : ℕ} {i : ℤ}
    (hf : ∀ i, 1 ≤ i → i ≤ n → f i = i)
    (hi : 1 ≤ i) (hin : i ≤ n) :
    (f (Int.toNat i) : ℤ) = i := by
  rw [hf _ (by omega) (by omega)]
  omega

theorem step {f : ℕ → ℕ} {n k : ℕ} {i a b c e : ℤ}
    (hf : ∀ i, n < i → f (i - k) < i ∧ f (i - n) < i ∧
      f i = f (i - f (i - k)) + f (i - f (i - n)))
    (hi : (n : ℤ) < i) (hkn : k ≤ n)
    (ha : (f (Int.toNat (i - (k : ℤ))) : ℤ) = a)
    (hb : (f (Int.toNat (i - (n : ℤ))) : ℤ) = b)
    (hc : (f (Int.toNat (i - a)) : ℤ) = c)
    (he : (f (Int.toNat (i - b)) : ℤ) = e) :
    (f (Int.toNat i) : ℤ) = c + e := by
  have h := hf i.toNat (by omega)
  have hfk : ((i - (k : ℤ)).toNat) = i.toNat - k := by omega
  have hfn : ((i - (n : ℤ)).toNat) = i.toNat - n := by omega
  rw [hfk] at ha
  rw [hfn] at hb
  have hfc : (i - a).toNat = i.toNat - f (i.toNat - k) := by omega
  have hfe : (i - b).toNat = i.toNat - f (i.toNat - n) := by omega
  rw [hfc] at hc
  rw [hfe] at he
  omega

private theorem certify {f : ℕ → ℕ} {n k : ℕ} {i result p q j l a b c e : ℤ}
    (hf : ∀ i, n < i → f (i - k) < i ∧ f (i - n) < i ∧
      f i = f (i - f (i - k)) + f (i - f (i - n))) (hkn : k ≤ n)
    (ha : (f (Int.toNat p) : ℤ) = a) (hb : (f (Int.toNat q) : ℤ) = b)
    (hc : (f (Int.toNat j) : ℤ) = c) (he : (f (Int.toNat l) : ℤ) = e)
    (hi : (n : ℤ) < i) (hp : p = i - k) (hq : q = i - n)
    (hj : j = i - a) (hl : l = i - b) (hr : c + e = result) :
    (f (Int.toNat i) : ℤ) = result := by
  subst p q j l
  exact (step hf hi hkn ha hb hc he).trans hr

theorem lookup_lt {f : ℕ → ℕ} {n k : ℕ} {i a : ℤ}
    (hf : ∀ i, n < i → f (i - k) < i ∧ f (i - n) < i ∧
      f i = f (i - f (i - k)) + f (i - f (i - n)))
    (hi : (n : ℤ) < i) (hkn : k ≤ n)
    (ha : (f (Int.toNat (i - (k : ℤ))) : ℤ) = a) : a < i := by
  have h := (hf i.toNat (by omega)).1
  have hfk : ((i - (k : ℤ)).toNat) = i.toNat - k := by omega
  rw [hfk] at ha
  omega

end IntegerEvaluation
open IntegerEvaluation


set_option maxHeartbeats 2500000 in
private theorem lower0 (n k : ℕ) (t : ℤ) (hk : 0 < k) (hl : 7*k ≤ 2*n) (hr : n+2 ≤ 4*k) (ht : 3*t = 8*(n:ℤ)+19*(k:ℤ)) :
    ¬ Immortal n k := by
  rintro ⟨f,hf,hstep⟩
  let N : ℤ := (n : ℤ)
  let K : ℤ := (k : ℤ)
  have hN : N = (n : ℤ) := rfl
  have hK : K = (k : ℤ) := rfl
  have hkn : k ≤ n := by omega
  have H0 : (f (Int.toNat (1*t + 0*N + -13*K + 0)) : ℤ) = (1*t + 0*N + -13*K + 0) := by
    exact seed hf (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H1 : (f (Int.toNat (1*t + -1*N + -12*K + 0)) : ℤ) = (1*t + -1*N + -12*K + 0) := by
    exact seed hf (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H2 : (f (Int.toNat (0*t + 0*N + 1*K + 0)) : ℤ) = (0*t + 0*N + 1*K + 0) := by
    exact seed hf (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H3 : (f (Int.toNat (0*t + 1*N + 0*K + 0)) : ℤ) = (0*t + 1*N + 0*K + 0) := by
    exact seed hf (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H4 : (f (Int.toNat (1*t + 0*N + -12*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H0 H1 H2 H3 (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H5 : (f (Int.toNat (1*t + -1*N + -11*K + 0)) : ℤ) = (1*t + -1*N + -11*K + 0) := by
    exact seed hf (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H6 : (f (Int.toNat (1*t + 0*N + -11*K + 0)) : ℤ) = (1*t + 0*N + -12*K + 0) := by
    exact certify hstep hkn H4 H5 H1 H3 (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H7 : (f (Int.toNat (1*t + -1*N + -10*K + 0)) : ℤ) = (1*t + -1*N + -10*K + 0) := by
    exact seed hf (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H8 : (f (Int.toNat (0*t + 0*N + 2*K + 0)) : ℤ) = (0*t + 0*N + 2*K + 0) := by
    exact seed hf (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H9 : (f (Int.toNat (1*t + 0*N + -10*K + 0)) : ℤ) = (0*t + 1*N + 2*K + 0) := by
    exact certify hstep hkn H6 H7 H8 H3 (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H10 : (f (Int.toNat (1*t + -1*N + -9*K + 0)) : ℤ) = (1*t + -1*N + -9*K + 0) := by
    exact seed hf (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H11 : (f (Int.toNat (1*t + 0*N + -9*K + 0)) : ℤ) = (1*t + 0*N + -11*K + 0) := by
    exact certify hstep hkn H9 H10 H5 H3 (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H12 : (f (Int.toNat (1*t + -2*N + -8*K + 0)) : ℤ) = (1*t + -2*N + -8*K + 0) := by
    exact seed hf (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H13 : (f (Int.toNat (1*t + -1*N + -8*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H10 H12 H2 H3 (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H14 : (f (Int.toNat (0*t + 0*N + 3*K + 0)) : ℤ) = (0*t + 0*N + 3*K + 0) := by
    exact seed hf (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H15 : (f (Int.toNat (1*t + 0*N + -8*K + 0)) : ℤ) = (1*t + -1*N + -6*K + 0) := by
    exact certify hstep hkn H11 H13 H14 H10 (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H16 : (f (Int.toNat (1*t + -2*N + -7*K + 0)) : ℤ) = (1*t + -2*N + -7*K + 0) := by
    exact seed hf (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H17 : (f (Int.toNat (1*t + -1*N + -7*K + 0)) : ℤ) = (1*t + -1*N + -8*K + 0) := by
    exact certify hstep hkn H13 H16 H12 H3 (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H18 : (f (Int.toNat (0*t + 1*N + -1*K + 0)) : ℤ) = (0*t + 1*N + -1*K + 0) := by
    exact seed hf (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H19 : (f (Int.toNat (0*t + 1*N + 1*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H3 H2 H2 H3 (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H20 : (f (Int.toNat (1*t + 0*N + -7*K + 0)) : ℤ) = (0*t + 2*N + 0*K + 0) := by
    exact certify hstep hkn H15 H17 H18 H19 (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H21 : (f (Int.toNat (1*t + -2*N + -6*K + 0)) : ℤ) = (1*t + -2*N + -6*K + 0) := by
    exact seed hf (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H22 : (f (Int.toNat (1*t + -1*N + -6*K + 0)) : ℤ) = (0*t + 1*N + 2*K + 0) := by
    exact certify hstep hkn H17 H21 H8 H3 (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H23 : (f (Int.toNat (1*t + 0*N + -6*K + 0)) : ℤ) = (1*t + -1*N + -5*K + 0) := by
    exact certify hstep hkn H20 H22 H21 H13 (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H24 : (f (Int.toNat (1*t + -3*N + -5*K + 0)) : ℤ) = (1*t + -3*N + -5*K + 0) := by
    exact seed hf (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H25 : (f (Int.toNat (1*t + -2*N + -5*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H21 H24 H2 H3 (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H26 : (f (Int.toNat (1*t + -1*N + -5*K + 0)) : ℤ) = (2*t + -4*N + -13*K + 0) := by
    exact certify hstep hkn H22 H25 H16 H21 (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H27 : (f (Int.toNat (-1*t + 4*N + 5*K + 0)) : ℤ) = (-1*t + 4*N + 5*K + 0) := by
    exact seed hf (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H28 : (f (Int.toNat (-1*t + 3*N + 6*K + 0)) : ℤ) = (-1*t + 3*N + 6*K + 0) := by
    exact seed hf (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H29 : (f (Int.toNat (-1*t + 4*N + 6*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H27 H28 H2 H3 (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H30 : (f (Int.toNat (-1*t + 3*N + 7*K + 0)) : ℤ) = (-1*t + 3*N + 7*K + 0) := by
    exact seed hf (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H31 : (f (Int.toNat (-1*t + 4*N + 7*K + 0)) : ℤ) = (-1*t + 4*N + 6*K + 0) := by
    exact certify hstep hkn H29 H30 H28 H3 (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H32 : (f (Int.toNat (-1*t + 3*N + 8*K + 0)) : ℤ) = (-1*t + 3*N + 8*K + 0) := by
    exact seed hf (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H33 : (f (Int.toNat (-1*t + 4*N + 8*K + 0)) : ℤ) = (0*t + 1*N + 2*K + 0) := by
    exact certify hstep hkn H31 H32 H8 H3 (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H34 : (f (Int.toNat (1*t + 0*N + -5*K + 0)) : ℤ) = (0*t + 2*N + 2*K + 0) := by
    exact certify hstep hkn H23 H26 H3 H33 (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H35 : (f (Int.toNat (1*t + -3*N + -4*K + 0)) : ℤ) = (1*t + -3*N + -4*K + 0) := by
    exact seed hf (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H36 : (f (Int.toNat (1*t + -2*N + -4*K + 0)) : ℤ) = (1*t + -2*N + -5*K + 0) := by
    exact certify hstep hkn H25 H35 H24 H3 (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H37 : (f (Int.toNat (-1*t + 2*N + 9*K + 0)) : ℤ) = (-1*t + 2*N + 9*K + 0) := by
    exact seed hf (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H38 : (f (Int.toNat (-1*t + 3*N + 9*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H32 H37 H2 H3 (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H39 : (f (Int.toNat (1*t + -1*N + -4*K + 0)) : ℤ) = (0*t + 2*N + 2*K + 0) := by
    exact certify hstep hkn H26 H36 H38 H19 (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H40 : (f (Int.toNat (1*t + 0*N + -4*K + 0)) : ℤ) = (2*t + -4*N + -12*K + 0) := by
    exact certify hstep hkn H34 H39 H21 H21 (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H41 : (f (Int.toNat (1*t + -3*N + -3*K + 0)) : ℤ) = (1*t + -3*N + -3*K + 0) := by
    exact seed hf (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H42 : (f (Int.toNat (1*t + -2*N + -3*K + 0)) : ℤ) = (0*t + 1*N + 2*K + 0) := by
    exact certify hstep hkn H36 H41 H8 H3 (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H43 : (f (Int.toNat (1*t + -1*N + -3*K + 0)) : ℤ) = (1*t + -2*N + -4*K + 0) := by
    exact certify hstep hkn H39 H42 H24 H25 (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H44 : (f (Int.toNat (-1*t + 4*N + 9*K + 0)) : ℤ) = (-2*t + 6*N + 15*K + 0) := by
    exact certify hstep hkn H33 H38 H30 H32 (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H45 : (f (Int.toNat (0*t + 2*N + -4*K + 0)) : ℤ) = (0*t + 2*N + -4*K + 0) := by
    exact seed hf (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H46 : (f (Int.toNat (0*t + 1*N + -3*K + 0)) : ℤ) = (0*t + 1*N + -3*K + 0) := by
    exact seed hf (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H47 : (f (Int.toNat (0*t + 2*N + -3*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H45 H46 H2 H3 (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H48 : (f (Int.toNat (0*t + 1*N + -2*K + 0)) : ℤ) = (0*t + 1*N + -2*K + 0) := by
    exact seed hf (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H49 : (f (Int.toNat (0*t + 2*N + -2*K + 0)) : ℤ) = (0*t + 2*N + -3*K + 0) := by
    exact certify hstep hkn H47 H48 H46 H3 (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H50 : (f (Int.toNat (0*t + 2*N + -1*K + 0)) : ℤ) = (0*t + 1*N + 2*K + 0) := by
    exact certify hstep hkn H49 H18 H8 H3 (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H51 : (f (Int.toNat (0*t + 2*N + 0*K + 0)) : ℤ) = (0*t + 2*N + -2*K + 0) := by
    exact certify hstep hkn H50 H3 H48 H3 (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H52 : (f (Int.toNat (0*t + 2*N + 1*K + 0)) : ℤ) = (0*t + 1*N + 3*K + 0) := by
    exact certify hstep hkn H51 H19 H14 H3 (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H53 : (f (Int.toNat (1*t + 0*N + -3*K + 0)) : ℤ) = (-2*t + 7*N + 18*K + 0) := by
    exact certify hstep hkn H40 H43 H44 H52 (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H54 : (f (Int.toNat (1*t + -3*N + -2*K + 0)) : ℤ) = (1*t + -3*N + -2*K + 0) := by
    exact seed hf (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H55 : (f (Int.toNat (1*t + -2*N + -2*K + 0)) : ℤ) = (1*t + -2*N + -4*K + 0) := by
    exact certify hstep hkn H42 H54 H35 H3 (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H56 : (f (Int.toNat (0*t + 1*N + 2*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H19 H8 H2 H3 (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H57 : (f (Int.toNat (1*t + -1*N + -2*K + 0)) : ℤ) = (0*t + 2*N + 2*K + 0) := by
    exact certify hstep hkn H43 H55 H56 H56 (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H58 : (f (Int.toNat (3*t + -7*N + -20*K + 0)) : ℤ) = (3*t + -7*N + -20*K + 0) := by
    exact seed hf (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H59 : (f (Int.toNat (1*t + 0*N + -2*K + 0)) : ℤ) = (4*t + -9*N + -25*K + 0) := by
    exact certify hstep hkn H53 H57 H58 H36 (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H60 : (f (Int.toNat (1*t + -4*N + -1*K + 0)) : ℤ) = (1*t + -4*N + -1*K + 0) := by
    exact seed hf (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H61 : (f (Int.toNat (1*t + -3*N + -1*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H54 H60 H2 H3 (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H62 : (f (Int.toNat (1*t + -2*N + -1*K + 0)) : ℤ) = (1*t + -3*N + 1*K + 0) := by
    exact certify hstep hkn H55 H61 H14 H54 (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H63 : (f (Int.toNat (1*t + -1*N + -1*K + 0)) : ℤ) = (1*t + -1*N + -6*K + 0) := by
    exact certify hstep hkn H57 H62 H41 H49 (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H64 : (f (Int.toNat (-3*t + 9*N + 19*K + 0)) : ℤ) = (-3*t + 9*N + 19*K + 0) := by
    exact seed hf (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H65 : (f (Int.toNat (-3*t + 8*N + 20*K + 0)) : ℤ) = (-3*t + 8*N + 20*K + 0) := by
    exact seed hf (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H66 : (f (Int.toNat (-3*t + 9*N + 20*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H64 H65 H2 H3 (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H67 : (f (Int.toNat (-3*t + 8*N + 21*K + 0)) : ℤ) = (-3*t + 8*N + 21*K + 0) := by
    exact seed hf (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H68 : (f (Int.toNat (-3*t + 9*N + 21*K + 0)) : ℤ) = (-3*t + 9*N + 20*K + 0) := by
    exact certify hstep hkn H66 H67 H65 H3 (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H69 : (f (Int.toNat (-3*t + 8*N + 22*K + 0)) : ℤ) = (-3*t + 8*N + 22*K + 0) := by
    exact seed hf (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H70 : (f (Int.toNat (-3*t + 9*N + 22*K + 0)) : ℤ) = (0*t + 1*N + 2*K + 0) := by
    exact certify hstep hkn H68 H69 H8 H3 (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H71 : (f (Int.toNat (-3*t + 7*N + 23*K + 0)) : ℤ) = (-3*t + 7*N + 23*K + 0) := by
    exact seed hf (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H72 : (f (Int.toNat (-3*t + 8*N + 23*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H69 H71 H2 H3 (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H73 : (f (Int.toNat (-3*t + 9*N + 23*K + 0)) : ℤ) = (-6*t + 16*N + 43*K + 0) := by
    exact certify hstep hkn H70 H72 H67 H69 (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H74 : (f (Int.toNat (-3*t + 7*N + 24*K + 0)) : ℤ) = (-3*t + 7*N + 24*K + 0) := by
    exact seed hf (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H75 : (f (Int.toNat (-3*t + 8*N + 24*K + 0)) : ℤ) = (-3*t + 8*N + 23*K + 0) := by
    exact certify hstep hkn H72 H74 H71 H3 (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H76 : (f (Int.toNat (3*t + -7*N + -19*K + 0)) : ℤ) = (3*t + -7*N + -19*K + 0) := by
    exact seed hf (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H77 : (f (Int.toNat (-3*t + 9*N + 24*K + 0)) : ℤ) = (3*t + -6*N + -18*K + 0) := by
    exact certify hstep hkn H73 H75 H76 H19 (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H78 : (f (Int.toNat (0*t + 1*N + 3*K + 0)) : ℤ) = (0*t + 1*N + 2*K + 0) := by
    exact certify hstep hkn H56 H14 H8 H3 (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H79 : (f (Int.toNat (0*t + -1*N + 4*K + 0)) : ℤ) = (0*t + -1*N + 4*K + 0) := by
    exact seed hf (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H80 : (f (Int.toNat (0*t + 0*N + 4*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H14 H79 H2 H3 (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H81 : (f (Int.toNat (0*t + 1*N + 4*K + 0)) : ℤ) = (0*t + 0*N + 5*K + 0) := by
    exact certify hstep hkn H78 H80 H8 H14 (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H82 : (f (Int.toNat (0*t + -1*N + 5*K + 0)) : ℤ) = (0*t + -1*N + 5*K + 0) := by
    exact seed hf (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H83 : (f (Int.toNat (0*t + 0*N + 5*K + 0)) : ℤ) = (0*t + 0*N + 4*K + 0) := by
    exact certify hstep hkn H80 H82 H79 H3 (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H84 : (f (Int.toNat (0*t + 1*N + 5*K + 0)) : ℤ) = (0*t + 2*N + 1*K + 0) := by
    exact certify hstep hkn H81 H83 H3 H19 (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H85 : (f (Int.toNat (1*t + 0*N + -1*K + 0)) : ℤ) = (3*t + -4*N + -17*K + 0) := by
    exact certify hstep hkn H59 H63 H77 H84 (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H86 : (f (Int.toNat (1*t + -4*N + 0*K + 0)) : ℤ) = (1*t + -4*N + 0*K + 0) := by
    exact seed hf (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H87 : (f (Int.toNat (1*t + -3*N + 0*K + 0)) : ℤ) = (1*t + -3*N + -1*K + 0) := by
    exact certify hstep hkn H61 H86 H60 H3 (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H88 : (f (Int.toNat (1*t + -2*N + 0*K + 0)) : ℤ) = (0*t + 2*N + 0*K + 0) := by
    exact certify hstep hkn H62 H87 H18 H19 (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H89 : (f (Int.toNat (0*t + -1*N + 6*K + 0)) : ℤ) = (0*t + -1*N + 6*K + 0) := by
    exact seed hf (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H90 : (f (Int.toNat (0*t + 0*N + 6*K + 0)) : ℤ) = (0*t + 1*N + 2*K + 0) := by
    exact certify hstep hkn H83 H89 H8 H3 (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H91 : (f (Int.toNat (1*t + -1*N + 0*K + 0)) : ℤ) = (1*t + -2*N + 1*K + 0) := by
    exact certify hstep hkn H63 H88 H90 H87 (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega) (by clear * - hk hl hr ht hN hK; omega)
  have H := lookup_lt (i := (1*t + 0*N + 0*K + 0)) hstep (by clear * - hk hl hr ht hN hK; omega) hkn
    (show (f (Int.toNat ((1*t + 0*N + 0*K + 0) - (k : ℤ))) : ℤ) = (3*t + -4*N + -17*K + 0) by
      rw [show (1*t + 0*N + 0*K + 0) - (k : ℤ) = (1*t + 0*N + -1*K + 0) from (by clear * - hk hl hr ht hN hK; omega)]
      exact H85)
  clear * - hk hl hr ht hN hK H
  omega

set_option maxHeartbeats 2500000 in
private theorem lower1 (n k : ℕ) (t : ℤ) (hk : 0 < k) (hl : 7*k ≤ 2*n) (hr : n+2 ≤ 4*k) (hA : 8*(n:ℤ)+19*(k:ℤ)+1 ≤ 3*t) (hB : 3*t ≤ 8*(n:ℤ)+19*(k:ℤ)+2) :
    ¬ Immortal n k := by
  rintro ⟨f,hf,hstep⟩
  let N : ℤ := (n : ℤ)
  let K : ℤ := (k : ℤ)
  have hN : N = (n : ℤ) := rfl
  have hK : K = (k : ℤ) := rfl
  have hkn : k ≤ n := by omega
  have edge : n+3 ≤ 4*k ∨ 3*t = 8*(n:ℤ)+19*(k:ℤ)+1 := by
    by_cases he : n+3 ≤ 4*k
    · exact Or.inl he
    · right
      have hn : n+2=4*k := by omega
      have heq : (n:ℤ)+2=4*(k:ℤ) := by exact_mod_cast hn
      by_contra ha
      have G : 3*t = 8*(n:ℤ)+19*(k:ℤ)+2 := by omega
      have F : 3*(t-17*(k:ℤ)) = -14 := by omega
      omega
  have H0 : (f (Int.toNat (1*t + 0*N + -13*K + 0)) : ℤ) = (1*t + 0*N + -13*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H1 : (f (Int.toNat (1*t + -1*N + -12*K + 0)) : ℤ) = (1*t + -1*N + -12*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H2 : (f (Int.toNat (0*t + 0*N + 1*K + 0)) : ℤ) = (0*t + 0*N + 1*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H3 : (f (Int.toNat (0*t + 1*N + 0*K + 0)) : ℤ) = (0*t + 1*N + 0*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H4 : (f (Int.toNat (1*t + 0*N + -12*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H0 H1 H2 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H5 : (f (Int.toNat (1*t + -1*N + -11*K + 0)) : ℤ) = (1*t + -1*N + -11*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H6 : (f (Int.toNat (1*t + 0*N + -11*K + 0)) : ℤ) = (1*t + 0*N + -12*K + 0) := by
    exact certify hstep hkn H4 H5 H1 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H7 : (f (Int.toNat (1*t + -1*N + -10*K + 0)) : ℤ) = (1*t + -1*N + -10*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H8 : (f (Int.toNat (0*t + 0*N + 2*K + 0)) : ℤ) = (0*t + 0*N + 2*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H9 : (f (Int.toNat (1*t + 0*N + -10*K + 0)) : ℤ) = (0*t + 1*N + 2*K + 0) := by
    exact certify hstep hkn H6 H7 H8 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H10 : (f (Int.toNat (1*t + -1*N + -9*K + 0)) : ℤ) = (1*t + -1*N + -9*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H11 : (f (Int.toNat (1*t + 0*N + -9*K + 0)) : ℤ) = (1*t + 0*N + -11*K + 0) := by
    exact certify hstep hkn H9 H10 H5 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H12 : (f (Int.toNat (1*t + -2*N + -8*K + 0)) : ℤ) = (1*t + -2*N + -8*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H13 : (f (Int.toNat (1*t + -1*N + -8*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H10 H12 H2 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H14 : (f (Int.toNat (0*t + 0*N + 3*K + 0)) : ℤ) = (0*t + 0*N + 3*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H15 : (f (Int.toNat (1*t + 0*N + -8*K + 0)) : ℤ) = (1*t + -1*N + -6*K + 0) := by
    exact certify hstep hkn H11 H13 H14 H10 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H16 : (f (Int.toNat (1*t + -2*N + -7*K + 0)) : ℤ) = (1*t + -2*N + -7*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H17 : (f (Int.toNat (1*t + -1*N + -7*K + 0)) : ℤ) = (1*t + -1*N + -8*K + 0) := by
    exact certify hstep hkn H13 H16 H12 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H18 : (f (Int.toNat (0*t + 1*N + -1*K + 0)) : ℤ) = (0*t + 1*N + -1*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H19 : (f (Int.toNat (0*t + 1*N + 1*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H3 H2 H2 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H20 : (f (Int.toNat (1*t + 0*N + -7*K + 0)) : ℤ) = (0*t + 2*N + 0*K + 0) := by
    exact certify hstep hkn H15 H17 H18 H19 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H21 : (f (Int.toNat (1*t + -2*N + -6*K + 0)) : ℤ) = (1*t + -2*N + -6*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H22 : (f (Int.toNat (1*t + -1*N + -6*K + 0)) : ℤ) = (0*t + 1*N + 2*K + 0) := by
    exact certify hstep hkn H17 H21 H8 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H23 : (f (Int.toNat (1*t + 0*N + -6*K + 0)) : ℤ) = (1*t + -1*N + -5*K + 0) := by
    exact certify hstep hkn H20 H22 H21 H13 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H24 : (f (Int.toNat (1*t + -3*N + -5*K + 0)) : ℤ) = (1*t + -3*N + -5*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H25 : (f (Int.toNat (1*t + -2*N + -5*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H21 H24 H2 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H26 : (f (Int.toNat (1*t + -1*N + -5*K + 0)) : ℤ) = (2*t + -4*N + -13*K + 0) := by
    exact certify hstep hkn H22 H25 H16 H21 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H27 : (f (Int.toNat (-1*t + 4*N + 5*K + 0)) : ℤ) = (-1*t + 4*N + 5*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H28 : (f (Int.toNat (-1*t + 3*N + 6*K + 0)) : ℤ) = (-1*t + 3*N + 6*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H29 : (f (Int.toNat (-1*t + 4*N + 6*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H27 H28 H2 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H30 : (f (Int.toNat (-1*t + 3*N + 7*K + 0)) : ℤ) = (-1*t + 3*N + 7*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H31 : (f (Int.toNat (-1*t + 4*N + 7*K + 0)) : ℤ) = (-1*t + 4*N + 6*K + 0) := by
    exact certify hstep hkn H29 H30 H28 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H32 : (f (Int.toNat (-1*t + 3*N + 8*K + 0)) : ℤ) = (-1*t + 3*N + 8*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H33 : (f (Int.toNat (-1*t + 4*N + 8*K + 0)) : ℤ) = (0*t + 1*N + 2*K + 0) := by
    exact certify hstep hkn H31 H32 H8 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H34 : (f (Int.toNat (1*t + 0*N + -5*K + 0)) : ℤ) = (0*t + 2*N + 2*K + 0) := by
    exact certify hstep hkn H23 H26 H3 H33 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H35 : (f (Int.toNat (1*t + -3*N + -4*K + 0)) : ℤ) = (1*t + -3*N + -4*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H36 : (f (Int.toNat (1*t + -2*N + -4*K + 0)) : ℤ) = (1*t + -2*N + -5*K + 0) := by
    exact certify hstep hkn H25 H35 H24 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H37 : (f (Int.toNat (-1*t + 2*N + 9*K + 0)) : ℤ) = (-1*t + 2*N + 9*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H38 : (f (Int.toNat (-1*t + 3*N + 9*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H32 H37 H2 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H39 : (f (Int.toNat (1*t + -1*N + -4*K + 0)) : ℤ) = (0*t + 2*N + 2*K + 0) := by
    exact certify hstep hkn H26 H36 H38 H19 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H40 : (f (Int.toNat (1*t + 0*N + -4*K + 0)) : ℤ) = (2*t + -4*N + -12*K + 0) := by
    exact certify hstep hkn H34 H39 H21 H21 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H41 : (f (Int.toNat (1*t + -3*N + -3*K + 0)) : ℤ) = (1*t + -3*N + -3*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H42 : (f (Int.toNat (1*t + -2*N + -3*K + 0)) : ℤ) = (0*t + 1*N + 2*K + 0) := by
    exact certify hstep hkn H36 H41 H8 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H43 : (f (Int.toNat (1*t + -1*N + -3*K + 0)) : ℤ) = (1*t + -2*N + -4*K + 0) := by
    exact certify hstep hkn H39 H42 H24 H25 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H44 : (f (Int.toNat (-1*t + 4*N + 9*K + 0)) : ℤ) = (-2*t + 6*N + 15*K + 0) := by
    exact certify hstep hkn H33 H38 H30 H32 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H45 : (f (Int.toNat (0*t + 2*N + -4*K + 0)) : ℤ) = (0*t + 2*N + -4*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H46 : (f (Int.toNat (0*t + 1*N + -3*K + 0)) : ℤ) = (0*t + 1*N + -3*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H47 : (f (Int.toNat (0*t + 2*N + -3*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H45 H46 H2 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H48 : (f (Int.toNat (0*t + 1*N + -2*K + 0)) : ℤ) = (0*t + 1*N + -2*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H49 : (f (Int.toNat (0*t + 2*N + -2*K + 0)) : ℤ) = (0*t + 2*N + -3*K + 0) := by
    exact certify hstep hkn H47 H48 H46 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H50 : (f (Int.toNat (0*t + 2*N + -1*K + 0)) : ℤ) = (0*t + 1*N + 2*K + 0) := by
    exact certify hstep hkn H49 H18 H8 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H51 : (f (Int.toNat (0*t + 2*N + 0*K + 0)) : ℤ) = (0*t + 2*N + -2*K + 0) := by
    exact certify hstep hkn H50 H3 H48 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H52 : (f (Int.toNat (0*t + 2*N + 1*K + 0)) : ℤ) = (0*t + 1*N + 3*K + 0) := by
    exact certify hstep hkn H51 H19 H14 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H53 : (f (Int.toNat (1*t + 0*N + -3*K + 0)) : ℤ) = (-2*t + 7*N + 18*K + 0) := by
    exact certify hstep hkn H40 H43 H44 H52 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H54 : (f (Int.toNat (1*t + -3*N + -2*K + 0)) : ℤ) = (1*t + -3*N + -2*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H55 : (f (Int.toNat (1*t + -2*N + -2*K + 0)) : ℤ) = (1*t + -2*N + -4*K + 0) := by
    exact certify hstep hkn H42 H54 H35 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H56 : (f (Int.toNat (0*t + 1*N + 2*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H19 H8 H2 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H57 : (f (Int.toNat (1*t + -1*N + -2*K + 0)) : ℤ) = (0*t + 2*N + 2*K + 0) := by
    exact certify hstep hkn H43 H55 H56 H56 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H58 : (f (Int.toNat (3*t + -7*N + -20*K + 0)) : ℤ) = (3*t + -7*N + -20*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H59 : (f (Int.toNat (1*t + 0*N + -2*K + 0)) : ℤ) = (4*t + -9*N + -25*K + 0) := by
    exact certify hstep hkn H53 H57 H58 H36 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H60 : (f (Int.toNat (1*t + -4*N + -1*K + 0)) : ℤ) = (1*t + -4*N + -1*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H61 : (f (Int.toNat (1*t + -3*N + -1*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H54 H60 H2 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H62 : (f (Int.toNat (1*t + -2*N + -1*K + 0)) : ℤ) = (1*t + -3*N + 1*K + 0) := by
    exact certify hstep hkn H55 H61 H14 H54 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H63 : (f (Int.toNat (1*t + -1*N + -1*K + 0)) : ℤ) = (1*t + -1*N + -6*K + 0) := by
    exact certify hstep hkn H57 H62 H41 H49 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H64 : (f (Int.toNat (-3*t + 9*N + 19*K + 0)) : ℤ) = (-3*t + 9*N + 19*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H65 : (f (Int.toNat (-3*t + 8*N + 20*K + 0)) : ℤ) = (-3*t + 8*N + 20*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H66 : (f (Int.toNat (-3*t + 9*N + 20*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H64 H65 H2 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H67 : (f (Int.toNat (-3*t + 8*N + 21*K + 0)) : ℤ) = (-3*t + 8*N + 21*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H68 : (f (Int.toNat (-3*t + 9*N + 21*K + 0)) : ℤ) = (-3*t + 9*N + 20*K + 0) := by
    exact certify hstep hkn H66 H67 H65 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H69 : (f (Int.toNat (-3*t + 8*N + 22*K + 0)) : ℤ) = (-3*t + 8*N + 22*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H70 : (f (Int.toNat (-3*t + 9*N + 22*K + 0)) : ℤ) = (0*t + 1*N + 2*K + 0) := by
    exact certify hstep hkn H68 H69 H8 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H71 : (f (Int.toNat (-3*t + 7*N + 23*K + 0)) : ℤ) = (-3*t + 7*N + 23*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK edge; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H72 : (f (Int.toNat (-3*t + 8*N + 23*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H69 H71 H2 H3 (by clear * - hk hl hr hA hB hN hK edge; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H73 : (f (Int.toNat (-3*t + 9*N + 23*K + 0)) : ℤ) = (-6*t + 16*N + 43*K + 0) := by
    exact certify hstep hkn H70 H72 H67 H69 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H74 : (f (Int.toNat (-3*t + 7*N + 24*K + 0)) : ℤ) = (-3*t + 7*N + 24*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H75 : (f (Int.toNat (-3*t + 8*N + 24*K + 0)) : ℤ) = (-3*t + 8*N + 23*K + 0) := by
    exact certify hstep hkn H72 H74 H71 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H76 : (f (Int.toNat (3*t + -8*N + -19*K + 0)) : ℤ) = (3*t + -8*N + -19*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H77 : (f (Int.toNat (3*t + -7*N + -19*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H58 H76 H2 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H78 : (f (Int.toNat (-3*t + 9*N + 24*K + 0)) : ℤ) = (0*t + 2*N + 2*K + 0) := by
    exact certify hstep hkn H73 H75 H77 H19 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H79 : (f (Int.toNat (0*t + 1*N + 3*K + 0)) : ℤ) = (0*t + 1*N + 2*K + 0) := by
    exact certify hstep hkn H56 H14 H8 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H80 : (f (Int.toNat (0*t + -1*N + 4*K + 0)) : ℤ) = (0*t + -1*N + 4*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H81 : (f (Int.toNat (0*t + 0*N + 4*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H14 H80 H2 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H82 : (f (Int.toNat (0*t + 1*N + 4*K + 0)) : ℤ) = (0*t + 0*N + 5*K + 0) := by
    exact certify hstep hkn H79 H81 H8 H14 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H83 : (f (Int.toNat (0*t + -1*N + 5*K + 0)) : ℤ) = (0*t + -1*N + 5*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H84 : (f (Int.toNat (0*t + 0*N + 5*K + 0)) : ℤ) = (0*t + 0*N + 4*K + 0) := by
    exact certify hstep hkn H81 H83 H80 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H85 : (f (Int.toNat (0*t + 1*N + 5*K + 0)) : ℤ) = (0*t + 2*N + 1*K + 0) := by
    exact certify hstep hkn H82 H84 H3 H19 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H86 : (f (Int.toNat (1*t + 0*N + -1*K + 0)) : ℤ) = (0*t + 4*N + 3*K + 0) := by
    exact certify hstep hkn H59 H63 H78 H85 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H87 : (f (Int.toNat (1*t + -4*N + 0*K + 0)) : ℤ) = (1*t + -4*N + 0*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H88 : (f (Int.toNat (1*t + -3*N + 0*K + 0)) : ℤ) = (1*t + -3*N + -1*K + 0) := by
    exact certify hstep hkn H61 H87 H60 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H89 : (f (Int.toNat (1*t + -2*N + 0*K + 0)) : ℤ) = (0*t + 2*N + 0*K + 0) := by
    exact certify hstep hkn H62 H88 H18 H19 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H90 : (f (Int.toNat (0*t + -1*N + 6*K + 0)) : ℤ) = (0*t + -1*N + 6*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H91 : (f (Int.toNat (0*t + 0*N + 6*K + 0)) : ℤ) = (0*t + 1*N + 2*K + 0) := by
    exact certify hstep hkn H84 H90 H8 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H92 : (f (Int.toNat (1*t + -1*N + 0*K + 0)) : ℤ) = (1*t + -2*N + 1*K + 0) := by
    exact certify hstep hkn H63 H89 H91 H88 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H := lookup_lt (i := (1*t + 0*N + 0*K + 0)) hstep (by clear * - hk hl hr hA hB hN hK; omega) hkn
    (show (f (Int.toNat ((1*t + 0*N + 0*K + 0) - (k : ℤ))) : ℤ) = (0*t + 4*N + 3*K + 0) by
      rw [show (1*t + 0*N + 0*K + 0) - (k : ℤ) = (1*t + 0*N + -1*K + 0) from (by clear * - hk hl hr hA hB hN hK; omega)]
      exact H86)
  clear * - hk hl hr hA hB hN hK H
  omega

set_option maxHeartbeats 2500000 in
private theorem upper (n k : ℕ) (t : ℤ) (hk : 30 ≤ k) (hl : 47*k ≤ 10*n) (hr : 4*n ≤ 21*k) (hA : 5*(n:ℤ)+16*(k:ℤ)+1 ≤ 2*t) (hB : 2*t ≤ 5*(n:ℤ)+16*(k:ℤ)+2) :
    ¬ Immortal n k := by
  rintro ⟨f,hf,hstep⟩
  let N : ℤ := (n : ℤ)
  let K : ℤ := (k : ℤ)
  have hN : N = (n : ℤ) := rfl
  have hK : K = (k : ℤ) := rfl
  have hkn : k ≤ n := by omega
  have H0 : (f (Int.toNat (1*t + 0*N + -16*K + 0)) : ℤ) = (1*t + 0*N + -16*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H1 : (f (Int.toNat (1*t + -1*N + -15*K + 0)) : ℤ) = (1*t + -1*N + -15*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H2 : (f (Int.toNat (0*t + 0*N + 1*K + 0)) : ℤ) = (0*t + 0*N + 1*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H3 : (f (Int.toNat (0*t + 1*N + 0*K + 0)) : ℤ) = (0*t + 1*N + 0*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H4 : (f (Int.toNat (1*t + 0*N + -15*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H0 H1 H2 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H5 : (f (Int.toNat (1*t + -1*N + -14*K + 0)) : ℤ) = (1*t + -1*N + -14*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H6 : (f (Int.toNat (1*t + 0*N + -14*K + 0)) : ℤ) = (1*t + 0*N + -15*K + 0) := by
    exact certify hstep hkn H4 H5 H1 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H7 : (f (Int.toNat (1*t + -1*N + -13*K + 0)) : ℤ) = (1*t + -1*N + -13*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H8 : (f (Int.toNat (0*t + 0*N + 2*K + 0)) : ℤ) = (0*t + 0*N + 2*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H9 : (f (Int.toNat (1*t + 0*N + -13*K + 0)) : ℤ) = (0*t + 1*N + 2*K + 0) := by
    exact certify hstep hkn H6 H7 H8 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H10 : (f (Int.toNat (1*t + -1*N + -12*K + 0)) : ℤ) = (1*t + -1*N + -12*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H11 : (f (Int.toNat (1*t + 0*N + -12*K + 0)) : ℤ) = (1*t + 0*N + -14*K + 0) := by
    exact certify hstep hkn H9 H10 H5 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H12 : (f (Int.toNat (1*t + -1*N + -11*K + 0)) : ℤ) = (1*t + -1*N + -11*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H13 : (f (Int.toNat (0*t + 0*N + 3*K + 0)) : ℤ) = (0*t + 0*N + 3*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H14 : (f (Int.toNat (1*t + 0*N + -11*K + 0)) : ℤ) = (0*t + 1*N + 3*K + 0) := by
    exact certify hstep hkn H11 H12 H13 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H15 : (f (Int.toNat (1*t + -2*N + -10*K + 0)) : ℤ) = (1*t + -2*N + -10*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H16 : (f (Int.toNat (1*t + -1*N + -10*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H12 H15 H2 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H17 : (f (Int.toNat (1*t + 0*N + -10*K + 0)) : ℤ) = (2*t + -2*N + -24*K + 0) := by
    exact certify hstep hkn H14 H16 H7 H12 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H18 : (f (Int.toNat (1*t + -2*N + -9*K + 0)) : ℤ) = (1*t + -2*N + -9*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H19 : (f (Int.toNat (1*t + -1*N + -9*K + 0)) : ℤ) = (1*t + -1*N + -10*K + 0) := by
    exact certify hstep hkn H16 H18 H15 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H20 : (f (Int.toNat (-1*t + 2*N + 15*K + 0)) : ℤ) = (-1*t + 2*N + 15*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H21 : (f (Int.toNat (0*t + 1*N + 1*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H3 H2 H2 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H22 : (f (Int.toNat (1*t + 0*N + -9*K + 0)) : ℤ) = (-1*t + 3*N + 16*K + 0) := by
    exact certify hstep hkn H17 H19 H20 H21 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H23 : (f (Int.toNat (1*t + -2*N + -8*K + 0)) : ℤ) = (1*t + -2*N + -8*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H24 : (f (Int.toNat (1*t + -1*N + -8*K + 0)) : ℤ) = (0*t + 1*N + 2*K + 0) := by
    exact certify hstep hkn H19 H23 H8 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H25 : (f (Int.toNat (2*t + -3*N + -24*K + 0)) : ℤ) = (2*t + -3*N + -24*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H26 : (f (Int.toNat (1*t + 0*N + -8*K + 0)) : ℤ) = (2*t + -2*N + -23*K + 0) := by
    exact certify hstep hkn H22 H24 H25 H16 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H27 : (f (Int.toNat (1*t + -2*N + -7*K + 0)) : ℤ) = (1*t + -2*N + -7*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H28 : (f (Int.toNat (1*t + -1*N + -7*K + 0)) : ℤ) = (1*t + -1*N + -9*K + 0) := by
    exact certify hstep hkn H24 H27 H18 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H29 : (f (Int.toNat (-1*t + 1*N + 16*K + 0)) : ℤ) = (-1*t + 1*N + 16*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H30 : (f (Int.toNat (-1*t + 2*N + 16*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H20 H29 H2 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H31 : (f (Int.toNat (0*t + 1*N + 2*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H21 H8 H2 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H32 : (f (Int.toNat (1*t + 0*N + -7*K + 0)) : ℤ) = (0*t + 2*N + 2*K + 0) := by
    exact certify hstep hkn H26 H28 H30 H31 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H33 : (f (Int.toNat (1*t + -2*N + -6*K + 0)) : ℤ) = (1*t + -2*N + -6*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H34 : (f (Int.toNat (1*t + -1*N + -6*K + 0)) : ℤ) = (0*t + 1*N + 3*K + 0) := by
    exact certify hstep hkn H28 H33 H13 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H35 : (f (Int.toNat (1*t + 0*N + -6*K + 0)) : ℤ) = (2*t + -3*N + -18*K + 0) := by
    exact certify hstep hkn H32 H34 H23 H19 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H36 : (f (Int.toNat (1*t + -3*N + -5*K + 0)) : ℤ) = (1*t + -3*N + -5*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H37 : (f (Int.toNat (1*t + -2*N + -5*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H33 H36 H2 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H38 : (f (Int.toNat (1*t + -1*N + -5*K + 0)) : ℤ) = (2*t + -4*N + -14*K + 0) := by
    exact certify hstep hkn H34 H37 H23 H33 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H39 : (f (Int.toNat (-1*t + 3*N + 10*K + 0)) : ℤ) = (-1*t + 3*N + 10*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H40 : (f (Int.toNat (-1*t + 2*N + 11*K + 0)) : ℤ) = (-1*t + 2*N + 11*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H41 : (f (Int.toNat (-1*t + 3*N + 11*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H39 H40 H2 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H42 : (f (Int.toNat (-1*t + 2*N + 12*K + 0)) : ℤ) = (-1*t + 2*N + 12*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H43 : (f (Int.toNat (-1*t + 3*N + 12*K + 0)) : ℤ) = (-1*t + 3*N + 11*K + 0) := by
    exact certify hstep hkn H41 H42 H40 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H44 : (f (Int.toNat (-1*t + 2*N + 13*K + 0)) : ℤ) = (-1*t + 2*N + 13*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H45 : (f (Int.toNat (-1*t + 3*N + 13*K + 0)) : ℤ) = (0*t + 1*N + 2*K + 0) := by
    exact certify hstep hkn H43 H44 H8 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H46 : (f (Int.toNat (-1*t + 4*N + 5*K + 0)) : ℤ) = (-1*t + 4*N + 5*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H47 : (f (Int.toNat (-1*t + 3*N + 6*K + 0)) : ℤ) = (-1*t + 3*N + 6*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H48 : (f (Int.toNat (-1*t + 4*N + 6*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H46 H47 H2 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H49 : (f (Int.toNat (-1*t + 3*N + 7*K + 0)) : ℤ) = (-1*t + 3*N + 7*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H50 : (f (Int.toNat (-1*t + 4*N + 7*K + 0)) : ℤ) = (-1*t + 4*N + 6*K + 0) := by
    exact certify hstep hkn H48 H49 H47 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H51 : (f (Int.toNat (-1*t + 3*N + 8*K + 0)) : ℤ) = (-1*t + 3*N + 8*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H52 : (f (Int.toNat (-1*t + 4*N + 8*K + 0)) : ℤ) = (0*t + 1*N + 2*K + 0) := by
    exact certify hstep hkn H50 H51 H8 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H53 : (f (Int.toNat (-1*t + 3*N + 9*K + 0)) : ℤ) = (-1*t + 3*N + 9*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H54 : (f (Int.toNat (-1*t + 4*N + 9*K + 0)) : ℤ) = (-1*t + 4*N + 7*K + 0) := by
    exact certify hstep hkn H52 H53 H49 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H55 : (f (Int.toNat (1*t + 0*N + -5*K + 0)) : ℤ) = (-1*t + 5*N + 9*K + 0) := by
    exact certify hstep hkn H35 H38 H45 H54 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H56 : (f (Int.toNat (1*t + -3*N + -4*K + 0)) : ℤ) = (1*t + -3*N + -4*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H57 : (f (Int.toNat (1*t + -2*N + -4*K + 0)) : ℤ) = (1*t + -2*N + -5*K + 0) := by
    exact certify hstep hkn H37 H56 H36 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H58 : (f (Int.toNat (1*t + -1*N + -4*K + 0)) : ℤ) = (-1*t + 4*N + 11*K + 0) := by
    exact certify hstep hkn H38 H57 H39 H21 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H59 : (f (Int.toNat (2*t + -5*N + -13*K + 0)) : ℤ) = (2*t + -5*N + -13*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H60 : (f (Int.toNat (2*t + -4*N + -17*K + 0)) : ℤ) = (2*t + -4*N + -17*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H61 : (f (Int.toNat (2*t + -5*N + -16*K + 0)) : ℤ) = (2*t + -5*N + -16*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H62 : (f (Int.toNat (2*t + -4*N + -16*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H60 H61 H2 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H63 : (f (Int.toNat (2*t + -5*N + -15*K + 0)) : ℤ) = (2*t + -5*N + -15*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H64 : (f (Int.toNat (2*t + -4*N + -15*K + 0)) : ℤ) = (2*t + -4*N + -16*K + 0) := by
    exact certify hstep hkn H62 H63 H61 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H65 : (f (Int.toNat (1*t + 0*N + -4*K + 0)) : ℤ) = (4*t + -9*N + -29*K + 0) := by
    exact certify hstep hkn H55 H58 H59 H64 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H66 : (f (Int.toNat (1*t + -3*N + -3*K + 0)) : ℤ) = (1*t + -3*N + -3*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H67 : (f (Int.toNat (1*t + -2*N + -3*K + 0)) : ℤ) = (0*t + 1*N + 2*K + 0) := by
    exact certify hstep hkn H57 H66 H8 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H68 : (f (Int.toNat (2*t + -5*N + -14*K + 0)) : ℤ) = (2*t + -5*N + -14*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H69 : (f (Int.toNat (1*t + -1*N + -3*K + 0)) : ℤ) = (2*t + -4*N + -13*K + 0) := by
    exact certify hstep hkn H58 H67 H68 H37 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H70 : (f (Int.toNat (-3*t + 9*N + 21*K + 0)) : ℤ) = (-3*t + 9*N + 21*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H71 : (f (Int.toNat (-3*t + 8*N + 22*K + 0)) : ℤ) = (-3*t + 8*N + 22*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H72 : (f (Int.toNat (-3*t + 9*N + 22*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H70 H71 H2 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H73 : (f (Int.toNat (-3*t + 8*N + 23*K + 0)) : ℤ) = (-3*t + 8*N + 23*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H74 : (f (Int.toNat (-3*t + 9*N + 23*K + 0)) : ℤ) = (-3*t + 9*N + 22*K + 0) := by
    exact certify hstep hkn H72 H73 H71 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H75 : (f (Int.toNat (-3*t + 8*N + 24*K + 0)) : ℤ) = (-3*t + 8*N + 24*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H76 : (f (Int.toNat (-3*t + 9*N + 24*K + 0)) : ℤ) = (0*t + 1*N + 2*K + 0) := by
    exact certify hstep hkn H74 H75 H8 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H77 : (f (Int.toNat (-3*t + 8*N + 25*K + 0)) : ℤ) = (-3*t + 8*N + 25*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H78 : (f (Int.toNat (-3*t + 9*N + 25*K + 0)) : ℤ) = (-3*t + 9*N + 23*K + 0) := by
    exact certify hstep hkn H76 H77 H73 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H79 : (f (Int.toNat (-3*t + 8*N + 26*K + 0)) : ℤ) = (-3*t + 8*N + 26*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H80 : (f (Int.toNat (-3*t + 9*N + 26*K + 0)) : ℤ) = (0*t + 1*N + 3*K + 0) := by
    exact certify hstep hkn H78 H79 H13 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H81 : (f (Int.toNat (-1*t + 4*N + 10*K + 0)) : ℤ) = (0*t + 1*N + 3*K + 0) := by
    exact certify hstep hkn H54 H39 H13 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H82 : (f (Int.toNat (1*t + 0*N + -3*K + 0)) : ℤ) = (0*t + 2*N + 6*K + 0) := by
    exact certify hstep hkn H65 H69 H80 H81 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H83 : (f (Int.toNat (1*t + -3*N + -2*K + 0)) : ℤ) = (1*t + -3*N + -2*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H84 : (f (Int.toNat (1*t + -2*N + -2*K + 0)) : ℤ) = (1*t + -2*N + -4*K + 0) := by
    exact certify hstep hkn H67 H83 H56 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H85 : (f (Int.toNat (1*t + -1*N + -2*K + 0)) : ℤ) = (0*t + 2*N + 2*K + 0) := by
    exact certify hstep hkn H69 H84 H41 H31 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H86 : (f (Int.toNat (1*t + 0*N + -2*K + 0)) : ℤ) = (2*t + -4*N + -13*K + 0) := by
    exact certify hstep hkn H82 H85 H23 H57 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H87 : (f (Int.toNat (1*t + -3*N + -1*K + 0)) : ℤ) = (1*t + -3*N + -1*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H88 : (f (Int.toNat (1*t + -2*N + -1*K + 0)) : ℤ) = (0*t + 1*N + 3*K + 0) := by
    exact certify hstep hkn H84 H87 H13 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H89 : (f (Int.toNat (1*t + -1*N + -1*K + 0)) : ℤ) = (2*t + -5*N + -8*K + 0) := by
    exact certify hstep hkn H85 H88 H66 H57 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H90 : (f (Int.toNat (-1*t + 4*N + 11*K + 0)) : ℤ) = (-2*t + 6*N + 18*K + 0) := by
    exact certify hstep hkn H81 H41 H51 H39 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H91 : (f (Int.toNat (-1*t + 4*N + 12*K + 0)) : ℤ) = (1*t + -1*N + -5*K + 0) := by
    exact certify hstep hkn H90 H43 H33 H21 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H92 : (f (Int.toNat (-1*t + 5*N + 0*K + 0)) : ℤ) = (-1*t + 5*N + 0*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H93 : (f (Int.toNat (-1*t + 4*N + 1*K + 0)) : ℤ) = (-1*t + 4*N + 1*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H94 : (f (Int.toNat (-1*t + 5*N + 1*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H92 H93 H2 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H95 : (f (Int.toNat (-1*t + 4*N + 2*K + 0)) : ℤ) = (-1*t + 4*N + 2*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H96 : (f (Int.toNat (-1*t + 5*N + 2*K + 0)) : ℤ) = (-1*t + 5*N + 1*K + 0) := by
    exact certify hstep hkn H94 H95 H93 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H97 : (f (Int.toNat (-1*t + 4*N + 3*K + 0)) : ℤ) = (-1*t + 4*N + 3*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H98 : (f (Int.toNat (-1*t + 5*N + 3*K + 0)) : ℤ) = (0*t + 1*N + 2*K + 0) := by
    exact certify hstep hkn H96 H97 H8 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H99 : (f (Int.toNat (-1*t + 4*N + 4*K + 0)) : ℤ) = (-1*t + 4*N + 4*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H100 : (f (Int.toNat (-1*t + 5*N + 4*K + 0)) : ℤ) = (-1*t + 5*N + 2*K + 0) := by
    exact certify hstep hkn H98 H99 H95 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H101 : (f (Int.toNat (-1*t + 5*N + 5*K + 0)) : ℤ) = (0*t + 1*N + 3*K + 0) := by
    exact certify hstep hkn H100 H46 H13 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H102 : (f (Int.toNat (-1*t + 5*N + 6*K + 0)) : ℤ) = (-2*t + 8*N + 8*K + 0) := by
    exact certify hstep hkn H101 H48 H97 H46 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H103 : (f (Int.toNat (-1*t + 5*N + 7*K + 0)) : ℤ) = (1*t + -2*N + 0*K + 0) := by
    exact certify hstep hkn H102 H50 H87 H21 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H104 : (f (Int.toNat (1*t + 0*N + -1*K + 0)) : ℤ) = (2*t + -3*N + -5*K + 0) := by
    exact certify hstep hkn H86 H89 H91 H103 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H105 : (f (Int.toNat (1*t + -4*N + 0*K + 0)) : ℤ) = (1*t + -4*N + 0*K + 0) := by
    exact seed hf (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H106 : (f (Int.toNat (1*t + -3*N + 0*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H87 H105 H2 H3 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H107 : (f (Int.toNat (1*t + -2*N + 0*K + 0)) : ℤ) = (2*t + -6*N + -4*K + 0) := by
    exact certify hstep hkn H88 H106 H66 H87 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H108 : (f (Int.toNat (1*t + -1*N + 0*K + 0)) : ℤ) = (-1*t + 6*N + 4*K + 0) := by
    exact certify hstep hkn H89 H107 H52 H100 (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega) (by clear * - hk hl hr hA hB hN hK; omega)
  have H := lookup_lt (i := (1*t + 0*N + 0*K + 0)) hstep (by clear * - hk hl hr hA hB hN hK; omega) hkn
    (show (f (Int.toNat ((1*t + 0*N + 0*K + 0) - (k : ℤ))) : ℤ) = (2*t + -3*N + -5*K + 0) by
      rw [show (1*t + 0*N + 0*K + 0) - (k : ℤ) = (1*t + 0*N + -1*K + 0) from (by clear * - hk hl hr hA hB hN hK; omega)]
      exact H104)
  clear * - hk hl hr hA hB hN hK H
  omega

theorem lowerBand (n k : ℕ) (hk : 0 < k) (hl : 7*k ≤ 2*n) (hr : n+2 ≤ 4*k) :
    ¬ Immortal n k := by
  let x : ℤ := 8*(n:ℤ)+19*(k:ℤ)
  let t : ℤ := (x+2)/3
  have ht : 3*t = x ∨ (x+1 ≤ 3*t ∧ 3*t ≤ x+2) := by dsimp [t]; omega
  rcases ht with h | ⟨hA,hB⟩
  · exact lower0 n k t hk hl hr h
  · exact lower1 n k t hk hl hr hA hB

theorem upperBand (n k : ℕ) (hk : 30 ≤ k) (hl : 47*k ≤ 10*n) (hr : 4*n ≤ 21*k) :
    ¬ Immortal n k := by
  let x : ℤ := 5*(n:ℤ)+16*(k:ℤ)
  let t : ℤ := x/2+1
  have ht : x+1 ≤ 2*t ∧ 2*t ≤ x+2 := by dsimp [t]; omega
  exact upper n k t hk hl hr ht.1 ht.2



set_option maxHeartbeats 2500000 in
private theorem nearA (n k : ℕ) (t : ℤ) (hk : 128 ≤ k) (hn : k < n) (hr : n < k+5) (hA : 1 ≤ 5*t-18*(k:ℤ)-10*(n:ℤ)) (hB : 5*t-18*(k:ℤ)-10*(n:ℤ) ≤ 5) (hC : 5*t-18*(k:ℤ)-10*(n:ℤ) ≤ (n:ℤ)-k) :
    ¬ Immortal n k := by
  rintro ⟨f,hf,hstep⟩
  let N : ℤ := (n : ℤ)
  let K : ℤ := (k : ℤ)
  have hN : N = (n : ℤ) := rfl
  have hK : K = (k : ℤ) := rfl
  have hkn : k ≤ n := by omega
  have H0 : (f (Int.toNat (1*t + 0*N + -5*K + 0)) : ℤ) = (1*t + 0*N + -5*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H1 : (f (Int.toNat (1*t + -1*N + -4*K + 0)) : ℤ) = (1*t + -1*N + -4*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H2 : (f (Int.toNat (0*t + 0*N + 1*K + 0)) : ℤ) = (0*t + 0*N + 1*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H3 : (f (Int.toNat (0*t + 1*N + 0*K + 0)) : ℤ) = (0*t + 1*N + 0*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H4 : (f (Int.toNat (1*t + 0*N + -4*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H0 H1 H2 H3 (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H5 : (f (Int.toNat (1*t + -2*N + -3*K + 0)) : ℤ) = (1*t + -2*N + -3*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H6 : (f (Int.toNat (1*t + -1*N + -3*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H1 H5 H2 H3 (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H7 : (f (Int.toNat (1*t + 0*N + -3*K + 0)) : ℤ) = (2*t + -2*N + -8*K + 0) := by
    exact certify hstep hkn H4 H6 H1 H1 (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H8 : (f (Int.toNat (1*t + -3*N + -2*K + 0)) : ℤ) = (1*t + -3*N + -2*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H9 : (f (Int.toNat (1*t + -2*N + -2*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H5 H8 H2 H3 (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H10 : (f (Int.toNat (1*t + -1*N + -2*K + 0)) : ℤ) = (2*t + -4*N + -6*K + 0) := by
    exact certify hstep hkn H6 H9 H5 H5 (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H11 : (f (Int.toNat (-1*t + 2*N + 4*K + 0)) : ℤ) = (-1*t + 2*N + 4*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H12 : (f (Int.toNat (-1*t + 1*N + 5*K + 0)) : ℤ) = (-1*t + 1*N + 5*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H13 : (f (Int.toNat (-1*t + 2*N + 5*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H11 H12 H2 H3 (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H14 : (f (Int.toNat (-1*t + 0*N + 6*K + 0)) : ℤ) = (-1*t + 0*N + 6*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H15 : (f (Int.toNat (-1*t + 1*N + 6*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H12 H14 H2 H3 (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H16 : (f (Int.toNat (-1*t + 2*N + 6*K + 0)) : ℤ) = (-2*t + 2*N + 10*K + 0) := by
    exact certify hstep hkn H13 H15 H12 H12 (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H17 : (f (Int.toNat (-1*t + 4*N + 2*K + 0)) : ℤ) = (-1*t + 4*N + 2*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H18 : (f (Int.toNat (-1*t + 3*N + 3*K + 0)) : ℤ) = (-1*t + 3*N + 3*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H19 : (f (Int.toNat (-1*t + 4*N + 3*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H17 H18 H2 H3 (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H20 : (f (Int.toNat (-1*t + 3*N + 4*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H18 H11 H2 H3 (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H21 : (f (Int.toNat (-1*t + 4*N + 4*K + 0)) : ℤ) = (-2*t + 6*N + 6*K + 0) := by
    exact certify hstep hkn H19 H20 H18 H18 (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H22 : (f (Int.toNat (1*t + 0*N + -2*K + 0)) : ℤ) = (-4*t + 8*N + 16*K + 0) := by
    exact certify hstep hkn H7 H10 H16 H21 (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H23 : (f (Int.toNat (1*t + -4*N + -1*K + 0)) : ℤ) = (1*t + -4*N + -1*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H24 : (f (Int.toNat (1*t + -3*N + -1*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H8 H23 H2 H3 (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H25 : (f (Int.toNat (1*t + -2*N + -1*K + 0)) : ℤ) = (2*t + -6*N + -4*K + 0) := by
    exact certify hstep hkn H9 H24 H8 H8 (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H26 : (f (Int.toNat (-1*t + 3*N + 5*K + 0)) : ℤ) = (-2*t + 4*N + 8*K + 0) := by
    exact certify hstep hkn H20 H13 H11 H11 (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H27 : (f (Int.toNat (-1*t + 5*N + 1*K + 0)) : ℤ) = (-1*t + 5*N + 1*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H28 : (f (Int.toNat (-1*t + 5*N + 2*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H27 H17 H2 H3 (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H29 : (f (Int.toNat (-1*t + 5*N + 3*K + 0)) : ℤ) = (-2*t + 8*N + 4*K + 0) := by
    exact certify hstep hkn H28 H19 H17 H17 (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H30 : (f (Int.toNat (1*t + -1*N + -1*K + 0)) : ℤ) = (-4*t + 12*N + 12*K + 0) := by
    exact certify hstep hkn H10 H25 H26 H29 (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H31 : (f (Int.toNat (5*t + -8*N + -20*K + 0)) : ℤ) = (5*t + -8*N + -20*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H32 : (f (Int.toNat (5*t + -9*N + -19*K + 0)) : ℤ) = (5*t + -9*N + -19*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H33 : (f (Int.toNat (5*t + -8*N + -19*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H31 H32 H2 H3 (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H34 : (f (Int.toNat (5*t + -10*N + -18*K + 0)) : ℤ) = (5*t + -10*N + -18*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H35 : (f (Int.toNat (5*t + -9*N + -18*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H32 H34 H2 H3 (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H36 : (f (Int.toNat (5*t + -8*N + -18*K + 0)) : ℤ) = (10*t + -18*N + -38*K + 0) := by
    exact certify hstep hkn H33 H35 H32 H32 (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H37 : (f (Int.toNat (5*t + -10*N + -17*K + 0)) : ℤ) = (5*t + -10*N + -17*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H38 : (f (Int.toNat (5*t + -9*N + -17*K + 0)) : ℤ) = (5*t + -9*N + -18*K + 0) := by
    exact certify hstep hkn H35 H37 H34 H3 (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H39 : (f (Int.toNat (-5*t + 10*N + 19*K + 0)) : ℤ) = (-5*t + 10*N + 19*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H40 : (f (Int.toNat (-5*t + 9*N + 20*K + 0)) : ℤ) = (-5*t + 9*N + 20*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H41 : (f (Int.toNat (-5*t + 10*N + 20*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H39 H40 H2 H3 (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H42 : (f (Int.toNat (-5*t + 8*N + 21*K + 0)) : ℤ) = (-5*t + 8*N + 21*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H43 : (f (Int.toNat (-5*t + 9*N + 21*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H40 H42 H2 H3 (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H44 : (f (Int.toNat (-5*t + 10*N + 21*K + 0)) : ℤ) = (-10*t + 18*N + 40*K + 0) := by
    exact certify hstep hkn H41 H43 H40 H40 (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H45 : (f (Int.toNat (0*t + 1*N + 1*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H3 H2 H2 H3 (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H46 : (f (Int.toNat (5*t + -8*N + -17*K + 0)) : ℤ) = (-10*t + 19*N + 41*K + 0) := by
    exact certify hstep hkn H36 H38 H44 H45 (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H47 : (f (Int.toNat (5*t + -12*N + -15*K + 0)) : ℤ) = (5*t + -12*N + -15*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H48 : (f (Int.toNat (5*t + -13*N + -14*K + 0)) : ℤ) = (5*t + -13*N + -14*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H49 : (f (Int.toNat (5*t + -12*N + -14*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H47 H48 H2 H3 (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H50 : (f (Int.toNat (5*t + -14*N + -13*K + 0)) : ℤ) = (5*t + -14*N + -13*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H51 : (f (Int.toNat (5*t + -13*N + -13*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H48 H50 H2 H3 (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H52 : (f (Int.toNat (5*t + -12*N + -13*K + 0)) : ℤ) = (10*t + -26*N + -28*K + 0) := by
    exact certify hstep hkn H49 H51 H48 H48 (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H53 : (f (Int.toNat (1*t + 0*N + -1*K + 0)) : ℤ) = (0*t + -7*N + 13*K + 0) := by
    exact certify hstep hkn H22 H30 H46 H52 (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H54 : (f (Int.toNat (1*t + -5*N + 0*K + 0)) : ℤ) = (1*t + -5*N + 0*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H55 : (f (Int.toNat (1*t + -4*N + 0*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H23 H54 H2 H3 (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H56 : (f (Int.toNat (1*t + -3*N + 0*K + 0)) : ℤ) = (2*t + -8*N + -2*K + 0) := by
    exact certify hstep hkn H24 H55 H23 H23 (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H57 : (f (Int.toNat (-1*t + 6*N + 0*K + 0)) : ℤ) = (-1*t + 6*N + 0*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H58 : (f (Int.toNat (-1*t + 6*N + 1*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H57 H27 H2 H3 (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H59 : (f (Int.toNat (-1*t + 6*N + 2*K + 0)) : ℤ) = (-2*t + 10*N + 2*K + 0) := by
    exact certify hstep hkn H58 H28 H27 H27 (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H60 : (f (Int.toNat (1*t + -2*N + 0*K + 0)) : ℤ) = (-4*t + 16*N + 8*K + 0) := by
    exact certify hstep hkn H25 H56 H21 H59 (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H61 : (f (Int.toNat (5*t + -15*N + -12*K + 0)) : ℤ) = (5*t + -15*N + -12*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H62 : (f (Int.toNat (5*t + -14*N + -12*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H50 H61 H2 H3 (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H63 : (f (Int.toNat (5*t + -13*N + -12*K + 0)) : ℤ) = (10*t + -28*N + -26*K + 0) := by
    exact certify hstep hkn H51 H62 H50 H50 (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H64 : (f (Int.toNat (5*t + -17*N + -10*K + 0)) : ℤ) = (5*t + -17*N + -10*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H65 : (f (Int.toNat (5*t + -18*N + -9*K + 0)) : ℤ) = (5*t + -18*N + -9*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H66 : (f (Int.toNat (5*t + -17*N + -9*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H64 H65 H2 H3 (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H67 : (f (Int.toNat (5*t + -19*N + -8*K + 0)) : ℤ) = (5*t + -19*N + -8*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H68 : (f (Int.toNat (5*t + -18*N + -8*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H65 H67 H2 H3 (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H69 : (f (Int.toNat (5*t + -17*N + -8*K + 0)) : ℤ) = (10*t + -36*N + -18*K + 0) := by
    exact certify hstep hkn H66 H68 H65 H65 (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H70 : (f (Int.toNat (1*t + -1*N + 0*K + 0)) : ℤ) = (20*t + -64*N + -44*K + 0) := by
    exact certify hstep hkn H30 H60 H63 H69 (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega) (by clear * - hk hn hr hA hB hC hN hK; omega)
  have H := lookup_lt (i := (1*t + 0*N + 0*K + 0)) hstep (by clear * - hk hn hr hA hB hC hN hK; omega) hkn
    (show (f (Int.toNat ((1*t + 0*N + 0*K + 0) - (k : ℤ))) : ℤ) = (0*t + -7*N + 13*K + 0) by
      rw [show (1*t + 0*N + 0*K + 0) - (k : ℤ) = (1*t + 0*N + -1*K + 0) from (by clear * - hk hn hr hA hB hC hN hK; omega)]
      exact H53)
  clear * - hk hn hr hA hB hC hN hK H
  omega

set_option maxHeartbeats 2500000 in
private theorem nearB (n k : ℕ) (t : ℤ) (hk : 128 ≤ k) (hn : k < n) (hr : n < k+5) (hA : 1 ≤ 5*t-18*(k:ℤ)-10*(n:ℤ)) (hB : 5*t-18*(k:ℤ)-10*(n:ℤ) ≤ 5) (hC : (n:ℤ)-k < 5*t-18*(k:ℤ)-10*(n:ℤ)) (hD : 5*t-18*(k:ℤ)-10*(n:ℤ) ≤ 3*((n:ℤ)-k)) :
    ¬ Immortal n k := by
  rintro ⟨f,hf,hstep⟩
  let N : ℤ := (n : ℤ)
  let K : ℤ := (k : ℤ)
  have hN : N = (n : ℤ) := rfl
  have hK : K = (k : ℤ) := rfl
  have hkn : k ≤ n := by omega
  have H0 : (f (Int.toNat (1*t + 0*N + -5*K + 0)) : ℤ) = (1*t + 0*N + -5*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H1 : (f (Int.toNat (1*t + -1*N + -4*K + 0)) : ℤ) = (1*t + -1*N + -4*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H2 : (f (Int.toNat (0*t + 0*N + 1*K + 0)) : ℤ) = (0*t + 0*N + 1*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H3 : (f (Int.toNat (0*t + 1*N + 0*K + 0)) : ℤ) = (0*t + 1*N + 0*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H4 : (f (Int.toNat (1*t + 0*N + -4*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H0 H1 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H5 : (f (Int.toNat (1*t + -2*N + -3*K + 0)) : ℤ) = (1*t + -2*N + -3*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H6 : (f (Int.toNat (1*t + -1*N + -3*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H1 H5 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H7 : (f (Int.toNat (1*t + 0*N + -3*K + 0)) : ℤ) = (2*t + -2*N + -8*K + 0) := by
    exact certify hstep hkn H4 H6 H1 H1 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H8 : (f (Int.toNat (1*t + -3*N + -2*K + 0)) : ℤ) = (1*t + -3*N + -2*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H9 : (f (Int.toNat (1*t + -2*N + -2*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H5 H8 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H10 : (f (Int.toNat (1*t + -1*N + -2*K + 0)) : ℤ) = (2*t + -4*N + -6*K + 0) := by
    exact certify hstep hkn H6 H9 H5 H5 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H11 : (f (Int.toNat (-1*t + 2*N + 4*K + 0)) : ℤ) = (-1*t + 2*N + 4*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H12 : (f (Int.toNat (-1*t + 1*N + 5*K + 0)) : ℤ) = (-1*t + 1*N + 5*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H13 : (f (Int.toNat (-1*t + 2*N + 5*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H11 H12 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H14 : (f (Int.toNat (-1*t + 0*N + 6*K + 0)) : ℤ) = (-1*t + 0*N + 6*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H15 : (f (Int.toNat (-1*t + 1*N + 6*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H12 H14 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H16 : (f (Int.toNat (-1*t + 2*N + 6*K + 0)) : ℤ) = (-2*t + 2*N + 10*K + 0) := by
    exact certify hstep hkn H13 H15 H12 H12 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H17 : (f (Int.toNat (-1*t + 4*N + 2*K + 0)) : ℤ) = (-1*t + 4*N + 2*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H18 : (f (Int.toNat (-1*t + 3*N + 3*K + 0)) : ℤ) = (-1*t + 3*N + 3*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H19 : (f (Int.toNat (-1*t + 4*N + 3*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H17 H18 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H20 : (f (Int.toNat (-1*t + 3*N + 4*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H18 H11 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H21 : (f (Int.toNat (-1*t + 4*N + 4*K + 0)) : ℤ) = (-2*t + 6*N + 6*K + 0) := by
    exact certify hstep hkn H19 H20 H18 H18 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H22 : (f (Int.toNat (1*t + 0*N + -2*K + 0)) : ℤ) = (-4*t + 8*N + 16*K + 0) := by
    exact certify hstep hkn H7 H10 H16 H21 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H23 : (f (Int.toNat (1*t + -4*N + -1*K + 0)) : ℤ) = (1*t + -4*N + -1*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H24 : (f (Int.toNat (1*t + -3*N + -1*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H8 H23 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H25 : (f (Int.toNat (1*t + -2*N + -1*K + 0)) : ℤ) = (2*t + -6*N + -4*K + 0) := by
    exact certify hstep hkn H9 H24 H8 H8 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H26 : (f (Int.toNat (-1*t + 3*N + 5*K + 0)) : ℤ) = (-2*t + 4*N + 8*K + 0) := by
    exact certify hstep hkn H20 H13 H11 H11 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H27 : (f (Int.toNat (-1*t + 5*N + 1*K + 0)) : ℤ) = (-1*t + 5*N + 1*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H28 : (f (Int.toNat (-1*t + 5*N + 2*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H27 H17 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H29 : (f (Int.toNat (-1*t + 5*N + 3*K + 0)) : ℤ) = (-2*t + 8*N + 4*K + 0) := by
    exact certify hstep hkn H28 H19 H17 H17 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H30 : (f (Int.toNat (1*t + -1*N + -1*K + 0)) : ℤ) = (-4*t + 12*N + 12*K + 0) := by
    exact certify hstep hkn H10 H25 H26 H29 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H31 : (f (Int.toNat (5*t + -8*N + -20*K + 0)) : ℤ) = (5*t + -8*N + -20*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H32 : (f (Int.toNat (5*t + -9*N + -19*K + 0)) : ℤ) = (5*t + -9*N + -19*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H33 : (f (Int.toNat (5*t + -8*N + -19*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H31 H32 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H34 : (f (Int.toNat (5*t + -10*N + -18*K + 0)) : ℤ) = (5*t + -10*N + -18*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H35 : (f (Int.toNat (5*t + -9*N + -18*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H32 H34 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H36 : (f (Int.toNat (5*t + -8*N + -18*K + 0)) : ℤ) = (10*t + -18*N + -38*K + 0) := by
    exact certify hstep hkn H33 H35 H32 H32 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H37 : (f (Int.toNat (5*t + -11*N + -17*K + 0)) : ℤ) = (5*t + -11*N + -17*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H38 : (f (Int.toNat (5*t + -10*N + -17*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H34 H37 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H39 : (f (Int.toNat (5*t + -9*N + -17*K + 0)) : ℤ) = (10*t + -20*N + -36*K + 0) := by
    exact certify hstep hkn H35 H38 H34 H34 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H40 : (f (Int.toNat (-5*t + 10*N + 19*K + 0)) : ℤ) = (-5*t + 10*N + 19*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H41 : (f (Int.toNat (-5*t + 9*N + 20*K + 0)) : ℤ) = (-5*t + 9*N + 20*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H42 : (f (Int.toNat (-5*t + 10*N + 20*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H40 H41 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H43 : (f (Int.toNat (-5*t + 8*N + 21*K + 0)) : ℤ) = (-5*t + 8*N + 21*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H44 : (f (Int.toNat (-5*t + 9*N + 21*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H41 H43 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H45 : (f (Int.toNat (-5*t + 10*N + 21*K + 0)) : ℤ) = (-10*t + 18*N + 40*K + 0) := by
    exact certify hstep hkn H42 H44 H41 H41 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H46 : (f (Int.toNat (-5*t + 12*N + 17*K + 0)) : ℤ) = (-5*t + 12*N + 17*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H47 : (f (Int.toNat (-5*t + 11*N + 18*K + 0)) : ℤ) = (-5*t + 11*N + 18*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H48 : (f (Int.toNat (-5*t + 12*N + 18*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H46 H47 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H49 : (f (Int.toNat (-5*t + 11*N + 19*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H47 H40 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H50 : (f (Int.toNat (-5*t + 12*N + 19*K + 0)) : ℤ) = (-10*t + 22*N + 36*K + 0) := by
    exact certify hstep hkn H48 H49 H47 H47 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H51 : (f (Int.toNat (5*t + -8*N + -17*K + 0)) : ℤ) = (-20*t + 40*N + 76*K + 0) := by
    exact certify hstep hkn H36 H39 H45 H50 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H52 : (f (Int.toNat (5*t + -12*N + -15*K + 0)) : ℤ) = (5*t + -12*N + -15*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H53 : (f (Int.toNat (5*t + -13*N + -14*K + 0)) : ℤ) = (5*t + -13*N + -14*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H54 : (f (Int.toNat (5*t + -12*N + -14*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H52 H53 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H55 : (f (Int.toNat (5*t + -14*N + -13*K + 0)) : ℤ) = (5*t + -14*N + -13*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H56 : (f (Int.toNat (5*t + -13*N + -13*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H53 H55 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H57 : (f (Int.toNat (5*t + -12*N + -13*K + 0)) : ℤ) = (10*t + -26*N + -28*K + 0) := by
    exact certify hstep hkn H54 H56 H53 H53 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H58 : (f (Int.toNat (1*t + 0*N + -1*K + 0)) : ℤ) = (-10*t + 14*N + 48*K + 0) := by
    exact certify hstep hkn H22 H30 H51 H57 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H59 : (f (Int.toNat (1*t + -5*N + 0*K + 0)) : ℤ) = (1*t + -5*N + 0*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H60 : (f (Int.toNat (1*t + -4*N + 0*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H23 H59 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H61 : (f (Int.toNat (1*t + -3*N + 0*K + 0)) : ℤ) = (2*t + -8*N + -2*K + 0) := by
    exact certify hstep hkn H24 H60 H23 H23 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H62 : (f (Int.toNat (-1*t + 6*N + 0*K + 0)) : ℤ) = (-1*t + 6*N + 0*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H63 : (f (Int.toNat (-1*t + 6*N + 1*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H62 H27 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H64 : (f (Int.toNat (-1*t + 6*N + 2*K + 0)) : ℤ) = (-2*t + 10*N + 2*K + 0) := by
    exact certify hstep hkn H63 H28 H27 H27 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H65 : (f (Int.toNat (1*t + -2*N + 0*K + 0)) : ℤ) = (-4*t + 16*N + 8*K + 0) := by
    exact certify hstep hkn H25 H61 H21 H64 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H66 : (f (Int.toNat (5*t + -15*N + -12*K + 0)) : ℤ) = (5*t + -15*N + -12*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H67 : (f (Int.toNat (5*t + -14*N + -12*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H55 H66 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H68 : (f (Int.toNat (5*t + -13*N + -12*K + 0)) : ℤ) = (10*t + -28*N + -26*K + 0) := by
    exact certify hstep hkn H56 H67 H55 H55 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H69 : (f (Int.toNat (5*t + -17*N + -10*K + 0)) : ℤ) = (5*t + -17*N + -10*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H70 : (f (Int.toNat (5*t + -18*N + -9*K + 0)) : ℤ) = (5*t + -18*N + -9*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H71 : (f (Int.toNat (5*t + -17*N + -9*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H69 H70 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H72 : (f (Int.toNat (5*t + -19*N + -8*K + 0)) : ℤ) = (5*t + -19*N + -8*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H73 : (f (Int.toNat (5*t + -18*N + -8*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H70 H72 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H74 : (f (Int.toNat (5*t + -17*N + -8*K + 0)) : ℤ) = (10*t + -36*N + -18*K + 0) := by
    exact certify hstep hkn H71 H73 H70 H70 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H75 : (f (Int.toNat (1*t + -1*N + 0*K + 0)) : ℤ) = (20*t + -64*N + -44*K + 0) := by
    exact certify hstep hkn H30 H65 H68 H74 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H := lookup_lt (i := (1*t + 0*N + 0*K + 0)) hstep (by clear * - hk hn hr hA hB hC hD hN hK; omega) hkn
    (show (f (Int.toNat ((1*t + 0*N + 0*K + 0) - (k : ℤ))) : ℤ) = (-10*t + 14*N + 48*K + 0) by
      rw [show (1*t + 0*N + 0*K + 0) - (k : ℤ) = (1*t + 0*N + -1*K + 0) from (by clear * - hk hn hr hA hB hC hD hN hK; omega)]
      exact H58)
  clear * - hk hn hr hA hB hC hD hN hK H
  omega

set_option maxHeartbeats 2500000 in
private theorem nearC (n k : ℕ) (t : ℤ) (hk : 128 ≤ k) (hn : k < n) (hr : n < k+5) (hA : 1 ≤ 5*t-18*(k:ℤ)-10*(n:ℤ)) (hB : 5*t-18*(k:ℤ)-10*(n:ℤ) ≤ 5) (hC : n = k+1) (hD : 5*t-18*(k:ℤ)-10*(n:ℤ) = 4) :
    ¬ Immortal n k := by
  rintro ⟨f,hf,hstep⟩
  let N : ℤ := (n : ℤ)
  let K : ℤ := (k : ℤ)
  have hN : N = (n : ℤ) := rfl
  have hK : K = (k : ℤ) := rfl
  have hkn : k ≤ n := by omega
  have H0 : (f (Int.toNat (1*t + 0*N + -5*K + 0)) : ℤ) = (1*t + 0*N + -5*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H1 : (f (Int.toNat (1*t + -1*N + -4*K + 0)) : ℤ) = (1*t + -1*N + -4*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H2 : (f (Int.toNat (0*t + 0*N + 1*K + 0)) : ℤ) = (0*t + 0*N + 1*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H3 : (f (Int.toNat (0*t + 1*N + 0*K + 0)) : ℤ) = (0*t + 1*N + 0*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H4 : (f (Int.toNat (1*t + 0*N + -4*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H0 H1 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H5 : (f (Int.toNat (1*t + -2*N + -3*K + 0)) : ℤ) = (1*t + -2*N + -3*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H6 : (f (Int.toNat (1*t + -1*N + -3*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H1 H5 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H7 : (f (Int.toNat (1*t + 0*N + -3*K + 0)) : ℤ) = (2*t + -2*N + -8*K + 0) := by
    exact certify hstep hkn H4 H6 H1 H1 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H8 : (f (Int.toNat (1*t + -3*N + -2*K + 0)) : ℤ) = (1*t + -3*N + -2*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H9 : (f (Int.toNat (1*t + -2*N + -2*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H5 H8 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H10 : (f (Int.toNat (1*t + -1*N + -2*K + 0)) : ℤ) = (2*t + -4*N + -6*K + 0) := by
    exact certify hstep hkn H6 H9 H5 H5 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H11 : (f (Int.toNat (-1*t + 2*N + 4*K + 0)) : ℤ) = (-1*t + 2*N + 4*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H12 : (f (Int.toNat (-1*t + 1*N + 5*K + 0)) : ℤ) = (-1*t + 1*N + 5*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H13 : (f (Int.toNat (-1*t + 2*N + 5*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H11 H12 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H14 : (f (Int.toNat (-1*t + 0*N + 6*K + 0)) : ℤ) = (-1*t + 0*N + 6*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H15 : (f (Int.toNat (-1*t + 1*N + 6*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H12 H14 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H16 : (f (Int.toNat (-1*t + 2*N + 6*K + 0)) : ℤ) = (-2*t + 2*N + 10*K + 0) := by
    exact certify hstep hkn H13 H15 H12 H12 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H17 : (f (Int.toNat (-1*t + 4*N + 2*K + 0)) : ℤ) = (-1*t + 4*N + 2*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H18 : (f (Int.toNat (-1*t + 3*N + 3*K + 0)) : ℤ) = (-1*t + 3*N + 3*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H19 : (f (Int.toNat (-1*t + 4*N + 3*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H17 H18 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H20 : (f (Int.toNat (-1*t + 3*N + 4*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H18 H11 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H21 : (f (Int.toNat (-1*t + 4*N + 4*K + 0)) : ℤ) = (-2*t + 6*N + 6*K + 0) := by
    exact certify hstep hkn H19 H20 H18 H18 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H22 : (f (Int.toNat (1*t + 0*N + -2*K + 0)) : ℤ) = (-4*t + 8*N + 16*K + 0) := by
    exact certify hstep hkn H7 H10 H16 H21 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H23 : (f (Int.toNat (1*t + -4*N + -1*K + 0)) : ℤ) = (1*t + -4*N + -1*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H24 : (f (Int.toNat (1*t + -3*N + -1*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H8 H23 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H25 : (f (Int.toNat (1*t + -2*N + -1*K + 0)) : ℤ) = (2*t + -6*N + -4*K + 0) := by
    exact certify hstep hkn H9 H24 H8 H8 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H26 : (f (Int.toNat (-1*t + 3*N + 5*K + 0)) : ℤ) = (-2*t + 4*N + 8*K + 0) := by
    exact certify hstep hkn H20 H13 H11 H11 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H27 : (f (Int.toNat (-1*t + 5*N + 1*K + 0)) : ℤ) = (-1*t + 5*N + 1*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H28 : (f (Int.toNat (-1*t + 5*N + 2*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H27 H17 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H29 : (f (Int.toNat (-1*t + 5*N + 3*K + 0)) : ℤ) = (-2*t + 8*N + 4*K + 0) := by
    exact certify hstep hkn H28 H19 H17 H17 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H30 : (f (Int.toNat (1*t + -1*N + -1*K + 0)) : ℤ) = (-4*t + 12*N + 12*K + 0) := by
    exact certify hstep hkn H10 H25 H26 H29 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H31 : (f (Int.toNat (5*t + -8*N + -20*K + 0)) : ℤ) = (5*t + -8*N + -20*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H32 : (f (Int.toNat (5*t + -9*N + -19*K + 0)) : ℤ) = (5*t + -9*N + -19*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H33 : (f (Int.toNat (5*t + -8*N + -19*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H31 H32 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H34 : (f (Int.toNat (5*t + -10*N + -18*K + 0)) : ℤ) = (5*t + -10*N + -18*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H35 : (f (Int.toNat (5*t + -9*N + -18*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H32 H34 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H36 : (f (Int.toNat (5*t + -8*N + -18*K + 0)) : ℤ) = (10*t + -18*N + -38*K + 0) := by
    exact certify hstep hkn H33 H35 H32 H32 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H37 : (f (Int.toNat (5*t + -11*N + -17*K + 0)) : ℤ) = (5*t + -11*N + -17*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H38 : (f (Int.toNat (5*t + -10*N + -17*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H34 H37 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H39 : (f (Int.toNat (5*t + -9*N + -17*K + 0)) : ℤ) = (10*t + -20*N + -36*K + 0) := by
    exact certify hstep hkn H35 H38 H34 H34 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H40 : (f (Int.toNat (-5*t + 10*N + 19*K + 0)) : ℤ) = (-5*t + 10*N + 19*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H41 : (f (Int.toNat (-5*t + 9*N + 20*K + 0)) : ℤ) = (-5*t + 9*N + 20*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H42 : (f (Int.toNat (-5*t + 10*N + 20*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H40 H41 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H43 : (f (Int.toNat (-5*t + 8*N + 21*K + 0)) : ℤ) = (-5*t + 8*N + 21*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H44 : (f (Int.toNat (-5*t + 9*N + 21*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H41 H43 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H45 : (f (Int.toNat (-5*t + 10*N + 21*K + 0)) : ℤ) = (-10*t + 18*N + 40*K + 0) := by
    exact certify hstep hkn H42 H44 H41 H41 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H46 : (f (Int.toNat (-5*t + 12*N + 17*K + 0)) : ℤ) = (-5*t + 12*N + 17*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H47 : (f (Int.toNat (-5*t + 11*N + 18*K + 0)) : ℤ) = (-5*t + 11*N + 18*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H48 : (f (Int.toNat (-5*t + 12*N + 18*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H46 H47 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H49 : (f (Int.toNat (-5*t + 11*N + 19*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H47 H40 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H50 : (f (Int.toNat (-5*t + 12*N + 19*K + 0)) : ℤ) = (-10*t + 22*N + 36*K + 0) := by
    exact certify hstep hkn H48 H49 H47 H47 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H51 : (f (Int.toNat (5*t + -8*N + -17*K + 0)) : ℤ) = (-20*t + 40*N + 76*K + 0) := by
    exact certify hstep hkn H36 H39 H45 H50 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H52 : (f (Int.toNat (5*t + -12*N + -16*K + 0)) : ℤ) = (5*t + -12*N + -16*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H53 : (f (Int.toNat (5*t + -13*N + -15*K + 0)) : ℤ) = (5*t + -13*N + -15*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H54 : (f (Int.toNat (5*t + -12*N + -15*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H52 H53 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H55 : (f (Int.toNat (5*t + -13*N + -14*K + 0)) : ℤ) = (5*t + -13*N + -14*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H56 : (f (Int.toNat (5*t + -12*N + -14*K + 0)) : ℤ) = (5*t + -12*N + -15*K + 0) := by
    exact certify hstep hkn H54 H55 H53 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H57 : (f (Int.toNat (5*t + -14*N + -13*K + 0)) : ℤ) = (5*t + -14*N + -13*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H58 : (f (Int.toNat (5*t + -13*N + -13*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H55 H57 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H59 : (f (Int.toNat (0*t + -1*N + 2*K + 0)) : ℤ) = (0*t + -1*N + 2*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H60 : (f (Int.toNat (0*t + 0*N + 2*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H2 H59 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H61 : (f (Int.toNat (5*t + -12*N + -13*K + 0)) : ℤ) = (5*t + -12*N + -13*K + 0) := by
    exact certify hstep hkn H56 H58 H60 H55 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H62 : (f (Int.toNat (1*t + 0*N + -1*K + 0)) : ℤ) = (-15*t + 28*N + 63*K + 0) := by
    exact certify hstep hkn H22 H30 H51 H61 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H63 : (f (Int.toNat (1*t + -5*N + 0*K + 0)) : ℤ) = (1*t + -5*N + 0*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H64 : (f (Int.toNat (1*t + -4*N + 0*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H23 H63 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H65 : (f (Int.toNat (1*t + -3*N + 0*K + 0)) : ℤ) = (2*t + -8*N + -2*K + 0) := by
    exact certify hstep hkn H24 H64 H23 H23 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H66 : (f (Int.toNat (-1*t + 6*N + 0*K + 0)) : ℤ) = (-1*t + 6*N + 0*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H67 : (f (Int.toNat (-1*t + 6*N + 1*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H66 H27 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H68 : (f (Int.toNat (-1*t + 6*N + 2*K + 0)) : ℤ) = (-2*t + 10*N + 2*K + 0) := by
    exact certify hstep hkn H67 H28 H27 H27 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H69 : (f (Int.toNat (1*t + -2*N + 0*K + 0)) : ℤ) = (-4*t + 16*N + 8*K + 0) := by
    exact certify hstep hkn H25 H65 H21 H68 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H70 : (f (Int.toNat (5*t + -15*N + -12*K + 0)) : ℤ) = (5*t + -15*N + -12*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H71 : (f (Int.toNat (5*t + -14*N + -12*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H57 H70 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H72 : (f (Int.toNat (5*t + -13*N + -12*K + 0)) : ℤ) = (10*t + -28*N + -26*K + 0) := by
    exact certify hstep hkn H58 H71 H57 H57 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H73 : (f (Int.toNat (5*t + -17*N + -10*K + 0)) : ℤ) = (5*t + -17*N + -10*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H74 : (f (Int.toNat (5*t + -18*N + -9*K + 0)) : ℤ) = (5*t + -18*N + -9*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H75 : (f (Int.toNat (5*t + -17*N + -9*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H73 H74 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H76 : (f (Int.toNat (5*t + -19*N + -8*K + 0)) : ℤ) = (5*t + -19*N + -8*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H77 : (f (Int.toNat (5*t + -18*N + -8*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H74 H76 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H78 : (f (Int.toNat (5*t + -17*N + -8*K + 0)) : ℤ) = (10*t + -36*N + -18*K + 0) := by
    exact certify hstep hkn H75 H77 H74 H74 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H79 : (f (Int.toNat (1*t + -1*N + 0*K + 0)) : ℤ) = (20*t + -64*N + -44*K + 0) := by
    exact certify hstep hkn H30 H69 H72 H78 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H := lookup_lt (i := (1*t + 0*N + 0*K + 0)) hstep (by clear * - hk hn hr hA hB hC hD hN hK; omega) hkn
    (show (f (Int.toNat ((1*t + 0*N + 0*K + 0) - (k : ℤ))) : ℤ) = (-15*t + 28*N + 63*K + 0) by
      rw [show (1*t + 0*N + 0*K + 0) - (k : ℤ) = (1*t + 0*N + -1*K + 0) from (by clear * - hk hn hr hA hB hC hD hN hK; omega)]
      exact H62)
  clear * - hk hn hr hA hB hC hD hN hK H
  omega

set_option maxHeartbeats 2500000 in
private theorem nearD (n k : ℕ) (t : ℤ) (hk : 128 ≤ k) (hn : k < n) (hr : n < k+5) (hA : 1 ≤ 5*t-18*(k:ℤ)-10*(n:ℤ)) (hB : 5*t-18*(k:ℤ)-10*(n:ℤ) ≤ 5) (hC : n = k+1) (hD : 5*t-18*(k:ℤ)-10*(n:ℤ) = 5) :
    ¬ Immortal n k := by
  rintro ⟨f,hf,hstep⟩
  let N : ℤ := (n : ℤ)
  let K : ℤ := (k : ℤ)
  have hN : N = (n : ℤ) := rfl
  have hK : K = (k : ℤ) := rfl
  have hkn : k ≤ n := by omega
  have H0 : (f (Int.toNat (1*t + 0*N + -5*K + 0)) : ℤ) = (1*t + 0*N + -5*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H1 : (f (Int.toNat (1*t + -1*N + -4*K + 0)) : ℤ) = (1*t + -1*N + -4*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H2 : (f (Int.toNat (0*t + 0*N + 1*K + 0)) : ℤ) = (0*t + 0*N + 1*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H3 : (f (Int.toNat (0*t + 1*N + 0*K + 0)) : ℤ) = (0*t + 1*N + 0*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H4 : (f (Int.toNat (1*t + 0*N + -4*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H0 H1 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H5 : (f (Int.toNat (1*t + -2*N + -3*K + 0)) : ℤ) = (1*t + -2*N + -3*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H6 : (f (Int.toNat (1*t + -1*N + -3*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H1 H5 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H7 : (f (Int.toNat (1*t + 0*N + -3*K + 0)) : ℤ) = (2*t + -2*N + -8*K + 0) := by
    exact certify hstep hkn H4 H6 H1 H1 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H8 : (f (Int.toNat (1*t + -3*N + -2*K + 0)) : ℤ) = (1*t + -3*N + -2*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H9 : (f (Int.toNat (1*t + -2*N + -2*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H5 H8 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H10 : (f (Int.toNat (1*t + -1*N + -2*K + 0)) : ℤ) = (2*t + -4*N + -6*K + 0) := by
    exact certify hstep hkn H6 H9 H5 H5 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H11 : (f (Int.toNat (-1*t + 2*N + 4*K + 0)) : ℤ) = (-1*t + 2*N + 4*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H12 : (f (Int.toNat (-1*t + 1*N + 5*K + 0)) : ℤ) = (-1*t + 1*N + 5*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H13 : (f (Int.toNat (-1*t + 2*N + 5*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H11 H12 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H14 : (f (Int.toNat (-1*t + 0*N + 6*K + 0)) : ℤ) = (-1*t + 0*N + 6*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H15 : (f (Int.toNat (-1*t + 1*N + 6*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H12 H14 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H16 : (f (Int.toNat (-1*t + 2*N + 6*K + 0)) : ℤ) = (-2*t + 2*N + 10*K + 0) := by
    exact certify hstep hkn H13 H15 H12 H12 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H17 : (f (Int.toNat (-1*t + 4*N + 2*K + 0)) : ℤ) = (-1*t + 4*N + 2*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H18 : (f (Int.toNat (-1*t + 3*N + 3*K + 0)) : ℤ) = (-1*t + 3*N + 3*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H19 : (f (Int.toNat (-1*t + 4*N + 3*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H17 H18 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H20 : (f (Int.toNat (-1*t + 3*N + 4*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H18 H11 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H21 : (f (Int.toNat (-1*t + 4*N + 4*K + 0)) : ℤ) = (-2*t + 6*N + 6*K + 0) := by
    exact certify hstep hkn H19 H20 H18 H18 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H22 : (f (Int.toNat (1*t + 0*N + -2*K + 0)) : ℤ) = (-4*t + 8*N + 16*K + 0) := by
    exact certify hstep hkn H7 H10 H16 H21 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H23 : (f (Int.toNat (1*t + -4*N + -1*K + 0)) : ℤ) = (1*t + -4*N + -1*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H24 : (f (Int.toNat (1*t + -3*N + -1*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H8 H23 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H25 : (f (Int.toNat (1*t + -2*N + -1*K + 0)) : ℤ) = (2*t + -6*N + -4*K + 0) := by
    exact certify hstep hkn H9 H24 H8 H8 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H26 : (f (Int.toNat (-1*t + 3*N + 5*K + 0)) : ℤ) = (-2*t + 4*N + 8*K + 0) := by
    exact certify hstep hkn H20 H13 H11 H11 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H27 : (f (Int.toNat (-1*t + 5*N + 1*K + 0)) : ℤ) = (-1*t + 5*N + 1*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H28 : (f (Int.toNat (-1*t + 5*N + 2*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H27 H17 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H29 : (f (Int.toNat (-1*t + 5*N + 3*K + 0)) : ℤ) = (-2*t + 8*N + 4*K + 0) := by
    exact certify hstep hkn H28 H19 H17 H17 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H30 : (f (Int.toNat (1*t + -1*N + -1*K + 0)) : ℤ) = (-4*t + 12*N + 12*K + 0) := by
    exact certify hstep hkn H10 H25 H26 H29 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H31 : (f (Int.toNat (5*t + -8*N + -20*K + 0)) : ℤ) = (5*t + -8*N + -20*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H32 : (f (Int.toNat (5*t + -9*N + -19*K + 0)) : ℤ) = (5*t + -9*N + -19*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H33 : (f (Int.toNat (5*t + -8*N + -19*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H31 H32 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H34 : (f (Int.toNat (5*t + -10*N + -18*K + 0)) : ℤ) = (5*t + -10*N + -18*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H35 : (f (Int.toNat (5*t + -9*N + -18*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H32 H34 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H36 : (f (Int.toNat (5*t + -8*N + -18*K + 0)) : ℤ) = (10*t + -18*N + -38*K + 0) := by
    exact certify hstep hkn H33 H35 H32 H32 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H37 : (f (Int.toNat (5*t + -11*N + -17*K + 0)) : ℤ) = (5*t + -11*N + -17*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H38 : (f (Int.toNat (5*t + -10*N + -17*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H34 H37 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H39 : (f (Int.toNat (5*t + -9*N + -17*K + 0)) : ℤ) = (10*t + -20*N + -36*K + 0) := by
    exact certify hstep hkn H35 H38 H34 H34 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H40 : (f (Int.toNat (-5*t + 10*N + 19*K + 0)) : ℤ) = (-5*t + 10*N + 19*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H41 : (f (Int.toNat (-5*t + 9*N + 20*K + 0)) : ℤ) = (-5*t + 9*N + 20*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H42 : (f (Int.toNat (-5*t + 10*N + 20*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H40 H41 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H43 : (f (Int.toNat (-5*t + 8*N + 21*K + 0)) : ℤ) = (-5*t + 8*N + 21*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H44 : (f (Int.toNat (-5*t + 9*N + 21*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H41 H43 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H45 : (f (Int.toNat (-5*t + 10*N + 21*K + 0)) : ℤ) = (-10*t + 18*N + 40*K + 0) := by
    exact certify hstep hkn H42 H44 H41 H41 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H46 : (f (Int.toNat (-5*t + 12*N + 17*K + 0)) : ℤ) = (-5*t + 12*N + 17*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H47 : (f (Int.toNat (-5*t + 11*N + 18*K + 0)) : ℤ) = (-5*t + 11*N + 18*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H48 : (f (Int.toNat (-5*t + 12*N + 18*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H46 H47 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H49 : (f (Int.toNat (-5*t + 11*N + 19*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H47 H40 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H50 : (f (Int.toNat (-5*t + 12*N + 19*K + 0)) : ℤ) = (-10*t + 22*N + 36*K + 0) := by
    exact certify hstep hkn H48 H49 H47 H47 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H51 : (f (Int.toNat (5*t + -8*N + -17*K + 0)) : ℤ) = (-20*t + 40*N + 76*K + 0) := by
    exact certify hstep hkn H36 H39 H45 H50 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H52 : (f (Int.toNat (5*t + -12*N + -16*K + 0)) : ℤ) = (5*t + -12*N + -16*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H53 : (f (Int.toNat (5*t + -13*N + -15*K + 0)) : ℤ) = (5*t + -13*N + -15*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H54 : (f (Int.toNat (5*t + -12*N + -15*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H52 H53 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H55 : (f (Int.toNat (5*t + -14*N + -14*K + 0)) : ℤ) = (5*t + -14*N + -14*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H56 : (f (Int.toNat (5*t + -13*N + -14*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H53 H55 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H57 : (f (Int.toNat (5*t + -12*N + -14*K + 0)) : ℤ) = (10*t + -26*N + -30*K + 0) := by
    exact certify hstep hkn H54 H56 H53 H53 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H58 : (f (Int.toNat (5*t + -14*N + -13*K + 0)) : ℤ) = (5*t + -14*N + -13*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H59 : (f (Int.toNat (5*t + -13*N + -13*K + 0)) : ℤ) = (5*t + -13*N + -14*K + 0) := by
    exact certify hstep hkn H56 H58 H55 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H60 : (f (Int.toNat (-5*t + 14*N + 15*K + 0)) : ℤ) = (-5*t + 14*N + 15*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H61 : (f (Int.toNat (-5*t + 13*N + 16*K + 0)) : ℤ) = (-5*t + 13*N + 16*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H62 : (f (Int.toNat (-5*t + 14*N + 16*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H60 H61 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H63 : (f (Int.toNat (-5*t + 13*N + 17*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H61 H46 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H64 : (f (Int.toNat (-5*t + 14*N + 17*K + 0)) : ℤ) = (-10*t + 26*N + 32*K + 0) := by
    exact certify hstep hkn H62 H63 H61 H61 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H65 : (f (Int.toNat (0*t + 1*N + 1*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H3 H2 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H66 : (f (Int.toNat (5*t + -12*N + -13*K + 0)) : ℤ) = (-10*t + 27*N + 33*K + 0) := by
    exact certify hstep hkn H57 H59 H64 H65 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H67 : (f (Int.toNat (1*t + 0*N + -1*K + 0)) : ℤ) = (-30*t + 67*N + 109*K + 0) := by
    exact certify hstep hkn H22 H30 H51 H66 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H68 : (f (Int.toNat (1*t + -5*N + 0*K + 0)) : ℤ) = (1*t + -5*N + 0*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H69 : (f (Int.toNat (1*t + -4*N + 0*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H23 H68 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H70 : (f (Int.toNat (1*t + -3*N + 0*K + 0)) : ℤ) = (2*t + -8*N + -2*K + 0) := by
    exact certify hstep hkn H24 H69 H23 H23 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H71 : (f (Int.toNat (-1*t + 6*N + 0*K + 0)) : ℤ) = (-1*t + 6*N + 0*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H72 : (f (Int.toNat (-1*t + 6*N + 1*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H71 H27 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H73 : (f (Int.toNat (-1*t + 6*N + 2*K + 0)) : ℤ) = (-2*t + 10*N + 2*K + 0) := by
    exact certify hstep hkn H72 H28 H27 H27 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H74 : (f (Int.toNat (1*t + -2*N + 0*K + 0)) : ℤ) = (-4*t + 16*N + 8*K + 0) := by
    exact certify hstep hkn H25 H70 H21 H73 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H75 : (f (Int.toNat (5*t + -15*N + -12*K + 0)) : ℤ) = (5*t + -15*N + -12*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H76 : (f (Int.toNat (5*t + -14*N + -12*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H58 H75 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H77 : (f (Int.toNat (0*t + -1*N + 2*K + 0)) : ℤ) = (0*t + -1*N + 2*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H78 : (f (Int.toNat (0*t + 0*N + 2*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H2 H77 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H79 : (f (Int.toNat (5*t + -13*N + -12*K + 0)) : ℤ) = (5*t + -13*N + -12*K + 0) := by
    exact certify hstep hkn H59 H76 H78 H58 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H80 : (f (Int.toNat (5*t + -17*N + -10*K + 0)) : ℤ) = (5*t + -17*N + -10*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H81 : (f (Int.toNat (5*t + -18*N + -9*K + 0)) : ℤ) = (5*t + -18*N + -9*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H82 : (f (Int.toNat (5*t + -17*N + -9*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H80 H81 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H83 : (f (Int.toNat (5*t + -19*N + -8*K + 0)) : ℤ) = (5*t + -19*N + -8*K + 0) := by
    exact seed hf (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H84 : (f (Int.toNat (5*t + -18*N + -8*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn H81 H83 H2 H3 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H85 : (f (Int.toNat (5*t + -17*N + -8*K + 0)) : ℤ) = (10*t + -36*N + -18*K + 0) := by
    exact certify hstep hkn H82 H84 H81 H81 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H86 : (f (Int.toNat (1*t + -1*N + 0*K + 0)) : ℤ) = (15*t + -49*N + -30*K + 0) := by
    exact certify hstep hkn H30 H74 H79 H85 (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega) (by clear * - hk hn hr hA hB hC hD hN hK; omega)
  have H := lookup_lt (i := (1*t + 0*N + 0*K + 0)) hstep (by clear * - hk hn hr hA hB hC hD hN hK; omega) hkn
    (show (f (Int.toNat ((1*t + 0*N + 0*K + 0) - (k : ℤ))) : ℤ) = (-30*t + 67*N + 109*K + 0) by
      rw [show (1*t + 0*N + 0*K + 0) - (k : ℤ) = (1*t + 0*N + -1*K + 0) from (by clear * - hk hn hr hA hB hC hD hN hK; omega)]
      exact H67)
  clear * - hk hn hr hA hB hC hD hN hK H
  omega

theorem nearBand (n k : ℕ) (hk : 128 ≤ k) (hl : k<n) (hr : n<k+5) :
    ¬ Immortal n k := by
  let x : ℤ := 18*(k:ℤ)+10*(n:ℤ)
  let t : ℤ := x/5+1
  have hA : 1 ≤ 5*t-18*(k:ℤ)-10*(n:ℤ) := by dsimp [t,x]; omega
  have hB : 5*t-18*(k:ℤ)-10*(n:ℤ) ≤ 5 := by dsimp [t,x]; omega
  by_cases hC : 5*t-18*(k:ℤ)-10*(n:ℤ) ≤ (n:ℤ)-k
  · exact nearA n k t hk hl hr hA hB hC
  · by_cases hD : 5*t-18*(k:ℤ)-10*(n:ℤ) ≤ 3*((n:ℤ)-k)
    · exact nearB n k t hk hl hr hA hB (by omega) hD
    · have hn : n = k+1 := by omega
      by_cases he : 5*t-18*(k:ℤ)-10*(n:ℤ) = 4
      · exact nearC n k t hk hl hr hA hB hn he
      · exact nearD n k t hk hl hr hA hB hn (by omega)


end DottyHofstadter

namespace OMA.R_oeis_a240821_R2_H3_R1

open OMA.S_oeis_a240821
open DottyHofstadter

/-- The low-ratio range after the small lag gaps have been removed. -/
def H1 : Prop := ∀ n k : ℕ, 1 ≤ k → k < n → n.Coprime k →
    n ≠ 2*k → n ≠ 4*k → (k < 128 ∧ n < k+5 ∨ 26*k < 25*n) → 2*n < 7*k → ¬ Immortal n k

/-- The range of ratios near four, outside the two certified bands. -/
def H2 : Prop := ∀ n k : ℕ, 1 ≤ k → n.Coprime k →
    n ≠ 4*k → 4*k < n+2 → (10*n < 47*k ∨ k < 30 ∧ 4*n ≤ 21*k) → ¬ Immortal n k

/-- The tail of ratios beyond 21/4. -/
def H3 : Prop := ∀ n k : ℕ, 1 ≤ k → n.Coprime k →
    21*k < 4*n → ¬ Immortal n k

theorem main : H1 → H2 → H3 → OMA.R_oeis_a240821_R2.H3 := by
  intro L M R n k hk hkn hcop h2 h4 hsplit
  by_cases hs : n < k+5 ∧ 128 ≤ k
  · exact nearBand n k hs.2 hkn hs.1
  by_cases hlo : 2*n < 7*k
  · apply L n k hk hkn hcop h2 h4 _ hlo
    rcases hsplit with hs' | hd
    · exact Or.inl ⟨by omega, hs'⟩
    · exact Or.inr hd
  by_cases close : n+2 ≤ 4*k
  · exact lowerBand n k (by omega) (by omega) close
  by_cases middle : 10*n < 47*k
  · exact M n k hk hcop h4 (by omega) (Or.inl middle)
  by_cases tail : 21*k < 4*n
  · exact R n k hk hcop tail
  by_cases hsmall : k < 30
  · exact M n k hk hcop h4 (by omega) (Or.inr ⟨hsmall, by omega⟩)
  · exact upperBand n k (by omega) (by omega) (by omega)

end OMA.R_oeis_a240821_R2_H3_R1
