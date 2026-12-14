import OMAReductions.R_oeis_a240821_R3_H2_R1

/-! Exact affine evaluation certificates for mortality well above the 4k line.
The integer evaluation interface follows Air-crypto, project PR #168935.
Credit: @Hiphex. -/

namespace DottyExterior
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

set_option maxHeartbeats 8000000 in
private theorem certA (n k : ℕ) (t : ℤ) (hk : 1000 ≤ k) (hl : 21*k < 4*n) (hu : 100*n ≤ 533*k) (ha : 5*(n:ℤ)+16*(k:ℤ)+1 ≤ 2*t) (hb : 2*t ≤ 5*(n:ℤ)+16*(k:ℤ)+2) :
    ¬ Immortal n k := by
  rintro ⟨f,hf,hstep⟩
  let N : ℤ := (n : ℤ)
  let K : ℤ := (k : ℤ)
  have hN : N = (n : ℤ) := rfl
  have hK : K = (k : ℤ) := rfl
  have hkn : k ≤ n := by omega
  have s0 : (f (Int.toNat (1*t + 0*N + -16*K + 0)) : ℤ) = (1*t + 0*N + -16*K + 0) := by
    exact seed hf (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s1 : (f (Int.toNat (1*t + -1*N + -15*K + 0)) : ℤ) = (1*t + -1*N + -15*K + 0) := by
    exact seed hf (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s2 : (f (Int.toNat (0*t + 0*N + 1*K + 0)) : ℤ) = (0*t + 0*N + 1*K + 0) := by
    exact seed hf (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s3 : (f (Int.toNat (0*t + 1*N + 0*K + 0)) : ℤ) = (0*t + 1*N + 0*K + 0) := by
    exact seed hf (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s4 : (f (Int.toNat (1*t + 0*N + -15*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn s0 s1 s2 s3 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s5 : (f (Int.toNat (1*t + -1*N + -14*K + 0)) : ℤ) = (1*t + -1*N + -14*K + 0) := by
    exact seed hf (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s6 : (f (Int.toNat (1*t + 0*N + -14*K + 0)) : ℤ) = (1*t + 0*N + -15*K + 0) := by
    exact certify hstep hkn s4 s5 s1 s3 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s7 : (f (Int.toNat (1*t + -1*N + -13*K + 0)) : ℤ) = (1*t + -1*N + -13*K + 0) := by
    exact seed hf (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s8 : (f (Int.toNat (0*t + 0*N + 2*K + 0)) : ℤ) = (0*t + 0*N + 2*K + 0) := by
    exact seed hf (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s9 : (f (Int.toNat (1*t + 0*N + -13*K + 0)) : ℤ) = (0*t + 1*N + 2*K + 0) := by
    exact certify hstep hkn s6 s7 s8 s3 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s10 : (f (Int.toNat (1*t + -1*N + -12*K + 0)) : ℤ) = (1*t + -1*N + -12*K + 0) := by
    exact seed hf (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s11 : (f (Int.toNat (1*t + 0*N + -12*K + 0)) : ℤ) = (1*t + 0*N + -14*K + 0) := by
    exact certify hstep hkn s9 s10 s5 s3 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s12 : (f (Int.toNat (1*t + -1*N + -11*K + 0)) : ℤ) = (1*t + -1*N + -11*K + 0) := by
    exact seed hf (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s13 : (f (Int.toNat (0*t + 0*N + 3*K + 0)) : ℤ) = (0*t + 0*N + 3*K + 0) := by
    exact seed hf (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s14 : (f (Int.toNat (1*t + 0*N + -11*K + 0)) : ℤ) = (0*t + 1*N + 3*K + 0) := by
    exact certify hstep hkn s11 s12 s13 s3 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s15 : (f (Int.toNat (1*t + -2*N + -10*K + 0)) : ℤ) = (1*t + -2*N + -10*K + 0) := by
    exact seed hf (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s16 : (f (Int.toNat (1*t + -1*N + -10*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn s12 s15 s2 s3 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s17 : (f (Int.toNat (1*t + 0*N + -10*K + 0)) : ℤ) = (2*t + -2*N + -24*K + 0) := by
    exact certify hstep hkn s14 s16 s7 s12 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s18 : (f (Int.toNat (1*t + -2*N + -9*K + 0)) : ℤ) = (1*t + -2*N + -9*K + 0) := by
    exact seed hf (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s19 : (f (Int.toNat (1*t + -1*N + -9*K + 0)) : ℤ) = (1*t + -1*N + -10*K + 0) := by
    exact certify hstep hkn s16 s18 s15 s3 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s20 : (f (Int.toNat (-1*t + 2*N + 15*K + 0)) : ℤ) = (-1*t + 2*N + 15*K + 0) := by
    exact seed hf (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s21 : (f (Int.toNat (0*t + 1*N + 1*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn s3 s2 s2 s3 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s22 : (f (Int.toNat (1*t + 0*N + -9*K + 0)) : ℤ) = (-1*t + 3*N + 16*K + 0) := by
    exact certify hstep hkn s17 s19 s20 s21 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s23 : (f (Int.toNat (1*t + -2*N + -8*K + 0)) : ℤ) = (1*t + -2*N + -8*K + 0) := by
    exact seed hf (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s24 : (f (Int.toNat (1*t + -1*N + -8*K + 0)) : ℤ) = (0*t + 1*N + 2*K + 0) := by
    exact certify hstep hkn s19 s23 s8 s3 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s25 : (f (Int.toNat (2*t + -3*N + -24*K + 0)) : ℤ) = (2*t + -3*N + -24*K + 0) := by
    exact seed hf (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s26 : (f (Int.toNat (1*t + 0*N + -8*K + 0)) : ℤ) = (2*t + -2*N + -23*K + 0) := by
    exact certify hstep hkn s22 s24 s25 s16 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s27 : (f (Int.toNat (1*t + -2*N + -7*K + 0)) : ℤ) = (1*t + -2*N + -7*K + 0) := by
    exact seed hf (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s28 : (f (Int.toNat (1*t + -1*N + -7*K + 0)) : ℤ) = (1*t + -1*N + -9*K + 0) := by
    exact certify hstep hkn s24 s27 s18 s3 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s29 : (f (Int.toNat (-1*t + 1*N + 16*K + 0)) : ℤ) = (-1*t + 1*N + 16*K + 0) := by
    exact seed hf (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s30 : (f (Int.toNat (-1*t + 2*N + 16*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn s20 s29 s2 s3 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s31 : (f (Int.toNat (0*t + 1*N + 2*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn s21 s8 s2 s3 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s32 : (f (Int.toNat (1*t + 0*N + -7*K + 0)) : ℤ) = (0*t + 2*N + 2*K + 0) := by
    exact certify hstep hkn s26 s28 s30 s31 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s33 : (f (Int.toNat (1*t + -2*N + -6*K + 0)) : ℤ) = (1*t + -2*N + -6*K + 0) := by
    exact seed hf (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s34 : (f (Int.toNat (1*t + -1*N + -6*K + 0)) : ℤ) = (0*t + 1*N + 3*K + 0) := by
    exact certify hstep hkn s28 s33 s13 s3 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s35 : (f (Int.toNat (1*t + 0*N + -6*K + 0)) : ℤ) = (2*t + -3*N + -18*K + 0) := by
    exact certify hstep hkn s32 s34 s23 s19 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s36 : (f (Int.toNat (1*t + -3*N + -5*K + 0)) : ℤ) = (1*t + -3*N + -5*K + 0) := by
    exact seed hf (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s37 : (f (Int.toNat (1*t + -2*N + -5*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn s33 s36 s2 s3 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s38 : (f (Int.toNat (1*t + -1*N + -5*K + 0)) : ℤ) = (2*t + -4*N + -14*K + 0) := by
    exact certify hstep hkn s34 s37 s23 s33 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s39 : (f (Int.toNat (-1*t + 3*N + 10*K + 0)) : ℤ) = (-1*t + 3*N + 10*K + 0) := by
    exact seed hf (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s40 : (f (Int.toNat (-1*t + 2*N + 11*K + 0)) : ℤ) = (-1*t + 2*N + 11*K + 0) := by
    exact seed hf (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s41 : (f (Int.toNat (-1*t + 3*N + 11*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn s39 s40 s2 s3 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s42 : (f (Int.toNat (-1*t + 2*N + 12*K + 0)) : ℤ) = (-1*t + 2*N + 12*K + 0) := by
    exact seed hf (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s43 : (f (Int.toNat (-1*t + 3*N + 12*K + 0)) : ℤ) = (-1*t + 3*N + 11*K + 0) := by
    exact certify hstep hkn s41 s42 s40 s3 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s44 : (f (Int.toNat (-1*t + 2*N + 13*K + 0)) : ℤ) = (-1*t + 2*N + 13*K + 0) := by
    exact seed hf (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s45 : (f (Int.toNat (-1*t + 3*N + 13*K + 0)) : ℤ) = (0*t + 1*N + 2*K + 0) := by
    exact certify hstep hkn s43 s44 s8 s3 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s46 : (f (Int.toNat (-1*t + 4*N + 5*K + 0)) : ℤ) = (-1*t + 4*N + 5*K + 0) := by
    exact seed hf (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s47 : (f (Int.toNat (-1*t + 3*N + 6*K + 0)) : ℤ) = (-1*t + 3*N + 6*K + 0) := by
    exact seed hf (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s48 : (f (Int.toNat (-1*t + 4*N + 6*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn s46 s47 s2 s3 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s49 : (f (Int.toNat (-1*t + 3*N + 7*K + 0)) : ℤ) = (-1*t + 3*N + 7*K + 0) := by
    exact seed hf (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s50 : (f (Int.toNat (-1*t + 4*N + 7*K + 0)) : ℤ) = (-1*t + 4*N + 6*K + 0) := by
    exact certify hstep hkn s48 s49 s47 s3 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s51 : (f (Int.toNat (-1*t + 3*N + 8*K + 0)) : ℤ) = (-1*t + 3*N + 8*K + 0) := by
    exact seed hf (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s52 : (f (Int.toNat (-1*t + 4*N + 8*K + 0)) : ℤ) = (0*t + 1*N + 2*K + 0) := by
    exact certify hstep hkn s50 s51 s8 s3 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s53 : (f (Int.toNat (-1*t + 3*N + 9*K + 0)) : ℤ) = (-1*t + 3*N + 9*K + 0) := by
    exact seed hf (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s54 : (f (Int.toNat (-1*t + 4*N + 9*K + 0)) : ℤ) = (-1*t + 4*N + 7*K + 0) := by
    exact certify hstep hkn s52 s53 s49 s3 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s55 : (f (Int.toNat (1*t + 0*N + -5*K + 0)) : ℤ) = (-1*t + 5*N + 9*K + 0) := by
    exact certify hstep hkn s35 s38 s45 s54 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s56 : (f (Int.toNat (1*t + -3*N + -4*K + 0)) : ℤ) = (1*t + -3*N + -4*K + 0) := by
    exact seed hf (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s57 : (f (Int.toNat (1*t + -2*N + -4*K + 0)) : ℤ) = (1*t + -2*N + -5*K + 0) := by
    exact certify hstep hkn s37 s56 s36 s3 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s58 : (f (Int.toNat (1*t + -1*N + -4*K + 0)) : ℤ) = (-1*t + 4*N + 11*K + 0) := by
    exact certify hstep hkn s38 s57 s39 s21 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s59 : (f (Int.toNat (2*t + -5*N + -13*K + 0)) : ℤ) = (2*t + -5*N + -13*K + 0) := by
    exact seed hf (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s60 : (f (Int.toNat (2*t + -4*N + -17*K + 0)) : ℤ) = (2*t + -4*N + -17*K + 0) := by
    exact seed hf (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s61 : (f (Int.toNat (2*t + -5*N + -16*K + 0)) : ℤ) = (2*t + -5*N + -16*K + 0) := by
    exact seed hf (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s62 : (f (Int.toNat (2*t + -4*N + -16*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn s60 s61 s2 s3 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s63 : (f (Int.toNat (2*t + -5*N + -15*K + 0)) : ℤ) = (2*t + -5*N + -15*K + 0) := by
    exact seed hf (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s64 : (f (Int.toNat (2*t + -4*N + -15*K + 0)) : ℤ) = (2*t + -4*N + -16*K + 0) := by
    exact certify hstep hkn s62 s63 s61 s3 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s65 : (f (Int.toNat (1*t + 0*N + -4*K + 0)) : ℤ) = (4*t + -9*N + -29*K + 0) := by
    exact certify hstep hkn s55 s58 s59 s64 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s66 : (f (Int.toNat (1*t + -3*N + -3*K + 0)) : ℤ) = (1*t + -3*N + -3*K + 0) := by
    exact seed hf (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s67 : (f (Int.toNat (1*t + -2*N + -3*K + 0)) : ℤ) = (0*t + 1*N + 2*K + 0) := by
    exact certify hstep hkn s57 s66 s8 s3 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s68 : (f (Int.toNat (2*t + -5*N + -14*K + 0)) : ℤ) = (2*t + -5*N + -14*K + 0) := by
    exact seed hf (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s69 : (f (Int.toNat (1*t + -1*N + -3*K + 0)) : ℤ) = (2*t + -4*N + -13*K + 0) := by
    exact certify hstep hkn s58 s67 s68 s37 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s70 : (f (Int.toNat (-3*t + 9*N + 21*K + 0)) : ℤ) = (-3*t + 9*N + 21*K + 0) := by
    exact seed hf (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s71 : (f (Int.toNat (-3*t + 8*N + 22*K + 0)) : ℤ) = (-3*t + 8*N + 22*K + 0) := by
    exact seed hf (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s72 : (f (Int.toNat (-3*t + 9*N + 22*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn s70 s71 s2 s3 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s73 : (f (Int.toNat (-3*t + 8*N + 23*K + 0)) : ℤ) = (-3*t + 8*N + 23*K + 0) := by
    exact seed hf (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s74 : (f (Int.toNat (-3*t + 9*N + 23*K + 0)) : ℤ) = (-3*t + 9*N + 22*K + 0) := by
    exact certify hstep hkn s72 s73 s71 s3 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s75 : (f (Int.toNat (-3*t + 8*N + 24*K + 0)) : ℤ) = (-3*t + 8*N + 24*K + 0) := by
    exact seed hf (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s76 : (f (Int.toNat (-3*t + 9*N + 24*K + 0)) : ℤ) = (0*t + 1*N + 2*K + 0) := by
    exact certify hstep hkn s74 s75 s8 s3 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s77 : (f (Int.toNat (-3*t + 8*N + 25*K + 0)) : ℤ) = (-3*t + 8*N + 25*K + 0) := by
    exact seed hf (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s78 : (f (Int.toNat (-3*t + 9*N + 25*K + 0)) : ℤ) = (-3*t + 9*N + 23*K + 0) := by
    exact certify hstep hkn s76 s77 s73 s3 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s79 : (f (Int.toNat (-3*t + 8*N + 26*K + 0)) : ℤ) = (-3*t + 8*N + 26*K + 0) := by
    exact seed hf (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s80 : (f (Int.toNat (-3*t + 9*N + 26*K + 0)) : ℤ) = (0*t + 1*N + 3*K + 0) := by
    exact certify hstep hkn s78 s79 s13 s3 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s81 : (f (Int.toNat (-1*t + 4*N + 10*K + 0)) : ℤ) = (0*t + 1*N + 3*K + 0) := by
    exact certify hstep hkn s54 s39 s13 s3 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s82 : (f (Int.toNat (1*t + 0*N + -3*K + 0)) : ℤ) = (0*t + 2*N + 6*K + 0) := by
    exact certify hstep hkn s65 s69 s80 s81 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s83 : (f (Int.toNat (1*t + -3*N + -2*K + 0)) : ℤ) = (1*t + -3*N + -2*K + 0) := by
    exact seed hf (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s84 : (f (Int.toNat (1*t + -2*N + -2*K + 0)) : ℤ) = (1*t + -2*N + -4*K + 0) := by
    exact certify hstep hkn s67 s83 s56 s3 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s85 : (f (Int.toNat (1*t + -1*N + -2*K + 0)) : ℤ) = (0*t + 2*N + 2*K + 0) := by
    exact certify hstep hkn s69 s84 s41 s31 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s86 : (f (Int.toNat (1*t + 0*N + -2*K + 0)) : ℤ) = (2*t + -4*N + -13*K + 0) := by
    exact certify hstep hkn s82 s85 s23 s57 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s87 : (f (Int.toNat (1*t + -3*N + -1*K + 0)) : ℤ) = (1*t + -3*N + -1*K + 0) := by
    exact seed hf (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s88 : (f (Int.toNat (1*t + -2*N + -1*K + 0)) : ℤ) = (0*t + 1*N + 3*K + 0) := by
    exact certify hstep hkn s84 s87 s13 s3 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s89 : (f (Int.toNat (1*t + -1*N + -1*K + 0)) : ℤ) = (2*t + -5*N + -8*K + 0) := by
    exact certify hstep hkn s85 s88 s66 s57 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s90 : (f (Int.toNat (-1*t + 4*N + 11*K + 0)) : ℤ) = (-2*t + 6*N + 18*K + 0) := by
    exact certify hstep hkn s81 s41 s51 s39 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s91 : (f (Int.toNat (-1*t + 4*N + 12*K + 0)) : ℤ) = (1*t + -1*N + -5*K + 0) := by
    exact certify hstep hkn s90 s43 s33 s21 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s92 : (f (Int.toNat (-1*t + 5*N + 0*K + 0)) : ℤ) = (-1*t + 5*N + 0*K + 0) := by
    exact seed hf (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s93 : (f (Int.toNat (-1*t + 4*N + 1*K + 0)) : ℤ) = (-1*t + 4*N + 1*K + 0) := by
    exact seed hf (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s94 : (f (Int.toNat (-1*t + 5*N + 1*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn s92 s93 s2 s3 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s95 : (f (Int.toNat (-1*t + 4*N + 2*K + 0)) : ℤ) = (-1*t + 4*N + 2*K + 0) := by
    exact seed hf (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s96 : (f (Int.toNat (-1*t + 5*N + 2*K + 0)) : ℤ) = (-1*t + 5*N + 1*K + 0) := by
    exact certify hstep hkn s94 s95 s93 s3 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s97 : (f (Int.toNat (-1*t + 4*N + 3*K + 0)) : ℤ) = (-1*t + 4*N + 3*K + 0) := by
    exact seed hf (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s98 : (f (Int.toNat (-1*t + 5*N + 3*K + 0)) : ℤ) = (0*t + 1*N + 2*K + 0) := by
    exact certify hstep hkn s96 s97 s8 s3 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s99 : (f (Int.toNat (-1*t + 4*N + 4*K + 0)) : ℤ) = (-1*t + 4*N + 4*K + 0) := by
    exact seed hf (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s100 : (f (Int.toNat (-1*t + 5*N + 4*K + 0)) : ℤ) = (-1*t + 5*N + 2*K + 0) := by
    exact certify hstep hkn s98 s99 s95 s3 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s101 : (f (Int.toNat (-1*t + 5*N + 5*K + 0)) : ℤ) = (0*t + 1*N + 3*K + 0) := by
    exact certify hstep hkn s100 s46 s13 s3 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s102 : (f (Int.toNat (-1*t + 5*N + 6*K + 0)) : ℤ) = (-2*t + 8*N + 8*K + 0) := by
    exact certify hstep hkn s101 s48 s97 s46 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s103 : (f (Int.toNat (-1*t + 5*N + 7*K + 0)) : ℤ) = (1*t + -2*N + 0*K + 0) := by
    exact certify hstep hkn s102 s50 s87 s21 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s104 : (f (Int.toNat (1*t + 0*N + -1*K + 0)) : ℤ) = (2*t + -3*N + -5*K + 0) := by
    exact certify hstep hkn s86 s89 s91 s103 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s105 : (f (Int.toNat (1*t + -4*N + 0*K + 0)) : ℤ) = (1*t + -4*N + 0*K + 0) := by
    exact seed hf (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s106 : (f (Int.toNat (1*t + -3*N + 0*K + 0)) : ℤ) = (0*t + 1*N + 1*K + 0) := by
    exact certify hstep hkn s87 s105 s2 s3 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s107 : (f (Int.toNat (1*t + -2*N + 0*K + 0)) : ℤ) = (2*t + -6*N + -4*K + 0) := by
    exact certify hstep hkn s88 s106 s66 s87 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have s108 : (f (Int.toNat (1*t + -1*N + 0*K + 0)) : ℤ) = (-1*t + 6*N + 4*K + 0) := by
    exact certify hstep hkn s89 s107 s52 s100 (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega) (by clear * - hk hl hu ha hb hN hK; omega)
  have hbad := lookup_lt (i := t) hstep (by clear * - hk hl hu ha hb hN hK; omega) hkn
    (show (f (Int.toNat (t - (k : ℤ))) : ℤ) = (2*t + -3*N + -5*K + 0) by
      rw [show t - (k : ℤ) = (1*t + 0*N + -1*K + 0) from (by clear * - hk hl hu ha hb hN hK; omega)]
      exact s104)
  clear * - hk hl hu ha hb hN hK hbad
  omega

theorem bandA (n k : ℕ) (hk : 1000 ≤ k) (hl : 21*k < 4*n) (hu : 100*n ≤ 533*k) :
    ¬ Immortal n k := by
  let z : ℤ := 5*(n:ℤ)+16*(k:ℤ)
  let t : ℤ := z/2+1
  have h₁ : z+1 ≤ 2*t := by dsimp [t]; omega
  have h₂ : 2*t ≤ z+2 := by dsimp [t]; omega
  exact certA n k t hk hl hu h₁ h₂

end DottyExterior

namespace OMA.R_oeis_a240821_R3_H2_R1_H2_R1

open OMA.S_oeis_a240821

/-- The high-ratio cases below six, except for the newly certified band.
The excluded band is 21/4 < n/k ≤ 533/100 with k ≥ 1000. -/
def H1 : Prop := ∀ n k : ℕ, 1 ≤ k → 7*k < 2*n → 4*k ≤ n+1 → n < 6*k →
    ¬ (1000 ≤ k ∧ 21*k < 4*n ∧ 100*n ≤ 533*k) →
    (Immortal n k ↔ n = 4*k)

/-- Ratios at least six, where no immortal line is conjectured. -/
def H2 : Prop := ∀ n k : ℕ, 1 ≤ k → 6*k ≤ n → ¬ Immortal n k

theorem main : H1 → H2 → OMA.R_oeis_a240821_R3_H2_R1.H2 := by
  intro h1 h2 n k hk hh hline
  by_cases ht : 6*k ≤ n
  · constructor
    · intro hm; exact (h2 n k hk ht hm).elim
    · intro he; omega
  · by_cases hc : 1000 ≤ k ∧ 21*k < 4*n ∧ 100*n ≤ 533*k
    · obtain ⟨ha,hb,hc⟩ := hc
      constructor
      · intro hm; exact (DottyExterior.bandA n k ha hb hc hm).elim
      · intro he; omega
    · exact h1 n k hk hh hline (by omega) hc

end OMA.R_oeis_a240821_R3_H2_R1_H2_R1
