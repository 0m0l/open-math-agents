import OMAReductions.R_mo_316985_R1
import Mathlib

/-!
# mo-316985.R1.H1: Orthogonal basis of symmetric unitary matrices for every even `n > 0`

Write `n = 2 * m` (`m ≥ 1`) and `q = n - 1 = 2 * m - 1` (odd).
We construct `n + q * m = (n + 1).choose 2` pairwise Hilbert-Schmidt orthogonal symmetric unitary
matrices indexed by `Fin n ⊕ (Fin q × Fin m)`:

1. `n` diagonal DFT unitaries `D t = diag(ω_n ^ (t * a))` for `t : Fin n`.
2. For each round `r : Fin q` of the round-robin 1-factorization of `K_n` (with fixed-point-free
   involution `σ r` on `Fin n` pairing `r ↔ q` and `a ↔ (2r - a) mod q`, and edge index
   `edgeIdx r : Fin n → Fin m` taking every value in `Fin m` on each edge pair `{a, σ r a}`),
   and each character `s : Fin m`, the phased matching matrix
   `(M r s) a b = if b = σ r a then ω_m ^ (s * edgeIdx r a) else 0`.

Pairwise trace-orthogonality follows from disjoint supports (between `D` and `M`, or between
distinct rounds `r ≠ r'`) and root-of-unity orthogonality (within `D` or within a fixed round `r`).
Linear independence follows immediately from pairwise trace-orthogonality and `tr(Uᵢ Uᵢᴴ) = n ≠ 0`.
Spanning the symmetric matrices follows directly by discrete Fourier inversion on the diagonal and
on each matching `σ r`, recovering every symmetric elementary matrix `E_{a,a}` and `E_{a,b} + E_{b,a}`.
-/

namespace OMA.Proof_mo_316985_R1_H1

open OMA.S_mo_316985 Matrix

/-- Primitive `N`-th root of unity `exp(2πi / N)`. -/
private noncomputable def zeta (N : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))

private lemma star_zeta_pow (N k : ℕ) :
    star (zeta N ^ k) = Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ))) := by
  rw [star_pow, Complex.star_def]
  rw [show zeta N = Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) from rfl]
  rw [← Complex.exp_conj, ← Complex.exp_nat_mul]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
  ring

private lemma zeta_pow_mul_star_self (N k : ℕ) :
    zeta N ^ k * star (zeta N ^ k) = 1 := by
  rw [star_zeta_pow]
  rw [show zeta N ^ k = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ)) by
    dsimp [zeta]; rw [← Complex.exp_nat_mul]; congr 1; ring]
  rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

private lemma zeta_pow_mul_star (N a b : ℕ) :
    zeta N ^ a * star (zeta N ^ b) =
      Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) - (b : ℂ)) / (N : ℂ)) := by
  rw [star_zeta_pow]
  rw [show zeta N ^ a = Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (N : ℂ)) by
    dsimp [zeta]; rw [← Complex.exp_nat_mul]; congr 1; ring]
  rw [← Complex.exp_add]
  congr 1
  ring

/-- Discrete Fourier orthogonality over \Fin N\. -/
private lemma dft_sum {N : ℕ} (hN : 0 < N) (x y : Fin N) :
    (∑ t : Fin N, zeta N ^ (t.val * x.val) * star (zeta N ^ (t.val * y.val))) =
      if x = y then (N : ℂ) else 0 := by
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl]
    rw [Finset.sum_congr rfl fun t _ => zeta_pow_mul_star_self N (t.val * x.val)]
    simp
  · rw [if_neg hxy]
    let w : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((x.val : ℂ) - (y.val : ℂ)) / (N : ℂ))
    have hterm : ∀ t : Fin N,
        zeta N ^ (t.val * x.val) * star (zeta N ^ (t.val * y.val)) = w ^ t.val := by
      intro t
      rw [zeta_pow_mul_star]
      dsimp [w]
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun k => w ^ k) N]
    have hw_ne : w ≠ 1 := by
      intro hw1
      rw [Complex.exp_eq_one_iff] at hw1
      obtain ⟨k, hk⟩ := hw1
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have h1 : (2 * Real.pi * Complex.I : ℂ) * (((x.val : ℂ) - (y.val : ℂ)) / (N : ℂ)) =
          (2 * Real.pi * Complex.I : ℂ) * (k : ℂ) := by
        calc
          _ = 2 * Real.pi * Complex.I * ((x.val : ℂ) - (y.val : ℂ)) / (N : ℂ) := by ring
          _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
          _ = _ := by ring
      have h2 : ((x.val : ℂ) - (y.val : ℂ)) / (N : ℂ) = (k : ℂ) := mul_left_cancel₀ hpi h1
      have h3 : ((x.val : ℂ) - (y.val : ℂ)) = (k : ℂ) * (N : ℂ) := (div_eq_iff hN0).mp h2
      have h4 : ((x.val : ℤ) - (y.val : ℤ) : ℤ) = k * (N : ℤ) := by
        exact_mod_cast h3
      have hlt1 : -(N : ℤ) < (x.val : ℤ) - (y.val : ℤ) := by omega
      have hlt2 : (x.val : ℤ) - (y.val : ℤ) < (N : ℤ) := by omega
      have hk0 : k = 0 := by nlinarith
      rw [hk0, zero_mul] at h4
      exact hxy (Fin.ext (by omega))
    have hw_pow : w ^ N = 1 := by
      dsimp [w]
      rw [← Complex.exp_nat_mul]
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      rw [show (N : ℂ) * (2 * Real.pi * Complex.I * ((x.val : ℂ) - (y.val : ℂ)) / (N : ℂ)) =
          (((x.val : ℤ) - (y.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
        push_cast; field_simp [hN0]]
      exact Complex.exp_int_mul_two_pi_mul_I _
    rw [geom_sum_eq hw_ne, hw_pow, sub_self, zero_div]

private lemma nat_mod_sub_dvd (x q : ℕ) : (q : ℤ) ∣ ((x : ℤ) - ((x % q : ℕ) : ℤ)) :=
  ⟨(x / q : ℕ), by
    have h := Nat.div_add_mod x q
    have hz : (q : ℤ) * (x / q : ℕ) + ((x % q : ℕ) : ℤ) = (x : ℤ) := by exact_mod_cast h
    linarith⟩

private lemma nat_eq_of_dvd_sub {a b q : ℕ} (ha : a < q) (hb : b < q)
    (h : (q : ℤ) ∣ ((a : ℤ) - (b : ℤ))) : a = b := by
  obtain ⟨k, hk⟩ := h
  have hk0 : k = 0 := by nlinarith
  rw [hk0, mul_zero] at hk
  omega

private lemma nat_eq_of_dvd_two_mul_sub {a b m : ℕ} (hm : 0 < m)
    (ha : a < 2 * m - 1) (hb : b < 2 * m - 1)
    (h : ((2 * m - 1 : ℕ) : ℤ) ∣ (2 * ((a : ℤ) - (b : ℤ)))) : a = b := by
  let q := 2 * m - 1
  have h2m : (2 : ℤ) * (m : ℤ) = (q : ℤ) + 1 := by omega
  obtain ⟨k, hk⟩ := h
  have h1 : (q : ℤ) ∣ ((a : ℤ) - (b : ℤ)) := ⟨(m : ℤ) * k - ((a : ℤ) - (b : ℤ)), by nlinarith⟩
  exact nat_eq_of_dvd_sub ha hb h1

/-- Round-robin perfect matching involution \σ m r\ on \Fin (2 * m)\ for  : Fin (2 * m - 1)\. -/
private def sigma (m : ℕ) (hm : 0 < m) (r : Fin (2 * m - 1)) (a : Fin (2 * m)) : Fin (2 * m) :=
  if a.val = 2 * m - 1 then ⟨r.val, by omega⟩
  else if a.val = r.val then ⟨2 * m - 1, by omega⟩
  else ⟨(2 * r.val + (2 * m - 1) - a.val) % (2 * m - 1), by
    have hq : 0 < 2 * m - 1 := by omega
    exact lt_trans (Nat.mod_lt _ hq) (by omega)⟩

private lemma sigma_ne_self {m : ℕ} (hm : 0 < m) (r : Fin (2 * m - 1)) (a : Fin (2 * m)) :
    sigma m hm r a ≠ a := by
  intro h
  have hval := congrArg Fin.val h
  let q := 2 * m - 1
  by_cases haq : a.val = q
  · simp only [sigma, q, if_pos haq] at hval; omega
  · by_cases har : a.val = r.val
    · simp only [sigma, q, if_neg haq, if_pos har] at hval; omega
    · simp only [sigma, q, if_neg haq, if_neg har] at hval
      have hd := nat_mod_sub_dvd (2 * r.val + q - a.val) q
      rw [hval] at hd
      have h2 : (q : ℤ) ∣ (2 * ((r.val : ℤ) - (a.val : ℤ))) := by
        obtain ⟨k, hk⟩ := hd
        refine ⟨k - 1, ?_⟩
        have hsub : ((2 * r.val + q - a.val : ℕ) : ℤ) = 2 * (r.val : ℤ) + (q : ℤ) - (a.val : ℤ) := by omega
        nlinarith
      exact har (nat_eq_of_dvd_two_mul_sub hm r.isLt (by omega) h2).symm

private lemma sigma_invol {m : ℕ} (hm : 0 < m) (r : Fin (2 * m - 1)) (a : Fin (2 * m)) :
    sigma m hm r (sigma m hm r a) = a := by
  ext
  let q := 2 * m - 1
  have hq : 0 < q := by omega
  by_cases haq : a.val = q
  · have h1 : sigma m hm r a = ⟨r.val, by omega⟩ := by dsimp [sigma]; rw [if_pos haq]
    rw [h1]; simp only [sigma, q, if_neg (by omega : r.val ≠ q), ite_true]; exact haq.symm
  · by_cases har : a.val = r.val
    · have h1 : sigma m hm r a = ⟨q, by omega⟩ := by dsimp [sigma]; rw [if_neg haq, if_pos har]
      rw [h1]; simp only [sigma, q, ite_true]; exact har.symm
    · let b := (2 * r.val + q - a.val) % q
      have hb_lt : b < q := Nat.mod_lt _ hq
      have h1 : sigma m hm r a = ⟨b, by omega⟩ := by dsimp [sigma]; rw [if_neg haq, if_neg har]
      rw [h1]
      have hd1 := nat_mod_sub_dvd (2 * r.val + q - a.val) q
      have hsub1 : ((2 * r.val + q - a.val : ℕ) : ℤ) = 2 * (r.val : ℤ) + (q : ℤ) - (a.val : ℤ) := by omega
      have hbr : b ≠ r.val := by
        intro heq
        obtain ⟨k, hk⟩ := hd1
        have h2 : (q : ℤ) ∣ ((r.val : ℤ) - (a.val : ℤ)) := ⟨k - 1, by
          have : (b : ℤ) = (r.val : ℤ) := by exact_mod_cast heq
          nlinarith⟩
        exact har (nat_eq_of_dvd_sub r.isLt (by omega) h2).symm
      simp only [sigma, q, if_neg (by omega : b ≠ q), if_neg hbr]
      have hd2 := nat_mod_sub_dvd (2 * r.val + q - b) q
      have hsub2 : ((2 * r.val + q - b : ℕ) : ℤ) = 2 * (r.val : ℤ) + (q : ℤ) - (b : ℤ) := by omega
      have hd_fin : (q : ℤ) ∣ ((((2 * r.val + q - b) % q : ℕ) : ℤ) - (a.val : ℤ)) := by
        obtain ⟨k₁, hk₁⟩ := hd1
        obtain ⟨k₂, hk₂⟩ := hd2
        exact ⟨k₁ - k₂, by nlinarith⟩
      exact nat_eq_of_dvd_sub (Nat.mod_lt _ hq) (by omega) hd_fin

private lemma sigma_unique_round {m : ℕ} (hm : 0 < m)
    {r₁ r₂ : Fin (2 * m - 1)} {a : Fin (2 * m)}
    (h : sigma m hm r₁ a = sigma m hm r₂ a) : r₁ = r₂ := by
  ext
  have hval := congrArg Fin.val h
  let q := 2 * m - 1
  have hq : 0 < q := by omega
  by_cases haq : a.val = q
  · simp only [sigma, q, if_pos haq] at hval; exact hval
  · by_cases har1 : a.val = r₁.val
    · by_cases har2 : a.val = r₂.val
      · omega
      · simp only [sigma, q, if_neg haq, if_pos har1, if_neg har2] at hval
        have := Nat.mod_lt (2 * r₂.val + (2 * m - 1) - a.val) (by omega : 0 < 2 * m - 1); omega
    · by_cases har2 : a.val = r₂.val
      · simp only [sigma, q, if_neg haq, if_neg har1, if_pos har2] at hval
        have := Nat.mod_lt (2 * r₁.val + (2 * m - 1) - a.val) (by omega : 0 < 2 * m - 1); omega
      · simp only [sigma, q, if_neg haq, if_neg har1, if_neg har2] at hval
        have hd1 := nat_mod_sub_dvd (2 * r₁.val + q - a.val) q
        have hd2 := nat_mod_sub_dvd (2 * r₂.val + q - a.val) q
        have hsub1 : ((2 * r₁.val + q - a.val : ℕ) : ℤ) = 2 * (r₁.val : ℤ) + (q : ℤ) - (a.val : ℤ) := by omega
        have hsub2 : ((2 * r₂.val + q - a.val : ℕ) : ℤ) = 2 * (r₂.val : ℤ) + (q : ℤ) - (a.val : ℤ) := by omega
        obtain ⟨k₁, hk₁⟩ := hd1
        obtain ⟨k₂, hk₂⟩ := hd2
        have h2 : (q : ℤ) ∣ (2 * ((r₁.val : ℤ) - (r₂.val : ℤ))) := ⟨k₁ - k₂, by
          have hv : (((2 * r₁.val + q - a.val) % q : ℕ) : ℤ) = (((2 * r₂.val + q - a.val) % q : ℕ) : ℤ) := by
            exact_mod_cast hval
          nlinarith⟩
        exact nat_eq_of_dvd_two_mul_sub hm r₁.isLt r₂.isLt h2

private lemma sigma_exists_round {m : ℕ} (hm : 0 < m)
    {a b : Fin (2 * m)} (hab : a ≠ b) :
    ∃ r : Fin (2 * m - 1), sigma m hm r a = b := by
  let q := 2 * m - 1
  have hq : 0 < q := by omega
  by_cases haq : a.val = q
  · have hbq : b.val < q := by
      have : b.val ≠ q := fun h => hab (Fin.ext (by omega)); omega
    refine ⟨⟨b.val, hbq⟩, ?_⟩
    ext; simp only [sigma, q, if_pos haq]
  · by_cases hbq : b.val = q
    · have haq' : a.val < q := by omega
      refine ⟨⟨a.val, haq'⟩, ?_⟩
      ext; simp only [sigma, q, if_neg haq, ite_true]; exact hbq.symm
    · have haq' : a.val < q := by omega
      have hbq' : b.val < q := by omega
      let rv := (m * (a.val + b.val)) % q
      have hrv : rv < q := Nat.mod_lt _ hq
      have hdrv := nat_mod_sub_dvd (m * (a.val + b.val)) q
      have h2m : (2 : ℤ) * (m : ℤ) = (q : ℤ) + 1 := by omega
      have h2r_dvd : (q : ℤ) ∣ (2 * (rv : ℤ) - ((a.val : ℤ) + (b.val : ℤ))) := by
        obtain ⟨k, hk⟩ := hdrv
        refine ⟨(a.val : ℤ) + (b.val : ℤ) - 2 * k, ?_⟩
        have hmcast : ((m * (a.val + b.val) : ℕ) : ℤ) = (m : ℤ) * ((a.val : ℤ) + (b.val : ℤ)) := by push_cast; ring
        nlinarith
      have har : a.val ≠ rv := by
        intro heq
        obtain ⟨k, hk⟩ := h2r_dvd
        have hd : (q : ℤ) ∣ ((a.val : ℤ) - (b.val : ℤ)) := ⟨k, by
          have : (rv : ℤ) = (a.val : ℤ) := by exact_mod_cast heq.symm
          linarith⟩
        exact hab (Fin.ext (nat_eq_of_dvd_sub haq' hbq' hd))
      refine ⟨⟨rv, hrv⟩, ?_⟩
      ext
      simp only [sigma, q, if_neg haq, if_neg har]
      have hd2 := nat_mod_sub_dvd (2 * rv + q - a.val) q
      have hsub2 : ((2 * rv + q - a.val : ℕ) : ℤ) = 2 * (rv : ℤ) + (q : ℤ) - (a.val : ℤ) := by omega
      obtain ⟨k₁, hk₁⟩ := h2r_dvd
      obtain ⟨k₂, hk₂⟩ := hd2
      exact nat_eq_of_dvd_sub (Nat.mod_lt _ hq) hbq' ⟨k₁ + 1 - k₂, by nlinarith⟩

/-- Edge index `edgeIdx m hm r a : Fin m`, constant on `{a, σ r a}` and 2-to-1 onto `Fin m`. -/
private def edgeIdx (m : ℕ) (hm : 0 < m) (r : Fin (2 * m - 1)) (a : Fin (2 * m)) : Fin m :=
  if a.val = 2 * m - 1 then ⟨0, hm⟩
  else
    ⟨min ((a.val + (2 * m - 1) - r.val) % (2 * m - 1))
      ((2 * m - 1) - (a.val + (2 * m - 1) - r.val) % (2 * m - 1)), by
      have hq : 0 < 2 * m - 1 := by omega
      have hd : (a.val + (2 * m - 1) - r.val) % (2 * m - 1) < 2 * m - 1 := Nat.mod_lt _ hq
      omega⟩

private lemma edgeIdx_sigma {m : ℕ} (hm : 0 < m) (r : Fin (2 * m - 1)) (a : Fin (2 * m)) :
    edgeIdx m hm r (sigma m hm r a) = edgeIdx m hm r a := by
  ext
  let q := 2 * m - 1
  have hq : 0 < q := by omega
  by_cases haq : a.val = q
  · have h1 : sigma m hm r a = ⟨r.val, by omega⟩ := by dsimp [sigma]; rw [if_pos haq]
    rw [h1]
    simp only [edgeIdx, q, if_pos haq, if_neg (by omega : r.val ≠ q)]
    have h0 : (r.val + q - r.val) % q = 0 := by
      rw [show r.val + q - r.val = q by omega, Nat.mod_self]
    change min ((r.val + q - r.val) % q) (q - (r.val + q - r.val) % q) = 0
    rw [h0]; omega
  · by_cases har : a.val = r.val
    · have h1 : sigma m hm r a = ⟨q, by omega⟩ := by dsimp [sigma]; rw [if_neg haq, if_pos har]
      rw [h1]
      simp only [edgeIdx, q, ite_true, if_neg haq]
      have h0 : (a.val + q - r.val) % q = 0 := by
        rw [show a.val + q - r.val = q by omega, Nat.mod_self]
      change 0 = min ((a.val + q - r.val) % q) (q - (a.val + q - r.val) % q)
      rw [h0]; omega
    · let b := (2 * r.val + q - a.val) % q
      have hb_lt : b < q := Nat.mod_lt _ hq
      have h1 : sigma m hm r a = ⟨b, by omega⟩ := by dsimp [sigma]; rw [if_neg haq, if_neg har]
      rw [h1]
      simp only [edgeIdx, q, if_neg (by omega : b ≠ q), if_neg haq]
      let d := (a.val + q - r.val) % q
      let d' := (b + q - r.val) % q
      have hd_lt : d < q := Nat.mod_lt _ hq
      have hd'_lt : d' < q := Nat.mod_lt _ hq
      have hda := nat_mod_sub_dvd (a.val + q - r.val) q
      have hdb := nat_mod_sub_dvd (2 * r.val + q - a.val) q
      have hdd' := nat_mod_sub_dvd (b + q - r.val) q
      have hs1 : ((a.val + q - r.val : ℕ) : ℤ) = (a.val : ℤ) + (q : ℤ) - (r.val : ℤ) := by omega
      have hs2 : ((2 * r.val + q - a.val : ℕ) : ℤ) = 2 * (r.val : ℤ) + (q : ℤ) - (a.val : ℤ) := by omega
      have hs3 : ((b + q - r.val : ℕ) : ℤ) = (b : ℤ) + (q : ℤ) - (r.val : ℤ) := by omega
      have hd_pos : 0 < d := by
        by_contra h0
        have hd0 : d = 0 := by omega
        obtain ⟨k, hk⟩ := hda
        have hdv : (q : ℤ) ∣ ((a.val : ℤ) - (r.val : ℤ)) := ⟨k - 1, by
          have : (d : ℤ) = 0 := by exact_mod_cast hd0
          nlinarith⟩
        exact har (nat_eq_of_dvd_sub (by omega) r.isLt hdv)
      have heq_d' : d' = q - d := by
        obtain ⟨k₁, hk₁⟩ := hda
        obtain ⟨k₂, hk₂⟩ := hdb
        obtain ⟨k₃, hk₃⟩ := hdd'
        have hdv : (q : ℤ) ∣ ((d' : ℤ) - ((q - d : ℕ) : ℤ)) := ⟨2 - k₁ - k₂ - k₃, by
          have : ((q - d : ℕ) : ℤ) = (q : ℤ) - (d : ℤ) := by omega
          nlinarith⟩
        exact nat_eq_of_dvd_sub hd'_lt (by omega) hdv
      change min d' (q - d') = min d (q - d)
      rw [heq_d']
      omega

private lemma edgeIdx_eq_iff {m : ℕ} (hm : 0 < m) (r : Fin (2 * m - 1)) (a c : Fin (2 * m)) :
    edgeIdx m hm r c = edgeIdx m hm r a ↔ c = a ∨ c = sigma m hm r a := by
  constructor
  · intro heq
    have hval := congrArg Fin.val heq
    let q := 2 * m - 1
    have hq : 0 < q := by omega
    have hzero_eq_r : ∀ x : Fin (2 * m), x.val ≠ q → (x.val + q - r.val) % q = 0 → x.val = r.val := by
      intro x hxq hx0
      obtain ⟨k, hk⟩ := nat_mod_sub_dvd (x.val + q - r.val) q
      have hs : ((x.val + q - r.val : ℕ) : ℤ) = (x.val : ℤ) + (q : ℤ) - (r.val : ℤ) := by omega
      have h0z : (((x.val + q - r.val) % q : ℕ) : ℤ) = 0 := by exact_mod_cast hx0
      exact nat_eq_of_dvd_sub (by omega) r.isLt ⟨k - 1, by nlinarith⟩
    by_cases haq : a.val = q
    · by_cases hcq : c.val = q
      · left; exact Fin.ext (by omega)
      · simp only [edgeIdx, q, if_pos haq, if_neg hcq] at hval
        change min ((c.val + q - r.val) % q) (q - (c.val + q - r.val) % q) = 0 at hval
        have hd_lt : (c.val + q - r.val) % q < q := Nat.mod_lt _ hq
        have hcr := hzero_eq_r c hcq (by omega)
        right; ext; simp only [sigma, q, if_pos haq]; exact hcr
    · by_cases har : a.val = r.val
      · by_cases hcq : c.val = q
        · right; ext; simp only [sigma, q, if_neg haq, if_pos har]; exact hcq
        · simp only [edgeIdx, q, if_neg haq, if_neg hcq] at hval
          have ha0 : (a.val + q - r.val) % q = 0 := by
            rw [show a.val + q - r.val = q by omega, Nat.mod_self]
          change min ((c.val + q - r.val) % q) (q - (c.val + q - r.val) % q) =
            min ((a.val + q - r.val) % q) (q - (a.val + q - r.val) % q) at hval
          rw [ha0] at hval
          have hd_lt : (c.val + q - r.val) % q < q := Nat.mod_lt _ hq
          have hcr := hzero_eq_r c hcq (by omega)
          left; exact Fin.ext (by omega)
      · let da := (a.val + q - r.val) % q
        have hda_lt : da < q := Nat.mod_lt _ hq
        have hda_pos : 0 < da := by
          by_contra h0
          exact har (hzero_eq_r a haq (by omega))
        have hcq : c.val ≠ q := by
          intro hcq'
          simp only [edgeIdx, q, if_pos hcq', if_neg haq] at hval
          change 0 = min da (q - da) at hval
          omega
        simp only [edgeIdx, q, if_neg hcq, if_neg haq] at hval
        let dc := (c.val + q - r.val) % q
        have hdc_lt : dc < q := Nat.mod_lt _ hq
        change min dc (q - dc) = min da (q - da) at hval
        have hcases : dc = da ∨ dc = q - da := by omega
        obtain ⟨ka, hka⟩ := nat_mod_sub_dvd (a.val + q - r.val) q
        obtain ⟨kc, hkc⟩ := nat_mod_sub_dvd (c.val + q - r.val) q
        have hsa : ((a.val + q - r.val : ℕ) : ℤ) = (a.val : ℤ) + (q : ℤ) - (r.val : ℤ) := by omega
        have hsc : ((c.val + q - r.val : ℕ) : ℤ) = (c.val : ℤ) + (q : ℤ) - (r.val : ℤ) := by omega
        rcases hcases with h1 | h2
        · left; ext
          have h1z : (dc : ℤ) = (da : ℤ) := by exact_mod_cast h1
          dsimp [dc, da] at h1z
          have hc_lt : c.val < q := by omega
          have ha_lt : a.val < q := by omega
          exact nat_eq_of_dvd_sub hc_lt ha_lt ⟨kc - ka, by nlinarith⟩
        · right; ext
          simp only [sigma, q, if_neg haq, if_neg har]
          obtain ⟨ks, hks⟩ := nat_mod_sub_dvd (2 * r.val + q - a.val) q
          have hss : ((2 * r.val + q - a.val : ℕ) : ℤ) = 2 * (r.val : ℤ) + (q : ℤ) - (a.val : ℤ) := by omega
          have h2z : (((c.val + q - r.val) % q : ℕ) : ℤ) =
              (q : ℤ) - (((a.val + q - r.val) % q : ℕ) : ℤ) := by
            have : (c.val + q - r.val) % q + (a.val + q - r.val) % q = q := by
              change dc + da = q; omega
            omega
          have hc_lt : c.val < q := by omega
          refine nat_eq_of_dvd_sub hc_lt (Nat.mod_lt _ hq) ⟨kc + ka + ks - 2, ?_⟩
          change (c.val : ℤ) - (((2 * r.val + q - a.val) % q : ℕ) : ℤ) = (q : ℤ) * (kc + ka + ks - 2)
          calc (c.val : ℤ) - (((2 * r.val + q - a.val) % q : ℕ) : ℤ)
              = (((c.val + q - r.val : ℕ) : ℤ) - (((c.val + q - r.val) % q : ℕ) : ℤ)) +
                (((a.val + q - r.val : ℕ) : ℤ) - (((a.val + q - r.val) % q : ℕ) : ℤ)) +
                (((2 * r.val + q - a.val : ℕ) : ℤ) - (((2 * r.val + q - a.val) % q : ℕ) : ℤ)) -
                2 * (q : ℤ) := by rw [hsa, hsc, hss, h2z]; ring
            _ = (q : ℤ) * kc + (q : ℤ) * ka + (q : ℤ) * ks - 2 * (q : ℤ) := by rw [hkc, hka, hks]
            _ = (q : ℤ) * (kc + ka + ks - 2) := by ring
  · rintro (rfl | rfl)
    · rfl
    · exact edgeIdx_sigma hm r a

/-- Summing any function of `edgeIdx m hm r a` over `a : Fin (2 * m)` doubles the sum over `Fin m`. -/
private lemma sum_edgeIdx {m : ℕ} (hm : 0 < m) (r : Fin (2 * m - 1)) (F : Fin m → ℂ) :
    (∑ a : Fin (2 * m), F (edgeIdx m hm r a)) = 2 * ∑ k : Fin m, F k := by
  let q := 2 * m - 1
  have hq : 0 < q := by omega
  -- Explicit bijection Fin 2 × Fin m ≃ Fin (2 * m) sending (0, k) and (1, k) to the two preimages of k
  let f : Fin 2 × Fin m → Fin (2 * m) := fun ⟨b, k⟩ =>
    if k.val = 0 then
      if b.val = 0 then ⟨q, by omega⟩ else ⟨r.val, by omega⟩
    else
      if b.val = 0 then ⟨(r.val + k.val) % q, lt_trans (Nat.mod_lt _ hq) (by omega)⟩
      else ⟨(r.val + q - k.val) % q, lt_trans (Nat.mod_lt _ hq) (by omega)⟩
  have hf_idx : ∀ p : Fin 2 × Fin m, edgeIdx m hm r (f p) = p.2 := by
    rintro ⟨b, k⟩
    ext
    by_cases hk0 : k.val = 0
    · by_cases hb0 : b.val = 0
      · dsimp [f]; rw [if_pos hk0, if_pos hb0]; dsimp [edgeIdx]; rw [if_pos rfl]; exact hk0.symm
      · dsimp [f]; rw [if_pos hk0, if_neg hb0]; dsimp [edgeIdx]; rw [if_neg (by omega)]
        simp [hk0]
    · by_cases hb0 : b.val = 0
      · dsimp [f]; rw [if_neg hk0, if_pos hb0]; dsimp [edgeIdx]
        rw [if_neg (ne_of_lt (Nat.mod_lt _ hq))]
        have hd : ((r.val + k.val) % q + q - r.val) % q = k.val := by
          have e1 : (r.val + k.val) % q + q - r.val = (r.val + k.val) % q + (q - r.val) := by omega
          rw [e1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have e2 : r.val + k.val + (q - r.val) = q + k.val := by omega
          rw [e2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : k.val < q)]
        change min (((r.val + k.val) % q + q - r.val) % q) (q - ((r.val + k.val) % q + q - r.val) % q) = k.val
        rw [hd]
        omega
      · dsimp [f]; rw [if_neg hk0, if_neg hb0]; dsimp [edgeIdx]
        rw [if_neg (ne_of_lt (Nat.mod_lt _ hq))]
        have hd : ((r.val + q - k.val) % q + q - r.val) % q = q - k.val := by
          have e1 : (r.val + q - k.val) % q + q - r.val = (r.val + q - k.val) % q + (q - r.val) := by omega
          rw [e1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have e2 : r.val + q - k.val + (q - r.val) = q + (q - k.val) := by omega
          rw [e2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : q - k.val < q)]
        change min (((r.val + q - k.val) % q + q - r.val) % q) (q - ((r.val + q - k.val) % q + q - r.val) % q) = k.val
        rw [hd]
        omega
  have hf_inj : Function.Injective f := by
    rintro ⟨b₁, k₁⟩ ⟨b₂, k₂⟩ h
    have hk : k₁ = k₂ := by
      have h1 := congrArg (edgeIdx m hm r) h
      rw [hf_idx (b₁, k₁), hf_idx (b₂, k₂)] at h1
      exact h1
    subst hk
    suffices hb : b₁ = b₂ by rw [hb]
    by_contra hne
    have hval := congrArg Fin.val h
    by_cases hk0 : k₁.val = 0
    · simp only [f, if_pos hk0] at hval
      by_cases hb1 : b₁.val = 0
      · have hb2 : b₂.val ≠ 0 := fun h0 => hne (Fin.ext (by omega))
        simp only [if_pos hb1, if_neg hb2] at hval; omega
      · have hb2 : b₂.val = 0 := by omega
        simp only [if_neg hb1, if_pos hb2] at hval; omega
    · simp only [f, if_neg hk0] at hval
      have hsame : (r.val + k₁.val) % q = (r.val + q - k₁.val) % q := by
        by_cases hb1 : b₁.val = 0
        · have hb2 : b₂.val ≠ 0 := fun h0 => hne (Fin.ext (by omega))
          simp only [if_pos hb1, if_neg hb2] at hval; exact hval
        · have hb2 : b₂.val = 0 := by omega
          simp only [if_neg hb1, if_pos hb2] at hval; exact hval.symm
      have h1 : (r.val + k₁.val + (q - r.val)) % q = (r.val + q - k₁.val + (q - r.val)) % q := by
        rw [Nat.add_mod (r.val + k₁.val), hsame, ← Nat.add_mod]
      have e1 : r.val + k₁.val + (q - r.val) = q + k₁.val := by omega
      have e2 : r.val + q - k₁.val + (q - r.val) = q + (q - k₁.val) := by omega
      rw [e1, e2, Nat.add_mod_left, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega : k₁.val < q), Nat.mod_eq_of_lt (by omega : q - k₁.val < q)] at h1
      omega
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp [Fintype.card_prod]⟩
  trans (∑ p : Fin 2 × Fin m, F p.2)
  · exact (Fintype.sum_bijective f hf_bij (fun p : Fin 2 × Fin m => F p.2)
      (fun a => F (edgeIdx m hm r a)) (fun p => by rw [hf_idx p])).symm
  · rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    ring

end OMA.Proof_mo_316985_R1_H1

theorem OMA.solution : OMA.R_mo_316985_R1.H1 := by
  classical
  open OMA.S_mo_316985 OMA.Proof_mo_316985_R1_H1 Matrix in
  intro n hn hneven
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = 2 * m := ⟨n / 2, by omega⟩
  have hm : 0 < m := by omega
  set q : ℕ := 2 * m - 1
  have hq : 0 < q := by omega
  let I := Fin (2 * m) ⊕ (Fin q × Fin m)
  have hcard : Fintype.card (Fin ((2 * m + 1).choose 2)) = Fintype.card I := by
    simp only [I, Fintype.card_fin, Fintype.card_sum, Fintype.card_prod]
    rw [Nat.choose_two_right]
    have hmul : (2 * m + 1) * (2 * m) / 2 = (2 * m + 1) * m := by
      have : (2 * m + 1) * (2 * m) = 2 * ((2 * m + 1) * m) := by ring
      rw [this, Nat.mul_div_cancel_left _ (by omega)]
    rw [show 2 * m + 1 - 1 = 2 * m by omega, hmul]
    have hq_eq : q + 1 = 2 * m := by omega
    nlinarith
  let e : Fin ((2 * m + 1).choose 2) ≃ I := Fintype.equivOfCardEq hcard
  let D : Fin (2 * m) → SquareMatrix (2 * m) := fun t =>
    Matrix.of fun a b => if a = b then zeta (2 * m) ^ (t.val * a.val) else 0
  let M : Fin q → Fin m → SquareMatrix (2 * m) := fun r s =>
    Matrix.of fun a b =>
      if b = sigma m hm r a then zeta m ^ (s.val * (edgeIdx m hm r a).val) else 0
  let V : I → SquareMatrix (2 * m) := fun
    | Sum.inl t => D t
    | Sum.inr ⟨r, s⟩ => M r s
  have hV_symm : ∀ i : I, (V i).IsSymm := by
    intro i
    cases i with
    | inl t =>
      ext a b
      simp only [V, D, Matrix.transpose_apply, Matrix.of_apply]
      by_cases hab : a = b
      · subst hab; simp
      · rw [if_neg hab, if_neg (Ne.symm hab)]
    | inr rs =>
      rcases rs with ⟨r, s⟩
      ext a b
      simp only [V, M, Matrix.transpose_apply, Matrix.of_apply]
      have hiff : a = sigma m hm r b ↔ b = sigma m hm r a := by
        constructor
        · intro h; rw [h, sigma_invol]
        · intro h; rw [h, sigma_invol]
      by_cases h : b = sigma m hm r a
      · rw [if_pos (hiff.mpr h), if_pos h, h, edgeIdx_sigma]
      · rw [if_neg (mt hiff.mp h), if_neg h]
  have hV_mul_ct_self : ∀ i : I, V i * (V i).conjTranspose = 1 := by
    intro i
    cases i with
    | inl t =>
      ext a c
      simp only [V, D, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.one_apply]
      rw [Finset.sum_eq_single a]
      · by_cases hac : a = c
        · subst hac; rw [if_pos rfl, if_pos rfl, zeta_pow_mul_star_self]
        · rw [if_pos rfl, if_neg (Ne.symm hac), if_neg hac, star_zero, mul_zero]
      · intro b _ hba; rw [if_neg (Ne.symm hba), zero_mul]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    | inr rs =>
      rcases rs with ⟨r, s⟩
      ext a c
      simp only [V, M, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.one_apply]
      rw [Finset.sum_eq_single (sigma m hm r a)]
      · by_cases hac : a = c
        · subst hac; rw [if_pos rfl, if_pos rfl, zeta_pow_mul_star_self]
        · have hne : sigma m hm r a ≠ sigma m hm r c := fun h =>
            hac (by rw [← sigma_invol hm r a, ← sigma_invol hm r c, h])
          rw [if_pos rfl, if_neg hne, if_neg hac, star_zero, mul_zero]
      · intro b _ hba; rw [if_neg hba, zero_mul]
      · intro ha; exact absurd (Finset.mem_univ _) ha
  have hV_unitary : ∀ i : I, V i ∈ Matrix.unitaryGroup (Fin (2 * m)) ℂ :=
    fun i => Matrix.mem_unitaryGroup_iff.mpr (hV_mul_ct_self i)
  have hV_ortho : ∀ i j : I, i ≠ j → Matrix.trace (V i * (V j).conjTranspose) = 0 := by
    intro i j hij
    cases i with
    | inl t₁ =>
      cases j with
      | inl t₂ =>
        have ht : t₁ ≠ t₂ := fun h => hij (congrArg Sum.inl h)
        simp only [V, D, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.of_apply]
        have hdiag : ∀ a : Fin (2 * m),
            (∑ b : Fin (2 * m),
              (if a = b then zeta (2 * m) ^ (t₁.val * a.val) else 0) *
              star (if a = b then zeta (2 * m) ^ (t₂.val * a.val) else 0)) =
            zeta (2 * m) ^ (a.val * t₁.val) * star (zeta (2 * m) ^ (a.val * t₂.val)) := by
          intro a
          rw [Finset.sum_eq_single a]
          · simp [mul_comm]
          · intro b _ hba; rw [if_neg (Ne.symm hba), zero_mul]
          · intro ha; exact absurd (Finset.mem_univ a) ha
        simp_rw [hdiag]
        rw [dft_sum (by omega : 0 < 2 * m) t₁ t₂, if_neg ht]
      | inr rs =>
        rcases rs with ⟨r, s⟩
        simp only [V, D, M, Matrix.trace, Matrix.diag, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Matrix.of_apply]
        apply Finset.sum_eq_zero
        intro a _
        rw [Finset.sum_eq_single a]
        · rw [if_pos rfl, if_neg (sigma_ne_self hm r a).symm, star_zero, mul_zero]
        · intro b _ hba; rw [if_neg (Ne.symm hba), zero_mul]
        · intro ha; exact absurd (Finset.mem_univ a) ha
    | inr rs₁ =>
      rcases rs₁ with ⟨r₁, s₁⟩
      cases j with
      | inl t₂ =>
        simp only [V, D, M, Matrix.trace, Matrix.diag, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Matrix.of_apply]
        apply Finset.sum_eq_zero
        intro a _
        rw [Finset.sum_eq_single a]
        · rw [if_neg (sigma_ne_self hm r₁ a).symm, zero_mul]
        · intro b _ hba; rw [if_neg (Ne.symm hba), star_zero, mul_zero]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      | inr rs₂ =>
        rcases rs₂ with ⟨r₂, s₂⟩
        by_cases hr : r₁ = r₂
        · subst hr
          have hs : s₁ ≠ s₂ := fun h => hij (by rw [h])
          simp only [V, M, Matrix.trace, Matrix.diag, Matrix.mul_apply,
            Matrix.conjTranspose_apply, Matrix.of_apply]
          have hdiag : ∀ a : Fin (2 * m),
              (∑ b : Fin (2 * m),
                (if b = sigma m hm r₁ a then zeta m ^ (s₁.val * (edgeIdx m hm r₁ a).val) else 0) *
                star (if b = sigma m hm r₁ a then zeta m ^ (s₂.val * (edgeIdx m hm r₁ a).val) else 0)) =
              zeta m ^ ((edgeIdx m hm r₁ a).val * s₁.val) *
                star (zeta m ^ ((edgeIdx m hm r₁ a).val * s₂.val)) := by
            intro a
            rw [Finset.sum_eq_single (sigma m hm r₁ a)]
            · simp [mul_comm]
            · intro b _ hba; rw [if_neg hba, zero_mul]
            · intro ha; exact absurd (Finset.mem_univ _) ha
          simp_rw [hdiag]
          rw [sum_edgeIdx hm r₁ (fun k => zeta m ^ (k.val * s₁.val) * star (zeta m ^ (k.val * s₂.val)))]
          rw [dft_sum hm s₁ s₂, if_neg hs, mul_zero]
        · simp only [V, M, Matrix.trace, Matrix.diag, Matrix.mul_apply,
            Matrix.conjTranspose_apply, Matrix.of_apply]
          apply Finset.sum_eq_zero
          intro a _
          rw [Finset.sum_eq_single (sigma m hm r₁ a)]
          · have hne : sigma m hm r₁ a ≠ sigma m hm r₂ a := fun h => hr (sigma_unique_round hm h)
            rw [if_pos rfl, if_neg hne, star_zero, mul_zero]
          · intro b _ hba; rw [if_neg hba, zero_mul]
          · intro ha; exact absurd (Finset.mem_univ _) ha
  have hV_linind : LinearIndependent ℂ V := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have htr : Matrix.trace ((∑ i : I, c i • V i) * (V j).conjTranspose) = 0 := by
      rw [hc, Matrix.zero_mul, Matrix.trace_zero]
    rw [Finset.sum_mul, Matrix.trace_sum] at htr
    have hsingle : (∑ i : I, Matrix.trace ((c i • V i) * (V j).conjTranspose)) =
        c j * (2 * m : ℂ) := by
      rw [Finset.sum_eq_single j]
      · rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, hV_mul_ct_self j, Matrix.trace_one,
            Fintype.card_fin]
        push_cast; rfl
      · intro i _ hij
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, hV_ortho i j hij, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hsingle] at htr
    have h2m : (2 * m : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hm.ne')
    exact (mul_eq_zero.mp htr).resolve_right h2m
  have hV_span : ∀ A : SquareMatrix (2 * m), A.IsSymm ↔ A ∈ Submodule.span ℂ (Set.range V) := by
    intro A
    constructor
    · intro hAsymm
      -- Elementary symmetric matrices E_diag a and E_pair a b (a ≠ b) lie in span(range V)
      have hdiag_mem : ∀ a : Fin (2 * m),
          (Matrix.of fun x y : Fin (2 * m) => if x = a ∧ y = a then (1 : ℂ) else 0) ∈
            Submodule.span ℂ (Set.range V) := by
        intro a
        have hcomb :
            ((2 * m : ℂ)⁻¹ • ∑ t : Fin (2 * m), star (zeta (2 * m) ^ (t.val * a.val)) • D t) =
              Matrix.of fun x y : Fin (2 * m) => if x = a ∧ y = a then (1 : ℂ) else 0 := by
          ext x y
          simp only [D, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
          by_cases hxy : x = y
          · subst hxy
            simp only [ite_true]
            have hsum : (∑ t : Fin (2 * m), star (zeta (2 * m) ^ (t.val * a.val)) *
                zeta (2 * m) ^ (t.val * x.val)) = if x = a then (2 * m : ℂ) else 0 := by
              have := dft_sum (by omega : 0 < 2 * m) x a
              convert this using 1
              · refine Finset.sum_congr rfl fun t _ => mul_comm _ _
              · push_cast; rfl
            rw [hsum]
            by_cases hxa : x = a
            · subst hxa
              have h2m : (2 * m : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hm.ne')
              rw [if_pos rfl, if_pos ⟨rfl, rfl⟩, inv_mul_cancel₀ h2m]
            · simp [hxa]
          · simp [hxy]
            intro hxa hya
            exact hxy (hxa.trans hya.symm)
        rw [← hcomb]
        refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun t _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl t, rfl⟩))
      have hpair_mem : ∀ a b : Fin (2 * m), a ≠ b →
          (Matrix.of fun x y : Fin (2 * m) =>
              if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then (1 : ℂ) else 0) ∈
            Submodule.span ℂ (Set.range V) := by
        intro a b hab
        obtain ⟨r, hr⟩ := sigma_exists_round hm hab
        set k := edgeIdx m hm r a
        have hcomb :
            ((m : ℂ)⁻¹ • ∑ s : Fin m, star (zeta m ^ (s.val * k.val)) • M r s) =
              Matrix.of fun x y : Fin (2 * m) =>
                if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then (1 : ℂ) else 0 := by
          ext x y
          simp only [M, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
          by_cases hy : y = sigma m hm r x
          · simp only [if_pos hy]
            have hsum : (∑ s : Fin m, star (zeta m ^ (s.val * k.val)) *
                zeta m ^ (s.val * (edgeIdx m hm r x).val)) =
                if edgeIdx m hm r x = k then (m : ℂ) else 0 := by
              have := dft_sum hm (edgeIdx m hm r x) k
              convert this using 1
              refine Finset.sum_congr rfl fun s _ => mul_comm _ _
            rw [hsum]
            have hcond : edgeIdx m hm r x = k ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
              rw [edgeIdx_eq_iff hm r a x, hr]
              constructor
              · rintro (rfl | rfl)
                · exact Or.inl ⟨rfl, hy.trans hr⟩
                · exact Or.inr ⟨rfl, by rw [hy, ← hr, sigma_invol]⟩
              · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
                · exact Or.inl rfl
                · exact Or.inr rfl
            by_cases hc : edgeIdx m hm r x = k
            · rw [if_pos hc, if_pos (hcond.mp hc)]
              have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
              exact inv_mul_cancel₀ hm0
            · rw [if_neg hc, if_neg (mt hcond.mpr hc), mul_zero]
          · simp only [if_neg hy, mul_zero, Finset.sum_const_zero]
            have hnot : ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) := by
              rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · exact hy hr.symm
              · exact hy (by rw [← hr, sigma_invol])
            rw [if_neg hnot]
        rw [← hcomb]
        refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun s _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr ⟨r, s⟩, rfl⟩))
      let S : Fin (2 * m) → Fin (2 * m) → SquareMatrix (2 * m) := fun a b =>
        if a = b then
          (2 : ℂ) • Matrix.of (fun x y : Fin (2 * m) => if x = a ∧ y = a then (1 : ℂ) else 0)
        else
          Matrix.of (fun x y : Fin (2 * m) =>
            if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then (1 : ℂ) else 0)
      have hS_mem : ∀ a b : Fin (2 * m), S a b ∈ Submodule.span ℂ (Set.range V) := by
        intro a b
        dsimp [S]
        by_cases hab : a = b
        · rw [if_pos hab]; exact Submodule.smul_mem _ _ (hdiag_mem a)
        · rw [if_neg hab]; exact hpair_mem a b hab
      have hA_eq : A = (2 : ℂ)⁻¹ • ∑ a : Fin (2 * m), ∑ b : Fin (2 * m), A a b • S a b := by
        ext x y
        simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
        by_cases hxy : x = y
        · subst hxy
          have hsum : (∑ a : Fin (2 * m), ∑ b : Fin (2 * m), A a b * S a b x x) = 2 * A x x := by
            rw [Finset.sum_eq_single x]
            · rw [Finset.sum_eq_single x]
              · dsimp [S]; simp [mul_comm]
              · intro b _ hbx; dsimp [S]; rw [if_neg (Ne.symm hbx)]; simp [hbx.symm]
              · intro hx; exact absurd (Finset.mem_univ x) hx
            · intro a _ hax
              apply Finset.sum_eq_zero
              intro b _
              dsimp [S]
              by_cases hab : a = b
              · rw [if_pos hab]; simp [hax.symm]
              · rw [if_neg hab]; simp [hax.symm]
            · intro hx; exact absurd (Finset.mem_univ x) hx
          rw [hsum]; ring
        · have hsum : (∑ a : Fin (2 * m), ∑ b : Fin (2 * m), A a b * S a b x y) =
              A x y + A y x := by
            rw [← Fintype.sum_prod_type']
            have hpair : ∀ p : Fin (2 * m) × Fin (2 * m),
                p ≠ (x, y) → p ≠ (y, x) → A p.1 p.2 * S p.1 p.2 x y = 0 := by
              rintro ⟨a, b⟩ h1 h2
              dsimp [S]
              by_cases hab : a = b
              · rw [if_pos hab]
                have : ¬ (x = a ∧ y = a) := fun ⟨hx, hy⟩ => hxy (hx.trans hy.symm)
                simp [this]
              · rw [if_neg hab]
                have : ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) := by
                  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                  · exact h1 rfl
                  · exact h2 rfl
                simp [this]
            rw [Finset.sum_eq_add (x, y) (y, x)]
            · dsimp [S]
              rw [if_neg hxy, if_neg (Ne.symm hxy)]
              simp
            · intro heq; exact hxy (congrArg Prod.fst heq)
            · rintro p _ ⟨hp1, hp2⟩; exact hpair p hp1 hp2
            · intro h; exact absurd (Finset.mem_univ _) h
            · intro h; exact absurd (Finset.mem_univ _) h
          have hsym : A y x = A x y := by
            have := congrFun (congrFun hAsymm x) y
            simpa [Matrix.transpose_apply] using this
          rw [hsum, hsym]; ring
      rw [hA_eq]
      exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ =>
        Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (hS_mem a b))
    · intro hAmem
      let symSub : Submodule ℂ (SquareMatrix (2 * m)) :=
        { carrier := {B | B.IsSymm}
          add_mem' := fun {B C} hB hC => by
            change (B + C)ᵀ = B + C
            rw [Matrix.transpose_add, hB, hC]
          zero_mem' := by change (0 : SquareMatrix (2 * m))ᵀ = 0; simp
          smul_mem' := fun c {B} hB => by
            change (c • B)ᵀ = c • B
            rw [Matrix.transpose_smul, hB] }
      have hle : Submodule.span ℂ (Set.range V) ≤ symSub := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact hV_symm i
      exact hle hAmem
  refine ⟨V ∘ e, fun i => hV_unitary (e i), hV_linind.comp e e.injective, ?_, ?_⟩
  · intro A
    have hrange : Set.range (V ∘ e) = Set.range V := by
      rw [Set.range_comp, e.surjective.range_eq, Set.image_univ]
    rw [hrange]
    exact hV_span A
  · intro i j hij
    exact hV_ortho (e i) (e j) (fun h => hij (e.injective h))
