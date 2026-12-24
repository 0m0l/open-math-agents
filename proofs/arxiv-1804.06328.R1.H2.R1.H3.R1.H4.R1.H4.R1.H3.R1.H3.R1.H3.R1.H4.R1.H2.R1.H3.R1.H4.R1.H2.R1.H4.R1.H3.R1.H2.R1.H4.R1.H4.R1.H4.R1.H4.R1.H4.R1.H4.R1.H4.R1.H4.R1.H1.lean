import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
# A sharp bound for an absent prime factor

Given a prime power dividing the second size but coprime to the first,
project differences modulo the prime and use strict Cauchy-Schwarz.
After the Fourier gain, only the totient ratio of the first size
is needed. The initial divisor gain is included for independence.
-/

/-!
# General divisor mask Fourier gain

For any cyclic formally dual pair `(S, T)` in `ZMod N` and any `x : ZMod N` with
`d = x.val.gcd N`: if `nu S y = 0` for every `y : ZMod N` whose `y.val.gcd N` is a
proper divisor of `d`, then `S.card * d ^ 2 ∣ T.card ^ 2 * nu S x`.

Proof: for each prime `q ∣ d` with `s = d.factorization q` and `e = N.factorization q`,
write `N = m * q^e` (`¬ q ∣ m`). Shifting `x` by `m * j` (`¬ q^s ∣ j.val`) produces `w`
whose `gcd` with `N` is a proper divisor of `d`, so `nu S w = 0`. Thus the projection of
the `chi_x`-weighted indicator of `T` to `ZMod (q^e)` has Fourier support exclusively on
multiples of `q^s`, making it constant on cosets of size `q^s` and yielding
`S.card * (q^s)^2 ∣ T.card^2 * nu S x`. Combining all primes via `Nat.factorization`
(with `S.card ∣ T.card^2 * nu S x` for primes `q ∤ d`) yields the full divisibility.
-/

namespace GeneralGain

open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Finset

variable {N M : ℕ} [NeZero N] [NeZero M] {S T : Finset (ZMod N)}

private lemma integer_test {a b : ℕ} (hb : 0 < b) (x : ℂ)
    (hx : IsIntegral ℤ x) (h : (b : ℂ) * x = (a : ℂ)) : b ∣ a := by
  let q : ℚ := (a : ℚ) / b
  have ne : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have eq : algebraMap ℚ ℂ q = x := by
    simp only [q, map_div₀, map_natCast]
    exact (div_eq_iff ne).mpr (by rw [mul_comm, h])
  have hi : IsIntegral ℤ q :=
    (isIntegral_algebraMap_iff (R := ℤ) (algebraMap ℚ ℂ).injective).mp (eq.symm ▸ hx)
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  have e : (b : ℚ) * (z : ℚ) = (a : ℚ) := by
    rw [← map_intCast (algebraMap ℤ ℚ) z, Int.cast_id, hz]
    unfold q
    field_simp
  exact Int.natCast_dvd_natCast.mp ⟨z, by exact_mod_cast e.symm⟩

private lemma chi_isIntegral (x u : ZMod N) : IsIntegral ℤ (chi N x u) := by
  apply IsIntegral.of_pow (NeZero.pos N)
  rw [← chi_nsmul_right, nsmul_eq_mul, ZMod.natCast_self, zero_mul, chi_zero_right]
  exact isIntegral_one

private lemma blocks {m : ℕ} [NeZero m] (d : m ∣ N) (n : ℕ) (e : N = m * n) (b : ZMod m) :
    (univ.filter (fun y : ZMod N => ZMod.castHom d (ZMod m) y = b)).card = n := by
  let f := ZMod.castHom d (ZMod m)
  have size (i : ZMod m) : (univ.filter (fun y => f y = i)).card =
      (univ.filter (fun y => f y = b)).card := by
    obtain ⟨x, hx⟩ := ZMod.castHom_surjective d (b - i)
    change f x = b - i at hx
    refine card_bij' (fun y _ => y + x) (fun y _ => y - x) ?_ ?_ ?_ ?_
    · intro y h
      simp [hx, (mem_filter.mp h).2]
    · intro y h
      simp [hx, (mem_filter.mp h).2]
    · intros; abel
    · intros; abel
  have E := card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := f) (fun _ _ => mem_univ _)
  simp_rw [size] at E
  rw [card_univ, ZMod.card, sum_const, card_univ, ZMod.card, smul_eq_mul] at E
  exact Nat.eq_of_mul_eq_mul_left (NeZero.pos m) (E.symm.trans e)

private lemma wave (d : M ∣ N) (t : ZMod M) (y : ZMod N) :
    chi N ((N / M * t.val : ℕ) : ZMod N) y = chi M t (ZMod.castHom d (ZMod M) y) := by
  let f := ZMod.castHom d (ZMod M)
  have link : (y.val : ZMod M) = f y := by rw [← map_natCast f, ZMod.natCast_zmod_val]
  have z : ((↑(y.val * t.val : ℕ) : ℤ) : ZMod M) = f y * t := by
    rw [Int.cast_natCast, Nat.cast_mul, link, ZMod.natCast_zmod_val]
  let L : ℕ := N / M
  rw [chi_eq_exp_of_intCast _ _ ((↑(y.val * (L * t.val)) : ℤ))
    (by simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul, ZMod.natCast_zmod_val, L]),
    chi_eq_exp_of_intCast t _ _ z]
  have pn := NeZero.pos N
  have pm := NeZero.pos M
  have e : (N : ℂ) = ↑(N / M : ℕ) * (M : ℂ) := by exact_mod_cast (Nat.div_mul_cancel d).symm
  have div : 0 < N / M := Nat.div_pos (Nat.le_of_dvd pn d) pm
  push_cast
  congr 1
  rw [e]
  unfold L
  have nz : ((N / M : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr div.ne'
  field_simp

private lemma flat {p m : ℕ} [NeZero m] (d : m ∣ M) (e : M = m * p)
    {x y : ZMod M} (h : ZMod.castHom d (ZMod m) x = ZMod.castHom d (ZMod m) y)
    (j : ZMod M) (hj : p ∣ j.val) : chi M j (-x) = chi M j (-y) := by
  let a := ZMod.castHom d (ZMod m)
  have dv : m ∣ (y - x).val := by
    rw [← ZMod.natCast_eq_zero_iff, ← map_natCast a, ZMod.natCast_zmod_val, map_sub]
    exact sub_eq_zero.mpr h.symm
  have z : (y - x) * j = 0 := by
    conv => lhs; lhs; rw [← ZMod.natCast_zmod_val (y - x)]
    conv => lhs; rhs; rw [← ZMod.natCast_zmod_val j]
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    exact (dvd_of_eq e).trans (Nat.mul_dvd_mul dv hj)
  have u : chi M j (y - x) = 1 := by
    rw [chi_eq_exp_of_intCast j _ 0 (by rw [Int.cast_zero, z])]
    simp
  conv => lhs; arg 3; rw [show -x = -y + (y - x) by abel]
  rw [chi_add_right, u, mul_one]

omit [NeZero N] in
private lemma inv (f : ZMod N →+* ZMod M) (y : ZMod N) (x : ZMod M) :
    (M : ℂ) * (∑ u ∈ S with f u = x, chi N y u) =
      ∑ j : ZMod M, (∑ u ∈ S, chi N y u * chi M j (f u)) * chi M j (-x) := by
  simp_rw [sum_mul, mul_assoc, ← chi_add_right]
  rw [sum_comm]
  simp_rw [← mul_sum, sum_chi_eq, ← sub_eq_add_neg, sub_eq_zero]
  rw [sum_filter, Finset.mul_sum]
  exact sum_congr rfl fun u _ => by split <;> simp [mul_comm]

private lemma dvd_gcd_mul_gcd {g m k : ℕ} (hg : 0 < g) (h : g ∣ m * k) :
    g ∣ g.gcd m * g.gcd k := by
  let u := g.gcd m
  have hu : 0 < u := Nat.gcd_pos_of_pos_left m hg
  have hgm : (g / u).Coprime (m / u) := Nat.coprime_div_gcd_div_gcd hu
  have hg' : u * (g / u) = g := Nat.mul_div_cancel' (Nat.gcd_dvd_left g m)
  have hm' : u * (m / u) = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right g m)
  have hd1 : g / u ∣ m / u * k := by
    apply Nat.dvd_of_mul_dvd_mul_left hu
    rw [hg', ← mul_assoc, hm']
    exact h
  have hd2 : g / u ∣ k := hgm.dvd_of_dvd_mul_left hd1
  have hd3 : g / u ∣ g := ⟨u, by rw [mul_comm, hg']⟩
  have hd4 : g / u ∣ g.gcd k := Nat.dvd_gcd hd3 hd2
  calc g = u * (g / u) := hg'.symm
    _ ∣ u * g.gcd k := mul_dvd_mul_left u hd4

private lemma shift_proper_dvd {q m e s : ℕ} (hq : q.Prime) (hco : ¬ q ∣ m)
    (he : N = m * q ^ e) (x : ZMod N) (hqs_d : q ^ s ∣ x.val.gcd N)
    (i : ℕ) (hi : ¬ q ^ s ∣ i) :
    let w : ZMod N := x + ((m * i : ℕ) : ZMod N)
    w.val.gcd N ∣ x.val.gcd N ∧ w.val.gcd N ≠ x.val.gcd N := by
  intro w
  let d := x.val.gcd N
  let g := w.val.gcd N
  have hw_val : w.val = (x.val + m * i) % N := by
    have hcast : w = ((x.val + m * i : ℕ) : ZMod N) := by
      dsimp [w]
      rw [Nat.cast_add, ZMod.natCast_zmod_val]
    rw [hcast, ZMod.val_natCast]
  have hg_eq : g = (x.val + m * i).gcd N := by
    dsimp [g]
    rw [hw_val, ← Nat.gcd_rec, Nat.gcd_comm]
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (NeZero.pos N)
  have hg_dvd_sum : g ∣ x.val + m * i := hg_eq ▸ Nat.gcd_dvd_left _ _
  have hg_dvd_N : g ∣ N := Nat.gcd_dvd_right _ _
  have hqs_x : q ^ s ∣ x.val := hqs_d.trans (Nat.gcd_dvd_left _ _)
  have hnot_qs_g : ¬ q ^ s ∣ g := by
    intro hqsg
    have hsum : q ^ s ∣ x.val + m * i := hqsg.trans hg_dvd_sum
    have hmi : q ^ s ∣ m * i := (Nat.dvd_add_right hqs_x).mp hsum
    have hcop : (q ^ s).Coprime m := (hq.coprime_iff_not_dvd.mpr hco).pow_left s
    exact hi (hcop.dvd_of_dvd_mul_left hmi)
  refine ⟨?_, fun hgd => hnot_qs_g (by simpa [g, hgd] using hqs_d)⟩
  let u := g.gcd m
  let v := g.gcd (q ^ e)
  have hg_uv : g ∣ u * v := dvd_gcd_mul_gcd hg_pos (he ▸ hg_dvd_N)
  have hu_x : u ∣ x.val := by
    have hu_sum : u ∣ x.val + m * i := (Nat.gcd_dvd_left g m).trans hg_dvd_sum
    have hu_mi : u ∣ m * i := dvd_mul_of_dvd_left (Nat.gcd_dvd_right g m) i
    exact (Nat.dvd_add_left hu_mi).mp hu_sum
  have hv_x : v ∣ x.val := by
    obtain ⟨t, -, hvt⟩ := (Nat.dvd_prime_pow hq).mp (Nat.gcd_dvd_right g (q ^ e))
    have hts : t < s := by
      by_contra hge
      have hst : s ≤ t := Nat.le_of_not_lt hge
      exact hnot_qs_g ((Nat.pow_dvd_pow q hst).trans (hvt ▸ Nat.gcd_dvd_left g (q ^ e)))
    exact (hvt ▸ Nat.pow_dvd_pow q hts.le).trans hqs_x
  have huv_cop : u.Coprime v := by
    have hm_qe : m.Coprime (q ^ e) := (hq.coprime_iff_not_dvd.mpr hco).symm.pow_right e
    exact (hm_qe.coprime_dvd_left (Nat.gcd_dvd_right g m)).coprime_dvd_right
      (Nat.gcd_dvd_right g (q ^ e))
  have hg_x : g ∣ x.val := hg_uv.trans (huv_cop.mul_dvd_of_dvd_of_dvd hu_x hv_x)
  exact Nat.dvd_gcd hg_x hg_dvd_N

private lemma vanish (hd : IsFormallyDual S T) {q m e s : ℕ} (hq : q.Prime) (hco : ¬ q ∣ m)
    (d : M ∣ N) (he : N = m * M) (eM : M = q ^ e) (x : ZMod N)
    (hun : ∀ y : ZMod N, y.val.gcd N ∣ x.val.gcd N → y.val.gcd N ≠ x.val.gcd N → nu S y = 0)
    (hqs_d : q ^ s ∣ x.val.gcd N) (j : ZMod M) (hj : ¬ q ^ s ∣ j.val) :
    ∑ u ∈ T, chi N x u * chi M j (ZMod.castHom d (ZMod M) u) = 0 := by
  let z := ((N / M * j.val : ℕ) : ZMod N)
  have hNM : N / M = m := by rw [he, Nat.mul_div_cancel _ (NeZero.pos M)]
  have hNmq : N = m * q ^ e := he.trans (congrArg (m * ·) eM)
  have ⟨hdvd, hne⟩ := shift_proper_dvd hq hco hNmq x hqs_d j.val hj
  have hz_eq : x + z = x + ((m * j.val : ℕ) : ZMod N) := by dsimp [z]; rw [hNM]
  have h := (isFormallyDual_symm hd).2.2 (x + z)
  rw [hz_eq, hun _ hdvd hne, Nat.cast_zero, mul_zero] at h
  have t := (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hd.1.card_pos.ne')
  have zf := norm_eq_zero.mp (eq_zero_of_pow_eq_zero t)
  rw [← hz_eq] at zf
  refine (sum_congr rfl ?_).trans zf
  intro u _
  rw [chi_add_left, ← wave d j u]

private lemma factor_prime_pow {q m e s : ℕ} (hq : q.Prime) (hco : ¬ q ∣ m) (hs : s ≤ e)
    (he : N = m * q ^ e) (hd : IsFormallyDual S T) (x : ZMod N)
    (hun : ∀ y : ZMod N, y.val.gcd N ∣ x.val.gcd N → y.val.gcd N ≠ x.val.gcd N → nu S y = 0)
    (hqs_d : q ^ s ∣ x.val.gcd N) :
    ∃ c : ℂ, IsIntegral ℤ c ∧ (∑ u ∈ T, chi N x u) = ((q ^ s : ℕ) : ℂ) * c := by
  let M := q ^ e
  let L := q ^ (e - s)
  have : NeZero M := ⟨pow_ne_zero _ hq.ne_zero⟩
  have : NeZero L := ⟨pow_ne_zero _ hq.ne_zero⟩
  have d : M ∣ N := ⟨m, he.trans (mul_comm ..)⟩
  have l : M = L * q ^ s := by
    dsimp [M, L]
    rw [← pow_add, Nat.sub_add_cancel hs]
  have g : L ∣ M := ⟨q ^ s, l⟩
  let f := ZMod.castHom d (ZMod M)
  let a := ZMod.castHom g (ZMod L)
  let B (i : ZMod M) := ∑ u ∈ T with f u = i, chi N x u
  let repr (i : ZMod L) := (i.val : ZMod M)
  have eq (z : ZMod M) (i : ZMod L) (h : a z = i) : B z = B (repr i) := by
    have A : a z = a (repr i) := by simp only [repr, map_natCast, ZMod.natCast_zmod_val, h]
    apply mul_left_cancel₀ (by exact_mod_cast (NeZero.ne M) : (M : ℂ) ≠ 0)
    unfold B
    rw [inv, inv]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : q ^ s ∣ j.val
    · rw [flat g l A j hj]
    · have h0 : ∑ u ∈ T, chi N x u * chi M j (f u) = 0 :=
        vanish hd hq hco d he rfl x hun hqs_d j hj
      rw [h0, zero_mul, zero_mul]
  refine ⟨∑ i, B (repr i), ?_, ?_⟩
  · apply IsIntegral.sum
    intro i _
    apply IsIntegral.sum
    intro u _
    exact chi_isIntegral x u
  rw [← sum_fiberwise T f, ← sum_fiberwise univ a, Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have size := blocks g (q ^ s) l i
  conv => rhs; lhs; arg 1; rw [← size]
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun z hz => eq z i (mem_filter.mp hz).2

private lemma gain_prime_pow (hd : IsFormallyDual S T) (x : ZMod N)
    (hun : ∀ y : ZMod N, y.val.gcd N ∣ x.val.gcd N → y.val.gcd N ≠ x.val.gcd N → nu S y = 0)
    {q : ℕ} (hq : q.Prime) :
    S.card * (q ^ ((x.val.gcd N).factorization q)) ^ 2 ∣ T.card ^ 2 * nu S x := by
  let d := x.val.gcd N
  let s := d.factorization q
  let e := N.factorization q
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ (NeZero.pos N)
  have hse : s ≤ e :=
    (Nat.factorization_le_iff_dvd hd_pos.ne' (NeZero.ne N)).mpr (Nat.gcd_dvd_right x.val N) q
  have hqeN : q ^ e ∣ N := Nat.ordProj_dvd N q
  let m := N / q ^ e
  have hN_eq : N = m * q ^ e := (Nat.div_mul_cancel hqeN).symm
  have hco : ¬ q ∣ m := by
    intro ⟨k, hk⟩
    have hpow : q ^ (e + 1) ∣ N := ⟨k, by rw [hN_eq, hk, pow_succ']; ring⟩
    have hle := (hq.pow_dvd_iff_le_factorization (NeZero.ne N)).mp hpow
    omega
  have hqs_d : q ^ s ∣ d := Nat.ordProj_dvd d q
  obtain ⟨c, hc, eq⟩ := factor_prime_pow hq hco hse hN_eq hd x hun hqs_d
  let f : ℂ →ₐ[ℤ] ℂ := { starRingEnd ℂ with commutes' := by intro n; simp }
  apply integer_test (Nat.mul_pos hd.1.card_pos (pow_pos (pow_pos hq.pos s) 2))
    (c * starRingEnd ℂ c)
  · exact hc.mul (IsIntegral.map (A := ℤ) f hc)
  have heq := (isFormallyDual_symm hd).2.2 x
  rw [eq, norm_mul, Complex.norm_natCast, mul_pow, ← mul_assoc, Complex.sq_norm] at heq
  rw [Complex.mul_conj]
  exact_mod_cast heq

theorem gain :
    ∀ (N : ℕ) [NeZero N], ∀ S T : Finset (ZMod N), IsFormallyDual S T →
    ∀ x : ZMod N, let d := x.val.gcd N
    (∀ y : ZMod N, y.val.gcd N ∣ d → y.val.gcd N ≠ d → nu S y = 0) →
    S.card * d ^ 2 ∣ T.card ^ 2 * nu S x := by
  intro N _ S T hd x d hun
  by_cases hnu : nu S x = 0
  · rw [hnu, mul_zero]
    exact dvd_zero _
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ (NeZero.pos N)
  have hS_ne : S.card ≠ 0 := hd.1.card_pos.ne'
  have hT_ne : T.card ≠ 0 := hd.2.1.card_pos.ne'
  have hL_ne : S.card * d ^ 2 ≠ 0 := mul_ne_zero hS_ne (pow_ne_zero 2 hd_pos.ne')
  have hR_ne : T.card ^ 2 * nu S x ≠ 0 := mul_ne_zero (pow_ne_zero 2 hT_ne) hnu
  rw [← Nat.factorization_le_iff_dvd hL_ne hR_ne]
  intro q
  by_cases hq : q.Prime
  · have hqp := gain_prime_pow hd x hun hq
    have hqp_ne : S.card * (q ^ (d.factorization q)) ^ 2 ≠ 0 :=
      mul_ne_zero hS_ne (pow_ne_zero 2 (pow_ne_zero _ hq.ne_zero))
    have hle := (Nat.factorization_le_iff_dvd hqp_ne hR_ne).mpr hqp q
    rw [Nat.factorization_mul hS_ne (pow_ne_zero 2 hd_pos.ne'), Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    rw [Nat.factorization_mul hS_ne (pow_ne_zero 2 (pow_ne_zero _ hq.ne_zero)),
      Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      hq.factorization_pow, Finsupp.single_eq_same] at hle
    exact hle
  · rw [Nat.factorization_eq_zero_of_not_prime _ hq]
    exact Nat.zero_le _

end GeneralGain


/-!
# Sharpened single-prime crossing gain bound

For a primitive formally dual pair `(S, T)` in `ZMod N` with unit-invariant `nu S` and the
general divisor mask gain `S.card * d^2 ∣ T.card^2 * nu S x`:
if `q` is a prime with `¬ q ∣ S.card` and `q^(e+1) ∣ T.card`, and
`S.card.gcd (T.card^2) = D * H^2` with `Squarefree D`, then

`q^(e+1) * S.card.totient < H * S.card`.

Proof:
1. Primitivity of `S` gives a difference `x` with `0 < nu S x` and `¬ q ∣ x.val` minimizing
   `d = x.val.gcd N`. Every proper divisor of `d` is also indivisible by `q`, so has `nu S = 0`.
2. Applying the general gain gives `S.card * d^2 ∣ T.card^2 * nu S x`.
3. Lifting `(ZMod (N / d))ˣ` to `(ZMod N)ˣ` via `ZMod.chineseRemainder` shows the unit orbit of
   `x` has size at least `(N / d).totient`, and all its pairs lie in `U_q(S)` (`q ∤ x - y`).
4. Since `¬ q ∣ S.card`, Cauchy-Schwarz on the `q` residue classes mod `q` is strict:
   `q * U_q(S) < (q - 1) * S.card^2`.
5. Comparing prime-by-prime over `p ∈ N.primeFactors` gives
   `S.card * S.card.totient * (q^e * (q - 1)) ≤ H * (N / d).totient * nu S x`.
   Combining with (3) and (4) and cancelling `S.card^2 * (q - 1)` yields the strict bound.
-/

namespace CrossingPrimeBound

open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Finset

private lemma exists_nondiv_diff {N q : ℕ} [NeZero N] {S T : Finset (ZMod N)}
    (hd : IsFormallyDual S T) (hprim : IsPrimitive S) (hq : q.Prime) (hqN : q ∣ N) :
    ∃ y : ZMod N, 0 < nu S y ∧ ¬ q ∣ y.val := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr hq.ne_one
  let φ : ZMod N →+ ZMod q := (ZMod.castHom hqN (ZMod q)).toAddMonoidHom
  have hker : φ.ker ≠ ⊤ := by
    intro htop
    have h1 : (1 : ZMod N) ∈ φ.ker := htop ▸ AddSubgroup.mem_top 1
    change ZMod.castHom hqN (ZMod q) 1 = 0 at h1
    rw [map_one] at h1
    exact one_ne_zero h1
  obtain ⟨g, hg⟩ := hd.1
  have hnot := hprim.1 φ.ker hker g
  push Not at hnot
  obtain ⟨s, hs, hns⟩ := hnot
  refine ⟨s - g, ?_, ?_⟩
  · exact card_pos.mpr ⟨(s, g), mem_filter.mpr ⟨mem_product.mpr ⟨hs, hg⟩, rfl⟩⟩
  · intro hdiv
    apply hns
    change ZMod.castHom hqN (ZMod q) (s - g) = 0
    rw [← ZMod.natCast_zmod_val (s - g), map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hdiv

private lemma exists_min_gcd {N q : ℕ} [NeZero N] {S T : Finset (ZMod N)}
    (hd : IsFormallyDual S T) (hprim : IsPrimitive S) (hq : q.Prime) (hqN : q ∣ N) :
    ∃ x : ZMod N, 0 < nu S x ∧ ¬ q ∣ x.val ∧
      ∀ y : ZMod N, y.val.gcd N ∣ x.val.gcd N → y.val.gcd N ≠ x.val.gcd N → nu S y = 0 := by
  obtain ⟨y0, hy0_pos, hy0_nd⟩ := exists_nondiv_diff hd hprim hq hqN
  let A := univ.filter fun y : ZMod N => 0 < nu S y ∧ ¬ q ∣ y.val
  have hA : A.Nonempty := ⟨y0, mem_filter.mpr ⟨mem_univ _, hy0_pos, hy0_nd⟩⟩
  obtain ⟨x, hxA, hmin⟩ := exists_min_image A (fun y => y.val.gcd N) hA
  obtain ⟨_, hx_pos, hx_nd⟩ := mem_filter.mp hxA
  refine ⟨x, hx_pos, hx_nd, ?_⟩
  intro y hyd hyne
  by_contra hnu
  have hy_pos : 0 < nu S y := Nat.pos_of_ne_zero hnu
  have hy_nd : ¬ q ∣ y.val := by
    intro hqy
    have hqd : q ∣ y.val.gcd N := Nat.dvd_gcd hqy hqN
    exact hx_nd ((hqd.trans hyd).trans (Nat.gcd_dvd_left _ _))
  have hle1 : x.val.gcd N ≤ y.val.gcd N := hmin y (mem_filter.mpr ⟨mem_univ _, hy_pos, hy_nd⟩)
  have hd_pos : 0 < x.val.gcd N := Nat.gcd_pos_of_pos_right _ (NeZero.pos N)
  have hle2 : y.val.gcd N ≤ x.val.gcd N := Nat.le_of_dvd hd_pos hyd
  exact hyne (le_antisymm hle2 hle1)

private lemma castHom_units_surjective {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N)
    (w : (ZMod m)ˣ) : ∃ u : (ZMod N)ˣ, ZMod.castHom hmN (ZMod m) (u : ZMod N) = (w : ZMod m) := by
  have hN0 : N ≠ 0 := NeZero.ne N
  have hm0 : m ≠ 0 := NeZero.ne m
  have hsub : m.primeFactors ⊆ N.primeFactors := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp ⊢
    exact ⟨hp.1, hp.2.1.trans hmN, hN0⟩
  let A := ∏ p ∈ m.primeFactors, p ^ (N.factorization p)
  let B := ∏ p ∈ N.primeFactors \ m.primeFactors, p ^ (N.factorization p)
  have hAB : A * B = N := by
    dsimp [A, B]
    rw [mul_comm, Finset.prod_sdiff hsub]
    exact Nat.prod_factorization_pow_eq_self hN0
  have hcopAB : A.Coprime B := by
    dsimp [A, B]
    rw [Nat.coprime_prod_left_iff]
    intro p hp
    rw [Nat.coprime_prod_right_iff]
    intro r hr
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors (mem_sdiff.mp hr).1
    have hne : p ≠ r := fun h => (mem_sdiff.mp hr).2 (h ▸ hp)
    exact (((Nat.coprime_primes hp_pr hr_pr).mpr hne).pow_left _).pow_right _
  have hmA : m ∣ A := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm0]
    dsimp [A]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p _ => ?_
    exact Nat.pow_dvd_pow p ((Nat.factorization_le_iff_dvd hm0 hN0).mpr hmN p)
  have hA0 : A ≠ 0 := by intro h; rw [h, zero_mul] at hAB; exact hN0 hAB.symm
  have hB0 : B ≠ 0 := by intro h; rw [h, mul_zero] at hAB; exact hN0 hAB.symm
  have : NeZero A := ⟨hA0⟩
  have : NeZero B := ⟨hB0⟩
  have hw_cop_m : (w : ZMod m).val.Coprime m := by
    have h := (ZMod.isUnit_iff_coprime (w : ZMod m).val m).mp (by rw [ZMod.natCast_zmod_val]; exact w.isUnit)
    exact h
  have hw_cop_A : (w : ZMod m).val.Coprime A := by
    dsimp [A]
    rw [Nat.coprime_prod_right_iff]
    intro p hp
    have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    exact (hw_cop_m.coprime_dvd_right hpm).pow_right _
  have hunitA : IsUnit (((w : ZMod m).val : ZMod A)) :=
    (ZMod.isUnit_iff_coprime _ A).mpr hw_cop_A
  let e : ZMod (A * B) ≃+* ZMod A × ZMod B := ZMod.chineseRemainder hcopAB
  let eN : ZMod N ≃+* ZMod A × ZMod B := (ZMod.ringEquivCongr hAB.symm).trans e
  let a0 : ZMod A × ZMod B := (((w : ZMod m).val : ZMod A), (1 : ZMod B))
  have ha0_unit : IsUnit a0 := by
    rw [Prod.isUnit_iff]
    exact ⟨hunitA, isUnit_one⟩
  have hu_unit : IsUnit (eN.symm a0) := ha0_unit.map eN.symm.toRingHom
  obtain ⟨u, hu⟩ := hu_unit
  refine ⟨u, ?_⟩
  have hfA : ZMod.castHom (⟨B, hAB.symm⟩ : A ∣ N) (ZMod A) (u : ZMod N) = ((w : ZMod m).val : ZMod A) := by
    have hcomp : ∀ z : ZMod N, ZMod.castHom (⟨B, hAB.symm⟩ : A ∣ N) (ZMod A) z = (eN z).1 := by
      intro z
      rw [← ZMod.natCast_zmod_val z, map_natCast, map_natCast]
      rfl
    rw [hcomp, hu, eN.apply_symm_apply]
  have hfactor : ZMod.castHom hmN (ZMod m) (u : ZMod N) =
      ZMod.castHom hmA (ZMod m) (ZMod.castHom (⟨B, hAB.symm⟩ : A ∣ N) (ZMod A) (u : ZMod N)) := by
    rw [← RingHom.comp_apply, ZMod.castHom_comp]
  rw [hfactor, hfA, map_natCast, ZMod.natCast_zmod_val]

private lemma orbit_card_ge_totient {N : ℕ} [NeZero N] (x : ZMod N) :
    (N / (x.val.gcd N)).totient ≤ (univ.image fun u : (ZMod N)ˣ => (u : ZMod N) * x).card := by
  let d := x.val.gcd N
  let m := N / d
  have hdN : d ∣ N := Nat.gcd_dvd_right x.val N
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ (NeZero.pos N)
  have hdm : d * m = N := Nat.mul_div_cancel' hdN
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hdN) hd_pos
  have : NeZero m := ⟨hm_pos.ne'⟩
  have hmN : m ∣ N := ⟨d, hdm.symm.trans (mul_comm _ _)⟩
  let a := x.val / d
  have hda : d * a = x.val := Nat.mul_div_cancel' (Nat.gcd_dvd_left x.val N)
  have ha_cop : a.Coprime m := Nat.coprime_div_gcd_div_gcd hd_pos
  have ha_unit : IsUnit (a : ZMod m) := (ZMod.isUnit_iff_coprime a m).mpr ha_cop
  let lift : (ZMod m)ˣ → (ZMod N)ˣ := fun w => Classical.choose (castHom_units_surjective hmN w)
  have hlift : ∀ w : (ZMod m)ˣ, ZMod.castHom hmN (ZMod m) (lift w : ZMod N) = (w : ZMod m) :=
    fun w => Classical.choose_spec (castHom_units_surjective hmN w)
  have hinj : Set.InjOn (fun w : (ZMod m)ˣ => (lift w : ZMod N) * x) (univ : Finset (ZMod m)ˣ) := by
    intro w1 _ w2 _ heq
    have hmod : (lift w1 : ZMod N).val * x.val % N = (lift w2 : ZMod N).val * x.val % N := by
      have h1 : (((lift w1 : ZMod N).val * x.val : ℕ) : ZMod N) =
          (((lift w2 : ZMod N).val * x.val : ℕ) : ZMod N) := by
        simpa only [Nat.cast_mul, ZMod.natCast_zmod_val] using heq
      simpa only [ZMod.val_natCast] using congrArg ZMod.val h1
    have hmod' : (d * ((lift w1 : ZMod N).val * a)) % (d * m) =
        (d * ((lift w2 : ZMod N).val * a)) % (d * m) := by
      simpa only [← hda, hdm, mul_left_comm, mul_assoc] using hmod
    rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hmod'
    have hdiv : ((lift w1 : ZMod N).val * a) % m = ((lift w2 : ZMod N).val * a) % m :=
      Nat.eq_of_mul_eq_mul_left hd_pos hmod'
    have hzm : (((lift w1 : ZMod N).val * a : ℕ) : ZMod m) =
        (((lift w2 : ZMod N).val * a : ℕ) : ZMod m) := by
      apply ZMod.val_injective
      simpa only [ZMod.val_natCast] using hdiv
    rw [Nat.cast_mul, Nat.cast_mul] at hzm
    have hc : ∀ w : (ZMod m)ˣ, ((lift w : ZMod N).val : ZMod m) = (w : ZMod m) := by
      intro w
      rw [← map_natCast (ZMod.castHom hmN (ZMod m)), ZMod.natCast_zmod_val, hlift w]
    rw [hc w1, hc w2] at hzm
    exact Units.ext (ha_unit.mul_right_cancel hzm)
  have hmaps : ∀ w ∈ (univ : Finset (ZMod m)ˣ),
      (lift w : ZMod N) * x ∈ univ.image (fun u : (ZMod N)ˣ => (u : ZMod N) * x) := by
    intro w _
    exact mem_image.mpr ⟨lift w, mem_univ _, rfl⟩
  have hle := card_le_card_of_injOn (fun w : (ZMod m)ˣ => (lift w : ZMod N) * x) hmaps hinj
  rwa [card_univ, ZMod.card_units_eq_totient] at hle

private lemma orbit_pairs_le_Uq {N q : ℕ} [NeZero N] {S : Finset (ZMod N)}
    (hq : q.Prime) (hqN : q ∣ N)
    (horbit : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u * y) = nu S y)
    (x : ZMod N) (hx_nd : ¬ q ∣ x.val) :
    (N / (x.val.gcd N)).totient * nu S x ≤
      ((S ×ˢ S).filter fun z => ¬ q ∣ (z.1 - z.2).val).card := by
  let A := univ.image fun u : (ZMod N)ˣ => (u : ZMod N) * x
  let X := (S ×ˢ S).filter fun z => z.1 - z.2 ∈ A
  have hsub : X ⊆ (S ×ˢ S).filter fun z => ¬ q ∣ (z.1 - z.2).val := by
    intro z hz
    obtain ⟨hzS, hzA⟩ := mem_filter.mp hz
    obtain ⟨u, _, hu⟩ := mem_image.mp hzA
    refine mem_filter.mpr ⟨hzS, ?_⟩
    have : NeZero q := ⟨hq.ne_zero⟩
    let f := ZMod.castHom hqN (ZMod q)
    intro hdiv
    have hfz : f (z.1 - z.2) = 0 := by
      rw [← ZMod.natCast_zmod_val (z.1 - z.2), map_natCast]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
    rw [← hu, map_mul] at hfz
    have hfx : f x = 0 := ((u.isUnit.map f).mul_right_eq_zero).mp hfz
    rw [← ZMod.natCast_zmod_val x, map_natCast] at hfx
    exact hx_nd ((ZMod.natCast_eq_zero_iff _ _).mp hfx)
  have hX_eq : X.card = A.card * nu S x := by
    rw [card_eq_sum_card_fiberwise (s := X) (t := A) (f := fun z => z.1 - z.2)
      (fun z hz => (mem_filter.mp hz).2), ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun y hy => ?_
    obtain ⟨u, _, rfl⟩ := mem_image.mp hy
    rw [← horbit u x]
    unfold nu
    congr 1
    ext z
    simp only [X, mem_filter]
    constructor
    · rintro ⟨⟨hzS, _⟩, heq⟩; exact ⟨hzS, heq.symm⟩
    · rintro ⟨hzS, heq⟩; exact ⟨⟨hzS, heq ▸ hy⟩, heq.symm⟩
  exact (Nat.mul_le_mul_right (nu S x) (orbit_card_ge_totient x)).trans
    (hX_eq ▸ card_le_card hsub)

private lemma strict_cauchy_schwarz_mod {N q : ℕ} [NeZero N] (S : Finset (ZMod N))
    (hq : q.Prime) (hqN : q ∣ N) (hqS : ¬ q ∣ S.card) :
    q * ((S ×ˢ S).filter fun z => ¬ q ∣ (z.1 - z.2).val).card < (q - 1) * S.card ^ 2 := by
  have : NeZero q := ⟨hq.ne_zero⟩
  let f := ZMod.castHom hqN (ZMod q)
  let w : ZMod q → ℕ := fun i => (S.filter fun x => f x = i).card
  have hsum : ∑ i : ZMod q, w i = S.card := by
    simpa [w] using (card_eq_sum_card_fiberwise (s := S) (t := univ) (f := f)
      (fun _ _ => mem_univ _)).symm
  have hdiv_iff : ∀ x y : ZMod N, q ∣ (x - y).val ↔ f x = f y := by
    intro x y
    have hcast : f (x - y) = ((x - y).val : ZMod q) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val (x - y)]
      rw [map_natCast]
    rw [← ZMod.natCast_eq_zero_iff, ← hcast, map_sub, sub_eq_zero]
  have hdiag : ((S ×ˢ S).filter fun z => q ∣ (z.1 - z.2).val).card = ∑ i : ZMod q, w i ^ 2 := by
    rw [card_eq_sum_card_fiberwise (f := fun z : ZMod N × ZMod N => f z.1)
      (t := (univ : Finset (ZMod q))) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun i _ => ?_
    have hfilt : (((S ×ˢ S).filter fun z => q ∣ (z.1 - z.2).val).filter fun z => f z.1 = i) =
        (S.filter fun x => f x = i) ×ˢ (S.filter fun y => f y = i) := by
      ext ⟨x, y⟩
      simp only [mem_filter, mem_product, hdiv_iff]
      constructor
      · rintro ⟨⟨⟨hx, hy⟩, hxy⟩, hxi⟩
        exact ⟨⟨hx, hxi⟩, ⟨hy, hxy.symm.trans hxi⟩⟩
      · rintro ⟨⟨hx, hxi⟩, ⟨hy, hyi⟩⟩
        exact ⟨⟨⟨hx, hy⟩, hxi.trans hyi.symm⟩, hxi⟩
    rw [hfilt, card_product, sq]
  have hcomp : ((S ×ˢ S).filter fun z => ¬ q ∣ (z.1 - z.2).val).card +
      ((S ×ˢ S).filter fun z => q ∣ (z.1 - z.2).val).card = S.card ^ 2 := by
    have h := Finset.card_filter_add_card_filter_not (s := S ×ˢ S)
      (p := fun z : ZMod N × ZMod N => q ∣ (z.1 - z.2).val)
    rw [card_product, ← sq] at h
    omega
  have hnot_const : ∃ i : ZMod q, w i ≠ w 0 := by
    by_contra hall
    push Not at hall
    have hSc : S.card = q * w 0 := by
      rw [← hsum]
      calc ∑ i : ZMod q, w i = ∑ _i : ZMod q, w 0 := sum_congr rfl fun i _ => hall i
        _ = (univ : Finset (ZMod q)).card * w 0 := by rw [sum_const, smul_eq_mul]
        _ = q * w 0 := by rw [card_univ, ZMod.card]
    exact hqS ⟨w 0, hSc⟩
  obtain ⟨i0, hi0⟩ := hnot_const
  have hcs_int : (S.card : ℤ) ^ 2 < (q : ℤ) * ∑ i : ZMod q, (w i : ℤ) ^ 2 := by
    have hid : ∑ i : ZMod q, ∑ j : ZMod q, ((w i : ℤ) - (w j : ℤ)) ^ 2 =
        2 * ((q : ℤ) * ∑ i : ZMod q, (w i : ℤ) ^ 2 - (∑ i : ZMod q, (w i : ℤ)) ^ 2) := by
      have hexp : ∀ i j : ZMod q,
          ((w i : ℤ) - (w j : ℤ)) ^ 2 = (w i : ℤ) ^ 2 - 2 * (w i : ℤ) * (w j : ℤ) + (w j : ℤ) ^ 2 := by
        intro i j; ring
      simp_rw [hexp, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
      have hmid : ∑ i : ZMod q, ∑ j : ZMod q, 2 * (w i : ℤ) * (w j : ℤ) =
          2 * (∑ i : ZMod q, (w i : ℤ)) ^ 2 := by
        rw [sq, sum_mul, Finset.mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine sum_congr rfl fun j _ => ?_
        ring
      rw [hmid, ← Finset.mul_sum]
      ring
    have hpos_sum : 0 < ∑ i : ZMod q, ∑ j : ZMod q, ((w i : ℤ) - (w j : ℤ)) ^ 2 := by
      have hterm : 0 < ((w i0 : ℤ) - (w 0 : ℤ)) ^ 2 := by
        have hne : (w i0 : ℤ) - (w 0 : ℤ) ≠ 0 := by omega
        exact sq_pos_of_ne_zero hne
      have hle1 : ((w i0 : ℤ) - (w 0 : ℤ)) ^ 2 ≤ ∑ j : ZMod q, ((w i0 : ℤ) - (w j : ℤ)) ^ 2 :=
        single_le_sum (f := fun j : ZMod q => ((w i0 : ℤ) - (w j : ℤ)) ^ 2)
          (fun j _ => sq_nonneg _) (mem_univ (0 : ZMod q))
      have hle2 : ∑ j : ZMod q, ((w i0 : ℤ) - (w j : ℤ)) ^ 2 ≤
          ∑ i : ZMod q, ∑ j : ZMod q, ((w i : ℤ) - (w j : ℤ)) ^ 2 :=
        single_le_sum (f := fun i : ZMod q => ∑ j : ZMod q, ((w i : ℤ) - (w j : ℤ)) ^ 2)
          (fun i _ => sum_nonneg fun j _ => sq_nonneg _) (mem_univ i0)
      linarith
    have hsumZ : ∑ i : ZMod q, (w i : ℤ) = (S.card : ℤ) := by exact_mod_cast hsum
    rw [hsumZ] at hid
    linarith
  have hcs : S.card ^ 2 < q * ∑ i : ZMod q, w i ^ 2 := by exact_mod_cast hcs_int
  have hq1 : 1 ≤ q := hq.one_le
  rw [hdiag] at hcomp
  have hmul : q * ((S ×ˢ S).filter fun z => ¬ q ∣ (z.1 - z.2).val).card +
      q * ∑ i : ZMod q, w i ^ 2 = q * S.card ^ 2 := by
    rw [← mul_add, hcomp]
  have hsub : q * S.card ^ 2 = (q - 1) * S.card ^ 2 + S.card ^ 2 := by
    calc q * S.card ^ 2 = ((q - 1) + 1) * S.card ^ 2 := by congr 1; omega
      _ = (q - 1) * S.card ^ 2 + S.card ^ 2 := by ring
  omega

private lemma totient_prod_primeFactors_of_subset {n : ℕ} {P : Finset ℕ}
    (hn : n ≠ 0) (hsub : n.primeFactors ⊆ P) :
    n.totient = ∏ p ∈ P, (p ^ (n.factorization p)).totient := by
  have hprod : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      (∏ p ∈ s, p ^ (n.factorization p)).totient = ∏ p ∈ s, (p ^ (n.factorization p)).totient := by
    intro s
    induction s using Finset.induction with
    | empty => intro _; simp
    | @insert a s ha ih =>
      intro hpr
      rw [prod_insert ha, prod_insert ha]
      have ha_pr : a.Prime := hpr a (mem_insert_self a s)
      have hcop : (a ^ (n.factorization a)).Coprime (∏ p ∈ s, p ^ (n.factorization p)) := by
        rw [Nat.coprime_prod_right_iff]
        intro p hp
        have hp_pr : p.Prime := hpr p (mem_insert_of_mem hp)
        have hne : a ≠ p := fun h => ha (h ▸ hp)
        exact (((Nat.coprime_primes ha_pr hp_pr).mpr hne).pow_left _).pow_right _
      rw [Nat.totient_mul hcop, ih (fun p hp => hpr p (mem_insert_of_mem hp))]
  have h1 : n.totient = ∏ p ∈ n.primeFactors, (p ^ (n.factorization p)).totient := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
    exact hprod n.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
  rw [h1]
  refine prod_subset hsub ?_
  intro p _ hp
  have hz : n.factorization p = 0 := by
    by_contra hne
    have hsupp : p ∈ n.factorization.support := Finsupp.mem_support_iff.mpr hne
    rw [Nat.support_factorization] at hsupp
    exact hp hsupp
  rw [hz, pow_zero, Nat.totient_one]

private lemma prod_pow_factorization_le {m : ℕ} (hm : 0 < m) (P : Finset ℕ) :
    (∏ p ∈ P, p ^ (m.factorization p)) ≤ m := by
  have hsub : P ∩ m.primeFactors ⊆ m.primeFactors := inter_subset_right
  have heq : ∏ p ∈ P, p ^ (m.factorization p) = ∏ p ∈ P ∩ m.primeFactors, p ^ (m.factorization p) := by
    symm
    refine prod_subset inter_subset_left ?_
    intro p hpP hpnot
    have hpnotm : p ∉ m.primeFactors := fun h => hpnot (mem_inter.mpr ⟨hpP, h⟩)
    have hz : m.factorization p = 0 := by
      by_contra hne
      have hsupp : p ∈ m.factorization.support := Finsupp.mem_support_iff.mpr hne
      rw [Nat.support_factorization] at hsupp
      exact hpnotm hsupp
    rw [hz, pow_zero]
  rw [heq]
  have hdvd : (∏ p ∈ P ∩ m.primeFactors, p ^ (m.factorization p)) ∣ m := by
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm.ne']
    exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  exact Nat.le_of_dvd hm hdvd

private lemma prime_factor_step {p s_p t_p d_p h_p v_p : ℕ}
    (hp : p.Prime) (hs : 1 ≤ s_p) (hd : d_p ≤ s_p + t_p)
    (hgain : s_p + 2 * d_p ≤ 2 * t_p + v_p)
    (hH : min (s_p / 2) t_p ≤ h_p) :
    p ^ s_p * (p ^ s_p).totient ≤ p ^ h_p * (p ^ (s_p + t_p - d_p)).totient * p ^ v_p := by
  have h1 : p ^ s_p * (p ^ s_p).totient = (p - 1) * p ^ (2 * s_p - 1) := by
    rw [Nat.totient_prime_pow hp (by omega)]
    calc p ^ s_p * (p ^ (s_p - 1) * (p - 1)) = (p - 1) * (p ^ s_p * p ^ (s_p - 1)) := by ring
      _ = (p - 1) * p ^ (s_p + (s_p - 1)) := by rw [← pow_add]
      _ = (p - 1) * p ^ (2 * s_p - 1) := by congr 2; omega
  rw [h1]
  by_cases hlt : d_p < s_p + t_p
  · have hpos : 0 < s_p + t_p - d_p := by omega
    rw [Nat.totient_prime_pow hp hpos]
    have h2 : p ^ h_p * (p ^ (s_p + t_p - d_p - 1) * (p - 1)) * p ^ v_p =
        (p - 1) * p ^ (h_p + (s_p + t_p - d_p - 1) + v_p) := by
      rw [pow_add, pow_add]; ring
    rw [h2]
    refine Nat.mul_le_mul_left (p - 1) (Nat.pow_le_pow_right hp.pos ?_)
    omega
  · have heq : d_p = s_p + t_p := by omega
    rw [heq, Nat.sub_self, pow_zero, Nat.totient_one, mul_one]
    have hv : 3 * s_p ≤ v_p := by omega
    calc (p - 1) * p ^ (2 * s_p - 1)
        ≤ p * p ^ (2 * s_p - 1) := Nat.mul_le_mul_right _ (Nat.sub_le p 1)
      _ = p ^ (2 * s_p) := by rw [← pow_succ']; congr 1; omega
      _ ≤ p ^ v_p := Nat.pow_le_pow_right hp.pos (by omega)
      _ = 1 * p ^ v_p := (one_mul _).symm
      _ ≤ p ^ h_p * p ^ v_p := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ hp.pos)

theorem bound :
    ∀ (N : ℕ) [NeZero N], ∀ S T : Finset (ZMod N), IsFormallyDual S T → IsPrimitive S →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u * y) = nu S y) →
    (∀ x : ZMod N, let d := x.val.gcd N
      (∀ y : ZMod N, y.val.gcd N ∣ d → y.val.gcd N ≠ d → nu S y = 0) →
      S.card * d ^ 2 ∣ T.card ^ 2 * nu S x) →
    ∀ q e D H : ℕ, q.Prime → ¬ q ∣ S.card → q ^ (e + 1) ∣ T.card →
    S.card.gcd (T.card ^ 2) = D * H ^ 2 → Squarefree D →
    q ^ (e + 1) * S.card.totient < H * S.card := by
  intro N _ S T hd hprim horbit hgain q e D H hq hqS hqT hgcd hD
  have hST : S.card * T.card = N := card_mul_card_eq hd
  have hS_pos : 0 < S.card := hd.1.card_pos
  have hT_pos : 0 < T.card := hd.2.1.card_pos
  have hN_pos : 0 < N := NeZero.pos N
  have hqN : q ∣ N := hST ▸ dvd_mul_of_dvd_right ((dvd_pow_self q (Nat.succ_ne_zero e)).trans hqT) _
  obtain ⟨x, hx_pos, hx_nd, hmin⟩ := exists_min_gcd hd hprim hq hqN
  let d := x.val.gcd N
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ hN_pos
  have hdN : d ∣ N := Nat.gcd_dvd_right x.val N
  have hqd : ¬ q ∣ d := fun h => hx_nd (h.trans (Nat.gcd_dvd_left _ _))
  have hdiv : S.card * d ^ 2 ∣ T.card ^ 2 * nu S x := hgain x hmin
  have hgcd_pos : 0 < S.card.gcd (T.card ^ 2) := Nat.gcd_pos_of_pos_left _ hS_pos
  have hDH_ne : D * H ^ 2 ≠ 0 := hgcd ▸ hgcd_pos.ne'
  have hD_ne : D ≠ 0 := left_ne_zero_of_mul hDH_ne
  have hH_ne : H ≠ 0 := fun h => right_ne_zero_of_mul hDH_ne (by rw [h]; norm_num)
  have hH_pos : 0 < H := Nat.pos_of_ne_zero hH_ne
  have hH_fac : ∀ p : ℕ, p.Prime →
      min (S.card.factorization p / 2) (T.card.factorization p) ≤ H.factorization p := by
    intro p hp
    have h1 := congrArg (fun n => n.factorization p) hgcd
    rw [Nat.factorization_gcd hS_pos.ne' (pow_ne_zero 2 hT_pos.ne'),
      Nat.factorization_pow, Finsupp.inf_apply, Finsupp.smul_apply, smul_eq_mul,
      Nat.factorization_mul hD_ne (pow_ne_zero 2 hH_ne), Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at h1
    have hD1 : D.factorization p ≤ 1 := by
      by_contra hgt
      have h2 : 2 ≤ D.factorization p := by omega
      have hp2 : p ^ 2 ∣ D := (hp.pow_dvd_iff_le_factorization hD_ne).mpr h2
      rw [sq] at hp2
      exact hp.ne_one (Nat.isUnit_iff.mp (hD p hp2))
    omega
  have hgain_fac : ∀ p : ℕ,
      S.card.factorization p + 2 * d.factorization p ≤
        2 * T.card.factorization p + (nu S x).factorization p := by
    intro p
    have hL_ne : S.card * d ^ 2 ≠ 0 := mul_ne_zero hS_pos.ne' (pow_ne_zero 2 hd_pos.ne')
    have hR_ne : T.card ^ 2 * nu S x ≠ 0 := mul_ne_zero (pow_ne_zero 2 hT_pos.ne') hx_pos.ne'
    have hle := (Nat.factorization_le_iff_dvd hL_ne hR_ne).mpr hdiv p
    rw [Nat.factorization_mul hS_pos.ne' (pow_ne_zero 2 hd_pos.ne'), Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.factorization_mul (pow_ne_zero 2 hT_pos.ne') hx_pos.ne', Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hle
    exact hle
  let P := N.primeFactors
  have hqP : q ∈ P := Nat.mem_primeFactors.mpr ⟨hq, hqN, hN_pos.ne'⟩
  have hSN : S.card ∣ N := ⟨T.card, hST.symm⟩
  have hSsub : S.card.primeFactors ⊆ P := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp ⊢
    exact ⟨hp.1, hp.2.1.trans hSN, hN_pos.ne'⟩
  have hNd_pos : 0 < N / d := Nat.div_pos (Nat.le_of_dvd hN_pos hdN) hd_pos
  have hNd_dvd : N / d ∣ N := Nat.div_dvd_of_dvd hdN
  have hNdsub : (N / d).primeFactors ⊆ P := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp ⊢
    exact ⟨hp.1, hp.2.1.trans hNd_dvd, hN_pos.ne'⟩
  have hS_prod : S.card = ∏ p ∈ P, p ^ (S.card.factorization p) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hS_pos.ne']
    refine prod_subset hSsub fun p _ hp => ?_
    have hz : S.card.factorization p = 0 := by
      by_contra hne
      have hs : p ∈ S.card.factorization.support := Finsupp.mem_support_iff.mpr hne
      rw [Nat.support_factorization] at hs
      exact hp hs
    dsimp only
    rw [hz, pow_zero]
  have hStot_prod : S.card.totient = ∏ p ∈ P, (p ^ (S.card.factorization p)).totient :=
    totient_prod_primeFactors_of_subset hS_pos.ne' hSsub
  have hNdtot_prod : (N / d).totient = ∏ p ∈ P, (p ^ (N.factorization p - d.factorization p)).totient := by
    rw [totient_prod_primeFactors_of_subset hNd_pos.ne' hNdsub]
    refine prod_congr rfl fun p _ => ?_
    rw [Nat.factorization_div hdN, Finsupp.tsub_apply]
  have hq_prod : (q ^ (e + 1)).totient = ∏ p ∈ P, if p = q then (q ^ (e + 1)).totient else 1 := by
    rw [prod_ite_eq' P q]
    simp [hqP]
  have hmain_le : S.card * S.card.totient * (q ^ (e + 1)).totient ≤
      H * (N / d).totient * nu S x := by
    have hH_le := prod_pow_factorization_le hH_pos P
    have hnu_le := prod_pow_factorization_le hx_pos P
    calc S.card * S.card.totient * (q ^ (e + 1)).totient
        = (∏ p ∈ P, p ^ (S.card.factorization p)) *
          (∏ p ∈ P, (p ^ (S.card.factorization p)).totient) *
          (∏ p ∈ P, if p = q then (q ^ (e + 1)).totient else 1) := by
            rw [← hS_prod, ← hStot_prod, ← hq_prod]
      _ = ∏ p ∈ P, (p ^ (S.card.factorization p) * (p ^ (S.card.factorization p)).totient *
            (if p = q then (q ^ (e + 1)).totient else 1)) := by
            rw [← prod_mul_distrib, ← prod_mul_distrib]
      _ ≤ ∏ p ∈ P, (p ^ (H.factorization p) * (p ^ (N.factorization p - d.factorization p)).totient *
            p ^ ((nu S x).factorization p)) := by
            refine prod_le_prod (fun p _ => Nat.zero_le _) fun p hpP => ?_
            have hp : p.Prime := Nat.prime_of_mem_primeFactors hpP
            have hn_eq : N.factorization p = S.card.factorization p + T.card.factorization p := by
              have hmul := congrArg (fun k => k.factorization p) hST.symm
              rw [Nat.factorization_mul hS_pos.ne' hT_pos.ne', Finsupp.add_apply] at hmul
              exact hmul
            have hd_le : d.factorization p ≤ N.factorization p :=
              (Nat.factorization_le_iff_dvd hd_pos.ne' hN_pos.ne').mpr hdN p
            by_cases hpq : p = q
            · subst hpq
              rw [if_pos rfl]
              have hs0 : S.card.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hqS
              have hd0 : d.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hqd
              have he_le : e + 1 ≤ N.factorization p :=
                (hq.pow_dvd_iff_le_factorization hN_pos.ne').mp
                  (hST ▸ dvd_mul_of_dvd_right hqT _)
              rw [hs0, pow_zero, Nat.totient_one, one_mul, one_mul, hd0, Nat.sub_zero]
              have htot_le : (p ^ (e + 1)).totient ≤ (p ^ (N.factorization p)).totient := by
                rw [Nat.totient_prime_pow hq (Nat.succ_pos e),
                  Nat.totient_prime_pow hq (by omega)]
                exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hq.pos (by omega))
              calc (p ^ (e + 1)).totient
                  ≤ (p ^ (N.factorization p)).totient := htot_le
                _ = 1 * (p ^ (N.factorization p)).totient * 1 := by ring
                _ ≤ p ^ (H.factorization p) * (p ^ (N.factorization p)).totient *
                      p ^ ((nu S x).factorization p) :=
                    Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ hq.pos))
                      (Nat.one_le_pow _ _ hq.pos)
            · rw [if_neg hpq, mul_one]
              by_cases hs0 : S.card.factorization p = 0
              · rw [hs0, pow_zero, Nat.totient_one, mul_one]
                have hpos1 : 1 ≤ p ^ (H.factorization p) := Nat.one_le_pow _ _ hp.pos
                have hpos2 : 1 ≤ (p ^ (N.factorization p - d.factorization p)).totient :=
                  Nat.totient_pos.mpr (pow_pos hp.pos _)
                have hpos3 : 1 ≤ p ^ ((nu S x).factorization p) := Nat.one_le_pow _ _ hp.pos
                exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hpos1 hpos2) hpos3
              · rw [hn_eq]
                exact prime_factor_step hp (Nat.pos_of_ne_zero hs0) (hn_eq ▸ hd_le)
                  (hgain_fac p) (hH_fac p hp)
      _ = (∏ p ∈ P, p ^ (H.factorization p)) *
          (∏ p ∈ P, (p ^ (N.factorization p - d.factorization p)).totient) *
          (∏ p ∈ P, p ^ ((nu S x).factorization p)) := by
            rw [prod_mul_distrib, prod_mul_distrib]
      _ ≤ H * (N / d).totient * nu S x := by
            rw [← hNdtot_prod]
            exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hH_le) hnu_le
  have horb := orbit_pairs_le_Uq hq hqN horbit x hx_nd
  have hcs := strict_cauchy_schwarz_mod S hq hqN hqS
  have hqtot : q * (q ^ (e + 1)).totient = q ^ (e + 1) * (q - 1) := by
    rw [Nat.totient_prime_pow_succ hq]
    rw [pow_succ']
    ring
  have hstrict : S.card * (q ^ (e + 1) * S.card.totient) * (q - 1) <
      S.card * (H * S.card) * (q - 1) := by
    calc S.card * (q ^ (e + 1) * S.card.totient) * (q - 1)
        = S.card * S.card.totient * (q ^ (e + 1) * (q - 1)) := by ring
      _ = q * (S.card * S.card.totient * (q ^ (e + 1)).totient) := by rw [← hqtot]; ring
      _ ≤ q * (H * (N / d).totient * nu S x) := Nat.mul_le_mul_left q hmain_le
      _ = H * (q * ((N / d).totient * nu S x)) := by ring
      _ ≤ H * (q * ((S ×ˢ S).filter fun z => ¬ q ∣ (z.1 - z.2).val).card) :=
          Nat.mul_le_mul_left H (Nat.mul_le_mul_left q horb)
      _ < H * ((q - 1) * S.card ^ 2) := Nat.mul_lt_mul_of_pos_left hcs hH_pos
      _ = S.card * (H * S.card) * (q - 1) := by ring
  have hq1_pos : 0 < q - 1 := by have := hq.two_le; omega
  have h1 := Nat.lt_of_mul_lt_mul_right hstrict
  exact Nat.lt_of_mul_lt_mul_left h1

end CrossingPrimeBound

open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

theorem singlePrimeBound : ∀ (N : ℕ) [NeZero N], ∀ S T : Finset (ZMod N), IsFormallyDual S T → IsPrimitive S →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) →
    ∀ q e D H : ℕ, q.Prime → ¬ q∣S.card → q^(e+1)∣T.card →
    S.card.gcd (T.card^2)=D*H^2 → Squarefree D → q^(e+1)*S.card.totient<H*S.card := by
  intro N _ S T hd ps us
  exact CrossingPrimeBound.bound N S T hd ps us (GeneralGain.gain N S T hd)

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 := singlePrimeBound
