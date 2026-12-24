import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
# A bound for a remaining prime of exponent at most two

Use a minimum gcd difference and Fourier divisibility along the remaining prime. Codex 4e1cd5b1 using GeneralGain by Antigravity 62c1c436.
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

namespace SparseAxis

private lemma divide {s y t : ℕ} (pos : 0 < s) (sf : Squarefree t)
    (d : s^2 ∣ t*y^2) : s ∣ y := by
  let g := s.gcd y
  have gp : 0 < g := Nat.gcd_pos_of_pos_left y pos
  have co : (s/g).Coprime (y/g) := Nat.coprime_div_gcd_div_gcd gp
  have sm : g*(s/g)=s := Nat.mul_div_cancel' (Nat.gcd_dvd_left s y)
  have ym : g*(y/g)=y := Nat.mul_div_cancel' (Nat.gcd_dvd_right s y)
  have di : (s/g)^2 ∣ t*(y/g)^2 := by
    apply Nat.dvd_of_mul_dvd_mul_left (pow_pos gp 2)
    rwa [mul_left_comm _ t,← mul_pow,← mul_pow,sm,ym]
  have z : (s/g)^2 ∣ t := (co.pow 2 2).dvd_of_dvd_mul_right di
  have one : s/g=1 := Nat.isUnit_iff.mp (sf _ (by rwa [← pow_two]))
  rw [one,mul_one] at sm
  exact sm ▸ (show g ∣ y from Nat.gcd_dvd_right _ _)


open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Finset
variable {N : ℕ} [NeZero N] {S T : Finset (ZMod N)}

private def U (S : Finset (ZMod N)) (m : ℕ) :=
  (S ×ˢ S).filter fun z => (z.1-z.2).val.Coprime m

private lemma orbit_size (y : ZMod N) :
    N.totient ≤ (univ.image fun u : (ZMod N)ˣ => ↑u*y).card * y.val.gcd N := by
  let g := y.val.gcd N
  have gp : 0<g := Nat.gcd_pos_of_pos_right _ (NeZero.pos N)
  let A := univ.image fun u : (ZMod N)ˣ => ↑u*y
  let f (u : (ZMod N)ˣ) := (↑u*y,(u:ZMod N).val*g/N)
  have h : (univ : Finset (ZMod N)ˣ).card ≤ (A ×ˢ range g).card := by
    apply card_le_card_of_injOn f
    · intro u _
      refine mem_product.mpr ⟨mem_image_of_mem _ (mem_univ _),mem_range.mpr ?_⟩
      change (u:ZMod N).val*g/N < g
      rw [Nat.div_lt_iff_lt_mul (NeZero.pos N),mul_comm g]
      exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt _) gp
    · intro u _ v _ h
      have e : (u:ZMod N)*y=↑v*y := congrArg Prod.fst h
      have d : (u:ZMod N).val*g/N=(v:ZMod N).val*g/N := congrArg Prod.snd h
      have m : (u:ZMod N).val*g%N=(v:ZMod N).val*g%N := by
        have z : ((u:ZMod N).val:ZMod N)*(g:ZMod N)=(v:ZMod N).val*(g:ZMod N) := by
          simp only [ZMod.natCast_zmod_val,g,← ZMod.mul_inv_eq_gcd,← mul_assoc,e]
        rw [← Nat.cast_mul,← Nat.cast_mul] at z
        simpa only [ZMod.val_natCast] using congrArg ZMod.val z
      apply Units.ext
      apply ZMod.val_injective N
      apply Nat.eq_of_mul_eq_mul_right gp
      exact (Nat.mod_add_div _ _).symm.trans (by rw [m,d,Nat.mod_add_div])
  rwa [card_product,card_range,card_univ,ZMod.card_units_eq_totient] at h

private lemma orbit_bound (m : ℕ) (d : m∣N)
    (inv : ∀ (u : (ZMod N)ˣ) (z : ZMod N), nu S (↑u*z)=nu S z)
    (y : ZMod N) (co : m.Coprime y.val) :
    (univ.image fun u : (ZMod N)ˣ => ↑u*y).card * nu S y ≤ (U S m).card := by
  let A := univ.image fun u : (ZMod N)ˣ => ↑u*y
  let f := ZMod.castHom d (ZMod m)
  have unit : IsUnit (f y) := by
    rw [← ZMod.natCast_zmod_val y,map_natCast]
    exact (ZMod.isUnit_iff_coprime _ _).mpr co.symm
  let X := (S ×ˢ S).filter fun z => z.1-z.2 ∈ A
  have sub : X ⊆ U S m := by
    intro z hz
    obtain ⟨p,h⟩ := mem_filter.mp hz
    obtain ⟨u,_,e⟩ := mem_image.mp h
    refine mem_filter.mpr ⟨p,?_⟩
    rw [← ZMod.isUnit_iff_coprime,← map_natCast f,ZMod.natCast_zmod_val,← e,map_mul]
    exact (u.isUnit.map f).mul unit
  apply le_trans _ (card_le_card sub)
  rw [card_eq_sum_card_fiberwise (s:=X) (t:=A) (f:=fun z => z.1-z.2)
      (fun z hz => (mem_filter.mp hz).2),← smul_eq_mul,← sum_const]
  apply le_of_eq
  refine sum_congr rfl fun z hz => ?_
  obtain ⟨u,_,rfl⟩ := mem_image.mp hz
  rw [← inv u y]
  unfold nu
  congr 1
  ext w
  simp only [X, mem_filter]
  grind

private lemma outside {p : ℕ} (hp : p.Prime) (d : p ∣ N) (prim : IsPrimitive S)
    (i : ZMod p) : ∃ x ∈ S, (x.val:ZMod p) ≠ i := by
  let : Fact p.Prime := ⟨hp⟩
  let f := ZMod.castHom d (ZMod p)
  obtain ⟨z,hz⟩ := ZMod.castHom_surjective d i
  have ht : f.toAddMonoidHom.ker ≠ ⊤ := by
    intro eq
    have h : (1:ZMod N) ∈ f.toAddMonoidHom.ker := by rw [eq];trivial
    change f 1=0 at h
    exact one_ne_zero ((map_one f).symm.trans h)
  by_contra! h
  apply prim.1 _ ht z
  intro x hx
  change f (x-z)=0
  rw [map_sub,show f z=i from hz,← h x hx,← map_natCast f,ZMod.natCast_zmod_val,sub_self]


private lemma unit_axis {p : ℕ} (hp : p.Prime) (d : p ∣ N) (x y : ZMod N) :
    (x-y).val.Coprime p ↔ (x.val:ZMod p)≠(y.val:ZMod p) := by
  let f := ZMod.castHom d (ZMod p)
  have link (z : ZMod N) : (z.val:ZMod p) = f z := by rw [← map_natCast f,ZMod.natCast_zmod_val]
  rw [Nat.coprime_comm,hp.coprime_iff_not_dvd,← ZMod.natCast_eq_zero_iff,link,link,link,
      map_sub,sub_eq_zero]

private lemma witness {q r E k : ℕ} (hq : q.Prime) (hr : r.Prime)
    (dq : q∣N) (dr : r∣N) (d : E∣(q*r)^k) (ne : S.Nonempty)
    (ps : IsPrimitive S) : ∃ z : ZMod N, E.Coprime z.val ∧ 0<nu S z := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨y,hy,yq⟩ := outside hq dq ps (x.val:ZMod q)
  obtain ⟨z,hz,zr⟩ := outside hr dr ps (x.val:ZMod r)
  have good (i j : ZMod N) (hi : i∈S) (hj : j∈S)
      (u : (i.val:ZMod q)≠(j.val:ZMod q)) (v : (i.val:ZMod r)≠(j.val:ZMod r)) :
      ∃ w : ZMod N, E.Coprime w.val ∧ 0<nu S w := by
    have a := (unit_axis hq dq i j).mpr u
    have b := (unit_axis hr dr i j).mpr v
    exact ⟨i-j,((a.mul_right b).pow_right k).symm.of_dvd_left d,
      card_pos.mpr ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,rfl⟩⟩⟩
  by_cases a : (y.val:ZMod r)=(x.val:ZMod r)
  · by_cases b : (z.val:ZMod q)=(x.val:ZMod q)
    · exact good y z hy hz (by rwa [b]) (by rw [a];exact zr.symm)
    exact good z x hz hx b zr
  exact good y x hy hx yq a

private lemma take_power {r a b d n : ℕ} (hr : r.Prime) (small : a+b≤2)
    (dp : 0 < d) (div : d∣r^(a+b)) (gn : r^a*d^2∣(r^b)^2*n) :
    r^a*d∣r^b*n := by
  by_cases az : a=0
  · rw [az,zero_add] at div
    rw [az,pow_zero,one_mul]
    exact dvd_mul_of_dvd_left div _
  by_cases bz : b=0
  · rw [bz,pow_zero,one_pow] at gn
    rw [bz,pow_zero]
    exact (mul_dvd_mul_left _ (dvd_pow_self _ (by decide : 2≠0))).trans gn
  rw [show a=1 by omega,show b=1 by omega,pow_one,pow_two r,mul_assoc] at gn
  have v := Nat.dvd_of_mul_dvd_mul_left hr.pos gn
  rw [show a=1 by omega,show b=1 by omega,pow_one]
  apply mul_dvd_mul_left
  apply divide dp hr.squarefree
  exact v.trans (mul_dvd_mul_left _ (dvd_pow_self _ (by decide : 2≠0)))

theorem bound : ∀ (N p q r a b P Q k : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime →
    p∣N → q∣N → 1<P*Q → P*Q∣(p*q)^k → Q.Coprime r → a+b≤2 →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → IsPrimitive S →
    S.card=P*r^a → T.card=Q*r^b →
    (∀ (u : (ZMod N)ˣ) (z : ZMod N), nu S (↑u*z)=nu S z) →
    N.totient<P^2*r^(a+b) := by
  intro N p q r a b P Q k _ hq hr rr dq dr big de co small S T hd ps sc tc inv
  let E := P*Q
  have eq : N=E*r^(a+b) := by
    rw [← card_mul_card_eq hd,sc,tc,pow_add]
    unfold E
    ring
  have eN : E∣N := ⟨_,eq⟩
  have gain := GeneralGain.gain N S T hd
  let A := univ.filter fun z : ZMod N => E.Coprime z.val ∧ 0<nu S z
  have ne : A.Nonempty := by
    obtain ⟨x,h⟩ := witness hq hr dq dr de hd.1 ps
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  let g (z : ZMod N) := z.val.gcd N
  obtain ⟨x,hx,mini⟩ := exists_min_image A g ne
  obtain ⟨_,cx,px⟩ := mem_filter.mp hx
  have gn : S.card*(g x)^2∣T.card^2*nu S x := by
    apply gain x
    intro y div neq
    by_contra! h
    have c : E.Coprime (g y) := (cx.of_dvd_right (Nat.gcd_dvd_left x.val N)).of_dvd_right div
    have cy : E.Coprime y.val := by
      rw [Nat.coprime_iff_gcd_eq_one]
      apply Nat.eq_one_of_dvd_one
      rw [← c.gcd_eq_one]
      exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd (Nat.gcd_dvd_right _ _)
        ((Nat.gcd_dvd_left _ _).trans eN))
    have v := mini y (mem_filter.mpr ⟨mem_univ _,cy,Nat.pos_of_ne_zero h⟩)
    exact neq (le_antisymm (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (NeZero.pos N)) div) v)
  have gp : 0<g x := Nat.gcd_pos_of_pos_right _ (NeZero.pos N)
  have eg : (g x).Coprime E := (cx.of_dvd_right (Nat.gcd_dvd_left _ _)).symm
  have dv : g x∣r^(a+b) := eg.dvd_of_dvd_mul_left (by rw [← eq];exact Nat.gcd_dvd_right _ _)
  have cq : (r^a*(g x)^2).Coprime (Q^2) :=
    ((co.symm.pow_left a).mul_left ((eg.of_dvd_right (dvd_mul_left Q P)).pow_left 2)).pow_right _
  have dg : r^a*(g x)^2∣(r^b)^2*nu S x := by
    apply cq.dvd_of_dvd_mul_left
    rw [sc,tc,mul_pow, mul_assoc (Q^2),mul_assoc P] at gn
    exact (dvd_mul_left _ P).trans gn
  have sel := take_power rr small gp dv dg
  have low := Nat.le_of_dvd (Nat.mul_pos (pow_pos rr.pos b) px) sel
  let B := univ.image fun u : (ZMod N)ˣ => ↑u*x
  have up : B.card*nu S x<S.card^2 := by
    apply lt_of_le_of_lt (orbit_bound E eN inv x cx)
    rw [pow_two,← card_product]
    apply card_lt_card
    refine ⟨filter_subset _ _,?_⟩
    obtain ⟨z,hz⟩ := hd.1
    intro subset
    have zz : (z,z) ∈ S ×ˢ S := mem_product.mpr ⟨hz,hz⟩
    have h : (z-z).val.Coprime E := (mem_filter.mp (subset zz)).2
    rw [sub_self,ZMod.val_zero,Nat.coprime_zero_left] at h
    exact big.ne' h
  apply Nat.lt_of_mul_lt_mul_left (a:=r^a)
  calc
    r^a*N.totient ≤ r^a*(B.card*g x) := Nat.mul_le_mul_left _ (orbit_size x)
    _ = B.card*(r^a*g x) := by ring
    _ ≤ B.card*(r^b*nu S x) := Nat.mul_le_mul_left _ low
    _ = r^b*(B.card*nu S x) := by ring
    _ < r^b*S.card^2 := Nat.mul_lt_mul_of_pos_left up (pow_pos rr.pos b)
    _ = r^a*(P^2*r^(a+b)) := by rw [sc,pow_add];ring

private lemma phi {p q r e : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r) (lo : 1≤e) :
    (p*q)^2*r^e≤(p^3*q^3*r^e).totient := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le lo
  have x := (Nat.coprime_primes hp hq).mpr pq
  have y := (Nat.coprime_primes hp hr).mpr pr
  have z := (Nat.coprime_primes hq hr).mpr qr
  have two : 2≤(p-1)*(q-1) := by
    have := hp.two_le
    have := hq.two_le
    rcases lt_or_gt_of_ne pq with h|h
    · exact (show 2≤1*2 by decide).trans (Nat.mul_le_mul (by omega) (by omega))
    · exact (show 2≤2*1 by decide).trans (Nat.mul_le_mul (by omega) (by omega))
  have small : r≤(p-1)*(q-1)*(r-1) := by
    exact le_trans (by have := hr.two_le;omega : r≤2*(r-1)) (Nat.mul_le_mul_right _ two)
  rw [Nat.add_comm 1 k, Nat.totient_mul (((y.pow _ _).mul_left (z.pow _ _))),
    Nat.totient_mul (x.pow _ _),Nat.totient_prime_pow_succ hp,
    Nat.totient_prime_pow_succ hq,Nat.totient_prime_pow_succ hr,pow_succ r k]
  convert Nat.mul_le_mul_left ((p*q)^2*r^k) small using 1 <;> ring

theorem solve : ∀ (N p q r e : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p≠q → p≠r → q≠r →
    1 ≤ e → e ≤ 2 → N=p^3*q^3*r^e →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → IsPrimitive S →
    (∀ (u : (ZMod N)ˣ) (z : ZMod N), nu S (↑u*z)=nu S z) →
    ∀ a : ℕ, a ≤ e → S.card≠p*q*r^a := by
  intro N p q r e _ hp hq hr pq pr qr lo hi en S T hd ps inv a ha sc
  have qpos := hq.pos
  have ppos := hp.pos
  have rpos := hr.pos
  have tc : T.card=(p*q)^2*r^(e-a) := by
    apply Nat.eq_of_mul_eq_mul_left hd.1.card_pos
    rw [card_mul_card_eq hd,sc,en]
    calc
      _ = p^3*q^3*(r^a*r^(e-a)) := by rw [← pow_add,Nat.add_sub_of_le ha]
      _ = _ := by ring
  have pp : p∣N := by
    rw [en]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _) _
  have qq : q∣N := by
    rw [en]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _) _
  have big : 1<p*q*(p*q)^2 := by
    have hh := Nat.mul_le_mul hp.two_le hq.two_le
    exact (by decide : 1<2*2*(2*2)^2).trans_le (Nat.mul_le_mul hh (Nat.pow_le_pow_left hh 2))
  have co : (p*q).Coprime r := ((Nat.coprime_primes hp hr).mpr pr).mul_left
    ((Nat.coprime_primes hq hr).mpr qr)
  have w := bound N p q r a (e-a) (p*q) ((p*q)^2) 3 hp hq hr pp qq big
    (by rw [← pow_succ']) (co.pow_left _) (by omega) S T hd ps sc tc inv
  rw [Nat.add_sub_of_le ha,en] at w
  exact w.not_ge (phi hp hq hr pq pr qr lo)

end SparseAxis

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H2 := SparseAxis.solve
