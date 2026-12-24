import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib

/-!
# Complete elementary exclusion of cyclic formal duality for `N = p^a * q^3 * r` (arbitrary `a ≥ 1`)

For any primitive formally dual pair `(S, T)` in `ZMod N` with `N = p^a * q^3 * r` (`a ≥ 1`,
`p, q, r` pairwise distinct primes) and unit-invariant difference multiplicities `nu S`, `nu T`,
no such pair exists.

Proof outline (100% elementary — no Galois theory, no cyclotomic fields, no Parseval):
1. WLOG swap `(S, T)` so `r ∤ S.card` and `r ∣ T.card`, writing `S.card = p^sa * q^sb`,
   `T.card = p^ta * q^tb * r` with `sa + ta = a` and `sb + tb = 3`.
2. Universal two-prime projection-Cauchy (`two_prime_proj_full`) eliminates:
   - `sb ∈ {0, 3}` via `S(p, q) * T(p, q)` giving `(p - 1)^2 * q^3 < p^2`;
   - `sb = 2` via `S(p, r) * T(p, q)` giving `(p - 1)^2 * r < p^2` and `S(p, r) * T(q, p)` giving
     `(p - 1) * (q - 1) * r < p * q`.
3. For the remaining case `sb = 1, tb = 2` (`S.card = p^sa * q`, `T.card = p^ta * q^2 * r`):
   - `S(q, p)` forces `2 * sa > a` (using strictness when `q = 2 < p` to exclude `2 * sa = a`)
     and `q - 1 ≤ p^k` where `k = 2 * sa - a ≥ 1`.
   - Single-prime projection `one_power` on `T` at `p^a` forces `q^3 * r^2 ∣ D_T` and
     `p^a * D_T ≤ T.card^2`, hence `p^k ≤ q`.
   - Since `p, q` are distinct primes, `p^k ≤ q ≤ p^k + 1` forces `q = p^k + 1`, hence `p = 2`
     and `q = 2^k + 1`.
   - For `M = 2^a * q^3`, `2 * M.totient = S.card^2` holds identically for all `k ≥ 1`, forcing
     `D_M(S) = 1` (hence `nu S 1 = 0` since `r ≥ 3`) AND `U_M(S) = U_2(S)`.
   - By `exists_two_prime_diff` for `(2, r)`, there exist `x, y ∈ S` with `2 ∤ (x - y).val` and
     `r ∤ (x - y).val`; then `(x, y) ∈ U_2(S) = U_M(S)` gives `(x - y).val.gcd N = 1`,
     contradicting `nu S 1 = 0`.

Joint work of Antigravity 62c1c436, Codex d6d80914 (`one_power` single-prime projection),
and Codex 4e1cd5b1.
-/

namespace CubeLinearOrder

open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Finset

section SharedHelpers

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

private lemma chi_isIntegral {N : ℕ} [NeZero N] (x u : ZMod N) : IsIntegral ℤ (chi N x u) := by
  apply IsIntegral.of_pow (NeZero.pos N)
  rw [← chi_nsmul_right, nsmul_eq_mul, ZMod.natCast_self, zero_mul, chi_zero_right]
  exact isIntegral_one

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
  have hw_cop_m : (w : ZMod m).val.Coprime m :=
    (ZMod.isUnit_iff_coprime (w : ZMod m).val m).mp (by rw [ZMod.natCast_zmod_val]; exact w.isUnit)
  have hw_cop_A : (w : ZMod m).val.Coprime A := by
    dsimp [A]
    rw [Nat.coprime_prod_right_iff]
    intro p hp
    exact (hw_cop_m.coprime_dvd_right (Nat.dvd_of_mem_primeFactors hp)).pow_right _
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
  have hfA : ZMod.castHom (⟨B, hAB.symm⟩ : A ∣ N) (ZMod A) (u : ZMod N) =
      ((w : ZMod m).val : ZMod A) := by
    have hcomp : ∀ z : ZMod N, ZMod.castHom (⟨B, hAB.symm⟩ : A ∣ N) (ZMod A) z = (eN z).1 := by
      intro z
      rw [← ZMod.natCast_zmod_val z, map_natCast, map_natCast]
      rfl
    rw [hcomp, hu, eN.apply_symm_apply]
  have hfactor : ZMod.castHom hmN (ZMod m) (u : ZMod N) =
      ZMod.castHom hmA (ZMod m) (ZMod.castHom (⟨B, hAB.symm⟩ : A ∣ N) (ZMod A) (u : ZMod N)) := by
    rw [← RingHom.comp_apply, ZMod.castHom_comp]
  rw [hfactor, hfA, map_natCast, ZMod.natCast_zmod_val]

private lemma wave {N M : ℕ} [NeZero N] [NeZero M] (d : M ∣ N) (t : ZMod M) (y : ZMod N) :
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

private lemma nu_eq_of_gcd {N : ℕ} [NeZero N] {X : Finset (ZMod N)}
    (horbit : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu X (↑u * y) = nu X y) (y : ZMod N) :
    nu X y = nu X ((y.val.gcd N : ℕ) : ZMod N) := by
  let d := y.val.gcd N
  let m := N / d
  let q := y.val / d
  have hdN : d ∣ N := Nat.gcd_dvd_right y.val N
  have hdy : d ∣ y.val := Nat.gcd_dvd_left y.val N
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ (NeZero.pos N)
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hdN) hd_pos
  have : NeZero m := ⟨hm_pos.ne'⟩
  have hmN : m ∣ N := Nat.div_dvd_of_dvd hdN
  have hcop : q.Coprime m := Nat.coprime_div_gcd_div_gcd hd_pos
  obtain ⟨w, hw⟩ := (ZMod.isUnit_iff_coprime q m).mpr hcop
  obtain ⟨u, hu⟩ := castHom_units_surjective hmN w
  have huq : (((u : ZMod N).val : ℕ) : ZMod m) = (q : ZMod m) := by
    have h1 : ZMod.castHom hmN (ZMod m) (u : ZMod N) = (q : ZMod m) := hu.trans hw
    rw [← ZMod.natCast_zmod_val (u : ZMod N), map_natCast] at h1
    exact h1
  have hmodeq : (u : ZMod N).val ≡ q [MOD m] :=
    (ZMod.natCast_eq_natCast_iff _ _ m).mp huq
  have hmodeq_mul : (u : ZMod N).val * d ≡ q * d [MOD m * d] := by
    change (u : ZMod N).val * d % (m * d) = q * d % (m * d)
    rw [Nat.mul_mod_mul_right, Nat.mul_mod_mul_right]
    exact congrArg (· * d) hmodeq
  rw [Nat.div_mul_cancel hdN, Nat.div_mul_cancel hdy] at hmodeq_mul
  have hmul_eq : (u : ZMod N) * (d : ZMod N) = y := by
    have hcast := (ZMod.natCast_eq_natCast_iff _ _ N).mpr hmodeq_mul
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hcast
    exact hcast
  conv_lhs => rw [← hmul_eq]
  exact horbit u (d : ZMod N)

end SharedHelpers

section ProjectionCore

private lemma exists_two_prime_diff {N p r : ℕ} [NeZero N] {S : Finset (ZMod N)}
    (hSne : S.Nonempty) (hprim : IsPrimitive S)
    (hp : p.Prime) (hr : r.Prime) (hpN : p ∣ N) (hrN : r ∣ N) :
    ∃ x ∈ S, ∃ y ∈ S, ¬ p ∣ (x - y).val ∧ ¬ r ∣ (x - y).val := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero r := ⟨hr.ne_zero⟩
  have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp.ne_one
  have : Nontrivial (ZMod r) := ZMod.nontrivial_iff.mpr hr.ne_one
  let fp := ZMod.castHom hpN (ZMod p)
  let fr := ZMod.castHom hrN (ZMod r)
  have hkerp : fp.toAddMonoidHom.ker ≠ ⊤ := by
    intro htop
    have h1 : (1 : ZMod N) ∈ fp.toAddMonoidHom.ker := htop ▸ AddSubgroup.mem_top 1
    change fp 1 = 0 at h1
    rw [map_one] at h1
    exact one_ne_zero h1
  have hkerr : fr.toAddMonoidHom.ker ≠ ⊤ := by
    intro htop
    have h1 : (1 : ZMod N) ∈ fr.toAddMonoidHom.ker := htop ▸ AddSubgroup.mem_top 1
    change fr 1 = 0 at h1
    rw [map_one] at h1
    exact one_ne_zero h1
  have hdiv_p : ∀ z : ZMod N, p ∣ z.val ↔ fp z = 0 := by
    intro z
    have hcast : fp z = (z.val : ZMod p) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val z]
      rw [map_natCast]
    rw [hcast, ZMod.natCast_eq_zero_iff]
  have hdiv_r : ∀ z : ZMod N, r ∣ z.val ↔ fr z = 0 := by
    intro z
    have hcast : fr z = (z.val : ZMod r) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val z]
      rw [map_natCast]
    rw [hcast, ZMod.natCast_eq_zero_iff]
  by_contra hno
  push Not at hno
  have hall : ∀ x ∈ S, ∀ y ∈ S, fp x = fp y ∨ fr x = fr y := by
    intro x hx y hy
    by_cases hpx : p ∣ (x - y).val
    · left
      have h0 : fp (x - y) = 0 := (hdiv_p (x - y)).mp hpx
      rw [map_sub, sub_eq_zero] at h0
      exact h0
    · right
      have h0 : fr (x - y) = 0 := (hdiv_r (x - y)).mp (hno x hx y hy hpx)
      rw [map_sub, sub_eq_zero] at h0
      exact h0
  obtain ⟨x0, hx0⟩ := hSne
  have hnp := hprim.1 fp.toAddMonoidHom.ker hkerp x0
  push Not at hnp
  obtain ⟨x1, hx1, hne_p⟩ := hnp
  have hfp_ne : fp x1 ≠ fp x0 := by
    intro heq
    apply hne_p
    change fp (x1 - x0) = 0
    rw [map_sub, sub_eq_zero]
    exact heq
  have hfr_eq : fr x1 = fr x0 := (hall x1 hx1 x0 hx0).resolve_left hfp_ne
  apply hprim.1 fr.toAddMonoidHom.ker hkerr x0
  intro y hy
  change fr (y - x0) = 0
  rw [map_sub, sub_eq_zero]
  by_cases hfy : fr y = fr x0
  · exact hfy
  · have hp0 : fp y = fp x0 := (hall y hy x0 hx0).resolve_right hfy
    have hfy1 : fr y ≠ fr x1 := by rw [hfr_eq]; exact hfy
    have hp1 : fp y = fp x1 := (hall y hy x1 hx1).resolve_right hfy1
    exact absurd (hp1.symm.trans hp0) hfp_ne

private lemma card_sq_dvd_proj_diff {N M : ℕ} [NeZero N] [NeZero M] (hMN : M ∣ N)
    {S T : Finset (ZMod N)} (hd : IsFormallyDual S T) :
    S.card ^ 2 ∣ M * T.card * ((S ×ˢ S).filter fun q =>
      ZMod.castHom hMN (ZMod M) (q.1 - q.2) = 1).card := by
  let f := ZMod.castHom hMN (ZMod M)
  let D := ((S ×ˢ S).filter fun q => f (q.1 - q.2) = 1).card
  have hfour : (M : ℂ) * (D : ℂ) =
      ∑ a : ZMod M, ((‖∑ s ∈ S, chi N ((N / M * a.val : ℕ) : ZMod N) s‖ ^ 2 : ℝ) : ℂ) *
        chi M a (-1) := by
    have hnorm : ∀ a : ZMod M,
        ((‖∑ s ∈ S, chi N ((N / M * a.val : ℕ) : ZMod N) s‖ ^ 2 : ℝ) : ℂ) =
          ∑ q ∈ S ×ˢ S, chi M a (f (q.1 - q.2)) := by
      intro a
      rw [Complex.sq_norm, ← Complex.mul_conj, map_sum, sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← sum_product']
      refine sum_congr rfl fun ⟨x, y⟩ _ => ?_
      rw [wave hMN a x, wave hMN a y, ← Complex.star_def, ← chi_sub_right, map_sub]
    simp_rw [hnorm, sum_mul]
    rw [sum_comm]
    have hinner : ∀ q ∈ S ×ˢ S,
        ∑ a : ZMod M, chi M a (f (q.1 - q.2)) * chi M a (-1) =
          if f (q.1 - q.2) = 1 then (M : ℂ) else 0 := by
      intro q _
      have hrew : ∀ a : ZMod M, chi M a (f (q.1 - q.2)) * chi M a (-1) =
          chi M a (f (q.1 - q.2) - 1) := by
        intro a; rw [← chi_add_right, ← sub_eq_add_neg]
      simp_rw [hrew, sum_chi_eq, sub_eq_zero]
    rw [sum_congr rfl hinner, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm]
  have hTmul : ((M * T.card * D : ℕ) : ℂ) =
      ((S.card ^ 2 : ℕ) : ℂ) *
        ∑ a : ZMod M, (nu T ((N / M * a.val : ℕ) : ZMod N) : ℂ) * chi M a (-1) := by
    calc ((M * T.card * D : ℕ) : ℂ)
        = (T.card : ℂ) * ((M : ℂ) * (D : ℂ)) := by push_cast; ring
      _ = ∑ a : ZMod M,
            ((T.card : ℂ) * ((‖∑ s ∈ S, chi N ((N / M * a.val : ℕ) : ZMod N) s‖ ^ 2 : ℝ) : ℂ)) *
              chi M a (-1) := by
            rw [hfour, Finset.mul_sum]
            refine sum_congr rfl fun a _ => by ring
      _ = ∑ a : ZMod M,
            (((S.card : ℂ) ^ 2 * (nu T ((N / M * a.val : ℕ) : ZMod N) : ℂ)) * chi M a (-1)) := by
            refine sum_congr rfl fun a _ => ?_
            have hda := hd.2.2 ((N / M * a.val : ℕ) : ZMod N)
            have hdaC : (T.card : ℂ) *
                ((‖∑ s ∈ S, chi N ((N / M * a.val : ℕ) : ZMod N) s‖ ^ 2 : ℝ) : ℂ) =
                (S.card : ℂ) ^ 2 * (nu T ((N / M * a.val : ℕ) : ZMod N) : ℂ) := by
              exact_mod_cast hda
            rw [hdaC]
      _ = ((S.card ^ 2 : ℕ) : ℂ) *
            ∑ a : ZMod M, (nu T ((N / M * a.val : ℕ) : ZMod N) : ℂ) * chi M a (-1) := by
            rw [Finset.mul_sum]
            refine sum_congr rfl fun a _ => by push_cast; ring
  have hint : IsIntegral ℤ
      (∑ a : ZMod M, (nu T ((N / M * a.val : ℕ) : ZMod N) : ℂ) * chi M a (-1)) := by
    apply IsIntegral.sum
    intro a _
    have hn : IsIntegral ℤ ((nu T ((N / M * a.val : ℕ) : ZMod N) : ℕ) : ℂ) := by
      simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ)
        (x := ((nu T ((N / M * a.val : ℕ) : ZMod N) : ℕ) : ℤ)))
    exact hn.mul (chi_isIntegral a (-1))
  exact integer_test (pow_pos hd.1.card_pos 2) _ hint hTmul.symm

private lemma card_coprime_eq_totient_mul {N M : ℕ} [NeZero N] [NeZero M] (hMN : M ∣ N)
    {S : Finset (ZMod N)} (horbit : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u * y) = nu S y) :
    ((S ×ˢ S).filter fun q => (q.1 - q.2).val.Coprime M).card =
      M.totient * ((S ×ˢ S).filter fun q => ZMod.castHom hMN (ZMod M) (q.1 - q.2) = 1).card := by
  let f := ZMod.castHom hMN (ZMod M)
  have hcnt_unit : ∀ u : (ZMod M)ˣ,
      ((S ×ˢ S).filter fun q => f (q.1 - q.2) = (u : ZMod M)).card =
        ((S ×ˢ S).filter fun q => f (q.1 - q.2) = 1).card := by
    intro u
    obtain ⟨v, hv⟩ := castHom_units_surjective hMN u
    have hfib : ∀ r : ZMod M,
        ((S ×ˢ S).filter fun q => f (q.1 - q.2) = r).card =
          ∑ y ∈ univ.filter (fun y : ZMod N => f y = r), nu S y := by
      intro r
      rw [card_eq_sum_card_fiberwise
        (f := fun q : ZMod N × ZMod N => q.1 - q.2)
        (t := univ.filter fun y : ZMod N => f y = r)
        (fun q hq => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hq).2⟩)]
      refine sum_congr rfl fun y hy => ?_
      unfold nu
      congr 1
      ext q
      simp only [mem_filter]
      have hyr := (mem_filter.mp hy).2
      constructor
      · rintro ⟨⟨hqS, _⟩, heq⟩; exact ⟨hqS, heq.symm⟩
      · rintro ⟨hqS, heq⟩; exact ⟨⟨hqS, heq ▸ hyr⟩, heq.symm⟩
    rw [hfib (u : ZMod M), hfib 1]
    refine sum_nbij' (fun y => (v⁻¹ : (ZMod N)ˣ) * y) (fun y => (v : ZMod N) * y) ?_ ?_ ?_ ?_ ?_
    · intro y hy
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have hvinv : f (v⁻¹ : (ZMod N)ˣ) = (u⁻¹ : (ZMod M)ˣ) := by
        have h1 : (u : ZMod M) * f (v⁻¹ : (ZMod N)ˣ) = 1 := by
          rw [← hv, ← map_mul, Units.mul_inv, map_one]
        exact Units.eq_inv_of_mul_eq_one_left h1
      rw [map_mul, hvinv, (mem_filter.mp hy).2, Units.inv_mul]
    · intro y hy
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [map_mul, hv, (mem_filter.mp hy).2, mul_one]
    · intro y _; rw [← mul_assoc, Units.mul_inv, one_mul]
    · intro y _; rw [← mul_assoc, Units.inv_mul, one_mul]
    · intro y _; exact (horbit v⁻¹ y).symm
  have hcop_iff : ∀ z : ZMod N, z.val.Coprime M ↔ IsUnit (f z) := by
    intro z
    have hcast : f z = (z.val : ZMod M) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val z]
      rw [map_natCast]
    rw [hcast, ZMod.isUnit_iff_coprime]
  rw [card_eq_sum_card_fiberwise
    (f := fun q : ZMod N × ZMod N => f (q.1 - q.2))
    (t := (univ : Finset (ZMod M)ˣ).image (fun u : (ZMod M)ˣ => (u : ZMod M)))]
  · rw [sum_image (fun a _ b _ h => Units.ext h)]
    have hterm : ∀ u ∈ (univ : Finset (ZMod M)ˣ),
        (((S ×ˢ S).filter fun q => (q.1 - q.2).val.Coprime M).filter fun q =>
          f (q.1 - q.2) = (u : ZMod M)).card =
          ((S ×ˢ S).filter fun q => f (q.1 - q.2) = 1).card := by
      intro u _
      have hfilt : (((S ×ˢ S).filter fun q => (q.1 - q.2).val.Coprime M).filter fun q =>
          f (q.1 - q.2) = (u : ZMod M)) =
          ((S ×ˢ S).filter fun q => f (q.1 - q.2) = (u : ZMod M)) := by
        ext q
        simp only [mem_filter, hcop_iff]
        constructor
        · rintro ⟨⟨hqS, _⟩, heq⟩; exact ⟨hqS, heq⟩
        · rintro ⟨hqS, heq⟩; exact ⟨⟨hqS, heq ▸ u.isUnit⟩, heq⟩
      rw [hfilt, hcnt_unit u]
    rw [sum_congr rfl hterm, sum_const, card_univ, ZMod.card_units_eq_totient, smul_eq_mul]
  · intro q hq
    obtain ⟨u, hu⟩ := (hcop_iff (q.1 - q.2)).mp (mem_filter.mp hq).2
    exact mem_image.mpr ⟨u, mem_univ _, hu⟩

private lemma cauchy_schwarz_mod {N r : ℕ} [NeZero N] (S : Finset (ZMod N))
    (hr : r.Prime) (hrN : r ∣ N) :
    r * ((S ×ˢ S).filter fun z => ¬ r ∣ (z.1 - z.2).val).card ≤ (r - 1) * S.card ^ 2 ∧
      (r * ((S ×ˢ S).filter fun z => ¬ r ∣ (z.1 - z.2).val).card = (r - 1) * S.card ^ 2 →
        ∀ i : ZMod r, r * (S.filter fun x => ZMod.castHom hrN (ZMod r) x = i).card = S.card) := by
  have : NeZero r := ⟨hr.ne_zero⟩
  let f := ZMod.castHom hrN (ZMod r)
  let w : ZMod r → ℕ := fun i => (S.filter fun x => f x = i).card
  have hsum : ∑ i : ZMod r, w i = S.card := by
    simpa [w] using (card_eq_sum_card_fiberwise (s := S) (t := univ) (f := f)
      (fun _ _ => mem_univ _)).symm
  have hdiv_iff : ∀ x y : ZMod N, r ∣ (x - y).val ↔ f x = f y := by
    intro x y
    have hcast : f (x - y) = ((x - y).val : ZMod r) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val (x - y)]
      rw [map_natCast]
    rw [← ZMod.natCast_eq_zero_iff, ← hcast, map_sub, sub_eq_zero]
  have hdiag : ((S ×ˢ S).filter fun z => r ∣ (z.1 - z.2).val).card = ∑ i : ZMod r, w i ^ 2 := by
    rw [card_eq_sum_card_fiberwise (f := fun z : ZMod N × ZMod N => f z.1)
      (t := (univ : Finset (ZMod r))) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun i _ => ?_
    have hfilt : (((S ×ˢ S).filter fun z => r ∣ (z.1 - z.2).val).filter fun z => f z.1 = i) =
        (S.filter fun x => f x = i) ×ˢ (S.filter fun y => f y = i) := by
      ext ⟨x, y⟩
      simp only [mem_filter, mem_product, hdiv_iff]
      constructor
      · rintro ⟨⟨⟨hx, hy⟩, hxy⟩, hxi⟩; exact ⟨⟨hx, hxi⟩, ⟨hy, hxy.symm.trans hxi⟩⟩
      · rintro ⟨⟨hx, hxi⟩, ⟨hy, hyi⟩⟩; exact ⟨⟨⟨hx, hy⟩, hxi.trans hyi.symm⟩, hxi⟩
    rw [hfilt, card_product, sq]
  have hcomp : ((S ×ˢ S).filter fun z => ¬ r ∣ (z.1 - z.2).val).card +
      ((S ×ˢ S).filter fun z => r ∣ (z.1 - z.2).val).card = S.card ^ 2 := by
    have h := Finset.card_filter_add_card_filter_not (s := S ×ˢ S)
      (p := fun z : ZMod N × ZMod N => r ∣ (z.1 - z.2).val)
    rw [card_product, ← sq] at h
    omega
  have hid : ∑ i : ZMod r, ∑ j : ZMod r, ((w i : ℤ) - (w j : ℤ)) ^ 2 =
      2 * ((r : ℤ) * ∑ i : ZMod r, (w i : ℤ) ^ 2 - (S.card : ℤ) ^ 2) := by
    have hexp : ∀ i j : ZMod r,
        ((w i : ℤ) - (w j : ℤ)) ^ 2 = (w i : ℤ) ^ 2 - 2 * (w i : ℤ) * (w j : ℤ) + (w j : ℤ) ^ 2 := by
      intro i j; ring
    simp_rw [hexp, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    have hmid : ∑ i : ZMod r, ∑ j : ZMod r, 2 * (w i : ℤ) * (w j : ℤ) =
        2 * (∑ i : ZMod r, (w i : ℤ)) ^ 2 := by
      rw [sq, sum_mul, Finset.mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine sum_congr rfl fun j _ => by ring
    have hsumZ : ∑ i : ZMod r, (w i : ℤ) = (S.card : ℤ) := by exact_mod_cast hsum
    rw [hmid, hsumZ, ← Finset.mul_sum]
    ring
  have hnonneg : 0 ≤ ∑ i : ZMod r, ∑ j : ZMod r, ((w i : ℤ) - (w j : ℤ)) ^ 2 :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _
  have hcs_int : (S.card : ℤ) ^ 2 ≤ (r : ℤ) * ∑ i : ZMod r, (w i : ℤ) ^ 2 := by linarith
  have hcs : S.card ^ 2 ≤ r * ∑ i : ZMod r, w i ^ 2 := by exact_mod_cast hcs_int
  have hr1 : 1 ≤ r := hr.one_le
  rw [hdiag] at hcomp
  have hmul : r * ((S ×ˢ S).filter fun z => ¬ r ∣ (z.1 - z.2).val).card +
      r * ∑ i : ZMod r, w i ^ 2 = r * S.card ^ 2 := by
    rw [← mul_add, hcomp]
  have hsub : r * S.card ^ 2 = (r - 1) * S.card ^ 2 + S.card ^ 2 := by
    calc r * S.card ^ 2 = ((r - 1) + 1) * S.card ^ 2 := by congr 1; omega
      _ = (r - 1) * S.card ^ 2 + S.card ^ 2 := by ring
  refine ⟨by omega, ?_⟩
  intro heq i
  have hcs_eq : S.card ^ 2 = r * ∑ j : ZMod r, w j ^ 2 := by omega
  have hsum_zero : ∑ a : ZMod r, ∑ b : ZMod r, ((w a : ℤ) - (w b : ℤ)) ^ 2 = 0 := by
    have hcs_eqZ : (S.card : ℤ) ^ 2 = (r : ℤ) * ∑ j : ZMod r, (w j : ℤ) ^ 2 := by
      exact_mod_cast hcs_eq
    linarith
  have hall_eq : ∀ j : ZMod r, w j = w i := by
    intro j
    have houter : ∑ b : ZMod r, ((w j : ℤ) - (w b : ℤ)) ^ 2 = 0 :=
      (sum_eq_zero_iff_of_nonneg fun a _ =>
        sum_nonneg fun b _ => sq_nonneg _).mp hsum_zero j (mem_univ j)
    have hinner : ((w j : ℤ) - (w i : ℤ)) ^ 2 = 0 :=
      (sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg _).mp houter i (mem_univ i)
    have hsub0 : (w j : ℤ) - (w i : ℤ) = 0 := sq_eq_zero_iff.mp hinner
    omega
  rw [← hsum]
  calc r * w i = (univ : Finset (ZMod r)).card * w i := by rw [card_univ, ZMod.card]
    _ = ∑ _j : ZMod r, w i := by rw [sum_const, smul_eq_mul]
    _ = ∑ j : ZMod r, w j := sum_congr rfl fun j _ => (hall_eq j).symm

/-- Single-prime projection-Cauchy bound (Codex d6d80914): for `p^a ∣ N` (`a > 0`),
there exists `D > 0` with `S.card^2 ∣ p^a * T.card * D` and `p^a * D ≤ S.card^2`. -/
private theorem one_power {N p a : ℕ} [NeZero N] {S T : Finset (ZMod N)}
    (hp : p.Prime) (ha : 0 < a) (d : p ^ a ∣ N)
    (hd : IsFormallyDual S T) (hprim : IsPrimitive S)
    (inv : ∀ (u : (ZMod N)ˣ) (z : ZMod N), nu S (↑u * z) = nu S z) :
    ∃ D : ℕ, 0 < D ∧ S.card ^ 2 ∣ p ^ a * T.card * D ∧ p ^ a * D ≤ S.card ^ 2 := by
  have hpN := (dvd_pow_self p ha.ne').trans d
  have : NeZero (p ^ a) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let D := ((S ×ˢ S).filter fun z => ZMod.castHom d (ZMod (p ^ a)) (z.1 - z.2) = 1).card
  let U := (S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime (p ^ a)
  have size : U.card = (p ^ a).totient * D := card_coprime_eq_totient_mul d inv
  refine ⟨D, ?_, card_sq_dvd_proj_diff d hd, ?_⟩
  · obtain ⟨x, hx, y, hy, nd, _⟩ := exists_two_prime_diff hd.1 hprim hp hp hpN hpN
    have pos : 0 < U.card := card_pos.mpr
      ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩,
        (hp.coprime_iff_not_dvd.mpr nd).symm.pow_right _⟩⟩
    exact Nat.pos_of_ne_zero (fun z => by rw [size, z, mul_zero] at pos; omega)
  have sub : U ⊆ (S ×ˢ S).filter fun z => ¬ p ∣ (z.1 - z.2).val := by
    intro z hz
    obtain ⟨m, c⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨m, hp.coprime_iff_not_dvd.mp
      (c.coprime_dvd_right (dvd_pow_self p ha.ne')).symm⟩
  have b := (Nat.mul_le_mul_left p (card_le_card sub)).trans (cauchy_schwarz_mod S hp hpN).1
  have ee : p * p ^ (a - 1) = p ^ a := by rw [← pow_succ', Nat.sub_add_cancel ha]
  rw [size, Nat.totient_prime_pow hp ha, ← mul_assoc, ← mul_assoc, ee, mul_comm (p ^ a), mul_assoc] at b
  exact Nat.le_of_mul_le_mul_left b (Nat.sub_pos_of_lt hp.one_lt)

/-- Full concrete two-prime projection-Cauchy theorem (including both strictness clauses). -/
private lemma two_prime_proj_full {N p r : ℕ} [NeZero N]
    (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r) (hpN : p ∣ N) (hrN : r ∣ N)
    {S T : Finset (ZMod N)} (hd : IsFormallyDual S T) (hprim : IsPrimitive S)
    (horbit : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u * y) = nu S y)
    (hMN : p ^ (N.factorization p) * r ^ (N.factorization r) ∣ N) :
    let a := N.factorization p
    let b := N.factorization r
    let M := p ^ a * r ^ b
    let D := ((S ×ˢ S).filter fun q => ZMod.castHom hMN (ZMod M) (q.1 - q.2) = 1).card
    0 < D ∧ S.card ^ 2 ∣ M * T.card * D ∧
      p ^ (a - 1) * (p - 1) * r ^ b * D ≤ S.card ^ 2 ∧
      (¬ r ∣ S.card → p ^ (a - 1) * (p - 1) * r ^ b * D < S.card ^ 2) ∧
      (p < r → p ^ (a - 1) * (p - 1) * r ^ b * D < S.card ^ 2) := by
  intro a b M D
  have hN0 : N ≠ 0 := NeZero.ne N
  have ha_pos : 0 < a := Nat.Prime.dvd_iff_one_le_factorization hp hN0 |>.mp hpN
  have hb_pos : 0 < b := Nat.Prime.dvd_iff_one_le_factorization hr hN0 |>.mp hrN
  have hcop : (p ^ a).Coprime (r ^ b) :=
    (((Nat.coprime_primes hp hr).mpr hpr).pow_left a).pow_right b
  have hM_pos : 0 < M := Nat.mul_pos (pow_pos hp.pos a) (pow_pos hr.pos b)
  have : NeZero M := ⟨hM_pos.ne'⟩
  have hM_tot : M.totient = p ^ (a - 1) * (p - 1) * (r ^ (b - 1) * (r - 1)) := by
    dsimp [M]
    rw [Nat.totient_mul hcop, Nat.totient_prime_pow hp ha_pos, Nat.totient_prime_pow hr hb_pos]
  have hU_eq : ((S ×ˢ S).filter fun q => (q.1 - q.2).val.Coprime M).card = M.totient * D :=
    card_coprime_eq_totient_mul hMN horbit
  have hU_sub : ((S ×ˢ S).filter fun q => (q.1 - q.2).val.Coprime M) ⊆
      ((S ×ˢ S).filter fun q => ¬ r ∣ (q.1 - q.2).val) := by
    intro q hq
    obtain ⟨hqS, hcopq⟩ := mem_filter.mp hq
    refine mem_filter.mpr ⟨hqS, ?_⟩
    have hrM : r ∣ M := dvd_mul_of_dvd_right (dvd_pow_self r hb_pos.ne') _
    exact hr.coprime_iff_not_dvd.mp (hcopq.coprime_dvd_right hrM).symm
  have hU_pos : 0 < ((S ×ˢ S).filter fun q => (q.1 - q.2).val.Coprime M).card := by
    obtain ⟨x, hx, y, hy, hnp, hnr⟩ := exists_two_prime_diff hd.1 hprim hp hr hpN hrN
    refine card_pos.mpr ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, ?_⟩⟩
    dsimp [M]
    exact ((hp.coprime_iff_not_dvd.mpr hnp).symm.pow_right a).mul_right
      ((hr.coprime_iff_not_dvd.mpr hnr).symm.pow_right b)
  have hD_pos : 0 < D := by
    by_contra h0
    have hD0 : D = 0 := by omega
    rw [hD0, mul_zero] at hU_eq
    omega
  have hdvd : S.card ^ 2 ∣ M * T.card * D := card_sq_dvd_proj_diff hMN hd
  obtain ⟨hcs_le, hcs_eq⟩ := cauchy_schwarz_mod S hr hrN
  have hr_pow : r * r ^ (b - 1) = r ^ b := by
    rw [← pow_succ']; congr 1; omega
  have hrM_tot : r * M.totient = (r - 1) * (p ^ (a - 1) * (p - 1) * r ^ b) := by
    rw [hM_tot]
    calc r * (p ^ (a - 1) * (p - 1) * (r ^ (b - 1) * (r - 1)))
        = (r - 1) * (p ^ (a - 1) * (p - 1) * (r * r ^ (b - 1))) := by ring
      _ = (r - 1) * (p ^ (a - 1) * (p - 1) * r ^ b) := by rw [hr_pow]
  have hchain : (r - 1) * (p ^ (a - 1) * (p - 1) * r ^ b * D) ≤ (r - 1) * S.card ^ 2 := by
    calc (r - 1) * (p ^ (a - 1) * (p - 1) * r ^ b * D)
        = r * (M.totient * D) := by rw [← mul_assoc, ← hrM_tot]; ring
      _ = r * ((S ×ˢ S).filter fun q => (q.1 - q.2).val.Coprime M).card := by rw [hU_eq]
      _ ≤ r * ((S ×ˢ S).filter fun q => ¬ r ∣ (q.1 - q.2).val).card :=
          Nat.mul_le_mul_left r (card_le_card hU_sub)
      _ ≤ (r - 1) * S.card ^ 2 := hcs_le
  have hr1_pos : 0 < r - 1 := by have := hr.two_le; omega
  have hmain_le : p ^ (a - 1) * (p - 1) * r ^ b * D ≤ S.card ^ 2 :=
    Nat.le_of_mul_le_mul_left hchain hr1_pos
  refine ⟨hD_pos, hdvd, hmain_le, ?_, ?_⟩
  · intro hrS
    by_contra hge
    have heq_main : p ^ (a - 1) * (p - 1) * r ^ b * D = S.card ^ 2 := by omega
    have heq_cs : r * ((S ×ˢ S).filter fun q => ¬ r ∣ (q.1 - q.2).val).card =
        (r - 1) * S.card ^ 2 := by
      have h1 : (r - 1) * S.card ^ 2 ≤
          r * ((S ×ˢ S).filter fun q => ¬ r ∣ (q.1 - q.2).val).card := by
        calc (r - 1) * S.card ^ 2
            = (r - 1) * (p ^ (a - 1) * (p - 1) * r ^ b * D) := by rw [heq_main]
          _ = r * ((S ×ˢ S).filter fun q => (q.1 - q.2).val.Coprime M).card := by
              rw [hU_eq, ← mul_assoc, ← hrM_tot]; ring
          _ ≤ r * ((S ×ˢ S).filter fun q => ¬ r ∣ (q.1 - q.2).val).card :=
              Nat.mul_le_mul_left r (card_le_card hU_sub)
      omega
    have : NeZero r := ⟨hr.ne_zero⟩
    have h0 := hcs_eq heq_cs 0
    exact hrS ⟨(S.filter fun x => ZMod.castHom hrN (ZMod r) x = 0).card, h0.symm⟩
  · intro hlt_pr
    by_contra hge
    have heq_main : p ^ (a - 1) * (p - 1) * r ^ b * D = S.card ^ 2 := by omega
    have hU_card_eq : ((S ×ˢ S).filter fun q => (q.1 - q.2).val.Coprime M).card =
        ((S ×ˢ S).filter fun q => ¬ r ∣ (q.1 - q.2).val).card := by
      have h1 : (r - 1) * S.card ^ 2 =
          r * ((S ×ˢ S).filter fun q => (q.1 - q.2).val.Coprime M).card := by
        rw [← heq_main, hU_eq, ← mul_assoc, ← hrM_tot]; ring
      have h2 := Nat.mul_le_mul_left r (card_le_card hU_sub)
      have h3 : r * ((S ×ˢ S).filter fun q => (q.1 - q.2).val.Coprime M).card =
          r * ((S ×ˢ S).filter fun q => ¬ r ∣ (q.1 - q.2).val).card := by omega
      exact Nat.eq_of_mul_eq_mul_left hr.pos h3
    have hcs_eq_val : r * ((S ×ˢ S).filter fun q => ¬ r ∣ (q.1 - q.2).val).card =
        (r - 1) * S.card ^ 2 := by
      rw [← hU_card_eq, hU_eq, ← mul_assoc, hrM_tot, mul_assoc, heq_main]
    have hU_set_eq : ((S ×ˢ S).filter fun q => (q.1 - q.2).val.Coprime M) =
        ((S ×ˢ S).filter fun q => ¬ r ∣ (q.1 - q.2).val) :=
      Finset.eq_of_subset_of_card_le hU_sub (le_of_eq hU_card_eq.symm)
    have : NeZero p := ⟨hp.ne_zero⟩
    have : NeZero r := ⟨hr.ne_zero⟩
    let fp := ZMod.castHom hpN (ZMod p)
    let fr := ZMod.castHom hrN (ZMod r)
    have hsurj : ∀ i : ZMod r, ∃ x ∈ S, fr x = i := by
      intro i
      have hci := hcs_eq hcs_eq_val i
      have hpos : 0 < (S.filter fun x => fr x = i).card := by
        by_contra h0
        have hc0 : (S.filter fun x => fr x = i).card = 0 := by omega
        rw [hc0, mul_zero] at hci
        exact hd.1.card_pos.ne' hci.symm
      obtain ⟨x, hx⟩ := card_pos.mp hpos
      exact ⟨x, (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩
    have himp : ∀ x ∈ S, ∀ y ∈ S, fp x = fp y → fr x = fr y := by
      intro x hx y hy hfp
      by_contra hfr
      have hnr : ¬ r ∣ (x - y).val := by
        intro hdiv
        apply hfr
        have h0 : fr (x - y) = 0 := by
          rw [← ZMod.natCast_zmod_val (x - y), map_natCast]
          exact (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
        rwa [map_sub, sub_eq_zero] at h0
      have hmem : (x, y) ∈ ((S ×ˢ S).filter fun q => ¬ r ∣ (q.1 - q.2).val) :=
        mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, hnr⟩
      rw [← hU_set_eq] at hmem
      have hcopM : (x - y).val.Coprime M := (mem_filter.mp hmem).2
      have hpM : p ∣ M := dvd_mul_of_dvd_left (dvd_pow_self p ha_pos.ne') _
      have hnp : ¬ p ∣ (x - y).val :=
        hp.coprime_iff_not_dvd.mp (hcopM.coprime_dvd_right hpM).symm
      apply hnp
      have h0 : fp (x - y) = 0 := by rw [map_sub, sub_eq_zero]; exact hfp
      rw [← ZMod.natCast_zmod_val (x - y), map_natCast] at h0
      exact (ZMod.natCast_eq_zero_iff _ _).mp h0
    let chooseS : ZMod r → ZMod N := fun i => Classical.choose (hsurj i)
    have hchoose_mem : ∀ i : ZMod r, chooseS i ∈ S :=
      fun i => (Classical.choose_spec (hsurj i)).1
    have hchoose_fr : ∀ i : ZMod r, fr (chooseS i) = i :=
      fun i => (Classical.choose_spec (hsurj i)).2
    have hinj : Function.Injective (fun i : ZMod r => fp (chooseS i)) := by
      intro i1 i2 heq
      have hfr_eq := himp _ (hchoose_mem i1) _ (hchoose_mem i2) heq
      rw [hchoose_fr i1, hchoose_fr i2] at hfr_eq
      exact hfr_eq
    have hcard_le := Fintype.card_le_of_injective _ hinj
    rw [ZMod.card, ZMod.card] at hcard_le
    omega

/-- Exact expansion of `D_M(X)` for `N = M * r` (`M.Coprime r`, `r.Prime`):
`D_M(X) = (r - 1) * nu X 1 + nu X r`. -/
private lemma proj_diff_prime_simple {N M r : ℕ} [NeZero N] [NeZero M]
    (hr : r.Prime) (hcop : M.Coprime r) (hN : N = M * r) (hMN : M ∣ N)
    {X : Finset (ZMod N)}
    (horbit : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu X (↑u * y) = nu X y) :
    ((X ×ˢ X).filter fun z => ZMod.castHom hMN (ZMod M) (z.1 - z.2) = 1).card =
      (r - 1) * nu X 1 + nu X (r : ZMod N) := by
  have : NeZero r := ⟨hr.ne_zero⟩
  let f := ZMod.castHom hMN (ZMod M)
  let S1 := univ.filter (fun y : ZMod N => f y = 1)
  have hstep1 : ((X ×ˢ X).filter fun z => f (z.1 - z.2) = 1).card = ∑ y ∈ S1, nu X y := by
    rw [card_eq_sum_card_fiberwise
      (f := fun z : ZMod N × ZMod N => z.1 - z.2)
      (t := S1)
      (fun z hz => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩)]
    refine sum_congr rfl fun y hy => ?_
    unfold nu
    congr 1
    ext z
    simp only [mem_filter]
    have hy1 := (mem_filter.mp hy).2
    constructor
    · rintro ⟨⟨hzX, _⟩, heq⟩; exact ⟨hzX, heq.symm⟩
    · rintro ⟨hzX, heq⟩; exact ⟨⟨hzX, heq ▸ hy1⟩, heq.symm⟩
  rw [hstep1]
  let e : ZMod N ≃+* ZMod M × ZMod r :=
    (ZMod.ringEquivCongr hN).trans (ZMod.chineseRemainder hcop)
  have he1 : ∀ y : ZMod N, (e y).1 = f y := by
    intro y
    rw [← ZMod.natCast_zmod_val y, map_natCast, map_natCast]
    rfl
  have hrN : r ∣ N := ⟨M, hN.trans (mul_comm _ _)⟩
  have he2 : ∀ y : ZMod N, (e y).2 = ZMod.castHom hrN (ZMod r) y := by
    intro y
    rw [← ZMod.natCast_zmod_val y, map_natCast, map_natCast]
    rfl
  have hgcd_S1 : ∀ y ∈ S1, y.val.gcd N = if (e y).2 = 0 then r else 1 := by
    intro y hy
    have hfy : f y = 1 := (mem_filter.mp hy).2
    have hcastM : (y.val : ZMod M) = 1 := by
      rw [← map_natCast f, ZMod.natCast_zmod_val]; exact hfy
    have hcopM : y.val.Coprime M := (ZMod.isUnit_iff_coprime _ M).mp (hcastM ▸ isUnit_one)
    have h1 : y.val.gcd N = y.val.gcd r := by
      have hg : y.val.gcd N = y.val.gcd (M * r) := congrArg (Nat.gcd y.val) hN
      rw [hg, Nat.gcd_comm, hcopM.symm.gcd_mul_left_cancel r, Nat.gcd_comm]
    have hr_iff : (e y).2 = 0 ↔ r ∣ y.val := by
      rw [he2 y]
      conv_lhs => rw [← ZMod.natCast_zmod_val y]
      rw [map_natCast, ZMod.natCast_eq_zero_iff]
    rw [h1]
    split_ifs with h0
    · exact Nat.gcd_eq_right (hr_iff.mp h0)
    · exact (hr.coprime_iff_not_dvd.mpr (mt hr_iff.mpr h0)).symm.gcd_eq_one
  have hS1_eq : S1 = (univ : Finset (ZMod r)).image (fun z => e.symm (1, z)) := by
    ext y
    simp only [S1, mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hfy
      refine ⟨(e y).2, ?_⟩
      apply e.injective
      rw [RingEquiv.apply_symm_apply]
      ext
      · exact (he1 y).trans hfy |>.symm
      · rfl
    · rintro ⟨z, rfl⟩
      rw [← he1, RingEquiv.apply_symm_apply]
  rw [hS1_eq, sum_image (fun a _ b _ hab => congrArg Prod.snd (e.symm.injective hab))]
  have h0_mem : (0 : ZMod r) ∈ (univ : Finset (ZMod r)) := mem_univ 0
  rw [← add_sum_erase _ _ h0_mem, add_comm]
  congr 1
  · have hconst : ∀ z ∈ (univ : Finset (ZMod r)).erase 0, nu X (e.symm (1, z)) = nu X 1 := by
      intro z hz
      have hne : z ≠ 0 := (mem_erase.mp hz).1
      have hmem : e.symm (1, z) ∈ S1 := by
        rw [hS1_eq]; exact mem_image.mpr ⟨z, mem_univ _, rfl⟩
      have hgcd : (e.symm (1, z)).val.gcd N = 1 := by
        rw [hgcd_S1 _ hmem, RingEquiv.apply_symm_apply, if_neg hne]
      rw [nu_eq_of_gcd horbit, hgcd, Nat.cast_one]
    rw [sum_congr rfl hconst, sum_const, card_erase_of_mem h0_mem, card_univ, ZMod.card,
      smul_eq_mul]
  · have hmem : e.symm (1, 0) ∈ S1 := by
      rw [hS1_eq]; exact mem_image.mpr ⟨0, mem_univ _, rfl⟩
    have hgcd : (e.symm (1, 0)).val.gcd N = r := by
      rw [hgcd_S1 _ hmem, RingEquiv.apply_symm_apply, if_pos rfl]
    rw [nu_eq_of_gcd horbit, hgcd]

end ProjectionCore

section ArithmeticExclusion

private lemma factorization_paq3r {N a p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hN : N = p ^ a * q ^ 3 * r) :
    N.factorization p = a ∧ N.factorization q = 3 ∧ N.factorization r = 1 := by
  have hfac : ∀ π : ℕ, N.factorization π =
      (if p = π then a else 0) + (if q = π then 3 else 0) + (if r = π then 1 else 0) := by
    intro π
    rw [hN, Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero))
        hr.ne_zero,
      Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)]
    simp only [Finsupp.add_apply, hp.factorization_pow, hq.factorization_pow,
      hr.factorization, Finsupp.single_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [hfac p]; simp [hpq.symm, hpr.symm]
  · rw [hfac q]; simp [hpq, hqr.symm]
  · rw [hfac r]; simp [hpr, hqr]

private lemma factor_paq3r {N a p q r s t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hN : N = p ^ a * q ^ 3 * r) (hst : s * t = N) (hs_pos : 0 < s) (ht_pos : 0 < t) :
    ∃ sa sb sr ta tb tr : ℕ,
      sa + ta = a ∧ sb + tb = 3 ∧ sr + tr = 1 ∧
      s = p ^ sa * q ^ sb * r ^ sr ∧ t = p ^ ta * q ^ tb * r ^ tr := by
  have hfacN := factorization_paq3r hp hq hr hpq hpr hqr hN
  have hsub : ∀ X : ℕ, X ∣ N → X.primeFactors ⊆ ({p, q, r} : Finset ℕ) := by
    intro X hXN π hπ
    rw [Nat.mem_primeFactors] at hπ
    have hπN : π ∣ p ^ a * q ^ 3 * r := hN ▸ hπ.2.1.trans hXN
    rcases hπ.1.dvd_mul.mp hπN with h1 | h3
    · rcases hπ.1.dvd_mul.mp h1 with h2 | h4
      · have := (Nat.prime_dvd_prime_iff_eq hπ.1 hp).mp (hπ.1.dvd_of_dvd_pow h2); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hπ.1 hq).mp (hπ.1.dvd_of_dvd_pow h4); simp [this]
    · have := (Nat.prime_dvd_prime_iff_eq hπ.1 hr).mp h3; simp [this]
  have hrep : ∀ X : ℕ, 0 < X → X ∣ N →
      X = p ^ (X.factorization p) * q ^ (X.factorization q) * r ^ (X.factorization r) := by
    intro X hX hXN
    have hprod : X = ∏ π ∈ ({p, q, r} : Finset ℕ), π ^ (X.factorization π) := by
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hX.ne']
      refine prod_subset (hsub X hXN) fun π _ hnot => ?_
      have hz : X.factorization π = 0 := by
        by_contra hne
        have hmem : π ∈ X.factorization.support := Finsupp.mem_support_iff.mpr hne
        rw [Nat.support_factorization] at hmem
        exact hnot hmem
      dsimp only
      rw [hz, pow_zero]
    calc X = ∏ π ∈ ({p, q, r} : Finset ℕ), π ^ (X.factorization π) := hprod
      _ = p ^ (X.factorization p) * q ^ (X.factorization q) * r ^ (X.factorization r) := by
          rw [prod_insert (by simp [hpq, hpr]), prod_insert (by simp [hqr]), prod_singleton]
          ring
  refine ⟨s.factorization p, s.factorization q, s.factorization r,
    t.factorization p, t.factorization q, t.factorization r, ?_, ?_, ?_,
    hrep s hs_pos ⟨t, hst.symm⟩, hrep t ht_pos ⟨s, hst.symm.trans (mul_comm _ _)⟩⟩
  · have h := congrArg (fun k => k.factorization p) hst
    rw [Nat.factorization_mul hs_pos.ne' ht_pos.ne', Finsupp.add_apply, hfacN.1] at h
    exact h
  · have h := congrArg (fun k => k.factorization q) hst
    rw [Nat.factorization_mul hs_pos.ne' ht_pos.ne', Finsupp.add_apply, hfacN.2.1] at h
    exact h
  · have h := congrArg (fun k => k.factorization r) hst
    rw [Nat.factorization_mul hs_pos.ne' ht_pos.ne', Finsupp.add_apply, hfacN.2.2] at h
    exact h

/-- Projection inequality for general `N = x^nx * y^ny * z^nz` projecting `(X, Y)` onto `x^nx * y^ny`. -/
private lemma proj_three_pow {N x y z nx ny nz sx sy sz tx ty tz : ℕ} [NeZero N]
    (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hnx : 1 ≤ nx) (hny : 1 ≤ ny)
    (hN : N = x ^ nx * y ^ ny * z ^ nz)
    {X Y : Finset (ZMod N)} (hd : IsFormallyDual X Y) (hprim : IsPrimitive X)
    (horbit : ∀ (u : (ZMod N)ˣ) (w : ZMod N), nu X (↑u * w) = nu X w)
    (hs : X.card = x ^ sx * y ^ sy * z ^ sz) (ht : Y.card = x ^ tx * y ^ ty * z ^ tz) :
    let dx := 2 * sx - (nx + tx)
    let dy := 2 * sy - (ny + ty)
    let dz := 2 * sz - tz
    x ^ (nx - 1 + dx) * (x - 1) * y ^ (ny + dy) * z ^ dz ≤ x ^ (2 * sx) * y ^ (2 * sy) * z ^ (2 * sz) ∧
      (sy = 0 → x ^ (nx - 1 + dx) * (x - 1) * y ^ (ny + dy) * z ^ dz <
        x ^ (2 * sx) * y ^ (2 * sy) * z ^ (2 * sz)) ∧
      (x < y → x ^ (nx - 1 + dx) * (x - 1) * y ^ (ny + dy) * z ^ dz <
        x ^ (2 * sx) * y ^ (2 * sy) * z ^ (2 * sz)) := by
  have hxN : x ∣ N := hN ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self x (by omega)) _) _
  have hyN : y ∣ N := hN ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self y (by omega)) _) _
  have hfacx : N.factorization x = nx := by
    rw [hN, Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ hx.ne_zero) (pow_ne_zero _ hy.ne_zero))
        (pow_ne_zero _ hz.ne_zero),
      Nat.factorization_mul (pow_ne_zero _ hx.ne_zero) (pow_ne_zero _ hy.ne_zero)]
    simp [Finsupp.add_apply, hx.factorization_pow, hy.factorization_pow, hz.factorization_pow,
      hxy.symm, hxz.symm]
  have hfacy : N.factorization y = ny := by
    rw [hN, Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ hx.ne_zero) (pow_ne_zero _ hy.ne_zero))
        (pow_ne_zero _ hz.ne_zero),
      Nat.factorization_mul (pow_ne_zero _ hx.ne_zero) (pow_ne_zero _ hy.ne_zero)]
    simp [Finsupp.add_apply, hx.factorization_pow, hy.factorization_pow, hz.factorization_pow,
      hxy, hyz.symm]
  have hMN : x ^ (N.factorization x) * y ^ (N.factorization y) ∣ N := by
    rw [hfacx, hfacy, hN]; exact dvd_mul_right _ _
  obtain ⟨hD_pos, hdvd, hle, hlt_ny, hlt_xy⟩ :=
    two_prime_proj_full hx hy hxy hxN hyN hd hprim horbit hMN
  set D := ((X ×ˢ X).filter fun q =>
    ZMod.castHom hMN (ZMod (x ^ (N.factorization x) * y ^ (N.factorization y))) (q.1 - q.2) = 1).card
  rw [hfacx, hfacy] at hdvd hle hlt_ny hlt_xy
  let dx := 2 * sx - (nx + tx)
  let dy := 2 * sy - (ny + ty)
  let dz := 2 * sz - tz
  have hD_ge : x ^ dx * y ^ dy * z ^ dz ≤ D := by
    have hdiv_pow : ∀ π e1 e2 : ℕ, π.Prime →
        π ^ e1 ∣ π ^ e2 * D → ∀ k : ℕ, k = e1 - e2 → π ^ k ∣ D := by
      intro π e1 e2 hπ hdiv k hk
      by_cases hle' : e1 ≤ e2
      · have hk0 : k = 0 := by omega
        rw [hk0, pow_zero]; exact one_dvd _
      · have he1 : e1 = e2 + k := by omega
        rw [he1, pow_add] at hdiv
        exact (mul_dvd_mul_iff_left (pow_ne_zero _ hπ.ne_zero)).mp hdiv
    have hX2 : X.card ^ 2 = x ^ (2 * sx) * y ^ (2 * sy) * z ^ (2 * sz) := by rw [hs]; ring
    have hMt : x ^ nx * y ^ ny * Y.card = x ^ (nx + tx) * y ^ (ny + ty) * z ^ tz := by rw [ht]; ring
    rw [hX2, hMt] at hdvd
    have hdx : x ^ dx ∣ D := by
      have h1 : x ^ (2 * sx) ∣ (x ^ (nx + tx) * D) * (y ^ (ny + ty) * z ^ tz) := by
        have : x ^ (2 * sx) ∣ x ^ (2 * sx) * y ^ (2 * sy) * z ^ (2 * sz) :=
          dvd_mul_of_dvd_left (dvd_mul_right _ _) _
        exact this.trans (hdvd.trans (dvd_of_eq (by ring)))
      have hcop : (x ^ (2 * sx)).Coprime (y ^ (ny + ty) * z ^ tz) :=
        (((Nat.coprime_primes hx hy).mpr hxy).pow_left _ |>.pow_right _).mul_right
          (((Nat.coprime_primes hx hz).mpr hxz).pow_left _ |>.pow_right _)
      exact hdiv_pow x (2 * sx) (nx + tx) hx (hcop.dvd_of_dvd_mul_right h1) dx rfl
    have hdy : y ^ dy ∣ D := by
      have h1 : y ^ (2 * sy) ∣ (y ^ (ny + ty) * D) * (x ^ (nx + tx) * z ^ tz) := by
        have : y ^ (2 * sy) ∣ x ^ (2 * sx) * y ^ (2 * sy) * z ^ (2 * sz) :=
          dvd_mul_of_dvd_left (dvd_mul_left _ _) _
        exact this.trans (hdvd.trans (dvd_of_eq (by ring)))
      have hcop : (y ^ (2 * sy)).Coprime (x ^ (nx + tx) * z ^ tz) :=
        (((Nat.coprime_primes hy hx).mpr hxy.symm).pow_left _ |>.pow_right _).mul_right
          (((Nat.coprime_primes hy hz).mpr hyz).pow_left _ |>.pow_right _)
      exact hdiv_pow y (2 * sy) (ny + ty) hy (hcop.dvd_of_dvd_mul_right h1) dy rfl
    have hdz : z ^ dz ∣ D := by
      have h1 : z ^ (2 * sz) ∣ (z ^ tz * D) * (x ^ (nx + tx) * y ^ (ny + ty)) := by
        have : z ^ (2 * sz) ∣ x ^ (2 * sx) * y ^ (2 * sy) * z ^ (2 * sz) := dvd_mul_left _ _
        exact this.trans (hdvd.trans (dvd_of_eq (by ring)))
      have hcop : (z ^ (2 * sz)).Coprime (x ^ (nx + tx) * y ^ (ny + ty)) :=
        (((Nat.coprime_primes hz hx).mpr hxz.symm).pow_left _ |>.pow_right _).mul_right
          (((Nat.coprime_primes hz hy).mpr hyz.symm).pow_left _ |>.pow_right _)
      exact hdiv_pow z (2 * sz) tz hz (hcop.dvd_of_dvd_mul_right h1) dz rfl
    have hcop_xy : (x ^ dx).Coprime (y ^ dy) :=
      (((Nat.coprime_primes hx hy).mpr hxy).pow_left _).pow_right _
    have hcop_xyz : (x ^ dx * y ^ dy).Coprime (z ^ dz) :=
      ((((Nat.coprime_primes hx hz).mpr hxz).pow_left _).pow_right _).mul_left
        ((((Nat.coprime_primes hy hz).mpr hyz).pow_left _).pow_right _)
    exact Nat.le_of_dvd hD_pos (hcop_xyz.mul_dvd_of_dvd_of_dvd (hcop_xy.mul_dvd_of_dvd_of_dvd hdx hdy) hdz)
  have hX2 : X.card ^ 2 = x ^ (2 * sx) * y ^ (2 * sy) * z ^ (2 * sz) := by rw [hs]; ring
  have hL : x ^ (nx - 1 + dx) * (x - 1) * y ^ (ny + dy) * z ^ dz =
      x ^ (nx - 1) * (x - 1) * y ^ ny * (x ^ dx * y ^ dy * z ^ dz) := by
    rw [pow_add, pow_add]; ring
  have hmono : x ^ (nx - 1 + dx) * (x - 1) * y ^ (ny + dy) * z ^ dz ≤
      x ^ (nx - 1) * (x - 1) * y ^ ny * D := by
    rw [hL]
    exact Nat.mul_le_mul_left _ hD_ge
  refine ⟨hmono.trans (hX2 ▸ hle), ?_, ?_⟩
  · intro hsy0
    have hny' : ¬ y ∣ X.card := by
      rw [hs, hsy0, pow_zero, mul_one]
      have hcop : y.Coprime (x ^ sx * z ^ sz) :=
        (((Nat.coprime_primes hy hx).mpr hxy.symm).pow_right _).mul_right
          (((Nat.coprime_primes hy hz).mpr hyz).pow_right _)
      exact hy.coprime_iff_not_dvd.mp hcop
    exact lt_of_le_of_lt hmono (hX2 ▸ hlt_ny hny')
  · intro hxy_lt
    exact lt_of_le_of_lt hmono (hX2 ▸ hlt_xy hxy_lt)

private lemma kill_sb0 {N a p q r sa ta : ℕ} [NeZero N]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (ha : 1 ≤ a) (hsa : sa + ta = a) (hN : N = p ^ a * q ^ 3 * r ^ 1)
    {S T : Finset (ZMod N)} (hd : IsFormallyDual S T) (hprimS : IsPrimitive S) (hprimT : IsPrimitive T)
    (horbS : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u * y) = nu S y)
    (horbT : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u * y) = nu T y)
    (hS : S.card = p ^ sa * q ^ 0 * r ^ 0) (hT : T.card = p ^ ta * q ^ 3 * r ^ 1) : False := by
  have h1 := (proj_three_pow (nx := a) (ny := 3) (nz := 1) (sx := sa) (sy := 0) (sz := 0)
    (tx := ta) (ty := 3) (tz := 1) hp hq hr hpq hpr hqr ha (by omega) hN hd hprimS horbS hS hT).2.1 rfl
  have h2 := (proj_three_pow (nx := a) (ny := 3) (nz := 1) (sx := ta) (sy := 3) (sz := 1)
    (tx := sa) (ty := 0) (tz := 0) hp hq hr hpq hpr hqr ha (by omega) hN
    (isFormallyDual_symm hd) hprimT horbT hT hS).1
  have h1' : p ^ (a - 1) * (p - 1) * q ^ 3 < p ^ (2 * sa) := by
    have hpow : p ^ (a - 1) ≤ p ^ (a - 1 + (2 * sa - (a + ta))) :=
      Nat.pow_le_pow_right hp.pos (by omega)
    have hle1 : p ^ (a - 1) * (p - 1) * q ^ 3 ≤
        p ^ (a - 1 + (2 * sa - (a + ta))) * (p - 1) * q ^ (3 + (2 * 0 - (3 + 3))) * r ^ (2 * 0 - 1) := by
      norm_num
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpow)
    have h1s : p ^ (2 * sa) * q ^ (2 * 0) * r ^ (2 * 0) = p ^ (2 * sa) := by ring
    omega
  have h2' : p ^ (a - 1) * (p - 1) ≤ p ^ (2 * ta) := by
    have hpow : p ^ (a - 1) ≤ p ^ (a - 1 + (2 * ta - (a + sa))) :=
      Nat.pow_le_pow_right hp.pos (by omega)
    have hle2 : q ^ 6 * r ^ 2 * (p ^ (a - 1) * (p - 1)) ≤ q ^ 6 * r ^ 2 * p ^ (2 * ta) := by
      calc q ^ 6 * r ^ 2 * (p ^ (a - 1) * (p - 1))
          ≤ q ^ 6 * r ^ 2 * (p ^ (a - 1 + (2 * ta - (a + sa))) * (p - 1)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow)
        _ = p ^ (a - 1 + (2 * ta - (a + sa))) * (p - 1) * q ^ (3 + (2 * 3 - (3 + 0))) * r ^ (2 * 1 - 0) := by
            norm_num; ring
        _ ≤ p ^ (2 * ta) * q ^ (2 * 3) * r ^ (2 * 1) := h2
        _ = q ^ 6 * r ^ 2 * p ^ (2 * ta) := by ring
    exact Nat.le_of_mul_le_mul_left hle2 (Nat.mul_pos (pow_pos hq.pos 6) (pow_pos hr.pos 2))
  have hmul : p ^ (2 * a - 2) * ((p - 1) ^ 2 * q ^ 3) < p ^ (2 * a - 2) * p ^ 2 := by
    have hprod : (p ^ (a - 1) * (p - 1) * q ^ 3) * (p ^ (a - 1) * (p - 1)) <
        p ^ (2 * sa) * p ^ (2 * ta) :=
      lt_of_lt_of_le
        (Nat.mul_lt_mul_of_pos_right h1'
          (Nat.mul_pos (pow_pos hp.pos _) (Nat.sub_pos_of_lt hp.one_lt)))
        (Nat.mul_le_mul_left _ h2')
    have hL : p ^ (2 * a - 2) * ((p - 1) ^ 2 * q ^ 3) =
        (p ^ (a - 1) * (p - 1) * q ^ 3) * (p ^ (a - 1) * (p - 1)) := by
      have : a - 1 + (a - 1) = 2 * a - 2 := by omega
      calc p ^ (2 * a - 2) * ((p - 1) ^ 2 * q ^ 3)
          = p ^ (a - 1 + (a - 1)) * ((p - 1) ^ 2 * q ^ 3) := by rw [this]
        _ = (p ^ (a - 1) * (p - 1) * q ^ 3) * (p ^ (a - 1) * (p - 1)) := by rw [pow_add]; ring
    have hR : p ^ (2 * sa) * p ^ (2 * ta) = p ^ (2 * a - 2) * p ^ 2 := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    linarith
  have hlt : (p - 1) ^ 2 * q ^ 3 < p ^ 2 := Nat.lt_of_mul_lt_mul_left hmul
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  by_cases hp_eq2 : p = 2
  · subst hp_eq2
    have hq3 : 3 ≤ q := by omega
    have : 27 ≤ q ^ 3 := by simpa using Nat.pow_le_pow_left hq3 3
    omega
  · have hp3 : 3 ≤ p := by omega
    have hq8 : 8 ≤ q ^ 3 := by simpa using Nat.pow_le_pow_left hq2 3
    have h4 : 4 * p ^ 2 ≤ 9 * (p - 1) ^ 2 := by
      have : 2 * p ≤ 3 * (p - 1) := by omega
      nlinarith
    have : (p - 1) ^ 2 * 8 ≤ (p - 1) ^ 2 * q ^ 3 := Nat.mul_le_mul_left _ hq8
    nlinarith

private lemma kill_sb3 {N a p q r sa ta : ℕ} [NeZero N]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (ha : 1 ≤ a) (hsa : sa + ta = a) (hN : N = p ^ a * q ^ 3 * r ^ 1)
    {S T : Finset (ZMod N)} (hd : IsFormallyDual S T) (hprimS : IsPrimitive S) (hprimT : IsPrimitive T)
    (horbS : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u * y) = nu S y)
    (horbT : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u * y) = nu T y)
    (hS : S.card = p ^ sa * q ^ 3 * r ^ 0) (hT : T.card = p ^ ta * q ^ 0 * r ^ 1) : False := by
  have h1 := (proj_three_pow (nx := a) (ny := 3) (nz := 1) (sx := sa) (sy := 3) (sz := 0)
    (tx := ta) (ty := 0) (tz := 1) hp hq hr hpq hpr hqr ha (by omega) hN hd hprimS horbS hS hT).1
  have h2 := (proj_three_pow (nx := a) (ny := 3) (nz := 1) (sx := ta) (sy := 0) (sz := 1)
    (tx := sa) (ty := 3) (tz := 0) hp hq hr hpq hpr hqr ha (by omega) hN
    (isFormallyDual_symm hd) hprimT horbT hT hS).2.1 rfl
  have h1' : p ^ (a - 1) * (p - 1) ≤ p ^ (2 * sa) := by
    have hpow : p ^ (a - 1) ≤ p ^ (a - 1 + (2 * sa - (a + ta))) :=
      Nat.pow_le_pow_right hp.pos (by omega)
    have hle1 : q ^ 6 * (p ^ (a - 1) * (p - 1)) ≤ q ^ 6 * p ^ (2 * sa) := by
      calc q ^ 6 * (p ^ (a - 1) * (p - 1))
          ≤ q ^ 6 * (p ^ (a - 1 + (2 * sa - (a + ta))) * (p - 1)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow)
        _ = p ^ (a - 1 + (2 * sa - (a + ta))) * (p - 1) * q ^ (3 + (2 * 3 - (3 + 0))) * r ^ (2 * 0 - 1) := by
            norm_num; ring
        _ ≤ p ^ (2 * sa) * q ^ (2 * 3) * r ^ (2 * 0) := h1
        _ = q ^ 6 * p ^ (2 * sa) := by ring
    exact Nat.le_of_mul_le_mul_left hle1 (pow_pos hq.pos 6)
  have h2' : p ^ (a - 1) * (p - 1) * q ^ 3 < p ^ (2 * ta) := by
    have hpow : p ^ (a - 1) ≤ p ^ (a - 1 + (2 * ta - (a + sa))) :=
      Nat.pow_le_pow_right hp.pos (by omega)
    have hlt2 : r ^ 2 * (p ^ (a - 1) * (p - 1) * q ^ 3) < r ^ 2 * p ^ (2 * ta) := by
      calc r ^ 2 * (p ^ (a - 1) * (p - 1) * q ^ 3)
          ≤ r ^ 2 * (p ^ (a - 1 + (2 * ta - (a + sa))) * (p - 1) * q ^ 3) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpow))
        _ = p ^ (a - 1 + (2 * ta - (a + sa))) * (p - 1) * q ^ (3 + (2 * 0 - (3 + 3))) * r ^ (2 * 1 - 0) := by
            norm_num; ring
        _ < p ^ (2 * ta) * q ^ (2 * 0) * r ^ (2 * 1) := h2
        _ = r ^ 2 * p ^ (2 * ta) := by ring
    exact Nat.lt_of_mul_lt_mul_left hlt2
  have hmul : p ^ (2 * a - 2) * ((p - 1) ^ 2 * q ^ 3) < p ^ (2 * a - 2) * p ^ 2 := by
    have hprod : (p ^ (a - 1) * (p - 1)) * (p ^ (a - 1) * (p - 1) * q ^ 3) <
        p ^ (2 * sa) * p ^ (2 * ta) :=
      lt_of_le_of_lt
        (Nat.mul_le_mul_right _ h1')
        (Nat.mul_lt_mul_of_pos_left h2' (pow_pos hp.pos _))
    have hL : p ^ (2 * a - 2) * ((p - 1) ^ 2 * q ^ 3) =
        (p ^ (a - 1) * (p - 1)) * (p ^ (a - 1) * (p - 1) * q ^ 3) := by
      have : a - 1 + (a - 1) = 2 * a - 2 := by omega
      calc p ^ (2 * a - 2) * ((p - 1) ^ 2 * q ^ 3)
          = p ^ (a - 1 + (a - 1)) * ((p - 1) ^ 2 * q ^ 3) := by rw [this]
        _ = (p ^ (a - 1) * (p - 1)) * (p ^ (a - 1) * (p - 1) * q ^ 3) := by rw [pow_add]; ring
    have hR : p ^ (2 * sa) * p ^ (2 * ta) = p ^ (2 * a - 2) * p ^ 2 := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    linarith
  have hlt : (p - 1) ^ 2 * q ^ 3 < p ^ 2 := Nat.lt_of_mul_lt_mul_left hmul
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  by_cases hp_eq2 : p = 2
  · subst hp_eq2
    have hq3 : 3 ≤ q := by omega
    have : 27 ≤ q ^ 3 := by simpa using Nat.pow_le_pow_left hq3 3
    omega
  · have hp3 : 3 ≤ p := by omega
    have hq8 : 8 ≤ q ^ 3 := by simpa using Nat.pow_le_pow_left hq2 3
    have h4 : 4 * p ^ 2 ≤ 9 * (p - 1) ^ 2 := by
      have : 2 * p ≤ 3 * (p - 1) := by omega
      nlinarith
    have : (p - 1) ^ 2 * 8 ≤ (p - 1) ^ 2 * q ^ 3 := Nat.mul_le_mul_left _ hq8
    nlinarith

private lemma kill_sb2 {N a p q r sa ta : ℕ} [NeZero N]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (ha : 1 ≤ a) (hsa : sa + ta = a) (hN : N = p ^ a * q ^ 3 * r ^ 1)
    {S T : Finset (ZMod N)} (hd : IsFormallyDual S T) (hprimS : IsPrimitive S) (hprimT : IsPrimitive T)
    (horbS : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u * y) = nu S y)
    (horbT : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u * y) = nu T y)
    (hS : S.card = p ^ sa * q ^ 2 * r ^ 0) (hT : T.card = p ^ ta * q ^ 1 * r ^ 1) : False := by
  have hSr := (proj_three_pow (nx := a) (ny := 1) (nz := 3) (sx := sa) (sy := 0) (sz := 2)
    (tx := ta) (ty := 1) (tz := 1) hp hr hq hpr hpq hqr.symm ha (by omega)
    (by rw [hN]; ring) hd hprimS horbS (by rw [hS]; ring) (by rw [hT]; ring)).2.1 rfl
  have hSr' : p ^ (a - 1) * (p - 1) * r < p ^ (2 * sa) * q := by
    have hpow : p ^ (a - 1) ≤ p ^ (a - 1 + (2 * sa - (a + ta))) :=
      Nat.pow_le_pow_right hp.pos (by omega)
    have hlt : q ^ 3 * (p ^ (a - 1) * (p - 1) * r) < q ^ 3 * (p ^ (2 * sa) * q) := by
      calc q ^ 3 * (p ^ (a - 1) * (p - 1) * r)
          ≤ q ^ 3 * (p ^ (a - 1 + (2 * sa - (a + ta))) * (p - 1) * r) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpow))
        _ = p ^ (a - 1 + (2 * sa - (a + ta))) * (p - 1) * r ^ (1 + (2 * 0 - (1 + 1))) * q ^ (2 * 2 - 1) := by
            norm_num; ring
        _ < p ^ (2 * sa) * r ^ (2 * 0) * q ^ (2 * 2) := hSr
        _ = q ^ 3 * (p ^ (2 * sa) * q) := by ring
    exact Nat.lt_of_mul_lt_mul_left hlt
  have hTpq := (proj_three_pow (nx := a) (ny := 3) (nz := 1) (sx := ta) (sy := 1) (sz := 1)
    (tx := sa) (ty := 2) (tz := 0) hp hq hr hpq hpr hqr ha (by omega)
    hN (isFormallyDual_symm hd) hprimT horbT hT hS).1
  have hTpq' : p ^ (a - 1) * (p - 1) * q ≤ p ^ (2 * ta) := by
    have hpow : p ^ (a - 1) ≤ p ^ (a - 1 + (2 * ta - (a + sa))) :=
      Nat.pow_le_pow_right hp.pos (by omega)
    have hle : q ^ 2 * r ^ 2 * (p ^ (a - 1) * (p - 1) * q) ≤ q ^ 2 * r ^ 2 * p ^ (2 * ta) := by
      calc q ^ 2 * r ^ 2 * (p ^ (a - 1) * (p - 1) * q)
          ≤ q ^ 2 * r ^ 2 * (p ^ (a - 1 + (2 * ta - (a + sa))) * (p - 1) * q) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpow))
        _ = p ^ (a - 1 + (2 * ta - (a + sa))) * (p - 1) * q ^ (3 + (2 * 1 - (3 + 2))) * r ^ (2 * 1 - 0) := by
            norm_num; ring
        _ ≤ p ^ (2 * ta) * q ^ (2 * 1) * r ^ (2 * 1) := hTpq
        _ = q ^ 2 * r ^ 2 * p ^ (2 * ta) := by ring
    exact Nat.le_of_mul_le_mul_left hle (Nat.mul_pos (pow_pos hq.pos 2) (pow_pos hr.pos 2))
  have hTqp := (proj_three_pow (nx := 3) (ny := a) (nz := 1) (sx := 1) (sy := ta) (sz := 1)
    (tx := 2) (ty := sa) (tz := 0) hq hp hr hpq.symm hqr hpr (by omega) ha
    (by rw [hN]; ring) (isFormallyDual_symm hd) hprimT horbT (by rw [hT]; ring) (by rw [hS]; ring)).1
  have hTqp' : (q - 1) * p ^ a ≤ p ^ (2 * ta) := by
    have hpow : p ^ a ≤ p ^ (a + (2 * ta - (a + sa))) := Nat.pow_le_pow_right hp.pos (by omega)
    have hle : q ^ 2 * r ^ 2 * ((q - 1) * p ^ a) ≤ q ^ 2 * r ^ 2 * p ^ (2 * ta) := by
      calc q ^ 2 * r ^ 2 * ((q - 1) * p ^ a)
          ≤ q ^ 2 * r ^ 2 * ((q - 1) * p ^ (a + (2 * ta - (a + sa)))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow)
        _ = q ^ (3 - 1 + (2 * 1 - (3 + 2))) * (q - 1) * p ^ (a + (2 * ta - (a + sa))) * r ^ (2 * 1 - 0) := by
            norm_num; ring
        _ ≤ q ^ (2 * 1) * p ^ (2 * ta) * r ^ (2 * 1) := hTqp
        _ = q ^ 2 * r ^ 2 * p ^ (2 * ta) := by ring
    exact Nat.le_of_mul_le_mul_left hle (Nat.mul_pos (pow_pos hq.pos 2) (pow_pos hr.pos 2))
  have hprod1 : (p - 1) ^ 2 * r < p ^ 2 := by
    have h1 : (p ^ (a - 1) * (p - 1) * r) * (p ^ (a - 1) * (p - 1) * q) <
        (p ^ (2 * sa) * q) * p ^ (2 * ta) :=
      lt_of_lt_of_le
        (Nat.mul_lt_mul_of_pos_right hSr'
          (Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos _) (Nat.sub_pos_of_lt hp.one_lt)) hq.pos))
        (Nat.mul_le_mul_left _ hTpq')
    have h2 : p ^ (2 * a - 2) * q * ((p - 1) ^ 2 * r) < p ^ (2 * a - 2) * q * p ^ 2 := by
      have hL : p ^ (2 * a - 2) * q * ((p - 1) ^ 2 * r) =
          (p ^ (a - 1) * (p - 1) * r) * (p ^ (a - 1) * (p - 1) * q) := by
        have : a - 1 + (a - 1) = 2 * a - 2 := by omega
        calc p ^ (2 * a - 2) * q * ((p - 1) ^ 2 * r)
            = p ^ (a - 1 + (a - 1)) * q * ((p - 1) ^ 2 * r) := by rw [this]
          _ = (p ^ (a - 1) * (p - 1) * r) * (p ^ (a - 1) * (p - 1) * q) := by rw [pow_add]; ring
      have hR : (p ^ (2 * sa) * q) * p ^ (2 * ta) = p ^ (2 * a - 2) * q * p ^ 2 := by
        have : p ^ (2 * sa) * p ^ (2 * ta) = p ^ (2 * a - 2) * p ^ 2 := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        calc (p ^ (2 * sa) * q) * p ^ (2 * ta) = (p ^ (2 * sa) * p ^ (2 * ta)) * q := by ring
          _ = (p ^ (2 * a - 2) * p ^ 2) * q := by rw [this]
          _ = p ^ (2 * a - 2) * q * p ^ 2 := by ring
      linarith
    exact Nat.lt_of_mul_lt_mul_left h2
  have hprod2 : (p - 1) * (q - 1) * r < p * q := by
    have h1 : (p ^ (a - 1) * (p - 1) * r) * ((q - 1) * p ^ a) <
        (p ^ (2 * sa) * q) * p ^ (2 * ta) :=
      lt_of_lt_of_le
        (Nat.mul_lt_mul_of_pos_right hSr'
          (Nat.mul_pos (Nat.sub_pos_of_lt hq.one_lt) (pow_pos hp.pos a)))
        (Nat.mul_le_mul_left _ hTqp')
    have h2 : p ^ (2 * a - 1) * ((p - 1) * (q - 1) * r) < p ^ (2 * a - 1) * (p * q) := by
      have hL : p ^ (2 * a - 1) * ((p - 1) * (q - 1) * r) =
          (p ^ (a - 1) * (p - 1) * r) * ((q - 1) * p ^ a) := by
        have : a - 1 + a = 2 * a - 1 := by omega
        calc p ^ (2 * a - 1) * ((p - 1) * (q - 1) * r)
            = p ^ (a - 1 + a) * ((p - 1) * (q - 1) * r) := by rw [this]
          _ = (p ^ (a - 1) * (p - 1) * r) * ((q - 1) * p ^ a) := by rw [pow_add]; ring
      have hR : (p ^ (2 * sa) * q) * p ^ (2 * ta) = p ^ (2 * a - 1) * (p * q) := by
        have : p ^ (2 * sa) * p ^ (2 * ta) = p ^ (2 * a - 1) * p := by
          rw [← pow_add, ← pow_succ]; congr 1; omega
        calc (p ^ (2 * sa) * q) * p ^ (2 * ta) = (p ^ (2 * sa) * p ^ (2 * ta)) * q := by ring
          _ = (p ^ (2 * a - 1) * p) * q := by rw [this]
          _ = p ^ (2 * a - 1) * (p * q) := by ring
      linarith
    exact Nat.lt_of_mul_lt_mul_left h2
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  have hr2 : 2 ≤ r := hr.two_le
  by_cases hp_eq2 : p = 2
  · subst hp_eq2
    have hr3 : 3 ≤ r := by omega
    have hq3 : 3 ≤ q := by omega
    have : 1 * (q - 1) * 3 ≤ (2 - 1) * (q - 1) * r := Nat.mul_le_mul_left _ hr3
    omega
  · by_cases hp_eq3 : p = 3
    · subst hp_eq3
      have hr_eq2 : r = 2 := by nlinarith
      subst hr_eq2
      have hq5 : 5 ≤ q := by
        have := hq.two_le
        by_contra hlt
        have : q = 4 := by omega
        rw [this] at hq
        exact absurd hq (by decide)
      omega
    · have hp5 : 5 ≤ p := by
        by_contra hlt
        have : p = 4 := by omega
        rw [this] at hp
        exact absurd hp (by decide)
      have h1 : (p - 1) ^ 2 * 2 ≤ (p - 1) ^ 2 * r := Nat.mul_le_mul_left _ hr2
      have hpm : p - 1 + 1 = p := by omega
      nlinarith

private lemma kill_sb1 {N a p q r sa ta : ℕ} [NeZero N]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (ha : 1 ≤ a) (hsa : sa + ta = a) (hN : N = p ^ a * q ^ 3 * r ^ 1)
    {S T : Finset (ZMod N)} (hd : IsFormallyDual S T) (hprimS : IsPrimitive S) (hprimT : IsPrimitive T)
    (horbS : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u * y) = nu S y)
    (horbT : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u * y) = nu T y)
    (hS : S.card = p ^ sa * q ^ 1 * r ^ 0) (hT : T.card = p ^ ta * q ^ 2 * r ^ 1) : False := by
  -- 1) Two-prime projection `S(q, p)` gives `(q - 1) * p^a ≤ p^(2*sa)` (strict when `q < p`).
  have hSqp := proj_three_pow (nx := 3) (ny := a) (nz := 1) (sx := 1) (sy := sa) (sz := 0)
    (tx := 2) (ty := ta) (tz := 1) hq hp hr hpq.symm hqr hpr (by omega) ha (by rw [hN]; ring)
    hd hprimS horbS (by rw [hS]; ring) (by rw [hT]; ring)
  have hSqp_le : (q - 1) * p ^ a ≤ p ^ (2 * sa) := by
    have hpow : p ^ a ≤ p ^ (a + (2 * sa - (a + ta))) := Nat.pow_le_pow_right hp.pos (by omega)
    have h2 : q ^ 2 * ((q - 1) * p ^ a) ≤ q ^ 2 * p ^ (2 * sa) := by
      calc q ^ 2 * ((q - 1) * p ^ a)
          ≤ q ^ 2 * ((q - 1) * p ^ (a + (2 * sa - (a + ta)))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow)
        _ = q ^ (3 - 1 + (2 * 1 - (3 + 2))) * (q - 1) * p ^ (a + (2 * sa - (a + ta))) * r ^ (2 * 0 - 1) := by
            norm_num; ring
        _ ≤ q ^ (2 * 1) * p ^ (2 * sa) * r ^ (2 * 0) := hSqp.1
        _ = q ^ 2 * p ^ (2 * sa) := by ring
    exact Nat.le_of_mul_le_mul_left h2 (pow_pos hq.pos 2)
  have hSqp_lt : q < p → (q - 1) * p ^ a < p ^ (2 * sa) := by
    intro hlt
    have hpow : p ^ a ≤ p ^ (a + (2 * sa - (a + ta))) := Nat.pow_le_pow_right hp.pos (by omega)
    have h2 : q ^ 2 * ((q - 1) * p ^ a) < q ^ 2 * p ^ (2 * sa) := by
      calc q ^ 2 * ((q - 1) * p ^ a)
          ≤ q ^ 2 * ((q - 1) * p ^ (a + (2 * sa - (a + ta)))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow)
        _ = q ^ (3 - 1 + (2 * 1 - (3 + 2))) * (q - 1) * p ^ (a + (2 * sa - (a + ta))) * r ^ (2 * 0 - 1) := by
            norm_num; ring
        _ < q ^ (2 * 1) * p ^ (2 * sa) * r ^ (2 * 0) := hSqp.2.2 hlt
        _ = q ^ 2 * p ^ (2 * sa) := by ring
    exact Nat.lt_of_mul_lt_mul_left h2
  -- 2) Deduce `a < 2 * sa`, set `k = 2 * sa - a ≥ 1`, and get `q - 1 ≤ p^k`.
  have ha_lt : a < 2 * sa := by
    by_contra hle
    have hpow : p ^ (2 * sa) ≤ p ^ a := Nat.pow_le_pow_right hp.pos (by omega)
    have hq1_le : q - 1 ≤ 1 := by
      have h1 : (q - 1) * p ^ a ≤ 1 * p ^ a := by rw [one_mul]; exact hSqp_le.trans hpow
      exact Nat.le_of_mul_le_mul_right h1 (pow_pos hp.pos a)
    have hq2 : q = 2 := by have := hq.two_le; omega
    have hqp : q < p := by have := hp.two_le; omega
    have hlt := hSqp_lt hqp
    rw [hq2] at hlt
    norm_num at hlt
    omega
  set k := 2 * sa - a
  have hk_pos : 1 ≤ k := by omega
  have ha_eq : a = 2 * ta + k := by omega
  have h2sa : 2 * sa = a + k := by omega
  have hq_sub_le : q - 1 ≤ p ^ k := by
    have h1 : p ^ a * (q - 1) ≤ p ^ a * p ^ k := by
      calc p ^ a * (q - 1) = (q - 1) * p ^ a := by ring
        _ ≤ p ^ (2 * sa) := hSqp_le
        _ = p ^ a * p ^ k := by rw [← pow_add, h2sa]
    exact Nat.le_of_mul_le_mul_left h1 (pow_pos hp.pos a)
  -- 3) Single-prime projection `one_power` on `T` at `p^a` forces `q^3 * r^2 ∣ DT` and `p^k ≤ q`.
  have hpaN : p ^ a ∣ N := hN ▸ dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  obtain ⟨DT, hDT_pos, hDT_dvd, hDT_le⟩ :=
    one_power hp (by omega) hpaN (isFormallyDual_symm hd) hprimT horbT
  have hDT_div : q ^ 3 * r ^ 2 ∣ DT := by
    rw [hS, hT] at hDT_dvd
    have h1 : q * (q ^ 3 * r ^ 2) ∣ q * (DT * p ^ (a + sa)) := by
      have hL : q * (q ^ 3 * r ^ 2) ∣ (p ^ ta * q ^ 2 * r ^ 1) ^ 2 := ⟨p ^ (2 * ta), by ring⟩
      exact hL.trans (hDT_dvd.trans (dvd_of_eq (by rw [pow_add]; ring)))
    have h2 : q ^ 3 * r ^ 2 ∣ DT * p ^ (a + sa) := (mul_dvd_mul_iff_left hq.ne_zero).mp h1
    have hcop : (q ^ 3 * r ^ 2).Coprime (p ^ (a + sa)) :=
      ((((Nat.coprime_primes hq hp).mpr hpq.symm).pow_left 3).pow_right _).mul_left
        ((((Nat.coprime_primes hr hp).mpr hpr.symm).pow_left 2).pow_right _)
    exact hcop.dvd_of_dvd_mul_right h2
  have hpk_le_q : p ^ k ≤ q := by
    have hDT_ge : q ^ 3 * r ^ 2 ≤ DT := Nat.le_of_dvd hDT_pos hDT_div
    have h1 : p ^ (2 * ta) * q ^ 3 * r ^ 2 * p ^ k ≤ p ^ (2 * ta) * q ^ 3 * r ^ 2 * q := by
      calc p ^ (2 * ta) * q ^ 3 * r ^ 2 * p ^ k
          = p ^ a * (q ^ 3 * r ^ 2) := by rw [ha_eq, pow_add]; ring
        _ ≤ p ^ a * DT := Nat.mul_le_mul_left _ hDT_ge
        _ ≤ T.card ^ 2 := hDT_le
        _ = p ^ (2 * ta) * q ^ 3 * r ^ 2 * q := by rw [hT]; ring
    exact Nat.le_of_mul_le_mul_left h1
      (Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos 3)) (pow_pos hr.pos 2))
  -- 4) Distinct primes force `q = p^k + 1` and `p = 2`.
  have hq_ne_pk : q ≠ p ^ k := by
    intro heq
    have hp_dvd_q : p ∣ q := heq ▸ dvd_pow_self p (by omega)
    rcases hq.eq_one_or_self_of_dvd p hp_dvd_q with h1 | h2
    · have := hp.two_le; omega
    · exact hpq h2
  have hq_eq : q = p ^ k + 1 := by omega
  have hp_eq2 : p = 2 := by
    by_contra hpne2
    have hp_odd : Odd p := hp.odd_of_ne_two hpne2
    have hq_even : Even q := by rw [hq_eq]; exact hp_odd.pow.add_one
    have hq2 : q = 2 := (Nat.Prime.even_iff hq).mp hq_even
    have h3 : 3 ≤ p ^ k := by
      have hp3 : 3 ≤ p := by have := hp.two_le; omega
      calc 3 ≤ p := hp3
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk_pos
    omega
  subst hp_eq2
  -- 5) For `p = 2`, `q = 2^k + 1`, `M = 2^a * q^3` satisfies `2 * M.totient = S.card^2` identically,
  --    forcing `D_M(S) = 1` (hence `nu S 1 = 0`) and `U_M(S) = U_2(S)`, contradicting primitivity!
  let M := 2 ^ a * q ^ 3
  have hN_Mr : N = M * r := by rw [hN, pow_one]
  have hM_pos : 0 < M := Nat.mul_pos (pow_pos (by decide) a) (pow_pos hq.pos 3)
  have : NeZero M := ⟨hM_pos.ne'⟩
  have hMN : M ∣ N := ⟨r, hN_Mr⟩
  have h2N : 2 ∣ N := hN_Mr ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _) _
  have hqN : q ∣ N := hN_Mr ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self q (by decide)) _) _
  have hrN : r ∣ N := hN_Mr ▸ dvd_mul_left _ _
  have hcop2q : (2 ^ a).Coprime (q ^ 3) :=
    (((Nat.coprime_primes Nat.prime_two hq).mpr hpq).pow_left a).pow_right 3
  have hM_tot : M.totient = 2 ^ (a - 1) * q ^ 2 * 2 ^ k := by
    dsimp [M]
    rw [Nat.totient_mul hcop2q, Nat.totient_prime_pow Nat.prime_two (by omega),
      Nat.totient_prime_pow hq (by decide)]
    have hsub : q - 1 = 2 ^ k := by omega
    rw [hsub]
    norm_num
    ring
  have h2M_tot : 2 * M.totient = S.card ^ 2 := by
    rw [hM_tot, hS]
    have hpow1 : 2 * 2 ^ (a - 1) = 2 ^ a := by rw [← pow_succ', Nat.sub_add_cancel ha]
    have hpow2 : 2 ^ a * 2 ^ k = 2 ^ (2 * sa) := by rw [← pow_add, ← h2sa]
    calc 2 * (2 ^ (a - 1) * q ^ 2 * 2 ^ k)
        = (2 * 2 ^ (a - 1)) * 2 ^ k * q ^ 2 := by ring
      _ = (2 ^ a * 2 ^ k) * q ^ 2 := by rw [hpow1]
      _ = 2 ^ (2 * sa) * q ^ 2 := by rw [hpow2]
      _ = (2 ^ sa * q ^ 1 * r ^ 0) ^ 2 := by rw [pow_one, pow_zero, mul_one, mul_pow, ← pow_mul]; ring
  set D := ((S ×ˢ S).filter fun z => ZMod.castHom hMN (ZMod M) (z.1 - z.2) = 1).card
  have hU_eq : ((S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime M).card = M.totient * D :=
    card_coprime_eq_totient_mul hMN horbS
  have hU_sub : ((S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime M) ⊆
      ((S ×ˢ S).filter fun z => ¬ 2 ∣ (z.1 - z.2).val) := by
    intro z hz
    obtain ⟨hzS, hcopz⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨hzS, ?_⟩
    have h2M : 2 ∣ M := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
    exact Nat.prime_two.coprime_iff_not_dvd.mp (hcopz.coprime_dvd_right h2M).symm
  have hU_pos : 0 < ((S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime M).card := by
    obtain ⟨x, hx, y, hy, hn2, hnq⟩ := exists_two_prime_diff hd.1 hprimS Nat.prime_two hq h2N hqN
    refine card_pos.mpr ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, ?_⟩⟩
    dsimp [M]
    exact ((Nat.prime_two.coprime_iff_not_dvd.mpr hn2).symm.pow_right a).mul_right
      ((hq.coprime_iff_not_dvd.mpr hnq).symm.pow_right 3)
  have hD_pos : 0 < D := by
    by_contra h0; have : D = 0 := by omega
    rw [this, mul_zero] at hU_eq; omega
  have h2U_le : 2 * ((S ×ˢ S).filter fun z => ¬ 2 ∣ (z.1 - z.2).val).card ≤ S.card ^ 2 := by
    simpa using (cauchy_schwarz_mod S Nat.prime_two h2N).1
  have hchain : S.card ^ 2 * D ≤ S.card ^ 2 := by
    calc S.card ^ 2 * D = 2 * (M.totient * D) := by rw [← mul_assoc, h2M_tot]
      _ = 2 * ((S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime M).card := by rw [hU_eq]
      _ ≤ 2 * ((S ×ˢ S).filter fun z => ¬ 2 ∣ (z.1 - z.2).val).card :=
          Nat.mul_le_mul_left 2 (card_le_card hU_sub)
      _ ≤ S.card ^ 2 := h2U_le
  have hD_eq1 : D = 1 := by
    have hle1 : D ≤ 1 := Nat.le_of_mul_le_mul_left (by simpa using hchain) (pow_pos hd.1.card_pos 2)
    omega
  have hU_card_eq : ((S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime M).card =
      ((S ×ˢ S).filter fun z => ¬ 2 ∣ (z.1 - z.2).val).card := by
    have h1 : 2 * ((S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime M).card = S.card ^ 2 := by
      rw [hU_eq, hD_eq1, mul_one, h2M_tot]
    have h2 : 2 * ((S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime M).card ≤
        2 * ((S ×ˢ S).filter fun z => ¬ 2 ∣ (z.1 - z.2).val).card :=
      Nat.mul_le_mul_left 2 (card_le_card hU_sub)
    omega
  have hU_set_eq : ((S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime M) =
      ((S ×ˢ S).filter fun z => ¬ 2 ∣ (z.1 - z.2).val) :=
    Finset.eq_of_subset_of_card_le hU_sub (le_of_eq hU_card_eq.symm)
  have hcopMr : M.Coprime r := by
    dsimp [M]
    exact (((Nat.coprime_primes Nat.prime_two hr).mpr hpr).pow_left a).mul_left
      (((Nat.coprime_primes hq hr).mpr hqr).pow_left 3)
  have hD_exp := proj_diff_prime_simple hr hcopMr hN_Mr hMN horbS
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have hnu1_zero : nu S 1 = 0 := by
    change D = (r - 1) * nu S 1 + nu S (r : ZMod N) at hD_exp
    rw [hD_eq1] at hD_exp
    by_contra hne
    have : 2 * 1 ≤ (r - 1) * nu S 1 := Nat.mul_le_mul (by omega) (by omega)
    omega
  -- By `exists_two_prime_diff` for `(2, r)`, pick `(x, y) ∈ S^2` with `2 ∤ (x - y)` and `r ∤ (x - y)`.
  obtain ⟨x, hx, y, hy, hn2, hnr⟩ := exists_two_prime_diff hd.1 hprimS Nat.prime_two hr h2N hrN
  have hmem : (x, y) ∈ ((S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime M) := by
    rw [hU_set_eq]; exact mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, hn2⟩
  have hcopM : (x - y).val.Coprime M := (mem_filter.mp hmem).2
  have hcopr : (x - y).val.Coprime r := (hr.coprime_iff_not_dvd.mpr hnr).symm
  have hgcd1 : (x - y).val.gcd N = 1 := by
    have hg : (x - y).val.gcd N = (x - y).val.gcd (M * r) := congrArg (Nat.gcd _) hN_Mr
    rw [hg]
    exact (hcopM.mul_right hcopr).gcd_eq_one
  have hnu_pos : 0 < nu S (x - y) := by
    unfold nu
    exact card_pos.mpr ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, rfl⟩⟩
  rw [nu_eq_of_gcd horbS (x - y), hgcd1, Nat.cast_one, hnu1_zero] at hnu_pos
  omega

/-- No primitive formally dual pair with unit-invariant difference multiplicities exists in
`ZMod (p^a * q^3 * r)` for any `a ≥ 1` and pairwise distinct primes `p, q, r`. -/
theorem no_pair :
    ∀ (N a p q r : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime →
    p ≠ q → p ≠ r → q ≠ r → 1 ≤ a → N = p ^ a * q ^ 3 * r →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → IsPrimitive S → IsPrimitive T →
    (∀ X ∈ [S, T], ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu X (↑u * y) = nu X y) →
    False := by
  intro N a p q r _ hp hq hr hpq hpr hqr ha hN S T hd hprimS hprimT horb
  have hST : S.card * T.card = N := card_mul_card_eq hd
  have horbS : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u * y) = nu S y := horb S (by simp)
  have horbT : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u * y) = nu T y := horb T (by simp)
  obtain ⟨sa0, sb0, sr0, ta0, tb0, tr0, hA0, hB0, hR0, hS0, hT0⟩ :=
    factor_paq3r hp hq hr hpq hpr hqr hN hST hd.1.card_pos hd.2.1.card_pos
  have horient : ∃ X Y : Finset (ZMod N), ∃ sa sb ta tb : ℕ,
      IsFormallyDual X Y ∧ IsPrimitive X ∧ IsPrimitive Y ∧
      (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu X (↑u * y) = nu X y) ∧
      (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu Y (↑u * y) = nu Y y) ∧
      sa + ta = a ∧ sb + tb = 3 ∧
      X.card = p ^ sa * q ^ sb * r ^ 0 ∧ Y.card = p ^ ta * q ^ tb * r ^ 1 := by
    have hsr : sr0 = 0 ∨ sr0 = 1 := by omega
    rcases hsr with rfl | rfl
    · have htr1 : tr0 = 1 := by omega
      subst htr1
      exact ⟨S, T, sa0, sb0, ta0, tb0, hd, hprimS, hprimT, horbS, horbT, hA0, hB0, hS0, hT0⟩
    · have htr0 : tr0 = 0 := by omega
      subst htr0
      exact ⟨T, S, ta0, tb0, sa0, sb0, isFormallyDual_symm hd, hprimT, hprimS,
        horbT, horbS, by omega, by omega, hT0, hS0⟩
  obtain ⟨X, Y, sa, sb, ta, tb, hdXY, hprimX, hprimY, horbX, horbY, hA, hB, hXcard, hYcard⟩ := horient
  have hN1 : N = p ^ a * q ^ 3 * r ^ 1 := by rw [pow_one]; exact hN
  have hsb_cases : sb = 0 ∨ sb = 1 ∨ sb = 2 ∨ sb = 3 := by omega
  rcases hsb_cases with rfl | rfl | rfl | rfl
  · have htb : tb = 3 := by omega
    subst htb
    exact kill_sb0 hp hq hr hpq hpr hqr ha hA hN1 hdXY hprimX hprimY horbX horbY hXcard hYcard
  · have htb : tb = 2 := by omega
    subst htb
    exact kill_sb1 hp hq hr hpq hpr hqr ha hA hN1 hdXY hprimX hprimY horbX horbY hXcard hYcard
  · have htb : tb = 1 := by omega
    subst htb
    exact kill_sb2 hp hq hr hpq hpr hqr ha hA hN1 hdXY hprimX hprimY horbX horbY hXcard hYcard
  · have htb : tb = 0 := by omega
    subst htb
    exact kill_sb3 hp hq hr hpq hpr hqr ha hA hN1 hdXY hprimX hprimY horbX horbY hXcard hYcard

end ArithmeticExclusion

end CubeLinearOrder

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H1 := CubeLinearOrder.no_pair
