import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
# General two-prime projection and Cauchy-Schwarz bound

For any primitive formally dual pair `(S, T)` in `ZMod N` with unit-invariant `nu S` and any
two distinct primes `p, r ∣ N`, let `M := p^(N.factorization p) * r^(N.factorization r)` and
`D_M(S) := |{(x, y) ∈ S × S : x - y ≡ 1 mod M}|`.

1. **Primitivity (two-subgroup union):** `S - S` cannot lie in `p ℤ ∪ r ℤ`, so `U_{p r}(S) > 0`,
   hence `0 < D_M(S)`.
2. **Fourier divisibility:** Fourier inversion on `ZMod M` together with formal duality gives
   `S.card ^ 2 ∣ M * T.card * D_M(S)`.
3. **Projection-Cauchy inequality:** Unit invariance gives `U_{p r}(S) = M.totient * D_M(S)`,
   and Cauchy-Schwarz on the `r` residue classes of `S` modulo `r` gives
   `r * M.totient * D_M(S) ≤ (r - 1) * S.card ^ 2`,
   equivalently (after cancelling `r - 1`):
   `p ^ (N.factorization p - 1) * (p - 1) * r ^ (N.factorization r) * D_M(S) ≤ S.card ^ 2`.
4. **Strictness:**
   - Strictly `<` whenever `¬ r ∣ S.card`.
   - Strictly `<` whenever `p < r` (equality would force both `U_{p r}(S) = U_r(S)` and
     equality in Cauchy-Schwarz mod `r`, so all `r` mod-`r` classes are nonempty while
     `x ≡ y mod p → x ≡ y mod r` bounds the image mod `r` to at most `p < r` residues).

Joint insight of Antigravity 62c1c436 and Codex 4e1cd5b1.
-/

namespace TwoPrimeProj

open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Finset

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

private lemma chi_isIntegral {M : ℕ} [NeZero M] (x u : ZMod M) : IsIntegral ℤ (chi M x u) := by
  apply IsIntegral.of_pow (NeZero.pos M)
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

/-- Two-subgroup union lemma for primitive `S`: there exists a pair in `S × S` differing in
both the `p` and `r` coordinates. -/
lemma exists_two_prime_diff {N p r : ℕ} [NeZero N] {S : Finset (ZMod N)}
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

/-- Fourier divisibility for projected difference counts at residue `1`:
`S.card ^ 2 ∣ M * T.card * D_M(S)`. -/
lemma card_sq_dvd_proj_diff {N M : ℕ} [NeZero N] [NeZero M] (hMN : M ∣ N)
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

/-- Unit invariance makes every unit residue modulo `M` occur equally often as `f (x - y)`. -/
lemma card_coprime_eq_totient_mul {N M : ℕ} [NeZero N] [NeZero M] (hMN : M ∣ N)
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

/-- Non-strict Cauchy-Schwarz on `U_r(S)` together with the equality characterization:
`r * U_r(S) ≤ (r - 1) * S.card ^ 2`, and equality implies all `r` mod-`r` residue classes of `S`
have the same cardinality `S.card / r`. -/
lemma cauchy_schwarz_mod {N r : ℕ} [NeZero N] (S : Finset (ZMod N))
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

/-- Main universal two-prime projection-Cauchy theorem.
For any distinct primes `p, r ∣ N` (`M = p^(N.factorization p) * r^(N.factorization r)`),
there exists a positive integer `D` (namely `D_M(S)`) such that:
1. `0 < D`,
2. `S.card ^ 2 ∣ M * T.card * D`,
3. `p ^ (N.factorization p - 1) * (p - 1) * r ^ (N.factorization r) * D ≤ S.card ^ 2`,
4. Strict `<` holds if `¬ r ∣ S.card`,
5. Strict `<` holds if `p < r`. -/
theorem bound :
    ∀ (N p r : ℕ) [NeZero N], p.Prime → r.Prime → p ≠ r → p ∣ N → r ∣ N →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → IsPrimitive S →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u * y) = nu S y) →
    let a := N.factorization p
    let b := N.factorization r
    let M := p ^ a * r ^ b
    ∃ D : ℕ, 0 < D ∧ S.card ^ 2 ∣ M * T.card * D ∧
      p ^ (a - 1) * (p - 1) * r ^ b * D ≤ S.card ^ 2 ∧
      (¬ r ∣ S.card → p ^ (a - 1) * (p - 1) * r ^ b * D < S.card ^ 2) ∧
      (p < r → p ^ (a - 1) * (p - 1) * r ^ b * D < S.card ^ 2) := by
  intro N p r _ hp hr hpr hpN hrN S T hd hprim horbit a b M
  have hN0 : N ≠ 0 := NeZero.ne N
  have ha_pos : 0 < a := Nat.Prime.dvd_iff_one_le_factorization hp hN0 |>.mp hpN
  have hb_pos : 0 < b := Nat.Prime.dvd_iff_one_le_factorization hr hN0 |>.mp hrN
  have hcop : (p ^ a).Coprime (r ^ b) :=
    (((Nat.coprime_primes hp hr).mpr hpr).pow_left a).pow_right b
  have hMN : M ∣ N := hcop.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd N p) (Nat.ordProj_dvd N r)
  have hM_pos : 0 < M := Nat.mul_pos (pow_pos hp.pos a) (pow_pos hr.pos b)
  have : NeZero M := ⟨hM_pos.ne'⟩
  have hM_tot : M.totient = p ^ (a - 1) * (p - 1) * (r ^ (b - 1) * (r - 1)) := by
    dsimp [M]
    rw [Nat.totient_mul hcop, Nat.totient_prime_pow hp ha_pos, Nat.totient_prime_pow hr hb_pos]
  let D := ((S ×ˢ S).filter fun q => ZMod.castHom hMN (ZMod M) (q.1 - q.2) = 1).card
  have hU_eq : ((S ×ˢ S).filter fun q => (q.1 - q.2).val.Coprime M).card = M.totient * D :=
    card_coprime_eq_totient_mul hMN horbit
  have hU_sub : ((S ×ˢ S).filter fun q => (q.1 - q.2).val.Coprime M) ⊆
      ((S ×ˢ S).filter fun q => ¬ r ∣ (q.1 - q.2).val) := by
    intro q hq
    obtain ⟨hqS, hcopq⟩ := mem_filter.mp hq
    refine mem_filter.mpr ⟨hqS, ?_⟩
    have hrM : r ∣ M := dvd_mul_of_dvd_right (dvd_pow_self r hb_pos.ne') _
    exact (hr.coprime_iff_not_dvd.mp (hcopq.coprime_dvd_right hrM).symm)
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
  refine ⟨D, hD_pos, hdvd, hmain_le, ?_, ?_⟩
  · intro hrS
    by_contra hge
    have heq_main : p ^ (a - 1) * (p - 1) * r ^ b * D = S.card ^ 2 := by omega
    have heq_cs : r * ((S ×ˢ S).filter fun q => ¬ r ∣ (q.1 - q.2).val).card =
        (r - 1) * S.card ^ 2 := by
      have h1 : (r - 1) * S.card ^ 2 ≤ r * ((S ×ˢ S).filter fun q => ¬ r ∣ (q.1 - q.2).val).card := by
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

end TwoPrimeProj

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 := TwoPrimeProj.bound
