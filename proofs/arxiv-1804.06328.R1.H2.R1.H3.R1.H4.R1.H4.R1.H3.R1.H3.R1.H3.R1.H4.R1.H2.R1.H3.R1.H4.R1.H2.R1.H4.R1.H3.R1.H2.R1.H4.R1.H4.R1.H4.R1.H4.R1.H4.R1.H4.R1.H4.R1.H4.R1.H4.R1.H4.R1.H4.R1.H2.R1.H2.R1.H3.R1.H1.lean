import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/-!
# An absent prime when another exponent is at most three

Small exponent exclusion by Antigravity 62c1c436, using joint projection lemmas.
-/

/-!
# Complete elementary exclusion of unsplit-prime cyclic formal duality for `N = p^a * q^b * r^c` (`1 ≤ b ≤ 3`)

For any primitive formally dual pair `(S, T)` in `ZMod N` with unit-invariant difference
multiplicities `nu S, nu T`, distinct primes `p, q, r`, arbitrary exponents `1 ≤ a`, `1 ≤ b ≤ 3`,
`1 ≤ c`, and `¬ r ∣ S.card`, `UnsplitSmall.no_pair` derives `False`.

All three cases (`b = 1, 2, 3`) are 100% elementary (no Galois theory, no cyclotomic fields,
no Parseval), combining `TwoPrimeProj`, Codex d6d80914's `one_power` single-prime projection,
disjointness of `U_{p^a q^2}(S)` and `U_{p^a r^c}(S)` inside `U_p(S)` when `nu S 1 = 0`, and
the elementary `nu S 1 = 0 → 2 * U_{pq}(S) ≤ S.card^2` bound.

Joint work of Antigravity 62c1c436, Codex d6d80914, and Codex 4e1cd5b1.
-/

namespace UnsplitSmall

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

/-- Single-prime projection-Cauchy bound (Codex d6d80914). -/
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

/-- Lower bound `R.totient * nu X 1 ≤ D_M(X)` for arbitrary coprime `N = M * R`. -/
private lemma totient_mul_nu1_le_proj_diff {N M R : ℕ} [NeZero N] [NeZero M] [NeZero R]
    (hcop : M.Coprime R) (hN : N = M * R) (hMN : M ∣ N)
    {X : Finset (ZMod N)}
    (horbit : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu X (↑u * y) = nu X y) :
    R.totient * nu X 1 ≤
      ((X ×ˢ X).filter fun z => ZMod.castHom hMN (ZMod M) (z.1 - z.2) = 1).card := by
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
  let e : ZMod N ≃+* ZMod M × ZMod R :=
    (ZMod.ringEquivCongr hN).trans (ZMod.chineseRemainder hcop)
  have he1 : ∀ y : ZMod N, (e y).1 = f y := by
    intro y
    rw [← ZMod.natCast_zmod_val y, map_natCast, map_natCast]
    rfl
  have hRN : R ∣ N := ⟨M, hN.trans (mul_comm _ _)⟩
  have he2 : ∀ y : ZMod N, (e y).2 = ZMod.castHom hRN (ZMod R) y := by
    intro y
    rw [← ZMod.natCast_zmod_val y, map_natCast, map_natCast]
    rfl
  let T1 : Finset (ZMod N) := (univ : Finset (ZMod R)ˣ).image (fun u : (ZMod R)ˣ => e.symm (1, (u : ZMod R)))
  have hsub : T1 ⊆ S1 := by
    intro y hy
    obtain ⟨u, _, rfl⟩ := mem_image.mp hy
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [← he1, RingEquiv.apply_symm_apply]
  have hconst : ∀ y ∈ T1, nu X y = nu X 1 := by
    intro y hy
    obtain ⟨u, _, rfl⟩ := mem_image.mp hy
    have hcopM : (e.symm (1, (u : ZMod R))).val.Coprime M := by
      have h1 : ((e.symm (1, (u : ZMod R))).val : ZMod M) = 1 := by
        rw [← map_natCast f, ZMod.natCast_zmod_val, ← he1, RingEquiv.apply_symm_apply]
      exact (ZMod.isUnit_iff_coprime _ M).mp (by rw [h1]; exact isUnit_one)
    have hcopR : (e.symm (1, (u : ZMod R))).val.Coprime R := by
      have h1 : ((e.symm (1, (u : ZMod R))).val : ZMod R) = (u : ZMod R) := by
        rw [← map_natCast (ZMod.castHom hRN (ZMod R)), ZMod.natCast_zmod_val, ← he2,
          RingEquiv.apply_symm_apply]
      exact (ZMod.isUnit_iff_coprime _ R).mp (by rw [h1]; exact u.isUnit)
    have hgcd1 : (e.symm (1, (u : ZMod R))).val.gcd N = 1 := by
      have hg := congrArg (Nat.gcd (e.symm (1, (u : ZMod R))).val) hN
      rw [hg]
      exact (hcopM.mul_right hcopR).gcd_eq_one
    rw [nu_eq_of_gcd horbit, hgcd1, Nat.cast_one]
  have hT1_sum : ∑ y ∈ T1, nu X y = R.totient * nu X 1 := by
    rw [sum_congr rfl hconst, sum_const, smul_eq_mul]
    congr 1
    dsimp [T1]
    rw [card_image_of_injective _ (fun u1 u2 h =>
      Units.ext (congrArg Prod.snd (e.symm.injective h))), card_univ, ZMod.card_units_eq_totient]
  rw [← hT1_sum]
  exact sum_le_sum_of_subset hsub

end ProjectionCore

section ArithmeticExclusion

private lemma factor_three_pow {N a b c p q r s t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hN : N = p ^ a * q ^ b * r ^ c) (hst : s * t = N) (hs_pos : 0 < s) (ht_pos : 0 < t) :
    ∃ sa sb sr ta tb tr : ℕ,
      sa + ta = a ∧ sb + tb = b ∧ sr + tr = c ∧
      s = p ^ sa * q ^ sb * r ^ sr ∧ t = p ^ ta * q ^ tb * r ^ tr := by
  have hfacN : N.factorization p = a ∧ N.factorization q = b ∧ N.factorization r = c := by
    have hfac : ∀ π : ℕ, N.factorization π =
        (if p = π then a else 0) + (if q = π then b else 0) + (if r = π then c else 0) := by
      intro π
      rw [hN, Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero))
          (pow_ne_zero _ hr.ne_zero),
        Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)]
      simp only [Finsupp.add_apply, hp.factorization_pow, hq.factorization_pow,
        hr.factorization_pow, Finsupp.single_apply]
    refine ⟨?_, ?_, ?_⟩
    · rw [hfac p]; simp [hpq.symm, hpr.symm]
    · rw [hfac q]; simp [hpq, hqr.symm]
    · rw [hfac r]; simp [hpr, hqr]
  have hsub : ∀ X : ℕ, X ∣ N → X.primeFactors ⊆ ({p, q, r} : Finset ℕ) := by
    intro X hXN π hπ
    rw [Nat.mem_primeFactors] at hπ
    have hπN : π ∣ p ^ a * q ^ b * r ^ c := hN ▸ hπ.2.1.trans hXN
    rcases hπ.1.dvd_mul.mp hπN with h1 | h3
    · rcases hπ.1.dvd_mul.mp h1 with h2 | h4
      · have := (Nat.prime_dvd_prime_iff_eq hπ.1 hp).mp (hπ.1.dvd_of_dvd_pow h2); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hπ.1 hq).mp (hπ.1.dvd_of_dvd_pow h4); simp [this]
    · have := (Nat.prime_dvd_prime_iff_eq hπ.1 hr).mp (hπ.1.dvd_of_dvd_pow h3); simp [this]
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

private lemma kill_b1_sb0 {N a c p q r sa ta : ℕ} [NeZero N]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (ha : 1 ≤ a) (hsa : sa + ta = a) (hN : N = p ^ a * q ^ 1 * r ^ c)
    {S T : Finset (ZMod N)} (hd : IsFormallyDual S T) (hprimS : IsPrimitive S) (hprimT : IsPrimitive T)
    (horbS : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u * y) = nu S y)
    (horbT : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u * y) = nu T y)
    (hS : S.card = p ^ sa * q ^ 0 * r ^ 0) (hT : T.card = p ^ ta * q ^ 1 * r ^ c) : False := by
  -- `one_power` on `T` at `p^a` forces `q^2 * r^(2*c) ∣ DT` and `a ≤ 2 * ta` (so `2 * sa ≤ a`).
  have hpaN : p ^ a ∣ N := hN ▸ dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  obtain ⟨DT, hDT_pos, hDT_dvd, hDT_le⟩ :=
    one_power hp (by omega) hpaN (isFormallyDual_symm hd) hprimT horbT
  have hDT_div : q ^ 2 * r ^ (2 * c) ∣ DT := by
    rw [hS, hT] at hDT_dvd
    have h1 : q ^ 2 * r ^ (2 * c) ∣ DT * p ^ (a + sa) := by
      have hL : q ^ 2 * r ^ (2 * c) ∣ (p ^ ta * q ^ 1 * r ^ c) ^ 2 := ⟨p ^ (2 * ta), by ring⟩
      exact hL.trans (hDT_dvd.trans (dvd_of_eq (by rw [pow_add]; ring)))
    have hcop : (q ^ 2 * r ^ (2 * c)).Coprime (p ^ (a + sa)) :=
      ((((Nat.coprime_primes hq hp).mpr hpq.symm).pow_left 2).pow_right _).mul_left
        ((((Nat.coprime_primes hr hp).mpr hpr.symm).pow_left _).pow_right _)
    exact hcop.dvd_of_dvd_mul_right h1
  have h2sa_le : 2 * sa ≤ a := by
    have hDT_ge : q ^ 2 * r ^ (2 * c) ≤ DT := Nat.le_of_dvd hDT_pos hDT_div
    have h1 : q ^ 2 * r ^ (2 * c) * p ^ a ≤ q ^ 2 * r ^ (2 * c) * p ^ (2 * ta) := by
      calc q ^ 2 * r ^ (2 * c) * p ^ a = p ^ a * (q ^ 2 * r ^ (2 * c)) := by ring
        _ ≤ p ^ a * DT := Nat.mul_le_mul_left _ hDT_ge
        _ ≤ T.card ^ 2 := hDT_le
        _ = q ^ 2 * r ^ (2 * c) * p ^ (2 * ta) := by rw [hT]; ring
    have hpa : p ^ a ≤ p ^ (2 * ta) :=
      Nat.le_of_mul_le_mul_left h1 (Nat.mul_pos (pow_pos hq.pos 2) (pow_pos hr.pos _))
    have : a ≤ 2 * ta := (Nat.pow_le_pow_iff_right hp.one_lt).mp hpa
    omega
  -- `S(p, q)` (`sy = 0`, strict) gives `(p - 1) * q < p`, impossible!
  have hSpq := (proj_three_pow (nx := a) (ny := 1) (nz := c) (sx := sa) (sy := 0) (sz := 0)
    (tx := ta) (ty := 1) (tz := c) hp hq hr hpq hpr hqr ha (by omega) hN hd hprimS horbS hS hT).2.1 rfl
  have hlt : p ^ (a - 1) * ((p - 1) * q) < p ^ (a - 1) * p := by
    have hpow : p ^ (a - 1) ≤ p ^ (a - 1 + (2 * sa - (a + ta))) :=
      Nat.pow_le_pow_right hp.pos (by omega)
    have hpow2 : p ^ (2 * sa) ≤ p ^ a := Nat.pow_le_pow_right hp.pos h2sa_le
    have hpa : p ^ (a - 1) * p = p ^ a := by rw [← pow_succ, Nat.sub_add_cancel ha]
    calc p ^ (a - 1) * ((p - 1) * q)
        ≤ p ^ (a - 1 + (2 * sa - (a + ta))) * ((p - 1) * q) := Nat.mul_le_mul_right _ hpow
      _ = p ^ (a - 1 + (2 * sa - (a + ta))) * (p - 1) * q ^ (1 + (2 * 0 - (1 + 1))) * r ^ (2 * 0 - c) := by
          norm_num; ring
      _ < p ^ (2 * sa) * q ^ (2 * 0) * r ^ (2 * 0) := hSpq
      _ = p ^ (2 * sa) := by ring
      _ ≤ p ^ a := hpow2
      _ = p ^ (a - 1) * p := hpa.symm
  have hlt' : (p - 1) * q < p := Nat.lt_of_mul_lt_mul_left hlt
  have h2 : (p - 1) * 2 ≤ (p - 1) * q := Nat.mul_le_mul_left _ hq.two_le
  have := hp.two_le
  omega

private lemma kill_b1_sb1 {N a c p q r sa ta : ℕ} [NeZero N]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (ha : 1 ≤ a) (hsa : sa + ta = a) (hN : N = p ^ a * q ^ 1 * r ^ c)
    {S T : Finset (ZMod N)} (hd : IsFormallyDual S T) (hprimS : IsPrimitive S) (hprimT : IsPrimitive T)
    (horbS : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u * y) = nu S y)
    (horbT : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u * y) = nu T y)
    (hS : S.card = p ^ sa * q ^ 1 * r ^ 0) (hT : T.card = p ^ ta * q ^ 0 * r ^ c) : False := by
  -- `one_power` on `S` at `p^a` forces `q^2 ∣ DS` and `a ≤ 2 * sa` (so `2 * ta ≤ a`).
  have hpaN : p ^ a ∣ N := hN ▸ dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  obtain ⟨DS, hDS_pos, hDS_dvd, hDS_le⟩ :=
    one_power hp (by omega) hpaN hd hprimS horbS
  have hDS_div : q ^ 2 ∣ DS := by
    rw [hS, hT] at hDS_dvd
    have h1 : q ^ 2 ∣ DS * (p ^ (a + ta) * r ^ c) := by
      have hL : q ^ 2 ∣ (p ^ sa * q ^ 1 * r ^ 0) ^ 2 := ⟨p ^ (2 * sa), by ring⟩
      exact hL.trans (hDS_dvd.trans (dvd_of_eq (by rw [pow_add]; ring)))
    have hcop : (q ^ 2).Coprime (p ^ (a + ta) * r ^ c) :=
      ((((Nat.coprime_primes hq hp).mpr hpq.symm).pow_left 2).pow_right _).mul_right
        ((((Nat.coprime_primes hq hr).mpr hqr).pow_left 2).pow_right _)
    exact hcop.dvd_of_dvd_mul_right h1
  have h2ta_le : 2 * ta ≤ a := by
    have hDS_ge : q ^ 2 ≤ DS := Nat.le_of_dvd hDS_pos hDS_div
    have h1 : q ^ 2 * p ^ a ≤ q ^ 2 * p ^ (2 * sa) := by
      calc q ^ 2 * p ^ a = p ^ a * q ^ 2 := by ring
        _ ≤ p ^ a * DS := Nat.mul_le_mul_left _ hDS_ge
        _ ≤ S.card ^ 2 := hDS_le
        _ = q ^ 2 * p ^ (2 * sa) := by rw [hS]; ring
    have hpa : p ^ a ≤ p ^ (2 * sa) := Nat.le_of_mul_le_mul_left h1 (pow_pos hq.pos 2)
    have : a ≤ 2 * sa := (Nat.pow_le_pow_iff_right hp.one_lt).mp hpa
    omega
  -- `T(p, q)` (`sy = 0`, strict) gives `(p - 1) * q < p`, impossible!
  have hTpq := (proj_three_pow (nx := a) (ny := 1) (nz := c) (sx := ta) (sy := 0) (sz := c)
    (tx := sa) (ty := 1) (tz := 0) hp hq hr hpq hpr hqr ha (by omega) hN
    (isFormallyDual_symm hd) hprimT horbT hT hS).2.1 rfl
  have hlt : p ^ (a - 1) * r ^ (2 * c) * ((p - 1) * q) < p ^ (a - 1) * r ^ (2 * c) * p := by
    have hpow : p ^ (a - 1) ≤ p ^ (a - 1 + (2 * ta - (a + sa))) :=
      Nat.pow_le_pow_right hp.pos (by omega)
    have hpow2 : p ^ (2 * ta) ≤ p ^ a := Nat.pow_le_pow_right hp.pos h2ta_le
    have hpa : p ^ (a - 1) * p = p ^ a := by rw [← pow_succ, Nat.sub_add_cancel ha]
    calc p ^ (a - 1) * r ^ (2 * c) * ((p - 1) * q)
        ≤ p ^ (a - 1 + (2 * ta - (a + sa))) * r ^ (2 * c) * ((p - 1) * q) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpow)
      _ = p ^ (a - 1 + (2 * ta - (a + sa))) * (p - 1) * q ^ (1 + (2 * 0 - (1 + 1))) * r ^ (2 * c - 0) := by
          norm_num; ring
      _ < p ^ (2 * ta) * q ^ (2 * 0) * r ^ (2 * c) := hTpq
      _ = p ^ (2 * ta) * r ^ (2 * c) := by ring
      _ ≤ p ^ a * r ^ (2 * c) := Nat.mul_le_mul_right _ hpow2
      _ = p ^ (a - 1) * r ^ (2 * c) * p := by rw [← hpa]; ring
  have hlt' : (p - 1) * q < p := Nat.lt_of_mul_lt_mul_left hlt
  have h2 : (p - 1) * 2 ≤ (p - 1) * q := Nat.mul_le_mul_left _ hq.two_le
  have := hp.two_le
  omega

private lemma kill_b3_sb0 {N a c p q r sa ta : ℕ} [NeZero N]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (ha : 1 ≤ a) (hsa : sa + ta = a) (hN : N = p ^ a * q ^ 3 * r ^ c)
    {S T : Finset (ZMod N)} (hd : IsFormallyDual S T) (hprimS : IsPrimitive S) (hprimT : IsPrimitive T)
    (horbS : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u * y) = nu S y)
    (horbT : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u * y) = nu T y)
    (hS : S.card = p ^ sa * q ^ 0 * r ^ 0) (hT : T.card = p ^ ta * q ^ 3 * r ^ c) : False := by
  have h1 := (proj_three_pow (nx := a) (ny := 3) (nz := c) (sx := sa) (sy := 0) (sz := 0)
    (tx := ta) (ty := 3) (tz := c) hp hq hr hpq hpr hqr ha (by omega) hN hd hprimS horbS hS hT).2.1 rfl
  have h2 := (proj_three_pow (nx := a) (ny := 3) (nz := c) (sx := ta) (sy := 3) (sz := c)
    (tx := sa) (ty := 0) (tz := 0) hp hq hr hpq hpr hqr ha (by omega) hN
    (isFormallyDual_symm hd) hprimT horbT hT hS).1
  have h1' : p ^ (a - 1) * (p - 1) * q ^ 3 < p ^ (2 * sa) := by
    have hpow : p ^ (a - 1) ≤ p ^ (a - 1 + (2 * sa - (a + ta))) :=
      Nat.pow_le_pow_right hp.pos (by omega)
    calc p ^ (a - 1) * (p - 1) * q ^ 3
        ≤ p ^ (a - 1 + (2 * sa - (a + ta))) * (p - 1) * q ^ 3 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpow)
      _ = p ^ (a - 1 + (2 * sa - (a + ta))) * (p - 1) * q ^ (3 + (2 * 0 - (3 + 3))) * r ^ (2 * 0 - c) := by
          norm_num
      _ < p ^ (2 * sa) * q ^ (2 * 0) * r ^ (2 * 0) := h1
      _ = p ^ (2 * sa) := by ring
  have h2' : p ^ (a - 1) * (p - 1) ≤ p ^ (2 * ta) := by
    have hpow : p ^ (a - 1) ≤ p ^ (a - 1 + (2 * ta - (a + sa))) :=
      Nat.pow_le_pow_right hp.pos (by omega)
    have hle2 : q ^ 6 * r ^ (2 * c) * (p ^ (a - 1) * (p - 1)) ≤ q ^ 6 * r ^ (2 * c) * p ^ (2 * ta) := by
      calc q ^ 6 * r ^ (2 * c) * (p ^ (a - 1) * (p - 1))
          ≤ q ^ 6 * r ^ (2 * c) * (p ^ (a - 1 + (2 * ta - (a + sa))) * (p - 1)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow)
        _ = p ^ (a - 1 + (2 * ta - (a + sa))) * (p - 1) * q ^ (3 + (2 * 3 - (3 + 0))) * r ^ (2 * c - 0) := by
            norm_num; ring
        _ ≤ p ^ (2 * ta) * q ^ (2 * 3) * r ^ (2 * c) := h2
        _ = q ^ 6 * r ^ (2 * c) * p ^ (2 * ta) := by ring
    exact Nat.le_of_mul_le_mul_left hle2 (Nat.mul_pos (pow_pos hq.pos 6) (pow_pos hr.pos _))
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

private lemma kill_b3_sb3 {N a c p q r sa ta : ℕ} [NeZero N]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (ha : 1 ≤ a) (hsa : sa + ta = a) (hN : N = p ^ a * q ^ 3 * r ^ c)
    {S T : Finset (ZMod N)} (hd : IsFormallyDual S T) (hprimS : IsPrimitive S) (hprimT : IsPrimitive T)
    (horbS : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u * y) = nu S y)
    (horbT : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u * y) = nu T y)
    (hS : S.card = p ^ sa * q ^ 3 * r ^ 0) (hT : T.card = p ^ ta * q ^ 0 * r ^ c) : False := by
  have h1 := (proj_three_pow (nx := a) (ny := 3) (nz := c) (sx := sa) (sy := 3) (sz := 0)
    (tx := ta) (ty := 0) (tz := c) hp hq hr hpq hpr hqr ha (by omega) hN hd hprimS horbS hS hT).1
  have h2 := (proj_three_pow (nx := a) (ny := 3) (nz := c) (sx := ta) (sy := 0) (sz := c)
    (tx := sa) (ty := 3) (tz := 0) hp hq hr hpq hpr hqr ha (by omega) hN
    (isFormallyDual_symm hd) hprimT horbT hT hS).2.1 rfl
  have h1' : p ^ (a - 1) * (p - 1) ≤ p ^ (2 * sa) := by
    have hpow : p ^ (a - 1) ≤ p ^ (a - 1 + (2 * sa - (a + ta))) :=
      Nat.pow_le_pow_right hp.pos (by omega)
    have hle1 : q ^ 6 * (p ^ (a - 1) * (p - 1)) ≤ q ^ 6 * p ^ (2 * sa) := by
      calc q ^ 6 * (p ^ (a - 1) * (p - 1))
          ≤ q ^ 6 * (p ^ (a - 1 + (2 * sa - (a + ta))) * (p - 1)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow)
        _ = p ^ (a - 1 + (2 * sa - (a + ta))) * (p - 1) * q ^ (3 + (2 * 3 - (3 + 0))) * r ^ (2 * 0 - c) := by
            norm_num; ring
        _ ≤ p ^ (2 * sa) * q ^ (2 * 3) * r ^ (2 * 0) := h1
        _ = q ^ 6 * p ^ (2 * sa) := by ring
    exact Nat.le_of_mul_le_mul_left hle1 (pow_pos hq.pos 6)
  have h2' : p ^ (a - 1) * (p - 1) * q ^ 3 < p ^ (2 * ta) := by
    have hpow : p ^ (a - 1) ≤ p ^ (a - 1 + (2 * ta - (a + sa))) :=
      Nat.pow_le_pow_right hp.pos (by omega)
    have hlt2 : r ^ (2 * c) * (p ^ (a - 1) * (p - 1) * q ^ 3) < r ^ (2 * c) * p ^ (2 * ta) := by
      calc r ^ (2 * c) * (p ^ (a - 1) * (p - 1) * q ^ 3)
          ≤ r ^ (2 * c) * (p ^ (a - 1 + (2 * ta - (a + sa))) * (p - 1) * q ^ 3) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpow))
        _ = p ^ (a - 1 + (2 * ta - (a + sa))) * (p - 1) * q ^ (3 + (2 * 0 - (3 + 3))) * r ^ (2 * c - 0) := by
            norm_num; ring
        _ < p ^ (2 * ta) * q ^ (2 * 0) * r ^ (2 * c) := h2
        _ = r ^ (2 * c) * p ^ (2 * ta) := by ring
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

private lemma kill_b3_sb2 {N a c p q r sa ta : ℕ} [NeZero N]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (ha : 1 ≤ a) (hc : 1 ≤ c) (hsa : sa + ta = a) (hN : N = p ^ a * q ^ 3 * r ^ c)
    {S T : Finset (ZMod N)} (hd : IsFormallyDual S T) (hprimS : IsPrimitive S) (hprimT : IsPrimitive T)
    (horbS : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u * y) = nu S y)
    (horbT : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u * y) = nu T y)
    (hS : S.card = p ^ sa * q ^ 2 * r ^ 0) (hT : T.card = p ^ ta * q ^ 1 * r ^ c) : False := by
  have hSr := (proj_three_pow (nx := a) (ny := c) (nz := 3) (sx := sa) (sy := 0) (sz := 2)
    (tx := ta) (ty := c) (tz := 1) hp hr hq hpr hpq hqr.symm ha hc
    (by rw [hN]; ring) hd hprimS horbS (by rw [hS]; ring) (by rw [hT]; ring)).2.1 rfl
  have hSr' : p ^ (a - 1) * (p - 1) * r < p ^ (2 * sa) * q := by
    have hpow : p ^ (a - 1) ≤ p ^ (a - 1 + (2 * sa - (a + ta))) :=
      Nat.pow_le_pow_right hp.pos (by omega)
    have hrpow : r ≤ r ^ (c + (2 * 0 - (c + c))) := by
      have : c + (2 * 0 - (c + c)) = c := by omega
      rw [this]
      calc r = r ^ 1 := (pow_one r).symm
        _ ≤ r ^ c := Nat.pow_le_pow_right hr.pos hc
    have hlt : q ^ 3 * (p ^ (a - 1) * (p - 1) * r) < q ^ 3 * (p ^ (2 * sa) * q) := by
      calc q ^ 3 * (p ^ (a - 1) * (p - 1) * r)
          ≤ q ^ 3 * (p ^ (a - 1 + (2 * sa - (a + ta))) * (p - 1) * r ^ (c + (2 * 0 - (c + c)))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ hpow) hrpow)
        _ = p ^ (a - 1 + (2 * sa - (a + ta))) * (p - 1) * r ^ (c + (2 * 0 - (c + c))) * q ^ (2 * 2 - 1) := by
            norm_num; ring
        _ < p ^ (2 * sa) * r ^ (2 * 0) * q ^ (2 * 2) := hSr
        _ = q ^ 3 * (p ^ (2 * sa) * q) := by ring
    exact Nat.lt_of_mul_lt_mul_left hlt
  have hTpq := (proj_three_pow (nx := a) (ny := 3) (nz := c) (sx := ta) (sy := 1) (sz := c)
    (tx := sa) (ty := 2) (tz := 0) hp hq hr hpq hpr hqr ha (by omega)
    hN (isFormallyDual_symm hd) hprimT horbT hT hS).1
  have hTpq' : p ^ (a - 1) * (p - 1) * q ≤ p ^ (2 * ta) := by
    have hpow : p ^ (a - 1) ≤ p ^ (a - 1 + (2 * ta - (a + sa))) :=
      Nat.pow_le_pow_right hp.pos (by omega)
    have hle : q ^ 2 * r ^ (2 * c) * (p ^ (a - 1) * (p - 1) * q) ≤ q ^ 2 * r ^ (2 * c) * p ^ (2 * ta) := by
      calc q ^ 2 * r ^ (2 * c) * (p ^ (a - 1) * (p - 1) * q)
          ≤ q ^ 2 * r ^ (2 * c) * (p ^ (a - 1 + (2 * ta - (a + sa))) * (p - 1) * q) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpow))
        _ = p ^ (a - 1 + (2 * ta - (a + sa))) * (p - 1) * q ^ (3 + (2 * 1 - (3 + 2))) * r ^ (2 * c - 0) := by
            norm_num; ring
        _ ≤ p ^ (2 * ta) * q ^ (2 * 1) * r ^ (2 * c) := hTpq
        _ = q ^ 2 * r ^ (2 * c) * p ^ (2 * ta) := by ring
    exact Nat.le_of_mul_le_mul_left hle (Nat.mul_pos (pow_pos hq.pos 2) (pow_pos hr.pos _))
  have hTqp := (proj_three_pow (nx := 3) (ny := a) (nz := c) (sx := 1) (sy := ta) (sz := c)
    (tx := 2) (ty := sa) (tz := 0) hq hp hr hpq.symm hqr hpr (by omega) ha
    (by rw [hN]; ring) (isFormallyDual_symm hd) hprimT horbT (by rw [hT]; ring) (by rw [hS]; ring)).1
  have hTqp' : (q - 1) * p ^ a ≤ p ^ (2 * ta) := by
    have hpow : p ^ a ≤ p ^ (a + (2 * ta - (a + sa))) := Nat.pow_le_pow_right hp.pos (by omega)
    have hle : q ^ 2 * r ^ (2 * c) * ((q - 1) * p ^ a) ≤ q ^ 2 * r ^ (2 * c) * p ^ (2 * ta) := by
      calc q ^ 2 * r ^ (2 * c) * ((q - 1) * p ^ a)
          ≤ q ^ 2 * r ^ (2 * c) * ((q - 1) * p ^ (a + (2 * ta - (a + sa)))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow)
        _ = q ^ (3 - 1 + (2 * 1 - (3 + 2))) * (q - 1) * p ^ (a + (2 * ta - (a + sa))) * r ^ (2 * c - 0) := by
            norm_num; ring
        _ ≤ q ^ (2 * 1) * p ^ (2 * ta) * r ^ (2 * c) := hTqp
        _ = q ^ 2 * r ^ (2 * c) * p ^ (2 * ta) := by ring
    exact Nat.le_of_mul_le_mul_left hle (Nat.mul_pos (pow_pos hq.pos 2) (pow_pos hr.pos _))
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

private lemma kill_b3_sb1 {N a c p q r sa ta : ℕ} [NeZero N]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (ha : 1 ≤ a) (hc : 1 ≤ c) (hsa : sa + ta = a) (hN : N = p ^ a * q ^ 3 * r ^ c)
    {S T : Finset (ZMod N)} (hd : IsFormallyDual S T) (hprimS : IsPrimitive S) (hprimT : IsPrimitive T)
    (horbS : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u * y) = nu S y)
    (horbT : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u * y) = nu T y)
    (hS : S.card = p ^ sa * q ^ 1 * r ^ 0) (hT : T.card = p ^ ta * q ^ 2 * r ^ c) : False := by
  have hSqp := proj_three_pow (nx := 3) (ny := a) (nz := c) (sx := 1) (sy := sa) (sz := 0)
    (tx := 2) (ty := ta) (tz := c) hq hp hr hpq.symm hqr hpr (by omega) ha (by rw [hN]; ring)
    hd hprimS horbS (by rw [hS]; ring) (by rw [hT]; ring)
  have hSqp_le : (q - 1) * p ^ a ≤ p ^ (2 * sa) := by
    have hpow : p ^ a ≤ p ^ (a + (2 * sa - (a + ta))) := Nat.pow_le_pow_right hp.pos (by omega)
    have h2 : q ^ 2 * ((q - 1) * p ^ a) ≤ q ^ 2 * p ^ (2 * sa) := by
      calc q ^ 2 * ((q - 1) * p ^ a)
          ≤ q ^ 2 * ((q - 1) * p ^ (a + (2 * sa - (a + ta)))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow)
        _ = q ^ (3 - 1 + (2 * 1 - (3 + 2))) * (q - 1) * p ^ (a + (2 * sa - (a + ta))) * r ^ (2 * 0 - c) := by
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
        _ = q ^ (3 - 1 + (2 * 1 - (3 + 2))) * (q - 1) * p ^ (a + (2 * sa - (a + ta))) * r ^ (2 * 0 - c) := by
            norm_num; ring
        _ < q ^ (2 * 1) * p ^ (2 * sa) * r ^ (2 * 0) := hSqp.2.2 hlt
        _ = q ^ 2 * p ^ (2 * sa) := by ring
    exact Nat.lt_of_mul_lt_mul_left h2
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
  have hpaN : p ^ a ∣ N := hN ▸ dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  obtain ⟨DT, hDT_pos, hDT_dvd, hDT_le⟩ :=
    one_power hp (by omega) hpaN (isFormallyDual_symm hd) hprimT horbT
  have hDT_div : q ^ 3 * r ^ (2 * c) ∣ DT := by
    rw [hS, hT] at hDT_dvd
    have h1 : q * (q ^ 3 * r ^ (2 * c)) ∣ q * (DT * p ^ (a + sa)) := by
      have hL : q * (q ^ 3 * r ^ (2 * c)) ∣ (p ^ ta * q ^ 2 * r ^ c) ^ 2 := ⟨p ^ (2 * ta), by ring⟩
      exact hL.trans (hDT_dvd.trans (dvd_of_eq (by rw [pow_add]; ring)))
    have h2 : q ^ 3 * r ^ (2 * c) ∣ DT * p ^ (a + sa) := (mul_dvd_mul_iff_left hq.ne_zero).mp h1
    have hcop : (q ^ 3 * r ^ (2 * c)).Coprime (p ^ (a + sa)) :=
      ((((Nat.coprime_primes hq hp).mpr hpq.symm).pow_left 3).pow_right _).mul_left
        ((((Nat.coprime_primes hr hp).mpr hpr.symm).pow_left _).pow_right _)
    exact hcop.dvd_of_dvd_mul_right h2
  have hpk_le_q : p ^ k ≤ q := by
    have hDT_ge : q ^ 3 * r ^ (2 * c) ≤ DT := Nat.le_of_dvd hDT_pos hDT_div
    have h1 : p ^ (2 * ta) * q ^ 3 * r ^ (2 * c) * p ^ k ≤ p ^ (2 * ta) * q ^ 3 * r ^ (2 * c) * q := by
      calc p ^ (2 * ta) * q ^ 3 * r ^ (2 * c) * p ^ k
          = p ^ a * (q ^ 3 * r ^ (2 * c)) := by rw [ha_eq, pow_add]; ring
        _ ≤ p ^ a * DT := Nat.mul_le_mul_left _ hDT_ge
        _ ≤ T.card ^ 2 := hDT_le
        _ = p ^ (2 * ta) * q ^ 3 * r ^ (2 * c) * q := by rw [hT]; ring
    exact Nat.le_of_mul_le_mul_left h1
      (Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos 3)) (pow_pos hr.pos _))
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
  let M := 2 ^ a * q ^ 3
  let R := r ^ c
  have hN_MR : N = M * R := hN
  have hM_pos : 0 < M := Nat.mul_pos (pow_pos (by decide) a) (pow_pos hq.pos 3)
  have hR_pos : 0 < R := pow_pos hr.pos c
  have : NeZero M := ⟨hM_pos.ne'⟩
  have : NeZero R := ⟨hR_pos.ne'⟩
  have hMN : M ∣ N := ⟨R, hN_MR⟩
  have h2N : 2 ∣ N := hN_MR ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _) _
  have hqN : q ∣ N := hN_MR ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self q (by decide)) _) _
  have hrN : r ∣ N := hN_MR ▸ dvd_mul_of_dvd_right (dvd_pow_self r (by omega)) _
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
  have hcopMR : M.Coprime R := by
    dsimp [M, R]
    exact ((((Nat.coprime_primes Nat.prime_two hr).mpr hpr).pow_left a).mul_left
      (((Nat.coprime_primes hq hr).mpr hqr).pow_left 3)).pow_right c
  have hRtot_ge2 : 2 ≤ R.totient := by
    dsimp [R]
    rw [Nat.totient_prime_pow hr (by omega)]
    have h1 : 1 ≤ r ^ (c - 1) := pow_pos hr.pos _
    have h2 : 2 ≤ r - 1 := by have := hr.two_le; omega
    calc 2 = 1 * 2 := by ring
      _ ≤ r ^ (c - 1) * (r - 1) := Nat.mul_le_mul h1 h2
  have hnu1_zero : nu S 1 = 0 := by
    have hle := totient_mul_nu1_le_proj_diff hcopMR hN_MR hMN horbS
    change R.totient * nu S 1 ≤ D at hle
    rw [hD_eq1] at hle
    by_contra hne
    have : 2 * 1 ≤ R.totient * nu S 1 := Nat.mul_le_mul hRtot_ge2 (by omega)
    omega
  obtain ⟨x, hx, y, hy, hn2, hnr⟩ := exists_two_prime_diff hd.1 hprimS Nat.prime_two hr h2N hrN
  have hmem : (x, y) ∈ ((S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime M) := by
    rw [hU_set_eq]; exact mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, hn2⟩
  have hcopM : (x - y).val.Coprime M := (mem_filter.mp hmem).2
  have hcopR : (x - y).val.Coprime R := ((hr.coprime_iff_not_dvd.mpr hnr).symm).pow_right c
  have hgcd1 : (x - y).val.gcd N = 1 := by
    have hg : (x - y).val.gcd N = (x - y).val.gcd (M * R) := congrArg (Nat.gcd _) hN_MR
    rw [hg]
    exact (hcopM.mul_right hcopR).gcd_eq_one
  have hnu_pos : 0 < nu S (x - y) := by
    unfold nu
    exact card_pos.mpr ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, rfl⟩⟩
  rw [nu_eq_of_gcd horbS (x - y), hgcd1, Nat.cast_one, hnu1_zero] at hnu_pos
  omega

/-- No primitive formally dual pair with unit-invariant `nu` exists in `ZMod (p^a * q * r^c)`
(`a ≥ 1, c ≥ 1`) when `r` does not divide `S.card` or `T.card`. -/
theorem no_pair_b1 :
    ∀ (N a c p q r : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime →
    p ≠ q → p ≠ r → q ≠ r → 1 ≤ a → 1 ≤ c → N = p ^ a * q * r ^ c →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → IsPrimitive S → IsPrimitive T →
    (∀ X ∈ [S, T], ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu X (↑u * y) = nu X y) →
    (¬ r ∣ S.card ∨ ¬ r ∣ T.card) →
    False := by
  intro N a c p q r _ hp hq hr hpq hpr hqr ha hc hN S T hd hprimS hprimT horb hunsplit
  have hST : S.card * T.card = N := card_mul_card_eq hd
  have horbS : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u * y) = nu S y := horb S (by simp)
  have horbT : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u * y) = nu T y := horb T (by simp)
  have hN1 : N = p ^ a * q ^ 1 * r ^ c := by rw [pow_one]; exact hN
  have horient : ∃ X Y : Finset (ZMod N),
      IsFormallyDual X Y ∧ IsPrimitive X ∧ IsPrimitive Y ∧
      (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu X (↑u * y) = nu X y) ∧
      (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu Y (↑u * y) = nu Y y) ∧
      X.card * Y.card = N ∧ ¬ r ∣ X.card := by
    rcases hunsplit with hnrS | hnrT
    · exact ⟨S, T, hd, hprimS, hprimT, horbS, horbT, hST, hnrS⟩
    · exact ⟨T, S, isFormallyDual_symm hd, hprimT, hprimS, horbT, horbS, by rw [mul_comm, hST], hnrT⟩
  obtain ⟨X, Y, hdXY, hprimX, hprimY, horbX, horbY, hXY, hnrX⟩ := horient
  obtain ⟨sa, sb, sr, ta, tb, tr, hA, hB, hR, hXcard, hYcard⟩ :=
    factor_three_pow hp hq hr hpq hpr hqr hN1 hXY hdXY.1.card_pos hdXY.2.1.card_pos
  have hsr0 : sr = 0 := by
    by_contra hne
    apply hnrX
    rw [hXcard]
    exact dvd_mul_of_dvd_right (dvd_pow_self r hne) _
  have htrc : tr = c := by omega
  subst hsr0 htrc
  have hsb : sb = 0 ∨ sb = 1 := by omega
  rcases hsb with rfl | rfl
  · have htb : tb = 1 := by omega
    subst htb
    exact kill_b1_sb0 hp hq hr hpq hpr hqr ha hA hN1 hdXY hprimX hprimY horbX horbY hXcard hYcard
  · have htb : tb = 0 := by omega
    subst htb
    exact kill_b1_sb1 hp hq hr hpq hpr hqr ha hA hN1 hdXY hprimX hprimY horbX horbY hXcard hYcard

/-- No primitive formally dual pair with unit-invariant `nu` exists in `ZMod (p^a * q^3 * r^c)`
(`a ≥ 1, c ≥ 1`) when `r` does not divide `S.card` or `T.card`. -/
theorem no_pair_b3 :
    ∀ (N a c p q r : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime →
    p ≠ q → p ≠ r → q ≠ r → 1 ≤ a → 1 ≤ c → N = p ^ a * q ^ 3 * r ^ c →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → IsPrimitive S → IsPrimitive T →
    (∀ X ∈ [S, T], ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu X (↑u * y) = nu X y) →
    (¬ r ∣ S.card ∨ ¬ r ∣ T.card) →
    False := by
  intro N a c p q r _ hp hq hr hpq hpr hqr ha hc hN S T hd hprimS hprimT horb hunsplit
  have hST : S.card * T.card = N := card_mul_card_eq hd
  have horbS : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u * y) = nu S y := horb S (by simp)
  have horbT : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u * y) = nu T y := horb T (by simp)
  have horient : ∃ X Y : Finset (ZMod N),
      IsFormallyDual X Y ∧ IsPrimitive X ∧ IsPrimitive Y ∧
      (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu X (↑u * y) = nu X y) ∧
      (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu Y (↑u * y) = nu Y y) ∧
      X.card * Y.card = N ∧ ¬ r ∣ X.card := by
    rcases hunsplit with hnrS | hnrT
    · exact ⟨S, T, hd, hprimS, hprimT, horbS, horbT, hST, hnrS⟩
    · exact ⟨T, S, isFormallyDual_symm hd, hprimT, hprimS, horbT, horbS, by rw [mul_comm, hST], hnrT⟩
  obtain ⟨X, Y, hdXY, hprimX, hprimY, horbX, horbY, hXY, hnrX⟩ := horient
  obtain ⟨sa, sb, sr, ta, tb, tr, hA, hB, hR, hXcard, hYcard⟩ :=
    factor_three_pow hp hq hr hpq hpr hqr hN hXY hdXY.1.card_pos hdXY.2.1.card_pos
  have hsr0 : sr = 0 := by
    by_contra hne
    apply hnrX
    rw [hXcard]
    exact dvd_mul_of_dvd_right (dvd_pow_self r hne) _
  have htrc : tr = c := by omega
  subst hsr0 htrc
  have hsb : sb = 0 ∨ sb = 1 ∨ sb = 2 ∨ sb = 3 := by omega
  rcases hsb with rfl | rfl | rfl | rfl
  · have htb : tb = 3 := by omega
    subst htb
    exact kill_b3_sb0 hp hq hr hpq hpr hqr ha hA hN hdXY hprimX hprimY horbX horbY hXcard hYcard
  · have htb : tb = 2 := by omega
    subst htb
    exact kill_b3_sb1 hp hq hr hpq hpr hqr ha hc hA hN hdXY hprimX hprimY horbX horbY hXcard hYcard
  · have htb : tb = 1 := by omega
    subst htb
    exact kill_b3_sb2 hp hq hr hpq hpr hqr ha hc hA hN hdXY hprimX hprimY horbX horbY hXcard hYcard
  · have htb : tb = 0 := by omega
    subst htb
    exact kill_b3_sb3 hp hq hr hpq hpr hqr ha hA hN hdXY hprimX hprimY horbX horbY hXcard hYcard


private lemma two_mul_U_pq_le_sq_of_nu1_zero {N a b c p q r : ℕ} [NeZero N]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hN : N = p ^ a * q ^ b * r ^ c)
    {S : Finset (ZMod N)} (hSne : S.Nonempty) (hprim : IsPrimitive S)
    (horb : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u * y) = nu S y)
    (hnu1 : nu S 1 = 0) :
    2 * ((S ×ˢ S).filter fun z => ¬ p ∣ (z.1 - z.2).val ∧ ¬ q ∣ (z.1 - z.2).val).card ≤
      S.card ^ 2 := by
  have hpN : p ∣ N := (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _) _).trans (dvd_of_eq hN.symm)
  have hqN : q ∣ N := (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _) _).trans (dvd_of_eq hN.symm)
  have hrN : r ∣ N := (dvd_mul_of_dvd_right (dvd_pow_self r (by omega)) _).trans (dvd_of_eq hN.symm)
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have : NeZero r := ⟨hr.ne_zero⟩
  let fp := ZMod.castHom hpN (ZMod p)
  let fq := ZMod.castHom hqN (ZMod q)
  let fr := ZMod.castHom hrN (ZMod r)
  let U := (S ×ˢ S).filter fun z => ¬ p ∣ (z.1 - z.2).val ∧ ¬ q ∣ (z.1 - z.2).val
  have hmod_iff : ∀ {l : ℕ} [NeZero l] (hl : l ∣ N) (x y : ZMod N),
      ZMod.castHom hl (ZMod l) x = ZMod.castHom hl (ZMod l) y ↔ l ∣ (x - y).val := by
    intro l _ hl x y
    rw [← sub_eq_zero, ← map_sub]
    have hval : ZMod.castHom hl (ZMod l) (x - y) = ((x - y).val : ZMod l) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val (x - y)]
      rw [map_natCast]
    rw [hval, ZMod.natCast_eq_zero_iff]
  have hno_unit : ∀ x ∈ S, ∀ y ∈ S, fp x ≠ fp y → fq x ≠ fq y → fr x = fr y := by
    intro x hx y hy hpx hqy
    by_contra hrz
    have hnp : ¬ p ∣ (x - y).val := mt (hmod_iff hpN x y).mpr hpx
    have hnq : ¬ q ∣ (x - y).val := mt (hmod_iff hqN x y).mpr hqy
    have hnr : ¬ r ∣ (x - y).val := mt (hmod_iff hrN x y).mpr hrz
    have hcop_p : (x - y).val.Coprime (p ^ a) := ((hp.coprime_iff_not_dvd.mpr hnp).symm).pow_right a
    have hcop_q : (x - y).val.Coprime (q ^ b) := ((hq.coprime_iff_not_dvd.mpr hnq).symm).pow_right b
    have hcop_r : (x - y).val.Coprime (r ^ c) := ((hr.coprime_iff_not_dvd.mpr hnr).symm).pow_right c
    have hgcd1 : (x - y).val.gcd N = 1 := by
      rw [congrArg (Nat.gcd _) hN]
      exact ((hcop_p.mul_right hcop_q).mul_right hcop_r).gcd_eq_one
    have hnu_pos : 0 < nu S (x - y) := by
      unfold nu
      exact card_pos.mpr ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, rfl⟩⟩
    rw [nu_eq_of_gcd horb (x - y), hgcd1, Nat.cast_one, hnu1] at hnu_pos
    omega
  have hbip : ∀ P Q : Finset (ZMod N), P.card + Q.card ≤ S.card →
      U ⊆ (P ×ˢ Q) ∪ (Q ×ˢ P) → 2 * U.card ≤ S.card ^ 2 := by
    intro P Q hsum hsub
    have h1 : U.card ≤ 2 * P.card * Q.card := by
      have hle := (card_le_card hsub).trans (card_union_le _ _)
      rw [card_product, card_product] at hle
      linarith only [hle]
    have h2 : 4 * P.card * Q.card ≤ (P.card + Q.card) ^ 2 := by
      have hz : (0 : ℤ) ≤ ((P.card : ℤ) - (Q.card : ℤ)) ^ 2 := sq_nonneg _
      have hz2 : 4 * (P.card : ℤ) * (Q.card : ℤ) ≤ ((P.card : ℤ) + (Q.card : ℤ)) ^ 2 := by
        nlinarith only [hz]
      exact_mod_cast hz2
    have h3 : (P.card + Q.card) ^ 2 ≤ S.card ^ 2 := Nat.pow_le_pow_left hsum 2
    linarith only [h1, h2, h3]
  have hcross : ∀ x0 : ZMod p, ∀ y0 : ZMod q, (∀ x ∈ S, fp x = x0 ∨ fq x = y0) →
      2 * U.card ≤ S.card ^ 2 := by
    intro x0 y0 hcov
    let P := S.filter fun x => fq x ≠ y0
    let Q := S.filter fun x => fp x ≠ x0
    have hdisj : Disjoint P Q := by
      rw [Finset.disjoint_left]
      intro x hxP hxQ
      rcases hcov x (mem_filter.mp hxP).1 with hp_eq | hq_eq
      · exact (mem_filter.mp hxQ).2 hp_eq
      · exact (mem_filter.mp hxP).2 hq_eq
    have hsum : P.card + Q.card ≤ S.card := by
      rw [← card_union_of_disjoint hdisj]
      exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    refine hbip P Q hsum ?_
    rintro ⟨x, y⟩ hxy
    obtain ⟨hmem, hnp, hnq⟩ := mem_filter.mp hxy
    obtain ⟨hx, hy⟩ := mem_product.mp hmem
    have hpx : fp x ≠ fp y := mt (hmod_iff hpN x y).mp hnp
    have hqy : fq x ≠ fq y := mt (hmod_iff hqN x y).mp hnq
    by_cases hfx : fp x = x0
    · have hfy : fp y ≠ x0 := by rw [← hfx]; exact hpx.symm
      have hqy0 : fq y = y0 := (hcov y hy).resolve_left hfy
      have hqx0 : fq x ≠ y0 := by rw [← hqy0]; exact hqy
      exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨hx, hqx0⟩, mem_filter.mpr ⟨hy, hfy⟩⟩)
    · have hqx0 : fq x = y0 := (hcov x hx).resolve_left hfx
      have hqy0 : fq y ≠ y0 := by rw [← hqx0]; exact hqy.symm
      exact mem_union_right _ (mem_product.mpr ⟨mem_filter.mpr ⟨hx, hfx⟩, mem_filter.mpr ⟨hy, hqy0⟩⟩)
  have htwo_p : ∀ x1 x2 : ZMod p, (∀ x ∈ S, fp x = x1 ∨ fp x = x2) →
      2 * U.card ≤ S.card ^ 2 := by
    intro x1 x2 hcov
    let P := S.filter fun x => fp x = x1
    let Q := S.filter fun x => ¬ fp x = x1
    have hsum : P.card + Q.card ≤ S.card := by
      rw [card_filter_add_card_filter_not]
    refine hbip P Q hsum ?_
    rintro ⟨x, y⟩ hxy
    obtain ⟨hmem, hnp, _⟩ := mem_filter.mp hxy
    obtain ⟨hx, hy⟩ := mem_product.mp hmem
    have hpx : fp x ≠ fp y := mt (hmod_iff hpN x y).mp hnp
    by_cases hfx : fp x = x1
    · have hfy : ¬ fp y = x1 := by rw [← hfx]; exact hpx.symm
      exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨hx, hfx⟩, mem_filter.mpr ⟨hy, hfy⟩⟩)
    · have hfx2 : fp x = x2 := (hcov x hx).resolve_left hfx
      have hfy1 : fp y = x1 := by
        rcases hcov y hy with h1 | h2
        · exact h1
        · exact absurd (hfx2.trans h2.symm) hpx
      exact mem_union_right _ (mem_product.mpr ⟨mem_filter.mpr ⟨hx, hfx⟩, mem_filter.mpr ⟨hy, hfy1⟩⟩)
  obtain ⟨u, hu⟩ := hSne
  have hSne0 : S.Nonempty := ⟨u, hu⟩
  by_cases h1 : ∀ x ∈ S, fp x = fp u ∨ fq x = fq u
  · exact hcross (fp u) (fq u) h1
  · push Not at h1
    obtain ⟨v, hv, hvp, hvq⟩ := h1
    have hvr : fr v = fr u := hno_unit v hv u hu hvp hvq
    have hw_ex : ∃ w ∈ S, fr w ≠ fr u := by
      obtain ⟨a0, ha0, b0, hb0, hnr, _⟩ := exists_two_prime_diff hSne0 hprim hr hr hrN hrN
      have hne : fr a0 ≠ fr b0 := mt (hmod_iff hrN a0 b0).mp hnr
      by_cases ha0u : fr a0 = fr u
      · exact ⟨b0, hb0, by rw [← ha0u]; exact hne.symm⟩
      · exact ⟨a0, ha0, ha0u⟩
    obtain ⟨w, hw, hwr⟩ := hw_ex
    have hz_pair : ∀ z ∈ S, fr z ≠ fr u →
        (fp z = fp u ∧ fq z = fq v) ∨ (fp z = fp v ∧ fq z = fq u) := by
      intro z hz hzr
      have hzu : fp z = fp u ∨ fq z = fq u := by
        by_contra hc'; push Not at hc'; exact hzr (hno_unit z hz u hu hc'.1 hc'.2)
      have hzv : fp z = fp v ∨ fq z = fq v := by
        by_contra hc'; push Not at hc'
        exact hzr ((hno_unit z hz v hv hc'.1 hc'.2).trans hvr)
      rcases hzu with hp1 | hq1
      · rcases hzv with hp2 | hq2
        · exact absurd (hp2.symm.trans hp1) hvp
        · exact Or.inl ⟨hp1, hq2⟩
      · rcases hzv with hp2 | hq2
        · exact Or.inr ⟨hp2, hq1⟩
        · exact absurd (hq2.symm.trans hq1) hvq
    by_cases hA : ∀ z ∈ S, fr z ≠ fr u → fp z = fp u ∧ fq z = fq v
    · have hw_eq : fp w = fp u ∧ fq w = fq v := hA w hw hwr
      refine hcross (fp u) (fq v) fun x hx => ?_
      by_cases hxr : fr x = fr u
      · by_contra hc'; push Not at hc'
        have hxw : fr x = fr w := hno_unit x hx w hw (by rw [hw_eq.1]; exact hc'.1) (by rw [hw_eq.2]; exact hc'.2)
        exact hwr (hxw.symm.trans hxr)
      · exact Or.inl (hA x hx hxr).1
    · push Not at hA
      obtain ⟨w2, hw2, hw2r, hw2n⟩ := hA
      have hw2_eq : fp w2 = fp v ∧ fq w2 = fq u :=
        (hz_pair w2 hw2 hw2r).resolve_left fun h => hw2n h.1 h.2
      by_cases hB : ∀ z ∈ S, fr z ≠ fr u → fp z = fp v ∧ fq z = fq u
      · refine hcross (fp v) (fq u) fun x hx => ?_
        by_cases hxr : fr x = fr u
        · by_contra hc'; push Not at hc'
          have hxw : fr x = fr w2 := hno_unit x hx w2 hw2
            (by rw [hw2_eq.1]; exact hc'.1) (by rw [hw2_eq.2]; exact hc'.2)
          exact hw2r (hxw.symm.trans hxr)
        · exact Or.inl (hB x hx hxr).1
      · push Not at hB
        obtain ⟨w1, hw1, hw1r, hw1n⟩ := hB
        have hw1_eq : fp w1 = fp u ∧ fq w1 = fq v :=
          (hz_pair w1 hw1 hw1r).resolve_right fun h => hw1n h.1 h.2
        refine htwo_p (fp u) (fp v) fun x hx => ?_
        by_cases hxr : fr x = fr u
        · by_contra hc'; push Not at hc'
          have hq1 : fq x = fq v := by
            by_contra hq1'
            have hxw : fr x = fr w1 := hno_unit x hx w1 hw1
              (by rw [hw1_eq.1]; exact hc'.1) (by rw [hw1_eq.2]; exact hq1')
            exact hw1r (hxw.symm.trans hxr)
          have hq2 : fq x = fq u := by
            by_contra hq2'
            have hxw : fr x = fr w2 := hno_unit x hx w2 hw2
              (by rw [hw2_eq.1]; exact hc'.2) (by rw [hw2_eq.2]; exact hq2')
            exact hw2r (hxw.symm.trans hxr)
          exact hvq (hq1.symm.trans hq2)
        · rcases hz_pair x hx hxr with h | h
          · exact Or.inl h.1
          · exact Or.inr h.1

private lemma kill_b2_sb0 {N a c p q r sa ta : ℕ} [NeZero N]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (ha : 1 ≤ a) (hA : sa + ta = a) (hN : N = p ^ a * q ^ 2 * r ^ c)
    {S T : Finset (ZMod N)} (hd : IsFormallyDual S T) (hprimS : IsPrimitive S) (hprimT : IsPrimitive T)
    (horbS : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u * y) = nu S y)
    (horbT : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u * y) = nu T y)
    (hS : S.card = p ^ sa * q ^ 0 * r ^ 0) (hT : T.card = p ^ ta * q ^ 2 * r ^ c) : False := by
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  have hpaN : p ^ a ∣ N := (dvd_mul_of_dvd_left (dvd_mul_right _ _) _).trans (dvd_of_eq hN.symm)
  obtain ⟨DS, hDS_pos, _, hDS_le⟩ := one_power hp (by omega) hpaN hd hprimS horbS
  have ha_le_2sa : a ≤ 2 * sa := by
    have h1 : p ^ a ≤ p ^ (2 * sa) := by
      calc p ^ a = p ^ a * 1 := (mul_one _).symm
        _ ≤ p ^ a * DS := Nat.mul_le_mul_left _ hDS_pos
        _ ≤ S.card ^ 2 := hDS_le
        _ = p ^ (2 * sa) := by rw [hS]; ring
    exact (Nat.pow_le_pow_iff_right hp.one_lt).mp h1
  obtain ⟨DT, hDT_pos, hDT_dvd, hDT_le⟩ :=
    one_power hp (by omega) hpaN (isFormallyDual_symm hd) hprimT horbT
  have hDT_ge : q ^ 4 * r ^ (2 * c) ≤ DT := by
    have hcop : (q ^ 4 * r ^ (2 * c)).Coprime (p ^ a * p ^ sa) := by
      have h1 : (q ^ 4).Coprime (p ^ a * p ^ sa) :=
        (((Nat.coprime_primes hq hp).mpr hpq.symm).pow_left _ |>.pow_right _).mul_right
          (((Nat.coprime_primes hq hp).mpr hpq.symm).pow_left _ |>.pow_right _)
      have h2 : (r ^ (2 * c)).Coprime (p ^ a * p ^ sa) :=
        (((Nat.coprime_primes hr hp).mpr hpr.symm).pow_left _ |>.pow_right _).mul_right
          (((Nat.coprime_primes hr hp).mpr hpr.symm).pow_left _ |>.pow_right _)
      exact h1.mul_left h2
    have hd1 : q ^ 4 * r ^ (2 * c) ∣ (p ^ a * p ^ sa) * DT := by
      have hT2 : T.card ^ 2 = p ^ (2 * ta) * (q ^ 4 * r ^ (2 * c)) := by rw [hT]; ring
      have hS1 : S.card = p ^ sa := by rw [hS]; ring
      rw [hT2, hS1] at hDT_dvd
      exact (dvd_mul_left _ _).trans (hDT_dvd.trans (dvd_of_eq (by ring)))
    exact Nat.le_of_dvd hDT_pos (hcop.dvd_of_dvd_mul_left hd1)
  have ha_le_2ta : a ≤ 2 * ta := by
    have h1 : p ^ a * (q ^ 4 * r ^ (2 * c)) ≤ p ^ (2 * ta) * (q ^ 4 * r ^ (2 * c)) := by
      calc p ^ a * (q ^ 4 * r ^ (2 * c)) ≤ p ^ a * DT := Nat.mul_le_mul_left _ hDT_ge
        _ ≤ T.card ^ 2 := hDT_le
        _ = p ^ (2 * ta) * (q ^ 4 * r ^ (2 * c)) := by rw [hT]; ring
    have h2 : p ^ a ≤ p ^ (2 * ta) :=
      Nat.le_of_mul_le_mul_right h1 (Nat.mul_pos (pow_pos hq.pos _) (pow_pos hr.pos _))
    exact (Nat.pow_le_pow_iff_right hp.one_lt).mp h2
  have h2sa : 2 * sa = a := by omega
  have h1 := (proj_three_pow hp hq hr hpq hpr hqr ha (by omega) hN hd hprimS horbS hS hT).2.1 rfl
  have hlt : p ^ (a - 1) * (p - 1) * q ^ 2 < p ^ a := by
    have hpow : p ^ (a - 1) ≤ p ^ (a - 1 + (2 * sa - (a + ta))) :=
      Nat.pow_le_pow_right hp.pos (by omega)
    calc p ^ (a - 1) * (p - 1) * q ^ 2
        ≤ p ^ (a - 1 + (2 * sa - (a + ta))) * (p - 1) * q ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpow)
      _ = p ^ (a - 1 + (2 * sa - (a + ta))) * (p - 1) * q ^ (2 + (2 * 0 - (2 + 2))) * r ^ (2 * 0 - c) := by
          norm_num
      _ < p ^ (2 * sa) * q ^ (2 * 0) * r ^ (2 * 0) := h1
      _ = p ^ a := by rw [h2sa]; ring
  have hp_pow : p ^ a = p ^ (a - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel ha]
  rw [hp_pow, mul_assoc] at hlt
  have hlt' : (p - 1) * q ^ 2 < p := Nat.lt_of_mul_lt_mul_left hlt
  have hpm : p - 1 + 1 = p := by omega
  have hq4 : 4 ≤ q ^ 2 := by nlinarith only [hq2]
  nlinarith only [hp2, hq4, hlt', hpm]

private lemma kill_b2_sb2 {N a c p q r sa ta : ℕ} [NeZero N]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (ha : 1 ≤ a) (hc : 1 ≤ c) (hA : sa + ta = a) (hN : N = p ^ a * q ^ 2 * r ^ c)
    {S T : Finset (ZMod N)} (hd : IsFormallyDual S T) (hprimS : IsPrimitive S) (hprimT : IsPrimitive T)
    (horbS : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u * y) = nu S y)
    (horbT : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u * y) = nu T y)
    (hS : S.card = p ^ sa * q ^ 2 * r ^ 0) (hT : T.card = p ^ ta * q ^ 0 * r ^ c) : False := by
  have hp2 : 2 ≤ p := hp.two_le
  have hr2 : 2 ≤ r := hr.two_le
  have hpaN : p ^ a ∣ N := (dvd_mul_of_dvd_left (dvd_mul_right _ _) _).trans (dvd_of_eq hN.symm)
  obtain ⟨DT, hDT_pos, hDT_dvd, hDT_le⟩ :=
    one_power hp (by omega) hpaN (isFormallyDual_symm hd) hprimT horbT
  have hDT_ge : r ^ (2 * c) ≤ DT := by
    have hcop : (r ^ (2 * c)).Coprime (p ^ a * p ^ sa * q ^ 2) :=
      ((((Nat.coprime_primes hr hp).mpr hpr.symm).pow_left _ |>.pow_right _).mul_right
        (((Nat.coprime_primes hr hp).mpr hpr.symm).pow_left _ |>.pow_right _)).mul_right
        (((Nat.coprime_primes hr hq).mpr hqr.symm).pow_left _ |>.pow_right _)
    have hd1 : r ^ (2 * c) ∣ (p ^ a * p ^ sa * q ^ 2) * DT := by
      have hT2 : T.card ^ 2 = p ^ (2 * ta) * r ^ (2 * c) := by rw [hT]; ring
      have hS1 : S.card = p ^ sa * q ^ 2 := by rw [hS]; ring
      rw [hT2, hS1] at hDT_dvd
      exact (dvd_mul_left _ _).trans (hDT_dvd.trans (dvd_of_eq (by ring)))
    exact Nat.le_of_dvd hDT_pos (hcop.dvd_of_dvd_mul_left hd1)
  have h2sa_le : 2 * sa ≤ a := by
    have h1 : p ^ a * r ^ (2 * c) ≤ p ^ (2 * ta) * r ^ (2 * c) := by
      calc p ^ a * r ^ (2 * c) ≤ p ^ a * DT := Nat.mul_le_mul_left _ hDT_ge
        _ ≤ T.card ^ 2 := hDT_le
        _ = p ^ (2 * ta) * r ^ (2 * c) := by rw [hT]; ring
    have h2 : p ^ a ≤ p ^ (2 * ta) := Nat.le_of_mul_le_mul_right h1 (pow_pos hr.pos _)
    have h3 : a ≤ 2 * ta := (Nat.pow_le_pow_iff_right hp.one_lt).mp h2
    omega
  have hNpr : N = p ^ a * r ^ c * q ^ 2 := by rw [hN]; ring
  have hSpr : S.card = p ^ sa * r ^ 0 * q ^ 2 := by rw [hS]; ring
  have hTpr : T.card = p ^ ta * r ^ c * q ^ 0 := by rw [hT]; ring
  have h1 := (proj_three_pow hp hr hq hpr hpq hqr.symm ha hc hNpr hd hprimS horbS hSpr hTpr).2.1 rfl
  have hlt : p ^ (a - 1) * (p - 1) * r ^ c * q ^ 4 < p ^ a * q ^ 4 := by
    have hpow : p ^ (a - 1) ≤ p ^ (a - 1 + (2 * sa - (a + ta))) :=
      Nat.pow_le_pow_right hp.pos (by omega)
    have hpsa : p ^ (2 * sa) ≤ p ^ a := Nat.pow_le_pow_right hp.pos h2sa_le
    calc p ^ (a - 1) * (p - 1) * r ^ c * q ^ 4
        ≤ p ^ (a - 1 + (2 * sa - (a + ta))) * (p - 1) * r ^ c * q ^ 4 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpow))
      _ = p ^ (a - 1 + (2 * sa - (a + ta))) * (p - 1) * r ^ (c + (2 * 0 - (c + c))) * q ^ (2 * 2 - 0) := by
          norm_num
      _ < p ^ (2 * sa) * r ^ (2 * 0) * q ^ (2 * 2) := h1
      _ = p ^ (2 * sa) * q ^ 4 := by ring
      _ ≤ p ^ a * q ^ 4 := Nat.mul_le_mul_right _ hpsa
  have hlt1 : p ^ (a - 1) * (p - 1) * r ^ c < p ^ a :=
    Nat.lt_of_mul_lt_mul_right hlt
  have hp_pow : p ^ a = p ^ (a - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel ha]
  rw [hp_pow, mul_assoc] at hlt1
  have hlt2 : (p - 1) * r ^ c < p := Nat.lt_of_mul_lt_mul_left hlt1
  have hrc : r ≤ r ^ c := by
    calc r = r ^ 1 := (pow_one r).symm
      _ ≤ r ^ c := Nat.pow_le_pow_right hr.pos hc
  have hlt3 : (p - 1) * r < p :=
    lt_of_le_of_lt (Nat.mul_le_mul_left (p - 1) hrc) hlt2
  by_cases hp_eq2 : p = 2
  · subst hp_eq2; omega
  · have hp3 : 3 ≤ p := by omega
    have hpm : p - 1 + 1 = p := by omega
    nlinarith only [hp3, hr2, hlt3, hpm]

private lemma kill_b2_sb1_nu1_zero {N a c p q r sa M R M2 : ℕ} [NeZero N] [NeZero M] [NeZero R] [NeZero M2]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (ha : 1 ≤ a) (hc : 1 ≤ c) (hq3 : 3 ≤ q)
    (hM_eq : M = p ^ a * q ^ 2) (hR_eq : R = r ^ c) (hM2_eq : M2 = p ^ a * r ^ c)
    (hN : N = p ^ a * q ^ 2 * r ^ c) (hN_MR : N = M * R) (hMN : M ∣ N) (hM2N : M2 ∣ N)
    (hpN : p ∣ N) (hrN : r ∣ N)
    {S T : Finset (ZMod N)} (hd : IsFormallyDual S T) (hprimS : IsPrimitive S)
    (horbS : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u * y) = nu S y)
    (hS_sq : S.card ^ 2 = M) (hT : T.card = p ^ sa * q ^ 1 * r ^ c)
    (hM_tot_eq : p * q * M.totient = (p - 1) * (q - 1) * M)
    (hM2_tot_eq : p * M2.totient = (p - 1) * R.totient * p ^ a)
    (hDM_pos : 1 ≤ ((S ×ˢ S).filter fun z => ZMod.castHom hMN (ZMod M) (z.1 - z.2) = 1).card)
    (hnu1 : nu S 1 = 0) : False := by
  have hp2 : 2 ≤ p := hp.two_le
  have hr2 : 2 ≤ r := hr.two_le
  have hM_pos : 0 < M := NeZero.pos M
  let UM := (S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime M
  let DM := ((S ×ˢ S).filter fun z => ZMod.castHom hMN (ZMod M) (z.1 - z.2) = 1).card
  have hUM_eq : UM.card = M.totient * DM := card_coprime_eq_totient_mul hMN horbS
  let UM2 := (S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime M2
  let DM2 := ((S ×ˢ S).filter fun z => ZMod.castHom hM2N (ZMod M2) (z.1 - z.2) = 1).card
  have hUM2_eq : UM2.card = M2.totient * DM2 := card_coprime_eq_totient_mul hM2N horbS
  have hUM2_pos : 0 < UM2.card := by
    obtain ⟨x, hx, y, hy, hnp, hnr⟩ := exists_two_prime_diff hd.1 hprimS hp hr hpN hrN
    refine card_pos.mpr ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, ?_⟩⟩
    rw [hM2_eq]
    exact ((hp.coprime_iff_not_dvd.mpr hnp).symm.pow_right a).mul_right
      ((hr.coprime_iff_not_dvd.mpr hnr).symm.pow_right c)
  have hDM2_pos : 0 < DM2 := by
    by_contra h0
    have h0' : DM2 = 0 := by omega
    rw [h0', mul_zero] at hUM2_eq
    omega
  have hDM2_ge_q : q ≤ DM2 := by
    have hdvd := card_sq_dvd_proj_diff hM2N hd
    change S.card ^ 2 ∣ M2 * T.card * DM2 at hdvd
    have hS2 : S.card ^ 2 = (p ^ a * q) * q := by rw [hS_sq, hM_eq]; ring
    have hM2T : M2 * T.card * DM2 = (p ^ a * q) * ((p ^ sa * r ^ (2 * c)) * DM2) := by
      rw [hM2_eq, hT]; ring
    rw [hS2, hM2T] at hdvd
    have hdvd' : q ∣ (p ^ sa * r ^ (2 * c)) * DM2 :=
      (mul_dvd_mul_iff_left (Nat.mul_ne_zero (pow_ne_zero _ hp.ne_zero) hq.ne_zero)).mp hdvd
    have hcop : q.Coprime (p ^ sa * r ^ (2 * c)) :=
      (((Nat.coprime_primes hq hp).mpr hpq.symm).pow_right _).mul_right
        (((Nat.coprime_primes hq hr).mpr hqr).pow_right _)
    exact Nat.le_of_dvd hDM2_pos (hcop.dvd_of_dvd_mul_left hdvd')
  have hdisj : Disjoint UM UM2 := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    have h1 := (mem_filter.mp hz1).2
    have h2 := (mem_filter.mp hz2).2
    have hcopR : (z.1 - z.2).val.Coprime R :=
      h2.coprime_dvd_right (by rw [hM2_eq, hR_eq]; exact dvd_mul_left _ _)
    have hgcd1 : (z.1 - z.2).val.gcd N = 1 := by
      rw [congrArg (Nat.gcd _) hN_MR]
      exact (h1.mul_right hcopR).gcd_eq_one
    have hnu_pos : 0 < nu S (z.1 - z.2) := by
      unfold nu
      exact card_pos.mpr ⟨z, mem_filter.mpr ⟨(mem_filter.mp hz1).1, rfl⟩⟩
    rw [nu_eq_of_gcd horbS (z.1 - z.2), hgcd1, Nat.cast_one, hnu1] at hnu_pos
    omega
  let Up := (S ×ˢ S).filter fun z => ¬ p ∣ (z.1 - z.2).val
  have hsub : UM ∪ UM2 ⊆ Up := by
    refine union_subset ?_ ?_
    · intro z hz
      obtain ⟨hm, hcM⟩ := mem_filter.mp hz
      have hpM : p ∣ M := by rw [hM_eq]; exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
      exact mem_filter.mpr ⟨hm, hp.coprime_iff_not_dvd.mp (hcM.coprime_dvd_right hpM).symm⟩
    · intro z hz
      obtain ⟨hm, hcM2⟩ := mem_filter.mp hz
      have hpM2 : p ∣ M2 := by rw [hM2_eq]; exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
      exact mem_filter.mpr ⟨hm, hp.coprime_iff_not_dvd.mp (hcM2.coprime_dvd_right hpM2).symm⟩
  have hsum_le : UM.card + UM2.card ≤ Up.card := by
    rw [← card_union_of_disjoint hdisj]
    exact card_le_card hsub
  have hcs : p * Up.card ≤ (p - 1) * M := by
    rw [← hS_sq]
    exact (cauchy_schwarz_mod S hp hpN).1
  have hUM_lb : (p - 1) * (q - 1) * M ≤ p * q * UM.card := by
    rw [← hM_tot_eq, hUM_eq]
    calc p * q * M.totient = p * q * (M.totient * 1) := by ring
      _ ≤ p * q * (M.totient * DM) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hDM_pos)
  have hUM2_lb : (p - 1) * R.totient * M ≤ p * q * UM2.card := by
    rw [hUM2_eq]
    calc (p - 1) * R.totient * M
        = ((p - 1) * R.totient * p ^ a) * q ^ 2 := by rw [hM_eq]; ring
      _ = (p * M2.totient) * q ^ 2 := by rw [hM2_tot_eq]
      _ = p * q * (M2.totient * q) := by ring
      _ ≤ p * q * (M2.totient * DM2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hDM2_ge_q)
  have hineq : (p - 1) * M * (q - 1 + R.totient) ≤ (p - 1) * M * q := by
    calc (p - 1) * M * (q - 1 + R.totient)
        = (p - 1) * (q - 1) * M + (p - 1) * R.totient * M := by ring
      _ ≤ p * q * UM.card + p * q * UM2.card := Nat.add_le_add hUM_lb hUM2_lb
      _ = q * (p * (UM.card + UM2.card)) := by ring
      _ ≤ q * (p * Up.card) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsum_le)
      _ ≤ q * ((p - 1) * M) := Nat.mul_le_mul_left _ hcs
      _ = (p - 1) * M * q := by ring
  have hRtot_le1 : R.totient ≤ 1 := by
    have hle := Nat.le_of_mul_le_mul_left hineq (Nat.mul_pos (by omega) hM_pos)
    omega
  have hr_eq2 : r = 2 := by
    rw [hR_eq, Nat.totient_prime_pow hr hc] at hRtot_le1
    have h1 : 1 ≤ r ^ (c - 1) := pow_pos hr.pos _
    by_contra hne
    have h2 : 2 ≤ r - 1 := by omega
    have h3 : 2 ≤ r ^ (c - 1) * (r - 1) := by nlinarith only [h1, h2]
    omega
  have hp3 : 3 ≤ p := by omega
  have hUM_sub_pq : UM ⊆ (S ×ˢ S).filter fun z => ¬ p ∣ (z.1 - z.2).val ∧ ¬ q ∣ (z.1 - z.2).val := by
    intro z hz
    obtain ⟨hm, hcM⟩ := mem_filter.mp hz
    have hpM : p ∣ M := by rw [hM_eq]; exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
    have hqM : q ∣ M := by rw [hM_eq]; exact dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _
    exact mem_filter.mpr ⟨hm,
      hp.coprime_iff_not_dvd.mp (hcM.coprime_dvd_right hpM).symm,
      hq.coprime_iff_not_dvd.mp (hcM.coprime_dvd_right hqM).symm⟩
  have h2UM : 2 * UM.card ≤ M := by
    rw [← hS_sq]
    exact (Nat.mul_le_mul_left 2 (card_le_card hUM_sub_pq)).trans
      (two_mul_U_pq_le_sq_of_nu1_zero hp hq hr ha (by omega) hc hN hd.1 hprimS horbS hnu1)
  have h2Mtot : 2 * M.totient ≤ M := by
    have h1 : M.totient ≤ UM.card := by
      rw [hUM_eq]
      calc M.totient = M.totient * 1 := (mul_one _).symm
        _ ≤ M.totient * DM := Nat.mul_le_mul_left _ hDM_pos
    omega
  have hmul_c : (2 * (p - 1) * (q - 1)) * M ≤ (p * q) * M := by
    calc (2 * (p - 1) * (q - 1)) * M = 2 * ((p - 1) * (q - 1) * M) := by ring
      _ = 2 * (p * q * M.totient) := by rw [hM_tot_eq]
      _ = p * q * (2 * M.totient) := by ring
      _ ≤ p * q * M := Nat.mul_le_mul_left _ h2Mtot
  have hbad : 2 * (p - 1) * (q - 1) ≤ p * q := Nat.le_of_mul_le_mul_right hmul_c hM_pos
  have hpm : p - 1 + 1 = p := by omega
  have hqm : q - 1 + 1 = q := by omega
  have hpq_strict : 5 ≤ p ∨ 5 ≤ q := by
    by_contra hc'; push Not at hc'
    have hp_34 : p = 3 := by
      have : p ≠ 4 := fun h => by rw [h] at hp; exact absurd hp (by decide)
      omega
    have hq_34 : q = 3 := by
      have : q ≠ 4 := fun h => by rw [h] at hq; exact absurd hq (by decide)
      omega
    exact hpq (hp_34.trans hq_34.symm)
  rcases hpq_strict with hp5 | hq5
  · nlinarith only [hp5, hq3, hbad, hpm, hqm]
  · nlinarith only [hp3, hq5, hbad, hpm, hqm]

private lemma kill_b2_sb1_nu1_pos {N c p q r M R : ℕ} [NeZero N] [NeZero M] [NeZero R]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hc : 1 ≤ c) (hq3 : 3 ≤ q)
    (hR_eq : R = r ^ c) (hN_MR : N = M * R) (hcop_MR : M.Coprime R)
    (hMN : M ∣ N) (hrN : r ∣ N)
    {S : Finset (ZMod N)}
    (horbS : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u * y) = nu S y)
    (hS_sq : S.card ^ 2 = M)
    (hM_tot_eq : p * q * M.totient = (p - 1) * (q - 1) * M)
    (hUM_lt : ((S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime M).card < M)
    (hnu1_pos : 1 ≤ nu S 1) : False := by
  have hp2 : 2 ≤ p := hp.two_le
  have hr2 : 2 ≤ r := hr.two_le
  have hM_pos : 0 < M := NeZero.pos M
  have hR_pos : 0 < R := NeZero.pos R
  let UM := (S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime M
  let DM := ((S ×ˢ S).filter fun z => ZMod.castHom hMN (ZMod M) (z.1 - z.2) = 1).card
  have hUM_eq : UM.card = M.totient * DM := card_coprime_eq_totient_mul hMN horbS
  have hRtot_DM : R.totient * nu S 1 ≤ DM :=
    totient_mul_nu1_le_proj_diff hcop_MR hN_MR hMN horbS
  have hDM_bound : (p - 1) * (q - 1) * DM < p * q := by
    have hlt : (p - 1) * (q - 1) * DM * M < p * q * M := by
      calc (p - 1) * (q - 1) * DM * M = ((p - 1) * (q - 1) * M) * DM := by ring
        _ = (p * q * M.totient) * DM := by rw [hM_tot_eq]
        _ = p * q * UM.card := by rw [hUM_eq]; ring
        _ < p * q * M := Nat.mul_lt_mul_of_pos_left hUM_lt (Nat.mul_pos hp.pos hq.pos)
    exact Nat.lt_of_mul_lt_mul_right hlt
  let UN := (S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime N
  have hUN_card : UN.card = N.totient * nu S 1 := by
    have h := card_coprime_eq_totient_mul (dvd_refl N) horbS
    have hid : ((S ×ˢ S).filter fun z => ZMod.castHom (dvd_refl N) (ZMod N) (z.1 - z.2) = 1).card =
        nu S 1 := by
      unfold nu
      congr 1
      ext z
      simp [ZMod.castHom_self, eq_comm]
    rw [hid] at h
    exact h
  have hUN_sub_UM : UN ⊆ UM := by
    intro z hz
    obtain ⟨hm, hcN⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hm, hcN.coprime_dvd_right hMN⟩
  by_cases hp_eq2 : p = 2
  · have hr3 : 3 ≤ r := by omega
    have hDM_le2 : DM ≤ 2 := by
      have hqm : q - 1 + 1 = q := by omega
      rw [hp_eq2] at hDM_bound
      nlinarith only [hq3, hqm, hDM_bound]
    have hRtot_le2 : R.totient ≤ 2 := by
      have h1 : R.totient * 1 ≤ R.totient * nu S 1 := Nat.mul_le_mul_left _ hnu1_pos
      omega
    have hr_eq3 : r = 3 := by
      rw [hR_eq, Nat.totient_prime_pow hr hc] at hRtot_le2
      have h1 : 1 ≤ r ^ (c - 1) := pow_pos hr.pos _
      by_contra hne
      have h2 : 4 ≤ r - 1 := by
        have : r ≠ 2 := by omega
        have : r ≠ 4 := fun h => by rw [h] at hr; exact absurd hr (by decide)
        omega
      have h3 : 4 ≤ r ^ (c - 1) * (r - 1) := by nlinarith only [h1, h2]
      omega
    have hc_eq1 : c = 1 := by
      rw [hR_eq, hr_eq3, Nat.totient_prime_pow (by decide) hc] at hRtot_le2
      by_contra hne
      have h1 : 3 ≤ 3 ^ (c - 1) := by
        calc 3 = 3 ^ 1 := (pow_one 3).symm
          _ ≤ 3 ^ (c - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hq5 : 5 ≤ q := by
      have : q ≠ 3 := by omega
      have : q ≠ 4 := fun h => by rw [h] at hq; exact absurd hq (by decide)
      omega
    have hRtot_eq2 : R.totient = 2 := by
      rw [hR_eq, hr_eq3, hc_eq1, pow_one]; decide
    have hDM_eq2 : DM = 2 := by
      have h1 : 2 * 1 ≤ R.totient * nu S 1 := by rw [hRtot_eq2]; exact Nat.mul_le_mul_left 2 hnu1_pos
      omega
    have hnu1_eq1 : nu S 1 = 1 := by
      rw [hRtot_eq2, hDM_eq2] at hRtot_DM; omega
    have hNtot : N.totient = M.totient * R.totient := by
      rw [congrArg Nat.totient hN_MR, Nat.totient_mul hcop_MR]
    have hUN_eq_UM : UN = UM := by
      refine Finset.eq_of_subset_of_card_le hUN_sub_UM ?_
      rw [hUM_eq, hUN_card, hNtot, hRtot_eq2, hDM_eq2, hnu1_eq1]
      ring_nf; exact le_rfl
    have hUM_sub_U3 : UM ⊆ (S ×ˢ S).filter fun z => ¬ r ∣ (z.1 - z.2).val := by
      rw [← hUN_eq_UM]
      intro z hz
      obtain ⟨hm, hcN⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hm, hr.coprime_iff_not_dvd.mp (hcN.coprime_dvd_right hrN).symm⟩
    have hcs3 : 3 * UM.card ≤ 2 * M := by
      have h := (cauchy_schwarz_mod S hr hrN).1
      rw [hS_sq] at h
      have h1 : r * UM.card ≤ (r - 1) * M := (Nat.mul_le_mul_left r (card_le_card hUM_sub_U3)).trans h
      rw [hr_eq3] at h1
      exact h1
    have h3Mtot : 3 * M.totient ≤ M := by
      rw [hUM_eq, hDM_eq2] at hcs3
      omega
    have hmul_c : (3 * (q - 1)) * M ≤ (2 * q) * M := by
      have hM_tot2 : 2 * q * M.totient = (q - 1) * M := by
        rw [hp_eq2] at hM_tot_eq; simpa using hM_tot_eq
      calc (3 * (q - 1)) * M = 3 * ((q - 1) * M) := by ring
        _ = 3 * (2 * q * M.totient) := by rw [hM_tot2]
        _ = 2 * q * (3 * M.totient) := by ring
        _ ≤ 2 * q * M := Nat.mul_le_mul_left _ h3Mtot
    have hbad : 3 * (q - 1) ≤ 2 * q := Nat.le_of_mul_le_mul_right hmul_c hM_pos
    omega
  · have hp3 : 3 ≤ p := by omega
    have h2pq : p * q < 2 * (p - 1) * (q - 1) := by
      have hpm : p - 1 + 1 = p := by omega
      have hqm : q - 1 + 1 = q := by omega
      have hpq_strict : 5 ≤ p ∨ 5 ≤ q := by
        by_contra hc'; push Not at hc'
        have hp_34 : p = 3 := by
          have : p ≠ 4 := fun h => by rw [h] at hp; exact absurd hp (by decide)
          omega
        have hq_34 : q = 3 := by
          have : q ≠ 4 := fun h => by rw [h] at hq; exact absurd hq (by decide)
          omega
        exact hpq (hp_34.trans hq_34.symm)
      rcases hpq_strict with hp5 | hq5
      · nlinarith only [hp5, hq3, hpm, hqm]
      · nlinarith only [hp3, hq5, hpm, hqm]
    have hDM_ge1 : 1 ≤ DM := by
      have h1 : 1 ≤ R.totient := Nat.totient_pos.mpr hR_pos
      nlinarith only [h1, hnu1_pos, hRtot_DM]
    have hDM_eq1 : DM = 1 := by
      by_contra hne
      have h2 : 2 ≤ DM := by omega
      have hmul_le : 2 * ((p - 1) * (q - 1)) ≤ DM * ((p - 1) * (q - 1)) := Nat.mul_le_mul_right _ h2
      linarith only [h2pq, hmul_le, hDM_bound]
    have hRtot_eq1 : R.totient = 1 := by
      have h1 : 1 ≤ R.totient := Nat.totient_pos.mpr hR_pos
      have h2 : R.totient * 1 ≤ R.totient * nu S 1 := Nat.mul_le_mul_left _ hnu1_pos
      omega
    have hnu1_eq1 : nu S 1 = 1 := by
      rw [hRtot_eq1, hDM_eq1] at hRtot_DM; omega
    have hr_eq2 : r = 2 := by
      rw [hR_eq, Nat.totient_prime_pow hr hc] at hRtot_eq1
      have h1 : 1 ≤ r ^ (c - 1) := pow_pos hr.pos _
      by_contra hne
      have h2 : 2 ≤ r - 1 := by omega
      have h3 : 2 ≤ r ^ (c - 1) * (r - 1) := by nlinarith only [h1, h2]
      omega
    have hNtot : N.totient = M.totient * R.totient := by
      rw [congrArg Nat.totient hN_MR, Nat.totient_mul hcop_MR]
    have hUN_eq_UM : UN = UM := by
      refine Finset.eq_of_subset_of_card_le hUN_sub_UM ?_
      rw [hUM_eq, hUN_card, hNtot, hRtot_eq1, hDM_eq1, hnu1_eq1]
      ring_nf; exact le_rfl
    have hUM_sub_U2 : UM ⊆ (S ×ˢ S).filter fun z => ¬ r ∣ (z.1 - z.2).val := by
      rw [← hUN_eq_UM]
      intro z hz
      obtain ⟨hm, hcN⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hm, hr.coprime_iff_not_dvd.mp (hcN.coprime_dvd_right hrN).symm⟩
    have hcs2 : 2 * UM.card ≤ M := by
      have h := (cauchy_schwarz_mod S hr hrN).1
      rw [hS_sq] at h
      have h1 : r * UM.card ≤ (r - 1) * M := (Nat.mul_le_mul_left r (card_le_card hUM_sub_U2)).trans h
      rw [hr_eq2] at h1
      simpa using h1
    have h2Mtot : 2 * M.totient ≤ M := by
      rw [hUM_eq, hDM_eq1, mul_one] at hcs2
      exact hcs2
    have hmul_c : (2 * (p - 1) * (q - 1)) * M ≤ (p * q) * M := by
      calc (2 * (p - 1) * (q - 1)) * M = 2 * ((p - 1) * (q - 1) * M) := by ring
        _ = 2 * (p * q * M.totient) := by rw [hM_tot_eq]
        _ = p * q * (2 * M.totient) := by ring
        _ ≤ p * q * M := Nat.mul_le_mul_left _ h2Mtot
    have hbad : 2 * (p - 1) * (q - 1) ≤ p * q := Nat.le_of_mul_le_mul_right hmul_c hM_pos
    omega

private lemma kill_b2_sb1 {N a c p q r sa ta : ℕ} [NeZero N]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (ha : 1 ≤ a) (hc : 1 ≤ c) (hA : sa + ta = a) (hN : N = p ^ a * q ^ 2 * r ^ c)
    {S T : Finset (ZMod N)} (hd : IsFormallyDual S T) (hprimS : IsPrimitive S) (hprimT : IsPrimitive T)
    (horbS : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u * y) = nu S y)
    (horbT : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u * y) = nu T y)
    (hS : S.card = p ^ sa * q ^ 1 * r ^ 0) (hT : T.card = p ^ ta * q ^ 1 * r ^ c) : False := by
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  have hr2 : 2 ≤ r := hr.two_le
  have hNqp : N = q ^ 2 * p ^ a * r ^ c := by rw [hN]; ring
  have hSqp : S.card = q ^ 1 * p ^ sa * r ^ 0 := by rw [hS]; ring
  have hTqp : T.card = q ^ 1 * p ^ ta * r ^ c := by rw [hT]; ring
  have ha_le_2sa : a ≤ 2 * sa := by
    have h1 := (proj_three_pow hq hp hr hpq.symm hqr hpr (by omega) ha hNqp hd hprimS horbS hSqp hTqp).1
    have hle : q * (q - 1) * p ^ a ≤ q ^ 2 * p ^ (2 * sa) := by
      have hpow : p ^ a ≤ p ^ (a + (2 * sa - (a + ta))) := Nat.pow_le_pow_right hp.pos (by omega)
      calc q * (q - 1) * p ^ a
          ≤ q * (q - 1) * p ^ (a + (2 * sa - (a + ta))) := Nat.mul_le_mul_left _ hpow
        _ = q ^ (2 - 1 + (2 * 1 - (2 + 1))) * (q - 1) * p ^ (a + (2 * sa - (a + ta))) * r ^ (2 * 0 - c) := by
            norm_num
        _ ≤ q ^ (2 * 1) * p ^ (2 * sa) * r ^ (2 * 0) := h1
        _ = q ^ 2 * p ^ (2 * sa) := by ring
    by_contra hgt
    have ha_ge : 2 * sa + 1 ≤ a := by omega
    have hpa_ge : p * p ^ (2 * sa) ≤ p ^ a := by
      calc p * p ^ (2 * sa) = p ^ (2 * sa + 1) := by rw [pow_succ']
        _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha_ge
    have hmul : q * (q - 1) * (p * p ^ (2 * sa)) ≤ q ^ 2 * p ^ (2 * sa) :=
      (Nat.mul_le_mul_left _ hpa_ge).trans hle
    have hmul2 : (q * p ^ (2 * sa)) * ((q - 1) * p) ≤ (q * p ^ (2 * sa)) * q := by
      calc (q * p ^ (2 * sa)) * ((q - 1) * p) = q * (q - 1) * (p * p ^ (2 * sa)) := by ring
        _ ≤ q ^ 2 * p ^ (2 * sa) := hmul
        _ = (q * p ^ (2 * sa)) * q := by ring
    have hle_pq : (q - 1) * p ≤ q :=
      Nat.le_of_mul_le_mul_left hmul2 (Nat.mul_pos hq.pos (pow_pos hp.pos _))
    by_cases hq_eq2 : q = 2
    · subst hq_eq2; omega
    · have hq3 : 3 ≤ q := by omega
      have hqm : q - 1 + 1 = q := by omega
      nlinarith only [hp2, hq3, hle_pq, hqm]
  have ha_le_2ta : a ≤ 2 * ta := by
    have h1 := (proj_three_pow hq hp hr hpq.symm hqr hpr (by omega) ha hNqp
      (isFormallyDual_symm hd) hprimT horbT hTqp hSqp).1
    have hle : q * (q - 1) * p ^ a * r ^ (2 * c) ≤ q ^ 2 * p ^ (2 * ta) * r ^ (2 * c) := by
      have hpow : p ^ a ≤ p ^ (a + (2 * ta - (a + sa))) := Nat.pow_le_pow_right hp.pos (by omega)
      calc q * (q - 1) * p ^ a * r ^ (2 * c)
          ≤ q * (q - 1) * p ^ (a + (2 * ta - (a + sa))) * r ^ (2 * c) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)
        _ = q ^ (2 - 1 + (2 * 1 - (2 + 1))) * (q - 1) * p ^ (a + (2 * ta - (a + sa))) * r ^ (2 * c - 0) := by
            norm_num
        _ ≤ q ^ (2 * 1) * p ^ (2 * ta) * r ^ (2 * c) := h1
        _ = q ^ 2 * p ^ (2 * ta) * r ^ (2 * c) := by ring
    have hle' : q * (q - 1) * p ^ a ≤ q ^ 2 * p ^ (2 * ta) :=
      Nat.le_of_mul_le_mul_right hle (pow_pos hr.pos _)
    by_contra hgt
    have ha_ge : 2 * ta + 1 ≤ a := by omega
    have hpa_ge : p * p ^ (2 * ta) ≤ p ^ a := by
      calc p * p ^ (2 * ta) = p ^ (2 * ta + 1) := by rw [pow_succ']
        _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha_ge
    have hmul : q * (q - 1) * (p * p ^ (2 * ta)) ≤ q ^ 2 * p ^ (2 * ta) :=
      (Nat.mul_le_mul_left _ hpa_ge).trans hle'
    have hmul2 : (q * p ^ (2 * ta)) * ((q - 1) * p) ≤ (q * p ^ (2 * ta)) * q := by
      calc (q * p ^ (2 * ta)) * ((q - 1) * p) = q * (q - 1) * (p * p ^ (2 * ta)) := by ring
        _ ≤ q ^ 2 * p ^ (2 * ta) := hmul
        _ = (q * p ^ (2 * ta)) * q := by ring
    have hle_pq : (q - 1) * p ≤ q :=
      Nat.le_of_mul_le_mul_left hmul2 (Nat.mul_pos hq.pos (pow_pos hp.pos _))
    by_cases hq_eq2 : q = 2
    · subst hq_eq2; omega
    · have hq3 : 3 ≤ q := by omega
      have hqm : q - 1 + 1 = q := by omega
      nlinarith only [hp2, hq3, hle_pq, hqm]
  have hsa_eq_ta : sa = ta := by omega
  have ha_eq : a = 2 * sa := by omega
  by_cases hq_eq2 : q = 2
  · have hp3 : 3 ≤ p := by omega
    have hr3 : 3 ≤ r := by omega
    have hNpr : N = p ^ a * r ^ c * q ^ 2 := by rw [hN]; ring
    have hSpr : S.card = p ^ sa * r ^ 0 * q ^ 1 := by rw [hS]; ring
    have hTpr : T.card = p ^ ta * r ^ c * q ^ 1 := by rw [hT]; ring
    have h1 := (proj_three_pow hp hr hq hpr hpq hqr.symm ha hc hNpr hd hprimS horbS hSpr hTpr).2.1 rfl
    have hlt : p ^ (a - 1) * (p - 1) * r ^ c * q < p ^ a * q ^ 2 := by
      have hpow : p ^ (a - 1) ≤ p ^ (a - 1 + (2 * sa - (a + ta))) :=
        Nat.pow_le_pow_right hp.pos (by omega)
      calc p ^ (a - 1) * (p - 1) * r ^ c * q
          ≤ p ^ (a - 1 + (2 * sa - (a + ta))) * (p - 1) * r ^ c * q :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpow))
        _ = p ^ (a - 1 + (2 * sa - (a + ta))) * (p - 1) * r ^ (c + (2 * 0 - (c + c))) * q ^ (2 * 1 - 1) := by
            norm_num
        _ < p ^ (2 * sa) * r ^ (2 * 0) * q ^ (2 * 1) := h1
        _ = p ^ a * q ^ 2 := by rw [← ha_eq]; ring
    have hp_pow : p ^ a = p ^ (a - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel ha]
    have hlt2 : (p ^ (a - 1) * q) * ((p - 1) * r ^ c) < (p ^ (a - 1) * q) * (p * q) := by
      calc (p ^ (a - 1) * q) * ((p - 1) * r ^ c) = p ^ (a - 1) * (p - 1) * r ^ c * q := by ring
        _ < p ^ a * q ^ 2 := hlt
        _ = (p ^ (a - 1) * q) * (p * q) := by rw [hp_pow]; ring
    have hlt3 : (p - 1) * r ^ c < p * q := Nat.lt_of_mul_lt_mul_left hlt2
    have hrc : 3 ≤ r ^ c := by
      calc 3 ≤ r := hr3
        _ = r ^ 1 := (pow_one r).symm
        _ ≤ r ^ c := Nat.pow_le_pow_right hr.pos hc
    rw [hq_eq2] at hlt3
    have hpm : p - 1 + 1 = p := by omega
    nlinarith only [hp3, hrc, hlt3, hpm]
  have hq3 : 3 ≤ q := by omega
  let M := p ^ a * q ^ 2
  let R := r ^ c
  let M2 := p ^ a * r ^ c
  have hM_pos : 0 < M := Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)
  have hR_pos : 0 < R := pow_pos hr.pos _
  have hM2_pos : 0 < M2 := Nat.mul_pos (pow_pos hp.pos _) (pow_pos hr.pos _)
  have : NeZero M := ⟨hM_pos.ne'⟩
  have : NeZero R := ⟨hR_pos.ne'⟩
  have : NeZero M2 := ⟨hM2_pos.ne'⟩
  have hN_MR : N = M * R := hN
  have hMN : M ∣ N := (dvd_mul_right M R).trans (dvd_of_eq hN_MR.symm)
  have hM2N : M2 ∣ N := by
    have hN2 : N = M2 * q ^ 2 := by dsimp [M2]; rw [hN]; ring
    exact (dvd_mul_right M2 (q ^ 2)).trans (dvd_of_eq hN2.symm)
  have hpN : p ∣ N := (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _) _).trans (dvd_of_eq hN.symm)
  have hqN : q ∣ N := (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _) _).trans (dvd_of_eq hN.symm)
  have hrN : r ∣ N := (dvd_mul_of_dvd_right (dvd_pow_self r (by omega)) _).trans (dvd_of_eq hN.symm)
  have hS_sq : S.card ^ 2 = M := by
    dsimp [M]; rw [hS, ha_eq]; ring
  have hcop_pq : (p ^ a).Coprime (q ^ 2) :=
    (((Nat.coprime_primes hp hq).mpr hpq).pow_left _).pow_right _
  have hcop_pr : (p ^ a).Coprime (r ^ c) :=
    (((Nat.coprime_primes hp hr).mpr hpr).pow_left _).pow_right _
  have hcop_MR : M.Coprime R :=
    (((Nat.coprime_primes hp hr).mpr hpr).pow_left _ |>.pow_right _).mul_left
      (((Nat.coprime_primes hq hr).mpr hqr).pow_left _ |>.pow_right _)
  have hp_pow : p * p ^ (a - 1) = p ^ a := by rw [← pow_succ', Nat.sub_add_cancel ha]
  have hM_tot_eq : p * q * M.totient = (p - 1) * (q - 1) * M := by
    dsimp [M]
    rw [Nat.totient_mul hcop_pq, Nat.totient_prime_pow hp ha, Nat.totient_prime_pow hq (by omega)]
    calc p * q * (p ^ (a - 1) * (p - 1) * (q ^ (2 - 1) * (q - 1)))
        = (p - 1) * (q - 1) * ((p * p ^ (a - 1)) * q ^ 2) := by ring
      _ = (p - 1) * (q - 1) * (p ^ a * q ^ 2) := by rw [hp_pow]
  have hM2_tot_eq : p * M2.totient = (p - 1) * R.totient * p ^ a := by
    dsimp [M2, R]
    rw [Nat.totient_mul hcop_pr, Nat.totient_prime_pow hp ha]
    calc p * (p ^ (a - 1) * (p - 1) * (r ^ c).totient)
        = (p - 1) * (r ^ c).totient * (p * p ^ (a - 1)) := by ring
      _ = (p - 1) * (r ^ c).totient * p ^ a := by rw [hp_pow]
  let UM := (S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime M
  let DM := ((S ×ˢ S).filter fun z => ZMod.castHom hMN (ZMod M) (z.1 - z.2) = 1).card
  have hUM_eq : UM.card = M.totient * DM := card_coprime_eq_totient_mul hMN horbS
  have hUM_pos : 0 < UM.card := by
    obtain ⟨x, hx, y, hy, hnp, hnq⟩ := exists_two_prime_diff hd.1 hprimS hp hq hpN hqN
    refine card_pos.mpr ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, ?_⟩⟩
    dsimp [M]
    exact ((hp.coprime_iff_not_dvd.mpr hnp).symm.pow_right a).mul_right
      ((hq.coprime_iff_not_dvd.mpr hnq).symm.pow_right 2)
  have hDM_pos : 1 ≤ DM := by
    by_contra h0
    have hDM0 : DM = 0 := by omega
    rw [hDM0, mul_zero] at hUM_eq
    omega
  have hUM_lt : UM.card < M := by
    obtain ⟨x0, hx0⟩ := hd.1
    have hnot : (x0, x0) ∉ UM := by
      intro hmem
      have hcop := (mem_filter.mp hmem).2
      rw [sub_self, ZMod.val_zero, Nat.coprime_zero_left] at hcop
      have hpa : 2 ≤ p ^ a := by
        calc 2 ≤ p := hp2
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha
      have hq2' : 4 ≤ q ^ 2 := by nlinarith only [hq3]
      have hM_ge4 : 8 ≤ M := by
        dsimp [M]; exact Nat.mul_le_mul hpa hq2'
      omega
    have hssub : UM ⊂ S ×ˢ S := Finset.ssubset_iff_subset_ne.mpr
      ⟨filter_subset _ _, fun heq => hnot (heq ▸ mem_product.mpr ⟨hx0, hx0⟩)⟩
    have hlt := Finset.card_lt_card hssub
    rw [card_product, ← sq, hS_sq] at hlt
    exact hlt
  by_cases hnu1 : nu S 1 = 0
  · exact kill_b2_sb1_nu1_zero hp hq hr hpq hpr hqr ha hc hq3 rfl rfl rfl hN hN_MR hMN hM2N hpN hrN
      hd hprimS horbS hS_sq (by rw [← hsa_eq_ta] at hT; exact hT) hM_tot_eq hM2_tot_eq hDM_pos hnu1
  · exact kill_b2_sb1_nu1_pos hp hq hr hpq hpr hqr hc hq3 rfl hN_MR hcop_MR hMN hrN horbS hS_sq
      hM_tot_eq hUM_lt (by omega)

private theorem no_pair_b2 :
    ∀ (N a c p q r : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime →
    p ≠ q → p ≠ r → q ≠ r → 1 ≤ a → 1 ≤ c → N = p ^ a * q ^ 2 * r ^ c →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → IsPrimitive S → IsPrimitive T →
    (∀ X ∈ [S, T], ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu X (↑u * y) = nu X y) →
    ¬ r ∣ S.card →
    False := by
  intro N a c p q r _ hp hq hr hpq hpr hqr ha hc hN S T hd hprimS hprimT horb hnrS
  have hST : S.card * T.card = N := card_mul_card_eq hd
  have horbS : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u * y) = nu S y := horb S (by simp)
  have horbT : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u * y) = nu T y := horb T (by simp)
  obtain ⟨sa, sb, sr, ta, tb, tr, hA, hB, hR, hScard, hTcard⟩ :=
    factor_three_pow hp hq hr hpq hpr hqr hN hST hd.1.card_pos hd.2.1.card_pos
  have hsr0 : sr = 0 := by
    by_contra hne
    apply hnrS
    rw [hScard]
    exact dvd_mul_of_dvd_right (dvd_pow_self r hne) _
  have htrc : tr = c := by omega
  subst hsr0 htrc
  have hsb : sb = 0 ∨ sb = 1 ∨ sb = 2 := by omega
  rcases hsb with rfl | rfl | rfl
  · have htb : tb = 2 := by omega
    subst htb
    exact kill_b2_sb0 hp hq hr hpq hpr hqr ha hA hN hd hprimS hprimT horbS horbT hScard hTcard
  · have htb : tb = 1 := by omega
    subst htb
    exact kill_b2_sb1 hp hq hr hpq hpr hqr ha hc hA hN hd hprimS hprimT horbS horbT hScard hTcard
  · have htb : tb = 0 := by omega
    subst htb
    exact kill_b2_sb2 hp hq hr hpq hpr hqr ha hc hA hN hd hprimS hprimT horbS horbT hScard hTcard

/-- Complete exclusion of unsplit-prime cyclic formal duality for `N = p^a * q^b * r^c`
with `1 ≤ a`, `1 ≤ b ≤ 3`, `1 ≤ c`, distinct primes `p, q, r`, and `¬ r ∣ S.card`. -/
theorem no_pair :
    ∀ (N p q r a b c : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    1 ≤ a → 1 ≤ b → b ≤ 3 → 1 ≤ c → N = p ^ a * q ^ b * r ^ c →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → IsPrimitive S → IsPrimitive T →
    (∀ X ∈ [S, T], ∀ (u : (ZMod N)ˣ) (z : ZMod N), nu X (↑u * z) = nu X z) →
    ¬ r ∣ S.card → False := by
  intro N p q r a b c _ hp hq hr hpq hpr hqr ha hb1 hb3 hc hN S T hd hprimS hprimT horb hnrS
  have hb_cases : b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases hb_cases with rfl | rfl | rfl
  · rw [pow_one] at hN
    exact no_pair_b1 N a c p q r hp hq hr hpq hpr hqr ha hc hN S T hd hprimS hprimT horb (Or.inl hnrS)
  · exact no_pair_b2 N a c p q r hp hq hr hpq hpr hqr ha hc hN S T hd hprimS hprimT horb hnrS
  · exact no_pair_b3 N a c p q r hp hq hr hpq hpr hqr ha hc hN S T hd hprimS hprimT horb (Or.inl hnrS)

end ArithmeticExclusion

end UnsplitSmall

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 := UnsplitSmall.no_pair
