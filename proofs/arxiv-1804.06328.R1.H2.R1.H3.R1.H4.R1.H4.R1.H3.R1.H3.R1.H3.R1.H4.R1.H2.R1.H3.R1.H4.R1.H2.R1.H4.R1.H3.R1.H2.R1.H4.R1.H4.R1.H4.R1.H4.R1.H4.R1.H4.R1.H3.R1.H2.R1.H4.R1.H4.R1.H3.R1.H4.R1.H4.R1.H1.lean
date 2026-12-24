import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1
import Mathlib

/-!
# Exact multiplicities off a line

Use only the one-prime Cauchy bound and the divisibility of a
projected difference count. The projection and divisor expansion
adapt the earlier results of Antigravity 62c1c436 to a square.
-/
namespace SquareClass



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




open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Finset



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

/-- Exact expansion of `D_M(X)` for `N = M * ℓ^2` (`M.Coprime (ℓ^2)`, `ℓ.Prime`) in terms of the
three `ℓ`-power divisor classes of `nu X`. -/
private lemma proj_diff_prime_square {N M ℓ : ℕ} [NeZero N] [NeZero M]
    (hℓ : ℓ.Prime) (hcop : M.Coprime (ℓ ^ 2)) (hN : N = M * ℓ ^ 2) (hMN : M ∣ N)
    {X : Finset (ZMod N)}
    (horbit : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu X (↑u * y) = nu X y) :
    ((X ×ˢ X).filter fun z => ZMod.castHom hMN (ZMod M) (z.1 - z.2) = 1).card =
      ∑ h ∈ range 3, (ℓ ^ (2 - h)).totient * nu X ((ℓ ^ h : ℕ) : ZMod N) := by
  have hℓ2_pos : 0 < ℓ ^ 2 := pow_pos hℓ.pos 2
  have : NeZero (ℓ ^ 2) := ⟨hℓ2_pos.ne'⟩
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
  let e : ZMod N ≃+* ZMod M × ZMod (ℓ ^ 2) :=
    (ZMod.ringEquivCongr hN).trans (ZMod.chineseRemainder hcop)
  have he1 : ∀ y : ZMod N, (e y).1 = f y := by
    intro y
    rw [← ZMod.natCast_zmod_val y, map_natCast, map_natCast]
    rfl
  have hK_dvd : ℓ ^ 2 ∣ N := ⟨M, by rw [hN, mul_comm]⟩
  have he2 : ∀ y : ZMod N, (e y).2 = ZMod.castHom hK_dvd (ZMod (ℓ ^ 2)) y := by
    intro y
    rw [← ZMod.natCast_zmod_val y, map_natCast, map_natCast]
    rfl
  have hgcd_S1 : ∀ y ∈ S1, y.val.gcd N = ((e y).2).val.gcd (ℓ ^ 2) := by
    intro y hy
    have hfy : f y = 1 := (mem_filter.mp hy).2
    have hcastM : (y.val : ZMod M) = 1 := by
      rw [← map_natCast f, ZMod.natCast_zmod_val]; exact hfy
    have hcopM : y.val.Coprime M := (ZMod.isUnit_iff_coprime _ M).mp (hcastM ▸ isUnit_one)
    have h1 : y.val.gcd N = y.val.gcd (ℓ ^ 2) := by
      have hg : y.val.gcd N = y.val.gcd (M * ℓ ^ 2) := congrArg (Nat.gcd y.val) hN
      rw [hg, Nat.gcd_comm, hcopM.symm.gcd_mul_left_cancel (ℓ ^ 2), Nat.gcd_comm]
    have h2 : ((e y).2).val = y.val % ℓ ^ 2 := by
      rw [he2 y]
      conv_lhs => rw [← ZMod.natCast_zmod_val y]
      rw [map_natCast, ZMod.val_natCast]
    rw [h1, h2, ← Nat.gcd_rec, Nat.gcd_comm]
  have hmaps : ∀ y ∈ S1, y.val.gcd N ∈ (range 3).image (fun h => ℓ ^ h) := by
    intro y hy
    rw [hgcd_S1 y hy]
    obtain ⟨h, hh, heq⟩ := (Nat.dvd_prime_pow hℓ).mp (Nat.gcd_dvd_right ((e y).2).val (ℓ ^ 2))
    exact mem_image.mpr ⟨h, mem_range.mpr (by omega), heq.symm⟩
  rw [← sum_fiberwise_of_maps_to hmaps,
    sum_image (fun a _ b _ hab => Nat.pow_right_injective hℓ.two_le hab)]
  refine sum_congr rfl fun h hh => ?_
  have hh2 : h ≤ 2 := Nat.lt_succ_iff.mp (mem_range.mp hh)
  have hconst : ∀ y ∈ S1.filter (fun y => y.val.gcd N = ℓ ^ h),
      nu X y = nu X ((ℓ ^ h : ℕ) : ZMod N) := by
    intro y hy
    rw [nu_eq_of_gcd horbit y, (mem_filter.mp hy).2]
  rw [sum_congr rfl hconst, sum_const, smul_eq_mul]
  congr 1
  have hpow_mul : ℓ ^ h * ℓ ^ (2 - h) = ℓ ^ 2 := by
    rw [← pow_add, Nat.add_sub_cancel' hh2]
  have hℓk_pos : 0 < ℓ ^ (2 - h) := pow_pos hℓ.pos (2 - h)
  have : NeZero (ℓ ^ (2 - h)) := ⟨hℓk_pos.ne'⟩
  rw [← ZMod.card_units_eq_totient, ← card_univ]
  symm
  refine card_bij'
    (fun (u : (ZMod (ℓ ^ (2 - h)))ˣ) _ =>
      e.symm (1, ((ℓ ^ h * (u : ZMod (ℓ ^ (2 - h))).val : ℕ) : ZMod (ℓ ^ 2))))
    (fun (y : ZMod N) (hy : y ∈ S1.filter (fun y => y.val.gcd N = ℓ ^ h)) =>
      have hyS1 : y ∈ S1 := (mem_filter.mp hy).1
      have hgcd_y : ((e y).2).val.gcd (ℓ ^ 2) = ℓ ^ h :=
        (hgcd_S1 y hyS1).symm.trans (mem_filter.mp hy).2
      have hcop_div : (((e y).2).val / ℓ ^ h).Coprime (ℓ ^ (2 - h)) := by
        have hq := Nat.coprime_div_gcd_div_gcd (m := ((e y).2).val) (n := ℓ ^ 2)
          (Nat.gcd_pos_of_pos_right _ hℓ2_pos)
        rw [hgcd_y] at hq
        have hdiv : ℓ ^ 2 / ℓ ^ h = ℓ ^ (2 - h) := by
          rw [← hpow_mul, Nat.mul_div_cancel_left _ (pow_pos hℓ.pos h)]
        rwa [hdiv] at hq
      ((ZMod.isUnit_iff_coprime _ _).mpr hcop_div).unit)
    ?_ ?_ ?_ ?_
  · intro u _
    let y := e.symm (1, ((ℓ ^ h * (u : ZMod (ℓ ^ (2 - h))).val : ℕ) : ZMod (ℓ ^ 2)))
    have hy1 : f y = 1 := by
      rw [← he1 y]; simp [y]
    have hyS1 : y ∈ S1 := mem_filter.mpr ⟨mem_univ _, hy1⟩
    refine mem_filter.mpr ⟨hyS1, ?_⟩
    rw [hgcd_S1 y hyS1]
    have hlt : ℓ ^ h * (u : ZMod (ℓ ^ (2 - h))).val < ℓ ^ 2 := by
      rw [← hpow_mul]
      exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) (pow_pos hℓ.pos h)
    have hval2 : ((e y).2).val = ℓ ^ h * (u : ZMod (ℓ ^ (2 - h))).val := by
      simp only [y, RingEquiv.apply_symm_apply, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    have hcop_u : (u : ZMod (ℓ ^ (2 - h))).val.Coprime (ℓ ^ (2 - h)) :=
      (ZMod.isUnit_iff_coprime _ _).mp (by rw [ZMod.natCast_zmod_val]; exact u.isUnit)
    rw [hval2, ← hpow_mul, Nat.gcd_mul_left, hcop_u.gcd_eq_one, mul_one]
  · intro _ _; exact mem_univ _
  · intro u _
    ext
    dsimp only [IsUnit.unit_spec]
    have hlt : ℓ ^ h * (u : ZMod (ℓ ^ (2 - h))).val < ℓ ^ 2 := by
      rw [← hpow_mul]
      exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) (pow_pos hℓ.pos h)
    simp only [RingEquiv.apply_symm_apply, ZMod.val_natCast, Nat.mod_eq_of_lt hlt,
      Nat.mul_div_cancel_left _ (pow_pos hℓ.pos h), ZMod.natCast_zmod_val]
  · intro y hy
    have hyS1 : y ∈ S1 := (mem_filter.mp hy).1
    have hgcd_y : ((e y).2).val.gcd (ℓ ^ 2) = ℓ ^ h :=
      (hgcd_S1 y hyS1).symm.trans (mem_filter.mp hy).2
    have hdiv_lt : ((e y).2).val / ℓ ^ h < ℓ ^ (2 - h) := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos hℓ.pos h), mul_comm, hpow_mul]
      exact ZMod.val_lt _
    have hdvd_y : ℓ ^ h ∣ ((e y).2).val := hgcd_y ▸ Nat.gcd_dvd_left _ _
    apply e.injective
    rw [RingEquiv.apply_symm_apply]
    ext
    · rw [he1 y]; exact (mem_filter.mp hyS1).2.symm
    · dsimp only [IsUnit.unit_spec]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt, Nat.mul_div_cancel' hdvd_y,
        ZMod.natCast_zmod_val]


private lemma numeric {q r D A B : ℕ} (gt : 2<q) (gap : q<r-1)
    (div : q∣D) (big : D=q*(q-1)+(q-1)*A+B)
    (upper : (r-1)*D ≤ r*q^2) (pos : 0<A ∨ 0<B) : (q-1)*A+B=q := by
  have g : q*(q-1)<D := by
    rcases pos with h|h
    · have := Nat.mul_pos (by omega : 0<q-1) h
      omega
    · omega
  have u : D<q*(q+1) := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (r-1))
    apply lt_of_le_of_lt upper
    have e : r=(r-1)+1 := by omega
    nth_rw 1 [e]
    nlinarith [Nat.mul_lt_mul_of_pos_left gap (by omega : 0<q)]
  obtain ⟨k,e⟩ := div
  rw [e] at g u
  have a := lt_of_mul_lt_mul_left g (Nat.zero_le q)
  have b := lt_of_mul_lt_mul_left u (Nat.zero_le q)
  have dd : D=q*q := by rw [e,show k=q by omega]
  have z : q*q=q*(q-1)+q := by rw [← Nat.mul_succ,show (q-1).succ=q by omega]
  omega

set_option maxHeartbeats 600000 in
theorem solve : ∀ (N p q r l : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p≠q → p≠r → q<r → 2<q →
    N=p^(l+2)*q^2*r^2 →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → S.card=T.card → q∣S.card →
    (∀ (u : (ZMod N)ˣ) (z : ZMod N), nu S (↑u*z)=nu S z) → nu S 1=1 →
    (¬∀ x∈S, ∀ y∈S, q∣(x-y).val → p∣(x-y).val ∨ r∣(x-y).val) →
    (q-1)*nu S q + nu S ((q^2:ℕ):ZMod N)=q := by
  intro N p q r l _ hp hq hr pq pr qr oq en S T hd sz qs us un off
  let M := p^(l+2)*r^2
  have eq : N=M*q^2 := by rw [en,mul_right_comm]
  have mn : M∣N := ⟨_,eq⟩
  have pm : p∣M := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have rm : r∣M := dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _
  have mp := Nat.pos_of_dvd_of_pos mn (NeZero.pos N)
  have : NeZero M := ⟨mp.ne'⟩
  have co : M.Coprime q := ((Nat.coprime_primes hp hq).mpr pq).pow_left _ |>.mul_left
    (((Nat.coprime_primes hr hq).mpr qr.ne').pow_left 2)
  let D := ((S ×ˢ S).filter fun z => ZMod.castHom mn (ZMod M) (z.1-z.2)=1).card
  have div : q∣D := by
    have d : S.card^2 ∣ M*T.card*D := card_sq_dvd_proj_diff mn hd
    rw [← sz,pow_two,mul_comm M,mul_assoc] at d
    exact co.symm.dvd_of_dvd_mul_left (qs.trans (Nat.dvd_of_mul_dvd_mul_left hd.1.card_pos d))
  have card : S.card^2=N := by
    rw [pow_two]
    exact (congrArg (S.card*·) sz).trans (card_mul_card_eq hd)
  have big : D=q*(q-1)+(q-1)*nu S q+nu S ((q^2:ℕ):ZMod N) := by
    have w := proj_diff_prime_square hq (co.pow_right 2) eq mn us
    simpa only [D,sum_range_succ,sum_range_zero,zero_add,show 2-0=2 by decide,
      show 2-1=1 by decide,show 2-2=0 by decide,pow_zero,pow_one,Nat.cast_one,un,
      Nat.totient_prime_pow_succ hq,Nat.totient_prime hq,Nat.totient_one,mul_one,one_mul] using w
  have u : p*(M.totient*D)≤(p-1)*S.card^2 := by
    apply le_trans _ (cauchy_schwarz_mod S hp (pm.trans mn)).1
    apply Nat.mul_le_mul_left
    rw [show M.totient*D=((S ×ˢ S).filter fun z => (z.1-z.2).val.Coprime M).card from
      (card_coprime_eq_totient_mul mn us).symm]
    apply card_le_card
    intro z h
    obtain ⟨a,b⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨a,hp.coprime_iff_not_dvd.mp (b.of_dvd_right pm).symm⟩
  have upper : (r-1)*D ≤ r*q^2 := by
    have fac : M.totient=p^(l+1)*(p-1)*(r*(r-1)) := by
      unfold M
      rw [Nat.totient_mul (((Nat.coprime_primes hp hr).mpr pr).pow _ _),
        Nat.totient_prime_pow_succ hp,Nat.totient_prime_pow_succ hr,pow_one]
    rw [fac,card,en] at u
    have pos : 0<p^(l+2)*(p-1)*r :=
      Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos _) (Nat.sub_pos_of_lt hp.one_lt)) hr.pos
    apply Nat.le_of_mul_le_mul_left _ pos
    convert u using 1 <;> ring
  have gap : q<r-1 := by
    obtain ⟨i,hi⟩ := hq.odd_of_ne_two (by omega)
    obtain ⟨j,hj⟩ := hr.odd_of_ne_two (by omega)
    omega
  apply numeric oq gap div big upper
  push Not at off
  obtain ⟨x,hx,y,hy,d,b,c⟩ := off
  let z := x-y
  have nz : 0<nu S z := card_pos.mpr ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,rfl⟩⟩
  have cp : z.val.Coprime M :=
    ((hp.coprime_iff_not_dvd.mpr b).symm.pow_right _).mul_right
      ((hr.coprime_iff_not_dvd.mpr c).symm.pow_right _)
  have dv : z.val.gcd N ∣ q^2 :=
    (cp.of_dvd_left (Nat.gcd_dvd_left _ _)).dvd_of_dvd_mul_left (eq ▸ Nat.gcd_dvd_right z.val N)
  obtain ⟨i,hi,ex⟩ := (Nat.dvd_prime_pow hq).mp dv
  have dn : q∣z.val.gcd N := Nat.dvd_gcd d
    (by rw [eq]; exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _)
  rw [nu_eq_of_gcd us z,ex] at nz
  rw [ex] at dn
  interval_cases i
  · exact False.elim (hq.not_dvd_one (by simpa using dn))
  · left;simpa using nz
  · exact Or.inr nz
end SquareClass

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1.H1 := SquareClass.solve
