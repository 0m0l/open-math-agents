import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
# Projection and Fourier mass for sets of unequal sizes

Combine the projection argument of Antigravity 62c1c436 with filtered
Parseval, retaining the exact value of the squared Fourier norm at units.
-/

namespace RatioEnergy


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

private lemma chi_natCast_mul_left {N : ℕ} [NeZero N] (k : ℕ) (y x : ZMod N) :
    chi N ((k : ZMod N) * y) x = (chi N y x) ^ k := by
  rw [← nsmul_eq_mul, chi_nsmul_left]

private lemma sum_chi_mul_p_nonneg {N p : ℕ} [NeZero N] (hpN : p ∣ N) (d : ZMod N) :
    let M := N / p
    let emb : Fin M → ZMod N := fun k => ((p * k.val : ℕ) : ZMod N)
    ∑ k : Fin M, chi N (emb k) d =
      if chi N (p : ZMod N) d = 1 then (M : ℂ) else 0 := by
  intro M emb
  set ζ : ℂ := chi N (p : ZMod N) d
  have hterm : ∀ k : Fin M, chi N (emb k) d = ζ ^ k.val := by
    intro k
    dsimp [emb, ζ]
    rw [Nat.cast_mul, mul_comm, chi_natCast_mul_left]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun k => ζ ^ k) M]
  have hpow : ζ ^ M = 1 := by
    dsimp [ζ]
    rw [← chi_natCast_mul_left, ← Nat.cast_mul, Nat.div_mul_cancel hpN, ZMod.natCast_self,
      chi_zero_left]
  split_ifs with h1
  · simp [h1]
  · have hmg := mul_geom_sum ζ M
    rw [hpow, sub_self] at hmg
    exact (mul_eq_zero.mp hmg).resolve_left (sub_ne_zero.mpr h1)

private lemma mul_p_energy_lower {N p : ℕ} [NeZero N] (hp : p.Prime) (hpN : p ∣ N)
    (E : Finset (ZMod N)) :
    let M := N / p
    let emb : Fin M → ZMod N := fun k => ((p * k.val : ℕ) : ZMod N)
    let W : Finset (ZMod N) := univ.image emb
    ((M : ℝ) * E.card) ≤ ∑ y ∈ W, ‖∑ x ∈ E, chi N y x‖ ^ 2 := by
  intro M emb W
  have hpM : p * M = N := Nat.mul_div_cancel' hpN
  have hinj : Function.Injective emb := by
    intro k1 k2 heq
    dsimp [emb] at heq
    have hmod := (ZMod.natCast_eq_natCast_iff (p * k1.val) (p * k2.val) N).mp heq
    change (p * k1.val) % N = (p * k2.val) % N at hmod
    have hlt1 : p * k1.val < N := by rw [← hpM]; exact Nat.mul_lt_mul_of_pos_left k1.isLt hp.pos
    have hlt2 : p * k2.val < N := by rw [← hpM]; exact Nat.mul_lt_mul_of_pos_left k2.isLt hp.pos
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hp.pos hmod)
  have hsumC :
      (∑ y ∈ W, (‖∑ x ∈ E, chi N y x‖ ^ 2 : ℂ)) =
        ∑ x ∈ E, ∑ z ∈ E, if chi N (p : ZMod N) (x - z) = 1 then (M : ℂ) else 0 := by
    rw [sum_image (fun a _ b _ h => hinj h)]
    have hnorm : ∀ k : Fin M,
        (‖∑ x ∈ E, chi N (emb k) x‖ ^ 2 : ℂ) =
          ∑ x ∈ E, ∑ z ∈ E, chi N (emb k) (x - z) := by
      intro k
      have hsq : (‖∑ x ∈ E, chi N (emb k) x‖ ^ 2 : ℂ) =
          (∑ x ∈ E, chi N (emb k) x) * starRingEnd ℂ (∑ z ∈ E, chi N (emb k) z) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [hsq, map_sum, sum_mul]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [starRingEnd_apply, star_chi, ← chi_add_right, sub_eq_add_neg]
    simp_rw [hnorm]
    calc
      ∑ k : Fin M, ∑ x ∈ E, ∑ z ∈ E, chi N (emb k) (x - z)
          = ∑ x ∈ E, ∑ k : Fin M, ∑ z ∈ E, chi N (emb k) (x - z) := sum_comm
      _ = ∑ x ∈ E, ∑ z ∈ E, ∑ k : Fin M, chi N (emb k) (x - z) :=
            sum_congr rfl fun _ _ => sum_comm
      _ = ∑ x ∈ E, ∑ z ∈ E, if chi N (p : ZMod N) (x - z) = 1 then (M : ℂ) else 0 :=
            sum_congr rfl fun x _ => sum_congr rfl fun z _ => sum_chi_mul_p_nonneg hpN (x - z)
  have hsumR :
      ∑ y ∈ W, ‖∑ x ∈ E, chi N y x‖ ^ 2 =
        ∑ x ∈ E, ∑ z ∈ E, if chi N (p : ZMod N) (x - z) = 1 then (M : ℝ) else 0 := by
    have hre := congrArg Complex.re hsumC
    simp only [Complex.re_sum] at hre
    have hlhs : ∑ y ∈ W, ((‖∑ x ∈ E, chi N y x‖ ^ 2 : ℂ)).re =
        ∑ y ∈ W, ‖∑ x ∈ E, chi N y x‖ ^ 2 := by
      refine sum_congr rfl fun y _ => ?_
      norm_cast
    have hrhs :
        ∑ x ∈ E, ∑ z ∈ E, (if chi N (p : ZMod N) (x - z) = 1 then (M : ℂ) else 0).re =
        ∑ x ∈ E, ∑ z ∈ E, if chi N (p : ZMod N) (x - z) = 1 then (M : ℝ) else 0 := by
      refine sum_congr rfl fun x _ => sum_congr rfl fun z _ => ?_
      split_ifs <;> simp
    rw [hlhs, hrhs] at hre
    exact hre
  rw [hsumR]
  have hdiag : (M : ℝ) * E.card = ∑ x ∈ E, (M : ℝ) := by
    rw [sum_const, nsmul_eq_mul, mul_comm]
  rw [hdiag]
  refine sum_le_sum fun x hx => ?_
  have hterm_diag : (M : ℝ) = if chi N (p : ZMod N) (x - x) = 1 then (M : ℝ) else 0 := by
    simp [sub_self, chi_zero_right]
  calc
    (M : ℝ) = if chi N (p : ZMod N) (x - x) = 1 then (M : ℝ) else 0 := hterm_diag
    _ ≤ ∑ z ∈ E, if chi N (p : ZMod N) (x - z) = 1 then (M : ℝ) else 0 :=
      single_le_sum (f := fun z => if chi N (p : ZMod N) (x - z) = 1 then (M : ℝ) else 0)
        (fun z _ => by split_ifs <;> positivity) hx

private lemma filtered :
    ∀ (N l p : ℕ) [NeZero N], l.Prime → l ∣ N → p.Prime → p ∣ N →
      ∀ S T : Finset (ZMod N), IsFormallyDual S T → 
      (∀ u : (ZMod N)ˣ, nu T ↑u = 1) →
      ∀ c : ZMod N, (∀ u : (ZMod N)ˣ,
        (∑ x ∈ S, chi N ↑u x) = ∑ x ∈ S with x.val % l = c.val % l, chi N ↑u x) →
      p * N.totient * S.card ^ 2 ≤ (p - 1) * T.card * (N * (S.filter fun x => x.val % l = c.val % l).card) := by
  intro N l p _ _ _ hp hpN S T hd ut c focus
  let E : Finset (ZMod N) := S.filter fun x => x.val % l = c.val % l
  let U : Finset (ZMod N) := univ.image (fun u : (ZMod N)ˣ => (u : ZMod N))
  let M : ℕ := N / p
  let emb : Fin M → ZMod N := fun k => ((p * k.val : ℕ) : ZMod N)
  let W : Finset (ZMod N) := univ.image emb
  have hU_card : U.card = N.totient := by
    rw [card_image_of_injective _ Units.val_injective, card_univ, ZMod.card_units_eq_totient]
  have hdisj : Disjoint U W := by
    rw [disjoint_left]
    intro y hyU hyW
    obtain ⟨u, _, rfl⟩ := mem_image.mp hyU
    obtain ⟨k, _, hk⟩ := mem_image.mp hyW
    have : NeZero p := ⟨hp.ne_zero⟩
    have : Nontrivial (ZMod p) := ⟨0, 1, fun e => hp.ne_one (ZMod.one_eq_zero_iff.mp e.symm)⟩
    let φ := ZMod.castHom hpN (ZMod p)
    have hunit : IsUnit (φ (u : ZMod N)) := u.isUnit.map φ
    have hzero : φ (u : ZMod N) = 0 := by
      rw [← hk]
      dsimp [emb]
      rw [map_natCast, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    exact hunit.ne_zero hzero
  have hU_energy : ∑ y ∈ U, (T.card : ℝ) * ‖∑ x ∈ E, chi N y x‖ ^ 2 = (N.totient : ℝ) * S.card ^ 2 := by
    rw [← hU_card, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun y hy => ?_
    obtain ⟨u, _, rfl⟩ := mem_image.mp hy
    rw [← focus u, hd.2.2, ut, Nat.cast_one, mul_one]
  have hW_energy : (T.card : ℝ) * ((M : ℝ) * E.card) ≤
      ∑ y ∈ W, (T.card : ℝ) * ‖∑ x ∈ E, chi N y x‖ ^ 2 := by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (mul_p_energy_lower hp hpN E) (Nat.cast_nonneg _)
  have htot :
      ∑ y ∈ U, (T.card : ℝ) * ‖∑ x ∈ E, chi N y x‖ ^ 2 +
        ∑ y ∈ W, (T.card : ℝ) * ‖∑ x ∈ E, chi N y x‖ ^ 2 ≤
      (T.card : ℝ) * ((N : ℝ) * E.card) := by
    rw [← sum_union hdisj, ← sum_norm_sq_chi_eq, mul_sum]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
  have hreal : (N.totient : ℝ) * S.card ^ 2 + (T.card : ℝ) * ((M : ℝ) * E.card) ≤
      (T.card : ℝ) * ((N : ℝ) * E.card) := by
    linarith
  have hnat : N.totient * S.card ^ 2 + T.card * (M * E.card) ≤ T.card * (N * E.card) := by
    exact_mod_cast hreal
  have hpM : p * M = N := Nat.mul_div_cancel' hpN
  have hmul_p := Nat.mul_le_mul_left p hnat
  have hrew : p * (T.card * (M * E.card)) = T.card * (N * E.card) := by
    calc
      p * (T.card * (M * E.card)) = T.card * ((p * M) * E.card) := by ring
      _ = T.card * (N * E.card) := by rw [hpM]
  have hsub : p * N.totient * S.card ^ 2 ≤ (p - 1) * T.card * (N * E.card) := by
    have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.one_le).symm
    have h1 : p * (N.totient * S.card ^ 2) + T.card * (N * E.card) ≤
        p * (T.card * (N * E.card)) := by
      rw [mul_add, hrew] at hmul_p
      exact hmul_p
    have h2 : p * (T.card * (N * E.card)) =
        (p - 1) * T.card * (N * E.card) + T.card * (N * E.card) := by
      conv_lhs => rw [hp1]
      ring
    rw [h2] at h1
    have h3 := Nat.le_of_add_le_add_right h1
    simpa [mul_assoc] using h3
  exact hsub

theorem solve : ∀ (N l p C M : ℕ) [NeZero N], l.Prime → l ∣ M → M ∣ N → p.Prime → p ∣ N →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → S.card^2=C*T.card →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) →
    nu S 1=1 → (∀ u : (ZMod N)ˣ, nu T ↑u=1) →
    ∃ B : ℕ, l*B≤(l-1)*S.card^2 ∧ M.totient≤B ∧ (C.Coprime M → M.totient*C≤B) ∧
    ((∃ c : ZMod N, ∀ u : (ZMod N)ˣ,
      (∑ x ∈ S, chi N ↑u x) = ∑ x ∈ S with x.val % l=c.val % l, chi N ↑u x) →
      ∃ E : ℕ, p*N.totient*C ≤ (p-1)*N*E ∧ E^2+B≤S.card^2) := by
  intro N l p C M _ hl lm mn hp pn S T hd sc inv us ut
  have ln := lm.trans mn
  have mp := Nat.pos_of_dvd_of_pos mn (NeZero.pos N)
  have : NeZero M := ⟨mp.ne'⟩
  let f := ZMod.castHom mn (ZMod M)
  let D := ((S ×ˢ S).filter fun z => f (z.1-z.2)=1).card
  let U := ((S ×ˢ S).filter fun z => ¬ l ∣ (z.1-z.2).val)
  have dpos : 0<D := by
    have pos : 0 < nu S 1 := by omega
    obtain ⟨z,hz⟩ := card_pos.mp pos
    obtain ⟨a,b⟩ := mem_filter.mp hz
    exact card_pos.mpr ⟨z,mem_filter.mpr ⟨a,by rw [← b,map_one]⟩⟩
  have div : C∣M*D := by
    have h : S.card^2 ∣ M*T.card*D := card_sq_dvd_proj_diff mn hd
    rw [sc,mul_comm C,mul_comm M,mul_assoc] at h
    exact Nat.dvd_of_mul_dvd_mul_left hd.2.1.card_pos h
  have base : M.totient*D≤U.card := by
    rw [show M.totient*D=((S ×ˢ S).filter fun z => (z.1-z.2).val.Coprime M).card from
      (card_coprime_eq_totient_mul mn inv).symm]
    apply card_le_card
    intro z hz
    obtain ⟨a,b⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨a,hl.coprime_iff_not_dvd.mp (b.of_dvd_right lm).symm⟩
  refine ⟨U.card,(cauchy_schwarz_mod S hl ln).1,
    (Nat.le_mul_of_pos_right _ dpos).trans base,fun co => ?_,?_⟩
  · exact (Nat.mul_le_mul_left _ (Nat.le_of_dvd dpos (co.dvd_of_dvd_mul_left div))).trans base
  rintro ⟨c,focus⟩
  let E := S.filter fun x => x.val % l = c.val % l
  refine ⟨E.card,?_,?_⟩
  · have h := filtered N l p hl ln hp pn S T hd ut c focus
    rw [sc] at h
    apply Nat.le_of_mul_le_mul_right _ hd.2.1.card_pos
    calc
      _ = p*N.totient*(C*T.card) := by ring
      _ ≤ (p-1)*T.card*(N*E.card) := h
      _ = _ := by ring
  · have dis : Disjoint (E ×ˢ E) U := by
      rw [disjoint_left]
      intro z a b
      obtain ⟨h,k⟩ := mem_product.mp a
      apply (mem_filter.mp b).2
      have : NeZero l := ⟨hl.ne_zero⟩
      let g := ZMod.castHom ln (ZMod l)
      have val (x : ZMod N) : (g x).val=x.val%l := by
        rw [← ZMod.val_natCast,← map_natCast g,ZMod.natCast_zmod_val]
      have eq : g z.1=g z.2 := ZMod.val_injective l (by
        rw [val,val,(mem_filter.mp h).2,(mem_filter.mp k).2])
      rw [← ZMod.natCast_eq_zero_iff,← map_natCast g,ZMod.natCast_zmod_val,map_sub,eq,sub_self]
    have sub : (E ×ˢ E) ∪ U ⊆ S ×ˢ S :=
      union_subset (product_subset_product (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
    have h := card_le_card sub
    rw [card_union_of_disjoint dis,card_product,card_product] at h
    simpa only [pow_two] using h

end RatioEnergy

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H2 := RatioEnergy.solve
