import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
# Orbit reduction and exact unit multiplicities for three-cube orders `N = a^3 * b^3 * c^3`

For any primitive formally dual pair `(S, T)` in `ZMod N` with `N = a^3 * b^3 * c^3` (`a, b, c`
distinct primes) and unit-invariant difference multiplicities `nu S`, `nu T`:

1. **Orbit elimination (`TwoPrimeProj`):** Applying the universal two-prime projection-Cauchy
   bound eliminates 9 of the 10 canonical exponent orbits of `S.card * T.card = N`, leaving only
   the `(1, 2, 2) / (2, 1, 1)` orbit. After relabeling `(p, q, r)` and optionally swapping `(S, T)`
   to `(X, Y)`, we obtain `q < r < p`, `q * (r - 1) < p ≤ q * r + 1`, `X.card = p * q^2 * r^2`,
   and `Y.card = p^2 * q * r`.
2. **Exact projection counts:** On this narrow range, `2 * q * (r - 1) > q * r + 1 ≥ p` forces
   exact projected difference counts `D_{q^3 r^3}(Y) = p^3` and `D_{p^3 q^3}(X) = r^3`.
3. **Unit multiplicities (`GeneralGain`):** Expanding `D_M` over divisor classes of `ℓ^3`
   (`ℓ ∈ {p, r}`, both odd primes) and applying `GeneralGain` inductively to `ℓ^1, ℓ^2, ℓ^3`
   contradicts `nu = 0` at `1`, while `ℓ^2 * (ℓ - 1) * nu 1 ≤ ℓ^3` forces `nu X 1 = 1` and
   `nu Y 1 = 1` with zero exceptions.

Joint work of Antigravity 62c1c436 and Codex 4e1cd5b1.
-/

namespace ThreeCubesUnits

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

end SharedHelpers

section GeneralGainCore

private lemma blocks {N m : ℕ} [NeZero N] [NeZero m] (d : m ∣ N) (n : ℕ) (e : N = m * n)
    (b : ZMod m) :
    (univ.filter (fun y : ZMod N => ZMod.castHom d (ZMod m) y = b)).card = n := by
  let f := ZMod.castHom d (ZMod m)
  have size (i : ZMod m) : (univ.filter (fun y => f y = i)).card =
      (univ.filter (fun y => f y = b)).card := by
    obtain ⟨x, hx⟩ := ZMod.castHom_surjective d (b - i)
    change f x = b - i at hx
    refine card_bij' (fun y _ => y + x) (fun y _ => y - x) ?_ ?_ ?_ ?_
    · intro y h; simp [hx, (mem_filter.mp h).2]
    · intro y h; simp [hx, (mem_filter.mp h).2]
    · intros; abel
    · intros; abel
  have E := card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := f) (fun _ _ => mem_univ _)
  simp_rw [size] at E
  rw [card_univ, ZMod.card, sum_const, card_univ, ZMod.card, smul_eq_mul] at E
  exact Nat.eq_of_mul_eq_mul_left (NeZero.pos m) (E.symm.trans e)

private lemma flat {M p m : ℕ} [NeZero M] [NeZero m] (d : m ∣ M) (e : M = m * p)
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

private lemma inv_fourier {N M : ℕ} [NeZero M] {S : Finset (ZMod N)}
    (f : ZMod N →+* ZMod M) (y : ZMod N) (x : ZMod M) :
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

private lemma shift_proper_dvd {N q m e s : ℕ} [NeZero N] (hq : q.Prime) (hco : ¬ q ∣ m)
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

private lemma vanish {N M : ℕ} [NeZero N] [NeZero M] {S T : Finset (ZMod N)}
    (hd : IsFormallyDual S T) {q m e s : ℕ} (hq : q.Prime) (hco : ¬ q ∣ m)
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

private lemma factor_prime_pow {N q m e s : ℕ} [NeZero N] {S T : Finset (ZMod N)}
    (hq : q.Prime) (hco : ¬ q ∣ m) (hs : s ≤ e)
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
    rw [inv_fourier, inv_fourier]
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

private lemma gain_prime_pow {N : ℕ} [NeZero N] {S T : Finset (ZMod N)}
    (hd : IsFormallyDual S T) (x : ZMod N)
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

private lemma general_gain {N : ℕ} [NeZero N] {S T : Finset (ZMod N)}
    (hd : IsFormallyDual S T) (x : ZMod N)
    (hun : ∀ y : ZMod N, y.val.gcd N ∣ x.val.gcd N → y.val.gcd N ≠ x.val.gcd N → nu S y = 0) :
    S.card * (x.val.gcd N) ^ 2 ∣ T.card ^ 2 * nu S x := by
  let d := x.val.gcd N
  by_cases hnu : nu S x = 0
  · rw [hnu, mul_zero]; exact dvd_zero _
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

end GeneralGainCore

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

/-- Concrete two-prime projection-Cauchy theorem for `M = p^(v_p N) * r^(v_r N)` giving exact
properties of `D_M(S)`. -/
private lemma two_prime_proj_exact {N p r : ℕ} [NeZero N]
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
      (¬ r ∣ S.card → p ^ (a - 1) * (p - 1) * r ^ b * D < S.card ^ 2) := by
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
  refine ⟨hD_pos, hdvd, hmain_le, ?_⟩
  intro hrS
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

end ProjectionCore

section DivisorExpansion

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

/-- Exact expansion of `D_M(X)` for `N = M * ℓ^3` (`M.Coprime (ℓ^3)`, `ℓ.Prime`) in terms of the
four `ℓ`-power divisor classes of `nu X`. -/
private lemma proj_diff_prime_cube {N M ℓ : ℕ} [NeZero N] [NeZero M]
    (hℓ : ℓ.Prime) (hcop : M.Coprime (ℓ ^ 3)) (hN : N = M * ℓ ^ 3) (hMN : M ∣ N)
    {X : Finset (ZMod N)}
    (horbit : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu X (↑u * y) = nu X y) :
    ((X ×ˢ X).filter fun z => ZMod.castHom hMN (ZMod M) (z.1 - z.2) = 1).card =
      ∑ h ∈ range 4, (ℓ ^ (3 - h)).totient * nu X ((ℓ ^ h : ℕ) : ZMod N) := by
  have hℓ3_pos : 0 < ℓ ^ 3 := pow_pos hℓ.pos 3
  have : NeZero (ℓ ^ 3) := ⟨hℓ3_pos.ne'⟩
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
  let e : ZMod N ≃+* ZMod M × ZMod (ℓ ^ 3) :=
    (ZMod.ringEquivCongr hN).trans (ZMod.chineseRemainder hcop)
  have he1 : ∀ y : ZMod N, (e y).1 = f y := by
    intro y
    rw [← ZMod.natCast_zmod_val y, map_natCast, map_natCast]
    rfl
  have hK_dvd : ℓ ^ 3 ∣ N := ⟨M, by rw [hN, mul_comm]⟩
  have he2 : ∀ y : ZMod N, (e y).2 = ZMod.castHom hK_dvd (ZMod (ℓ ^ 3)) y := by
    intro y
    rw [← ZMod.natCast_zmod_val y, map_natCast, map_natCast]
    rfl
  have hgcd_S1 : ∀ y ∈ S1, y.val.gcd N = ((e y).2).val.gcd (ℓ ^ 3) := by
    intro y hy
    have hfy : f y = 1 := (mem_filter.mp hy).2
    have hcastM : (y.val : ZMod M) = 1 := by
      rw [← map_natCast f, ZMod.natCast_zmod_val]; exact hfy
    have hcopM : y.val.Coprime M := (ZMod.isUnit_iff_coprime _ M).mp (hcastM ▸ isUnit_one)
    have h1 : y.val.gcd N = y.val.gcd (ℓ ^ 3) := by
      have hg : y.val.gcd N = y.val.gcd (M * ℓ ^ 3) := congrArg (Nat.gcd y.val) hN
      rw [hg, Nat.gcd_comm, hcopM.symm.gcd_mul_left_cancel (ℓ ^ 3), Nat.gcd_comm]
    have h2 : ((e y).2).val = y.val % ℓ ^ 3 := by
      rw [he2 y]
      conv_lhs => rw [← ZMod.natCast_zmod_val y]
      rw [map_natCast, ZMod.val_natCast]
    rw [h1, h2, ← Nat.gcd_rec, Nat.gcd_comm]
  have hmaps : ∀ y ∈ S1, y.val.gcd N ∈ (range 4).image (fun h => ℓ ^ h) := by
    intro y hy
    rw [hgcd_S1 y hy]
    obtain ⟨h, hh, heq⟩ := (Nat.dvd_prime_pow hℓ).mp (Nat.gcd_dvd_right ((e y).2).val (ℓ ^ 3))
    exact mem_image.mpr ⟨h, mem_range.mpr (by omega), heq.symm⟩
  rw [← sum_fiberwise_of_maps_to hmaps,
    sum_image (fun a _ b _ hab => Nat.pow_right_injective hℓ.two_le hab)]
  refine sum_congr rfl fun h hh => ?_
  have hh3 : h ≤ 3 := Nat.lt_succ_iff.mp (mem_range.mp hh)
  have hconst : ∀ y ∈ S1.filter (fun y => y.val.gcd N = ℓ ^ h),
      nu X y = nu X ((ℓ ^ h : ℕ) : ZMod N) := by
    intro y hy
    rw [nu_eq_of_gcd horbit y, (mem_filter.mp hy).2]
  rw [sum_congr rfl hconst, sum_const, smul_eq_mul]
  congr 1
  have hpow_mul : ℓ ^ h * ℓ ^ (3 - h) = ℓ ^ 3 := by
    rw [← pow_add, Nat.add_sub_cancel' hh3]
  have hℓk_pos : 0 < ℓ ^ (3 - h) := pow_pos hℓ.pos (3 - h)
  have : NeZero (ℓ ^ (3 - h)) := ⟨hℓk_pos.ne'⟩
  rw [← ZMod.card_units_eq_totient, ← card_univ]
  symm
  refine card_bij'
    (fun (u : (ZMod (ℓ ^ (3 - h)))ˣ) _ =>
      e.symm (1, ((ℓ ^ h * (u : ZMod (ℓ ^ (3 - h))).val : ℕ) : ZMod (ℓ ^ 3))))
    (fun (y : ZMod N) (hy : y ∈ S1.filter (fun y => y.val.gcd N = ℓ ^ h)) =>
      have hyS1 : y ∈ S1 := (mem_filter.mp hy).1
      have hgcd_y : ((e y).2).val.gcd (ℓ ^ 3) = ℓ ^ h :=
        (hgcd_S1 y hyS1).symm.trans (mem_filter.mp hy).2
      have hcop_div : (((e y).2).val / ℓ ^ h).Coprime (ℓ ^ (3 - h)) := by
        have hq := Nat.coprime_div_gcd_div_gcd (m := ((e y).2).val) (n := ℓ ^ 3)
          (Nat.gcd_pos_of_pos_right _ hℓ3_pos)
        rw [hgcd_y] at hq
        have hdiv : ℓ ^ 3 / ℓ ^ h = ℓ ^ (3 - h) := by
          rw [← hpow_mul, Nat.mul_div_cancel_left _ (pow_pos hℓ.pos h)]
        rwa [hdiv] at hq
      ((ZMod.isUnit_iff_coprime _ _).mpr hcop_div).unit)
    ?_ ?_ ?_ ?_
  · intro u _
    let y := e.symm (1, ((ℓ ^ h * (u : ZMod (ℓ ^ (3 - h))).val : ℕ) : ZMod (ℓ ^ 3)))
    have hy1 : f y = 1 := by
      rw [← he1 y]; simp [y]
    have hyS1 : y ∈ S1 := mem_filter.mpr ⟨mem_univ _, hy1⟩
    refine mem_filter.mpr ⟨hyS1, ?_⟩
    rw [hgcd_S1 y hyS1]
    have hlt : ℓ ^ h * (u : ZMod (ℓ ^ (3 - h))).val < ℓ ^ 3 := by
      rw [← hpow_mul]
      exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) (pow_pos hℓ.pos h)
    have hval2 : ((e y).2).val = ℓ ^ h * (u : ZMod (ℓ ^ (3 - h))).val := by
      simp only [y, RingEquiv.apply_symm_apply, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    have hcop_u : (u : ZMod (ℓ ^ (3 - h))).val.Coprime (ℓ ^ (3 - h)) :=
      (ZMod.isUnit_iff_coprime _ _).mp (by rw [ZMod.natCast_zmod_val]; exact u.isUnit)
    rw [hval2, ← hpow_mul, Nat.gcd_mul_left, hcop_u.gcd_eq_one, mul_one]
  · intro _ _; exact mem_univ _
  · intro u _
    ext
    dsimp only [IsUnit.unit_spec]
    have hlt : ℓ ^ h * (u : ZMod (ℓ ^ (3 - h))).val < ℓ ^ 3 := by
      rw [← hpow_mul]
      exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) (pow_pos hℓ.pos h)
    simp only [RingEquiv.apply_symm_apply, ZMod.val_natCast, Nat.mod_eq_of_lt hlt,
      Nat.mul_div_cancel_left _ (pow_pos hℓ.pos h), ZMod.natCast_zmod_val]
  · intro y hy
    have hyS1 : y ∈ S1 := (mem_filter.mp hy).1
    have hgcd_y : ((e y).2).val.gcd (ℓ ^ 3) = ℓ ^ h :=
      (hgcd_S1 y hyS1).symm.trans (mem_filter.mp hy).2
    have hdiv_lt : ((e y).2).val / ℓ ^ h < ℓ ^ (3 - h) := by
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

end DivisorExpansion

section OrbitAndUnits

private lemma factorization_three_cubes {N a b c : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hN : N = a ^ 3 * b ^ 3 * c ^ 3) :
    N.factorization a = 3 ∧ N.factorization b = 3 ∧ N.factorization c = 3 := by
  have hfac : ∀ π : ℕ, N.factorization π =
      (if a = π then 3 else 0) + (if b = π then 3 else 0) + (if c = π then 3 else 0) := by
    intro π
    rw [hN, Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ ha.ne_zero) (pow_ne_zero _ hb.ne_zero))
        (pow_ne_zero _ hc.ne_zero),
      Nat.factorization_mul (pow_ne_zero _ ha.ne_zero) (pow_ne_zero _ hb.ne_zero)]
    simp only [Finsupp.add_apply, ha.factorization_pow, hb.factorization_pow,
      hc.factorization_pow, Finsupp.single_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [hfac a]; simp [hab.symm, hac.symm]
  · rw [hfac b]; simp [hab, hbc.symm]
  · rw [hfac c]; simp [hac, hbc]

private lemma factor_three_cubes {N a b c s t : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hN : N = a ^ 3 * b ^ 3 * c ^ 3) (hst : s * t = N) (hs_pos : 0 < s) (ht_pos : 0 < t) :
    ∃ sa sb sc ta tb tc : ℕ,
      sa + ta = 3 ∧ sb + tb = 3 ∧ sc + tc = 3 ∧
      s = a ^ sa * b ^ sb * c ^ sc ∧ t = a ^ ta * b ^ tb * c ^ tc := by
  have hfacN := factorization_three_cubes ha hb hc hab hac hbc hN
  have hsub : ∀ X : ℕ, X ∣ N → X.primeFactors ⊆ ({a, b, c} : Finset ℕ) := by
    intro X hXN π hπ
    rw [Nat.mem_primeFactors] at hπ
    have hπN : π ∣ a ^ 3 * b ^ 3 * c ^ 3 := hN ▸ hπ.2.1.trans hXN
    rcases hπ.1.dvd_mul.mp hπN with h1 | h3
    · rcases hπ.1.dvd_mul.mp h1 with h2 | h4
      · have := (Nat.prime_dvd_prime_iff_eq hπ.1 ha).mp (hπ.1.dvd_of_dvd_pow h2); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hπ.1 hb).mp (hπ.1.dvd_of_dvd_pow h4); simp [this]
    · have := (Nat.prime_dvd_prime_iff_eq hπ.1 hc).mp (hπ.1.dvd_of_dvd_pow h3); simp [this]
  have hrep : ∀ X : ℕ, 0 < X → X ∣ N →
      X = a ^ (X.factorization a) * b ^ (X.factorization b) * c ^ (X.factorization c) := by
    intro X hX hXN
    have hprod : X = ∏ π ∈ ({a, b, c} : Finset ℕ), π ^ (X.factorization π) := by
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hX.ne']
      refine prod_subset (hsub X hXN) fun π _ hnot => ?_
      have hz : X.factorization π = 0 := by
        by_contra hne
        have hmem : π ∈ X.factorization.support := Finsupp.mem_support_iff.mpr hne
        rw [Nat.support_factorization] at hmem
        exact hnot hmem
      dsimp only
      rw [hz, pow_zero]
    calc X = ∏ π ∈ ({a, b, c} : Finset ℕ), π ^ (X.factorization π) := hprod
      _ = a ^ (X.factorization a) * b ^ (X.factorization b) * c ^ (X.factorization c) := by
          rw [prod_insert (by simp [hab, hac]), prod_insert (by simp [hbc]), prod_singleton]
          ring
  refine ⟨s.factorization a, s.factorization b, s.factorization c,
    t.factorization a, t.factorization b, t.factorization c, ?_, ?_, ?_,
    hrep s hs_pos ⟨t, hst.symm⟩, hrep t ht_pos ⟨s, hst.symm.trans (mul_comm _ _)⟩⟩
  · have h := congrArg (fun k => k.factorization a) hst
    rw [Nat.factorization_mul hs_pos.ne' ht_pos.ne', Finsupp.add_apply, hfacN.1] at h
    exact h
  · have h := congrArg (fun k => k.factorization b) hst
    rw [Nat.factorization_mul hs_pos.ne' ht_pos.ne', Finsupp.add_apply, hfacN.2.1] at h
    exact h
  · have h := congrArg (fun k => k.factorization c) hst
    rw [Nat.factorization_mul hs_pos.ne' ht_pos.ne', Finsupp.add_apply, hfacN.2.2] at h
    exact h

/-- Projection inequality for `N = x^3 * y^3 * z^3` projecting `(X, Y)` onto `x^3 * y^3`. -/
private lemma proj_cube_ineq {N x y z sx sy sz tx ty tz : ℕ} [NeZero N]
    (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hN : N = x ^ 3 * y ^ 3 * z ^ 3)
    {X Y : Finset (ZMod N)} (hd : IsFormallyDual X Y) (hprim : IsPrimitive X)
    (horbit : ∀ (u : (ZMod N)ˣ) (w : ZMod N), nu X (↑u * w) = nu X w)
    (hs : X.card = x ^ sx * y ^ sy * z ^ sz) (ht : Y.card = x ^ tx * y ^ ty * z ^ tz) :
    let dx := 2 * sx - (3 + tx)
    let dy := 2 * sy - (3 + ty)
    let dz := 2 * sz - tz
    x ^ (2 + dx) * (x - 1) * y ^ (3 + dy) * z ^ dz ≤ x ^ (2 * sx) * y ^ (2 * sy) * z ^ (2 * sz) ∧
      (sy = 0 → x ^ (2 + dx) * (x - 1) * y ^ (3 + dy) * z ^ dz <
        x ^ (2 * sx) * y ^ (2 * sy) * z ^ (2 * sz)) := by
  have hxN : x ∣ N := hN ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self x (by omega)) _) _
  have hyN : y ∣ N := hN ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self y (by omega)) _) _
  have hfac := factorization_three_cubes hx hy hz hxy hxz hyz hN
  have hMN : x ^ (N.factorization x) * y ^ (N.factorization y) ∣ N := by
    rw [hfac.1, hfac.2.1, hN]; exact dvd_mul_right _ _
  obtain ⟨hD_pos, hdvd, hle, hlt_ny⟩ := two_prime_proj_exact hx hy hxy hxN hyN hd hprim horbit hMN
  set D := ((X ×ˢ X).filter fun q =>
    ZMod.castHom hMN (ZMod (x ^ (N.factorization x) * y ^ (N.factorization y))) (q.1 - q.2) = 1).card
  rw [hfac.1, hfac.2.1] at hdvd hle hlt_ny
  let dx := 2 * sx - (3 + tx)
  let dy := 2 * sy - (3 + ty)
  let dz := 2 * sz - tz
  have hD_ge : x ^ dx * y ^ dy * z ^ dz ≤ D := by
    have hdiv_pow : ∀ π e1 e2 : ℕ, π.Prime →
        π ^ e1 ∣ π ^ e2 * D →
        ∀ k : ℕ, k = e1 - e2 → π ^ k ∣ D := by
      intro π e1 e2 hπ hdiv k hk
      by_cases hle' : e1 ≤ e2
      · have hk0 : k = 0 := by omega
        rw [hk0, pow_zero]; exact one_dvd _
      · have he1 : e1 = e2 + k := by omega
        rw [he1, pow_add] at hdiv
        exact (mul_dvd_mul_iff_left (pow_ne_zero _ hπ.ne_zero)).mp hdiv
    have hX2 : X.card ^ 2 = x ^ (2 * sx) * y ^ (2 * sy) * z ^ (2 * sz) := by
      rw [hs]; ring
    have hMt : x ^ 3 * y ^ 3 * Y.card = x ^ (3 + tx) * y ^ (3 + ty) * z ^ tz := by
      rw [ht]; ring
    rw [hX2, hMt] at hdvd
    have hdx : x ^ dx ∣ D := by
      have h1 : x ^ (2 * sx) ∣ (x ^ (3 + tx) * D) * (y ^ (3 + ty) * z ^ tz) := by
        have : x ^ (2 * sx) ∣ x ^ (2 * sx) * y ^ (2 * sy) * z ^ (2 * sz) :=
          dvd_mul_of_dvd_left (dvd_mul_right _ _) _
        exact this.trans (hdvd.trans (dvd_of_eq (by ring)))
      have hcop : (x ^ (2 * sx)).Coprime (y ^ (3 + ty) * z ^ tz) :=
        (((Nat.coprime_primes hx hy).mpr hxy).pow_left _ |>.pow_right _).mul_right
          (((Nat.coprime_primes hx hz).mpr hxz).pow_left _ |>.pow_right _)
      exact hdiv_pow x (2 * sx) (3 + tx) hx (hcop.dvd_of_dvd_mul_right h1) dx rfl
    have hdy : y ^ dy ∣ D := by
      have h1 : y ^ (2 * sy) ∣ (y ^ (3 + ty) * D) * (x ^ (3 + tx) * z ^ tz) := by
        have : y ^ (2 * sy) ∣ x ^ (2 * sx) * y ^ (2 * sy) * z ^ (2 * sz) :=
          dvd_mul_of_dvd_left (dvd_mul_left _ _) _
        exact this.trans (hdvd.trans (dvd_of_eq (by ring)))
      have hcop : (y ^ (2 * sy)).Coprime (x ^ (3 + tx) * z ^ tz) :=
        (((Nat.coprime_primes hy hx).mpr hxy.symm).pow_left _ |>.pow_right _).mul_right
          (((Nat.coprime_primes hy hz).mpr hyz).pow_left _ |>.pow_right _)
      exact hdiv_pow y (2 * sy) (3 + ty) hy (hcop.dvd_of_dvd_mul_right h1) dy rfl
    have hdz : z ^ dz ∣ D := by
      have h1 : z ^ (2 * sz) ∣ (z ^ tz * D) * (x ^ (3 + tx) * y ^ (3 + ty)) := by
        have : z ^ (2 * sz) ∣ x ^ (2 * sx) * y ^ (2 * sy) * z ^ (2 * sz) := dvd_mul_left _ _
        exact this.trans (hdvd.trans (dvd_of_eq (by ring)))
      have hcop : (z ^ (2 * sz)).Coprime (x ^ (3 + tx) * y ^ (3 + ty)) :=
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
  have hL : x ^ (2 + dx) * (x - 1) * y ^ (3 + dy) * z ^ dz =
      x ^ (3 - 1) * (x - 1) * y ^ 3 * (x ^ dx * y ^ dy * z ^ dz) := by
    rw [show 3 - 1 = 2 by omega, pow_add, pow_add]; ring
  have hmono : x ^ (2 + dx) * (x - 1) * y ^ (3 + dy) * z ^ dz ≤
      x ^ (3 - 1) * (x - 1) * y ^ 3 * D := by
    rw [hL]
    exact Nat.mul_le_mul_left _ hD_ge
  refine ⟨hmono.trans (hX2 ▸ hle), ?_⟩
  intro hsy0
  have hny : ¬ y ∣ X.card := by
    rw [hs, hsy0, pow_zero, mul_one]
    have hcop : y.Coprime (x ^ sx * z ^ sz) :=
      (((Nat.coprime_primes hy hx).mpr hxy.symm).pow_right _).mul_right
        (((Nat.coprime_primes hy hz).mpr hyz).pow_right _)
    exact hy.coprime_iff_not_dvd.mp hcop
  exact lt_of_le_of_lt hmono (hX2 ▸ hlt_ny hny)

/-- Unified `GeneralGain` + exact `D_M(X) = ℓ^3` argument proving `nu X 1 = 1` for an odd prime
`ℓ` with `X.card = ℓ^2 * m` (`ℓ ∤ m`), `Y.card = ℓ * k` (`ℓ ∤ k`), and `D_{N/ℓ^3}(X) = ℓ^3`. -/
private lemma nu_one_eq_one_of_cube_proj {N M ℓ : ℕ} [NeZero N] [NeZero M]
    (hℓ : ℓ.Prime) (hℓ3 : 3 ≤ ℓ) (hcop : M.Coprime (ℓ ^ 3)) (hN : N = M * ℓ ^ 3) (hMN : M ∣ N)
    {X Y : Finset (ZMod N)} (hd : IsFormallyDual X Y)
    (horbit : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu X (↑u * y) = nu X y)
    (hXfac : X.card.factorization ℓ = 2) (hYfac : Y.card.factorization ℓ = 1)
    (hD : ((X ×ˢ X).filter fun z => ZMod.castHom hMN (ZMod M) (z.1 - z.2) = 1).card = ℓ ^ 3) :
    nu X 1 = 1 := by
  have hsum := proj_diff_prime_cube hℓ hcop hN hMN horbit
  rw [hD] at hsum
  have hsum4 : (ℓ ^ 3).totient * nu X 1 + (ℓ ^ 2).totient * nu X (ℓ : ZMod N) +
      ℓ.totient * nu X ((ℓ ^ 2 : ℕ) : ZMod N) + 1 * nu X ((ℓ ^ 3 : ℕ) : ZMod N) = ℓ ^ 3 := by
    have h1 := hsum.symm
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h1
    simpa only [Nat.sub_zero, pow_zero, Nat.cast_one, show 3 - 1 = 2 by omega, pow_one,
      show 3 - 2 = 1 by omega, show 3 - 3 = 0 by omega, Nat.totient_one] using h1
  have htot3 : (ℓ ^ 3).totient = ℓ ^ 2 * (ℓ - 1) := by
    simpa using Nat.totient_prime_pow hℓ (show 0 < 3 by omega)
  have htot2 : (ℓ ^ 2).totient = ℓ * (ℓ - 1) := by
    simpa using Nat.totient_prime_pow hℓ (show 0 < 2 by omega)
  have htot1 : ℓ.totient = ℓ - 1 := Nat.totient_prime hℓ
  rw [htot3, htot2, htot1, one_mul] at hsum4
  have hgain_pow : ∀ h : ℕ, h ≤ 3 →
      (∀ k < h, nu X ((ℓ ^ k : ℕ) : ZMod N) = 0) →
      ℓ ^ (2 * h) ∣ nu X ((ℓ ^ h : ℕ) : ZMod N) := by
    intro h hh3 hzero
    let x0 : ZMod N := ((ℓ ^ h : ℕ) : ZMod N)
    have hℓh_dvd_N : ℓ ^ h ∣ N := by
      rw [hN]; exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow ℓ hh3) M
    have hgcd_x0 : x0.val.gcd N = ℓ ^ h := by
      dsimp [x0]
      rw [ZMod.val_natCast, ← Nat.gcd_rec, Nat.gcd_comm]
      exact Nat.gcd_eq_left hℓh_dvd_N
    have hun : ∀ y : ZMod N, y.val.gcd N ∣ x0.val.gcd N → y.val.gcd N ≠ x0.val.gcd N →
        nu X y = 0 := by
      intro y hdvd hne
      rw [hgcd_x0] at hdvd hne
      obtain ⟨k, hkh, hyk⟩ := (Nat.dvd_prime_pow hℓ).mp hdvd
      have hlt : k < h := by
        rcases eq_or_lt_of_le hkh with rfl | hlt
        · exact absurd hyk hne
        · exact hlt
      rw [nu_eq_of_gcd horbit y, hyk]
      exact hzero k hlt
    have hg := general_gain hd x0 hun
    rw [hgcd_x0] at hg
    by_cases hnu0 : nu X x0 = 0
    · rw [hnu0]; exact dvd_zero _
    have hX0 : X.card ≠ 0 := hd.1.card_pos.ne'
    have hY0 : Y.card ≠ 0 := hd.2.1.card_pos.ne'
    have hL0 : X.card * (ℓ ^ h) ^ 2 ≠ 0 := mul_ne_zero hX0 (pow_ne_zero 2 (pow_ne_zero h hℓ.ne_zero))
    have hR0 : Y.card ^ 2 * nu X x0 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hY0) hnu0
    have hle_fac := (Nat.factorization_le_iff_dvd hL0 hR0).mpr hg ℓ
    rw [Nat.factorization_mul hX0 (pow_ne_zero 2 (pow_ne_zero h hℓ.ne_zero)), Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hℓ.factorization_pow,
      Finsupp.single_eq_same, hXfac] at hle_fac
    rw [Nat.factorization_mul (pow_ne_zero 2 hY0) hnu0, Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hYfac] at hle_fac
    exact (hℓ.pow_dvd_iff_le_factorization hnu0).mpr (by omega)
  have hnu1_pos : 0 < nu X 1 := by
    by_contra h0
    have hz0 : nu X 1 = 0 := by omega
    have hz1 : nu X (ℓ : ZMod N) = 0 := by
      have hd1 : ℓ ^ 2 ∣ nu X (ℓ : ZMod N) := by
        simpa only [pow_one] using hgain_pow 1 (by omega) (fun k hk => by
          have : k = 0 := by omega
          subst this; simpa using hz0)
      by_contra hne
      have hge : ℓ ^ 2 ≤ nu X (ℓ : ZMod N) := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd1
      have hterm : ℓ * (ℓ - 1) * ℓ ^ 2 ≤ ℓ ^ 3 := by
        have h1 : ℓ * (ℓ - 1) * ℓ ^ 2 ≤ ℓ * (ℓ - 1) * nu X (ℓ : ZMod N) :=
          Nat.mul_le_mul_left _ hge
        omega
      have hgt : ℓ ^ 3 < ℓ * (ℓ - 1) * ℓ ^ 2 := by
        calc ℓ ^ 3 = ℓ ^ 3 * 1 := by ring
          _ < ℓ ^ 3 * (ℓ - 1) := Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos hℓ.pos 3)
          _ = ℓ * (ℓ - 1) * ℓ ^ 2 := by ring
      omega
    have hz2 : nu X ((ℓ ^ 2 : ℕ) : ZMod N) = 0 := by
      have hd2 : ℓ ^ 4 ∣ nu X ((ℓ ^ 2 : ℕ) : ZMod N) :=
        hgain_pow 2 (by omega) (fun k hk => by
          have hk01 : k = 0 ∨ k = 1 := by omega
          rcases hk01 with rfl | rfl
          · simpa using hz0
          · simpa using hz1)
      by_contra hne
      have hge : ℓ ^ 4 ≤ nu X ((ℓ ^ 2 : ℕ) : ZMod N) := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd2
      have hterm : (ℓ - 1) * ℓ ^ 4 ≤ ℓ ^ 3 := by
        have h1 : (ℓ - 1) * ℓ ^ 4 ≤ (ℓ - 1) * nu X ((ℓ ^ 2 : ℕ) : ZMod N) :=
          Nat.mul_le_mul_left _ hge
        omega
      have hgt : ℓ ^ 3 < (ℓ - 1) * ℓ ^ 4 := by
        calc ℓ ^ 3 < ℓ ^ 4 := Nat.pow_lt_pow_right hℓ.one_lt (by omega)
          _ = 1 * ℓ ^ 4 := by ring
          _ ≤ (ℓ - 1) * ℓ ^ 4 := Nat.mul_le_mul_right _ (by omega)
      omega
    have hz3 : nu X ((ℓ ^ 3 : ℕ) : ZMod N) = 0 := by
      have hd3 : ℓ ^ 6 ∣ nu X ((ℓ ^ 3 : ℕ) : ZMod N) :=
        hgain_pow 3 (by omega) (fun k hk => by
          have hk012 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
          rcases hk012 with rfl | rfl | rfl
          · simpa using hz0
          · simpa using hz1
          · exact hz2)
      by_contra hne
      have hge : ℓ ^ 6 ≤ nu X ((ℓ ^ 3 : ℕ) : ZMod N) := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd3
      have hgt : ℓ ^ 3 < ℓ ^ 6 := Nat.pow_lt_pow_right hℓ.one_lt (by omega)
      omega
    rw [hz0, hz1, hz2, hz3] at hsum4
    have hℓ3_pos : 0 < ℓ ^ 3 := pow_pos hℓ.pos 3
    omega
  have hle1 : ℓ ^ 2 * (ℓ - 1) * nu X 1 ≤ ℓ ^ 3 := by omega
  have hle2 : (ℓ - 1) * nu X 1 ≤ ℓ := by
    refine Nat.le_of_mul_le_mul_left ?_ (pow_pos hℓ.pos 2)
    calc ℓ ^ 2 * ((ℓ - 1) * nu X 1) = ℓ ^ 2 * (ℓ - 1) * nu X 1 := by ring
      _ ≤ ℓ ^ 3 := hle1
      _ = ℓ ^ 2 * ℓ := by ring
  by_contra hne1
  have hge2 : 2 ≤ nu X 1 := by omega
  have h2 : (ℓ - 1) * 2 ≤ (ℓ - 1) * nu X 1 := Nat.mul_le_mul_left _ hge2
  omega

private lemma solve_112 {N p q r : ℕ} [NeZero N]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hqr : q < r) (hpq : p ≠ q) (hpr : p ≠ r)
    (hNp : N = p ^ 3 * q ^ 3 * r ^ 3)
    {U V : Finset (ZMod N)} (hdUV : IsFormallyDual U V) (hprimU : IsPrimitive U) (hprimV : IsPrimitive V)
    (horbU : ∀ (u : (ZMod N)ˣ) (w : ZMod N), nu U (↑u * w) = nu U w)
    (horbV : ∀ (u : (ZMod N)ˣ) (w : ZMod N), nu V (↑u * w) = nu V w)
    (hVcard : V.card = p * q ^ 2 * r ^ 2) (hUcard : U.card = p ^ 2 * q * r) :
    r < p ∧ q * (r - 1) < p ∧ nu V 1 = 1 ∧ nu U 1 = 1 := by
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  have hr3 : 3 ≤ r := by omega
  have hfac := factorization_three_cubes hp hq hr hpq hpr (by omega) hNp
  have hqN : q ∣ N := hNp ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _) _
  have hrN : r ∣ N := hNp ▸ dvd_mul_of_dvd_right (dvd_pow_self r (by omega)) _
  have hpN : p ∣ N := hNp ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _) _
  have hMY_dvd : r ^ (N.factorization r) * q ^ (N.factorization q) ∣ N := by
    rw [hfac.2.2, hfac.2.1, hNp]; exact ⟨p ^ 3, by ring⟩
  obtain ⟨hDY_pos, hDY_dvd, hDY_le, _⟩ :=
    two_prime_proj_exact hr hq (by omega) hrN hqN hdUV hprimU horbU hMY_dvd
  set DY := ((U ×ˢ U).filter fun z =>
    ZMod.castHom hMY_dvd (ZMod (r ^ (N.factorization r) * q ^ (N.factorization q)))
      (z.1 - z.2) = 1).card
  rw [hfac.2.2, hfac.2.1] at hDY_dvd hDY_le
  have hp3_dvd_DY : p ^ 3 ∣ DY := by
    rw [hUcard, hVcard] at hDY_dvd
    have h1 : p ^ 4 ∣ (p * DY) * (r ^ 5 * q ^ 5) := by
      have : p ^ 4 ∣ (p ^ 2 * q * r) ^ 2 := ⟨q ^ 2 * r ^ 2, by ring⟩
      exact this.trans (hDY_dvd.trans (dvd_of_eq (by ring)))
    have hcop : (p ^ 4).Coprime (r ^ 5 * q ^ 5) :=
      (((Nat.coprime_primes hp hr).mpr hpr).pow_left _ |>.pow_right _).mul_right
        (((Nat.coprime_primes hp hq).mpr hpq).pow_left _ |>.pow_right _)
    have h2 : p ^ 4 ∣ p * DY := hcop.dvd_of_dvd_mul_right h1
    have h3 : p * p ^ 3 ∣ p * DY := by convert h2 using 1; ring
    exact (mul_dvd_mul_iff_left hp.ne_zero).mp h3
  obtain ⟨kY, hkY⟩ := hp3_dvd_DY
  have hkY_pos : 0 < kY := by
    by_contra h0; have : kY = 0 := by omega
    rw [this, mul_zero] at hkY; omega
  have hqrm_le : q * (r - 1) * kY ≤ p := by
    rw [hkY, hUcard] at hDY_le
    have h1 : p ^ 3 * q ^ 2 * r ^ 2 * (q * (r - 1) * kY) ≤ p ^ 3 * q ^ 2 * r ^ 2 * p := by
      calc p ^ 3 * q ^ 2 * r ^ 2 * (q * (r - 1) * kY)
          = r ^ (3 - 1) * (r - 1) * q ^ 3 * (p ^ 3 * kY) := by
              rw [show 3 - 1 = 2 by omega]; ring
        _ ≤ (p ^ 2 * q * r) ^ 2 := hDY_le
        _ = p ^ 3 * q ^ 2 * r ^ 2 * p := by ring
    exact Nat.le_of_mul_le_mul_left h1
      (Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos 3) (pow_pos hq.pos 2)) (pow_pos hr.pos 2))
  have hqrm_le_p : q * (r - 1) ≤ p := by
    calc q * (r - 1) = q * (r - 1) * 1 := by ring
      _ ≤ q * (r - 1) * kY := Nat.mul_le_mul_left _ hkY_pos
      _ ≤ p := hqrm_le
  have hqrm_lt_p : q * (r - 1) < p := by
    rcases eq_or_lt_of_le hqrm_le_p with heq | hlt
    · exfalso
      have hq_dvd : q ∣ p := ⟨r - 1, heq.symm⟩
      rcases hp.eq_one_or_self_of_dvd q hq_dvd with hq1 | hqp
      · omega
      · exact hpq hqp.symm
    · exact hlt
  have hr_lt_p : r < p := by
    have h1 : 2 * (r - 1) ≤ q * (r - 1) := Nat.mul_le_mul_right _ hq2
    omega
  have hp3 : 3 ≤ p := by omega
  have hMX_dvd : p ^ (N.factorization p) * q ^ (N.factorization q) ∣ N := by
    rw [hfac.1, hfac.2.1, hNp]; exact dvd_mul_right _ _
  obtain ⟨hDX_pos, hDX_dvd, hDX_le, _⟩ :=
    two_prime_proj_exact hp hq hpq hpN hqN (isFormallyDual_symm hdUV) hprimV horbV hMX_dvd
  set DX := ((V ×ˢ V).filter fun z =>
    ZMod.castHom hMX_dvd (ZMod (p ^ (N.factorization p) * q ^ (N.factorization q)))
      (z.1 - z.2) = 1).card
  rw [hfac.1, hfac.2.1] at hDX_dvd hDX_le
  have hr3_dvd_DX : r ^ 3 ∣ DX := by
    rw [hVcard, hUcard] at hDX_dvd
    have h1 : r ^ 4 ∣ (r * DX) * (p ^ 5 * q ^ 4) := by
      have : r ^ 4 ∣ (p * q ^ 2 * r ^ 2) ^ 2 := ⟨p ^ 2 * q ^ 4, by ring⟩
      exact this.trans (hDX_dvd.trans (dvd_of_eq (by ring)))
    have hcop : (r ^ 4).Coprime (p ^ 5 * q ^ 4) :=
      (((Nat.coprime_primes hr hp).mpr hpr.symm).pow_left _ |>.pow_right _).mul_right
        (((Nat.coprime_primes hr hq).mpr (by omega)).pow_left _ |>.pow_right _)
    have h2 : r ^ 4 ∣ r * DX := hcop.dvd_of_dvd_mul_right h1
    have h3 : r * r ^ 3 ∣ r * DX := by convert h2 using 1; ring
    exact (mul_dvd_mul_iff_left hr.ne_zero).mp h3
  obtain ⟨kX, hkX⟩ := hr3_dvd_DX
  have hkX_pos : 0 < kX := by
    by_contra h0; have : kX = 0 := by omega
    rw [this, mul_zero] at hkX; omega
  have hp1_le : (p - 1) * kX ≤ q * r := by
    rw [hkX, hVcard] at hDX_le
    have h1 : p ^ 2 * q ^ 3 * r ^ 3 * ((p - 1) * kX) ≤ p ^ 2 * q ^ 3 * r ^ 3 * (q * r) := by
      calc p ^ 2 * q ^ 3 * r ^ 3 * ((p - 1) * kX)
          = p ^ (3 - 1) * (p - 1) * q ^ 3 * (r ^ 3 * kX) := by
              rw [show 3 - 1 = 2 by omega]; ring
        _ ≤ (p * q ^ 2 * r ^ 2) ^ 2 := hDX_le
        _ = p ^ 2 * q ^ 3 * r ^ 3 * (q * r) := by ring
    exact Nat.le_of_mul_le_mul_left h1
      (Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos 2) (pow_pos hq.pos 3)) (pow_pos hr.pos 3))
  have hp_le_qr1 : p ≤ q * r + 1 := by
    have h1 : p - 1 ≤ (p - 1) * kX := Nat.le_mul_of_pos_right _ hkX_pos
    omega
  have h2qr : q * r + 1 < 2 * (q * (r - 1)) := by
    have h1 : q * (r - 1) + q = q * r := by
      calc q * (r - 1) + q = q * (r - 1 + 1) := by ring
        _ = q * r := by congr 1; omega
    have h2 : q * (r - 2) + q = q * (r - 1) := by
      calc q * (r - 2) + q = q * (r - 2 + 1) := by ring
        _ = q * (r - 1) := by congr 1; omega
    have h3 : 2 ≤ q * (r - 2) := by nlinarith
    omega
  have hkY_eq1 : kY = 1 := by
    by_contra hne
    have h2 : 2 ≤ kY := by omega
    have h3 : q * (r - 1) * 2 ≤ q * (r - 1) * kY := Nat.mul_le_mul_left _ h2
    omega
  have hkX_eq1 : kX = 1 := by
    by_contra hne
    have h2 : 2 ≤ kX := by omega
    have h3 : (p - 1) * 2 ≤ (p - 1) * kX := Nat.mul_le_mul_left _ h2
    omega
  have hDY_eq : DY = p ^ 3 := by rw [hkY, hkY_eq1, mul_one]
  have hDX_eq : DX = r ^ 3 := by rw [hkX, hkX_eq1, mul_one]
  have hV_fac_r : V.card.factorization r = 2 := by
    rw [hVcard, Nat.factorization_mul (mul_ne_zero hp.ne_zero (pow_ne_zero 2 hq.ne_zero))
        (pow_ne_zero 2 hr.ne_zero),
      Nat.factorization_mul hp.ne_zero (pow_ne_zero 2 hq.ne_zero)]
    simp [Finsupp.add_apply, hp.factorization, hq.factorization_pow, hr.factorization_pow,
      hpr, show q ≠ r by omega]
  have hU_fac_r : U.card.factorization r = 1 := by
    rw [hUcard, Nat.factorization_mul (mul_ne_zero (pow_ne_zero 2 hp.ne_zero) hq.ne_zero)
        hr.ne_zero,
      Nat.factorization_mul (pow_ne_zero 2 hp.ne_zero) hq.ne_zero]
    simp [Finsupp.add_apply, hp.factorization_pow, hq.factorization, hr.factorization,
      hpr, show q ≠ r by omega]
  have hU_fac_p : U.card.factorization p = 2 := by
    rw [hUcard, Nat.factorization_mul (mul_ne_zero (pow_ne_zero 2 hp.ne_zero) hq.ne_zero)
        hr.ne_zero,
      Nat.factorization_mul (pow_ne_zero 2 hp.ne_zero) hq.ne_zero]
    simp [Finsupp.add_apply, hp.factorization_pow, hq.factorization, hr.factorization,
      hpq.symm, hpr.symm]
  have hV_fac_p : V.card.factorization p = 1 := by
    rw [hVcard, Nat.factorization_mul (mul_ne_zero hp.ne_zero (pow_ne_zero 2 hq.ne_zero))
        (pow_ne_zero 2 hr.ne_zero),
      Nat.factorization_mul hp.ne_zero (pow_ne_zero 2 hq.ne_zero)]
    simp [Finsupp.add_apply, hp.factorization, hq.factorization_pow, hr.factorization_pow,
      hpq.symm, hpr.symm]
  have hcopY : (r ^ (N.factorization r) * q ^ (N.factorization q)).Coprime (p ^ 3) := by
    rw [hfac.2.2, hfac.2.1]
    exact ((((Nat.coprime_primes hr hp).mpr hpr.symm).pow_left _).pow_right _).mul_left
      ((((Nat.coprime_primes hq hp).mpr hpq.symm).pow_left _).pow_right _)
  have hcopX : (p ^ (N.factorization p) * q ^ (N.factorization q)).Coprime (r ^ 3) := by
    rw [hfac.1, hfac.2.1]
    exact ((((Nat.coprime_primes hp hr).mpr hpr).pow_left _).pow_right _).mul_left
      ((((Nat.coprime_primes hq hr).mpr (by omega)).pow_left _).pow_right _)
  have hNY_eq : N = (r ^ (N.factorization r) * q ^ (N.factorization q)) * p ^ 3 := by
    rw [hfac.2.2, hfac.2.1, hNp]; ring
  have hNX_eq : N = (p ^ (N.factorization p) * q ^ (N.factorization q)) * r ^ 3 := by
    rw [hfac.1, hfac.2.1, hNp]
  have : NeZero (r ^ (N.factorization r) * q ^ (N.factorization q)) :=
    ⟨mul_ne_zero (pow_ne_zero _ hr.ne_zero) (pow_ne_zero _ hq.ne_zero)⟩
  have : NeZero (p ^ (N.factorization p) * q ^ (N.factorization q)) :=
    ⟨mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)⟩
  have hnuU : nu U 1 = 1 :=
    nu_one_eq_one_of_cube_proj hp hp3 hcopY hNY_eq hMY_dvd hdUV horbU hU_fac_p hV_fac_p hDY_eq
  have hnuV : nu V 1 = 1 :=
    nu_one_eq_one_of_cube_proj hr hr3 hcopX hNX_eq hMX_dvd (isFormallyDual_symm hdUV) horbV
      hV_fac_r hU_fac_r hDX_eq
  exact ⟨hr_lt_p, hqrm_lt_p, hnuV, hnuU⟩

private lemma kill_111_ordered {N p1 p2 p3 : ℕ} [NeZero N]
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (h32 : p3 < p2) (h21 : p2 < p1) (hNp : N = p1 ^ 3 * p2 ^ 3 * p3 ^ 3)
    {U V : Finset (ZMod N)} (hdUV : IsFormallyDual U V) (hprimU : IsPrimitive U)
    (horbU : ∀ (u : (ZMod N)ˣ) (w : ZMod N), nu U (↑u * w) = nu U w)
    (hUp : U.card = p1 ^ 1 * p2 ^ 1 * p3 ^ 1) (hVp : V.card = p1 ^ 2 * p2 ^ 2 * p3 ^ 2) :
    False := by
  have h1 := (proj_cube_ineq (sx := 1) (sy := 1) (sz := 1) (tx := 2) (ty := 2) (tz := 2)
    hp1 hp2 hp3 (by omega) (by omega) (by omega) hNp
    hdUV hprimU horbU hUp hVp).1
  norm_num at h1
  have h1' : p1 ^ 2 * p2 ^ 2 * ((p1 - 1) * p2) ≤ p1 ^ 2 * p2 ^ 2 * p3 ^ 2 := by
    calc p1 ^ 2 * p2 ^ 2 * ((p1 - 1) * p2) = p1 ^ 2 * (p1 - 1) * p2 ^ 3 := by ring
      _ ≤ p1 ^ 2 * p2 ^ 2 * p3 ^ 2 := h1
  have hle : (p1 - 1) * p2 ≤ p3 ^ 2 :=
    Nat.le_of_mul_le_mul_left h1' (Nat.mul_pos (pow_pos hp1.pos 2) (pow_pos hp2.pos 2))
  have hge : (p3 + 1) * (p3 + 1) ≤ (p1 - 1) * p2 :=
    Nat.mul_le_mul (by omega) (by omega)
  have hexp : (p3 + 1) * (p3 + 1) = p3 ^ 2 + 2 * p3 + 1 := by ring
  omega

private lemma kill_012 {N x y z : ℕ} [NeZero N]
    (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hNxyz : N = x ^ 3 * y ^ 3 * z ^ 3)
    {U V : Finset (ZMod N)} (hdUV : IsFormallyDual U V) (hprimU : IsPrimitive U) (hprimV : IsPrimitive V)
    (horbU : ∀ (u : (ZMod N)ˣ) (w : ZMod N), nu U (↑u * w) = nu U w)
    (horbV : ∀ (u : (ZMod N)ˣ) (w : ZMod N), nu V (↑u * w) = nu V w)
    (hU_card : U.card = x ^ 0 * y ^ 1 * z ^ 2) (hV_card : V.card = x ^ 3 * y ^ 2 * z ^ 1) :
    False := by
  have hx2 : 2 ≤ x := hx.two_le
  have hy2 : 2 ≤ y := hy.two_le
  have h1 := (proj_cube_ineq (sx := 1) (sy := 0) (sz := 2) (tx := 2) (ty := 3) (tz := 1)
    hy hx hz hxy.symm hyz hxz (by rw [hNxyz]; ring)
    hdUV hprimU horbU (by rw [hU_card]; ring) (by rw [hV_card]; ring)).2 rfl
  norm_num at h1
  have h1' : y ^ 2 * z ^ 3 * ((y - 1) * x ^ 3) < y ^ 2 * z ^ 3 * z := by
    calc y ^ 2 * z ^ 3 * ((y - 1) * x ^ 3) = y ^ 2 * (y - 1) * x ^ 3 * z ^ 3 := by ring
      _ < y ^ 2 * z ^ 4 := h1
      _ = y ^ 2 * z ^ 3 * z := by ring
  have hlt_z : (y - 1) * x ^ 3 < z := Nat.lt_of_mul_lt_mul_left h1'
  have h2 := (proj_cube_ineq (sx := 1) (sy := 2) (sz := 3) (tx := 2) (ty := 1) (tz := 0)
    hz hy hx hyz.symm hxz.symm hxy.symm (by rw [hNxyz]; ring)
    (isFormallyDual_symm hdUV) hprimV horbV (by rw [hV_card]; ring) (by rw [hU_card]; ring)).1
  norm_num at h2
  have h2' : z ^ 2 * y ^ 3 * x ^ 6 * (z - 1) ≤ z ^ 2 * y ^ 3 * x ^ 6 * y := by
    calc z ^ 2 * y ^ 3 * x ^ 6 * (z - 1) = z ^ 2 * (z - 1) * y ^ 3 * x ^ 6 := by ring
      _ ≤ z ^ 2 * y ^ 4 * x ^ 6 := h2
      _ = z ^ 2 * y ^ 3 * x ^ 6 * y := by ring
  have hle_y : z - 1 ≤ y := Nat.le_of_mul_le_mul_left h2'
    (Nat.mul_pos (Nat.mul_pos (pow_pos hz.pos 2) (pow_pos hy.pos 3)) (pow_pos hx.pos 6))
  have hx3 : 8 ≤ x ^ 3 := by simpa using Nat.pow_le_pow_left hx2 3
  have hbig : (y - 1) * 8 ≤ (y - 1) * x ^ 3 := Nat.mul_le_mul_left _ hx3
  omega

private lemma kill_002 {N x y z : ℕ} [NeZero N]
    (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hNxyz : N = x ^ 3 * y ^ 3 * z ^ 3)
    {U V : Finset (ZMod N)} (hdUV : IsFormallyDual U V) (hprimV : IsPrimitive V)
    (horbV : ∀ (u : (ZMod N)ˣ) (w : ZMod N), nu V (↑u * w) = nu V w)
    (hU_card : U.card = x ^ 0 * y ^ 0 * z ^ 2) (hV_card : V.card = x ^ 3 * y ^ 3 * z ^ 1) :
    False := by
  have hx2 : 2 ≤ x := hx.two_le
  have hz2 : 2 ≤ z := hz.two_le
  have h1 := (proj_cube_ineq (sx := 1) (sy := 3) (sz := 3) (tx := 2) (ty := 0) (tz := 0)
    hz hx hy hxz.symm hyz.symm hxy (by rw [hNxyz]; ring)
    (isFormallyDual_symm hdUV) hprimV horbV (by rw [hV_card]; ring) (by rw [hU_card]; ring)).1
  norm_num at h1
  have h1' : z ^ 2 * x ^ 6 * y ^ 6 * (z - 1) ≤ z ^ 2 * x ^ 6 * y ^ 6 * 1 := by
    calc z ^ 2 * x ^ 6 * y ^ 6 * (z - 1) = z ^ 2 * (z - 1) * x ^ 6 * y ^ 6 := by ring
      _ ≤ z ^ 2 * x ^ 6 * y ^ 6 * 1 := by linarith
  have hz_le2 : z - 1 ≤ 1 := Nat.le_of_mul_le_mul_left h1'
    (Nat.mul_pos (Nat.mul_pos (pow_pos hz.pos 2) (pow_pos hx.pos 6)) (pow_pos hy.pos 6))
  have hz_eq2 : z = 2 := by omega
  have h2 := (proj_cube_ineq (sx := 3) (sy := 1) (sz := 3) (tx := 0) (ty := 2) (tz := 0)
    hx hz hy hxz hxy hyz.symm (by rw [hNxyz]; ring)
    (isFormallyDual_symm hdUV) hprimV horbV (by rw [hV_card]; ring) (by rw [hU_card]; ring)).1
  norm_num at h2
  have h2' : x ^ 5 * z ^ 2 * y ^ 6 * ((x - 1) * z) ≤ x ^ 5 * z ^ 2 * y ^ 6 * x := by
    calc x ^ 5 * z ^ 2 * y ^ 6 * ((x - 1) * z) = x ^ 5 * (x - 1) * z ^ 3 * y ^ 6 := by ring
      _ ≤ x ^ 6 * z ^ 2 * y ^ 6 := h2
      _ = x ^ 5 * z ^ 2 * y ^ 6 * x := by ring
  have hxz_le : (x - 1) * z ≤ x := Nat.le_of_mul_le_mul_left h2'
    (Nat.mul_pos (Nat.mul_pos (pow_pos hx.pos 5) (pow_pos hz.pos 2)) (pow_pos hy.pos 6))
  rw [hz_eq2] at hxz_le
  exact absurd (show x = z by omega) hxz

private lemma elim_other_orbits {N x y z sx sy sz tx ty tz : ℕ} [NeZero N]
    (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hNxyz : N = x ^ 3 * y ^ 3 * z ^ 3)
    {U V : Finset (ZMod N)} (hdUV : IsFormallyDual U V) (hprimU : IsPrimitive U) (hprimV : IsPrimitive V)
    (horbU : ∀ (u : (ZMod N)ˣ) (w : ZMod N), nu U (↑u * w) = nu U w)
    (horbV : ∀ (u : (ZMod N)ˣ) (w : ZMod N), nu V (↑u * w) = nu V w)
    (hX : sx + tx = 3) (hY : sy + ty = 3) (hZ : sz + tz = 3)
    (hle1 : sx ≤ sy) (hle2 : sy ≤ sz) (hsum4 : sx + sy + sz ≤ 4)
    (hU_card : U.card = x ^ sx * y ^ sy * z ^ sz) (hV_card : V.card = x ^ tx * y ^ ty * z ^ tz) :
    sx = 1 ∧ sy = 1 ∧ sz = 2 := by
  have hx2 : 2 ≤ x := hx.two_le
  have hy2 : 2 ≤ y := hy.two_le
  have hz2 : 2 ≤ z := hz.two_le
  have hten : (sx = 0 ∧ sy = 0 ∧ sz = 0) ∨ (sx = 0 ∧ sy = 0 ∧ sz = 1) ∨
      (sx = 0 ∧ sy = 0 ∧ sz = 2) ∨ (sx = 0 ∧ sy = 1 ∧ sz = 1) ∨
      (sx = 0 ∧ sy = 0 ∧ sz = 3) ∨ (sx = 0 ∧ sy = 1 ∧ sz = 2) ∨
      (sx = 1 ∧ sy = 1 ∧ sz = 1) ∨ (sx = 0 ∧ sy = 1 ∧ sz = 3) ∨
      (sx = 0 ∧ sy = 2 ∧ sz = 2) ∨ (sx = 1 ∧ sy = 1 ∧ sz = 2) := by omega
  rcases hten with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exfalso
    have hlt := (proj_cube_ineq (sx := 0) (sy := 0) (sz := 0) (tx := tx) (ty := ty) (tz := tz)
      hx hy hz hxy hxz hyz hNxyz hdUV hprimU horbU hU_card hV_card).2 rfl
    norm_num at hlt
    have h1 : 1 ≤ x ^ 2 * (x - 1) * y ^ 3 :=
      Nat.mul_pos (Nat.mul_pos (pow_pos hx.pos 2) (by omega)) (pow_pos hy.pos 3)
    omega
  · exfalso
    have htx : tx = 3 := by omega
    have hty : ty = 3 := by omega
    have htz : tz = 2 := by omega
    subst htx; subst hty; subst htz
    have hlt := (proj_cube_ineq (sx := 1) (sy := 0) (sz := 0) (tx := 2) (ty := 3) (tz := 3)
      hz hx hy hxz.symm hyz.symm hxy (by rw [hNxyz]; ring)
      hdUV hprimU horbU (by rw [hU_card]; ring) (by rw [hV_card]; ring)).2 rfl
    norm_num at hlt
    have hlt1 : z ^ 2 * ((z - 1) * x ^ 3) < z ^ 2 * 1 := by
      calc z ^ 2 * ((z - 1) * x ^ 3) = z ^ 2 * (z - 1) * x ^ 3 := by ring
        _ < z ^ 2 * 1 := by linarith
    have hlt2 : (z - 1) * x ^ 3 < 1 := Nat.lt_of_mul_lt_mul_left hlt1
    have h1 : 1 ≤ (z - 1) * x ^ 3 := Nat.mul_pos (by omega) (pow_pos hx.pos 3)
    omega
  · exfalso
    have htx : tx = 3 := by omega
    have hty : ty = 3 := by omega
    have htz : tz = 1 := by omega
    subst htx; subst hty; subst htz
    exact kill_002 hx hy hz hxy hxz hyz hNxyz hdUV hprimV horbV hU_card hV_card
  · exfalso
    have htx : tx = 3 := by omega
    have hty : ty = 2 := by omega
    have htz : tz = 2 := by omega
    subst htx; subst hty; subst htz
    have h1 := (proj_cube_ineq (sx := 1) (sy := 1) (sz := 0) (tx := 2) (ty := 2) (tz := 3)
      hy hz hx hyz hxy.symm hxz.symm (by rw [hNxyz]; ring)
      hdUV hprimU horbU (by rw [hU_card]; ring) (by rw [hV_card]; ring)).1
    norm_num at h1
    have h1' : y ^ 2 * z ^ 2 * ((y - 1) * z) ≤ y ^ 2 * z ^ 2 * 1 := by
      calc y ^ 2 * z ^ 2 * ((y - 1) * z) = y ^ 2 * (y - 1) * z ^ 3 := by ring
        _ ≤ y ^ 2 * z ^ 2 * 1 := by linarith
    have hle : (y - 1) * z ≤ 1 :=
      Nat.le_of_mul_le_mul_left h1' (Nat.mul_pos (pow_pos hy.pos 2) (pow_pos hz.pos 2))
    have hge : 2 ≤ (y - 1) * z := by
      simpa using Nat.mul_le_mul (show 1 ≤ y - 1 by omega) hz2
    omega
  · exfalso
    have htx : tx = 3 := by omega
    have hty : ty = 3 := by omega
    have htz : tz = 0 := by omega
    subst htx; subst hty; subst htz
    have hlt := (proj_cube_ineq (sx := 0) (sy := 0) (sz := 3) (tx := 3) (ty := 3) (tz := 0)
      hx hy hz hxy hxz hyz hNxyz hdUV hprimU horbU hU_card hV_card).2 rfl
    norm_num at hlt
    have h1 : z ^ 6 * (x ^ 2 * (x - 1) * y ^ 3) < z ^ 6 * 1 := by linarith
    have h2 : x ^ 2 * (x - 1) * y ^ 3 < 1 := Nat.lt_of_mul_lt_mul_left h1
    have h3 : 1 ≤ x ^ 2 * (x - 1) * y ^ 3 :=
      Nat.mul_pos (Nat.mul_pos (pow_pos hx.pos 2) (by omega)) (pow_pos hy.pos 3)
    omega
  · exfalso
    have htx : tx = 3 := by omega
    have hty : ty = 2 := by omega
    have htz : tz = 1 := by omega
    subst htx; subst hty; subst htz
    exact kill_012 hx hy hz hxy hxz hyz hNxyz hdUV hprimU hprimV horbU horbV hU_card hV_card
  · exfalso
    have htx : tx = 2 := by omega
    have hty : ty = 2 := by omega
    have htz : tz = 2 := by omega
    subst htx; subst hty; subst htz
    rcases lt_or_gt_of_ne hxy with hxy' | hxy'
    · rcases lt_or_gt_of_ne hyz with hyz' | hyz'
      · exact kill_111_ordered hz hy hx hxy' hyz' (by rw [hNxyz]; ring) hdUV hprimU horbU
          (by rw [hU_card]; ring) (by rw [hV_card]; ring)
      · rcases lt_or_gt_of_ne hxz with hxz' | hxz'
        · exact kill_111_ordered hy hz hx hxz' hyz' (by rw [hNxyz]; ring) hdUV hprimU horbU
            (by rw [hU_card]; ring) (by rw [hV_card]; ring)
        · exact kill_111_ordered hy hx hz hxz' hxy' (by rw [hNxyz]; ring) hdUV hprimU horbU
            (by rw [hU_card]; ring) (by rw [hV_card]; ring)
    · rcases lt_or_gt_of_ne hxz with hxz' | hxz'
      · exact kill_111_ordered hz hx hy hxy' hxz' (by rw [hNxyz]; ring) hdUV hprimU horbU
          (by rw [hU_card]; ring) (by rw [hV_card]; ring)
      · rcases lt_or_gt_of_ne hyz with hyz' | hyz'
        · exact kill_111_ordered hx hz hy hyz' hxz' (by rw [hNxyz]; ring) hdUV hprimU horbU
            (by rw [hU_card]; ring) (by rw [hV_card]; ring)
        · exact kill_111_ordered hx hy hz hyz' hxy' hNxyz hdUV hprimU horbU hU_card hV_card
  · exfalso
    have htx : tx = 3 := by omega
    have hty : ty = 2 := by omega
    have htz : tz = 0 := by omega
    subst htx; subst hty; subst htz
    have hlt := (proj_cube_ineq (sx := 1) (sy := 0) (sz := 3) (tx := 2) (ty := 3) (tz := 0)
      hy hx hz hxy.symm hyz hxz (by rw [hNxyz]; ring)
      hdUV hprimU horbU (by rw [hU_card]; ring) (by rw [hV_card]; ring)).2 rfl
    norm_num at hlt
    have h1 : y ^ 2 * z ^ 6 * ((y - 1) * x ^ 3) < y ^ 2 * z ^ 6 * 1 := by
      calc y ^ 2 * z ^ 6 * ((y - 1) * x ^ 3) = y ^ 2 * (y - 1) * x ^ 3 * z ^ 6 := by ring
        _ < y ^ 2 * z ^ 6 * 1 := by linarith
    have h2 : (y - 1) * x ^ 3 < 1 := Nat.lt_of_mul_lt_mul_left h1
    have h3 : 1 ≤ (y - 1) * x ^ 3 := Nat.mul_pos (by omega) (pow_pos hx.pos 3)
    omega
  · exfalso
    have htx : tx = 3 := by omega
    have hty : ty = 1 := by omega
    have htz : tz = 1 := by omega
    subst htx; subst hty; subst htz
    have h1 := (proj_cube_ineq (sx := 1) (sy := 1) (sz := 3) (tx := 2) (ty := 2) (tz := 0)
      hy hz hx hyz hxy.symm hxz.symm (by rw [hNxyz]; ring)
      (isFormallyDual_symm hdUV) hprimV horbV (by rw [hV_card]; ring) (by rw [hU_card]; ring)).1
    norm_num at h1
    have h1' : y ^ 2 * z ^ 2 * x ^ 6 * ((y - 1) * z) ≤ y ^ 2 * z ^ 2 * x ^ 6 * 1 := by
      calc y ^ 2 * z ^ 2 * x ^ 6 * ((y - 1) * z) = y ^ 2 * (y - 1) * z ^ 3 * x ^ 6 := by ring
        _ ≤ y ^ 2 * z ^ 2 * x ^ 6 * 1 := by linarith
    have hle : (y - 1) * z ≤ 1 := Nat.le_of_mul_le_mul_left h1'
      (Nat.mul_pos (Nat.mul_pos (pow_pos hy.pos 2) (pow_pos hz.pos 2)) (pow_pos hx.pos 6))
    have hge : 2 ≤ (y - 1) * z := by
      simpa using Nat.mul_le_mul (show 1 ≤ y - 1 by omega) hz2
    omega
  · exact ⟨rfl, rfl, rfl⟩

/-- Complete orbit reduction and exact unit multiplicities for `N = a^3 * b^3 * c^3`. -/
theorem reduce :
    ∀ (N a b c : ℕ) [NeZero N], a.Prime → b.Prime → c.Prime → a ≠ b → a ≠ c → b ≠ c →
    N = a ^ 3 * b ^ 3 * c ^ 3 →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → IsPrimitive S → IsPrimitive T →
    (∀ X ∈ [S, T], ∀ (u : (ZMod N)ˣ) (z : ZMod N), nu X (↑u * z) = nu X z) →
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ q < r ∧ r < p ∧ q * (r - 1) < p ∧
      N = p ^ 3 * q ^ 3 * r ^ 3 ∧
      ∃ X Y : Finset (ZMod N), ((X = S ∧ Y = T) ∨ (X = T ∧ Y = S)) ∧
        X.card = p * q ^ 2 * r ^ 2 ∧ Y.card = p ^ 2 * q * r ∧ nu X 1 = 1 ∧ nu Y 1 = 1 := by
  intro N a b c _ ha hb hc hab hac hbc hN S T hd hprimS hprimT horb
  have hST : S.card * T.card = N := card_mul_card_eq hd
  obtain ⟨sa0, sb0, sc0, ta0, tb0, tc0, hA0, hB0, hC0, hS0, hT0⟩ :=
    factor_three_cubes ha hb hc hab hac hbc hN hST hd.1.card_pos hd.2.1.card_pos
  have horbS : ∀ (u : (ZMod N)ˣ) (z : ZMod N), nu S (↑u * z) = nu S z := horb S (by simp)
  have horbT : ∀ (u : (ZMod N)ˣ) (z : ZMod N), nu T (↑u * z) = nu T z := horb T (by simp)
  have hsorted : ∃ x y z sx sy sz tx ty tz : ℕ,
      x.Prime ∧ y.Prime ∧ z.Prime ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      N = x ^ 3 * y ^ 3 * z ^ 3 ∧
      sx + tx = 3 ∧ sy + ty = 3 ∧ sz + tz = 3 ∧
      sx ≤ sy ∧ sy ≤ sz ∧
      S.card = x ^ sx * y ^ sy * z ^ sz ∧ T.card = x ^ tx * y ^ ty * z ^ tz := by
    rcases le_total sa0 sb0 with h1 | h1
    · rcases le_total sb0 sc0 with h2 | h2
      · exact ⟨a, b, c, sa0, sb0, sc0, ta0, tb0, tc0, ha, hb, hc, hab, hac, hbc, hN,
          hA0, hB0, hC0, h1, h2, hS0, hT0⟩
      · rcases le_total sa0 sc0 with h3 | h3
        · exact ⟨a, c, b, sa0, sc0, sb0, ta0, tc0, tb0, ha, hc, hb, hac, hab, hbc.symm,
            by rw [hN]; ring, hA0, hC0, hB0, h3, h2, by rw [hS0]; ring, by rw [hT0]; ring⟩
        · exact ⟨c, a, b, sc0, sa0, sb0, tc0, ta0, tb0, hc, ha, hb, hac.symm, hbc.symm, hab,
            by rw [hN]; ring, hC0, hA0, hB0, h3, h1, by rw [hS0]; ring, by rw [hT0]; ring⟩
    · rcases le_total sa0 sc0 with h2 | h2
      · exact ⟨b, a, c, sb0, sa0, sc0, tb0, ta0, tc0, hb, ha, hc, hab.symm, hbc, hac,
          by rw [hN]; ring, hB0, hA0, hC0, h1, h2, by rw [hS0]; ring, by rw [hT0]; ring⟩
      · rcases le_total sb0 sc0 with h3 | h3
        · exact ⟨b, c, a, sb0, sc0, sa0, tb0, tc0, ta0, hb, hc, ha, hbc, hab.symm, hac.symm,
            by rw [hN]; ring, hB0, hC0, hA0, h3, h2, by rw [hS0]; ring, by rw [hT0]; ring⟩
        · exact ⟨c, b, a, sc0, sb0, sa0, tc0, tb0, ta0, hc, hb, ha, hbc.symm, hac.symm, hab.symm,
            by rw [hN]; ring, hC0, hB0, hA0, h3, h1, by rw [hS0]; ring, by rw [hT0]; ring⟩
  obtain ⟨x0, y0, z0, sx0, sy0, sz0, tx0, ty0, tz0,
    hx0, hy0, hz0, hxy0, hxz0, hyz0, hN0, hX0, hY0, hZ0, hle1, hle2, hS_eq0, hT_eq0⟩ := hsorted
  have hcanon : ∃ x y z sx sy sz tx ty tz : ℕ, ∃ U V : Finset (ZMod N),
      x.Prime ∧ y.Prime ∧ z.Prime ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      N = x ^ 3 * y ^ 3 * z ^ 3 ∧
      ((U = S ∧ V = T) ∨ (U = T ∧ V = S)) ∧
      IsFormallyDual U V ∧ IsPrimitive U ∧ IsPrimitive V ∧
      (∀ (u : (ZMod N)ˣ) (w : ZMod N), nu U (↑u * w) = nu U w) ∧
      (∀ (u : (ZMod N)ˣ) (w : ZMod N), nu V (↑u * w) = nu V w) ∧
      sx + tx = 3 ∧ sy + ty = 3 ∧ sz + tz = 3 ∧
      sx ≤ sy ∧ sy ≤ sz ∧ sx + sy + sz ≤ 4 ∧
      U.card = x ^ sx * y ^ sy * z ^ sz ∧ V.card = x ^ tx * y ^ ty * z ^ tz := by
    by_cases hsum : sx0 + sy0 + sz0 ≤ 4
    · exact ⟨x0, y0, z0, sx0, sy0, sz0, tx0, ty0, tz0, S, T,
        hx0, hy0, hz0, hxy0, hxz0, hyz0, hN0, Or.inl ⟨rfl, rfl⟩,
        hd, hprimS, hprimT, horbS, horbT, hX0, hY0, hZ0, hle1, hle2, hsum, hS_eq0, hT_eq0⟩
    · exact ⟨z0, y0, x0, tz0, ty0, tx0, sz0, sy0, sx0, T, S,
        hz0, hy0, hx0, hyz0.symm, hxz0.symm, hxy0.symm, by rw [hN0]; ring, Or.inr ⟨rfl, rfl⟩,
        isFormallyDual_symm hd, hprimT, hprimS, horbT, horbS,
        by omega, by omega, by omega, by omega, by omega, by omega,
        by rw [hT_eq0]; ring, by rw [hS_eq0]; ring⟩
  obtain ⟨x, y, z, sx, sy, sz, tx, ty, tz, U, V,
    hx, hy, hz, hxy, hxz, hyz, hNxyz, hUV_mem, hdUV, hprimU, hprimV, horbU, horbV,
    hX, hY, hZ, hle1, hle2, hsum4, hU_card, hV_card⟩ := hcanon
  obtain ⟨rfl, rfl, rfl⟩ := elim_other_orbits hx hy hz hxy hxz hyz hNxyz hdUV hprimU hprimV
    horbU horbV hX hY hZ hle1 hle2 hsum4 hU_card hV_card
  have htx : tx = 2 := by omega
  have hty : ty = 2 := by omega
  have htz : tz = 1 := by omega
  subst htx; subst hty; subst htz
  have hVU_mem : (V = S ∧ U = T) ∨ (V = T ∧ U = S) := by
    rcases hUV_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  rcases lt_or_gt_of_ne hxy with hxy' | hxy'
  · have hNp : N = z ^ 3 * x ^ 3 * y ^ 3 := by rw [hNxyz]; ring
    have hV' : V.card = z * x ^ 2 * y ^ 2 := by rw [hV_card]; ring
    have hU' : U.card = z ^ 2 * x * y := by rw [hU_card]; ring
    obtain ⟨h1, h2, h3, h4⟩ := solve_112 hz hx hy hxy' hxz.symm hyz.symm hNp
      hdUV hprimU hprimV horbU horbV hV' hU'
    exact ⟨z, x, y, hz, hx, hy, hxy', h1, h2, hNp, V, U, hVU_mem, hV', hU', h3, h4⟩
  · have hNp : N = z ^ 3 * y ^ 3 * x ^ 3 := by rw [hNxyz]; ring
    have hV' : V.card = z * y ^ 2 * x ^ 2 := by rw [hV_card]; ring
    have hU' : U.card = z ^ 2 * y * x := by rw [hU_card]; ring
    obtain ⟨h1, h2, h3, h4⟩ := solve_112 hz hy hx hxy' hyz.symm hxz.symm hNp
      hdUV hprimU hprimV horbU horbV hV' hU'
    exact ⟨z, y, x, hz, hy, hx, hxy', h1, h2, hNp, V, U, hVU_mem, hV', hU', h3, h4⟩

end OrbitAndUnits

end ThreeCubesUnits

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 := ThreeCubesUnits.reduce
