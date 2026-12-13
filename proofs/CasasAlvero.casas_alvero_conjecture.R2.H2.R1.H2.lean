import OMAReductions.R_CasasAlvero_casas_alvero_conjecture_R2_H2_R1
import Mathlib

/-!
For the twice-prime-power case of Graf von Bothmer, Labs, Schicho, and van de Woestijne,
choose a valuation over the integer prime ideal `(p)` as in
`CasasAlvero.casas_alvero.double_prime_power` and normalize the roots in its valuation ring.
In the residue field, Frobenius makes the Taylor expansions of the two monomials of degrees
`2 * p ^ n` and `p ^ n` sparse. The leading term of the remainder would give a Hasse derivative
with a nonzero constant value. The middle Hasse derivative then rules out two distinct roots.
-/

namespace CasasAlveroCenteredDoublePrimePower

open Polynomial CasasAlvero

private theorem residue_characteristic (L : Type*) [Field L] [CharZero L]
    (p : ℕ) (hp : p.Prime) :
    ∃ V : ValuationSubring L, CharP (IsLocalRing.ResidueField V) p := by
  let f : ℤ →+* L := Int.castRingHom L
  let e : ℤ ≃+* f.range := RingEquiv.ofBijective f.rangeRestrict
    ⟨fun a b h => Int.cast_injective (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
  let I : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hI : I.IsPrime :=
    (Ideal.span_singleton_prime (Nat.prime_iff_prime_int.mp hp).ne_zero).mpr
      (Nat.prime_iff_prime_int.mp hp)
  let J := I.map e.toRingHom
  have hJ : J.IsPrime := Ideal.map_isPrime_of_equiv e
  obtain ⟨V, _, hV⟩ := Ideal.image_subset_nonunits_valuationSubring J hJ.ne_top
  have hpV : (p : L) ∈ V.nonunits := by
    apply hV
    refine ⟨e (p : ℤ), Ideal.mem_map_of_mem e.toRingHom (Ideal.subset_span rfl), ?_⟩
    change ((p : ℤ) : L) = (p : L)
    simp
  have hm : (p : V) ∈ IsLocalRing.maximalIdeal V :=
    V.coe_mem_nonunits_iff.mp (by simpa using hpV)
  have hz : (p : IsLocalRing.ResidueField V) = 0 := by
    rw [← map_natCast (IsLocalRing.residue V)]
    exact (IsLocalRing.residue_eq_zero_iff _).mpr hm
  exact ⟨V, ringChar.of_eq
    ((hp.eq_one_or_self_of_dvd _ (ringChar.dvd hz)).resolve_left CharP.ringChar_ne_one)⟩

private theorem impossible_in_residue_field {k : Type*} [Field k]
    (p n : ℕ) (hp : p.Prime) [CharP k p] (F : k[X]) (hF : F.Monic)
    (hd : F.natDegree = 2 * p ^ n) (h0 : F.IsRoot 0) (h1 : F.IsRoot 1)
    (hca : HasCasasAlveroPropᵣ F) : False := by
  let : Fact p.Prime := ⟨hp⟩
  set q := p ^ n
  have hq : 0 < q := pow_pos hp.pos n
  let a := F.coeff q
  let S : k[X] := X ^ (2 * q) + C a * X ^ q
  let R := F - S
  have hS (r : k) :
      taylor r S = X ^ (2 * q) + C (2 * r ^ q + a) * X ^ q + C ((r ^ q) ^ 2 + a * r ^ q) := by
    have hFrob : (X + C r : k[X]) ^ q = X ^ q + C (r ^ q) := by
      exact (add_pow_char_pow X (C r) p n).trans (by rw [map_pow])
    simp only [S, map_add, taylor_mul, taylor_C, taylor_X_pow]
    rw [show 2 * q = q + q by omega, pow_add, pow_add, hFrob]
    simp only [map_mul, map_pow, map_ofNat]
    ring
  have hR : R = 0 := by
    by_contra hne
    have hRd : R.natDegree < 2 * q := by
      have hF' : IsMonicOfDegree F (2 * q) := ⟨hd, hF⟩
      have hS' : IsMonicOfDegree S (2 * q) :=
        (isMonicOfDegree_X_pow k _).add_right
          ((natDegree_C_mul_X_pow_le a q).trans_lt (by omega))
      exact hF'.natDegree_sub_lt (by omega) hS'
    have hR0 : R.coeff 0 = 0 := by
      have hF0 : F.coeff 0 = 0 := (coeff_zero_eq_eval_zero F).trans h0
      simp [R, S, hF0, coeff_X_pow, show 0 ≠ q by omega, show 0 ≠ 2 * q by omega]
    have hRq : R.coeff q = 0 := by
      simp [R, S, a, coeff_X_pow, show q ≠ 2 * q by omega]
    have hlc : R.coeff R.natDegree ≠ 0 := by
      rw [coeff_natDegree]
      exact mt leadingCoeff_eq_zero.mp hne
    have hr0 : R.natDegree ≠ 0 := fun h => hlc (h ▸ hR0)
    have hrq : R.natDegree ≠ q := fun h => hlc (h ▸ hRq)
    obtain ⟨r, _, hr⟩ := hca R.natDegree (Finset.mem_range.mpr (hd ▸ hRd))
    have hr' : (taylor r F).coeff R.natDegree = 0 := (taylor_coeff _ _ _).trans hr
    have hs' : (taylor r S).coeff R.natDegree = 0 := by
      rw [hS]
      simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_C,
        if_neg hr0, if_neg hrq, if_neg hRd.ne, mul_zero, add_zero]
    have ht : (taylor r R).coeff R.natDegree = 0 := by
      simp [R, hr', hs']
    rw [taylor_coeff, hasseDeriv_natDegree_eq_C, eval_C] at ht
    exact hlc (coeff_natDegree.trans ht)
  have heq : F = S := sub_eq_zero.mp hR
  have ha : a = -1 := by
    have hev : F.eval 1 = 0 := h1
    rw [heq] at hev
    simp [S] at hev
    linear_combination hev
  obtain ⟨r, hr, hder⟩ := hca q (Finset.mem_range.mpr (by rw [hd]; omega))
  have hr' : r ^ (2 * q) + a * r ^ q = 0 := by
    simpa [heq, S, IsRoot.def] using hr
  have hder' : 2 * r ^ q + a = 0 := by
    have ht : (taylor r F).coeff q = 0 := (taylor_coeff _ _ _).trans hder
    rw [heq, hS] at ht
    simpa only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_C, if_true,
      if_neg (show q ≠ 0 by omega), if_neg (show q ≠ 2 * q by omega), mul_one,
      add_zero, zero_add] using ht
  rw [ha, show 2 * q = q + q by omega, pow_add] at hr'
  have hf : r ^ q * (r ^ q - 1) = 0 := by linear_combination hr'
  rcases mul_eq_zero.mp hf with h | h
  · simp [h, ha] at hder'
  · rw [sub_eq_zero.mp h, ha] at hder'
    apply one_ne_zero (α := k)
    linear_combination hder'

private theorem scaled_hasseDeriv {L : Type*} [Field L] (F : L[X]) (c b : L) (i : ℕ) :
    hasseDeriv i (C b * F.comp (C c * X)) =
      C (b * c ^ i) * (hasseDeriv i F).comp (C c * X) := by
  ext j
  simp only [hasseDeriv_coeff, coeff_C_mul, comp_C_mul_X_coeff, pow_add]
  ring

private theorem eq_X_pow_of_root_zero {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    (F : L[X]) (hF : F.Monic) (h0 : F.IsRoot 0) (hca : HasCasasAlveroPropᵣ F)
    (p n : ℕ) (hp : p.Prime) (hd : F.natDegree = 2 * p ^ n) :
    F = X ^ F.natDegree := by
  classical
  by_contra hne
  have hs := IsAlgClosed.splits F
  have hex : ∃ r ∈ F.roots, r ≠ 0 := by
    by_contra h
    push Not at h
    have hrep : F.roots = Multiset.replicate F.roots.card (0 : L) :=
      Multiset.eq_replicate_card.mpr h
    apply hne
    calc
      F = (F.roots.map (fun x => X - C x)).prod := hs.eq_prod_roots_of_monic hF
      _ = X ^ F.natDegree := by
        rw [hrep, Multiset.map_replicate, Multiset.prod_replicate, hs.natDegree_eq_card_roots]
        simp
  obtain ⟨V, hchar⟩ := residue_characteristic L p hp
  let : CharP (IsLocalRing.ResidueField V) p := hchar
  obtain ⟨r, hr, hr0⟩ := hex
  obtain ⟨c, hc, hmax⟩ := F.roots.toFinset.exists_max_image V.valuation
    ⟨r, Multiset.mem_toFinset.mpr hr⟩
  have hc0 : c ≠ 0 := by
    intro hz
    obtain ⟨a, ha⟩ := (V.valuation_le_iff r c).mp (hmax r (Multiset.mem_toFinset.mpr hr))
    exact hr0 (by simpa [hz] using ha.symm)
  have hc_root : F.IsRoot c := (mem_roots hF.ne_zero).mp (Multiset.mem_toFinset.mp hc)
  let b := (c ^ F.natDegree)⁻¹
  let G := C b * F.comp (C c * X)
  have hb : b ≠ 0 := inv_ne_zero (pow_ne_zero _ hc0)
  have hlin : (C c * X : L[X]).natDegree = 1 := natDegree_C_mul_X c hc0
  have hGd : G.natDegree = F.natDegree := by
    dsimp only [G]
    rw [natDegree_C_mul hb, natDegree_comp, hlin, mul_one]
  have hG : G.Monic := by
    dsimp only [G]
    rw [Monic.def, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_comp (by rw [hlin]; decide),
      hF.leadingCoeff, one_mul, leadingCoeff_C_mul_X]
    exact inv_mul_cancel₀ (pow_ne_zero _ hc0)
  have hGEval (x : L) : G.eval x = b * F.eval (c * x) := by
    simp [G, eval_comp]
  have hroot_mem (x : L) (hx : G.IsRoot x) : x ∈ V := by
    have hxF : F.IsRoot (c * x) := by
      rw [IsRoot.def, hGEval] at hx
      exact (mul_eq_zero.mp hx).resolve_left hb
    have hmem := (mem_roots hF.ne_zero).mpr hxF
    obtain ⟨a, ha⟩ := (V.valuation_le_iff (c * x) c).mp
      (hmax _ (Multiset.mem_toFinset.mpr hmem))
    have hax : (a : L) = x := mul_right_cancel₀ hc0 (ha.trans (mul_comm c x))
    exact hax ▸ a.property
  have hG_lifts : G ∈ lifts V.subtype :=
    (IsAlgClosed.splits G).mem_lift_of_roots_mem_range hG V.subtype fun x hx =>
      ⟨⟨x, hroot_mem x ((mem_roots hG.ne_zero).mp hx)⟩, rfl⟩
  obtain ⟨A, hAmap, hAd, hA⟩ := lifts_and_natDegree_eq_and_monic hG_lifts hG
  let ρ := IsLocalRing.residue V
  let B := A.map ρ
  have hBd : B.natDegree = F.natDegree := by
    change (A.map ρ).natDegree = F.natDegree
    rw [hA.natDegree_map, hAd, hGd]
  have hreduce (P : V[X]) (x : V) (hx : (P.map V.subtype).IsRoot (x : L)) :
      (P.map ρ).IsRoot (ρ x) := by
    change (P.map V.subtype).eval (V.subtype x) = 0 at hx
    rw [eval_map_apply] at hx
    rw [IsRoot.def, eval_map_apply]
    rw [show P.eval x = 0 from V.subtype_injective (hx.trans (map_zero _).symm), map_zero]
  have hB0 : B.IsRoot 0 := by
    rw [← map_zero ρ]
    apply hreduce A 0
    rw [hAmap]
    change G.eval (0 : L) = 0
    rw [hGEval, mul_zero, IsRoot.def.mp h0, mul_zero]
  have hB1 : B.IsRoot 1 := by
    rw [← map_one ρ]
    apply hreduce A 1
    rw [hAmap]
    change G.eval (1 : L) = 0
    rw [hGEval, mul_one, IsRoot.def.mp hc_root, mul_zero]
  refine impossible_in_residue_field p n hp B (hA.map ρ) (hBd.trans hd) hB0 hB1 ?_
  intro i hi
  rw [hBd] at hi
  obtain ⟨r, hr, hi_r⟩ := hca i hi
  have hcr : c * (r / c) = r := mul_div_cancel₀ _ hc0
  have hGr : G.IsRoot (r / c) := by
    rw [IsRoot.def, hGEval, hcr, IsRoot.def.mp hr, mul_zero]
  let x : V := ⟨r / c, hroot_mem _ hGr⟩
  refine ⟨ρ x, hreduce A x (hAmap.symm ▸ hGr), ?_⟩
  rw [hasseDeriv_map]
  apply hreduce (hasseDeriv i A) x
  rw [← hasseDeriv_map, hAmap]
  dsimp only [G]
  rw [scaled_hasseDeriv, IsRoot.def]
  simp only [eval_mul, eval_C, eval_comp, eval_X, x, hcr, IsRoot.def.mp hi_r, mul_zero]

end CasasAlveroCenteredDoublePrimePower

open Polynomial CasasAlvero in
theorem OMA.solution : OMA.R_CasasAlvero_casas_alvero_conjecture_R2_H2_R1.H2 := by
  intro K _ _ Q hQ _ hdv hpp _ h0 hca
  obtain ⟨p, n, hp, _, hpow⟩ := hpp
  have hd : Q.natDegree = 2 * p ^ n := by omega
  let f := algebraMap K (AlgebraicClosure K)
  apply map_injective f f.injective
  simp only [Polynomial.map_pow, map_X]
  have hm := hQ.map f
  have hca' : HasCasasAlveroPropᵣ (Q.map f) :=
    hasCasasAlveroProp_iffᵣ.mp (HasCasasAlveroProp.map_iff.mpr hca)
  have hz : (Q.map f).IsRoot 0 := by
    rw [IsRoot.def, ← coeff_zero_eq_eval_zero, coeff_map, h0, map_zero]
  have hdeg : (Q.map f).natDegree = Q.natDegree := Polynomial.natDegree_map f
  simpa only [hdeg] using
    CasasAlveroCenteredDoublePrimePower.eq_X_pow_of_root_zero (Q.map f) hm hz hca'
      p n (Nat.prime_iff.mpr hp) (hdeg.trans hd)
