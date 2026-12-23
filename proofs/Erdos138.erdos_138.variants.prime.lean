import FormalConjectures.ErdosProblems.«138»
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace OMA.E138
open Module IntermediateField

lemma guarantee_nonempty (r k : ℕ) : (Erdos138.monoAP_guarantee_set r k).Nonempty := by
  classical
  obtain ⟨ι, fi, hj⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin r)
  let _ := fi
  let N := 1 + Fintype.card ι * k
  refine ⟨N, fun coloring => ?_⟩
  let point (w : ι → Fin k) : Finset.Icc 1 N :=
    ⟨1 + ∑ i, (w i).val, Finset.mem_Icc.mpr ⟨by omega, by
      have bound : (∑ i, (w i).val) ≤ ∑ _i : ι, k := Finset.sum_le_sum fun i _ => (w i).isLt.le
      exact Nat.add_le_add_left (by simpa [nsmul_eq_mul] using bound) 1⟩⟩
  obtain ⟨line, color, mono⟩ := hj (fun w => coloring (point w))
  let fixed (i : ι) : ℕ := ((line.idxFun i).map Fin.val).getD 0
  let wt (i : ι) : ℕ := if line.idxFun i = none then 1 else 0
  let a := 1 + ∑ i, fixed i
  let d := ∑ i, wt i
  have hd : 0 < d := let ⟨i, hi⟩ := line.proper; Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨i, Finset.mem_univ i, by simp [wt, hi]⟩
  have hval (j : Fin k) : (point (line j)).val = a + j.val * d := by
    have hdig (i : ι) : (line j i).val = fixed i + j.val * wt i := by
      cases h : line.idxFun i <;> simp [Combinatorics.Line.coe_apply, fixed, wt, h]
    change 1 + ∑ i, (line j i).val = (1 + ∑ i, fixed i) + j.val * ∑ i, wt i
    simp only [hdig, Finset.sum_add_distrib, Finset.mul_sum, Nat.add_assoc]
  let f : Fin k → ↥(Finset.Icc 1 N) := fun j => point (line j)
  have hf : Function.Injective f := fun i j hij => by
    have heq := congrArg Subtype.val hij
    rw [hval i, hval j] at heq
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel heq))
  refine ⟨color, Set.range f, ⟨a, d, ?_, ?_⟩, by rintro _ ⟨j, rfl⟩; exact mono j⟩
  · rw [ENat.card_image_of_injective _ _ Subtype.val_injective, ← ENat.card_congr (Equiv.ofInjective f hf),
      ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  · ext x; constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i.val, by exact_mod_cast i.isLt, by simpa [nsmul_eq_mul] using (hval i).symm⟩
    · rintro ⟨n, hn, rfl⟩; exact ⟨f ⟨n, by exact_mod_cast hn⟩, ⟨⟨n, by exact_mod_cast hn⟩, rfl⟩, by simpa [nsmul_eq_mul] using hval ⟨n, by exact_mod_cast hn⟩⟩

noncomputable def shiftedBasis {p : ℕ} (hp : p.Prime) [Fact (Nat.Prime 2)]
    {δ γ : GaloisField 2 p} (hδ : δ ≠ 0) (hγ0 : γ ≠ 0) (hγ1 : γ ≠ 1) :
    Basis (Fin p) (ZMod 2) (GaloisField 2 p) := by
  classical
  let K := GaloisField 2 p
  have hfinK : finrank (ZMod 2) K = p := GaloisField.finrank 2 hp.ne_zero
  have hint : IsIntegral (ZMod 2) γ := Algebra.IsIntegral.isIntegral γ
  let F : IntermediateField (ZMod 2) K := (ZMod 2)⟮γ⟯
  have hdvd : finrank (ZMod 2) F ∣ p := ⟨finrank F K, (finrank_mul_finrank (ZMod 2) F K ▸ hfinK).symm⟩
  have hfinF_ne_one : finrank (ZMod 2) F ≠ 1 := fun h1 => by
    let _ : Fintype F := Fintype.ofFinite F
    have hcardF : Fintype.card F = 2 := by rw [card_eq_pow_finrank (K := ZMod 2) (V := F), h1, pow_one, ZMod.card]
    let gF : F := ⟨γ, mem_adjoin_simple_self (ZMod 2) γ⟩
    have h3 : ({0, 1, gF} : Finset F).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · exact Finset.notMem_singleton.mpr fun h => hγ1 (congrArg Subtype.val h.symm)
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨zero_ne_one, fun h => hγ0 (congrArg Subtype.val h.symm)⟩
    have hle := Finset.card_le_card (Finset.subset_univ ({0, 1, gF} : Finset F))
    rw [h3, Finset.card_univ, hcardF] at hle; omega
  have hfinF : finrank (ZMod 2) F = p := (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left hfinF_ne_one
  let pb := adjoin.powerBasis hint
  have hpb_dim : pb.dim = p := (adjoin.finrank hint).symm.trans hfinF
  let e : Fin p ≃ Fin pb.dim := (finCongr hpb_dim).symm
  have hli_pow : LinearIndependent (ZMod 2) (fun i : Fin p => γ ^ (i : ℕ)) := by
    have hcomp := (pb.basis.linearIndependent.map' F.val.toLinearMap (LinearMap.ker_eq_bot.mpr Subtype.val_injective)).comp e e.injective
    have hfun : ((⇑F.val.toLinearMap ∘ ⇑pb.basis) ∘ ⇑e) = (fun i : Fin p => γ ^ (i : ℕ)) := by
      funext i; change (pb.basis (e i) : K) = γ ^ (i : ℕ); rw [pb.basis_eq_pow]; simp [e, pb, AdjoinSimple.gen]
    rwa [hfun] at hcomp
  let _ : Nonempty (Fin p) := ⟨⟨0, hp.pos⟩⟩
  exact basisOfLinearIndependentOfCardEqFinrank
    (hli_pow.map' (LinearMap.mulLeft (ZMod 2) δ) (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ hδ)))
    (by rw [Fintype.card_fin, hfinK])

lemma exists_periodic_func (p : ℕ) (hp : p.Prime) :
    ∃ f : ℤ → ZMod 2,
      (∀ z : ℤ, -((p / 2 : ℕ) : ℤ) ≤ z → z < ((p - p / 2 : ℕ) : ℤ) → f z = 1) ∧
      (∀ z q : ℤ, f (z + q * ((2 ^ p - 1 : ℕ) : ℤ)) = f z) ∧
      (∀ (b : ℤ) (d : ℕ), ¬ ((2 ^ p - 1) ∣ d) → ¬ (∀ i : Fin p, f (b + (i : ℕ) * (d : ℤ)) = 0)) ∧
      (∀ (b : ℤ) (d : ℕ), ¬ ((2 ^ p - 1) ∣ d) → ¬ (∀ j ≤ p, f (b + (j : ℤ) * (d : ℤ)) = 1)) := by
  classical
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp2 : 2 ≤ p := hp.two_le
  set M : ℕ := 2 ^ p - 1
  have hpM : p + 1 ≤ M := by
    clear * - hp2
    induction p, hp2 using Nat.le_induction with
    | base => decide
    | succ m _ ih =>
      have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      omega
  set aL : ℕ := p / 2
  set aR : ℕ := p - aL
  let K := GaloisField 2 p
  let _ : Fintype K := Fintype.ofFinite K
  have hcardU : Nat.card Kˣ = M := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, card_eq_pow_finrank (K := ZMod 2) (V := K),
      GaloisField.finrank 2 hp.ne_zero, ZMod.card]
  obtain ⟨α, hα_ord0⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  have hα_ord : orderOf α = M := hα_ord0.trans hcardU
  have hα1 : (α : K) ≠ 1 := fun h1 => by have hu : α = 1 := Units.ext h1; rw [hu, orderOf_one] at hα_ord; omega
  let δ₀ : K := ((α ^ (-(aL : ℤ)) : Kˣ) : K)
  let B₀ := shiftedBasis hp (Units.ne_zero (α ^ (-(aL : ℤ)))) α.ne_zero hα1
  let L : K →ₗ[ZMod 2] ZMod 2 := B₀.constr (ZMod 2) (fun _ : Fin p => (1 : ZMod 2))
  let f : ℤ → ZMod 2 := fun z => L (((α ^ z : Kˣ) : K))
  have hf_win : ∀ z : ℤ, -(aL : ℤ) ≤ z → z < (aR : ℤ) → f z = 1 := fun z hz1 hz2 => by
    let k : ℕ := (z + (aL : ℤ)).toNat
    have hk_eq : (k : ℤ) = z + (aL : ℤ) := Int.toNat_of_nonneg (by omega)
    have hpow : ((α ^ z : Kˣ) : K) = δ₀ * (α : K) ^ k := by
      rw [show z = -(aL : ℤ) + (k : ℕ) by omega, zpow_add, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val]
    have hBi : B₀ ⟨k, by omega⟩ = δ₀ * (α : K) ^ k := by simp [B₀, shiftedBasis, δ₀]
    dsimp [f]; rw [hpow, ← hBi]; exact B₀.constr_basis (ZMod 2) (fun _ => (1 : ZMod 2)) ⟨k, by omega⟩
  have hL_one : L 1 = 1 := by simpa [f] using hf_win 0 (by omega) (by omega)
  have hvan_bot : ∀ {δ γ : K}, δ ≠ 0 → γ ≠ 0 → γ ≠ 1 → (∀ i : Fin p, L (δ * γ ^ (i : ℕ)) = 0) → False :=
    fun hδ hγ0 hγ1 hvan => by
      have hL0 : L = 0 := (shiftedBasis hp hδ hγ0 hγ1).ext fun i => by simp [shiftedBasis, hvan i]
      have h10 : L 1 = 0 := by rw [hL0]; rfl
      rw [hL_one] at h10; exact one_ne_zero h10
  have hpow : ∀ (b : ℤ) (d j : ℕ), (((α ^ (b + (j : ℤ) * (d : ℤ)) : Kˣ) : K)) =
      (((α ^ b : Kˣ) : K)) * ((α ^ d : Kˣ) : K) ^ j := fun b d j => by
    rw [show (j : ℤ) * (d : ℤ) = ((j * d : ℕ) : ℤ) by push_cast; rfl, zpow_add, zpow_natCast, Units.val_mul]
    congr 1; simp [← pow_mul, mul_comm]
  refine ⟨f, hf_win, fun z q => ?_, fun b d hndvd hvan0 => ?_, fun b d hndvd hall1 => ?_⟩
  · dsimp [f]; rw [← hα_ord, zpow_add, mul_comm q, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one]
  · have hγ1 : ((α ^ d : Kˣ) : K) ≠ 1 := fun h => hndvd (hα_ord ▸ orderOf_dvd_iff_pow_eq_one.mpr (Units.ext h))
    exact hvan_bot (Units.ne_zero (α ^ b)) (Units.ne_zero (α ^ d)) hγ1 fun i => by rw [← hpow b d i]; exact hvan0 i
  · have hγ1 : ((α ^ d : Kˣ) : K) ≠ 1 := fun h => hndvd (hα_ord ▸ orderOf_dvd_iff_pow_eq_one.mpr (Units.ext h))
    refine hvan_bot (mul_ne_zero (Units.ne_zero (α ^ b)) (sub_ne_zero.mpr hγ1)) (Units.ne_zero (α ^ d)) hγ1 fun i => ?_
    have hdiff : (((α ^ b : Kˣ) : K)) * (((α ^ d : Kˣ) : K) - 1) * ((α ^ d : Kˣ) : K) ^ (i : ℕ) =
        (((α ^ (b + (((i : ℕ) + 1 : ℕ) : ℤ) * (d : ℤ)) : Kˣ) : K)) - (((α ^ (b + (i : ℕ) * (d : ℤ)) : Kˣ) : K)) := by
      rw [hpow b d i, hpow b d ((i : ℕ) + 1), pow_succ]; ring
    rw [hdiff, map_sub]
    have hv2 : f (b + (((i : ℕ) + 1 : ℕ) : ℤ) * (d : ℤ)) = 1 := hall1 ((i : ℕ) + 1) (by omega)
    have hv1 : f (b + (i : ℕ) * (d : ℤ)) = 1 := hall1 (i : ℕ) (by omega)
    dsimp [f] at hv1 hv2; rw [Nat.cast_add, Nat.cast_one, hv2, hv1, sub_self]

lemma berlekamp_no_mono_ap (p : ℕ) (hp : p.Prime) :
    ∃ col : ℕ → Fin 2,
      ∀ (c : Fin 2) (a₀ d : ℕ), 1 ≤ d → 1 ≤ a₀ → a₀ + p * d ≤ p * 2 ^ p →
        ¬ (∀ j ≤ p, col (a₀ + j * d) = c) := by
  classical
  obtain ⟨f, hf_win, hf_per, hf_no0, hf_no1⟩ := exists_periodic_func p hp
  have hp2 : 2 ≤ p := hp.two_le
  set M : ℕ := 2 ^ p - 1
  set aL : ℕ := p / 2
  set aR : ℕ := p - aL
  have hpM : p + 1 ≤ M := by
    clear * - hp2
    induction p, hp2 using Nat.le_induction with
    | base => decide
    | succ m _ ih =>
      have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      omega
  have htotal : aL + p * M + aR = p * 2 ^ p := by
    have : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    have : aL + aR = p := by omega
    calc aL + p * M + aR = p * M + (aL + aR) := by ring
      _ = p * (M + 1) := by rw [this]; ring
      _ = p * 2 ^ p := by rw [show M + 1 = 2 ^ p by omega]
  have hpM_gt_p : p < p * M := by
    calc p = p * 1 := (mul_one p).symm
      _ < p * M := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  let zOf : ℕ → ℤ := fun m => (m : ℤ) - 1 - (aL : ℤ)
  let col : ℕ → Fin 2 := fun m => if aL + 1 ≤ m ∧ m ≤ aL + p * M then if f (zOf m) = 0 then 0 else 1 else 0
  have hcol1 : ∀ m, aL + 1 ≤ m → m ≤ aL + p * M → f (zOf m) = 1 → col m = 1 := fun m h1 h2 hf1 => by
    dsimp [col]; rw [if_pos ⟨h1, h2⟩, if_neg (by rw [hf1]; decide)]
  have hf0 : ∀ m, aL + 1 ≤ m → m ≤ aL + p * M → col m = 0 → f (zOf m) = 0 := fun m h1 h2 hc0 => by
    dsimp [col] at hc0; rw [if_pos ⟨h1, h2⟩] at hc0
    by_contra hne; rw [if_neg hne] at hc0; exact (by decide : (1 : Fin 2) ≠ 0) hc0
  refine ⟨col, fun c a₀ d hd1 ha₀1 hlast hmono => ?_⟩
  rw [← htotal] at hlast
  rcases (show c = 0 ∨ c = 1 by fin_cases c <;> simp) with rfl | rfl
  · have hbarL : ∀ m, aL + 1 ≤ m → m ≤ p → col m = 1 := fun m h1 h2 =>
      hcol1 m h1 (by omega) (hf_win (zOf m) (by dsimp [zOf]; omega) (by dsimp [zOf]; omega))
    have hbarR : ∀ m, p * M + 1 ≤ m → m ≤ aL + p * M → col m = 1 := fun m h1 h2 => by
      refine hcol1 m (by omega) h2 ?_
      rw [show zOf m = (zOf m - (p : ℤ) * (M : ℤ)) + (p : ℤ) * (M : ℤ) by ring, hf_per]
      exact hf_win _ (by dsimp [zOf]; omega) (by dsimp [zOf]; omega)
    by_cases hdvd : M ∣ d
    · rcases hdvd with ⟨q, rfl⟩
      have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun h => by simp [h] at hd1
      have hq_le1 : q ≤ 1 := by_contra fun hq2 => by
        have := Nat.mul_le_mul_left p (Nat.mul_le_mul_left M (by omega : 2 ≤ q))
        have : p * (M * 2) = p * M + p * M := by ring
        omega
      have hq : q = 1 := by omega
      subst hq; rw [mul_one] at hlast
      have := Nat.mul_le_mul_right M hp2
      have hf1 : f (zOf (a₀ + M)) = 1 := by
        rw [show zOf (a₀ + M) = zOf a₀ + 1 * (M : ℤ) by dsimp [zOf]; omega, hf_per]
        exact hf_win (zOf a₀) (by dsimp [zOf]; omega) (by dsimp [zOf]; omega)
      have h1 := hcol1 (a₀ + M) (by omega) (by omega) hf1
      rw [show col (a₀ + M) = 0 by simpa using hmono 1 (by omega)] at h1
      exact Fin.zero_ne_one h1
    · have hm1_ge : aL + 1 ≤ a₀ + d := by_contra fun hlt => by
        let q := (aL - a₀) / d; let r := (aL - a₀) % d
        have hdiv : d * q + r = aL - a₀ := Nat.div_add_mod (aL - a₀) d
        have hr_lt : r < d := Nat.mod_lt (aL - a₀) (by omega : 0 < d)
        have hq_le : q ≤ aL - a₀ := Nat.div_le_self (aL - a₀) d
        have hkd : (q + 1) * d = d * q + d := by ring
        have hc1 := hbarL (a₀ + (q + 1) * d) (by omega) (by omega)
        rw [hmono (q + 1) (by omega)] at hc1; exact Fin.zero_ne_one hc1
      have hmp1_le : a₀ + (p - 1) * d ≤ aL + p * M := by_contra fun hgt => by
        have hmp : a₀ + p * d = a₀ + (p - 1) * d + d := by
          calc a₀ + p * d = a₀ + ((p - 1) + 1) * d := by rw [show (p - 1) + 1 = p by omega]
            _ = a₀ + (p - 1) * d + d := by ring
        have := Nat.le_mul_of_pos_right p (by omega : 0 < d)
        have : a₀ ≤ p * M := by omega
        let s := (aL + p * M - a₀) / d; let r := (aL + p * M - a₀) % d
        have hdiv : d * s + r = aL + p * M - a₀ := Nat.div_add_mod (aL + p * M - a₀) d
        have hr_lt : r < d := Nat.mod_lt (aL + p * M - a₀) (by omega : 0 < d)
        have hs_lt : s < p - 1 := by_contra fun h => by
          have := Nat.mul_le_mul_right d (by omega : p - 1 ≤ s); rw [mul_comm s d] at this; omega
        have hsd : s * d = d * s := mul_comm s d
        have hms : a₀ + s * d = aL + p * M - r := by omega
        have hc1 := hbarR (a₀ + s * d) (by omega) (by omega)
        rw [hmono s (by omega)] at hc1; exact Fin.zero_ne_one hc1
      have hor : aL + 1 ≤ a₀ ∨ a₀ + p * d ≤ aL + p * M := by_contra fun h => by
        push Not at h
        have hdM : M < d := by_contra fun hle => by have := Nat.mul_le_mul_left p (by omega : d ≤ M); omega
        have := Nat.mul_le_mul_left p (by omega : M + 1 ≤ d)
        have : p * (M + 1) = p * M + p := by ring
        omega
      rcases hor with ha₀_mid | hmp_mid
      · refine hf_no0 (zOf a₀) d hdvd fun i => ?_
        have := Nat.mul_le_mul_right d (by omega : (i : ℕ) ≤ p - 1)
        have hfz := hf0 (a₀ + (i : ℕ) * d) (by omega) (by omega) (hmono i (by omega))
        rwa [show zOf (a₀ + (i : ℕ) * d) = zOf a₀ + (i : ℕ) * (d : ℤ) by dsimp [zOf]; ring] at hfz
      · refine hf_no0 (zOf (a₀ + d)) d hdvd fun i => ?_
        have hidx : a₀ + d + (i : ℕ) * d = a₀ + ((i : ℕ) + 1) * d := by ring
        have : d ≤ ((i : ℕ) + 1) * d := by simpa using Nat.mul_le_mul_right d (by omega : 1 ≤ (i : ℕ) + 1)
        have := Nat.mul_le_mul_right d (by omega : (i : ℕ) + 1 ≤ p)
        have hfz := hf0 (a₀ + ((i : ℕ) + 1) * d) (by omega) (by omega) (hmono ((i : ℕ) + 1) (by omega))
        rwa [show zOf (a₀ + ((i : ℕ) + 1) * d) = zOf (a₀ + d) + (i : ℕ) * (d : ℤ) by rw [← hidx]; dsimp [zOf]; ring] at hfz
  · have hall : ∀ j ≤ p, aL + 1 ≤ a₀ + j * d ∧ a₀ + j * d ≤ aL + p * M ∧ f (zOf (a₀ + j * d)) = 1 := fun j hj => by
      have hc1 := hmono j hj; dsimp [col] at hc1
      split_ifs at hc1 with hmid hL0
      · exact absurd hc1 (by decide)
      · rcases (by generalize f (zOf (a₀ + j * d)) = x; revert x; decide : f (zOf (a₀ + j * d)) = 0 ∨ f (zOf (a₀ + j * d)) = 1) with hz0 | hz1
        · exact absurd hz0 hL0
        · exact ⟨hmid.1, hmid.2, hz1⟩
      · exact absurd hc1 (by decide)
    have h0 := (hall 0 (by omega)).1
    have hp_hi := (hall p le_rfl).2.1
    have hd_lt_M : d < M := by_contra fun hge => by have := Nat.mul_le_mul_left p (by omega : M ≤ d); omega
    refine hf_no1 (zOf a₀) d (Nat.not_dvd_of_pos_of_lt (by omega) hd_lt_M) fun j hj => ?_
    have hfz := (hall j hj).2.2
    rwa [show zOf (a₀ + j * d) = zOf a₀ + (j : ℤ) * (d : ℤ) by dsimp [zOf]; ring] at hfz

end OMA.E138

theorem OMA.solution : type_of% @Erdos138.erdos_138.variants.prime := by
  classical
  intro p hp
  obtain ⟨col, hcol⟩ := OMA.E138.berlekamp_no_mono_ap p hp
  refine le_csInf (OMA.E138.guarantee_nonempty 2 (p + 1)) fun N hN => by_contra fun hlt => ?_
  obtain ⟨c, ap, hap_len, hap_mono⟩ := hN (fun x : Finset.Icc 1 N => col x.1)
  have hS_ap : (Subtype.val '' ap).IsAPOfLength ((p + 1 : ℕ) : ℕ∞) := hap_len
  rcases hap_len with ⟨a₀, d, -, hset⟩
  have hS_sub : ∀ x ∈ Subtype.val '' ap, 1 ≤ x ∧ x ≤ N ∧ col x = c := by
    rintro x ⟨m, hm, rfl⟩; have := Finset.mem_Icc.mp m.2; exact ⟨this.1, this.2, hap_mono m hm⟩
  have hmem : ∀ j ≤ p, a₀ + j * d ∈ Subtype.val '' ap := fun j hj => by
    rw [hset]; exact ⟨j, by exact_mod_cast Nat.lt_succ_of_le hj, by simp⟩
  have hd_pos : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with rfl | hpos
    · have hS_eq : Subtype.val '' ap = {a₀} := by
        ext x; constructor
        · intro hx; rw [hset] at hx; rcases hx with ⟨_, _, rfl⟩; simp
        · intro hx; rw [Set.mem_singleton_iff.mp hx]; simpa using hmem 0 (by omega)
      have heq : ((p + 1 : ℕ) : ℕ∞) = 1 := hS_ap.congr ⟨a₀, 0, Set.IsAPOfLengthWith.one.mpr hS_eq⟩
      have : p + 1 = 1 := by exact_mod_cast heq
      have := hp.two_le; omega
    · exact hpos
  exact hcol c a₀ d hd_pos (by simpa using (hS_sub _ (hmem 0 (by omega))).1)
    ((hS_sub _ (hmem p le_rfl)).2.1.trans (by omega)) fun j hj => (hS_sub _ (hmem j hj)).2.2
