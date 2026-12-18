import OMAStatements.S_mo_234395
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.FieldTheory.Finite.Basic

-- Problem: Unboundedness of ramification filtration length at fixed prime degree (MathOverflow 234395)
-- Credit: @yhay81

namespace OMA.P234395

open OMA.S_mo_234395 Polynomial

private abbrev K (p : ℕ) := LaurentSeries (ZMod p)

private lemma natCast_eq_single (p : ℕ) :
    ∀ n : ℕ, (n : K p) = HahnSeries.single (0 : ℤ) (n : ZMod p)
  | 0 => by simp
  | n + 1 => by
    rw [Nat.cast_add, Nat.cast_one, natCast_eq_single p n, Nat.cast_add, Nat.cast_one,
      HahnSeries.single_add]
    rfl

private lemma charP_K (p : ℕ) [Fact p.Prime] : CharP (K p) p := by
  refine ⟨fun n => ?_⟩
  constructor
  · intro h
    rw [natCast_eq_single p n] at h
    have h0 : (HahnSeries.single (0 : ℤ) (n : ZMod p)).coeff 0 = 0 := by rw [h]; rfl
    simp only [HahnSeries.coeff_single_same] at h0
    exact (ZMod.natCast_eq_zero_iff n p).mp h0
  · intro hdvd
    rw [natCast_eq_single p n, (ZMod.natCast_eq_zero_iff n p).mpr hdvd]
    simp

private noncomputable def tPow (p : ℕ) (e : ℤ) : K p :=
  HahnSeries.single e (1 : ZMod p)

private lemma tPow_ne_zero (p : ℕ) [Fact p.Prime] (e : ℤ) : tPow p e ≠ 0 := by
  intro h
  have := congrArg (fun s : K p => s.coeff e) h
  simp [tPow] at this

private lemma tPow_order (p : ℕ) [Fact p.Prime] (e : ℤ) : (tPow p e).order = e := by
  have h1 : (1 : ZMod p) ≠ 0 := one_ne_zero
  simp [tPow, HahnSeries.order_single h1]

private noncomputable def asPoly (p : ℕ) (m : ℕ) : Polynomial (K p) :=
  X ^ p - X - C (tPow p (-(m : ℤ)))

private lemma asPoly_monic (p : ℕ) [Fact p.Prime] (m : ℕ) : (asPoly p m).Monic := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hdeg : (X + C (tPow p (-(m : ℤ))) : Polynomial (K p)).degree < (X ^ p : Polynomial (K p)).degree := by
    rw [degree_X_pow]
    calc (X + C (tPow p (-(m : ℤ))) : Polynomial (K p)).degree
        ≤ max (X : Polynomial (K p)).degree (C (tPow p (-(m : ℤ)))).degree := degree_add_le _ _
      _ ≤ max 1 0 := max_le_max (by simp) degree_C_le
      _ = 1 := by simp
      _ < (p : WithBot ℕ) := by exact_mod_cast hp
  have heq : asPoly p m = X ^ p - (X + C (tPow p (-(m : ℤ)))) := by
    simp [asPoly, sub_sub]
  rw [heq]
  exact (monic_X_pow p).sub_of_left hdeg

private lemma asPoly_natDegree (p : ℕ) [Fact p.Prime] (m : ℕ) : (asPoly p m).natDegree = p := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hdeg : (X + C (tPow p (-(m : ℤ))) : Polynomial (K p)).natDegree < p := by
    have hle : (X + C (tPow p (-(m : ℤ))) : Polynomial (K p)).natDegree ≤
        max (X : Polynomial (K p)).natDegree (C (tPow p (-(m : ℤ)))).natDegree :=
      natDegree_add_le _ _
    simp only [natDegree_X, natDegree_C] at hle
    omega
  have heq : asPoly p m = X ^ p - (X + C (tPow p (-(m : ℤ)))) := by
    simp [asPoly, sub_sub]
  rw [heq, natDegree_sub_eq_left_of_natDegree_lt]
  · simp
  · simpa using hdeg

private lemma order_sub_of_lt {p : ℕ} [Fact p.Prime] {a b : K p}
    (ha : a ≠ 0) (hb : b ≠ 0) (hlt : a.order < b.order) :
    (a - b).order = a.order := by
  have hne : a - b ≠ 0 := by
    intro h0
    have heq : a = b := sub_eq_zero.mp h0
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  have hle : (a.order : WithTop ℤ) ≤ (a - b).orderTop := by
    have h1 := HahnSeries.min_orderTop_le_orderTop_add (x := a) (y := -b)
    rw [← sub_eq_add_neg, HahnSeries.orderTop_neg,
      ← HahnSeries.order_eq_orderTop_of_ne_zero ha,
      ← HahnSeries.order_eq_orderTop_of_ne_zero hb] at h1
    rw [min_eq_left (WithTop.coe_le_coe.mpr (le_of_lt hlt))] at h1
    exact h1
  have hge : (a - b).orderTop ≤ (a.order : WithTop ℤ) := by
    apply HahnSeries.orderTop_le_of_coeff_ne_zero
    have hbc : b.coeff a.order = 0 := HahnSeries.coeff_eq_zero_of_lt_order hlt
    have hac : a.coeff a.order ≠ 0 := by
      have := HahnSeries.leadingCoeff_ne_zero.mpr ha
      rwa [HahnSeries.leadingCoeff_eq] at this
    simp [hbc, hac]
  have heq : (a - b).orderTop = (a.order : WithTop ℤ) := le_antisymm hge hle
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hne] at heq
  exact WithTop.coe_inj.mp heq

private lemma order_pow_eq {p : ℕ} [Fact p.Prime] {z : K p} (hz : z ≠ 0) :
    ∀ n : ℕ, (z ^ n).order = (n : ℤ) * z.order
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, HahnSeries.order_mul (pow_ne_zero n hz) hz, order_pow_eq hz n, Nat.cast_add,
      Nat.cast_one]
    ring

private lemma asPoly_no_root (p : ℕ) [Fact p.Prime] {m : ℕ} (hm0 : 0 < m) (hndvd : ¬ p ∣ m)
    (z : K p) : (asPoly p m).eval z ≠ 0 := by
  intro hroot
  have heq : z ^ p - z = tPow p (-(m : ℤ)) := by
    simp only [asPoly, eval_sub, eval_pow, eval_X, eval_C] at hroot
    exact sub_eq_zero.mp hroot
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0, zero_pow (Fact.out : p.Prime).ne_zero, sub_zero] at heq
    exact tPow_ne_zero p (-(m : ℤ)) heq.symm
  have hp_gt1 : 1 < p := (Fact.out : p.Prime).one_lt
  by_cases hord : 0 ≤ z.order
  · have h1 : ((0 : ℤ) : WithTop ℤ) ≤ (z ^ p).orderTop := by
      have hzpow : z ^ p ≠ 0 := pow_ne_zero p hz0
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hzpow, order_pow_eq hz0 p,
        WithTop.coe_le_coe]
      nlinarith
    have h2 : ((0 : ℤ) : WithTop ℤ) ≤ (-z).orderTop := by
      rw [HahnSeries.orderTop_neg, ← HahnSeries.order_eq_orderTop_of_ne_zero hz0,
        WithTop.coe_le_coe]
      exact hord
    have h3 : ((0 : ℤ) : WithTop ℤ) ≤ (z ^ p - z).orderTop := by
      rw [sub_eq_add_neg]
      exact le_trans (le_min h1 h2) HahnSeries.min_orderTop_le_orderTop_add
    rw [heq, ← HahnSeries.order_eq_orderTop_of_ne_zero (tPow_ne_zero p _),
      tPow_order, WithTop.coe_le_coe] at h3
    omega
  · push Not at hord
    have hlt : (z ^ p).order < z.order := by
      rw [order_pow_eq hz0 p]
      have : (1 : ℤ) < (p : ℤ) := by exact_mod_cast hp_gt1
      nlinarith
    have hsub := order_sub_of_lt (pow_ne_zero p hz0) hz0 hlt
    rw [heq, tPow_order, order_pow_eq hz0 p] at hsub
    have hdvd : (p : ℤ) ∣ (m : ℤ) := ⟨-z.order, by linarith⟩
    exact hndvd (Int.ofNat_dvd.mp hdvd)

private lemma asPoly_irreducible (p : ℕ) [Fact p.Prime] {m : ℕ} (hm0 : 0 < m) (hndvd : ¬ p ∣ m) :
    Irreducible (asPoly p m) := by
  classical
  have : CharP (K p) p := charP_K p
  have hmon : (asPoly p m).Monic := asPoly_monic p m
  have hdeg : (asPoly p m).natDegree = p := asPoly_natDegree p m
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp_gt1 : 1 < p := (Fact.out : p.Prime).one_lt
  by_contra hnotirr
  have hred : ∃ g : Polynomial (K p), g.Monic ∧ 0 < g.natDegree ∧ g.natDegree < p ∧
      g ∣ asPoly p m := by
    rw [irreducible_iff] at hnotirr
    push Not at hnotirr
    have hnotu : ¬ IsUnit (asPoly p m) := by
      intro hu
      have := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    rcases hnotirr hnotu with ⟨a, b, hab, hna, hnb⟩
    have ha0 : a ≠ 0 := fun h0 => by rw [h0, zero_mul] at hab; exact hmon.ne_zero hab
    have hb0 : b ≠ 0 := fun h0 => by rw [h0, mul_zero] at hab; exact hmon.ne_zero hab
    have hadeg : 0 < a.natDegree := by
      by_contra h0
      have h0' : a.natDegree = 0 := by omega
      exact hna (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree ha0, h0']; rfl))
    have hbdeg : 0 < b.natDegree := by
      by_contra h0
      have h0' : b.natDegree = 0 := by omega
      exact hnb (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hb0, h0']; rfl))
    have hsum : a.natDegree + b.natDegree = p := by
      rw [← natDegree_mul ha0 hb0, ← hab, hdeg]
    refine ⟨C a.leadingCoeff⁻¹ * a, ?_, ?_, ?_, ?_⟩
    · rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr ha0)]
    · rw [natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr ha0))]; exact hadeg
    · rw [natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr ha0))]; omega
    · refine ⟨C a.leadingCoeff * b, ?_⟩
      calc asPoly p m = a * b := hab
        _ = (C a.leadingCoeff⁻¹ * a) * (C a.leadingCoeff * b) := by
              have hinv : C a.leadingCoeff⁻¹ * C a.leadingCoeff = (1 : Polynomial (K p)) := by
                rw [← map_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr ha0), map_one]
              calc a * b = 1 * (a * b) := (one_mul _).symm
                _ = (C a.leadingCoeff⁻¹ * C a.leadingCoeff) * (a * b) := by rw [hinv]
                _ = (C a.leadingCoeff⁻¹ * a) * (C a.leadingCoeff * b) := by ring
  rcases hred with ⟨g, hg_mon, hg_pos, hg_lt, hg_dvd⟩
  let F := (asPoly p m).SplittingField
  have : CharP F p := charP_of_injective_algebraMap (algebraMap (K p) F).injective p
  have hsplits : Splits ((asPoly p m).map (algebraMap (K p) F)) :=
    SplittingField.splits (asPoly p m)
  have hPmap_deg : ((asPoly p m).map (algebraMap (K p) F)).natDegree = p := by
    rw [hmon.natDegree_map, hdeg]
  have hroots_ne : ((asPoly p m).map (algebraMap (K p) F)).roots.card = p := by
    rw [← Splits.natDegree_eq_card_roots hsplits, hPmap_deg]
  have hex_root : ∃ α : F, ((asPoly p m).map (algebraMap (K p) F)).IsRoot α := by
    have hne : ((asPoly p m).map (algebraMap (K p) F)).roots ≠ 0 := by
      intro h0; rw [h0, Multiset.card_zero] at hroots_ne; omega
    obtain ⟨α, hα⟩ := Multiset.exists_mem_of_ne_zero hne
    exact ⟨α, (mem_roots (hmon.map (algebraMap (K p) F)).ne_zero).mp hα⟩
  rcases hex_root with ⟨α, hα⟩
  have hα_eq : α ^ p - α = algebraMap (K p) F (tPow p (-(m : ℤ))) := by
    have := hα
    simp only [IsRoot, eval_map, asPoly, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at this
    exact sub_eq_zero.mp this
  have hshift_root : ∀ c : ZMod p,
      ((asPoly p m).map (algebraMap (K p) F)).IsRoot (α + (c.val : F)) := by
    intro c
    simp only [IsRoot, eval_map, asPoly, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
    rw [add_pow_char]
    have hcp : ((c.val : F)) ^ p = (c.val : F) := by
      have hcast : (c.val : F) = (ZMod.castHom (dvd_refl p) F) c := by
        have h1 : (c.val : ZMod p) = c := ZMod.natCast_zmod_val c
        rw [← h1, map_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt c.val_lt]
      rw [hcast, ← map_pow, ZMod.pow_card]
    rw [hcp]
    calc α ^ p + (c.val : F) - (α + (c.val : F)) - algebraMap (K p) F (tPow p (-(m : ℤ)))
        = (α ^ p - α) - algebraMap (K p) F (tPow p (-(m : ℤ))) := by ring
      _ = 0 := sub_eq_zero.mpr hα_eq
  let rootSet : Finset F := Finset.univ.image (fun c : ZMod p => α + (c.val : F))
  have hinj : Function.Injective (fun c : ZMod p => α + (c.val : F)) := by
    intro c₁ c₂ heq
    have hsub : ((c₁.val : F)) = (c₂.val : F) := add_left_cancel heq
    have hval : c₁.val = c₂.val := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hdiff : ((c₂.val - c₁.val : ℕ) : F) = 0 := by
          rw [Nat.cast_sub (le_of_lt hlt), hsub, sub_self]
        have hdvd := (CharP.cast_eq_zero_iff F p (c₂.val - c₁.val)).mp hdiff
        have h1 : 0 < c₂.val - c₁.val := by omega
        have h2 : c₂.val - c₁.val < p := by
          have := c₂.val_lt; omega
        exact Nat.not_dvd_of_pos_of_lt h1 h2 hdvd
      · have hdiff : ((c₁.val - c₂.val : ℕ) : F) = 0 := by
          rw [Nat.cast_sub (le_of_lt hgt), hsub, sub_self]
        have hdvd := (CharP.cast_eq_zero_iff F p (c₁.val - c₂.val)).mp hdiff
        have h1 : 0 < c₁.val - c₂.val := by omega
        have h2 : c₁.val - c₂.val < p := by
          have := c₁.val_lt; omega
        exact Nat.not_dvd_of_pos_of_lt h1 h2 hdvd
    exact ZMod.val_injective p hval
  have hcard_rootSet : rootSet.card = p := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card]
  have hPmap_eq : (asPoly p m).map (algebraMap (K p) F) =
      ∏ r ∈ rootSet, (X - C r) := by
    have hdvd_prod : (∏ r ∈ rootSet, (X - C r)) ∣ (asPoly p m).map (algebraMap (K p) F) := by
      refine Finset.prod_dvd_of_coprime ?_ ?_
      · intro r₁ _ r₂ _ hne
        exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))
      · intro r hr
        rw [Finset.mem_image] at hr
        rcases hr with ⟨c, _, rfl⟩
        exact dvd_iff_isRoot.mpr (hshift_root c)
    have hmon_prod : (∏ r ∈ rootSet, (X - C r)).Monic :=
      monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
    have hdeg_prod : (∏ r ∈ rootSet, (X - C r)).natDegree = p := by
      rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
      simp [hcard_rootSet]
    rcases hdvd_prod with ⟨q, hq⟩
    have hq_mon : q.Monic := by
      have := hmon.map (algebraMap (K p) F)
      rw [hq] at this
      exact hmon_prod.of_mul_monic_left this
    have hq_deg : q.natDegree = 0 := by
      have := hPmap_deg
      rw [hq, natDegree_mul hmon_prod.ne_zero hq_mon.ne_zero, hdeg_prod] at this
      omega
    have hq1 : q = 1 := eq_one_of_monic_natDegree_zero hq_mon hq_deg
    rw [hq, hq1, mul_one]
  have hgmap_dvd : g.map (algebraMap (K p) F) ∣ ∏ r ∈ rootSet, (X - C r) := by
    rw [← hPmap_eq]
    exact Polynomial.map_dvd (algebraMap (K p) F) hg_dvd
  have hgmap_splits : Splits (g.map (algebraMap (K p) F)) :=
    hsplits.of_dvd (hmon.map (algebraMap (K p) F)).ne_zero
      (Polynomial.map_dvd (algebraMap (K p) F) hg_dvd)
  have hgmap_mon : (g.map (algebraMap (K p) F)).Monic := hg_mon.map _
  have hgmap_eq : g.map (algebraMap (K p) F) =
      ((g.map (algebraMap (K p) F)).roots.map fun r => X - C r).prod := by
    have := hgmap_splits.eq_prod_roots
    rw [hgmap_mon.leadingCoeff, map_one, one_mul] at this
    exact this
  have hroots_le : (g.map (algebraMap (K p) F)).roots ≤ rootSet.val := by
    have h1 := Polynomial.roots.le_of_dvd (hmon.map (algebraMap (K p) F)).ne_zero
      (Polynomial.map_dvd (algebraMap (K p) F) hg_dvd)
    rw [hPmap_eq, roots_prod_X_sub_C] at h1
    exact h1
  let d := g.natDegree
  have hcard_groots : (g.map (algebraMap (K p) F)).roots.card = d := by
    rw [← Splits.natDegree_eq_card_roots hgmap_splits, hg_mon.natDegree_map]
  have hcoeff : (g.map (algebraMap (K p) F)).coeff (d - 1) =
      -(g.map (algebraMap (K p) F)).roots.sum := by
    conv_lhs => rw [hgmap_eq]
    rw [← hcard_groots, multiset_prod_X_sub_C_coeff_card_pred _ (by omega)]
  have hroots_sum : ∃ S : Finset (ZMod p), S.card = d ∧
      (g.map (algebraMap (K p) F)).roots.sum = (d : F) * α + ∑ c ∈ S, (c.val : F) := by
    have hnodup : (g.map (algebraMap (K p) F)).roots.Nodup :=
      Multiset.nodup_of_le hroots_le rootSet.nodup
    let Rfin : Finset F := ⟨(g.map (algebraMap (K p) F)).roots, hnodup⟩
    have hRsub : Rfin ⊆ rootSet := fun r hr => Multiset.mem_of_le hroots_le hr
    let S : Finset (ZMod p) := Finset.univ.filter (fun c => α + (c.val : F) ∈ Rfin)
    have hR_eq : Rfin = S.image (fun c : ZMod p => α + (c.val : F)) := by
      ext r
      simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hr
        have hmem := hRsub hr
        rw [Finset.mem_image] at hmem
        rcases hmem with ⟨c, _, rfl⟩
        exact ⟨c, hr, rfl⟩
      · rintro ⟨c, hc, rfl⟩
        exact hc
    refine ⟨S, ?_, ?_⟩
    · have : Rfin.card = S.card := by
        rw [hR_eq, Finset.card_image_of_injective _ hinj]
      rw [← this]
      exact hcard_groots
    · have hsum_eq : (g.map (algebraMap (K p) F)).roots.sum = ∑ r ∈ Rfin, r := by
        simp [Rfin, Finset.sum]
      rw [hsum_eq, hR_eq, Finset.sum_image (fun a _ b _ h => hinj h), Finset.sum_add_distrib,
        Finset.sum_const, nsmul_eq_mul]
      have hSc : S.card = d := by
        have : Rfin.card = S.card := by rw [hR_eq, Finset.card_image_of_injective _ hinj]
        rw [← this]; exact hcard_groots
      rw [hSc]
  rcases hroots_sum with ⟨S, _, hsum⟩
  have hd_ne : (d : K p) ≠ 0 := by
    intro h0
    have hdvd := (CharP.cast_eq_zero_iff (K p) p d).mp h0
    exact Nat.not_dvd_of_pos_of_lt hg_pos hg_lt hdvd
  let z : K p := -(g.coeff (d - 1) + ∑ c ∈ S, (c.val : K p)) / (d : K p)
  have hz_eq : algebraMap (K p) F z = α := by
    have hcoeff_map : algebraMap (K p) F (g.coeff (d - 1)) =
        -((d : F) * α + ∑ c ∈ S, (c.val : F)) := by
      rw [← coeff_map, hcoeff, hsum]
    have hdF : (d : F) ≠ 0 := by
      intro h0
      apply hd_ne
      exact (algebraMap (K p) F).injective (by simpa using h0)
    have h1 : (d : F) * algebraMap (K p) F z = (d : F) * α := by
      simp only [z, map_div₀, map_neg, map_add, map_sum, map_natCast, hcoeff_map]
      rw [mul_div_cancel₀ _ hdF]
      ring
    exact mul_left_cancel₀ hdF h1
  have hrootK : (asPoly p m).eval z = 0 := by
    apply (algebraMap (K p) F).injective
    rw [map_zero, ← Polynomial.eval_map_apply, hz_eq]
    exact hα
  exact asPoly_no_root p hm0 hndvd z hrootK

end OMA.P234395

namespace OMA.P234395

open OMA.S_mo_234395 Polynomial

private lemma asPoly_ne_zero (p : ℕ) [Fact p.Prime] (m : ℕ) : asPoly p m ≠ 0 :=
  (asPoly_monic p m).ne_zero

private lemma m_pos (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 0 < k) : 0 < p * k - 1 := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have : 2 ≤ p * k := by nlinarith
  omega

private lemma m_not_dvd (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 0 < k) : ¬ p ∣ (p * k - 1) := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  intro ⟨q, hq⟩
  have h1 : 1 ≤ p * k := by nlinarith
  have h2 : p * k = p * q + 1 := by omega
  have h3 : (p * k) % p = (p * q + 1) % p := congrArg (· % p) h2
  simp [Nat.mul_mod_right, Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt] at h3

private noncomputable def LField (p N : ℕ) : Type :=
  AdjoinRoot (asPoly p (p * (N + 1) - 1))

private lemma smul_pow_split {R L : Type*} [CommRing R] [CommRing L] [Algebra R L]
    {p : ℕ} {a t : R} {y : L} (r : ℕ) (hy : y ^ p = y + algebraMap R L t) :
    a • y ^ (p + r) = (a * t) • y ^ r + a • y ^ (r + 1) := by
  rw [pow_add, hy, add_mul, smul_add, add_comm]
  congr 1
  · rw [mul_smul, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, ← mul_assoc]
  · rw [← pow_succ']

private lemma sum_mul_sum_pow {R L : Type*} [CommRing R] [CommRing L] [Algebra R L]
    {d : ℕ} (f g : Fin d → R) (y : L) :
    (∑ i : Fin d, f i • y ^ (i : ℕ)) * (∑ j : Fin d, g j • y ^ (j : ℕ)) =
      ∑ ij : Fin d × Fin d, (f ij.1 * g ij.2) • y ^ ((ij.1 : ℕ) + (ij.2 : ℕ)) := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_smul_comm, ← pow_add]
  rw [← Finset.sum_product']
  rfl

set_option maxHeartbeats 400000 in
private noncomputable def asValuation {p N : ℕ} [Fact p.Prime] :
    AddValuation (AdjoinRoot (asPoly p (p * (N + 1) - 1))) (WithTop ℤ) := by
  classical
  let m := p * (N + 1) - 1
  haveI : Fact (Irreducible (asPoly p m)) :=
    ⟨asPoly_irreducible p (m_pos p (N + 1) (Nat.succ_pos N))
      (m_not_dvd p (N + 1) (Nat.succ_pos N))⟩
  let L := AdjoinRoot (asPoly p m)
  let b : PowerBasis (K p) L := AdjoinRoot.powerBasis (asPoly_ne_zero p m)
  have hdim : b.dim = p := by
    change (asPoly p m).natDegree = p
    exact asPoly_natDegree p m
  let term : L → Fin b.dim → WithTop ℤ := fun x i =>
    if b.basis.repr x i = 0 then ⊤
    else (((p : ℤ) * (b.basis.repr x i).order - (i : ℤ) * (m : ℤ) : ℤ) : WithTop ℤ)
  let vFun : L → WithTop ℤ := fun x => Finset.univ.inf (term x)
  have hv_zero : vFun 0 = ⊤ := by
    simp [vFun, term]
  have hv_neg : ∀ x : L, vFun (-x) = vFun x := by
    intro x
    simp only [vFun, term, map_neg, Finsupp.neg_apply, neg_eq_zero]
    congr 1
    funext i
    split_ifs with h
    · rfl
    · rw [HahnSeries.order_neg]
  have hv_add : ∀ x z : L, min (vFun x) (vFun z) ≤ vFun (x + z) := by
    intro x z
    simp only [vFun, Finset.le_inf_iff]
    intro i _
    have hx : vFun x ≤ term x i := Finset.inf_le (Finset.mem_univ i)
    have hz : vFun z ≤ term z i := Finset.inf_le (Finset.mem_univ i)
    have hterm : min (term x i) (term z i) ≤ term (x + z) i := by
      simp only [term, map_add, Finsupp.add_apply]
      by_cases hxz : b.basis.repr x i + b.basis.repr z i = 0
      · simp [hxz]
      · rw [if_neg hxz]
        by_cases hxi : b.basis.repr x i = 0
        · rw [if_pos hxi, min_eq_right le_top]
          have hzi : b.basis.repr z i ≠ 0 := by rwa [hxi, zero_add] at hxz
          rw [if_neg hzi, hxi, zero_add]
        · rw [if_neg hxi]
          by_cases hzi : b.basis.repr z i = 0
          · rw [if_pos hzi, min_eq_left le_top, hzi, add_zero]
          · rw [if_neg hzi]
            have hord := HahnSeries.min_orderTop_le_orderTop_add
              (x := b.basis.repr x i) (y := b.basis.repr z i)
            rw [← HahnSeries.order_eq_orderTop_of_ne_zero hxi,
              ← HahnSeries.order_eq_orderTop_of_ne_zero hzi,
              ← HahnSeries.order_eq_orderTop_of_ne_zero hxz,
              ← WithTop.coe_min, WithTop.coe_le_coe] at hord
            rw [← WithTop.coe_min, WithTop.coe_le_coe]
            have hp0 : (0 : ℤ) ≤ (p : ℤ) := Nat.cast_nonneg p
            rcases le_total (b.basis.repr x i).order (b.basis.repr z i).order with hle | hle
            · rw [min_eq_left hle] at hord
              have : min ((p : ℤ) * (b.basis.repr x i).order - (i : ℤ) * (m : ℤ))
                  ((p : ℤ) * (b.basis.repr z i).order - (i : ℤ) * (m : ℤ)) =
                  (p : ℤ) * (b.basis.repr x i).order - (i : ℤ) * (m : ℤ) :=
                min_eq_left (by nlinarith)
              rw [this]; nlinarith
            · rw [min_eq_right hle] at hord
              have : min ((p : ℤ) * (b.basis.repr x i).order - (i : ℤ) * (m : ℤ))
                  ((p : ℤ) * (b.basis.repr z i).order - (i : ℤ) * (m : ℤ)) =
                  (p : ℤ) * (b.basis.repr z i).order - (i : ℤ) * (m : ℤ) :=
                min_eq_right (by nlinarith)
              rw [this]; nlinarith
    exact le_trans (min_le_min hx hz) hterm
  have hv_add_of_lt : ∀ {x z : L}, vFun x < vFun z → vFun (x + z) = vFun x := by
    intro x z hlt
    apply le_antisymm
    · by_contra hgt
      push Not at hgt
      have h1 : vFun x = vFun ((x + z) + (-z)) := by rw [add_neg_cancel_right]
      have h2 := hv_add (x + z) (-z)
      rw [hv_neg] at h2
      rw [← h1] at h2
      have h3 : vFun x < min (vFun (x + z)) (vFun z) := lt_min hgt hlt
      exact not_lt_of_ge h2 h3
    · exact le_trans (le_min le_rfl (le_of_lt hlt)) (hv_add x z)
  have hv_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → L) (B : WithTop ℤ),
      (∀ a ∈ s, B ≤ vFun (f a)) → B ≤ vFun (∑ a ∈ s, f a) := by
    intro ι s f B
    classical
    induction s using Finset.induction_on with
    | empty =>
      intro _; simp [hv_zero]
    | @insert a s ha ih =>
      intro h
      rw [Finset.sum_insert ha]
      exact le_trans (le_min (h a (Finset.mem_insert_self a s))
        (ih fun b hb => h b (Finset.mem_insert_of_mem hb))) (hv_add _ _)
  have hv_sum_lt : ∀ {ι : Type} (s : Finset ι) (f : ι → L) (B : ℤ),
      (∀ a ∈ s, (B : WithTop ℤ) < vFun (f a)) → (B : WithTop ℤ) < vFun (∑ a ∈ s, f a) := by
    intro ι s f B
    classical
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simp [hv_zero]
    | @insert a s ha ih =>
      intro h
      rw [Finset.sum_insert ha]
      exact lt_of_lt_of_le
        (lt_min (h a (Finset.mem_insert_self a s))
          (ih fun b hb => h b (Finset.mem_insert_of_mem hb)))
        (hv_add _ _)
  have hv_smul_gen : ∀ (c : K p) (i : Fin b.dim),
      vFun (c • b.gen ^ (i : ℕ)) =
        if c = 0 then ⊤ else (((p : ℤ) * c.order - (i : ℤ) * (m : ℤ) : ℤ) : WithTop ℤ) := by
    intro c i
    have hrepr : ∀ j : Fin b.dim, b.basis.repr (c • b.gen ^ (i : ℕ)) j = if j = i then c else 0 := by
      intro j
      have hbg : b.gen ^ (i : ℕ) = b.basis i := (b.basis_eq_pow i).symm
      rw [hbg, map_smul, b.basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
      by_cases hji : j = i
      · subst hji; simp
      · simp [Ne.symm hji, hji]
    by_cases hc : c = 0
    · subst hc; simp [hv_zero]
    · rw [if_neg hc]
      apply le_antisymm
      · have hle : vFun (c • b.gen ^ (i : ℕ)) ≤ term (c • b.gen ^ (i : ℕ)) i :=
          Finset.inf_le (Finset.mem_univ i)
        have hi_eq : term (c • b.gen ^ (i : ℕ)) i =
            (((p : ℤ) * c.order - (i : ℤ) * (m : ℤ) : ℤ) : WithTop ℤ) := by
          simp only [term, hrepr, ↓reduceIte, if_neg hc]
        exact hi_eq ▸ hle
      · rw [Finset.le_inf_iff]
        intro j _
        by_cases hji : j = i
        · subst hji
          simp only [term, hrepr, ↓reduceIte, if_neg hc, le_refl]
        · simp only [term, hrepr, if_neg hji, ↓reduceIte, le_top]
  have hv_one : vFun 1 = ((0 : ℤ) : WithTop ℤ) := by
    have hpos : 0 < b.dim := by rw [hdim]; exact (Fact.out : p.Prime).pos
    have h1 : (1 : L) = (1 : K p) • b.gen ^ ((⟨0, hpos⟩ : Fin b.dim) : ℕ) := by simp
    rw [h1, hv_smul_gen]
    have hne : (1 : K p) ≠ 0 := one_ne_zero
    simp [hne]
  have hterm_inj : ∀ {x : L} {i j : Fin b.dim},
      term x i ≠ ⊤ → term x i = term x j → i = j := by
    intro x i j hne heq
    have hi : b.basis.repr x i ≠ 0 := by
      intro h0; simp only [term, if_pos h0] at hne; exact hne rfl
    have hj : b.basis.repr x j ≠ 0 := by
      intro h0; simp only [term, if_pos h0] at heq; exact hne heq
    simp only [term, if_neg hi, if_neg hj, WithTop.coe_inj] at heq
    have hp_pos : 0 < p := (Fact.out : p.Prime).pos
    have hm_eq : (m : ℤ) = (p : ℤ) * ((N + 1 : ℕ) : ℤ) - 1 := by
      have h1 : 1 ≤ p * (N + 1) := by nlinarith
      omega
    have hmod : ((p : ℤ) * (b.basis.repr x i).order - (i : ℤ) * (m : ℤ)) % (p : ℤ) =
        ((p : ℤ) * (b.basis.repr x j).order - (j : ℤ) * (m : ℤ)) % (p : ℤ) :=
      congrArg (· % (p : ℤ)) heq
    have hsimp : ∀ (a : ℤ) (r : Fin b.dim),
        ((p : ℤ) * a - (r : ℤ) * (m : ℤ)) % (p : ℤ) = (r : ℤ) := by
      intro a r
      have hrewrite : (p : ℤ) * a - (r : ℤ) * (m : ℤ) =
          (r : ℤ) + (p : ℤ) * (a - (r : ℤ) * ((N + 1 : ℕ) : ℤ)) := by
        rw [hm_eq]; ring
      rw [hrewrite, Int.add_mul_emod_self_left]
      have hrlt : (r : ℕ) < p := by have := r.2; omega
      exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hrlt)
    rw [hsimp, hsimp] at hmod
    exact Fin.ext (by exact_mod_cast hmod)
  have hex_min : ∀ {x : L}, x ≠ 0 →
      ∃ i₀ : Fin b.dim, vFun x = term x i₀ ∧ term x i₀ ≠ ⊤ ∧
        ∀ i : Fin b.dim, i ≠ i₀ → vFun x < term x i := by
    intro x hx
    have hne_top : vFun x ≠ ⊤ := by
      intro htop
      apply hx
      have hall : ∀ i : Fin b.dim, b.basis.repr x i = 0 := by
        intro i
        have hle : (⊤ : WithTop ℤ) ≤ term x i := by
          rw [← htop]; exact Finset.inf_le (Finset.mem_univ i)
        have hteq : term x i = ⊤ := top_le_iff.mp hle
        by_contra h0
        simp only [term, if_neg h0] at hteq
        exact WithTop.coe_ne_top hteq
      apply b.basis.repr.injective
      apply Finsupp.ext
      intro i
      simp [hall i]
    have hnonempty : (Finset.univ : Finset (Fin b.dim)).Nonempty := by
      have : 0 < b.dim := by rw [hdim]; exact (Fact.out : p.Prime).pos
      exact ⟨⟨0, this⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf (Finset.univ : Finset (Fin b.dim)) hnonempty (term x)
    refine ⟨i₀, hi₀, by rwa [← hi₀], fun i hne => ?_⟩
    have hle : vFun x ≤ term x i := Finset.inf_le (Finset.mem_univ i)
    refine lt_of_le_of_ne hle ?_
    intro heq
    change Finset.univ.inf (term x) = term x i at heq
    rw [hi₀] at heq
    exact hne (hterm_inj (by rwa [← hi₀]) heq).symm
  have hgen_pow_p : b.gen ^ p = b.gen + algebraMap (K p) L (tPow p (-(m : ℤ))) := by
    have hroot : aeval b.gen (asPoly p m) = 0 := by
      change aeval (AdjoinRoot.root (asPoly p m)) (asPoly p m) = 0
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    simp only [asPoly, map_sub, map_pow, aeval_X, aeval_C] at hroot
    have h1 : b.gen ^ p - b.gen = algebraMap (K p) L (tPow p (-(m : ℤ))) := sub_eq_zero.mp hroot
    exact eq_add_of_sub_eq' h1
  have hv_mul : ∀ x z : L, vFun (x * z) = vFun x + vFun z := by
    intro x z
    by_cases hx : x = 0
    · subst hx; simp [hv_zero]
    by_cases hz : z = 0
    · subst hz; simp [hv_zero]
    obtain ⟨i₀, hi₀_eq, hi₀_top, hi₀_strict⟩ := hex_min hx
    obtain ⟨j₀, hj₀_eq, hj₀_top, hj₀_strict⟩ := hex_min hz
    have hci₀ : b.basis.repr x i₀ ≠ 0 := by
      intro h0; simp [term, h0] at hi₀_top
    have hdj₀ : b.basis.repr z j₀ ≠ 0 := by
      intro h0; simp [term, h0] at hj₀_top
    have hpair_val : ∀ (i j : Fin b.dim),
        term x i + term z j ≤ vFun ((b.basis.repr x i * b.basis.repr z j) •
          b.gen ^ ((i : ℕ) + (j : ℕ))) := by
      intro i j
      by_cases hci : b.basis.repr x i = 0
      · simp [term, hci, hv_zero]
      by_cases hdj : b.basis.repr z j = 0
      · simp [term, hdj, hv_zero]
      have hcd : b.basis.repr x i * b.basis.repr z j ≠ 0 := mul_ne_zero hci hdj
      by_cases hlt : (i : ℕ) + (j : ℕ) < b.dim
      · let ij : Fin b.dim := ⟨(i : ℕ) + (j : ℕ), hlt⟩
        have hval := hv_smul_gen (b.basis.repr x i * b.basis.repr z j) ij
        rw [if_neg hcd] at hval
        change term x i + term z j ≤ vFun ((b.basis.repr x i * b.basis.repr z j) • b.gen ^ (ij : ℕ))
        rw [hval]
        simp only [term, if_neg hci, if_neg hdj, ← WithTop.coe_add, WithTop.coe_le_coe, ij,
          HahnSeries.order_mul hci hdj, Nat.cast_add]
        linarith
      · push Not at hlt
        have heq_p : (i : ℕ) + (j : ℕ) = p + ((i : ℕ) + (j : ℕ) - p) := by omega
        have hr1 : (i : ℕ) + (j : ℕ) - p < b.dim := by
          have hi2 := i.2; have hj2 := j.2; omega
        have hr2 : (i : ℕ) + (j : ℕ) - p + 1 < b.dim := by
          have hi2 := i.2; have hj2 := j.2; omega
        let r1 : Fin b.dim := ⟨(i : ℕ) + (j : ℕ) - p, hr1⟩
        let r2 : Fin b.dim := ⟨(i : ℕ) + (j : ℕ) - p + 1, hr2⟩
        have hdecomp : (b.basis.repr x i * b.basis.repr z j) • b.gen ^ ((i : ℕ) + (j : ℕ)) =
            (b.basis.repr x i * b.basis.repr z j * tPow p (-(m : ℤ))) • b.gen ^ (r1 : ℕ) +
            (b.basis.repr x i * b.basis.repr z j) • b.gen ^ (r2 : ℕ) := by
          rw [heq_p]
          exact smul_pow_split ((i : ℕ) + (j : ℕ) - p) hgen_pow_p
        rw [hdecomp]
        have h1 : term x i + term z j ≤
            vFun ((b.basis.repr x i * b.basis.repr z j * tPow p (-(m : ℤ))) • b.gen ^ (r1 : ℕ)) := by
          rw [hv_smul_gen, if_neg (mul_ne_zero hcd (tPow_ne_zero p _))]
          simp only [term, if_neg hci, if_neg hdj, ← WithTop.coe_add, WithTop.coe_le_coe, r1,
            HahnSeries.order_mul hcd (tPow_ne_zero p _), HahnSeries.order_mul hci hdj, tPow_order]
          have hsub : (((i : ℕ) + (j : ℕ) - p : ℕ) : ℤ) = (i : ℤ) + (j : ℤ) - (p : ℤ) := by
            omega
          rw [hsub]; linarith
        have h2 : term x i + term z j <
            vFun ((b.basis.repr x i * b.basis.repr z j) • b.gen ^ (r2 : ℕ)) := by
          rw [hv_smul_gen, if_neg hcd]
          simp only [term, if_neg hci, if_neg hdj, ← WithTop.coe_add, WithTop.coe_lt_coe, r2,
            HahnSeries.order_mul hci hdj]
          have hsub : (((i : ℕ) + (j : ℕ) - p + 1 : ℕ) : ℤ) = (i : ℤ) + (j : ℤ) - (p : ℤ) + 1 := by
            omega
          have hp_gt1 : 1 < p := (Fact.out : p.Prime).one_lt
          have hm0 : 0 < m := m_pos p (N + 1) (Nat.succ_pos N)
          rw [hsub]; nlinarith
        exact le_trans (le_min h1 (le_of_lt h2)) (hv_add _ _)
    have hlead : vFun ((b.basis.repr x i₀ * b.basis.repr z j₀) •
        b.gen ^ ((i₀ : ℕ) + (j₀ : ℕ))) = vFun x + vFun z := by
      have hcd : b.basis.repr x i₀ * b.basis.repr z j₀ ≠ 0 := mul_ne_zero hci₀ hdj₀
      rw [hi₀_eq, hj₀_eq]
      by_cases hlt : (i₀ : ℕ) + (j₀ : ℕ) < b.dim
      · let ij : Fin b.dim := ⟨(i₀ : ℕ) + (j₀ : ℕ), hlt⟩
        have hval := hv_smul_gen (b.basis.repr x i₀ * b.basis.repr z j₀) ij
        rw [if_neg hcd] at hval
        change vFun ((b.basis.repr x i₀ * b.basis.repr z j₀) • b.gen ^ (ij : ℕ)) = _
        rw [hval]
        simp only [term, if_neg hci₀, if_neg hdj₀, ← WithTop.coe_add, WithTop.coe_inj, ij,
          HahnSeries.order_mul hci₀ hdj₀, Nat.cast_add]
        ring
      · push Not at hlt
        have heq_p : (i₀ : ℕ) + (j₀ : ℕ) = p + ((i₀ : ℕ) + (j₀ : ℕ) - p) := by omega
        have hr1 : (i₀ : ℕ) + (j₀ : ℕ) - p < b.dim := by
          have hi2 := i₀.2; have hj2 := j₀.2; omega
        have hr2 : (i₀ : ℕ) + (j₀ : ℕ) - p + 1 < b.dim := by
          have hi2 := i₀.2; have hj2 := j₀.2; omega
        let r1 : Fin b.dim := ⟨(i₀ : ℕ) + (j₀ : ℕ) - p, hr1⟩
        let r2 : Fin b.dim := ⟨(i₀ : ℕ) + (j₀ : ℕ) - p + 1, hr2⟩
        have hdecomp : (b.basis.repr x i₀ * b.basis.repr z j₀) • b.gen ^ ((i₀ : ℕ) + (j₀ : ℕ)) =
            (b.basis.repr x i₀ * b.basis.repr z j₀ * tPow p (-(m : ℤ))) • b.gen ^ (r1 : ℕ) +
            (b.basis.repr x i₀ * b.basis.repr z j₀) • b.gen ^ (r2 : ℕ) := by
          rw [heq_p]
          exact smul_pow_split ((i₀ : ℕ) + (j₀ : ℕ) - p) hgen_pow_p
        have h1 : vFun ((b.basis.repr x i₀ * b.basis.repr z j₀ * tPow p (-(m : ℤ))) •
            b.gen ^ (r1 : ℕ)) = term x i₀ + term z j₀ := by
          rw [hv_smul_gen, if_neg (mul_ne_zero hcd (tPow_ne_zero p _))]
          simp only [term, if_neg hci₀, if_neg hdj₀, ← WithTop.coe_add, WithTop.coe_inj, r1,
            HahnSeries.order_mul hcd (tPow_ne_zero p _), HahnSeries.order_mul hci₀ hdj₀, tPow_order]
          have hsub : (((i₀ : ℕ) + (j₀ : ℕ) - p : ℕ) : ℤ) = (i₀ : ℤ) + (j₀ : ℤ) - (p : ℤ) := by
            omega
          rw [hsub]; ring
        have h2 : term x i₀ + term z j₀ <
            vFun ((b.basis.repr x i₀ * b.basis.repr z j₀) • b.gen ^ (r2 : ℕ)) := by
          rw [hv_smul_gen, if_neg hcd]
          simp only [term, if_neg hci₀, if_neg hdj₀, ← WithTop.coe_add, WithTop.coe_lt_coe, r2,
            HahnSeries.order_mul hci₀ hdj₀]
          have hsub : (((i₀ : ℕ) + (j₀ : ℕ) - p + 1 : ℕ) : ℤ) = (i₀ : ℤ) + (j₀ : ℤ) - (p : ℤ) + 1 := by
            omega
          have hp_gt1 : 1 < p := (Fact.out : p.Prime).one_lt
          have hm0 : 0 < m := m_pos p (N + 1) (Nat.succ_pos N)
          rw [hsub]; nlinarith
        rw [hdecomp, hv_add_of_lt (by rw [h1]; exact h2), h1]
    have hxz_sum : x * z =
        ∑ ij : Fin b.dim × Fin b.dim,
          (b.basis.repr x ij.1 * b.basis.repr z ij.2) • b.gen ^ ((ij.1 : ℕ) + (ij.2 : ℕ)) := by
      have hx_eq : x = ∑ i : Fin b.dim, b.basis.repr x i • b.gen ^ (i : ℕ) := by
        simpa [b.basis_eq_pow] using (b.basis.sum_repr x).symm
      have hz_eq : z = ∑ j : Fin b.dim, b.basis.repr z j • b.gen ^ (j : ℕ) := by
        simpa [b.basis_eq_pow] using (b.basis.sum_repr z).symm
      conv_lhs => rw [hx_eq, hz_eq]
      exact sum_mul_sum_pow (fun i => b.basis.repr x i) (fun j => b.basis.repr z j) b.gen
    rw [hxz_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (i₀, j₀))]
    have hrest_gt : vFun x + vFun z <
        vFun (∑ ij ∈ Finset.univ.erase (i₀, j₀),
          (b.basis.repr x ij.1 * b.basis.repr z ij.2) • b.gen ^ ((ij.1 : ℕ) + (ij.2 : ℕ))) := by
      have hB : vFun x + vFun z =
          ((((p : ℤ) * (b.basis.repr x i₀).order - (i₀ : ℤ) * (m : ℤ)) +
            ((p : ℤ) * (b.basis.repr z j₀).order - (j₀ : ℤ) * (m : ℤ)) : ℤ) : WithTop ℤ) := by
        rw [hi₀_eq, hj₀_eq]
        simp [term, hci₀, hdj₀]
      rw [hB]
      refine hv_sum_lt (Finset.univ.erase (i₀, j₀))
        (fun ij => (b.basis.repr x ij.1 * b.basis.repr z ij.2) • b.gen ^ ((ij.1 : ℕ) + (ij.2 : ℕ)))
        (((p : ℤ) * (b.basis.repr x i₀).order - (i₀ : ℤ) * (m : ℤ)) +
          ((p : ℤ) * (b.basis.repr z j₀).order - (j₀ : ℤ) * (m : ℤ))) ?_
      intro ij hij
      rw [← hB]
      have hne : ij ≠ (i₀, j₀) := Finset.ne_of_mem_erase hij
      have hlt_sum : vFun x + vFun z < term x ij.1 + term z ij.2 := by
        have hle1 : vFun x ≤ term x ij.1 := Finset.inf_le (Finset.mem_univ ij.1)
        have hle2 : vFun z ≤ term z ij.2 := Finset.inf_le (Finset.mem_univ ij.2)
        have hxfin : vFun x ≠ ⊤ := by rw [hi₀_eq]; exact hi₀_top
        have hzfin : vFun z ≠ ⊤ := by rw [hj₀_eq]; exact hj₀_top
        by_cases h1 : ij.1 = i₀
        · have h2 : ij.2 ≠ j₀ := fun h2 => hne (Prod.ext h1 h2)
          have hlt2 : vFun z < term z ij.2 := hj₀_strict ij.2 h2
          rw [h1, ← hi₀_eq]
          exact WithTop.add_lt_add_left hxfin hlt2
        · have hlt1 : vFun x < term x ij.1 := hi₀_strict ij.1 h1
          exact WithTop.add_lt_add_of_lt_of_le hzfin hlt1 hle2
      exact lt_of_lt_of_le hlt_sum (hpair_val ij.1 ij.2)
    rw [hv_add_of_lt (by rw [hlead]; exact hrest_gt), hlead]
  exact AddValuation.of vFun hv_zero hv_one hv_add hv_mul

end OMA.P234395

set_option maxHeartbeats 400000 in
open OMA.S_mo_234395 OMA.P234395 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_234395.main := by
  classical
  intro p _ N
  let k := N + 1
  let m := p * k - 1
  have hk_pos : 0 < k := Nat.succ_pos N
  have hm_pos : 0 < m := m_pos p k hk_pos
  have hm_ndvd : ¬ p ∣ m := m_not_dvd p k hk_pos
  have : Fact (Irreducible (asPoly p m)) := ⟨asPoly_irreducible p hm_pos hm_ndvd⟩
  let L := AdjoinRoot (asPoly p m)
  let : Field L := inferInstance
  let v : AddValuation L (WithTop ℤ) := asValuation (p := p) (N := N)
  let b : PowerBasis (K p) L := AdjoinRoot.powerBasis (asPoly_ne_zero p m)
  have hdim : b.dim = p := asPoly_natDegree p m
  have hv_def : ∀ x : L, v x = Finset.univ.inf fun i : Fin b.dim =>
      if b.basis.repr x i = 0 then ⊤
      else (((p : ℤ) * (b.basis.repr x i).order - (i : ℤ) * (m : ℤ) : ℤ) : WithTop ℤ) :=
    fun _ => rfl
  have hv_smul_gen : ∀ (c : K p) (i : Fin b.dim),
      v (c • b.gen ^ (i : ℕ)) =
        if c = 0 then ⊤ else (((p : ℤ) * c.order - (i : ℤ) * (m : ℤ) : ℤ) : WithTop ℤ) := by
    intro c i
    have hrepr : ∀ j : Fin b.dim, b.basis.repr (c • b.gen ^ (i : ℕ)) j = if j = i then c else 0 := by
      intro j
      have hbg : b.gen ^ (i : ℕ) = b.basis i := (b.basis_eq_pow i).symm
      rw [hbg, map_smul, b.basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
      by_cases hji : j = i
      · subst hji; simp
      · simp [Ne.symm hji, hji]
    by_cases hc : c = 0
    · subst hc; simp
    · rw [if_neg hc]
      apply le_antisymm
      · have hle : v (c • b.gen ^ (i : ℕ)) ≤
            if b.basis.repr (c • b.gen ^ (i : ℕ)) i = 0 then ⊤
            else (((p : ℤ) * (b.basis.repr (c • b.gen ^ (i : ℕ)) i).order -
              (i : ℤ) * (m : ℤ) : ℤ) : WithTop ℤ) := by
          rw [hv_def]
          exact Finset.inf_le (Finset.mem_univ i)
        have hi_eq : (if b.basis.repr (c • b.gen ^ (i : ℕ)) i = 0 then ⊤
            else (((p : ℤ) * (b.basis.repr (c • b.gen ^ (i : ℕ)) i).order -
              (i : ℤ) * (m : ℤ) : ℤ) : WithTop ℤ)) =
            (((p : ℤ) * c.order - (i : ℤ) * (m : ℤ) : ℤ) : WithTop ℤ) := by
          simp only [hrepr, ↓reduceIte, if_neg hc]
        exact hi_eq ▸ hle
      · rw [hv_def, Finset.le_inf_iff]
        intro j _
        by_cases hji : j = i
        · subst hji
          simp only [hrepr, ↓reduceIte, if_neg hc, le_refl]
        · simp only [hrepr, if_neg hji, ↓reduceIte, le_top]
  have hfinrank : Module.finrank (K p) L = p := by
    rw [b.finrank, hdim]
  have hpos_p : 0 < b.dim := by rw [hdim]; exact (Fact.out : p.Prime).pos
  have h1lt_p : 1 < b.dim := by rw [hdim]; exact (Fact.out : p.Prime).one_lt
  let π : L := (tPow p (k : ℤ)) • b.gen
  have hv_pi : v π = ((1 : ℤ) : WithTop ℤ) := by
    have hpi : π = (tPow p (k : ℤ)) • b.gen ^ ((⟨1, h1lt_p⟩ : Fin b.dim) : ℕ) := by simp [π]
    rw [hpi, hv_smul_gen, if_neg (tPow_ne_zero p _), tPow_order]
    change (((p : ℤ) * (k : ℤ) - (1 : ℤ) * (m : ℤ) : ℤ) : WithTop ℤ) = ((1 : ℤ) : WithTop ℤ)
    congr 1
    have h1 : 1 ≤ p * k := by have := (Fact.out : p.Prime).two_le; nlinarith
    omega
  have hv_alg : ∀ x : K p, x ≠ 0 →
      v (algebraMap (K p) L x) = (((p : ℤ) * x.order : ℤ) : WithTop ℤ) := by
    intro x hx
    have halg : algebraMap (K p) L x = x • b.gen ^ ((⟨0, hpos_p⟩ : Fin b.dim) : ℕ) := by
      simp [Algebra.smul_def]
    rw [halg, hv_smul_gen, if_neg hx]
    simp
  have hn_gt : N < p * k := by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hmul : 2 * k ≤ p * k := Nat.mul_le_mul_right k hp2
    omega
  have : CharP (K p) p := charP_K p
  have : CharP L p := charP_of_injective_algebraMap (algebraMap (K p) L).injective p
  have hroot_y : b.gen ^ p - b.gen = algebraMap (K p) L (tPow p (-(m : ℤ))) := by
    have hroot : aeval b.gen (asPoly p m) = 0 := by
      change aeval (AdjoinRoot.root (asPoly p m)) (asPoly p m) = 0
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    simp only [asPoly, map_sub, map_pow, aeval_X, aeval_C] at hroot
    exact sub_eq_zero.mp hroot
  have hshift_eval : ∀ c : ℤ, aeval (b.gen + (c : L)) (asPoly p m) = 0 := by
    intro c
    simp only [asPoly, map_sub, map_pow, aeval_X, aeval_C]
    rw [add_pow_char]
    have hcp : (c : L) ^ p = (c : L) := by
      have hcast : (c : L) = (ZMod.castHom (dvd_refl p) L) (c : ZMod p) := by
        simp
      rw [hcast, ← map_pow, ZMod.pow_card]
    rw [hcp]
    calc b.gen ^ p + (c : L) - (b.gen + (c : L)) - algebraMap (K p) L (tPow p (-(m : ℤ)))
        = (b.gen ^ p - b.gen) - algebraMap (K p) L (tPow p (-(m : ℤ))) := by ring
      _ = 0 := sub_eq_zero.mpr hroot_y
  have h1eval : eval₂ (Algebra.ofId (K p) L).toRingHom (b.gen + 1) (asPoly p m) = 0 := by
    simpa [aeval_def] using hshift_eval 1
  have hm1eval : eval₂ (Algebra.ofId (K p) L).toRingHom (b.gen - 1) (asPoly p m) = 0 := by
    simpa [aeval_def, sub_eq_add_neg] using hshift_eval (-1)
  let σHom : L →ₐ[K p] L :=
    AdjoinRoot.liftAlgHom (asPoly p m) (Algebra.ofId (K p) L) (b.gen + 1) h1eval
  let σInv : L →ₐ[K p] L :=
    AdjoinRoot.liftAlgHom (asPoly p m) (Algebra.ofId (K p) L) (b.gen - 1) hm1eval
  have hσHom_root : σHom b.gen = b.gen + 1 := AdjoinRoot.lift_root h1eval
  have hσInv_root : σInv b.gen = b.gen - 1 := AdjoinRoot.lift_root hm1eval
  let σ : L ≃ₐ[K p] L := AlgEquiv.ofAlgHom σHom σInv
    (AdjoinRoot.algHom_ext (by
      change σHom (σInv b.gen) = b.gen
      rw [hσInv_root, map_sub, hσHom_root, map_one, add_sub_cancel_right]))
    (AdjoinRoot.algHom_ext (by
      change σInv (σHom b.gen) = b.gen
      rw [hσHom_root, map_add, hσInv_root, map_one, sub_add_cancel]))
  have hσ_ne : σ ≠ AlgEquiv.refl := by
    intro heq
    have hy : σ b.gen = b.gen := congrArg (fun e : L ≃ₐ[K p] L => e b.gen) heq
    have hy1 : σ b.gen = b.gen + 1 := hσHom_root
    rw [hy1] at hy
    have h10 : (1 : L) = 0 := by
      have : b.gen + 1 = b.gen + 0 := by rw [add_zero]; exact hy
      exact add_left_cancel this
    exact one_ne_zero h10
  have hσ_ram : InRamGroup v (p * k - 1) σ := by
    intro x hx0
    have hrepr_bound : ∀ i : Fin b.dim, b.basis.repr x i ≠ 0 →
        (i : ℤ) * (m : ℤ) ≤ (p : ℤ) * (b.basis.repr x i).order := by
      intro i hci
      rw [hv_def, Finset.le_inf_iff] at hx0
      have h1 := hx0 i (Finset.mem_univ i)
      simp only [if_neg hci, WithTop.coe_le_coe] at h1
      linarith
    have hx_eq : x = ∑ i : Fin b.dim, b.basis.repr x i • b.gen ^ (i : ℕ) := by
      simpa [b.basis_eq_pow] using (b.basis.sum_repr x).symm
    have hσy : σ b.gen = b.gen + 1 := hσHom_root
    have hdiff_eq : σ x - x =
        ∑ i : Fin b.dim, b.basis.repr x i • ((b.gen + 1) ^ (i : ℕ) - b.gen ^ (i : ℕ)) := by
      conv_lhs => rw [hx_eq]
      rw [map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, map_pow, hσy, ← smul_sub]
    rw [hdiff_eq]
    have hv_sum_ge : ∀ {ι : Type} (s : Finset ι) (f : ι → L) (B : WithTop ℤ),
        (∀ a ∈ s, B ≤ v (f a)) → B ≤ v (∑ a ∈ s, f a) := by
      intro ι s f B
      classical
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s ha ih =>
        intro h
        rw [Finset.sum_insert ha]
        exact le_trans (le_min (h a (Finset.mem_insert_self a s))
          (ih fun c hc => h c (Finset.mem_insert_of_mem hc))) (v.map_add _ _)
    apply hv_sum_ge
    intro i _
    by_cases hci : b.basis.repr x i = 0
    · simp [hci]
    by_cases hi0 : (i : ℕ) = 0
    · simp [hi0]
    have hi_pos : 0 < (i : ℕ) := Nat.pos_of_ne_zero hi0
    have hi_lt : (i : ℕ) < p := by have := i.2; omega
    have hbi_ge : (i : ℤ) * (k : ℤ) ≤ (b.basis.repr x i).order := by
      have h1 := hrepr_bound i hci
      have hm_eq : (m : ℤ) = (p : ℤ) * (k : ℤ) - 1 := by
        have : 1 ≤ p * k := by have := (Fact.out : p.Prime).two_le; nlinarith
        omega
      rw [hm_eq] at h1
      have h2 : (p : ℤ) * ((i : ℤ) * (k : ℤ) - 1) < (p : ℤ) * (b.basis.repr x i).order := by
        nlinarith
      have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast (Fact.out : p.Prime).pos
      have h3 : (i : ℤ) * (k : ℤ) - 1 < (b.basis.repr x i).order := by nlinarith
      omega
    have hbinom : (b.gen + 1) ^ (i : ℕ) - b.gen ^ (i : ℕ) =
        ∑ j ∈ Finset.range (i : ℕ), ((Nat.choose (i : ℕ) j : K p)) • b.gen ^ j := by
      rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one, Nat.sub_self,
        pow_zero, mul_one, add_sub_cancel_right]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [one_pow, mul_one, Algebra.smul_def, map_natCast, mul_comm]
    rw [hbinom, Finset.smul_sum]
    apply hv_sum_ge
    intro j hj
    rw [Finset.mem_range] at hj
    have hj_lt : j < b.dim := lt_trans hj i.2
    let jfin : Fin b.dim := ⟨j, hj_lt⟩
    rw [smul_smul]
    change (((p * k - 1 + 1 : ℕ) : ℤ) : WithTop ℤ) ≤
      v ((b.basis.repr x i * (Nat.choose (i : ℕ) j : K p)) • b.gen ^ (jfin : ℕ))
    rw [hv_smul_gen]
    by_cases hprod : b.basis.repr x i * (Nat.choose (i : ℕ) j : K p) = 0
    · simp [hprod]
    · rw [if_neg hprod, WithTop.coe_le_coe]
      have hnat_ne : (Nat.choose (i : ℕ) j : K p) ≠ 0 := by
        intro h0; exact hprod (by simp [h0])
      have hnat_ord : ((Nat.choose (i : ℕ) j : K p)).order = 0 := by
        have h1 : (Nat.choose (i : ℕ) j : K p) =
            HahnSeries.single (0 : ℤ) ((Nat.choose (i : ℕ) j : ZMod p)) :=
          natCast_eq_single p _
        rw [h1]
        have hnz : (Nat.choose (i : ℕ) j : ZMod p) ≠ 0 := by
          intro h0; exact hnat_ne (by rw [h1, h0]; simp)
        exact HahnSeries.order_single hnz
      rw [HahnSeries.order_mul hci hnat_ne, hnat_ord, add_zero]
      have h1 : 1 ≤ p * k := by have := (Fact.out : p.Prime).two_le; nlinarith
      have hm_eq : (m : ℤ) = (p : ℤ) * (k : ℤ) - 1 := by omega
      have hpk_eq : (((p * k - 1 + 1 : ℕ) : ℤ)) = (p : ℤ) * (k : ℤ) := by omega
      rw [hpk_eq]
      have hge1 : (p : ℤ) * (b.basis.repr x i).order - (j : ℤ) * (m : ℤ) ≥
          (i : ℤ) + ((i : ℤ) - (j : ℤ)) * (m : ℤ) := by
        rw [hm_eq]; nlinarith
      have hjlt_z : (j : ℤ) < (i : ℤ) := by exact_mod_cast hj
      nlinarith
  have hram_triv : ∀ τ : L ≃ₐ[K p] L, InRamGroup v (p * k) τ → τ = AlgEquiv.refl := by
    intro τ hτ
    have hτy_root : (τ b.gen) ^ p - τ b.gen = algebraMap (K p) L (tPow p (-(m : ℤ))) := by
      have h1 := congrArg τ hroot_y
      simpa [map_sub, map_pow, AlgEquiv.commutes] using h1
    let δ : L := τ b.gen - b.gen
    have hδ_poly : δ ^ p - δ = 0 := by
      have hsub : (τ b.gen - b.gen) ^ p = (τ b.gen) ^ p - b.gen ^ p := sub_pow_char _ _
      calc δ ^ p - δ = ((τ b.gen) ^ p - b.gen ^ p) - (τ b.gen - b.gen) := by rw [hsub]
        _ = ((τ b.gen) ^ p - τ b.gen) - (b.gen ^ p - b.gen) := by ring
        _ = 0 := by rw [hτy_root, hroot_y, sub_self]
    have hδ_zmod : ∃ c : ZMod p, δ = (c.val : L) := by
      let q : Polynomial L := X ^ p - X
      have hq_prod : q = ∏ c : ZMod p, (X - C (c.val : L)) := by
        have hdiv : (∏ c : ZMod p, (X - C (c.val : L))) ∣ q := by
          refine Finset.prod_dvd_of_coprime ?_ ?_
          · intro c₁ _ c₂ _ hne
            apply Polynomial.isCoprime_X_sub_C_of_isUnit_sub
            rw [isUnit_iff_ne_zero, sub_ne_zero]
            intro heq
            have h1 : (ZMod.castHom (dvd_refl p) L) c₁ = (ZMod.castHom (dvd_refl p) L) c₂ := by
              have hc1 : (c₁.val : ZMod p) = c₁ := ZMod.natCast_zmod_val c₁
              have hc2 : (c₂.val : ZMod p) = c₂ := ZMod.natCast_zmod_val c₂
              rw [← hc1, ← hc2, map_natCast, map_natCast]
              exact heq
            exact hne ((ZMod.castHom (dvd_refl p) L).injective h1)
          · intro c _
            rw [dvd_iff_isRoot]
            simp only [IsRoot, q, eval_sub, eval_pow, eval_X]
            have hcast : (c.val : L) = (ZMod.castHom (dvd_refl p) L) c := by
              have hc1 : (c.val : ZMod p) = c := ZMod.natCast_zmod_val c
              rw [← hc1, map_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt c.val_lt]
            rw [hcast, ← map_pow, ZMod.pow_card, sub_self]
        have hmon_p : (∏ c : ZMod p, (X - C (c.val : L))).Monic :=
          monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
        have hmon_q : q.Monic := by
          have hp : 1 < p := (Fact.out : p.Prime).one_lt
          exact (monic_X_pow p).sub_of_left (by rw [degree_X_pow, degree_X]; exact_mod_cast hp)
        have hdeg_p : (∏ c : ZMod p, (X - C (c.val : L))).natDegree = p := by
          rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
          simp [ZMod.card]
        have hdeg_q : q.natDegree = p := by
          have hp : 1 < p := (Fact.out : p.Prime).one_lt
          rw [natDegree_sub_eq_left_of_natDegree_lt]
          · simp
          · simpa using hp
        rcases hdiv with ⟨r, hr⟩
        have hr_mon : r.Monic := by rw [hr] at hmon_q; exact hmon_p.of_mul_monic_left hmon_q
        have hr_deg : r.natDegree = 0 := by
          rw [hr, natDegree_mul hmon_p.ne_zero hr_mon.ne_zero, hdeg_p] at hdeg_q; omega
        rw [hr, eq_one_of_monic_natDegree_zero hr_mon hr_deg, mul_one]
      have hq_eval : q.eval δ = 0 := by simpa [q] using hδ_poly
      rw [hq_prod, eval_prod, Finset.prod_eq_zero_iff] at hq_eval
      rcases hq_eval with ⟨c, _, hc⟩
      simp only [eval_sub, eval_X, eval_C] at hc
      exact ⟨c, sub_eq_zero.mp hc⟩
    rcases hδ_zmod with ⟨c, hc⟩
    by_cases hc0 : c = 0
    · subst hc0
      have hτy : τ b.gen = b.gen := by
        have : τ b.gen - b.gen = 0 := by simpa [δ] using hc
        exact sub_eq_zero.mp this
      apply AlgEquiv.ext
      intro x
      have hhom : (τ : L →ₐ[K p] L) = AlgHom.id (K p) L :=
        AdjoinRoot.algHom_ext (by exact hτy)
      exact AlgHom.congr_fun hhom x
    · exfalso
      have hπ0 : ((0 : ℤ) : WithTop ℤ) ≤ v π := by
        rw [hv_pi]; exact WithTop.coe_le_coe.mpr (by omega)
      have hbound := hτ π hπ0
      have hτπ : τ π - π = algebraMap (K p) L (HahnSeries.single (k : ℤ) c) := by
        have h1 : τ π - π = (tPow p (k : ℤ)) • (τ b.gen - b.gen) := by
          simp only [π, map_smul, ← smul_sub]
        rw [h1]
        change (tPow p (k : ℤ)) • δ = _
        rw [hc, Algebra.smul_def]
        have hcast : (c.val : L) = algebraMap (K p) L (HahnSeries.single (0 : ℤ) c) := by
          have h0 : (c.val : K p) = HahnSeries.single (0 : ℤ) c := by
            rw [natCast_eq_single p c.val, ZMod.natCast_zmod_val]
          rw [← h0, map_natCast]
        rw [hcast, ← map_mul]
        congr 1
        simp [tPow, HahnSeries.single_mul_single]
      rw [hτπ, hv_alg _ (by
        intro h0
        have := congrArg (fun s : K p => s.coeff (k : ℤ)) h0
        simp [hc0] at this)] at hbound
      rw [HahnSeries.order_single hc0, WithTop.coe_le_coe] at hbound
      omega
  exact ⟨L, inferInstance, inferInstance, v, p * k, hfinrank, ⟨π, hv_pi⟩, hv_alg, hn_gt,
    ⟨σ, hσ_ne, hσ_ram⟩, hram_triv⟩
