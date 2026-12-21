import FormalConjectures.ErdosProblems.«785»
import Mathlib.Analysis.SpecificLimits.Basic

namespace OMA.E785
open Filter Set Erdos785 Finset
open scoped Topology Pointwise BigOperators

open scoped Classical in
noncomputable def slice (A : Set ℕ) (x : ℕ) : Finset ℕ := (Finset.Icc 1 x).filter (· ∈ A)

lemma mem_slice {A : Set ℕ} {x a : ℕ} : a ∈ slice A x ↔ a ∈ A ∧ 1 ≤ a ∧ a ≤ x := by
  classical simp only [slice, mem_filter, Finset.mem_Icc]; tauto

lemma slice_card (A : Set ℕ) (x : ℕ) : (slice A x).card = counting A x := by
  rw [counting, ← Set.ncard_coe_finset]; congr 1; ext a; exact mem_slice

lemma slice_mono (A : Set ℕ) {x y : ℕ} (h : x ≤ y) : slice A x ⊆ slice A y := fun _ ha => by
  obtain ⟨h1, h2, h3⟩ := mem_slice.1 ha; exact mem_slice.2 ⟨h1, h2, h3.trans h⟩

lemma counting_mono (A : Set ℕ) : Monotone (counting A) := fun x y hxy => by
  rw [← slice_card A x, ← slice_card A y]; exact card_le_card (slice_mono A hxy)

lemma le_star {A : Set ℕ} {x a : ℕ} (ha : a ∈ A ∩ Set.Icc 1 x) : a ≤ aStar A x :=
  le_csSup ⟨x, fun _ h => h.2.2⟩ ha

lemma trunc_eq {A : Set ℕ} {x y : ℕ} (hy : y ≤ x) (hstar : aStar A x ≤ y) : A ∩ Set.Icc 1 y = A ∩ Set.Icc 1 x :=
  Subset.antisymm (fun _ h => ⟨h.1, h.2.1, h.2.2.trans hy⟩) (fun _ h => ⟨h.1, h.2.1, (le_star h).trans hstar⟩)

lemma counting_eq {A : Set ℕ} {x y : ℕ} (hy : y ≤ x) (hstar : aStar A x ≤ y) : counting A y = counting A x :=
  congrArg Set.ncard (trunc_eq hy hstar)

lemma count_tendsto {A : Set ℕ} (hA : A.Infinite) (hA0 : 0 ∉ A) : Tendsto (counting A) atTop atTop :=
  tendsto_atTop.mpr fun M => by
    obtain ⟨S, hSA, hSf, hc⟩ := hA.exists_subset_ncard_eq M; obtain ⟨m, hm⟩ := hSf.bddAbove
    filter_upwards [eventually_ge_atTop m] with x hx
    unfold counting; rw [← hc]
    exact Set.ncard_le_ncard (fun a ha => ⟨hSA ha, Nat.one_le_iff_ne_zero.mpr fun h => hA0 (h ▸ hSA ha), (hm ha).trans hx⟩)
      ((finite_Icc 1 x).subset inter_subset_right)

lemma dyadic_bound {A : Set ℕ} (hsmall : Tendsto (fun x : ℕ => (counting A (2 * x) : ℝ) / counting A x) atTop (𝓝 1))
    (k : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ x : ℕ in atTop, (counting A (2 ^ k * x) : ℝ) ≤ (1 + δ) * counting A x := by
  have hp : ∀ᶠ x : ℕ in atTop, 0 < counting A x := by
    filter_upwards [hsmall.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with x hx
    by_contra! hn; have he := Nat.eq_zero_of_le_zero hn; change 0 < (counting A (2 * x) : ℝ) / counting A x at hx; simp [he] at hx
  have hrat : Tendsto (fun x : ℕ => (counting A (2 ^ k * x) : ℝ) / counting A x) atTop (𝓝 1) := by
    induction k with
    | zero =>
      refine (tendsto_const_nhds (x := (1 : ℝ))).congr' ?_
      filter_upwards [hp] with x hx
      have hn : (counting A x : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
      change (1 : ℝ) = (counting A (2 ^ 0 * x) : ℝ) / counting A x; rw [pow_zero, one_mul, div_self hn]
    | succ k ih =>
      have hle (x : ℕ) : x ≤ 2 ^ k * x := by simpa only [one_mul] using Nat.mul_le_mul_right x (one_le_pow₀ (by decide : (1 : ℕ) ≤ 2))
      have h := (hsmall.comp (tendsto_atTop_mono hle tendsto_id)).mul ih; rw [one_mul] at h
      refine h.congr' ?_; filter_upwards [hp] with x hx
      have hn : (counting A (2 ^ k * x) : ℝ) ≠ 0 := by exact_mod_cast (hx.trans_le (counting_mono A (hle x))).ne'
      change ((counting A (2 * (2 ^ k * x)) : ℝ) / counting A (2 ^ k * x)) * ((counting A (2 ^ k * x) : ℝ) / counting A x) =
        (counting A (2 ^ (k + 1) * x) : ℝ) / counting A x
      rw [pow_succ', mul_assoc]; exact div_mul_div_cancel₀ hn
  filter_upwards [hp, hrat.eventually (gt_mem_nhds (lt_add_of_pos_right (1 : ℝ) hδ))] with x hx h
  exact (div_le_iff₀ (by exact_mod_cast hx)).1 h.le

lemma cutoff_estimates {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, Tendsto (fun x => x / 2 ^ k + 1) atTop atTop ∧
      ∀ᶠ x in atTop, x / 2 ^ k + 1 ≤ x ∧ x ≤ 2 ^ k * (x / 2 ^ k + 1) ∧ ((x / 2 ^ k + 1 : ℕ) : ℝ) ≤ ε * (x : ℝ) := by
  obtain ⟨k, hk, hLarge⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    (tendsto_atTop.1 (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)) (2 / ε))).exists
  let K : ℕ := 2 ^ k
  have hK₂ : 2 ≤ K := by simpa only [pow_one] using pow_right_mono₀ (by decide : (1 : ℕ) ≤ 2) hk
  have hK : 0 < K := by omega
  have hKR : 0 < (K : ℝ) := by exact_mod_cast hK
  have hKInv : (1 : ℝ) / K ≤ ε / 2 := (div_le_iff₀ hKR).2 (by
    have := (div_le_iff₀ hε).1 (by simpa only [K, Nat.cast_pow, Nat.cast_ofNat] using hLarge : 2 / ε ≤ (K : ℝ)); nlinarith)
  refine ⟨k, tendsto_atTop.2 fun m => ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (m * K)] with x hx
    exact ((Nat.le_div_iff_mul_le hK).2 hx).trans (Nat.le_add_right _ _)
  · filter_upwards [eventually_ge_atTop (2 : ℕ), tendsto_atTop.1 tendsto_natCast_atTop_atTop (2 / ε)] with x hx hX
    have hD := Nat.div_mul_le_self x K
    have hD₂ : (x / K) * 2 ≤ x := (Nat.mul_le_mul_left _ hK₂).trans hD
    have hdiv : ((x / K : ℕ) : ℝ) ≤ (x : ℝ) / K := (le_div_iff₀ hKR).2 (by exact_mod_cast hD)
    have hhalf : (x : ℝ) / K ≤ (ε / 2) * x := by
      have := mul_le_mul_of_nonneg_right hKInv (Nat.cast_nonneg x); rwa [one_div_mul_eq_div] at this
    have hOne : 1 ≤ (ε / 2) * x := by have := (div_le_iff₀ hε).1 hX; nlinarith
    refine ⟨by change x / K + 1 ≤ x; omega, (Nat.lt_mul_div_succ x hK).le, ?_⟩
    change ((x / K + 1 : ℕ) : ℝ) ≤ _; push_cast; linarith

lemma uniform_upper {A B : Set ℕ}
    (hprod : Tendsto (fun x : ℕ => (counting A x * counting B x : ℝ) / x) atTop (𝓝 1))
    (hsmall : Tendsto (fun x : ℕ => (counting A (2 * x) : ℝ) / counting A x) atTop (𝓝 1))
    {η : ℝ} (hη : 0 < η) : ∀ᶠ x : ℕ in atTop, ∀ y ≤ x, (counting A x * counting B y : ℝ) ≤ y + η * x := by
  let δ : ℝ := min (η / 8) (1 / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδSq : (1 + δ) ^ 2 ≤ 1 + η / 2 := by nlinarith [min_le_left (η / 8) (1 / 2), min_le_right (η / 8) (1 / 2)]
  obtain ⟨k, huLim, hu⟩ := cutoff_estimates (half_pos hη)
  have hUpper : ∀ᶠ t : ℕ in atTop, (counting A t * counting B t : ℝ) ≤ (1 + δ) * t := by
    filter_upwards [hprod.eventually (gt_mem_nhds (lt_add_of_pos_right (1 : ℝ) hδ)), eventually_gt_atTop 0] with t ht ht₀
    exact (div_le_iff₀ (by exact_mod_cast ht₀)).1 ht.le
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((dyadic_bound hsmall k hδ).and hUpper)
  filter_upwards [hu, tendsto_atTop.1 huLim N] with x ⟨huX, hxMul, huSmall⟩ hx y hy
  set u := x / 2 ^ k + 1; set z := max y u
  obtain ⟨hA, hB⟩ := hN z (hx.trans (le_max_right _ _))
  have hAz : (counting A x : ℝ) ≤ (1 + δ) * counting A z :=
    (by exact_mod_cast counting_mono A (hxMul.trans (Nat.mul_le_mul_left _ (le_max_right _ _))) : (counting A x : ℝ) ≤ counting A (2 ^ k * z)).trans hA
  have hBy : (counting B y : ℝ) ≤ counting B z := by exact_mod_cast counting_mono B (le_max_left _ _)
  have hAB : (counting A x * counting B y : ℝ) ≤ (1 + δ) ^ 2 * z :=
    calc _ ≤ ((1 + δ) * counting A z) * counting B z := mul_le_mul hAz hBy (by positivity) (by positivity)
      _ = (1 + δ) * (counting A z * counting B z) := by ring
      _ ≤ (1 + δ) * ((1 + δ) * z) := mul_le_mul_of_nonneg_left hB (by positivity)
      _ = _ := by ring
  have hzSum : (z : ℝ) ≤ y + u := by exact_mod_cast (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _) : z ≤ y + u)
  have hzLe : (z : ℝ) ≤ x := by exact_mod_cast max_le hy huX
  have := mul_le_mul_of_nonneg_left hzLe (half_pos hη).le
  refine hAB.trans ((mul_le_mul_of_nonneg_right hδSq (Nat.cast_nonneg z)).trans ?_); nlinarith

lemma mean_small {A : Set ℕ} (hsmall : Tendsto (fun x : ℕ => (counting A (2 * x) : ℝ) / counting A x) atTop (𝓝 1))
    {η : ℝ} (hη : 0 < η) : ∀ᶠ x : ℕ in atTop, (∑ a ∈ slice A x, (a : ℝ)) ≤ η * x * counting A x := by
  obtain ⟨k, huLim, hu⟩ := cutoff_estimates (half_pos hη)
  filter_upwards [hu, huLim.eventually (dyadic_bound hsmall k (half_pos hη))] with x ⟨huX, hxMul, huSmall⟩ hDyad
  set u := x / 2 ^ k + 1; set D := slice A x \ slice A u
  have hSub : slice A u ⊆ slice A x := slice_mono A huX
  have hDecomp : (∑ a ∈ D, (a : ℝ)) + ∑ a ∈ slice A u, (a : ℝ) = ∑ a ∈ slice A x, (a : ℝ) := sum_sdiff hSub
  have hCards : (D.card : ℝ) = (counting A x : ℝ) - counting A u := by
    have h := card_sdiff_add_card_eq_card hSub; change D.card + (slice A u).card = (slice A x).card at h
    rw [slice_card, slice_card] at h
    have : (D.card : ℝ) + counting A u = counting A x := by exact_mod_cast h
    linarith
  have hMono : (counting A u : ℝ) ≤ counting A x := by exact_mod_cast counting_mono A huX
  have hAx : (counting A x : ℝ) ≤ (1 + η / 2) * counting A u :=
    (by exact_mod_cast counting_mono A hxMul : (counting A x : ℝ) ≤ counting A (2 ^ k * u)).trans hDyad
  have hRem : (D.card : ℝ) ≤ η / 2 * counting A x := by rw [hCards]; nlinarith [mul_le_mul_of_nonneg_left hMono (half_pos hη).le]
  have hSmallSum : ∑ a ∈ slice A u, (a : ℝ) ≤ (u : ℝ) * counting A u :=
    (sum_le_sum (s := slice A u) fun a ha => (by exact_mod_cast (mem_slice.1 ha).2.2 : (a : ℝ) ≤ u)).trans_eq (by rw [sum_const, nsmul_eq_mul, slice_card, mul_comm])
  have hBigSum : ∑ a ∈ D, (a : ℝ) ≤ (x : ℝ) * D.card :=
    (sum_le_sum (s := D) fun a ha => (by exact_mod_cast (mem_slice.1 (mem_sdiff.1 ha).1).2.2 : (a : ℝ) ≤ x)).trans_eq (by rw [sum_const, nsmul_eq_mul, mul_comm])
  have hSP := mul_le_mul huSmall hMono (by positivity) (by positivity)
  have hLP := mul_le_mul_of_nonneg_left hRem (Nat.cast_nonneg x)
  linarith

lemma energy_excess (U V : Finset ℕ) :
    ((U.card : ℝ) * V.card - ((U ×ˢ V).image fun p => (p.2 : ℤ) - p.1).card) ≤
      (U.card : ℝ) * ((U.card : ℝ) * V.card - ((U ×ˢ V).image fun p => p.1 + p.2).card) := by
  have col_cnt : ∀ {β : Type} [DecidableEq β] (S : Finset (ℕ × ℕ)) (f : ℕ × ℕ → β),
      ((S.offDiag.filter fun p => f p.1 = f p.2).card : ℝ) =
        ∑ b ∈ S.image f, ((S.filter fun a => f a = b).card : ℝ) * ((S.filter fun a => f a = b).card - 1) := fun {β} _ S f => by
    have hMaps : ((S.offDiag.filter fun p => f p.1 = f p.2 : Finset ((ℕ × ℕ) × (ℕ × ℕ))) : Set ((ℕ × ℕ) × (ℕ × ℕ))).MapsTo (fun p => f p.1) (S.image f : Set β) :=
      fun p hp => mem_image_of_mem f (Finset.mem_offDiag.1 (mem_filter.1 hp).1).1
    rw [card_eq_sum_card_fiberwise hMaps, Nat.cast_sum]
    refine sum_congr rfl fun b hb => ?_
    have hfib : (S.offDiag.filter fun p => f p.1 = f p.2).filter (fun p => f p.1 = b) = (S.filter fun a => f a = b).offDiag := by
      ext p; simp only [mem_filter, Finset.mem_offDiag]
      exact ⟨fun ⟨⟨⟨h1, h2, hne⟩, heq⟩, h3⟩ => ⟨⟨h1, h3⟩, ⟨h2, heq.symm.trans h3⟩, hne⟩,
        fun ⟨⟨h1, h3⟩, ⟨h2, h4⟩, hne⟩ => ⟨⟨⟨h1, h2, hne⟩, h3.trans h4.symm⟩, h3⟩⟩
    obtain ⟨a, ha, hfa⟩ := mem_image.1 hb
    have hpos : 1 ≤ (S.filter fun a => f a = b).card := card_pos.2 ⟨a, mem_filter.2 ⟨ha, hfa⟩⟩
    have hle : (S.filter fun a => f a = b).card ≤ (S.filter fun a => f a = b).card * (S.filter fun a => f a = b).card := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left _ hpos
    rw [hfib, offDiag_card, Nat.cast_sub hle, Nat.cast_mul]; ring
  have sum_ex : ∀ {β : Type} [DecidableEq β] (S : Finset (ℕ × ℕ)) (f : ℕ × ℕ → β),
      (∑ b ∈ S.image f, (((S.filter fun a => f a = b).card : ℝ) - 1)) = (S.card : ℝ) - (S.image f).card := fun S f => by
    have hCast : (∑ b ∈ S.image f, ((S.filter fun a => f a = b).card : ℝ)) = S.card := by
      exact_mod_cast (card_eq_sum_card_image f S).symm
    rw [sum_sub_distrib, hCast, sum_const, nsmul_eq_mul, mul_one]
  set fD : ℕ × ℕ → ℤ := fun p => (p.2 : ℤ) - p.1
  set fS : ℕ × ℕ → ℕ := fun p => p.1 + p.2
  have hDiff : ((U ×ˢ V).card : ℝ) - ((U ×ˢ V).image fD).card ≤ (((U ×ˢ V).offDiag.filter fun p => fD p.1 = fD p.2).card : ℝ) := by
    rw [← sum_ex (U ×ˢ V) fD, col_cnt]
    refine sum_le_sum fun b hb => ?_
    obtain ⟨a, ha, hfa⟩ := mem_image.1 hb
    have hb' : (1 : ℝ) ≤ ((U ×ˢ V).filter fun a => fD a = b).card := by exact_mod_cast card_pos.2 ⟨a, mem_filter.2 ⟨ha, hfa⟩⟩
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hb' (sub_nonneg.2 hb')
  have hSum : (((U ×ˢ V).offDiag.filter fun p => fS p.1 = fS p.2).card : ℝ) ≤ (U.card : ℝ) * (((U ×ˢ V).card : ℝ) - ((U ×ˢ V).image fS).card) := by
    rw [col_cnt, ← sum_ex (U ×ˢ V) fS, mul_sum]
    refine sum_le_sum fun b hb => ?_
    obtain ⟨a, ha, hfa⟩ := mem_image.1 hb
    have hb' : (1 : ℝ) ≤ ((U ×ˢ V).filter fun a => fS a = b).card := by exact_mod_cast card_pos.2 ⟨a, mem_filter.2 ⟨ha, hfa⟩⟩
    have hle : ((U ×ˢ V).filter fun a => fS a = b).card ≤ U.card := card_le_card_of_injOn Prod.fst
      (fun p hp => (mem_product.1 (mem_filter.1 hp).1).1)
      (fun p hp q hq heq => Prod.ext heq (by have := (mem_filter.1 hp).2; have := (mem_filter.1 hq).2; dsimp [fS] at *; omega))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (sub_nonneg.2 hb')
  have hBij : ((U ×ˢ V).offDiag.filter fun p => fD p.1 = fD p.2).card = ((U ×ˢ V).offDiag.filter fun p => fS p.1 = fS p.2).card := by
    let sw (q : (ℕ × ℕ) × (ℕ × ℕ)) := ((q.2.1, q.1.2), (q.1.1, q.2.2))
    have hMem : ∀ q, q ∈ (U ×ˢ V).offDiag.filter (fun p => fD p.1 = fD p.2) ↔ sw q ∈ (U ×ˢ V).offDiag.filter (fun p => fS p.1 = fS p.2) := by
      rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩; simp only [mem_filter, Finset.mem_offDiag, mem_product, sw, fD, fS]
      exact ⟨fun ⟨⟨⟨ha, hb⟩, ⟨hc, hd⟩, hne⟩, he⟩ => ⟨⟨⟨hc, hb⟩, ⟨ha, hd⟩, fun h => hne (by simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.1.symm, h.2⟩)⟩, by omega⟩,
        fun ⟨⟨⟨hc, hb⟩, ⟨ha, hd⟩, hne⟩, he⟩ => ⟨⟨⟨ha, hb⟩, ⟨hc, hd⟩, fun h => hne (by simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.1.symm, h.2⟩)⟩, by omega⟩⟩
    exact card_bij (fun q _ => sw q) (fun q hq => (hMem q).1 hq) (fun _ _ _ _ h => (show Function.Involutive sw from fun _ => rfl).injective h)
      (fun q hq => ⟨sw q, (hMem (sw q)).2 hq, rfl⟩)
  rw [hBij] at hDiff; have h := hDiff.trans hSum; rwa [card_product, Nat.cast_mul] at h

lemma count_excess (A B : Set ℕ) (hA0 : 0 ∉ A) (hB0 : 0 ∉ B) (K x t : ℕ)
    (hcov : ∀ n ≥ K, n ∈ A + B) (ht : t ∈ slice A x) :
    (counting A x : ℝ) * counting B (x - t) - (((slice A x) ×ˢ (slice B (x - t))).image fun p => p.1 + p.2).card +
      (counting B x : ℝ) - counting B (x - t) ≤ (counting A x : ℝ) * counting B x - x + K := by
  set U := slice A x; set V := slice B (x - t); set W := slice B x
  set S := (U ×ˢ V).image fun p => p.1 + p.2
  set T := ((U.erase t) ×ˢ (W \ V)).image fun p => p.1 + p.2
  have hsub : Finset.Icc K x ⊆ S ∪ T := fun n hn => by
    obtain ⟨hKn, hnx⟩ := Finset.mem_Icc.1 hn
    obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.1 (hcov n hKn)
    have ha₁ : 1 ≤ a := Nat.pos_of_ne_zero fun h => hA0 (h ▸ ha)
    have hb₁ : 1 ≤ b := Nat.pos_of_ne_zero fun h => hB0 (h ▸ hb)
    have haU : a ∈ U := mem_slice.2 ⟨ha, ha₁, by omega⟩
    have hbW : b ∈ W := mem_slice.2 ⟨hb, hb₁, by omega⟩
    by_cases hbV : b ∈ V
    · exact mem_union_left _ (mem_image.2 ⟨(a, b), mem_product.2 ⟨haU, hbV⟩, hab⟩)
    · have hbt : x - t < b := by_contra fun h => hbV (mem_slice.2 ⟨hb, hb₁, by omega⟩)
      exact mem_union_right _ (mem_image.2 ⟨(a, b), mem_product.2 ⟨mem_erase.2 ⟨by omega, haU⟩, mem_sdiff.2 ⟨hbW, hbV⟩⟩, hab⟩)
  have hST : (Finset.Icc K x).card ≤ S.card + (U.erase t).card * (W \ V).card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans_eq (card_product _ _)) _))
  have hNat : x ≤ S.card + (U.erase t).card * (W \ V).card + K := by rw [Nat.card_Icc] at hST; omega
  have hReal : (x : ℝ) ≤ S.card + (U.erase t).card * (W \ V).card + K := by exact_mod_cast hNat
  have hVW : V ⊆ W := slice_mono B (Nat.sub_le x t)
  rw [card_erase_of_mem ht, card_sdiff_of_subset hVW, Nat.cast_sub (card_pos.2 ⟨t, ht⟩), Nat.cast_sub (Finset.card_le_card hVW), Nat.cast_one] at hReal
  rw [← slice_card A x, ← slice_card B x, ← slice_card B (x - t)]; nlinarith only [hReal]

end OMA.E785

open Filter Set Erdos785 Finset OMA.E785
open scoped Topology Pointwise BigOperators

theorem OMA.solution : type_of% @Erdos785.erdos_785.variants.ruzsa_lower_bound := by
  intro A B hA hB hA0 hB0 h hsmall ε hε
  classical
  obtain ⟨K, hCov⟩ := eventually_atTop.1 h.1
  set η := min (ε / 8) (1 / 8)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη1 : η ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hηε : 8 * η ≤ ε := by linarith [min_le_left (ε / 8) (1 / 8)]
  have hprodB : ∀ᶠ x : ℕ in atTop, (1 - η) * x ≤ (counting A x : ℝ) * counting B x ∧ (counting A x : ℝ) * counting B x ≤ (1 + η) * x := by
    filter_upwards [h.2.eventually (Ioo_mem_nhds (by linarith) (by linarith) : Ioo (1 - η) (1 + η) ∈ 𝓝 (1 : ℝ)), eventually_ge_atTop 1] with x hx h1
    have hx0 : (0 : ℝ) < x := Nat.cast_pos.2 h1
    exact ⟨((lt_div_iff₀ hx0).1 hx.1).le, ((div_lt_iff₀ hx0).1 hx.2).le⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 hprodB
  have hstar : Tendsto (aStar A) atTop atTop := tendsto_atTop.2 fun M => by
    obtain ⟨x, hx, hMx⟩ := hA.exists_gt (max M 1)
    filter_upwards [eventually_ge_atTop x] with y hy
    exact (le_max_left M 1).trans (hMx.le.trans (le_star ⟨hx, (le_max_right M 1).trans hMx.le, hy⟩))
  have hstarMem : ∀ᶠ x : ℕ in atTop, aStar A x ∈ A ∩ Set.Icc 1 x := by
    obtain ⟨a, ha, ha1⟩ := hA.exists_gt 1
    filter_upwards [eventually_ge_atTop a] with x hax
    exact Nat.sSup_mem ⟨a, ha, ha1.le, hax⟩ ⟨x, fun _ h => h.2.2⟩
  have hsparse : Tendsto (fun x : ℕ => (counting A x : ℝ) / x) atTop (𝓝 0) := by
    have hBt : Tendsto (fun x : ℕ => (counting B x : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp (count_tendsto hB hB0)
    refine (by simpa only [one_mul, Pi.mul_def, Function.comp_apply] using h.2.mul (tendsto_inv_atTop_zero.comp hBt) :
      Tendsto (fun x : ℕ => ((counting A x : ℝ) * counting B x / x) * (counting B x : ℝ)⁻¹) atTop (𝓝 0)).congr' ?_
    filter_upwards [(tendsto_atTop.1 hBt) 1] with x hB1
    have hp : (counting B x : ℝ) ≠ 0 := (zero_lt_one.trans_le hB1).ne'; field_simp [hp]
  have hLoss := hstar.eventually ((by simpa only [mul_zero, Pi.mul_def] using
    (tendsto_const_nhds (x := 2 * ((K : ℝ) + 1))).mul hsparse :
    Tendsto (fun x : ℕ => 2 * ((K : ℝ) + 1) * ((counting A x : ℝ) / x)) atTop (𝓝 0)).eventually (Iio_mem_nhds hη))
  filter_upwards [hstarMem, (tendsto_atTop.1 hstar) N, uniform_upper h.2 hsmall hη,
    hstar.eventually (mean_small hsmall hη), (tendsto_atTop.1 (count_tendsto hA hA0)) 1, hLoss]
    with x ht hNt huniform hmean hAone hloss
  set t := aStar A x; set U := slice A x; set V := slice B (x - t)
  have ht0 : (0 : ℝ) < t := Nat.cast_pos.2 ht.2.1
  have hcardU : U.card = counting A x := slice_card A x
  have hcardV : V.card = counting B (x - t) := slice_card B (x - t)
  have hAt : counting A t = counting A x := counting_eq ht.2.2 le_rfl
  have hA1 : (1 : ℝ) ≤ counting A x := by exact_mod_cast hAone
  have hApos : (0 : ℝ) < counting A x := zero_lt_one.trans_le hA1
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hloss' : 2 * (K : ℝ) * counting A x < η * t := by
    have h := (mul_lt_mul_iff_of_pos_right ht0).2 (by simpa only [hAt] using (hloss : 2 * ((K : ℝ) + 1) * ((counting A t : ℝ) / t) < η))
    have : 2 * ((K : ℝ) + 1) * ((counting A x : ℝ) / t) * t = 2 * ((K : ℝ) + 1) * counting A x := by field_simp
    rw [this] at h; linarith only [h, hA1, hK0]
  have hEx := count_excess A B hA0 hB0 K x t hCov (mem_slice.2 ht)
  have hSCr : (((U ×ˢ V).image fun p => p.1 + p.2).card : ℝ) ≤ (counting A x : ℝ) * counting B (x - t) := by
    have : ((U ×ˢ V).image fun p => p.1 + p.2).card ≤ U.card * V.card := card_image_le.trans_eq (card_product U V)
    rw [hcardU, hcardV] at this; exact_mod_cast this
  have hWaste : (counting B x : ℝ) - counting B (x - t) ≤ (counting A x : ℝ) * counting B x - x + K := by linarith only [hEx, hSCr]
  have hBmono : (counting B (x - t) : ℝ) ≤ counting B x := by exact_mod_cast counting_mono B (Nat.sub_le x t)
  change (1 - ε) * t / counting A x < (counting A x : ℝ) * counting B x - x
  rw [div_lt_iff₀ hApos]
  by_cases hx : 2 * t ≤ x
  · have hSlice : slice A t = U := by
      ext a; simp only [U, OMA.E785.mem_slice]
      have := Set.ext_iff.1 (trunc_eq (A := A) ht.2.2 le_rfl) a; simpa only [Set.mem_inter_iff, Set.mem_Icc] using this
    have hMeanU : ∑ a ∈ U, (a : ℝ) ≤ η * t * counting A x := by
      simpa only [hSlice, hAt] using (hmean : ∑ a ∈ slice A t, (a : ℝ) ≤ η * t * counting A t)
    have hUS : (∑ a ∈ U, (counting B (a + t) : ℝ)) ≤ (1 + 3 * η) * t := by
      have hcoef : (1 + η) ^ 2 ≤ 1 + 3 * η := by nlinarith only [mul_nonneg hη.le (sub_nonneg.2 hη1)]
      refine (mul_le_mul_iff_of_pos_left hApos).1 ?_
      calc (counting A x : ℝ) * ∑ a ∈ U, (counting B (a + t) : ℝ)
          = ∑ a ∈ U, (counting A x : ℝ) * counting B (a + t) := mul_sum _ _ _
        _ ≤ ∑ a ∈ U, (1 + η) * ((a : ℝ) + t) := sum_le_sum fun a ha => by
            have hax : a + t ≤ x := by have := le_star (mem_slice.1 ha); omega
            simpa only [counting_eq hax (by omega : t ≤ a + t), Nat.cast_add] using (hN (a + t) (hNt.trans (by omega : t ≤ a + t))).2
        _ = (1 + η) * ((∑ a ∈ U, (a : ℝ)) + (counting A x : ℝ) * t) := by
            rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, hcardU]
        _ ≤ (1 + η) * (η * t * counting A x + (counting A x : ℝ) * t) := mul_le_mul_of_nonneg_left (add_le_add hMeanU le_rfl) (by positivity)
        _ = (counting A x : ℝ) * ((1 + η) ^ 2 * t) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoef ht0.le) hApos.le
    have hD : ((U ×ˢ V).image fun p => (p.2 : ℤ) - p.1).card ≤ (∑ a ∈ U, counting B (a + t)) + (x - 2 * t) := by
      set L := fun a : ℕ => (slice B (a + t)).image fun b : ℕ => (b : ℤ) - a
      set T := Finset.Icc ((t : ℤ) + 1) ((x : ℤ) - t)
      have hsub : ((U ×ˢ V).image fun p => (p.2 : ℤ) - p.1) ⊆ U.biUnion L ∪ T := fun z hz => by
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.1 hz; obtain ⟨ha, hb⟩ := mem_product.1 hab
        obtain ⟨_, _, _⟩ := mem_slice.1 ha; obtain ⟨hbB, hb₁, hbx⟩ := mem_slice.1 hb
        by_cases h : (b : ℤ) - a ≤ t
        · exact mem_union_left _ (mem_biUnion.2 ⟨a, ha, mem_image.2 ⟨b, mem_slice.2 ⟨hbB, hb₁, by omega⟩, rfl⟩⟩)
        · exact mem_union_right _ (Finset.mem_Icc.2 (by omega))
      have hL : (U.biUnion L).card ≤ ∑ a ∈ U, counting B (a + t) :=
        card_biUnion_le.trans (sum_le_sum fun a _ => by rw [← slice_card]; exact card_image_le)
      have hT : T.card = x - 2 * t := by rw [Int.card_Icc]; omega
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hL hT.le))
    have hDb : (((U ×ˢ V).image fun p => (p.2 : ℤ) - p.1).card : ℝ) ≤ (x : ℝ) - (1 - 3 * η) * t := by
      have hh : (((U ×ˢ V).image fun p => (p.2 : ℤ) - p.1).card : ℝ) ≤ (((∑ a ∈ U, counting B (a + t)) + (x - 2 * t) : ℕ) : ℝ) := by exact_mod_cast hD
      simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_sub hx, Nat.cast_mul, Nat.cast_ofNat] at hh; linarith only [hh, hUS]
    have hEn := energy_excess U V; rw [hcardU, hcardV] at hEn
    have hm := mul_le_mul_of_nonneg_left hEx hApos.le
    have hKs : (K : ℝ) ≤ counting A x * K := by simpa using mul_le_mul_of_nonneg_right hA1 hK0
    have hc := mul_lt_mul_of_pos_right (by linarith : 4 * η < ε) ht0
    nlinarith only [hm, hEn, hDb, hWaste, hBmono, hKs, hloss', hc]
  · have hxt : (x : ℝ) ≤ 2 * t := by exact_mod_cast le_of_not_ge hx
    have hV := huniform (x - t) (Nat.sub_le x t); rw [Nat.cast_sub ht.2.2] at hV
    have hm := mul_le_mul_of_nonneg_left hWaste hApos.le
    have hxη := mul_le_mul_of_nonneg_left hxt hη.le
    have hKs := mul_nonneg hK0 hApos.le
    have hc := mul_lt_mul_of_pos_right (by linarith : 5 * η < ε) ht0
    nlinarith only [hm, hxη, hKs, hloss', (hN x (hNt.trans ht.2.2)).1, hV, hc]
