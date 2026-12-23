import OMAReductions.R_Erdos101_erdos_101_R4_H2_R4_H2_R3_H3_R1
import Mathlib

-- Credit: @longvvy
/-!
# Proof of `Erdos101.erdos_101.R4.H2.R4.H2.R3.H3.R1.H1`

By `NonCollinearFor 5 T`, every vertical line and every affine graph intersects `T`
in at most four points, so double counting incidences from `P` gives at least
`k^2 / 4 * |T|^2` four-point lines. Partitioning the distinct first coordinates of `T`
into `K` slabs of bounded size, any line hitting a slab twice charges an ordered pair
there, leaving at least `k^2 / 8 * |T|^2` transversal lines. Pigeonholing their four
slab indices and the slab index of a marked witness `w ∈ P` finishes the extraction.
-/

namespace Erdos101R4H1Proof

open EuclideanGeometry
open scoped Classical BigOperators

private lemma card_le_four_of_collinear {T S : Finset ℝ²}
    (h5 : NonCollinearFor 5 (T : Set ℝ²)) (hST : S ⊆ T) (hcol : Collinear ℝ (S : Set ℝ²)) :
    S.card ≤ 4 := by
  by_contra! hgt
  obtain ⟨A, hAS, hAcard⟩ := Finset.exists_subset_card_eq (by omega : 5 ≤ S.card)
  have hAT : (A : Set ℝ²) ⊆ (T : Set ℝ²) := fun _ hx => hST (hAS hx)
  have hAnc : (A : Set ℝ²).ncard = 5 := by
    rw [Set.ncard_coe_finset]
    exact hAcard
  exact h5 (A : Set ℝ²) hAT A.finite_toSet hAnc (hcol.subset (by exact_mod_cast hAS))

private lemma vertical_cap {T : Finset ℝ²} (h5 : NonCollinearFor 5 (T : Set ℝ²)) (x : ℝ) :
    (T.filter (fun q => q 0 = x)).card ≤ 4 := by
  apply card_le_four_of_collinear h5 (Finset.filter_subset _ _)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨!₂[x, 0], !₂[0, 1], fun q hq => ⟨q 1, ?_⟩⟩
  have hq0 : q 0 = x := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
  ext i
  fin_cases i
  · simp [hq0]
  · simp

private lemma line_cap {T : Finset ℝ²} (h5 : NonCollinearFor 5 (T : Set ℝ²)) (e : ℝ × ℝ) :
    (T.filter (fun q => q 1 - e.1 * q 0 = e.2)).card ≤ 4 := by
  apply card_le_four_of_collinear h5 (Finset.filter_subset _ _)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨!₂[0, e.2], !₂[1, e.1], fun q hq => ⟨q 0, ?_⟩⟩
  have hqe : q 1 - e.1 * q 0 = e.2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
  have hq1 : q 1 = q 0 * e.1 + e.2 := by linarith
  ext i
  fin_cases i
  · simp
  · simp [hq1]

private noncomputable def eOfPair (p : ℝ² × ℝ²) : ℝ × ℝ :=
  ((p.1 1 - p.2 1) / (p.1 0 - p.2 0),
    p.1 1 - ((p.1 1 - p.2 1) / (p.1 0 - p.2 0)) * p.1 0)

private lemma eq_eOfPair {u v : ℝ²} {e : ℝ × ℝ} (hne : u ≠ v)
    (hu : u 1 - e.1 * u 0 = e.2) (hv : v 1 - e.1 * v 0 = e.2) :
    e = eOfPair (u, v) := by
  have hx : u 0 ≠ v 0 := by
    intro h0
    apply hne
    rw [h0] at hu
    have h1 : u 1 = v 1 := by linarith
    ext i
    fin_cases i
    · exact h0
    · exact h1
  have hsub : u 0 - v 0 ≠ 0 := sub_ne_zero.mpr hx
  have he1 : e.1 = (u 1 - v 1) / (u 0 - v 0) := by
    field_simp [hsub]
    linarith
  have he2 : e.2 = u 1 - ((u 1 - v 1) / (u 0 - v 0)) * u 0 := by
    rw [← he1]
    linarith
  exact Prod.ext he1 he2

private lemma div_block_card_le {n K c : ℕ} (hK : 0 < K) :
    ((Finset.univ : Finset (Fin n)).filter (fun i => i.val * K / n = c)).card ≤ n / K + 1 := by
  by_cases hn : n = 0
  · subst hn
    simp
  let s := ((Finset.univ : Finset (Fin n)).filter (fun i => i.val * K / n = c)).image Fin.val
  have hcard : ((Finset.univ : Finset (Fin n)).filter (fun i => i.val * K / n = c)).card = s.card :=
    (Finset.card_image_of_injective _ Fin.val_injective).symm
  rw [hcard]
  by_cases hs : s.Nonempty
  · let m := s.min' hs
    have hm_mem : m ∈ s := Finset.min'_mem s hs
    have hsub : s ⊆ Finset.Ico m (m + (n / K + 1)) := by
      intro x hx
      have hmx : m ≤ x := Finset.min'_le s x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, hj, hjm⟩ := Finset.mem_image.mp hm_mem
      have hi_eq : i.val * K / n = c := (Finset.mem_filter.mp hi).2
      have hj_eq : j.val * K / n = c := (Finset.mem_filter.mp hj).2
      have hm_lo : c * n ≤ j.val * K := by
        rw [← hj_eq]
        exact Nat.div_mul_le_self _ n
      have hi_hi : i.val * K < (c + 1) * n := by
        rw [← hi_eq, add_mul, one_mul]
        exact Nat.lt_div_mul_add (Nat.pos_of_ne_zero hn)
      have hjm_le : j.val ≤ i.val := hjm.symm ▸ hmx
      have hdiff_mul : (i.val - j.val) * K < n := by
        rw [Nat.sub_mul]
        have : (c + 1) * n = c * n + n := by ring
        omega
      have hdiv_lt : i.val - j.val ≤ n / K := by
        by_contra! hbig
        have h1 : (n / K + 1) * K ≤ (i.val - j.val) * K := Nat.mul_le_mul_right K hbig
        have h2 : n < (n / K + 1) * K := by
          have := Nat.lt_div_mul_add (a := n) hK
          linarith
        omega
      exact Finset.mem_Ico.mpr ⟨hmx, by omega⟩
    exact (Finset.card_le_card hsub).trans (by simp)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp

theorem h1 : OMA.R_Erdos101_erdos_101_R4_H2_R4_H2_R3_H3_R1.H1 := by
  intro k hk
  let K : ℕ := Nat.ceil (1024 / k ^ 2) + 1
  have hKpos : 0 < K := Nat.succ_pos _
  have hKreal : 1024 / k ^ 2 ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  let c : ℝ := k ^ 2 / (32 * (K : ℝ) ^ 4)
  have hcpos : 0 < c := by positivity
  refine ⟨c, hcpos, 4 * K, ?_⟩
  intro T P hNT hPT h5 hkP hM
  let L : Finset (ℝ × ℝ) :=
    P.attach.biUnion (fun w =>
      (hM w.1 w.2).choose.image (fun m => (m, w.1 1 - m * w.1 0)))
  have hL_props : ∀ e ∈ L,
      4 ≤ (T.filter (fun q => q 1 - e.1 * q 0 = e.2)).card ∧
      ∃ w ∈ P, w 1 - e.1 * w 0 = e.2 := by
    intro e he
    obtain ⟨w, _, hew⟩ := Finset.mem_biUnion.mp he
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hew
    have hspec := (hM w.1 w.2).choose_spec
    refine ⟨?_, w.1, w.2, rfl⟩
    convert hspec.2 m hm using 2
    ext q
    simp only [Finset.mem_filter]
    constructor <;> rintro ⟨hq, heq⟩ <;> exact ⟨hq, by linarith⟩
  have hL_four : ∀ e ∈ L, (T.filter (fun q => q 1 - e.1 * q 0 = e.2)).card = 4 :=
    fun e he => le_antisymm (line_cap h5 e) (hL_props e he).1
  let inc (q : ℝ²) (e : ℝ × ℝ) : Prop := q 1 - e.1 * q 0 = e.2
  let pairs := (P ×ˢ L).filter (fun we => inc we.1 we.2)
  have hpairs_lb : k ^ 2 * (T.card : ℝ) ^ 2 ≤ pairs.card := by
    have hsum_w : (∑ w ∈ P, (L.filter (fun e => inc w e)).card) = pairs.card := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.card_filter]
    have hdeg_w : ∀ w ∈ P, k * (T.card : ℝ) ≤ (L.filter (fun e => inc w e)).card := by
      intro w hw
      have hspec := (hM w hw).choose_spec
      let f : ℝ → ℝ × ℝ := fun m => (m, w 1 - m * w 0)
      have hinj : Function.Injective f := fun a b hab => (Prod.mk.inj hab).1
      have himg_sub : ((hM w hw).choose).image f ⊆ L.filter (fun e => inc w e) := by
        intro e he
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp he
        refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨⟨w, hw⟩, Finset.mem_attach _ _,
          Finset.mem_image.mpr ⟨m, hm, rfl⟩⟩, rfl⟩
      have hcard_le : (hM w hw).choose.card ≤ (L.filter (fun e => inc w e)).card := by
        rw [← Finset.card_image_of_injective _ hinj]
        exact Finset.card_le_card himg_sub
      exact hspec.1.trans (by exact_mod_cast hcard_le)
    have h1 : (P.card : ℝ) * (k * T.card) ≤ pairs.card := by
      calc (P.card : ℝ) * (k * T.card)
          = ∑ _w ∈ P, (k * (T.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ w ∈ P, ((L.filter (fun e => inc w e)).card : ℝ) :=
            Finset.sum_le_sum fun w hw => hdeg_w w hw
        _ = pairs.card := by exact_mod_cast hsum_w
    calc k ^ 2 * (T.card : ℝ) ^ 2 = (k * T.card) * (k * T.card) := by ring
      _ ≤ (P.card : ℝ) * (k * T.card) := mul_le_mul_of_nonneg_right hkP (by positivity)
      _ ≤ pairs.card := h1
  have hL_lb : k ^ 2 / 4 * (T.card : ℝ) ^ 2 ≤ L.card := by
    have hsum_e : (∑ e ∈ L, (P.filter (fun w => inc w e)).card) = pairs.card := by
      rw [Finset.card_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.card_filter]
    have h1 : pairs.card ≤ 4 * L.card := by
      rw [← hsum_e]
      calc ∑ e ∈ L, (P.filter (fun w => inc w e)).card
          ≤ ∑ e ∈ L, (T.filter (fun q => inc q e)).card :=
            Finset.sum_le_sum fun e _ => Finset.card_le_card (Finset.filter_subset_filter _ hPT)
        _ = ∑ _e ∈ L, 4 := Finset.sum_congr rfl fun e he => hL_four e he
        _ = 4 * L.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have h1r : (pairs.card : ℝ) ≤ 4 * L.card := by exact_mod_cast h1
    linarith
  let xs : Finset ℝ := T.image (fun q => q 0)
  let m : ℕ := xs.card
  have hm_ub : m ≤ T.card := Finset.card_image_le
  have hm_lb : T.card ≤ 4 * m := by
    have hpart : T = xs.biUnion (fun x => T.filter (fun q => q 0 = x)) := by
      ext q
      simp only [Finset.mem_biUnion, Finset.mem_filter, xs, Finset.mem_image]
      constructor
      · intro hq
        exact ⟨q 0, ⟨q, hq, rfl⟩, hq, rfl⟩
      · rintro ⟨_, _, hq, _⟩
        exact hq
    calc T.card
        ≤ ∑ x ∈ xs, (T.filter (fun q => q 0 = x)).card := by
          conv_lhs => rw [hpart]
          exact Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ xs, 4 := Finset.sum_le_sum fun x _ => vertical_cap h5 x
      _ = 4 * m := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hm_ge : K ≤ m := by omega
  let emb : Fin m ↪o ℝ := xs.orderEmbOfFin rfl
  let S : Fin K → Finset ℝ² := fun r =>
    T.filter (fun q => ∃ i : Fin m, emb i = q 0 ∧ i.val * K / m = r.val)
  have hS_sub : ∀ r, S r ⊆ T := fun r => Finset.filter_subset _ _
  have hS_disj : ∀ r₁ r₂, r₁ ≠ r₂ → Disjoint (S r₁) (S r₂) := by
    intro r₁ r₂ hne
    rw [Finset.disjoint_left]
    intro q hq₁ hq₂
    obtain ⟨_, i, hi0, hir⟩ := Finset.mem_filter.mp hq₁
    obtain ⟨_, j, hj0, hjr⟩ := Finset.mem_filter.mp hq₂
    have hij : i = j := emb.injective (hi0.trans hj0.symm)
    subst hij
    apply hne
    ext
    omega
  have hS_ord : ∀ r₁ r₂, r₁ < r₂ → ∀ u ∈ S r₁, ∀ v ∈ S r₂, u 0 < v 0 := by
    intro r₁ r₂ hlt u hu v hv
    obtain ⟨_, i, hi0, hir⟩ := Finset.mem_filter.mp hu
    obtain ⟨_, j, hj0, hjr⟩ := Finset.mem_filter.mp hv
    have hij : i < j := by
      by_contra! hji
      have : j.val * K / m ≤ i.val * K / m := Nat.div_le_div_right (Nat.mul_le_mul_right K hji)
      omega
    rw [← hi0, ← hj0]
    exact emb.strictMono hij
  have hT_cov : ∀ q ∈ T, ∃ r : Fin K, q ∈ S r := by
    intro q hq
    have hq0 : q 0 ∈ xs := Finset.mem_image_of_mem _ hq
    let iso := xs.orderIsoOfFin rfl
    let i : Fin m := iso.symm ⟨q 0, hq0⟩
    have hi : emb i = q 0 := congrArg Subtype.val (iso.apply_symm_apply ⟨q 0, hq0⟩)
    have hr_lt : i.val * K / m < K := by
      apply Nat.div_lt_of_lt_mul
      rw [mul_comm i.val K, mul_comm m K]
      exact Nat.mul_lt_mul_of_pos_left i.isLt hKpos
    exact ⟨⟨i.val * K / m, hr_lt⟩, Finset.mem_filter.mpr ⟨hq, i, hi, rfl⟩⟩
  have hS_card : ∀ r : Fin K, (S r).card ≤ 4 * (m / K + 1) := by
    intro r
    let idxs := (Finset.univ : Finset (Fin m)).filter (fun i => i.val * K / m = r.val)
    have hsub : S r ⊆ idxs.biUnion (fun i => T.filter (fun q => q 0 = emb i)) := by
      intro q hq
      obtain ⟨hqT, i, hi0, hir⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hir⟩,
        Finset.mem_filter.mpr ⟨hqT, hi0.symm⟩⟩
    calc (S r).card
        ≤ (idxs.biUnion (fun i => T.filter (fun q => q 0 = emb i))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ i ∈ idxs, (T.filter (fun q => q 0 = emb i)).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ idxs, 4 := Finset.sum_le_sum fun i _ => vertical_cap h5 (emb i)
      _ = 4 * idxs.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 4 * (m / K + 1) := Nat.mul_le_mul_left 4 (div_block_card_le hKpos)
  let badL : Finset (ℝ × ℝ) :=
    L.filter (fun e => ∃ r : Fin K, 2 ≤ ((S r).filter (fun q => inc q e)).card)
  have hbadL_sub : badL ⊆ Finset.univ.biUnion (fun r : Fin K => (S r).offDiag.image eOfPair) := by
    intro e he
    obtain ⟨_, r, hr⟩ := Finset.mem_filter.mp he
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hr
    obtain ⟨huS, hue⟩ := Finset.mem_filter.mp hu
    obtain ⟨hvS, hve⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, Finset.mem_image.mpr
      ⟨(u, v), Finset.mem_offDiag.mpr ⟨huS, hvS, huv⟩, (eq_eOfPair huv hue hve).symm⟩⟩
  have hbadL_bound : (badL.card : ℝ) ≤ k ^ 2 / 8 * (T.card : ℝ) ^ 2 := by
    have h1 : badL.card ≤ ∑ r : Fin K, (S r).card ^ 2 := by
      calc badL.card
          ≤ (Finset.univ.biUnion (fun r : Fin K => (S r).offDiag.image eOfPair)).card :=
            Finset.card_le_card hbadL_sub
        _ ≤ ∑ r : Fin K, ((S r).offDiag.image eOfPair).card := Finset.card_biUnion_le
        _ ≤ ∑ r : Fin K, (S r).offDiag.card :=
            Finset.sum_le_sum fun r _ => Finset.card_image_le
        _ ≤ ∑ r : Fin K, (S r).card ^ 2 := by
            refine Finset.sum_le_sum fun r _ => ?_
            rw [Finset.offDiag_card, sq]
            exact Nat.sub_le _ _
    have h1r : (badL.card : ℝ) ≤ ∑ r : Fin K, ((S r).card : ℝ) ^ 2 := by exact_mod_cast h1
    have hSr_le : ∀ r : Fin K, ((S r).card : ℝ) ≤ 8 * ((T.card : ℝ) / K) := by
      intro r
      have hc := hS_card r
      have hmk : 1 ≤ m / K := Nat.div_pos hm_ge hKpos
      have hcr : ((S r).card : ℝ) ≤ 4 * (((m / K : ℕ) : ℝ) + 1) := by exact_mod_cast hc
      have hmdiv : ((m / K : ℕ) : ℝ) ≤ (m : ℝ) / K := Nat.cast_div_le
      have h1div : (1 : ℝ) ≤ (m : ℝ) / K := le_trans (by exact_mod_cast hmk) hmdiv
      have hmT : (m : ℝ) ≤ T.card := by exact_mod_cast hm_ub
      have hK_pos_r : (0 : ℝ) < K := by exact_mod_cast hKpos
      calc ((S r).card : ℝ)
          ≤ 4 * ((m : ℝ) / K + (m : ℝ) / K) := by linarith
        _ = 8 * ((m : ℝ) / K) := by ring
        _ ≤ 8 * ((T.card : ℝ) / K) := by gcongr
    have hK_pos_r : (0 : ℝ) < K := by exact_mod_cast hKpos
    have hsum_le : (badL.card : ℝ) ≤ (K : ℝ) * (8 * ((T.card : ℝ) / K)) ^ 2 := by
      calc (badL.card : ℝ)
          ≤ ∑ r : Fin K, ((S r).card : ℝ) ^ 2 := h1r
        _ ≤ ∑ _r : Fin K, (8 * ((T.card : ℝ) / K)) ^ 2 :=
            Finset.sum_le_sum fun r _ => pow_le_pow_left₀ (Nat.cast_nonneg _) (hSr_le r) 2
        _ = (K : ℝ) * (8 * ((T.card : ℝ) / K)) ^ 2 := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hsimp : (K : ℝ) * (8 * ((T.card : ℝ) / K)) ^ 2 = 64 / K * (T.card : ℝ) ^ 2 := by
      field_simp [hK_pos_r.ne']
      ring
    rw [hsimp] at hsum_le
    have h64K : 64 / (K : ℝ) ≤ k ^ 2 / 8 := by
      rw [div_le_iff₀ hK_pos_r]
      have := mul_le_mul_of_nonneg_left hKreal (show 0 ≤ k ^ 2 / 8 by positivity)
      have hcancel : k ^ 2 / 8 * (1024 / k ^ 2) = 128 := by
        field_simp [hk.ne']
        norm_num
      linarith
    have hfin : 64 / (K : ℝ) * (T.card : ℝ) ^ 2 ≤ k ^ 2 / 8 * (T.card : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right h64K (sq_nonneg _)
    exact hsum_le.trans hfin
  let L' := L \ badL
  have hL'_sub : L' ⊆ L := Finset.sdiff_subset
  have hL'_lb : k ^ 2 / 8 * (T.card : ℝ) ^ 2 ≤ L'.card := by
    have hle : L.card ≤ badL.card + L'.card := by
      have : L ⊆ badL ∪ L' := fun e he => by
        by_cases hb : e ∈ badL
        · exact Finset.mem_union_left _ hb
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨he, hb⟩)
      exact (Finset.card_le_card this).trans (Finset.card_union_le _ _)
    have hler : (L.card : ℝ) ≤ badL.card + L'.card := by exact_mod_cast hle
    linarith
  have hL'_hits : ∀ e ∈ L', ∀ r : Fin K, ((S r).filter (fun q => inc q e)).card ≤ 1 := by
    intro e he r
    by_contra! hgt
    exact (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mpr ⟨hL'_sub he, r, hgt⟩)
  let hits (e : ℝ × ℝ) : Finset (Fin K) :=
    Finset.univ.filter (fun r => ((S r).filter (fun q => inc q e)).Nonempty)
  have hhits_card : ∀ e ∈ L', (hits e).card = 4 := by
    intro e he
    have hpart : T.filter (fun q => inc q e) =
        (Finset.univ : Finset (Fin K)).biUnion (fun r => (S r).filter (fun q => inc q e)) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hqT, hqe⟩
        obtain ⟨r, hr⟩ := hT_cov q hqT
        exact ⟨r, hr, hqe⟩
      · rintro ⟨r, hr, hqe⟩
        exact ⟨hS_sub r hr, hqe⟩
    have hdisj_f : ∀ r₁ ∈ (Finset.univ : Finset (Fin K)), ∀ r₂ ∈ Finset.univ, r₁ ≠ r₂ →
        Disjoint ((S r₁).filter (fun q => inc q e)) ((S r₂).filter (fun q => inc q e)) :=
      fun r₁ _ r₂ _ hne => (hS_disj r₁ r₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hsum : (T.filter (fun q => inc q e)).card =
        ∑ r : Fin K, ((S r).filter (fun q => inc q e)).card := by
      rw [hpart, Finset.card_biUnion hdisj_f]
    have h4 : ∑ r : Fin K, ((S r).filter (fun q => inc q e)).card = 4 := by
      rw [← hsum]
      exact hL_four e (hL'_sub he)
    have hones : ∀ r : Fin K, ((S r).filter (fun q => inc q e)).card =
        if r ∈ hits e then 1 else 0 := by
      intro r
      split_ifs with h
      · exact le_antisymm (hL'_hits e he r) (Finset.card_pos.mpr (Finset.mem_filter.mp h).2)
      · rw [Finset.mem_filter] at h
        push Not at h
        exact Finset.card_eq_zero.mpr (h (Finset.mem_univ r))
    simp_rw [hones, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul,
      mul_one] at h4
    exact h4
  let tag (e : ℝ × ℝ) : (Fin 4 → Fin K) × Fin 4 :=
    if he : e ∈ L' then
      let iso := (hits e).orderIsoOfFin (hhits_card e he)
      if hw : ∃ j : Fin 4, ((P ∩ S (iso j).1).filter (fun w => inc w e)).Nonempty then
        (fun j => (iso j).1, hw.choose)
      else (fun j => (iso j).1, 0)
    else (fun _ => ⟨0, hKpos⟩, 0)
  have hsum_tags : ∑ t : (Fin 4 → Fin K) × Fin 4,
      (L'.filter (fun e => tag e = t)).card = L'.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      exact ⟨fun ⟨_, h⟩ => h.1, fun h => ⟨tag e, h, rfl⟩⟩
    · intro t₁ _ t₂ _ hne
      exact Finset.disjoint_left.mpr fun e h₁ h₂ =>
        hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  have hex_tag : ∃ t₀ : (Fin 4 → Fin K) × Fin 4,
      c * (T.card : ℝ) ^ 2 ≤ ((L'.filter (fun e => tag e = t₀)).card : ℝ) := by
    by_contra! hlt
    have hcard_univ : (Finset.univ : Finset ((Fin 4 → Fin K) × Fin 4)).card = 4 * K ^ 4 := by
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin,
        Finset.prod_const, mul_comm]
    have hsum_lt : (∑ t : (Fin 4 → Fin K) × Fin 4,
        ((L'.filter (fun e => tag e = t)).card : ℝ)) <
        (4 * (K : ℝ) ^ 4) * (c * (T.card : ℝ) ^ 2) := by
      calc ∑ t : (Fin 4 → Fin K) × Fin 4, ((L'.filter (fun e => tag e = t)).card : ℝ)
          < ∑ _t : (Fin 4 → Fin K) × Fin 4, (c * (T.card : ℝ) ^ 2) :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun t _ => hlt t
        _ = (4 * (K : ℝ) ^ 4) * (c * (T.card : ℝ) ^ 2) := by
            rw [Finset.sum_const, hcard_univ, nsmul_eq_mul]
            push_cast
            ring
    have hsum_eq : (∑ t : (Fin 4 → Fin K) × Fin 4,
        ((L'.filter (fun e => tag e = t)).card : ℝ)) = L'.card := by
      exact_mod_cast hsum_tags
    have hprod_eq : (4 * (K : ℝ) ^ 4) * (c * (T.card : ℝ) ^ 2) =
        k ^ 2 / 8 * (T.card : ℝ) ^ 2 := by
      dsimp only [c]
      have hK0 : (K : ℝ) ≠ 0 := by positivity
      field_simp [hK0]
      ring
    linarith
  obtain ⟨⟨r, i₀⟩, hE_lb⟩ := hex_tag
  let E := L'.filter (fun e => tag e = (r, i₀))
  have hTpos : 0 < T.card := lt_of_lt_of_le (by positivity) hNT
  have hTpos_r : (0 : ℝ) < T.card := by exact_mod_cast hTpos
  have hE_pos : 0 < E.card := by
    have : (0 : ℝ) < E.card := lt_of_lt_of_le (mul_pos hcpos (sq_pos_of_pos hTpos_r)) hE_lb
    exact_mod_cast this
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hE_pos
  have he₀_L' : e₀ ∈ L' := (Finset.mem_filter.mp he₀).1
  have he₀_tag : tag e₀ = (r, i₀) := (Finset.mem_filter.mp he₀).2
  have hr_mono : StrictMono r := by
    dsimp only [tag] at he₀_tag
    rw [dif_pos he₀_L'] at he₀_tag
    split_ifs at he₀_tag <;> cases he₀_tag
    · intro i j hij
      exact ((hits e₀).orderIsoOfFin (hhits_card e₀ he₀_L')).strictMono hij
    · intro i j hij
      exact ((hits e₀).orderIsoOfFin (hhits_card e₀ he₀_L')).strictMono hij
  let A : Fin 4 → Finset ℝ² := fun j => if j = i₀ then P ∩ S (r j) else S (r j)
  refine ⟨A, i₀, E, ?_, ?_, ?_, hE_lb, ?_⟩
  · intro j
    dsimp only [A]
    split_ifs
    · exact Finset.inter_subset_left.trans hPT
    · exact hS_sub (r j)
  · dsimp only [A]
    rw [if_pos rfl]
    exact Finset.inter_subset_left
  · intro j l hjl u hu v hv
    have huS : u ∈ S (r j) := by
      dsimp only [A] at hu
      split_ifs at hu
      · exact (Finset.mem_inter.mp hu).2
      · exact hu
    have hvS : v ∈ S (r l) := by
      dsimp only [A] at hv
      split_ifs at hv
      · exact (Finset.mem_inter.mp hv).2
      · exact hv
    exact hS_ord (r j) (r l) (hr_mono hjl) u huS v hvS
  · intro e he j
    obtain ⟨heL', htag⟩ := Finset.mem_filter.mp he
    obtain ⟨w, hwP, hwe⟩ := (hL_props e (hL'_sub heL')).2
    obtain ⟨r_w, hwr⟩ := hT_cov w (hPT hwP)
    have hrw_hits : r_w ∈ hits e := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ⟨w, Finset.mem_filter.mpr ⟨hwr, hwe⟩⟩⟩
    let iso := (hits e).orderIsoOfFin (hhits_card e heL')
    let j_w : Fin 4 := iso.symm ⟨r_w, hrw_hits⟩
    have hjw_val : (iso j_w).1 = r_w := congrArg Subtype.val (iso.apply_symm_apply ⟨r_w, hrw_hits⟩)
    have hex_w : ∃ j' : Fin 4, ((P ∩ S (iso j').1).filter (fun w => inc w e)).Nonempty :=
      ⟨j_w, ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hwP, hjw_val.symm ▸ hwr⟩, hwe⟩⟩⟩
    dsimp only [tag] at htag
    rw [dif_pos heL', dif_pos hex_w] at htag
    have hr_eq : (fun x => (iso x).1) = r := (Prod.mk.inj htag).1
    have hj_eq : hex_w.choose = i₀ := (Prod.mk.inj htag).2
    dsimp only [A]
    split_ifs with hji
    · subst hji
      obtain ⟨w', hw'⟩ := hex_w.choose_spec
      obtain ⟨hw'_int, hw'_inc⟩ := Finset.mem_filter.mp hw'
      refine ⟨w', ?_, hw'_inc⟩
      rw [← hr_eq, ← hj_eq]
      exact hw'_int
    · have hj_mem : (iso j).1 ∈ hits e := (iso j).2
      obtain ⟨q, hq⟩ := (Finset.mem_filter.mp hj_mem).2
      obtain ⟨hqS, hqinc⟩ := Finset.mem_filter.mp hq
      refine ⟨q, ?_, hqinc⟩
      rw [← hr_eq]
      exact hqS

end Erdos101R4H1Proof

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R4_H2_R3_H3_R1.H1 :=
  Erdos101R4H1Proof.h1
