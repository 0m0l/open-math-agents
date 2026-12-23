import FormalConjectures.ErdosProblems.«588»

open Erdos588 EuclideanGeometry Filter Asymptotics Finset
open scoped EuclideanGeometry

private def det3 (p q r : ℝ²) : ℝ := (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)

private lemma mem_span_pair {a b x : ℝ²} (hab : a ≠ b) :
    x ∈ affineSpan ℝ ({a, b} : Set ℝ²) ↔ ∃ t : ℝ, x = (1 - t) • a + t • b := by
  constructor
  · intro hx
    rcases (collinear_iff_of_mem (show a ∈ ({x, a, b} : Set ℝ²) by simp)).1
      ((collinear_insert_iff_of_mem_affineSpan hx).2 (collinear_pair ℝ a b)) with ⟨v, hv⟩
    rcases hv x (by simp) with ⟨rx, hrx⟩; rcases hv b (by simp) with ⟨rb, hrb⟩
    have hrb0 : rb ≠ 0 := fun h => hab (by simpa [h] using hrb.symm)
    refine ⟨rx / rb, ?_⟩; ext k
    have hx' := congrArg (· k) hrx; have hb' := congrArg (· k) hrb
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx' hb' ⊢
    field_simp; linear_combination rb * hx' - rx * hb'
  · rintro ⟨t, rfl⟩; simpa [AffineMap.lineMap_apply_module] using AffineMap.lineMap_mem_affineSpan_pair t a b

private lemma mem_span_det3 {a b c : ℝ²} (hab : a ≠ b) :
    c ∈ affineSpan ℝ ({a, b} : Set ℝ²) ↔ det3 a b c = 0 := by
  rw [mem_span_pair hab]
  constructor
  · rintro ⟨t, rfl⟩; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · intro hdet
    have hpos : 0 < (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 := by
      by_contra hle
      have h0 : (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 = 0 := le_antisymm (not_lt.1 hle) (by positivity)
      exact hab (by ext k; fin_cases k <;> simp <;> nlinarith)
    set d := (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2
    set t := ((c 0 - a 0) * (b 0 - a 0) + (c 1 - a 1) * (b 1 - a 1)) / d
    have ht : t * d = (c 0 - a 0) * (b 0 - a 0) + (c 1 - a 1) * (b 1 - a 1) := div_mul_cancel₀ _ hpos.ne'
    refine ⟨t, ?_⟩; ext k; fin_cases k <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      refine (mul_right_cancel₀ hpos.ne' ?_).symm; dsimp only [det3, d] at hdet ⊢
      first | linear_combination (b 0 - a 0) * ht + (b 1 - a 1) * hdet
            | linear_combination (b 1 - a 1) * ht - (b 0 - a 0) * hdet

private lemma coll_det3 {a b c : ℝ²} (hab : a ≠ b) : Collinear ℝ ({a, b, c} : Set ℝ²) ↔ det3 a b c = 0 := by
  constructor
  · intro hcol
    rcases (collinear_iff_of_mem (show a ∈ ({a, b, c} : Set ℝ²) by simp)).1 hcol with ⟨v, hv⟩
    rcases hv b (by simp) with ⟨rb, hrb⟩; rcases hv c (by simp) with ⟨rc, hrc⟩
    have h0b := congrArg (· 0) hrb; have h1b := congrArg (· 1) hrb
    have h0c := congrArg (· 0) hrc; have h1c := congrArg (· 1) hrc
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0b h1b h0c h1c
    dsimp [det3]; rw [h0b, h1b, h0c, h1c]; ring
  · intro hdet
    exact ((collinear_insert_iff_of_mem_affineSpan ((mem_span_det3 hab).2 hdet)).2 (collinear_pair ℝ a b)).subset
      fun _ hx => by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto

private lemma lines3_up {S : Set ℝ²} (hS : S.Finite) :
    (linesWithPointsFor 3 S).Finite ∧ (linesWithPointsFor 3 S).ncard * 6 ≤ S.ncard * (S.ncard - 1) := by
  classical
  let Sf := hS.toFinset
  have hSf : (Sf : Set ℝ²) = S := hS.coe_toFinset
  have hSf_c : Sf.card = S.ncard := by rw [← hSf, Set.ncard_coe_finset]
  have hL_fin : (linesWithPointsFor 3 S).Finite :=
    (Sf.offDiag.image fun pq => affineSpan ℝ ({pq.1, pq.2} : Set ℝ²)).finite_toSet.subset fun L hL => by
      rcases hL.1 with ⟨p, hp, q, hq, hpq, rfl⟩
      exact mem_coe.2 (mem_image.2 ⟨(p, q), mem_offDiag.2 ⟨by rwa [← mem_coe, hSf], by rwa [← mem_coe, hSf], hpq⟩, rfl⟩)
  refine ⟨hL_fin, ?_⟩
  let Lf := hL_fin.toFinset
  let prs (L : AffineSubspace ℝ ℝ²) := (Sf.filter (· ∈ L)).offDiag
  have hcard : ∀ L ∈ Lf, (prs L).card = 6 := fun L hL => by
    have h3 : (Sf.filter (· ∈ L)).card = 3 := by
      rw [← Set.ncard_coe_finset, show ((Sf.filter (· ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S by ext p; simp [Sf, and_comm]]
      exact (hL_fin.mem_toFinset.1 hL).2
    simp [prs, offDiag_card, h3]
  have spEq {a b p q : ℝ²} (hab : a ≠ b) (hpq : p ≠ q) (hp : p ∈ affineSpan ℝ ({a, b} : Set ℝ²)) (hq : q ∈ affineSpan ℝ ({a, b} : Set ℝ²)) :
      affineSpan ℝ ({p, q} : Set ℝ²) = affineSpan ℝ ({a, b} : Set ℝ²) := by
    refine le_antisymm (affineSpan_le.2 (by rintro _ (rfl | rfl) <;> assumption)) ?_
    rcases (mem_span_pair hab).1 hp with ⟨t1, rfl⟩; rcases (mem_span_pair hab).1 hq with ⟨t2, rfl⟩
    have h12 : t2 - t1 ≠ 0 := fun h => hpq (by rw [show t1 = t2 by linarith])
    refine affineSpan_le.2 ?_; rintro _ (rfl | rfl)
    · exact (mem_span_pair hpq).2 ⟨-t1 / (t2 - t1), by ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp; ring⟩
    · exact (mem_span_pair hpq).2 ⟨(1 - t1) / (t2 - t1), by ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp; ring⟩
  have hdisj : (Lf : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint prs := fun L1 h1 L2 h2 hne =>
    disjoint_left.2 fun pq hp1 hp2 => by
      rcases mem_offDiag.1 hp1 with ⟨h1a, h1b, hpq⟩; rcases mem_offDiag.1 hp2 with ⟨h2a, h2b, _⟩
      rcases (hL_fin.mem_toFinset.1 h1).1 with ⟨a1, _, b1, _, hab1, rfl⟩
      rcases (hL_fin.mem_toFinset.1 h2).1 with ⟨a2, _, b2, _, hab2, rfl⟩
      exact hne ((spEq hab1 hpq (mem_filter.1 h1a).2 (mem_filter.1 h1b).2).symm.trans
        (spEq hab2 hpq (mem_filter.1 h2a).2 (mem_filter.1 h2b).2))
  have hle : Lf.card * 6 ≤ Sf.offDiag.card := by
    calc Lf.card * 6 = ∑ _ ∈ Lf, 6 := by simp
      _ = ∑ L ∈ Lf, (prs L).card := (sum_congr rfl hcard).symm
      _ = (Lf.biUnion prs).card := (card_biUnion hdisj).symm
      _ ≤ Sf.offDiag.card := card_le_card fun pq hpq => by
          rcases mem_biUnion.1 hpq with ⟨_, _, hm⟩; rcases mem_offDiag.1 hm with ⟨ha, hb, hne⟩
          exact mem_offDiag.2 ⟨(mem_filter.1 ha).1, (mem_filter.1 hb).1, hne⟩
  rw [offDiag_card, hSf_c, show Lf.card = (linesWithPointsFor 3 S).ncard by rw [← Set.ncard_coe_finset, hL_fin.coe_toFinset]] at hle
  rw [Nat.mul_sub_left_distrib, mul_one]; exact hle

private noncomputable def cPt (t : ℝ) : ℝ² := WithLp.toLp 2 ![t, t / (t ^ 2 + 1)]
private lemma cPt_inj : Function.Injective cPt := fun _ _ h => congrArg (· 0) h

private lemma coll_cPt {t1 t2 t3 : ℝ} (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h23 : t2 ≠ t3) :
    Collinear ℝ ({cPt t1, cPt t2, cPt t3} : Set ℝ²) ↔ t1 + t2 + t3 = t1 * t2 * t3 := by
  rw [coll_det3 (cPt_inj.ne h12)]
  have h1 : t1 ^ 2 + 1 ≠ 0 := by positivity
  have h2 : t2 ^ 2 + 1 ≠ 0 := by positivity
  have h3 : t3 ^ 2 + 1 ≠ 0 := by positivity
  have hid : (t1 ^ 2 + 1) * (t2 ^ 2 + 1) * (t3 ^ 2 + 1) * det3 (cPt t1) (cPt t2) (cPt t3) =
      (t2 - t1) * (t3 - t1) * (t3 - t2) * (t1 * t2 * t3 - t1 - t2 - t3) := by
    simp only [det3, cPt, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    field_simp; ring
  have hpos : (t1 ^ 2 + 1) * (t2 ^ 2 + 1) * (t3 ^ 2 + 1) ≠ 0 := by positivity
  have hdiff : (t2 - t1) * (t3 - t1) * (t3 - t2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.2 h12.symm) (sub_ne_zero.2 h13.symm)) (sub_ne_zero.2 h23.symm)
  constructor
  · intro h; rw [h, mul_zero] at hid; linarith [(mul_eq_zero.1 hid.symm).resolve_left hdiff]
  · intro h; rw [show t1 * t2 * t3 - t1 - t2 - t3 = 0 by linarith, mul_zero] at hid; exact (mul_eq_zero.1 hid).resolve_left hpos

private lemma numLines_lo {n : ℕ} (hn : 4 ≤ n) :
    (if Odd n then n else n - 1) ^ 2 ≤ 6 * numLinesWithPointsMax 3 n + 3 * (if Odd n then n else n - 1) := by
  classical
  set m := if Odd n then n else n - 1
  have hm_odd : Odd m := by
    by_cases h : Odd n
    · simp [m, h]
    · rcases Nat.not_odd_iff_even.1 h with ⟨k, hk⟩; exact ⟨k - 1, by simp only [m, if_neg h]; omega⟩
  have : NeZero m := ⟨by rcases hm_odd with ⟨r, hr⟩; omega⟩
  have cos_ne (k : ℕ) : Real.cos ((k : ℝ) * Real.pi / m) ≠ 0 := by
    rcases hm_odd with ⟨r, hr⟩; intro h0; rcases Real.cos_eq_zero_iff.1 h0 with ⟨z, hz⟩
    have hpi := Real.pi_ne_zero; have hmr : (2 * (r : ℝ) + 1) ≠ 0 := by positivity
    have hz' : (k : ℝ) * Real.pi / (2 * (r : ℝ) + 1) = (2 * (z : ℝ) + 1) * Real.pi / 2 := by simpa [hr] using hz
    field_simp at hz'
    have : (k : ℤ) * 2 = (2 * (r : ℤ) + 1) * (2 * z + 1) := by exact_mod_cast hz'
    have : (2 * (r : ℤ) + 1) * (2 * z + 1) = 2 * (2 * (r : ℤ) * z + r + z) + 1 := by ring
    omega
  let tval (k : ZMod m) : ℝ := Real.tan ((k.val : ℝ) * Real.pi / m)
  have htan_inj : Function.Injective tval := by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
    have hlt {a b : ZMod m} (hab : a.val < b.val) (heq : tval a = tval b) : False := by
      dsimp only [tval] at heq
      rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, div_eq_div_iff (cos_ne a.val) (cos_ne b.val)] at heq
      have hsin : Real.sin (((b.val : ℝ) - a.val) * Real.pi / m) = 0 := by
        rw [show ((b.val : ℝ) - a.val) * Real.pi / m = b.val * Real.pi / m - a.val * Real.pi / m by ring, Real.sin_sub]; linarith
      have hba : (0 : ℝ) < (b.val : ℝ) - a.val := sub_pos.2 (Nat.cast_lt.2 hab)
      have hlt_pi : ((b.val : ℝ) - a.val) * Real.pi / m < Real.pi := by
        rw [div_lt_iff₀ hm_pos]; have : (b.val : ℝ) < m := Nat.cast_lt.2 (ZMod.val_lt b)
        nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) a.val]
      exact (Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos hba Real.pi_pos) hm_pos) hlt_pi).ne' hsin
    intro i j hij; by_contra hne
    rcases lt_or_gt_of_ne fun h => hne (ZMod.val_injective m h) with h | h
    · exact hlt h hij
    · exact hlt h hij.symm
  let pt (k : ZMod m) : ℝ² := cPt (tval k)
  have hpt_inj : Function.Injective pt := cPt_inj.comp htan_inj
  let S₀ := (univ : Finset (ZMod m)).image pt
  have hS₀_c : S₀.card = m := by rw [card_image_of_injective _ hpt_inj, card_univ, ZMod.card]
  have hex : ∃ S : Finset ℝ², S.card = n ∧ (S₀ : Set ℝ²) ⊆ (S : Set ℝ²) ∧ (S : Set ℝ²) ⊆ Set.range cPt := by
    by_cases h : Odd n
    · exact ⟨S₀, by simp [hS₀_c, m, h], subset_rfl, fun _ hp => by rcases mem_image.1 (mem_coe.1 hp) with ⟨k, _, rfl⟩; exact ⟨tval k, rfl⟩⟩
    · have hne : (univ : Finset (ZMod m)).Nonempty := ⟨0, mem_univ _⟩
      let tstar := (univ.image tval).max' (hne.image tval) + 1
      have hnm : cPt tstar ∉ S₀ := fun hm => by
        rcases mem_image.1 hm with ⟨k, _, hk⟩
        linarith [le_max' (univ.image tval) _ (mem_image_of_mem tval (mem_univ k)), cPt_inj hk]
      refine ⟨insert (cPt tstar) S₀, by rw [card_insert_of_notMem hnm, hS₀_c]; simp only [m, if_neg h]; omega,
        coe_subset.2 (subset_insert _ _), fun _ hp => ?_⟩
      rcases mem_insert.1 (mem_coe.1 hp) with rfl | h0
      · exact ⟨tstar, rfl⟩
      · rcases mem_image.1 h0 with ⟨k, _, rfl⟩; exact ⟨tval k, rfl⟩
  rcases hex with ⟨S, hS_c, hS₀_sub, hS_rng⟩
  have hS_nc : NonCollinearFor 4 (S : Set ℝ²) := fun A hAS hAfin hAcard hcol => by
    have h4 : hAfin.toFinset.card = 4 := by rw [← Set.ncard_coe_finset, hAfin.coe_toFinset, hAcard]
    rcases card_eq_succ.1 h4 with ⟨p1, A1, hp1, hA_eq, h1⟩
    rcases card_eq_succ.1 h1 with ⟨p2, A2, hp2, rfl, h2⟩
    rcases card_eq_succ.1 h2 with ⟨p3, A3, hp3, rfl, h3⟩
    rcases card_eq_one.1 h3 with ⟨p4, rfl⟩
    simp only [mem_insert, mem_singleton, not_or] at hp1 hp2 hp3
    have hmem (p : ℝ²) (hp : p ∈ ({p1, p2, p3, p4} : Set ℝ²)) : p ∈ A := by rw [← hAfin.coe_toFinset, ← hA_eq]; simpa using hp
    rcases hS_rng (hAS (hmem p1 (by simp))) with ⟨t1, rfl⟩
    rcases hS_rng (hAS (hmem p2 (by simp))) with ⟨t2, rfl⟩
    rcases hS_rng (hAS (hmem p3 (by simp))) with ⟨t3, rfl⟩
    rcases hS_rng (hAS (hmem p4 (by simp))) with ⟨t4, rfl⟩
    have h12 : t1 ≠ t2 := fun h => hp1.1 (h ▸ rfl); have h13 : t1 ≠ t3 := fun h => hp1.2.1 (h ▸ rfl)
    have h14 : t1 ≠ t4 := fun h => hp1.2.2 (h ▸ rfl); have h23 : t2 ≠ t3 := fun h => hp2.1 (h ▸ rfl)
    have h24 : t2 ≠ t4 := fun h => hp2.2 (h ▸ rfl); have h34 : t3 ≠ t4 := fun h => hp3 (h ▸ rfl)
    have hc123 := (coll_cPt h12 h13 h23).1 (hcol.subset fun x hx => hmem x (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto))
    have hc124 := (coll_cPt h12 h14 h24).1 (hcol.subset fun x hx => hmem x (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto))
    have hc134 := (coll_cPt h13 h14 h34).1 (hcol.subset fun x hx => hmem x (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto))
    have hm12 : t1 * t2 = 1 := by linarith [(mul_eq_zero.1 (show (t3 - t4) * (1 - t1 * t2) = 0 by linarith)).resolve_left (sub_ne_zero.2 h34)]
    have hm13 : t1 * t3 = 1 := by linarith [(mul_eq_zero.1 (show (t2 - t4) * (1 - t1 * t3) = 0 by linarith)).resolve_left (sub_ne_zero.2 h24)]
    exact h23 (mul_left_cancel₀ (fun h => by rw [h, zero_mul] at hm12; norm_num at hm12) (hm12.trans hm13.symm))
  let Triples := (powersetCard 3 (univ : Finset (ZMod m))).filter fun T => ∑ x ∈ T, x = 0
  have hline : ∀ T ∈ Triples, ∃ L ∈ linesWithPointsFor 3 (S : Set ℝ²), (L : Set ℝ²) ∩ S = (T.image pt : Set ℝ²) := fun T hT => by
    rcases mem_filter.1 hT with ⟨hTp, hTsum⟩
    rcases card_eq_succ.1 (mem_powersetCard.1 hTp).2 with ⟨i, T1, hi, rfl, h1⟩
    rcases card_eq_succ.1 h1 with ⟨j, T2, hj, rfl, h2⟩
    rcases card_eq_one.1 h2 with ⟨k, rfl⟩
    simp only [mem_insert, mem_singleton, not_or] at hi hj
    have hij := hi.1; have hik := hi.2; have hjk := hj
    rw [sum_insert (by simp [hij, hik]), sum_insert (by simp [hjk]), sum_singleton] at hTsum
    have hdvd : m ∣ i.val + j.val + k.val := (ZMod.natCast_eq_zero_iff _ m).1 (by push_cast; simp only [ZMod.natCast_zmod_val]; rw [add_assoc]; exact hTsum)
    have htan3 : tval i + tval j + tval k = tval i * tval j * tval k := by
      have hm_ne : (m : ℝ) ≠ 0 := by rcases hm_odd with ⟨r, hr⟩; rw [hr]; positivity
      set α := (i.val : ℝ) * Real.pi / m; set β := (j.val : ℝ) * Real.pi / m; set γ := (k.val : ℝ) * Real.pi / m
      rcases hdvd with ⟨q, hq⟩
      have hca : Real.cos α ≠ 0 := cos_ne i.val; have hcb : Real.cos β ≠ 0 := cos_ne j.val; have hcg : Real.cos γ ≠ 0 := cos_ne k.val
      have hqr : (i.val : ℝ) + j.val + k.val = m * q := by exact_mod_cast hq
      have hsum : α + β + γ = (q : ℝ) * Real.pi := by dsimp [α, β, γ]; field_simp; linear_combination hqr
      have hsin0 : Real.sin (α + β + γ) = 0 := by rw [hsum, Real.sin_nat_mul_pi]
      rw [Real.sin_add, Real.sin_add, Real.cos_add] at hsin0
      change Real.tan α + Real.tan β + Real.tan γ = Real.tan α * Real.tan β * Real.tan γ
      rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]; field_simp; linarith
    have hcol : Collinear ℝ ({pt i, pt j, pt k} : Set ℝ²) := (coll_cPt (htan_inj.ne hij) (htan_inj.ne hik) (htan_inj.ne hjk)).2 htan3
    have hpij : pt i ≠ pt j := hpt_inj.ne hij
    let L := affineSpan ℝ ({pt i, pt j} : Set ℝ²)
    have hpiL : pt i ∈ L := subset_affineSpan ℝ _ (by simp)
    have hpjL : pt j ∈ L := subset_affineSpan ℝ _ (by simp)
    have hpkL : pt k ∈ L := (mem_span_det3 hpij).2 ((coll_det3 hpij).1 hcol)
    have hpiS : pt i ∈ (S : Set ℝ²) := hS₀_sub (mem_coe.2 (mem_image_of_mem pt (mem_univ i)))
    have hpjS : pt j ∈ (S : Set ℝ²) := hS₀_sub (mem_coe.2 (mem_image_of_mem pt (mem_univ j)))
    have hpkS : pt k ∈ (S : Set ℝ²) := hS₀_sub (mem_coe.2 (mem_image_of_mem pt (mem_univ k)))
    have hinter : (L : Set ℝ²) ∩ S = ((({i, j, k} : Finset (ZMod m)).image pt) : Set ℝ²) := by
      ext p; constructor
      · rintro ⟨hpL, hpS⟩; by_contra hnot
        simp only [coe_image, coe_insert, coe_singleton, Set.image_insert_eq, Set.image_singleton,
          Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
        let A : Finset ℝ² := {p, pt i, pt j, pt k}
        have hA4 : (A : Set ℝ²).ncard = 4 := by rw [Set.ncard_coe_finset]; simp [A, hnot.1, hnot.2.1, hnot.2.2, hpij, hpt_inj.ne hik, hpt_inj.ne hjk]
        have hcolL : Collinear ℝ (L : Set ℝ²) := (collinear_iff_of_mem hpiL).2 ⟨pt j - pt i, fun x hx => by
          rcases (mem_span_pair hpij).1 hx with ⟨t, rfl⟩
          exact ⟨t, by ext r; simp only [vadd_eq_add, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring⟩⟩
        exact hS_nc A (fun _ hx => by simp only [A, coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption)
          A.finite_toSet hA4 (hcolL.subset fun _ hx => by simp only [A, coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption)
      · intro hp; simp only [coe_image, coe_insert, coe_singleton, Set.image_insert_eq, Set.image_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl | rfl <;> exact ⟨by assumption, by assumption⟩
    refine ⟨L, ⟨⟨pt i, hpiS, pt j, hpjS, hpij, rfl⟩, ?_⟩, hinter⟩
    rw [hinter, Set.ncard_coe_finset, card_image_of_injective _ hpt_inj]; simp [hij, hik, hjk]
  choose fL hfL_m hfL_i using hline
  have hL_fin := (lines3_up S.finite_toSet).1
  let g (T : Finset (ZMod m)) := if h : T ∈ Triples then fL T h else ⊤
  have hTriples_le : Triples.card ≤ (linesWithPointsFor 3 (S : Set ℝ²)).ncard := by
    have hinj : Set.InjOn g (Triples : Set (Finset (ZMod m))) := fun T1 h1 T2 h2 hEq => by
      have h1' := mem_coe.1 h1; have h2' := mem_coe.1 h2
      simp only [g, dif_pos h1', dif_pos h2'] at hEq
      have himg : T1.image pt = T2.image pt := coe_injective (by rw [← hfL_i T1 h1', hEq, hfL_i T2 h2'])
      ext x; have hx : pt x ∈ T1.image pt ↔ pt x ∈ T2.image pt := by rw [himg]
      simpa [mem_image, hpt_inj.eq_iff] using hx
    calc Triples.card = (Triples.image g).card := (card_image_of_injOn hinj).symm
      _ ≤ hL_fin.toFinset.card := card_le_card fun _ hL => by
          rcases mem_image.1 hL with ⟨T, hT, rfl⟩; exact hL_fin.mem_toFinset.2 (by simpa [g, dif_pos hT] using hfL_m T hT)
      _ = (linesWithPointsFor 3 (S : Set ℝ²)).ncard := by rw [← Set.ncard_coe_finset, hL_fin.coe_toFinset]
  have hS_le : (linesWithPointsFor 3 (S : Set ℝ²)).ncard ≤ numLinesWithPointsMax 3 n :=
    le_csSup ⟨n * (n - 1) / 6, by rintro _ ⟨S', rfl, hf, -, rfl⟩; exact (Nat.le_div_iff_mul_le (by decide)).2 (lines3_up hf).2⟩
      ⟨S, by rw [Set.ncard_coe_finset, hS_c], S.finite_toSet, hS_nc, rfl⟩
  let thr (p : ZMod m × ZMod m) : ZMod m := -(p.1 + p.2)
  let b1 := (univ : Finset (ZMod m × ZMod m)).filter fun p => p.1 = p.2
  let b2 := (univ : Finset (ZMod m × ZMod m)).filter fun p => p.1 = thr p
  let b3 := (univ : Finset (ZMod m × ZMod m)).filter fun p => p.2 = thr p
  let Good := (univ : Finset (ZMod m × ZMod m)).filter fun p => p.1 ≠ p.2 ∧ p.1 ≠ thr p ∧ p.2 ≠ thr p
  have hb1 : b1.card ≤ m := (card_le_card (t := univ.image fun x : ZMod m => (x, x)) fun p hp =>
    mem_image.2 ⟨p.1, mem_univ _, Prod.ext rfl (mem_filter.1 hp).2⟩).trans (card_image_le.trans (by simp))
  have hb2 : b2.card ≤ m := (card_le_card (t := univ.image fun x : ZMod m => (x, -(2 * x))) fun p hp =>
    mem_image.2 ⟨p.1, mem_univ _, Prod.ext rfl (by
      have h : p.1 = -(p.1 + p.2) := (mem_filter.1 hp).2
      calc -(2 * p.1) = -(p.1 + p.1) := by ring
        _ = -(p.1 + -(p.1 + p.2)) := by rw [← h]
        _ = p.2 := by ring)⟩).trans (card_image_le.trans (by simp))
  have hb3 : b3.card ≤ m := (card_le_card (t := univ.image fun x : ZMod m => (-(2 * x), x)) fun p hp =>
    mem_image.2 ⟨p.2, mem_univ _, Prod.ext (by
      have h : p.2 = -(p.1 + p.2) := (mem_filter.1 hp).2
      calc -(2 * p.2) = -(p.2 + p.2) := by ring
        _ = -(p.2 + -(p.1 + p.2)) := by rw [← h]
        _ = p.1 := by ring) rfl⟩).trans (card_image_le.trans (by simp))
  have hG : m ^ 2 ≤ Good.card + 3 * m := by
    have hu : (univ : Finset (ZMod m × ZMod m)).card = m ^ 2 := by simp [sq]
    have hcov : (univ : Finset (ZMod m × ZMod m)) ⊆ Good ∪ b1 ∪ b2 ∪ b3 := fun _ _ => by
      simp only [mem_union, Good, b1, b2, b3, mem_filter, mem_univ, true_and]; tauto
    have := (card_le_card hcov).trans ((card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))
    omega
  let toT (p : ZMod m × ZMod m) : Finset (ZMod m) := {p.1, p.2, thr p}
  have hGle : Good.card ≤ 6 * Triples.card := calc
    Good.card = ∑ T ∈ Triples, (Good.filter fun p => toT p = T).card := card_eq_sum_card_fiberwise fun p hp => by
        rcases (mem_filter.1 hp).2 with ⟨h12, h13, h23⟩
        refine mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, by simp [toT, h12, h13, h23]⟩, ?_⟩
        simp only [toT]; rw [sum_insert (by simp [h12, h13]), sum_insert (by simp [h23]), sum_singleton]; dsimp [thr]; ring
    _ ≤ ∑ _ ∈ Triples, 6 := sum_le_sum fun T hT =>
        (card_le_card (t := T.offDiag) fun p hp => by
          rcases mem_filter.1 hp with ⟨hpG, rfl⟩; exact mem_offDiag.2 ⟨by simp [toT], by simp [toT], (mem_filter.1 hpG).2.1⟩).trans
          (by simp [offDiag_card, (mem_powersetCard.1 (mem_filter.1 hT).1).2])
    _ = 6 * Triples.card := by simp [mul_comm]
  have hle : Triples.card ≤ numLinesWithPointsMax 3 n := hTriples_le.trans hS_le
  omega

theorem OMA.solution : type_of% @Erdos588.erdos_588.variants.sylvester := by
  rw [isBigO_iff]; refine ⟨1, eventually_atTop.2 ⟨4, fun n hn => ?_⟩⟩
  have hup : numLinesWithPointsMax 3 n * 6 ≤ n * (n - 1) := by
    rw [numLinesWithPointsMax]
    set T := {((linesWithPointsFor 3 S).ncard) | (S : Set ℝ²) (_ : S.ncard = n) (_ : S.Finite) (_ : NonCollinearFor 4 S)}
    have hle : sSup T ≤ n * (n - 1) / 6 := by
      by_cases hne : T.Nonempty
      · exact csSup_le hne (by rintro _ ⟨S, rfl, hf, -, rfl⟩; exact (Nat.le_div_iff_mul_le (by decide)).2 (lines3_up hf).2)
      · rw [Set.not_nonempty_iff_eq_empty.1 hne, csSup_empty]; exact Nat.zero_le _
    exact (Nat.mul_le_mul_right 6 hle).trans (Nat.div_mul_le_self _ 6)
  have hup_r : (numLinesWithPointsMax 3 n : ℝ) * 6 ≤ (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hup
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hup_r
  have hn_r : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hlo : (n : ℝ) ^ 2 / 6 - (n : ℝ) ≤ (numLinesWithPointsMax 3 n : ℝ) := by
    have hlow := numLines_lo hn
    by_cases hodd : Odd n
    · simp only [if_pos hodd] at hlow
      have : (n : ℝ) ^ 2 ≤ 6 * (numLinesWithPointsMax 3 n : ℝ) + 3 * n := by exact_mod_cast hlow
      linarith
    · simp only [if_neg hodd] at hlow
      have hlow_r : ((n - 1 : ℕ) : ℝ) ^ 2 ≤ 6 * (numLinesWithPointsMax 3 n : ℝ) + 3 * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hlow
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hlow_r; nlinarith
  rw [one_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Nat.cast_nonneg n), abs_le]
  exact ⟨by linarith, by nlinarith⟩
