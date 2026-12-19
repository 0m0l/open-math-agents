import OMAStatements.S_oeis_a330996

/-!
# Monotonicity of p(n) / q(n) for n > 5 (OEIS A330996)

We prove Gus Wiseman's conjecture (OEIS A330996): for every integer `n > 5`, the ratio
`p(n) / q(n)` of the partition count `p(n) = A000041(n)` to the strict partition count
`q(n) = A000009(n)` satisfies `p(n) / q(n) <= p(n + 1) / q(n + 1)`.

## Proof outline

1. Euler's pentagonal number theorem via Franklin's sign-reversing involution on distinct
   partitions yields the pentagonal recurrences for both `p(n)` and `q(n)`.
2. For `5 < n < 640`, exact base-`2^96` Kronecker power-series multiplication verifies the
   truncated Euler recurrence identities and `p(n) * q(n + 1) <= p(n + 1) * q(n)`.
3. For `n >= 640`, Poisson summation gives Dedekind's modular transformation for Euler's
   product `E(exp(-w))` (`Re w > 0`). Explicit saddle-point integration on the Cauchy
   circles `r = exp(-pi / sqrt(12 n))` and `r = exp(-pi / sqrt(6 n))`, paired with
   logarithmic minor-arc estimates, separates the consecutive-term ratios via
   `q(n + 1) / q(n) <= 1 + 27 / (25 * sqrt n) <= p(n + 1) / p(n)`.
-/

open scoped BigOperators
open Finset Complex Real MeasureTheory

namespace OeisA330996

private abbrev pNat (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)
private abbrev qNat (m : ℕ) : ℕ := (Nat.Partition.distincts m).card

/-! ### Section 1: Euler's pentagonal number theorem via Franklin's involution -/

private def pent (m : ℤ) : ℕ := (m * (3 * m - 1) / 2).toNat

private def pentPos (k : ℕ) : ℕ := k * (3 * k - 1) / 2
private def pentNeg (k : ℕ) : ℕ := k * (3 * k + 1) / 2

private lemma pent_ofNat (k : ℕ) : pent (k : ℤ) = pentPos k := by
  unfold pent pentPos
  rcases k with _ | k
  · simp
  · have hnn : (0 : ℤ) ≤ ((k : ℤ) + 1) * (3 * ((k : ℤ) + 1) - 1) := by nlinarith
    zify [show 1 ≤ 3 * (k + 1) by omega]
    exact Int.toNat_of_nonneg (Int.ediv_nonneg hnn (by norm_num))

private lemma pent_neg_ofNat (k : ℕ) : pent (-(k : ℤ)) = pentNeg k := by
  unfold pent pentNeg
  have heq : -(k : ℤ) * (3 * -(k : ℤ) - 1) = (k : ℤ) * (3 * (k : ℤ) + 1) := by ring
  rw [heq]
  have hnn : (0 : ℤ) ≤ (k : ℤ) * (3 * (k : ℤ) + 1) := by positivity
  zify
  rw [Int.toNat_of_nonneg (Int.ediv_nonneg hnn (by norm_num))]

private lemma pentPos_strict (k : ℕ) (hk : 1 ≤ k) : pentPos k < pentNeg k := by
  unfold pentPos pentNeg
  have h1 : Even (k * (3 * k - 1)) := by
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨j * (3 * (j + j) - 1), by ring⟩
    · refine ⟨(2 * j + 1) * (3 * j + 1), ?_⟩
      have : 3 * (2 * j + 1) - 1 = 2 * (3 * j + 1) := by omega
      rw [this]; ring
  have h2 : Even (k * (3 * k + 1)) := by
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨j * (3 * (j + j) + 1), by ring⟩
    · exact ⟨(2 * j + 1) * (3 * j + 2), by ring⟩
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  have hlt : k * (3 * k - 1) < k * (3 * k + 1) :=
    Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  omega

private lemma pentNeg_lt_succ (k : ℕ) : pentNeg k < pentPos (k + 1) := by
  unfold pentNeg pentPos
  have h2 : Even (k * (3 * k + 1)) := by
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨j * (3 * (j + j) + 1), by ring⟩
    · exact ⟨(2 * j + 1) * (3 * j + 2), by ring⟩
  have h3 : Even ((k + 1) * (3 * (k + 1) - 1)) := by
    rcases Nat.even_or_odd (k + 1) with ⟨j, hj⟩ | ⟨j, hj⟩
    · rw [hj]; exact ⟨j * (3 * (j + j) - 1), by ring⟩
    · rw [hj]; refine ⟨(2 * j + 1) * (3 * j + 1), ?_⟩
      have : 3 * (2 * j + 1) - 1 = 2 * (3 * j + 1) := by omega
      rw [this]; ring
  obtain ⟨a, ha⟩ := h2
  obtain ⟨b, hb⟩ := h3
  have hlt : k * (3 * k + 1) < (k + 1) * (3 * (k + 1) - 1) := by
    have : 3 * (k + 1) - 1 = 3 * k + 2 := by omega
    rw [this]; nlinarith
  omega

private lemma two_mul_pentPos (k : ℕ) : 2 * pentPos k = k * (3 * k - 1) := by
  unfold pentPos
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have : (j + j) * (3 * (j + j) - 1) = 2 * (j * (3 * (j + j) - 1)) := by ring
    omega
  · have h1 : 3 * (2 * j + 1) - 1 = 2 * (3 * j + 1) := by omega
    have : (2 * j + 1) * (3 * (2 * j + 1) - 1) = 2 * ((2 * j + 1) * (3 * j + 1)) := by
      rw [h1]; ring
    omega

private lemma two_mul_pentNeg (k : ℕ) : 2 * pentNeg k = k * (3 * k + 1) := by
  unfold pentNeg
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have : (j + j) * (3 * (j + j) + 1) = 2 * (j * (3 * (j + j) + 1)) := by ring
    omega
  · have : (2 * j + 1) * (3 * (2 * j + 1) + 1) = 2 * ((2 * j + 1) * (3 * j + 2)) := by ring
    omega

private lemma k_le_pentPos (k : ℕ) : k ≤ pentPos k := by
  have := two_mul_pentPos k
  rcases k with _ | k
  · omega
  · have : (k + 1) * 2 ≤ (k + 1) * (3 * (k + 1) - 1) :=
      Nat.mul_le_mul_left (k + 1) (show 2 ≤ 3 * (k + 1) - 1 by omega)
    omega

private lemma pent_injective : Function.Injective pent := by
  have hord : ∀ a b : ℕ, a < b → pentNeg a < pentPos b := by
    intro a b hab
    induction hab with
    | refl => exact pentNeg_lt_succ a
    | @step m hm ih =>
      have hm1 : 1 ≤ m := lt_of_le_of_lt (Nat.zero_le a) hm
      exact lt_trans ih (lt_trans (pentPos_strict m hm1) (pentNeg_lt_succ m))
  have hpos_mono : StrictMono pentPos := fun a b hab => by
    rcases a with _ | a
    · exact lt_of_le_of_lt (by simp [pentPos]) (hord 0 b hab)
    · exact lt_trans (pentPos_strict (a + 1) (by omega)) (hord (a + 1) b hab)
  have hneg_mono : StrictMono pentNeg := fun a c hab =>
      lt_trans (hord a c hab) (pentPos_strict c (by omega))
  have hne : ∀ a b : ℕ, 1 ≤ b → pentPos a ≠ pentNeg b := by
    intro a b hb
    rcases lt_trichotomy a b with h | rfl | h
    · exact ne_of_lt (lt_trans (hpos_mono h) (pentPos_strict b hb))
    · exact ne_of_lt (pentPos_strict a hb)
    · exact ne_of_gt (hord b a h)
  intro x y hxy
  obtain ⟨a, rfl | rfl⟩ := Int.eq_nat_or_neg x <;> obtain ⟨b, rfl | rfl⟩ := Int.eq_nat_or_neg y
  · rw [pent_ofNat, pent_ofNat] at hxy; exact congrArg Nat.cast (hpos_mono.injective hxy)
  · rcases b with _ | b
    · simp only [Nat.cast_zero, neg_zero] at hxy ⊢
      rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, pent_ofNat, pent_ofNat] at hxy
      exact congrArg Nat.cast (hpos_mono.injective hxy)
    · rw [pent_ofNat, pent_neg_ofNat] at hxy; exact (hne a (b + 1) (by omega) hxy).elim
  · rcases a with _ | a
    · simp only [Nat.cast_zero, neg_zero] at hxy ⊢
      rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, pent_ofNat, pent_ofNat] at hxy
      exact congrArg Nat.cast (hpos_mono.injective hxy)
    · rw [pent_neg_ofNat, pent_ofNat] at hxy; exact (hne b (a + 1) (by omega) hxy.symm).elim
  · rw [pent_neg_ofNat, pent_neg_ofNat] at hxy
    exact congrArg (fun t : ℕ => -(t : ℤ)) (hneg_mono.injective hxy)

/-- Length of the maximal top consecutive run `M, M - 1, .., M - r + 1` in `S`. -/
private def slopeAux (S : Finset ℕ) (M : ℕ) : ℕ → ℕ
  | 0 => 0
  | fuel + 1 => if M ∈ S then 1 + slopeAux S (M - 1) fuel else 0

private lemma slopeAux_spec (S : Finset ℕ) (h0 : 0 ∉ S) :
    ∀ M fuel, M ≤ fuel →
      slopeAux S M fuel ≤ M ∧
      (∀ j < slopeAux S M fuel, M - j ∈ S) ∧
      M - slopeAux S M fuel ∉ S := by
  intro M fuel hle
  induction fuel generalizing M with
  | zero =>
    have hM : M = 0 := by omega
    subst hM; simp [slopeAux, h0]
  | succ fuel ih =>
    unfold slopeAux
    split_ifs with hM
    · have hMpos : 1 ≤ M := Nat.pos_of_ne_zero fun h => h0 (h ▸ hM)
      obtain ⟨h1, h2, h3⟩ := ih (M - 1) (by omega)
      refine ⟨by omega, fun j hj => ?_, ?_⟩
      · rcases j with _ | j
        · simpa using hM
        · have := h2 j (by omega)
          rwa [show M - 1 - j = M - (j + 1) by omega] at this
      · rwa [show M - (1 + slopeAux S (M - 1) fuel) = M - 1 - slopeAux S (M - 1) fuel by omega]
    · exact ⟨Nat.zero_le _, fun j hj => (Nat.not_lt_zero j hj).elim, by simpa using hM⟩

private def topSlope (S : Finset ℕ) : ℕ :=
  if h : S.Nonempty then slopeAux S (S.max' h) (S.max' h) else 0

/-- Exceptional pentagonal subsets `{k, k+1, .., 2k-1}` and `{k+1, k+2, .., 2k}`. -/
private def pentSetPos (k : ℕ) : Finset ℕ := Finset.Icc k (2 * k - 1)
private def pentSetNeg (k : ℕ) : Finset ℕ := Finset.Icc (k + 1) (2 * k)

private lemma sum_Icc_arith (a k : ℕ) (hk : 1 ≤ k) :
    ∑ x ∈ Finset.Icc a (a + k - 1), x = k * a + k * (k - 1) / 2 := by
  have hbij : Finset.Icc a (a + k - 1) = (Finset.range k).image (fun i => a + i) := by
    ext x; simp only [mem_Icc, mem_image, mem_range]; constructor
    · intro hx; exact ⟨x - a, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩; omega
  rw [hbij, sum_image (fun _ _ _ _ h => by omega), sum_add_distrib, sum_const, card_range,
    smul_eq_mul, Finset.sum_range_id]

private lemma pentSetPos_props (k : ℕ) (hk : 1 ≤ k) :
    (pentSetPos k).card = k ∧ (∑ x ∈ pentSetPos k, x) = pentPos k ∧ 0 ∉ pentSetPos k := by
  refine ⟨by simp [pentSetPos]; omega, ?_, by simp [pentSetPos]; omega⟩
  have heq : pentSetPos k = Finset.Icc k (k + k - 1) := by unfold pentSetPos; congr 1; omega
  rw [heq, sum_Icc_arith k k hk]
  have h1 := two_mul_pentPos k
  have h2 : 2 * (k * (k - 1) / 2) = k * (k - 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
  have h3 : 2 * (k * k) + k * (k - 1) = k * (3 * k - 1) := by
    rcases k with _ | m; · omega
    have h3m : 3 * (m + 1) - 1 = 3 * m + 2 := by omega
    rw [Nat.add_sub_cancel, h3m]; ring
  omega

private lemma pentSetNeg_props (k : ℕ) (hk : 1 ≤ k) :
    (pentSetNeg k).card = k ∧ (∑ x ∈ pentSetNeg k, x) = pentNeg k ∧ 0 ∉ pentSetNeg k := by
  refine ⟨by simp [pentSetNeg]; omega, ?_, by simp [pentSetNeg]⟩
  have heq : pentSetNeg k = Finset.Icc (k + 1) ((k + 1) + k - 1) := by
    unfold pentSetNeg; congr 1; omega
  rw [heq, sum_Icc_arith (k + 1) k hk]
  have h1 := two_mul_pentNeg k
  have h2 : 2 * (k * (k - 1) / 2) = k * (k - 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
  have h3 : 2 * (k * (k + 1)) + k * (k - 1) = k * (3 * k + 1) := by
    rcases k with _ | m; · omega
    rw [Nat.add_sub_cancel]; ring
  omega

/-- Franklin's sign-reversing involution on finite sets of positive integers. -/
private def franklin (S : Finset ℕ) : Finset ℕ :=
  if h : S.Nonempty then
    let b := S.min' h
    let M := S.max' h
    let s := topSlope S
    if b ≤ s then
      if b = s ∧ M = 2 * b - 1 then S
      else ((S.erase b) \ Finset.Icc (M + 1 - b) M) ∪ Finset.Icc (M + 2 - b) (M + 1)
    else
      if b = s + 1 ∧ M = 2 * s then S
      else ((S \ Finset.Icc (M + 1 - s) M) ∪ Finset.Icc (M - s) (M - 1)) ∪ {s}
  else S

private lemma franklin_A_props {S : Finset ℕ} (h : S.Nonempty) (h0 : 0 ∉ S)
    (hbs : S.min' h ≤ topSlope S) (hexc : ¬(S.min' h = topSlope S ∧ S.max' h = 2 * S.min' h - 1)) :
    let T := franklin S
    ∃ hT : T.Nonempty,
      0 ∉ T ∧ (∑ x ∈ T, x) = (∑ x ∈ S, x) ∧ T.card + 1 = S.card ∧
      topSlope T = S.min' h ∧ T.min' hT > topSlope T ∧
      ¬(T.min' hT = topSlope T + 1 ∧ T.max' hT = 2 * topSlope T) ∧
      franklin T = S := by
  set b := S.min' h
  set M := S.max' h
  set s := topSlope S
  have hb_mem : b ∈ S := min'_mem S h
  have hM_mem : M ∈ S := max'_mem S h
  have hb_pos : 1 ≤ b := Nat.pos_of_ne_zero fun he => h0 (he ▸ hb_mem)
  have hs_eq : s = slopeAux S M M := dif_pos h
  obtain ⟨hs_le, hs_in, hs_out⟩ := slopeAux_spec S h0 M M le_rfl
  rw [← hs_eq] at hs_le hs_in hs_out
  have hsub_run : Finset.Icc (M + 1 - s) M ⊆ S := by
    intro x hx; rw [mem_Icc] at hx
    have := hs_in (M - x) (by omega)
    rwa [show M - (M - x) = x by omega] at this
  -- `b < M + 1 - b`: since `M + 1 - s ∈ S`, `b ≤ M + 1 - s ≤ M + 1 - b`, and equality implies
  -- `hexc`.
  have hs_pos : 1 ≤ s := by omega
  have hb_le_low : b ≤ M + 1 - s := min'_le S _ (hsub_run (by rw [mem_Icc]; omega))
  have hb_lt_top : b < M + 1 - b := by
    by_contra hge
    have hbs_eq : b = s := by omega
    have hM_eq : M = 2 * b - 1 := by omega
    exact hexc ⟨hbs_eq, hM_eq⟩
  have htop_sub : Finset.Icc (M + 1 - b) M ⊆ S.erase b := by
    intro x hx; rw [mem_Icc] at hx; rw [mem_erase]
    exact ⟨by omega, hsub_run (by rw [mem_Icc]; omega)⟩
  set R := (S.erase b) \ Finset.Icc (M + 1 - b) M
  set U := Finset.Icc (M + 2 - b) (M + 1)
  have hT_eq : franklin S = R ∪ U := by
    unfold franklin; rw [dif_pos h]
    change (if b ≤ s then _ else _) = _
    rw [if_pos hbs, if_neg hexc]
  have hR_upper : ∀ x ∈ R, x ≤ M - b := by
    intro x hx; rw [mem_sdiff, mem_erase, mem_Icc] at hx
    have := le_max' S x hx.1.2; omega
  have hRU_disj : Disjoint R U := disjoint_left.mpr fun x hxR hxU => by
    have := hR_upper x hxR; rw [mem_Icc] at hxU; omega
  have hMp1 : M + 1 ∈ R ∪ U := mem_union_right _ (by rw [mem_Icc]; omega)
  have hT_ne : (franklin S).Nonempty := hT_eq ▸ ⟨M + 1, hMp1⟩
  have h0T : 0 ∉ franklin S := by
    rw [hT_eq, mem_union]; rintro (hx | hx)
    · exact h0 (mem_of_mem_erase (sdiff_subset hx))
    · rw [mem_Icc] at hx; omega
  have hcard : (franklin S).card + 1 = S.card := by
    rw [hT_eq, card_union_of_disjoint hRU_disj, card_sdiff_of_subset htop_sub,
      card_erase_of_mem hb_mem, Nat.card_Icc, Nat.card_Icc]
    have hcard_ge : b + 1 ≤ S.card := by
      have := card_le_card htop_sub
      rw [card_erase_of_mem hb_mem, Nat.card_Icc] at this; omega
    omega
  have hsum : (∑ x ∈ franklin S, x) = ∑ x ∈ S, x := by
    rw [hT_eq, sum_union hRU_disj]; have hsd := sum_sdiff (f := id) htop_sub;
      simp only [id_eq] at hsd; have her := sum_erase_add S id hb_mem; simp only [id_eq] at her
    have hU_sum : (∑ x ∈ U, x) = (∑ x ∈ Finset.Icc (M + 1 - b) M, x) + b := by
      have h1 : Finset.Icc (M + 2 - b) (M + 1) =
          (Finset.Icc (M + 1 - b) M).image (· + 1) := by
        ext x; simp only [mem_Icc, mem_image]; constructor
        · intro hx; exact ⟨x - 1, by omega, by omega⟩
        · rintro ⟨y, hy, rfl⟩; omega
      rw [show U = Finset.Icc (M + 2 - b) (M + 1) from rfl, h1,
        sum_image (fun _ _ _ _ h => by omega), sum_add_distrib, sum_const, Nat.card_Icc,
        smul_eq_mul]
      omega
    change ∑ x ∈ R, x + ∑ x ∈ U, x = ∑ x ∈ S, x
    change (∑ x ∈ R, x) + (∑ x ∈ Finset.Icc (M + 1 - b) M, x) = ∑ x ∈ S.erase b, x at hsd
    change (∑ x ∈ S.erase b, x) + b = ∑ x ∈ S, x at her
    have hle1 : (∑ x ∈ Finset.Icc (M + 1 - b) M, x) ≤ ∑ x ∈ S.erase b, x :=
      sum_le_sum_of_subset htop_sub
    have hle2 : b ≤ ∑ x ∈ S, x := single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hb_mem
    omega
  have hmaxT : (franklin S).max' hT_ne = M + 1 := by
    apply le_antisymm
    · refine max'_le _ _ _ fun x hx => ?_
      rw [hT_eq, mem_union] at hx
      rcases hx with hx | hx
      · have := hR_upper x hx; omega
      · rw [mem_Icc] at hx; omega
    · exact le_max' _ _ (hT_eq ▸ hMp1)
  have hgap : M + 1 - b ∉ franklin S := by
    rw [hT_eq, mem_union, mem_sdiff, mem_erase, mem_Icc, mem_Icc]; omega
  have hslopeT : topSlope (franklin S) = b := by
    have hts : topSlope (franklin S) = slopeAux (franklin S) (M + 1) (M + 1) := by
      unfold topSlope; rw [dif_pos hT_ne, hmaxT]
    obtain ⟨h1, h2, h3⟩ := slopeAux_spec (franklin S) h0T (M + 1) (M + 1) le_rfl
    rw [hts]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · apply h3
      set t := slopeAux (franklin S) (M + 1) (M + 1)
      have htlt : t < b := hlt
      rw [hT_eq]; exact mem_union_right _ (by rw [mem_Icc]; omega)
    · exact hgap (h2 b hgt)
  have hminT : (franklin S).min' hT_ne > b := by
    have hmem : (franklin S).min' hT_ne ∈ R ∪ U := hT_eq ▸ min'_mem (franklin S) hT_ne
    rw [mem_union] at hmem
    rcases hmem with hx | hx
    · rw [mem_sdiff, mem_erase] at hx
      have := min'_le S _ hx.1.2; omega
    · rw [mem_Icc] at hx; omega
  have hexcT : ¬((franklin S).min' hT_ne = topSlope (franklin S) + 1 ∧
      (franklin S).max' hT_ne = 2 * topSlope (franklin S)) := by
    rw [hslopeT, hmaxT]; omega
  refine ⟨hT_ne, h0T, hsum, hcard, hslopeT, by omega, hexcT, ?_⟩
  have hft : franklin (franklin S) =
      (((franklin S \ Finset.Icc ((franklin S).max' hT_ne + 1 - topSlope (franklin S))
        ((franklin S).max' hT_ne)) ∪
        Finset.Icc ((franklin S).max' hT_ne - topSlope (franklin S))
          ((franklin S).max' hT_ne - 1)) ∪ {topSlope (franklin S)}) := by
    exact dif_pos hT_ne |>.trans (by dsimp only; rw [if_neg (show ¬((franklin S).min' hT_ne ≤
      topSlope (franklin S)) by omega), if_neg hexcT])

  have h1s : M + 1 + 1 - b = M + 2 - b := by omega
  have h2s : M + 1 - 1 = M := by omega
  rw [hft, hmaxT, hslopeT, h1s]
  simp only [Nat.add_sub_cancel]
  have hmb : b ≤ M := by omega
  ext x
  simp only [hT_eq, R, U, mem_union, mem_sdiff, mem_erase, mem_Icc, mem_singleton]
  have hin : M + 1 - b ≤ x → x ≤ M → x ∈ S := fun h1 h2 => hsub_run (mem_Icc.mpr ⟨by omega, h2⟩)
  have hbin : x = b → x ∈ S := fun h1 => h1 ▸ hb_mem
  have hbd : x ∈ S → b ≤ x ∧ x ≤ M := fun hx => ⟨min'_le S x hx, le_max' S x hx⟩
  by_cases hxS : x ∈ S
  · have ⟨hlo, hhi⟩ := hbd hxS; simp only [hxS, and_true, iff_true]
    rcases eq_or_ne x b with rfl | hneb
    · right; rfl
    · rcases lt_or_ge x (M + 1 - b) with hlt | hge
      · left; left
        exact ⟨Or.inl ⟨hneb, fun ⟨_, _⟩ => by omega⟩, fun ⟨_, _⟩ => by omega⟩
      · left; right; exact ⟨by omega, by omega⟩
  · simp only [hxS, and_false, false_and, false_or, iff_false]
    rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | rfl)
    · exact h2 h1
    · exact hxS (hin (by omega) (by omega))
    · exact hxS (hbin rfl)

private lemma franklin_B_props {S : Finset ℕ} (h : S.Nonempty) (h0 : 0 ∉ S)
    (hbs : ¬(S.min' h ≤ topSlope S))
    (hexc : ¬(S.min' h = topSlope S + 1 ∧ S.max' h = 2 * topSlope S)) :
    let T := franklin S
    0 ∉ T ∧ (∑ x ∈ T, x) = (∑ x ∈ S, x) ∧ S.card + 1 = T.card ∧ franklin T = S := by
  set b := S.min' h
  set M := S.max' h
  set s := topSlope S
  have hb_mem : b ∈ S := min'_mem S h
  have hM_mem : M ∈ S := max'_mem S h
  have hs_eq : s = slopeAux S M M := dif_pos h
  obtain ⟨hs_le, hs_in, hs_out⟩ := slopeAux_spec S h0 M M le_rfl
  rw [← hs_eq] at hs_le hs_in hs_out
  have hs_pos : 1 ≤ s := by
    by_contra h0s; have : s = 0 := by omega
    rw [this, Nat.sub_zero] at hs_out; exact hs_out hM_mem
  have hsub_run : Finset.Icc (M + 1 - s) M ⊆ S := by
    intro x hx; rw [mem_Icc] at hx
    have := hs_in (M - x) (by omega); rwa [show M - (M - x) = x by omega] at this
  have hb_le_low : b ≤ M + 1 - s := min'_le S _ (hsub_run (by rw [mem_Icc]; omega))
  have hs_lt_low : s < M - s := by
    by_contra hge
    exact hexc ⟨by omega, by omega⟩
  set R := S \ Finset.Icc (M + 1 - s) M
  set U := Finset.Icc (M - s) (M - 1)
  have hT_eq : franklin S = (R ∪ U) ∪ {s} := by
    unfold franklin; rw [dif_pos h]
    change (if b ≤ s then _ else _) = _
    rw [if_neg hbs, if_neg hexc]
  have hR_upper : ∀ x ∈ R, x < M - s := by
    intro x hx; rw [mem_sdiff, mem_Icc] at hx
    have := le_max' S x hx.1
    have hne : x ≠ M - s := fun he => hs_out (he ▸ hx.1)
    omega
  have hRU_disj : Disjoint R U := disjoint_left.mpr fun x hxR hxU => by
    have := hR_upper x hxR; rw [mem_Icc] at hxU; omega
  have hs_not : s ∉ R ∪ U := by
    rw [mem_union]; rintro (hx | hx)
    · have := min'_le S s (sdiff_subset hx); omega
    · rw [mem_Icc] at hx; omega
  have hT_ne : (franklin S).Nonempty := hT_eq ▸ ⟨s, mem_union_right _ (mem_singleton_self s)⟩
  have h0T : 0 ∉ franklin S := by
    rw [hT_eq, mem_union, mem_union, mem_singleton]; rintro ((hx | hx) | hxs)
    · exact h0 (sdiff_subset hx)
    · rw [mem_Icc] at hx; omega
    · omega
  have hcard : S.card + 1 = (franklin S).card := by
    rw [hT_eq, card_union_of_disjoint (disjoint_singleton_right.mpr hs_not),
      card_union_of_disjoint hRU_disj, card_sdiff_of_subset hsub_run, card_singleton,
      Nat.card_Icc, Nat.card_Icc]
    have := card_le_card hsub_run; rw [Nat.card_Icc] at this; omega
  have hsum : (∑ x ∈ franklin S, x) = ∑ x ∈ S, x := by
    rw [hT_eq, sum_union (disjoint_singleton_right.mpr hs_not), sum_union hRU_disj, sum_singleton]
    have hsd := sum_sdiff (f := id) hsub_run; simp only [id_eq] at hsd
    have hU_sum : (∑ x ∈ U, x) + s = ∑ x ∈ Finset.Icc (M + 1 - s) M, x := by
      have h1 : Finset.Icc (M + 1 - s) M = U.image (· + 1) := by
        ext x; simp only [U, mem_Icc, mem_image]; constructor
        · intro hx; exact ⟨x - 1, by omega, by omega⟩
        · rintro ⟨y, hy, rfl⟩; omega
      rw [h1, sum_image (fun _ _ _ _ h => by omega), sum_add_distrib, sum_const,
        show U.card = s by simp [U]; omega, smul_eq_mul]
      omega
    change (∑ x ∈ R, x) + (∑ x ∈ Finset.Icc (M + 1 - s) M, x) = ∑ x ∈ S, x at hsd
    have hle : (∑ x ∈ Finset.Icc (M + 1 - s) M, x) ≤ ∑ x ∈ S, x := sum_le_sum_of_subset hsub_run
    omega
  have hminT : (franklin S).min' hT_ne = s := by
    apply le_antisymm
    · exact min'_le _ _ (hT_eq ▸ mem_union_right _ (mem_singleton_self s))
    · refine le_min' _ _ _ fun x hx => ?_
      rw [hT_eq, mem_union, mem_union, mem_singleton] at hx
      rcases hx with (hx | hx) | rfl
      · have := min'_le S x (sdiff_subset hx); omega
      · rw [mem_Icc] at hx; omega
      · omega
  have hmaxT : (franklin S).max' hT_ne = M - 1 := by
    apply le_antisymm
    · refine max'_le _ _ _ fun x hx => ?_
      rw [hT_eq, mem_union, mem_union, mem_singleton] at hx
      rcases hx with (hx | hx) | rfl
      · have := hR_upper x hx; omega
      · rw [mem_Icc] at hx; omega
      · omega
    · exact le_max' _ _ (hT_eq ▸ mem_union_left _ (mem_union_right _ (by rw [mem_Icc]; omega)))
  have hslopeT : s ≤ topSlope (franklin S) := by
    have hts : topSlope (franklin S) = slopeAux (franklin S) (M - 1) (M - 1) := by
      unfold topSlope; rw [dif_pos hT_ne, hmaxT]
    obtain ⟨_, _, h3⟩ := slopeAux_spec (franklin S) h0T (M - 1) (M - 1) le_rfl
    rw [hts]
    set t := slopeAux (franklin S) (M - 1) (M - 1)
    by_contra hlt
    apply h3; rw [hT_eq]
    exact mem_union_left _ (mem_union_right _ (by rw [mem_Icc]; omega))
  have hexcT : ¬((franklin S).min' hT_ne = topSlope (franklin S) ∧
      (franklin S).max' hT_ne = 2 * (franklin S).min' hT_ne - 1) := by
    rw [hminT, hmaxT]; omega
  refine ⟨h0T, hsum, hcard, ?_⟩
  have hft : franklin (franklin S) =
      ((((franklin S).erase ((franklin S).min' hT_ne)) \
        Finset.Icc ((franklin S).max' hT_ne + 1 - (franklin S).min' hT_ne)
          ((franklin S).max' hT_ne)) ∪
        Finset.Icc ((franklin S).max' hT_ne + 2 - (franklin S).min' hT_ne)
          ((franklin S).max' hT_ne + 1)) :=
    (dif_pos hT_ne).trans (by
      dsimp only
      rw [if_pos (show (franklin S).min' hT_ne ≤ topSlope (franklin S) by omega), if_neg hexcT])
  rw [hft, hminT, hmaxT, show M - 1 + 1 - s = M - s by omega,
    show M - 1 + 2 - s = M + 1 - s by omega, show M - 1 + 1 = M by omega]
  ext x
  simp only [hT_eq, R, U, mem_union, mem_sdiff, mem_erase, mem_Icc, mem_singleton]
  have hin : M + 1 - s ≤ x → x ≤ M → x ∈ S := fun h1 h2 => hsub_run (mem_Icc.mpr ⟨h1, h2⟩)
  have hout : x = M - s → x ∉ S := fun h1 h2 => hs_out (h1 ▸ h2)
  have hbd : x ∈ S → b ≤ x ∧ x ≤ M := fun hx => ⟨min'_le S x hx, le_max' S x hx⟩
  by_cases hxS : x ∈ S
  · have ⟨hlo, hhi⟩ := hbd hxS; simp only [hxS, true_and, iff_true]
    rcases lt_or_ge x (M + 1 - s) with hlt | hge
    · left
      have hne : x ≠ M - s := fun he => hout he hxS
      exact ⟨⟨by omega, Or.inl (Or.inl fun ⟨_, _⟩ => by omega)⟩, fun ⟨_, _⟩ => by omega⟩
    · right; omega
  · simp only [hxS, false_and, false_or, iff_false]
    rintro (⟨⟨hne, h1 | rfl⟩, hnr⟩ | ⟨h1, h2⟩)
    · exact hnr h1
    · exact hne rfl
    · exact hxS (hin h1 h2)

/-- Euler's pentagonal coefficient at `n`: `(-1)^m` if `n = m(3m-1)/2`, else `0`. -/
private def pentCoeff (n : ℕ) : ℤ :=
  if n = 0 then 1
  else ∑ k ∈ Finset.Icc 1 n,
    ((if n = pentPos k then (-1 : ℤ) ^ k else 0) +
     (if n = pentNeg k then (-1 : ℤ) ^ k else 0))

private lemma franklin_fixed_iff {S : Finset ℕ} (h0 : 0 ∉ S) (hn : 1 ≤ ∑ x ∈ S, x) :
    franklin S = S ↔
      ∃ k ≥ 1, S = pentSetPos k ∨ S = pentSetNeg k := by
  have h : S.Nonempty := by
    by_contra he; rw [not_nonempty_iff_eq_empty.mp he, sum_empty] at hn; omega
  refine ⟨fun hfix => ?_, ?_⟩
  · by_cases hbs : S.min' h ≤ topSlope S
    · by_cases hexc : S.min' h = topSlope S ∧ S.max' h = 2 * S.min' h - 1
      · set k := S.min' h
        have hk : 1 ≤ k := Nat.pos_of_ne_zero fun he => h0 (he ▸ min'_mem S h)
        refine ⟨k, hk, Or.inl ?_⟩
        obtain ⟨_, hs_in, _⟩ := slopeAux_spec S h0 (S.max' h) (S.max' h) le_rfl
        have hs_eq : topSlope S = slopeAux S (S.max' h) (S.max' h) := dif_pos h
        rw [← hs_eq, ← hexc.1, hexc.2] at hs_in
        ext x; simp only [pentSetPos, mem_Icc]
        refine ⟨fun hx => ⟨min'_le S x hx, hexc.2 ▸ le_max' S x hx⟩, fun hx => ?_⟩
        have := hs_in (2 * k - 1 - x) (by omega)
        rwa [show 2 * k - 1 - (2 * k - 1 - x) = x by omega] at this
      · obtain ⟨_, _, _, hcard, _⟩ := franklin_A_props h h0 hbs hexc
        rw [hfix] at hcard; omega
    · by_cases hexc : S.min' h = topSlope S + 1 ∧ S.max' h = 2 * topSlope S
      · set k := topSlope S
        have hk : 1 ≤ k := by
          have hM := max'_mem S h
          rcases k with _ | _
          · have : S.max' h = 0 := by omega
            exact (h0 (this ▸ hM)).elim
          · omega
        refine ⟨k, hk, Or.inr ?_⟩
        obtain ⟨_, hs_in, _⟩ := slopeAux_spec S h0 (S.max' h) (S.max' h) le_rfl
        have hs_eq : k = slopeAux S (S.max' h) (S.max' h) := dif_pos h
        rw [← hs_eq, hexc.2] at hs_in
        ext x; simp only [pentSetNeg, mem_Icc]
        refine ⟨fun hx => ⟨hexc.1 ▸ min'_le S x hx, hexc.2 ▸ le_max' S x hx⟩, fun hx => ?_⟩
        have := hs_in (2 * k - x) (by omega)
        rwa [show 2 * k - (2 * k - x) = x by omega] at this
      · obtain ⟨_, _, hcard, _⟩ := franklin_B_props h h0 hbs hexc
        rw [hfix] at hcard; omega
  · rintro ⟨k, hk, hSk | hSk⟩ <;> subst hSk
    · have hmin : (pentSetPos k).min' h = k :=
        le_antisymm (min'_le _ _ (by simp [pentSetPos]; omega))
          (le_min' _ _ _ fun x hx => by simp [pentSetPos] at hx; omega)
      have hmax : (pentSetPos k).max' h = 2 * k - 1 :=
        le_antisymm (max'_le _ _ _ fun x hx => by simp [pentSetPos] at hx; omega)
          (le_max' _ _ (by simp [pentSetPos]; omega))
      have hsl : topSlope (pentSetPos k) = k := by
        have hts : topSlope (pentSetPos k) = slopeAux (pentSetPos k) (2 * k - 1) (2 * k - 1) := by
          unfold topSlope; rw [dif_pos h, hmax]
        obtain ⟨_, h2, h3⟩ := slopeAux_spec (pentSetPos k) h0 (2 * k - 1) (2 * k - 1) le_rfl
        rw [hts]
        set t := slopeAux (pentSetPos k) (2 * k - 1) (2 * k - 1)
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact h3 (by simp [pentSetPos]; omega)
        · have := h2 k hgt; simp [pentSetPos] at this; omega
      exact (dif_pos h).trans (by simp only [hmin, hmax, hsl, le_refl, and_self, ↓reduceIte])
    · have hmin : (pentSetNeg k).min' h = k + 1 :=
        le_antisymm (min'_le _ _ (by simp [pentSetNeg]; omega))
          (le_min' _ _ _ fun x hx => by simp [pentSetNeg] at hx; omega)
      have hmax : (pentSetNeg k).max' h = 2 * k :=
        le_antisymm (max'_le _ _ _ fun x hx => by simp [pentSetNeg] at hx; omega)
          (le_max' _ _ (by simp [pentSetNeg]; omega))
      have hsl : topSlope (pentSetNeg k) = k := by
        have hts : topSlope (pentSetNeg k) = slopeAux (pentSetNeg k) (2 * k) (2 * k) := by
          unfold topSlope; rw [dif_pos h, hmax]
        obtain ⟨_, h2, h3⟩ := slopeAux_spec (pentSetNeg k) h0 (2 * k) (2 * k) le_rfl
        rw [hts]
        set t := slopeAux (pentSetNeg k) (2 * k) (2 * k)
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact h3 (by simp [pentSetNeg]; omega)
        · have := h2 k hgt; simp [pentSetNeg] at this; omega
      exact (dif_pos h).trans (by simp only [hmin, hmax, hsl, show ¬(k + 1 ≤ k) by omega, and_self,
        ↓reduceIte])

/-- Euler's pentagonal theorem on finite subsets of `Icc 1 N` summing to `n` (for `n ≤ N`). -/
private lemma euler_pentagonal_finset (N n : ℕ) (hnN : n ≤ N) :
    (∑ S ∈ (Finset.Icc 1 N).powerset.filter (fun S => ∑ x ∈ S, x = n),
      (-1 : ℤ) ^ S.card) = pentCoeff n := by
  set F := (Finset.Icc 1 N).powerset.filter (fun S => ∑ x ∈ S, x = n)
  rcases n with _ | n'
  · have hF : F = {∅} := by
      ext S; simp only [F, mem_filter, mem_powerset, subset_iff, mem_Icc, mem_singleton]
      refine ⟨fun ⟨hsub, hs⟩ => ?_, fun h => by subst h; simp⟩
      by_contra hne
      obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hne
      have : x ≤ ∑ y ∈ S, y := single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx
      have := (hsub hx).1; omega
    rw [hF]; simp [pentCoeff]
  · set n := n' + 1
    have hmemF : ∀ S : Finset ℕ, S ∈ F ↔ 0 ∉ S ∧ ∑ x ∈ S, x = n := by
      intro S; simp only [F, mem_filter, mem_powerset, subset_iff, mem_Icc]
      refine ⟨fun ⟨hsub, hs⟩ => ⟨fun h0 => by have := (hsub h0).1; omega, hs⟩,
        fun ⟨h0, hs⟩ => ⟨fun x hx => ⟨Nat.pos_of_ne_zero (fun he => h0 (he ▸ hx)),
          by have : x ≤ ∑ y ∈ S, y := single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx; omega⟩,
            hs⟩⟩
    set Fix := F.filter (fun S => franklin S = S)
    have hsplit : (∑ S ∈ F, (-1 : ℤ) ^ S.card) =
        (∑ S ∈ Fix, (-1 : ℤ) ^ S.card) +
        (∑ S ∈ F.filter (fun S => franklin S ≠ S), (-1 : ℤ) ^ S.card) := by
      rw [sum_filter_add_sum_filter_not]
    have hcancel : (∑ S ∈ F.filter (fun S => franklin S ≠ S), (-1 : ℤ) ^ S.card) = 0 := by
      set G := F.filter (fun S => franklin S ≠ S)
      have hinv : ∀ S ∈ G, franklin S ∈ G ∧ franklin (franklin S) = S ∧
          (-1 : ℤ) ^ S.card + (-1 : ℤ) ^ (franklin S).card = 0 := by
        intro S hS
        simp only [G, mem_filter, hmemF] at hS ⊢
        obtain ⟨⟨h0, hsum⟩, hne⟩ := hS
        have hneS : S.Nonempty := by
          by_contra he; rw [not_nonempty_iff_eq_empty.mp he, sum_empty] at hsum; omega
        by_cases hbs : S.min' hneS ≤ topSlope S
        · have hexc : ¬(S.min' hneS = topSlope S ∧ S.max' hneS = 2 * S.min' hneS - 1) := by
            intro he; exact hne ((dif_pos hneS).trans (by dsimp only; rw [if_pos hbs, if_pos he]))
          obtain ⟨_, h0T, hsT, hcT, _, _, _, hff⟩ := franklin_A_props hneS h0 hbs hexc
          refine ⟨⟨⟨h0T, hsT.trans hsum⟩, fun h => hne (h.symm.trans hff)⟩, hff, ?_⟩
          have hpw : (-1 : ℤ) ^ S.card = (-1 : ℤ) ^ (franklin S).card * (-1) := by rw [← hcT,
              pow_succ]
          omega
        · have hexc : ¬(S.min' hneS = topSlope S + 1 ∧ S.max' hneS = 2 * topSlope S) := by
            intro he; exact hne ((dif_pos hneS).trans (by dsimp only; rw [if_neg hbs, if_pos he]))
          obtain ⟨h0T, hsT, hcT, hff⟩ := franklin_B_props hneS h0 hbs hexc
          refine ⟨⟨⟨h0T, hsT.trans hsum⟩, fun h => hne (h.symm.trans hff)⟩, hff, ?_⟩
          rw [← hcT, pow_succ]; ring
      have h2 : 2 * (∑ S ∈ G, (-1 : ℤ) ^ S.card) = 0 := by
        rw [two_mul]
        nth_rw 2 [← sum_nbij franklin (fun S hS => (hinv S hS).1)
          (fun S₁ h₁ S₂ h₂ h => by rw [← (hinv S₁ h₁).2.1, ← (hinv S₂ h₂).2.1, h])
          (fun S hS => ⟨franklin S, (hinv S hS).1, (hinv S hS).2.1⟩) (fun _ _ => rfl)]
        rw [← sum_add_distrib]
        exact sum_eq_zero fun S hS => (hinv S hS).2.2
      omega
    rw [hsplit, hcancel, add_zero]
    unfold pentCoeff
    rw [if_neg (show n ≠ 0 by omega), sum_add_distrib]
    have hpos_inj : ∀ k₁ k₂, 1 ≤ k₁ → 1 ≤ k₂ → pentPos k₁ = pentPos k₂ → k₁ = k₂ :=
      fun k₁ k₂ _ _ h => by have := pent_injective (show pent (k₁ : ℤ) =
        pent (k₂ : ℤ) by rwa [pent_ofNat, pent_ofNat]); omega
    have hneg_inj : ∀ k₁ k₂, 1 ≤ k₁ → 1 ≤ k₂ → pentNeg k₁ = pentNeg k₂ → k₁ = k₂ :=
      fun k₁ k₂ _ _ h => by have := pent_injective (show pent (-(k₁ : ℤ)) =
        pent (-(k₂ : ℤ)) by rwa [pent_neg_ofNat, pent_neg_ofNat]); omega
    have hpn_ne : ∀ k₁ k₂, 1 ≤ k₁ → 1 ≤ k₂ → pentPos k₁ ≠ pentNeg k₂ := by
      intro k₁ k₂ _ h₂ h
      have := pent_injective (show pent (k₁ : ℤ) = pent (-(k₂ : ℤ)) by
        rwa [pent_ofNat, pent_neg_ofNat])
      omega
    by_cases hp : ∃ k ≥ 1, n = pentPos k
    · obtain ⟨k, hk, hnk⟩ := hp
      rw [hnk]
      have hFix : Fix = {pentSetPos k} := by
        ext S; simp only [Fix, mem_filter, hmemF, hnk, mem_singleton]
        obtain ⟨_, hs, h0k⟩ := pentSetPos_props k hk
        refine ⟨fun ⟨⟨h0, hsum⟩, hf⟩ => ?_, fun h => ?_⟩
        · obtain ⟨j, hj, hSj | hSj⟩ := (franklin_fixed_iff h0 (by omega)).mp hf <;> subst hSj
          · rw [(pentSetPos_props j hj).2.1] at hsum; rw [hpos_inj j k hj hk hsum]
          · rw [(pentSetNeg_props j hj).2.1] at hsum; exact (hpn_ne k j hk hj hsum.symm).elim
        · subst h; exact ⟨⟨h0k, hs⟩, (franklin_fixed_iff h0k (by omega)).mpr ⟨k, hk, Or.inl rfl⟩⟩
      rw [hFix, sum_singleton, (pentSetPos_props k hk).1,
        sum_eq_single k (fun j hj hjk => if_neg fun h =>
          hjk (hpos_inj j k (mem_Icc.mp hj).1 hk h.symm))
          (fun h => (h (mem_Icc.mpr ⟨hk, k_le_pentPos k⟩)).elim),
        if_pos rfl,
        sum_eq_zero (fun j hj => if_neg (hpn_ne k j hk (mem_Icc.mp hj).1)), add_zero]
    · by_cases hq : ∃ k ≥ 1, n = pentNeg k
      · obtain ⟨k, hk, hnk⟩ := hq
        rw [hnk]
        have hFix : Fix = {pentSetNeg k} := by
          ext S; simp only [Fix, mem_filter, hmemF, hnk, mem_singleton]
          obtain ⟨_, hs, h0k⟩ := pentSetNeg_props k hk
          refine ⟨fun ⟨⟨h0, hsum⟩, hf⟩ => ?_, fun h => ?_⟩
          · obtain ⟨j, hj, hSj | hSj⟩ := (franklin_fixed_iff h0 (by omega)).mp hf <;> subst hSj
            · rw [(pentSetPos_props j hj).2.1] at hsum; exact (hpn_ne j k hj hk hsum).elim
            · rw [(pentSetNeg_props j hj).2.1] at hsum; rw [hneg_inj j k hj hk hsum]
          · subst h; exact ⟨⟨h0k, hs⟩, (franklin_fixed_iff h0k (by omega)).mpr ⟨k, hk, Or.inr rfl⟩⟩
        have hkle : k ≤ pentNeg k := le_trans (k_le_pentPos k) (le_of_lt (pentPos_strict k hk))
        rw [hFix, sum_singleton, (pentSetNeg_props k hk).1,
          sum_eq_zero (fun j hj => if_neg fun h => (hpn_ne j k (mem_Icc.mp hj).1 hk h.symm)),
          zero_add,
          sum_eq_single k (fun j hj hjk => if_neg fun h =>
            hjk (hneg_inj j k (mem_Icc.mp hj).1 hk h.symm))
            (fun h => (h (mem_Icc.mpr ⟨hk, hkle⟩)).elim),
          if_pos rfl]
      · have hFix : Fix = ∅ := by
          ext S; simp only [Fix, mem_filter, hmemF, notMem_empty, iff_false, not_and]
          intro ⟨h0, hsum⟩ hf
          obtain ⟨j, hj, rfl | rfl⟩ := (franklin_fixed_iff h0 (by omega)).mp hf
          · exact hp ⟨j, hj, hsum.symm.trans (pentSetPos_props j hj).2.1⟩
          · exact hq ⟨j, hj, hsum.symm.trans (pentSetNeg_props j hj).2.1⟩
        rw [hFix, sum_empty,
          sum_eq_zero (fun j hj => if_neg fun h => hp ⟨j, (mem_Icc.mp hj).1, h⟩),
          sum_eq_zero (fun j hj => if_neg fun h => hq ⟨j, (mem_Icc.mp hj).1, h⟩), add_zero]

/-- Combinatorial proof of the pentagonal recurrence for `pNat` and `qNat`. -/
private lemma pNat_pentagonal_sum (n : ℕ) :
    (∑ S ∈ (Finset.Icc 1 n).powerset.filter (fun S => ∑ x ∈ S, x ≤ n),
      (-1 : ℤ) ^ S.card * (pNat (n - ∑ x ∈ S, x) : ℤ)) = if n = 0 then 1 else 0 := by
  rcases n with _ | n'
  · have hflt : ((Finset.Icc 1 0).powerset.filter fun S => ∑ x ∈ S, x ≤ 0) = {∅} := by
      ext S; simp only [mem_filter, mem_powerset, subset_iff, mem_Icc, mem_singleton]; constructor
      · rintro ⟨h, _⟩; ext x; simp only [notMem_empty, iff_false]; intro hx; have := h hx; omega
      · rintro rfl; simp
    rw [hflt]; simp [pNat]
  · set n := n' + 1
    rw [if_neg (by omega)]
    -- Biject pairs `(S, λ)` with `S ⊆ Icc 1 n`, `λ : Partition (n - S.sum)` by toggling `min(S ∪
    -- λ)`.
    let Pair := Σ S : Finset ℕ, Nat.Partition (n - ∑ x ∈ S, x)
    let Dom : Finset (Finset ℕ × Multiset ℕ) :=
      ((Finset.Icc 1 n).powerset.filter (fun S => ∑ x ∈ S, x ≤ n)).biUnion fun S =>
        (Finset.univ : Finset (Nat.Partition (n - ∑ x ∈ S, x))).image fun pt => (S, pt.parts)
    have hmem : ∀ S M, (S, M) ∈ Dom ↔
        0 ∉ S ∧ (∀ x ∈ M, 0 < x) ∧ (∑ x ∈ S, x) + M.sum = n := by
      intro S M
      simp only [Dom, mem_biUnion, mem_filter, mem_powerset, subset_iff, mem_Icc, mem_image,
        mem_univ, true_and, Prod.mk.injEq]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨hsub, hle⟩, pt, rfl, rfl⟩
        exact ⟨fun h0 => by have := (hsub h0).1; omega, fun x hx => pt.parts_pos hx,
          by rw [pt.parts_sum]; omega⟩
      · rintro ⟨h0, hpos, hsum⟩
        refine ⟨S, ⟨fun x hx => ⟨Nat.pos_of_ne_zero (fun he => h0 (he ▸ hx)),
          by have : x ≤ ∑ y ∈ S, y := single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx; omega⟩,
            by omega⟩,
          ⟨M, fun {x} hx => hpos x hx, by omega⟩, rfl, rfl⟩
    have hsum_eq : (∑ S ∈ (Finset.Icc 1 n).powerset.filter (fun S => ∑ x ∈ S, x ≤ n),
        (-1 : ℤ) ^ S.card * (pNat (n - ∑ x ∈ S, x) : ℤ)) =
        ∑ pm ∈ Dom, (-1 : ℤ) ^ pm.1.card := by
      simp only [Dom]
      rw [sum_biUnion (fun S₁ _ S₂ _ hne => disjoint_left.mpr fun _ h₁ h₂ => by
        simp only [mem_image] at h₁ h₂
        obtain ⟨_, _, rfl⟩ := h₁; obtain ⟨_, _, h⟩ := h₂; exact hne (Prod.mk.inj h).1.symm)]
      refine sum_congr rfl fun S _ => ?_
      rw [sum_image (fun pt₁ _ pt₂ _ h => Nat.Partition.ext (by simpa using (Prod.mk.inj h).2))]
      simp only [sum_const, card_univ, Int.nsmul_eq_mul, mul_comm, pNat]
    rw [hsum_eq]
    let tog (pm : Finset ℕ × Multiset ℕ) : Finset ℕ × Multiset ℕ :=
      let U : Finset ℕ := pm.1 ∪ pm.2.toFinset
      if h : U.Nonempty then
        let m := U.min' h
        if m ∈ pm.1 then (pm.1.erase m, m ::ₘ pm.2)
        else (insert m pm.1, pm.2.erase m)
      else pm
    have htog : ∀ pm ∈ Dom, tog pm ∈ Dom ∧ tog (tog pm) = pm ∧
        (-1 : ℤ) ^ pm.1.card + (-1 : ℤ) ^ (tog pm).1.card = 0 := by
      rintro ⟨S, M⟩ hpm
      rw [hmem] at hpm
      obtain ⟨h0, hpos, hsum⟩ := hpm
      have hUne : (S ∪ M.toFinset).Nonempty := by
        by_contra he
        have he' := not_nonempty_iff_eq_empty.mp he
        have hS : S = ∅ := subset_empty.mp (he' ▸ subset_union_left)
        have hM : M = 0 := by
          by_contra hM0
          obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hM0
          have : x ∈ (∅ : Finset ℕ) := he' ▸ mem_union_right _ (Multiset.mem_toFinset.mpr hx)
          exact notMem_empty x this
        subst hS hM; simp [n] at hsum
      set m := (S ∪ M.toFinset).min' hUne
      have hm_mem : m ∈ S ∪ M.toFinset := min'_mem _ hUne
      have hm_pos : 0 < m := by
        rw [mem_union, Multiset.mem_toFinset] at hm_mem
        rcases hm_mem with hm | hm
        · exact Nat.pos_of_ne_zero fun h => h0 (h ▸ hm)
        · exact hpos m hm
      by_cases hmS : m ∈ S
      · have h1 : tog (S, M) = (S.erase m, m ::ₘ M) := (dif_pos hUne).trans (if_pos hmS)
        have hU2 : S.erase m ∪ (m ::ₘ M).toFinset = S ∪ M.toFinset := by
          ext x; simp only [mem_union, mem_erase, Multiset.toFinset_cons, mem_insert]
          by_cases hxm : x = m <;> simp [hxm, hmS]
        rw [h1]
        refine ⟨(hmem _ _).mpr ⟨fun h => h0 (mem_of_mem_erase h),
          fun x hx => by rcases Multiset.mem_cons.mp hx with rfl | hx; exacts [hm_pos, hpos x hx],
          by have := sum_erase_add S id hmS; simp only [id_eq, Multiset.sum_cons] at this ⊢; omega⟩,
          ?_, ?_⟩
        · change (if h : (S.erase m ∪ (m ::ₘ M).toFinset).Nonempty then _ else _) = _;
          simp only [hU2, dif_pos hUne]; change (if m ∈ S.erase m then _ else _) = _;
            rw [if_neg (notMem_erase m S), insert_erase hmS, Multiset.erase_cons_head]
        · dsimp only; rw [← card_erase_add_one hmS, pow_succ]; ring
      · have hmM : m ∈ M := by
          rw [mem_union, Multiset.mem_toFinset] at hm_mem
          exact hm_mem.resolve_left hmS
        have h1 : tog (S, M) = (insert m S, M.erase m) := (dif_pos hUne).trans (if_neg hmS)
        have hU2 : insert m S ∪ (M.erase m).toFinset = S ∪ M.toFinset := by
          ext x; simp only [mem_union, mem_insert, Multiset.mem_toFinset]
          by_cases hxm : x = m
          · subst hxm; simp [hmM]
          · simp [hxm, Multiset.mem_erase_of_ne hxm]
        rw [h1]
        refine ⟨(hmem _ _).mpr ⟨fun h => by
            rcases mem_insert.mp h with h | h; exacts [by omega, h0 h],
          fun x hx => hpos x (Multiset.mem_of_mem_erase hx),
          by rw [sum_insert hmS]; have := Multiset.sum_erase hmM; omega⟩, ?_, ?_⟩
        · change (if h : (insert m S ∪ (M.erase m).toFinset).Nonempty then _ else _) = _;
          simp only [hU2, dif_pos hUne]; change (if m ∈ insert m S then _ else _) = _;
            rw [if_pos (mem_insert_self m S), erase_insert hmS, Multiset.cons_erase hmM]
        · rw [card_insert_of_notMem hmS, pow_succ]; ring
    have h2 : 2 * (∑ pm ∈ Dom, (-1 : ℤ) ^ pm.1.card) = 0 := by
      rw [two_mul]
      nth_rw 2 [← sum_nbij tog (fun x hx => (htog x hx).1)
        (fun x₁ h₁ x₂ h₂ h => by rw [← (htog x₁ h₁).2.1, ← (htog x₂ h₂).2.1, h])
        (fun x hx => ⟨tog x, (htog x hx).1, (htog x hx).2.1⟩) (fun _ _ => rfl)]
      rw [← sum_add_distrib]
      exact sum_eq_zero fun x hx => (htog x hx).2.2
    omega

private lemma pNat_recurrence (n : ℕ) (hn : 1 ≤ n) :
    (pNat n : ℤ) = ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (k - 1) *
      ((if pentPos k ≤ n then (pNat (n - pentPos k) : ℤ) else 0) +
       (if pentNeg k ≤ n then (pNat (n - pentNeg k) : ℤ) else 0)) := by
  have h0 := pNat_pentagonal_sum n
  rw [if_neg (by omega)] at h0
  -- Group `S` by `m = ∑ x ∈ S, x ∈ range (n + 1)` and apply `euler_pentagonal_finset`.
  have hfib : (∑ S ∈ (Finset.Icc 1 n).powerset.filter (fun S => ∑ x ∈ S, x ≤ n),
      (-1 : ℤ) ^ S.card * (pNat (n - ∑ x ∈ S, x) : ℤ)) =
      ∑ m ∈ Finset.range (n + 1), pentCoeff m * (pNat (n - m) : ℤ) := by
    rw [← sum_fiberwise_of_maps_to (g := fun S => ∑ x ∈ S, x)
      (fun S hS => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hS).2))]
    refine sum_congr rfl fun m hm => ?_
    have hflt : ((Finset.Icc 1 n).powerset.filter (fun S => ∑ x ∈ S, x ≤ n)).filter
        (fun S => ∑ x ∈ S, x = m) =
        (Finset.Icc 1 n).powerset.filter (fun S => ∑ x ∈ S, x = m) := by
      have hmle : m ≤ n := Nat.le_of_lt_succ (mem_range.mp hm)
      ext S; simp only [mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hmle⟩, h.2⟩⟩
    calc ∑ S ∈ _, (-1 : ℤ) ^ S.card * (pNat (n - ∑ x ∈ S, x) : ℤ)
        = ∑ S ∈ (Finset.Icc 1 n).powerset.filter (fun S => ∑ x ∈ S, x = m),
            (-1 : ℤ) ^ S.card * (pNat (n - m) : ℤ) := by
          rw [hflt]; exact sum_congr rfl fun S hS => by rw [(mem_filter.mp hS).2]
      _ = pentCoeff m * (pNat (n - m) : ℤ) := by
          rw [← sum_mul, euler_pentagonal_finset n m (Nat.le_of_lt_succ (mem_range.mp hm))]
  rw [hfib, Finset.sum_range_succ', Nat.sub_zero] at h0
  simp only [pentCoeff, ↓reduceIte, one_mul, Nat.add_eq_zero_iff, one_ne_zero, and_false] at h0
  have hswap : (∑ m ∈ Finset.range n,
      (∑ k ∈ Finset.Icc 1 (m + 1),
        ((if m + 1 = pentPos k then (-1 : ℤ) ^ k else 0) +
         (if m + 1 = pentNeg k then (-1 : ℤ) ^ k else 0))) * (pNat (n - (m + 1)) : ℤ)) =
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ k *
        ((if pentPos k ≤ n then (pNat (n - pentPos k) : ℤ) else 0) +
         (if pentNeg k ≤ n then (pNat (n - pentNeg k) : ℤ) else 0)) := by
    have hext : ∀ m ∈ Finset.range n,
        (∑ k ∈ Finset.Icc 1 (m + 1),
          ((if m + 1 = pentPos k then (-1 : ℤ) ^ k else 0) +
           (if m + 1 = pentNeg k then (-1 : ℤ) ^ k else 0))) =
        ∑ k ∈ Finset.Icc 1 n,
          ((if m + 1 = pentPos k then (-1 : ℤ) ^ k else 0) +
           (if m + 1 = pentNeg k then (-1 : ℤ) ^ k else 0)) := by
      intro m hm; rw [mem_range] at hm
      refine sum_subset (Icc_subset_Icc_right (by omega)) fun k hk hnot => ?_
      rw [mem_Icc] at hk hnot
      have h1 : m + 1 < pentPos k := lt_of_lt_of_le (by omega) (k_le_pentPos k)
      have h2 : m + 1 < pentNeg k := lt_trans h1 (pentPos_strict k hk.1)
      rw [if_neg (by omega), if_neg (by omega), add_zero]
    calc _ = ∑ m ∈ Finset.range n, ∑ k ∈ Finset.Icc 1 n,
            ((if m + 1 = pentPos k then (-1 : ℤ) ^ k else 0) +
             (if m + 1 = pentNeg k then (-1 : ℤ) ^ k else 0)) * (pNat (n - (m + 1)) : ℤ) :=
          sum_congr rfl fun m hm => by rw [hext m hm, sum_mul]
      _ = ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.range n,
            ((if m + 1 = pentPos k then (-1 : ℤ) ^ k * (pNat (n - (m + 1)) : ℤ) else 0) +
             (if m + 1 = pentNeg k then (-1 : ℤ) ^ k * (pNat (n - (m + 1)) : ℤ) else 0)) := by
          rw [sum_comm]; refine sum_congr rfl fun k _ => sum_congr rfl fun m _ => ?_
          split_ifs <;> ring
      _ = _ := by
          refine sum_congr rfl fun k hk => ?_
          rw [mem_Icc] at hk
          have hp1 : 1 ≤ pentPos k := le_trans hk.1 (k_le_pentPos k)
          have hp2 : 1 ≤ pentNeg k := le_of_lt (lt_of_le_of_lt hp1 (pentPos_strict k hk.1))
          rw [sum_add_distrib, mul_add]
          congr 1
          · by_cases hle : pentPos k ≤ n
            · rw [if_pos hle, sum_eq_single (pentPos k - 1)
                (fun m _ hm => if_neg (by omega))
                (fun h => (h (mem_range.mpr (by omega))).elim),
                if_pos (by omega), show pentPos k - 1 + 1 = pentPos k by omega]
            · rw [if_neg hle, mul_zero]
              exact sum_eq_zero fun m hm => if_neg (by rw [mem_range] at hm; omega)
          · by_cases hle : pentNeg k ≤ n
            · rw [if_pos hle, sum_eq_single (pentNeg k - 1)
                (fun m _ hm => if_neg (by omega))
                (fun h => (h (mem_range.mpr (by omega))).elim),
                if_pos (by omega), show pentNeg k - 1 + 1 = pentNeg k by omega]
            · rw [if_neg hle, mul_zero]
              exact sum_eq_zero fun m hm => if_neg (by rw [mem_range] at hm; omega)
  rw [hswap] at h0
  have hneg : ∀ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (k - 1) = -((-1 : ℤ) ^ k) := fun k hk => by
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    ring
  calc (pNat n : ℤ) = -(∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ k *
        ((if pentPos k ≤ n then (pNat (n - pentPos k) : ℤ) else 0) +
         (if pentNeg k ≤ n then (pNat (n - pentNeg k) : ℤ) else 0))) := by omega
    _ = _ := by
        rw [← sum_neg_distrib]
        exact sum_congr rfl fun k hk => by rw [hneg k hk, neg_mul]

/-- Characterization of `qNat m` as subsets of `Icc 1 N` summing to `m` (for `m ≤ N`). -/
private lemma qNat_eq_card_subsets (N m : ℕ) (hm : m ≤ N) :
    qNat m = ((Finset.Icc 1 N).powerset.filter (fun S => ∑ x ∈ S, x = m)).card := by
  unfold qNat
  refine Finset.card_bij (fun pt _ => pt.parts.toFinset) ?_ ?_ ?_
  · intro pt hpt
    have hnd : pt.parts.Nodup := Finset.mem_filter.mp hpt |>.2
    simp only [mem_filter, mem_powerset, subset_iff, mem_Icc, Multiset.mem_toFinset]
    have hsum : ∑ x ∈ pt.parts.toFinset, x = m := by
      have hcnt := Finset.sum_multiset_count pt.parts
      have heq : ∑ x ∈ pt.parts.toFinset, pt.parts.count x • x = ∑ x ∈ pt.parts.toFinset, x :=
        sum_congr rfl fun x hx => by
          rw [Multiset.count_eq_one_of_mem hnd (Multiset.mem_toFinset.mp hx), smul_eq_mul, one_mul]
      rw [← heq, ← hcnt, pt.parts_sum]
    refine ⟨fun x hx => ⟨pt.parts_pos hx, ?_⟩, hsum⟩
    have : x ≤ ∑ y ∈ pt.parts.toFinset, y := single_le_sum (f := id) (fun _ _ =>
        Nat.zero_le _) (Multiset.mem_toFinset.mpr hx)
    omega
  · intro pt₁ h₁ pt₂ h₂ heq
    apply Nat.Partition.ext
    have hn1 : pt₁.parts.Nodup := (Finset.mem_filter.mp h₁).2
    have hn2 : pt₂.parts.Nodup := (Finset.mem_filter.mp h₂).2
    have hv : pt₁.parts.toFinset.val = pt₂.parts.toFinset.val := congrArg Finset.val heq
    simpa only [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hn1,
      Multiset.dedup_eq_self.mpr hn2] using hv
  · intro S hS
    simp only [mem_filter, mem_powerset, subset_iff, mem_Icc] at hS
    refine ⟨⟨S.val, fun {x} hx => (hS.1 (Finset.mem_def.mpr hx)).1, by simpa using hS.2⟩,
      Finset.mem_filter.mpr ⟨mem_univ _, S.nodup⟩, by ext x; exact Multiset.mem_toFinset⟩

/-- `Q(x) * E(x) = E(x^2)` in finite convolution form, yielding the pentagonal recurrence for
`qNat`. -/
private lemma qNat_pentagonal_sum (n : ℕ) :
    (∑ m ∈ Finset.range (n + 1), pentCoeff m * (qNat (n - m) : ℤ)) =
      if n % 2 = 0 then pentCoeff (n / 2) else 0 := by
  -- Expand as `∑_{S, T ⊆ Icc 1 n, S.sum + T.sum = n} (-1)^S.card` and toggle `min(S ∆ T)`.
  let Dom : Finset (Finset ℕ × Finset ℕ) :=
    ((Finset.Icc 1 n).powerset ×ˢ (Finset.Icc 1 n).powerset).filter
      (fun ST => (∑ x ∈ ST.1, x) + (∑ x ∈ ST.2, x) = n)
  have hlhs : (∑ m ∈ Finset.range (n + 1), pentCoeff m * (qNat (n - m) : ℤ)) =
      ∑ ST ∈ Dom, (-1 : ℤ) ^ ST.1.card := by
    rw [← sum_fiberwise_of_maps_to (g := fun ST : Finset ℕ × Finset ℕ => ∑ x ∈ ST.1, x)
      (fun ST hST => mem_range.mpr (Nat.lt_succ_of_le (Nat.le.intro (mem_filter.mp hST).2)))]
    refine sum_congr rfl fun m hm => ?_
    have hm_lt : m < n + 1 := mem_range.mp hm
    rw [← euler_pentagonal_finset n m (by omega), qNat_eq_card_subsets n (n - m) (by omega)]
    set A := (Finset.Icc 1 n).powerset.filter (fun S => ∑ x ∈ S, x = m)
    set B := (Finset.Icc 1 n).powerset.filter (fun T => ∑ x ∈ T, x = n - m)
    have hfib : Dom.filter (fun ST => ∑ x ∈ ST.1, x = m) = A ×ˢ B := by
      ext ⟨S, T⟩; simp only [Dom, A, B, mem_filter, mem_product]
      exact ⟨fun ⟨⟨⟨h1, h2⟩, hs⟩, he⟩ => ⟨⟨h1, he⟩, ⟨h2, by omega⟩⟩,
        fun ⟨⟨h1, he1⟩, ⟨h2, he2⟩⟩ => ⟨⟨⟨h1, h2⟩, by omega⟩, he1⟩⟩
    rw [hfib, sum_product]
    simp only [sum_const, nsmul_eq_mul, mul_comm (B.card : ℤ), ← sum_mul]
  rw [hlhs]
  set Diag := Dom.filter (fun ST => ST.1 = ST.2)
  set Off := Dom.filter (fun ST => ST.1 ≠ ST.2)
  have hsplit : (∑ ST ∈ Dom, (-1 : ℤ) ^ ST.1.card) =
      (∑ ST ∈ Diag, (-1 : ℤ) ^ ST.1.card) + (∑ ST ∈ Off, (-1 : ℤ) ^ ST.1.card) := by
    simp only [Diag, Off, sum_filter_add_sum_filter_not]
  have hoff : (∑ ST ∈ Off, (-1 : ℤ) ^ ST.1.card) = 0 := by
    let sw (ST : Finset ℕ × Finset ℕ) : Finset ℕ × Finset ℕ :=
      let D := symmDiff ST.1 ST.2
      if h : D.Nonempty then
        let a := D.min' h
        if a ∈ ST.1 then (ST.1.erase a, insert a ST.2)
        else (insert a ST.1, ST.2.erase a)
      else ST
    have hsw : ∀ ST ∈ Off, sw ST ∈ Off ∧ sw (sw ST) = ST ∧
        (-1 : ℤ) ^ ST.1.card + (-1 : ℤ) ^ (sw ST).1.card = 0 := by
      rintro ⟨S, T⟩ hST
      simp only [Off, Dom, mem_filter, mem_product, mem_powerset] at hST ⊢
      obtain ⟨⟨⟨hS, hT⟩, hsum⟩, hne⟩ := hST
      have hD : (symmDiff S T).Nonempty := nonempty_iff_ne_empty.mpr (by
        intro he; exact hne (symmDiff_eq_bot.mp he))
      set a := (symmDiff S T).min' hD
      have ha : a ∈ symmDiff S T := min'_mem _ hD
      by_cases haS : a ∈ S
      · have haT : a ∉ T := fun h => (mem_symmDiff.mp ha).elim (fun x => x.2 h) (fun x => x.2 haS)
        have h1 : sw (S, T) = (S.erase a, insert a T) := (dif_pos hD).trans (if_pos haS)
        have hSD : symmDiff (S.erase a) (insert a T) = symmDiff S T := by
          ext x; simp only [mem_symmDiff, mem_erase, mem_insert]
          by_cases hxa : x = a
          · subst hxa; simp [haS, haT]
          · simp [hxa]
        rw [h1]
        refine ⟨⟨⟨⟨(erase_subset a S).trans hS, insert_subset_iff.mpr ⟨hS haS, hT⟩⟩, ?_⟩,
            fun h => notMem_erase a S (by dsimp only at h; exact h.symm ▸ mem_insert_self a T)⟩, ?_,
              ?_⟩
        · dsimp only; rw [sum_insert haT]; have := sum_erase_add S id haS;
          simp only [id_eq] at this; omega
        · have hD' : (symmDiff (S.erase a) (insert a T)).Nonempty := hSD.symm ▸ hD
          have hma : (symmDiff (S.erase a) (insert a T)).min' hD' = a := by congr 1
          refine (dif_pos hD').trans ?_
          dsimp only; rw [hma, if_neg (notMem_erase a S), insert_erase haS, erase_insert haT]
        · dsimp only; rw [← card_erase_add_one haS, pow_succ]; ring
      · have haT : a ∈ T := (mem_symmDiff.mp ha).elim (fun x => (haS x.1).elim) (fun x => x.1)
        have h1 : sw (S, T) = (insert a S, T.erase a) := (dif_pos hD).trans (if_neg haS)
        have hSD : symmDiff (insert a S) (T.erase a) = symmDiff S T := by
          ext x; simp only [mem_symmDiff, mem_erase, mem_insert]
          by_cases hxa : x = a
          · subst hxa; simp [haS, haT]
          · simp [hxa]
        rw [h1]
        refine ⟨⟨⟨⟨insert_subset_iff.mpr ⟨hT haT, hS⟩, (erase_subset a T).trans hT⟩, ?_⟩,
            fun h => notMem_erase a T (by dsimp only at h; exact h ▸ mem_insert_self a S)⟩, ?_, ?_⟩
        · dsimp only; rw [sum_insert haS]; have := sum_erase_add T id haT;
          simp only [id_eq] at this; omega
        · have hD' : (symmDiff (insert a S) (T.erase a)).Nonempty := hSD.symm ▸ hD
          have hma : (symmDiff (insert a S) (T.erase a)).min' hD' = a := by congr 1
          refine (dif_pos hD').trans ?_
          dsimp only; rw [hma, if_pos (mem_insert_self a S), erase_insert haS, insert_erase haT]
        · dsimp only; rw [card_insert_of_notMem haS, pow_succ]; ring
    have h2 : 2 * (∑ ST ∈ Off, (-1 : ℤ) ^ ST.1.card) = 0 := by
      rw [two_mul]
      nth_rw 2 [← sum_nbij sw (fun x hx => (hsw x hx).1)
        (fun x₁ h₁ x₂ h₂ h => by rw [← (hsw x₁ h₁).2.1, ← (hsw x₂ h₂).2.1, h])
        (fun x hx => ⟨sw x, (hsw x hx).1, (hsw x hx).2.1⟩) (fun _ _ => rfl)]
      rw [← sum_add_distrib]
      exact sum_eq_zero fun x hx => (hsw x hx).2.2
    omega
  rw [hsplit, hoff, add_zero]
  split_ifs with hev
  · rw [← euler_pentagonal_finset n (n / 2) (Nat.div_le_self n 2)]
    refine sum_nbij Prod.fst ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨S, T⟩ h; simp only [Diag, Dom, mem_filter, mem_product] at h ⊢
      rcases h with ⟨⟨⟨hS, _⟩, hs⟩, rfl⟩; exact ⟨hS, by omega⟩
    · rintro ⟨S₁, T₁⟩ h₁ ⟨S₂, T₂⟩ h₂ h
      have e1 : S₁ = T₁ := (mem_filter.mp h₁).2
      have e2 : S₂ = T₂ := (mem_filter.mp h₂).2
      exact Prod.ext h (e1.symm.trans (h.trans e2))
    · intro S hS
      have hSf : S ∈ (Finset.Icc 1 n).powerset.filter (fun S => (∑ x ∈ S, x) = n / 2) :=
        Finset.mem_coe.mp hS
      have hS1 : S ∈ (Finset.Icc 1 n).powerset := (mem_filter.mp hSf).1
      have hS2 : (∑ x ∈ S, x) = n / 2 := (mem_filter.mp hSf).2
      have hpair : (S, S) ∈ Diag :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hS1, hS1⟩,
          by dsimp only; rw [hS2]; omega⟩, rfl⟩
      exact ⟨(S, S), Finset.mem_coe.mpr hpair, rfl⟩
  · refine sum_eq_zero fun p h => ?_
    rcases p with ⟨S, T⟩
    simp only [Diag, Dom, mem_filter] at h
    rcases h with ⟨⟨_, hs⟩, rfl⟩; omega

private lemma qNat_recurrence (n : ℕ) :
    (qNat n : ℤ) = (if n % 2 = 0 then pentCoeff (n / 2) else 0) +
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (k - 1) *
        ((if pentPos k ≤ n then (qNat (n - pentPos k) : ℤ) else 0) +
         (if pentNeg k ≤ n then (qNat (n - pentNeg k) : ℤ) else 0)) := by
  have h0 := qNat_pentagonal_sum n
  rw [Finset.sum_range_succ', Nat.sub_zero] at h0
  simp only [pentCoeff, ↓reduceIte, one_mul, Nat.add_eq_zero_iff, one_ne_zero, and_false] at h0
  set rhs0 := if n % 2 = 0 then pentCoeff (n / 2) else 0
  have hswap : (∑ m ∈ Finset.range n,
      (∑ k ∈ Finset.Icc 1 (m + 1),
        ((if m + 1 = pentPos k then (-1 : ℤ) ^ k else 0) +
         (if m + 1 = pentNeg k then (-1 : ℤ) ^ k else 0))) * (qNat (n - (m + 1)) : ℤ)) =
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ k *
        ((if pentPos k ≤ n then (qNat (n - pentPos k) : ℤ) else 0) +
         (if pentNeg k ≤ n then (qNat (n - pentNeg k) : ℤ) else 0)) := by
    have hext : ∀ m ∈ Finset.range n,
        (∑ k ∈ Finset.Icc 1 (m + 1),
          ((if m + 1 = pentPos k then (-1 : ℤ) ^ k else 0) +
           (if m + 1 = pentNeg k then (-1 : ℤ) ^ k else 0))) =
        ∑ k ∈ Finset.Icc 1 n,
          ((if m + 1 = pentPos k then (-1 : ℤ) ^ k else 0) +
           (if m + 1 = pentNeg k then (-1 : ℤ) ^ k else 0)) := by
      intro m hm; rw [mem_range] at hm
      refine sum_subset (Icc_subset_Icc_right (by omega)) fun k hk hnot => ?_
      rw [mem_Icc] at hk hnot
      have h1 : m + 1 < pentPos k := lt_of_lt_of_le (by omega) (k_le_pentPos k)
      have h2 : m + 1 < pentNeg k := lt_trans h1 (pentPos_strict k hk.1)
      rw [if_neg (by omega), if_neg (by omega), add_zero]
    calc _ = ∑ m ∈ Finset.range n, ∑ k ∈ Finset.Icc 1 n,
            ((if m + 1 = pentPos k then (-1 : ℤ) ^ k else 0) +
             (if m + 1 = pentNeg k then (-1 : ℤ) ^ k else 0)) * (qNat (n - (m + 1)) : ℤ) :=
          sum_congr rfl fun m hm => by rw [hext m hm, sum_mul]
      _ = ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.range n,
            ((if m + 1 = pentPos k then (-1 : ℤ) ^ k * (qNat (n - (m + 1)) : ℤ) else 0) +
             (if m + 1 = pentNeg k then (-1 : ℤ) ^ k * (qNat (n - (m + 1)) : ℤ) else 0)) := by
          rw [sum_comm]; refine sum_congr rfl fun k _ => sum_congr rfl fun m _ => ?_
          split_ifs <;> ring
      _ = _ := by
          refine sum_congr rfl fun k hk => ?_
          rw [mem_Icc] at hk
          have hp1 : 1 ≤ pentPos k := le_trans hk.1 (k_le_pentPos k)
          have hp2 : 1 ≤ pentNeg k := le_of_lt (lt_of_le_of_lt hp1 (pentPos_strict k hk.1))
          rw [sum_add_distrib, mul_add]
          congr 1
          · by_cases hle : pentPos k ≤ n
            · rw [if_pos hle, sum_eq_single (pentPos k - 1)
                (fun m _ hm => if_neg (by omega))
                (fun h => (h (mem_range.mpr (by omega))).elim),
                if_pos (by omega), show pentPos k - 1 + 1 = pentPos k by omega]
            · rw [if_neg hle, mul_zero]
              exact sum_eq_zero fun m hm => if_neg (by rw [mem_range] at hm; omega)
          · by_cases hle : pentNeg k ≤ n
            · rw [if_pos hle, sum_eq_single (pentNeg k - 1)
                (fun m _ hm => if_neg (by omega))
                (fun h => (h (mem_range.mpr (by omega))).elim),
                if_pos (by omega), show pentNeg k - 1 + 1 = pentNeg k by omega]
            · rw [if_neg hle, mul_zero]
              exact sum_eq_zero fun m hm => if_neg (by rw [mem_range] at hm; omega)
  change (∑ m ∈ Finset.range n, _ * (qNat (n - (m + 1)) : ℤ)) + (qNat n : ℤ) = rhs0 at h0
  rw [hswap] at h0
  have hneg : ∀ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (k - 1) = -((-1 : ℤ) ^ k) := fun k hk => by
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    ring
  have hsum_neg : (∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (k - 1) *
      ((if pentPos k ≤ n then (qNat (n - pentPos k) : ℤ) else 0) +
       (if pentNeg k ≤ n then (qNat (n - pentNeg k) : ℤ) else 0))) =
      -(∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ k *
        ((if pentPos k ≤ n then (qNat (n - pentPos k) : ℤ) else 0) +
         (if pentNeg k ≤ n then (qNat (n - pentNeg k) : ℤ) else 0))) := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun k hk => by rw [hneg k hk, neg_mul]
  change (qNat n : ℤ) = rhs0 + _; rw [hsum_neg]; omega

/-! ### Section 2: Verified finite check `6 ≤ n ≤ 639` via Euler's pentagonal recurrence -/

private lemma nat_beq_false {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact (h (Nat.beq_eq.mp hb)).elim

private def b88 : Nat := Nat.shiftLeft 1 88
private def m96 : Nat := Nat.sub (Nat.shiftLeft 1 96) 1

private def mkEuler (sc : Nat) : Nat → Nat → Bool → Nat → Nat → Nat × Nat
  | 0, _, _, pos, neg => (pos, neg)
  | Nat.succ fuel, k, oddK, pos, neg =>
    let tk := Nat.mul 3 k
    let g1 := Nat.mul sc (Nat.shiftRight (Nat.mul k (Nat.sub tk 1)) 1)
    let g2 := Nat.mul sc (Nat.shiftRight (Nat.mul k (Nat.add tk 1)) 1)
    let t1 := cond (Nat.ble g1 640) (Nat.shiftLeft 1 (Nat.mul 96 g1)) 0
    let t2 := cond (Nat.ble g2 640) (Nat.shiftLeft 1 (Nat.mul 96 g2)) 0
    let s := Nat.add t1 t2
    cond oddK
      (mkEuler sc fuel (Nat.succ k) false pos (Nat.add neg s))
      (mkEuler sc fuel (Nat.succ k) true (Nat.add pos s) neg)

private def hensel (eMod : Nat) : Nat → Nat → Nat → Nat
  | 0, _, p => p
  | Nat.succ rem, d, p =>
    let d2 := Nat.mul 2 d
    let dc := cond (Nat.ble d2 641) d2 641
    let md := Nat.shiftLeft 1 (Nat.mul 96 dc)
    let mk := Nat.sub md 1
    let ep := Nat.land (Nat.mul eMod p) mk
    let p' := Nat.land (Nat.mul p (Nat.sub (Nat.add md 2) ep)) mk
    hensel eMod rem dc p'

private def chkStep (s : Nat × Nat × Nat × Bool) : Nat × Nat × Nat × Bool :=
  cond s.2.2.2
    (let n := s.1
     let pw := s.2.1
     let qw := s.2.2.1
     let p0 := Nat.land pw m96
     let q0 := Nat.land qw m96
     let pw' := Nat.shiftRight pw 96
     let qw' := Nat.shiftRight qw 96
     let p1 := Nat.land pw' m96
     let q1 := Nat.land qw' m96
     let ok := Bool.and (Nat.ble (Nat.succ p0) b88)
       (Bool.and (Nat.ble (Nat.succ q0) b88)
         (Bool.or (Nat.ble n 5) (Nat.ble (Nat.mul p0 q1) (Nat.mul p1 q0))))
     cond ok (Nat.succ n, pw', qw', true) (n, pw, qw, false))
    s

private def chkIter : Nat → (Nat × Nat × Nat × Bool) → Nat × Nat × Nat × Bool
  | 0, s => chkStep s
  | Nat.succ k, s =>
    let s1 := chkIter k s
    cond s1.2.2.2 (chkIter k s1) s1

private def qInitPN (n : Nat) : Nat → Nat × Nat
  | 0 => (0, 0)
  | m + 1 =>
    let k := Nat.add m 1
    let tk := Nat.mul 3 k
    if Nat.beq n (Nat.mul k (Nat.sub tk 1)) || Nat.beq n (Nat.mul k (Nat.add tk 1)) then
      if Nat.beq (Nat.mod k 2) 1 then (0, 1) else (1, 0)
    else qInitPN n m

private def verifyAll : Bool :=
  let md := Nat.shiftLeft 1 61536
  let mk := Nat.sub md 1
  let e1 := mkEuler 1 21 1 true 1 0
  let e2 := mkEuler 2 15 1 true 1 0
  let e1Mod := Nat.sub (Nat.add md e1.1) e1.2
  let e2Mod := Nat.sub (Nat.add md e2.1) e2.2
  let bigP := hensel e1Mod 10 1 1
  let bigQ := Nat.land (Nat.mul e2Mod bigP) mk
  let okP := Nat.beq (Nat.land (Nat.mul e1.1 bigP) mk)
                     (Nat.land (Nat.add 1 (Nat.mul e1.2 bigP)) mk)
  let okQ := Nat.beq (Nat.land (Nat.add (Nat.mul e1.1 bigQ) e2.2) mk)
                     (Nat.land (Nat.add e2.1 (Nat.mul e1.2 bigQ)) mk)
  let st := chkIter 7 (chkIter 9 (0, bigP, bigQ, true))
  let okTop := Bool.and (Nat.ble (Nat.succ (Nat.land st.2.1 m96)) b88)
                        (Nat.ble (Nat.succ (Nat.land st.2.2.1 m96)) b88)
  Bool.and okP (Bool.and okQ (Bool.and st.2.2.2 okTop))

private lemma check640_ok : verifyAll = true := Eq.refl true

private def dig96 (x n : ℕ) : ℕ := (x / 2 ^ (96 * n)) % 2 ^ 96

private lemma land_mk_eq (x s : ℕ) :
    Nat.land x (Nat.sub (Nat.shiftLeft 1 s) 1) = x % 2 ^ s := by
  have h1 : Nat.shiftLeft 1 s = 2 ^ s := by
    change 1 <<< s = 2 ^ s; rw [Nat.shiftLeft_eq, one_mul]
  change x &&& (Nat.shiftLeft 1 s - 1) = x % 2 ^ s
  rw [h1, Nat.and_two_pow_sub_one_eq_mod]

private lemma shl_one_eq (s : ℕ) : Nat.shiftLeft 1 s = 2 ^ s := by
  change 1 <<< s = 2 ^ s; rw [Nat.shiftLeft_eq, one_mul]

private lemma dig96_mod (x n M : ℕ) (hn : n < M) :
    dig96 (x % 2 ^ (96 * M)) n = dig96 x n := by
  unfold dig96
  have hM : 96 * M = 96 * n + (96 + 96 * (M - 1 - n)) := by omega
  rw [hM, pow_add, pow_add, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]

private lemma dig96_one (n : ℕ) : dig96 1 n = if n = 0 then 1 else 0 := by
  unfold dig96
  cases n with
  | zero => simp
  | succ m =>
    rw [if_neg (Nat.succ_ne_zero m), Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega)), Nat.zero_mod]

private lemma dig96_zero (n : ℕ) : dig96 0 n = 0 := by simp [dig96]

private lemma dig96_shl_mul (g x n : ℕ) :
    dig96 (2 ^ (96 * g) * x) n = if g ≤ n then dig96 x (n - g) else 0 := by
  unfold dig96
  by_cases h : g ≤ n
  · rw [if_pos h, show 96 * n = 96 * g + 96 * (n - g) by omega, pow_add,
      Nat.mul_div_mul_left _ _ (by positivity)]
  · rw [if_neg h, show 96 * g = 96 * n + (96 + 96 * (g - 1 - n)) by omega,
      pow_add, pow_add, mul_assoc, mul_assoc,
      Nat.mul_div_cancel_left _ (by positivity), Nat.mul_mod_right]

private lemma dig96_shl (g n : ℕ) :
    dig96 (2 ^ (96 * g)) n = if g = n then 1 else 0 := by
  have h := dig96_shl_mul g 1 n; rw [mul_one, dig96_one] at h
  rw [h]; split_ifs <;> omega

private lemma mod_eq_sum_dig96 (x : ℕ) :
    ∀ M : ℕ, x % 2 ^ (96 * M) = ∑ m ∈ Finset.range M, dig96 x m * 2 ^ (96 * m)
  | 0 => by simp [Nat.mod_one]
  | M + 1 => by
    rw [sum_range_succ, ← mod_eq_sum_dig96 x M]
    have hsp : 2 ^ (96 * (M + 1)) = 2 ^ (96 * M) * 2 ^ 96 := by
      rw [show 96 * (M + 1) = 96 * M + 96 by ring, pow_add]
    have h1 := Nat.div_add_mod (x % 2 ^ (96 * (M + 1))) (2 ^ (96 * M))
    have h2 : x % 2 ^ (96 * (M + 1)) % 2 ^ (96 * M) = x % 2 ^ (96 * M) := by
      rw [hsp, Nat.mod_mul_right_mod]
    have h3 : x % 2 ^ (96 * (M + 1)) / 2 ^ (96 * M) = dig96 x M := by
      rw [hsp, Nat.mod_mul_right_div_self]; rfl
    rw [h2, h3] at h1; linarith [mul_comm (2 ^ (96 * M)) (dig96 x M)]

private lemma sum_dig96_lt :
    ∀ (M : ℕ) (c : ℕ → ℕ), (∀ m < M, c m < 2 ^ 96) →
      ∑ m ∈ Finset.range M, c m * 2 ^ (96 * m) < 2 ^ (96 * M)
  | 0, _, _ => by simp
  | M + 1, c, hc => by
    rw [sum_range_succ, show 96 * (M + 1) = 96 * M + 96 by ring, pow_add]
    have h1 := sum_dig96_lt M c (fun m hm => hc m (Nat.lt_succ_of_lt hm))
    have h2 : c M + 1 ≤ 2 ^ 96 := hc M (Nat.lt_succ_self M)
    have h3 : (c M + 1) * 2 ^ (96 * M) ≤ 2 ^ 96 * 2 ^ (96 * M) :=
      Nat.mul_le_mul_right _ h2
    linarith

private lemma dig96_add_no_carry (x y n : ℕ) (h : ∀ m ≤ n, dig96 x m + dig96 y m < 2 ^ 96) :
    dig96 (x + y) n = dig96 x n + dig96 y n := by
  have hM : (x + y) % 2 ^ (96 * (n + 1)) =
      ∑ m ∈ Finset.range (n + 1), (dig96 x m + dig96 y m) * 2 ^ (96 * m) := by
    have hsum : ∑ m ∈ Finset.range (n + 1), (dig96 x m + dig96 y m) * 2 ^ (96 * m) =
        x % 2 ^ (96 * (n + 1)) + y % 2 ^ (96 * (n + 1)) := by
      rw [mod_eq_sum_dig96 x (n + 1), mod_eq_sum_dig96 y (n + 1), ← sum_add_distrib]
      refine sum_congr rfl fun m _ => by ring
    have hlt := sum_dig96_lt (n + 1) (fun m => dig96 x m + dig96 y m)
      (fun m hm => h m (Nat.lt_succ_iff.mp hm))
    rw [Nat.add_mod, ← hsum, Nat.mod_eq_of_lt hlt]
  rw [← dig96_mod (x + y) n (n + 1) (Nat.lt_succ_self n), hM, sum_range_succ]
  have hlo := sum_dig96_lt n (fun m => dig96 x m + dig96 y m) (fun m hm => h m hm.le)
  change (_ / 2 ^ (96 * n)) % 2 ^ 96 = _
  rw [add_comm, mul_comm _ (2 ^ (96 * n)), Nat.mul_add_div (by positivity),
    Nat.div_eq_of_lt hlo, add_zero, Nat.mod_eq_of_lt (h n le_rfl)]

private lemma dig96_sum_no_carry {ι : Type*} (s : Finset ι) (v : ι → ℕ) (n : ℕ)
    (h : ∀ m ≤ n, ∑ i ∈ s, dig96 (v i) m < 2 ^ 96) :
    dig96 (∑ i ∈ s, v i) n = ∑ i ∈ s, dig96 (v i) n := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty => simp [dig96_zero]
  | insert a s ha ih =>
    have hs : ∀ m ≤ n, ∑ i ∈ s, dig96 (v i) m < 2 ^ 96 := fun m hm => by
      have := h m hm; rw [sum_insert ha] at this; omega
    rw [sum_insert ha, sum_insert ha, dig96_add_no_carry _ _ n (fun m hm => by
      rw [ih m (fun j hj => hs j (hj.trans hm))]
      simpa [sum_insert ha] using h m hm), ih n hs]

private def eTerm (sc k : ℕ) : ℕ :=
  (if sc * (k * (3 * k - 1) / 2) ≤ 640 then 2 ^ (96 * (sc * (k * (3 * k - 1) / 2))) else 0) +
  (if sc * (k * (3 * k + 1) / 2) ≤ 640 then 2 ^ (96 * (sc * (k * (3 * k + 1) / 2))) else 0)

private lemma mkEuler_spec (sc : ℕ) :
    ∀ (fuel k pos neg : ℕ), 1 ≤ k →
      mkEuler sc fuel k (Nat.beq (k % 2) 1) pos neg =
        (pos + ∑ j ∈ Finset.Icc k (k + fuel - 1), (if j % 2 = 0 then eTerm sc j else 0),
         neg + ∑ j ∈ Finset.Icc k (k + fuel - 1), (if j % 2 = 1 then eTerm sc j else 0))
  | 0, k, pos, neg, hk => by rw [Icc_eq_empty (by omega)]; simp [mkEuler]
  | fuel + 1, k, pos, neg, hk => by
    have ht : (let tk := Nat.mul 3 k
        let g1 := Nat.mul sc (Nat.shiftRight (Nat.mul k (Nat.sub tk 1)) 1)
        let g2 := Nat.mul sc (Nat.shiftRight (Nat.mul k (Nat.add tk 1)) 1)
        let t1 := cond (Nat.ble g1 640) (Nat.shiftLeft 1 (Nat.mul 96 g1)) 0
        let t2 := cond (Nat.ble g2 640) (Nat.shiftLeft 1 (Nat.mul 96 g2)) 0
        Nat.add t1 t2) = eTerm sc k := by
      have h1 : Nat.mul sc (Nat.shiftRight (Nat.mul k (Nat.sub (Nat.mul 3 k) 1)) 1) =
          sc * (k * (3 * k - 1) / 2) := by
        change sc * ((k * (3 * k - 1)) >>> 1) = _; rw [Nat.shiftRight_eq_div_pow]
      have h2 : Nat.mul sc (Nat.shiftRight (Nat.mul k (Nat.add (Nat.mul 3 k) 1)) 1) =
          sc * (k * (3 * k + 1) / 2) := by
        change sc * ((k * (3 * k + 1)) >>> 1) = _; rw [Nat.shiftRight_eq_div_pow]
      have hc : ∀ g : ℕ, cond (Nat.ble g 640) (Nat.shiftLeft 1 (Nat.mul 96 g)) 0 =
          if g ≤ 640 then 2 ^ (96 * g) else 0 := fun g => by
        by_cases hg : g ≤ 640
        · rw [Nat.ble_eq.mpr hg, if_pos hg]; exact shl_one_eq (96 * g)
        · have hf : Nat.ble g 640 = false :=
            Bool.eq_false_iff.mpr fun ht => hg (Nat.le_of_ble_eq_true ht)
          rw [hf, if_neg hg]; rfl
      dsimp only; rw [h1, h2, hc, hc]; rfl
    have hsp : Finset.Icc k (k + (fuel + 1) - 1) = insert k (Finset.Icc (k + 1) (k + fuel)) := by
      ext j; simp only [mem_Icc, mem_insert]; omega
    unfold mkEuler; dsimp only; rw [ht]
    by_cases ho : k % 2 = 1
    · have hfl : Nat.beq ((k + 1) % 2) 1 = false := nat_beq_false (by omega)
      rw [Nat.beq_eq.mpr ho]; dsimp only [cond]
      rw [show k.succ = k + 1 from rfl, ← hfl,
        show neg.add (eTerm sc k) = neg + eTerm sc k from rfl,
        mkEuler_spec sc fuel (k + 1) pos (neg + eTerm sc k) (by omega),
        show k + 1 + fuel - 1 = k + fuel by omega, hsp,
        sum_insert (by simp only [mem_Icc]; omega), sum_insert (by simp only [mem_Icc]; omega),
        if_neg (by omega), if_pos ho, zero_add, add_assoc]
    · have he : k % 2 = 0 := by omega
      have hfl : Nat.beq ((k + 1) % 2) 1 = true := Nat.beq_eq.mpr (by omega)
      rw [nat_beq_false ho]; dsimp only [cond]
      rw [show k.succ = k + 1 from rfl, ← hfl,
        show pos.add (eTerm sc k) = pos + eTerm sc k from rfl,
        mkEuler_spec sc fuel (k + 1) (pos + eTerm sc k) neg (by omega),
        show k + 1 + fuel - 1 = k + fuel by omega, hsp,
        sum_insert (by simp only [mem_Icc]; omega), sum_insert (by simp only [mem_Icc]; omega),
        if_pos he, if_neg ho, zero_add, add_assoc]

private def eSum (sc m r : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 m, if j % 2 = r then eTerm sc j else 0

private lemma mkEuler_one (sc fuel : ℕ) :
    mkEuler sc fuel 1 true 1 0 = (1 + eSum sc fuel 0, eSum sc fuel 1) := by
  have h := mkEuler_spec sc fuel 1 1 0 le_rfl
  have hb : Nat.beq (1 % 2) 1 = true := rfl
  have hf : 1 + fuel - 1 = fuel := by omega
  rw [hb, hf, zero_add] at h; exact h

private lemma mkEuler_fst (sc fuel : ℕ) :
    (mkEuler sc fuel 1 true 1 0).1 = 1 + eSum sc fuel 0 :=
  congrArg Prod.fst (mkEuler_one sc fuel)

private lemma mkEuler_snd (sc fuel : ℕ) :
    (mkEuler sc fuel 1 true 1 0).2 = eSum sc fuel 1 :=
  congrArg Prod.snd (mkEuler_one sc fuel)

private lemma dig96_eTerm_mul (k x n : ℕ) (hn : n ≤ 640) (hx : ∀ m ≤ n, dig96 x m < 2 ^ 88) :
    dig96 (eTerm 1 k * x) n =
      (if k * (3 * k - 1) / 2 ≤ n then dig96 x (n - k * (3 * k - 1) / 2) else 0) +
      (if k * (3 * k + 1) / 2 ≤ n then dig96 x (n - k * (3 * k + 1) / 2) else 0) := by
  have hsingle : ∀ g m : ℕ, m ≤ n →
      dig96 ((if g ≤ 640 then 2 ^ (96 * g) else 0) * x) m =
        if g ≤ m then dig96 x (m - g) else 0 := fun g m hm => by
    by_cases hg : g ≤ 640
    · rw [if_pos hg, dig96_shl_mul]
    · rw [if_neg hg, zero_mul, dig96_zero, if_neg (by omega)]
  unfold eTerm; simp only [one_mul]; rw [add_mul, dig96_add_no_carry _ _ n (fun m hm => by
    rw [hsingle _ m hm, hsingle _ m hm]
    have h1 : (if k * (3 * k - 1) / 2 ≤ m then dig96 x (m - k * (3 * k - 1) / 2) else 0)
      < 2 ^ 88 := by
      split_ifs <;> [exact hx _ (by omega); norm_num]
    have h2 : (if k * (3 * k + 1) / 2 ≤ m then dig96 x (m - k * (3 * k + 1) / 2) else 0)
      < 2 ^ 88 := by
      split_ifs <;> [exact hx _ (by omega); norm_num]
    omega), hsingle _ n le_rfl, hsingle _ n le_rfl]

private lemma dig96_eTerm_mul_lt (k x m : ℕ) (hm : m ≤ 640) (hx : ∀ j ≤ m, dig96 x j < 2 ^ 88) :
    dig96 (eTerm 1 k * x) m ≤ 2 * 2 ^ 88 := by
  rw [dig96_eTerm_mul k x m hm hx]
  have h1 : (if k * (3 * k - 1) / 2 ≤ m then dig96 x (m - k * (3 * k - 1) / 2) else 0) < 2 ^ 88 :=
    by
    split_ifs <;> [exact hx _ (by omega); norm_num]
  have h2 : (if k * (3 * k + 1) / 2 ≤ m then dig96 x (m - k * (3 * k + 1) / 2) else 0) < 2 ^ 88 :=
    by
    split_ifs <;> [exact hx _ (by omega); norm_num]
  omega

private lemma dig96_eTerm2 (k n : ℕ) (hn : n ≤ 640) :
    dig96 (eTerm 2 k) n =
      (if 2 * (k * (3 * k - 1) / 2) = n then 1 else 0) +
      (if 2 * (k * (3 * k + 1) / 2) = n then 1 else 0) := by
  have hs : ∀ g m : ℕ, m ≤ 640 →
      dig96 (if g ≤ 640 then 2 ^ (96 * g) else 0) m = if g = m then 1 else 0 := fun g m hm => by
    by_cases hg : g ≤ 640
    · rw [if_pos hg, dig96_shl]
    · rw [if_neg hg, dig96_zero, if_neg (by omega)]
  unfold eTerm; rw [dig96_add_no_carry _ _ n (fun m hm => by
    rw [hs _ m (hm.trans hn), hs _ m (hm.trans hn)]
    split_ifs <;> norm_num), hs _ n hn, hs _ n hn]

private lemma two_dvd_pent (a b : ℕ) (hb : b % 2 = 1) : 2 ∣ a * (3 * a + b) := by
  rcases Nat.even_or_odd a with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · exact ⟨r * (3 * (r + r) + b), by ring⟩
  · exact ⟨(2 * r + 1) * ((3 * (2 * r + 1) + b) / 2), by
      have : 2 * ((3 * (2 * r + 1) + b) / 2) = 3 * (2 * r + 1) + b := by omega
      nlinarith⟩

private lemma two_mul_pent_sub (k : ℕ) (hk : 1 ≤ k) : 2 * (k * (3 * k - 1) / 2) = k * (3 * k - 1)
  := by
  refine Nat.mul_div_cancel' ?_
  cases k with
  | zero => omega
  | succ u =>
    rw [show (u + 1) * (3 * (u + 1) - 1) = u * (3 * u + 5) + 2 by
      show (u + 1) * (3 * u + 2) = u * (3 * u + 5) + 2; ring]
    exact (two_dvd_pent u 5 rfl).add ⟨1, rfl⟩

private lemma two_mul_pent_add (k : ℕ) : 2 * (k * (3 * k + 1) / 2) = k * (3 * k + 1) :=
  Nat.mul_div_cancel' (two_dvd_pent k 1 rfl)

private lemma qInitPN_eq_e2 (n : ℕ) (hn1 : 1 ≤ n) :
    ∀ m : ℕ, ((qInitPN n m).1 : ℤ) - ((qInitPN n m).2 : ℤ) =
      (∑ k ∈ Finset.Icc 1 m, (if k % 2 = 0 then
          ((if k * (3 * k - 1) = n then (1 : ℕ) else 0) +
           (if k * (3 * k + 1) = n then 1 else 0)) else 0) : ℕ) -
      (∑ k ∈ Finset.Icc 1 m, (if k % 2 = 1 then
          ((if k * (3 * k - 1) = n then (1 : ℕ) else 0) +
           (if k * (3 * k + 1) = n then 1 else 0)) else 0) : ℕ)
  | 0 => by simp [qInitPN]
  | m + 1 => by
    have hsp : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext j; simp only [mem_Icc, mem_insert]; omega
    have hmem : m + 1 ∉ Finset.Icc 1 m := by simp only [mem_Icc]; omega
    rw [hsp, sum_insert hmem, sum_insert hmem]
    set k := m + 1
    have hne12 : ¬(k * (3 * k - 1) = n ∧ k * (3 * k + 1) = n) := by
      have : k * (3 * k - 1) < k * (3 * k + 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      omega
    have hprev_zero : n = k * (3 * k - 1) ∨ n = k * (3 * k + 1) →
        ∀ r : ℕ, ∑ j ∈ Finset.Icc 1 m, (if j % 2 = r then
          ((if j * (3 * j - 1) = n then (1 : ℕ) else 0) +
           (if j * (3 * j + 1) = n then 1 else 0)) else 0) = 0 := by
      intro hmatch r; refine sum_eq_zero fun j hj => ?_
      have hjm : 1 ≤ j ∧ j ≤ m := mem_Icc.mp hj
      have hlt2 : j * (3 * j + 1) < k * (3 * k - 1) := by
        calc j * (3 * j + 1) ≤ m * (3 * m + 1) := Nat.mul_le_mul hjm.2 (by omega)
          _ < (m + 1) * (3 * (m + 1) - 1) := by
            show m * (3 * m + 1) < (m + 1) * (3 * m + 2); nlinarith
      have hlt1 : j * (3 * j - 1) ≤ j * (3 * j + 1) := Nat.mul_le_mul_left j (by omega)
      have hlt3 : k * (3 * k - 1) ≤ k * (3 * k + 1) := Nat.mul_le_mul_left k (by omega)
      have h1 : j * (3 * j - 1) ≠ n := by omega
      have h2 : j * (3 * j + 1) ≠ n := by omega
      rw [if_neg h1, if_neg h2, add_zero, ite_self]
    unfold qInitPN
    change ((if (Nat.beq n (k * (3 * k - 1)) || Nat.beq n (k * (3 * k + 1))) = true then
        if Nat.beq (k % 2) 1 = true then (0, 1) else (1, 0)
      else qInitPN n m).1 : ℤ) -
      ((if (Nat.beq n (k * (3 * k - 1)) || Nat.beq n (k * (3 * k + 1))) = true then
        if Nat.beq (k % 2) 1 = true then (0, 1) else (1, 0)
      else qInitPN n m).2 : ℤ) = _
    by_cases hm : n = k * (3 * k - 1) ∨ n = k * (3 * k + 1)
    · have hb : (Nat.beq n (k * (3 * k - 1)) || Nat.beq n (k * (3 * k + 1))) = true := by
        rcases hm with h | h <;> simp [Nat.beq_eq.mpr h]
      have hval : (if k * (3 * k - 1) = n then (1 : ℕ) else 0) +
          (if k * (3 * k + 1) = n then 1 else 0) = 1 := by
        rcases hm with h | h
        · rw [if_pos h.symm, if_neg (by omega)]
        · rw [if_neg (by omega), if_pos h.symm]
      rw [if_pos hb, hprev_zero hm 0, hprev_zero hm 1, add_zero, add_zero, hval]
      by_cases ho : k % 2 = 1
      · rw [if_pos (Nat.beq_eq.mpr ho), if_neg (by omega), if_pos ho]
      · rw [if_neg (by simp [nat_beq_false ho]), if_pos (by omega), if_neg ho]
    · have hb : (Nat.beq n (k * (3 * k - 1)) || Nat.beq n (k * (3 * k + 1))) = false := by
        simp [nat_beq_false (show n ≠ k * (3 * k - 1) by omega),
          nat_beq_false (show n ≠ k * (3 * k + 1) by omega)]
      rw [if_neg (by simp [hb]), if_neg (show k * (3 * k - 1) ≠ n by omega),
        if_neg (show k * (3 * k + 1) ≠ n by omega), add_zero, ite_self, ite_self, zero_add,
          zero_add]
      exact qInitPN_eq_e2 n hn1 m

private lemma chkIter_false :
    ∀ (k : Nat) (s : Nat × Nat × Nat × Bool), s.2.2.2 = false → (chkIter k s).2.2.2 = false
  | 0, ⟨_, _, _, false⟩, _ => rfl
  | 0, ⟨_, _, _, true⟩, h => by cases h
  | k + 1, s, h => by
    unfold chkIter; dsimp only
    have h1 := chkIter_false k s h; rw [h1]; exact h1

private lemma dig96_eSum1_mul (X : ℕ) (hX : ∀ m ≤ 640, dig96 X m < 2 ^ 88) (r n : ℕ)
    (hn : n ≤ 640) :
    dig96 (eSum 1 21 r * X) n =
      ∑ j ∈ Finset.Icc 1 21, if j % 2 = r then
        ((if j * (3 * j - 1) / 2 ≤ n then dig96 X (n - j * (3 * j - 1) / 2) else 0) +
         (if j * (3 * j + 1) / 2 ≤ n then dig96 X (n - j * (3 * j + 1) / 2) else 0)) else 0 := by
  have hbd : ∀ m ≤ n, ∑ j ∈ Finset.Icc 1 21,
      dig96 ((if j % 2 = r then eTerm 1 j else 0) * X) m ≤ 42 * 2 ^ 88 := fun m hm => by
    calc ∑ j ∈ Finset.Icc 1 21, dig96 ((if j % 2 = r then eTerm 1 j else 0) * X) m
        ≤ ∑ _j ∈ Finset.Icc 1 21, 2 * 2 ^ 88 := sum_le_sum fun j _ => by
          split_ifs
          · exact dig96_eTerm_mul_lt j X m (hm.trans hn)
              (fun i hi => hX i (hi.trans (hm.trans hn)))
          · rw [zero_mul, dig96_zero]; exact Nat.zero_le _
      _ = 42 * 2 ^ 88 := by rw [sum_const, Nat.card_Icc, smul_eq_mul]; ring
  have h42 : 42 * 2 ^ 88 < 2 ^ 96 := by
    rw [show (96 : ℕ) = 8 + 88 from rfl, pow_add]
    exact Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
  unfold eSum; rw [sum_mul, dig96_sum_no_carry _ _ n (fun m hm => lt_of_le_of_lt (hbd m hm) h42)]
  refine sum_congr rfl fun j _ => ?_
  by_cases hjr : j % 2 = r
  · rw [if_pos hjr, if_pos hjr]; exact dig96_eTerm_mul j X n hn (fun i hi => hX i (hi.trans hn))
  · rw [if_neg hjr, if_neg hjr, zero_mul, dig96_zero]

private lemma dig96_eSum1_mul_le (X : ℕ) (hX : ∀ m ≤ 640, dig96 X m < 2 ^ 88) (r m : ℕ)
    (hm : m ≤ 640) : dig96 (eSum 1 21 r * X) m ≤ 42 * 2 ^ 88 := by
  rw [dig96_eSum1_mul X hX r m hm]
  calc _ ≤ ∑ _j ∈ Finset.Icc 1 21, 2 * 2 ^ 88 := sum_le_sum fun j _ => by
        by_cases hjr : j % 2 = r
        · rw [if_pos hjr]
          have h1 := dig96_eTerm_mul_lt j X m hm (fun i hi => hX i (hi.trans hm))
          rwa [dig96_eTerm_mul j X m hm (fun i hi => hX i (hi.trans hm))] at h1
        · rw [if_neg hjr]; exact Nat.zero_le _
    _ = 42 * 2 ^ 88 := by rw [sum_const, Nat.card_Icc, smul_eq_mul]; ring

private lemma dig96_eSum2 (r n : ℕ) (hn : n ≤ 640) :
    dig96 (eSum 2 15 r) n =
      ∑ j ∈ Finset.Icc 1 15, if j % 2 = r then
        ((if j * (3 * j - 1) = n then 1 else 0) +
         (if j * (3 * j + 1) = n then 1 else 0)) else 0 := by
  have hbd : ∀ m ≤ n, ∑ j ∈ Finset.Icc 1 15,
      dig96 (if j % 2 = r then eTerm 2 j else 0) m ≤ 30 := fun m hm => by
    calc _ ≤ ∑ _j ∈ Finset.Icc 1 15, 2 := sum_le_sum fun j _ => by
          split_ifs
          · rw [dig96_eTerm2 j m (hm.trans hn)]; split_ifs <;> omega
          · rw [dig96_zero]; omega
      _ = 30 := by rw [sum_const, Nat.card_Icc, smul_eq_mul]
  have h30 : 30 < 2 ^ 96 := lt_trans (by norm_num : 30 < 2 ^ 5)
    (Nat.pow_lt_pow_right (by norm_num) (by norm_num))
  unfold eSum; rw [dig96_sum_no_carry _ _ n (fun m hm => lt_of_le_of_lt (hbd m hm) h30)]
  refine sum_congr rfl fun j hj => ?_
  have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
  by_cases hjr : j % 2 = r
  · rw [if_pos hjr, if_pos hjr, dig96_eTerm2 j n hn, two_mul_pent_sub j hj1, two_mul_pent_add j]
  · rw [if_neg hjr, if_neg hjr, dig96_zero]

private lemma pent_sum_trim (f : ℕ → ℕ) (n : ℕ) (hle : n ≤ 640) :
    (∑ k ∈ Finset.Icc 1 21, (-1 : ℤ) ^ (k - 1) *
      ((if k * (3 * k - 1) / 2 ≤ n then (f (n - k * (3 * k - 1) / 2) : ℤ) else 0) +
       (if k * (3 * k + 1) / 2 ≤ n then (f (n - k * (3 * k + 1) / 2) : ℤ) else 0))) =
    ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (k - 1) *
      ((if k * (3 * k - 1) / 2 ≤ n then (f (n - k * (3 * k - 1) / 2) : ℤ) else 0) +
       (if k * (3 * k + 1) / 2 ≤ n then (f (n - k * (3 * k + 1) / 2) : ℤ) else 0)) := by
  by_cases hn21 : n ≤ 21
  · refine (sum_subset (Icc_subset_Icc_right hn21) fun k hk hnot => ?_).symm
    rw [mem_Icc] at hk hnot
    have h1 : k * 2 ≤ k * (3 * k - 1) := Nat.mul_le_mul_left k (by omega)
    have h2 : k * 2 ≤ k * (3 * k + 1) := Nat.mul_le_mul_left k (by omega)
    rw [if_neg (by omega), if_neg (by omega), add_zero, mul_zero]
  · refine sum_subset (Icc_subset_Icc_right (by omega)) fun k hk hnot => ?_
    rw [mem_Icc] at hk hnot
    have h1 : 22 * 65 ≤ k * (3 * k - 1) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : 22 * 67 ≤ k * (3 * k + 1) := Nat.mul_le_mul (by omega) (by omega)
    rw [if_neg (by omega), if_neg (by omega), add_zero, mul_zero]

private lemma pent_alt_diff (X n : ℕ) :
    ((∑ j ∈ Finset.Icc 1 21, if j % 2 = 1 then
        ((if j * (3 * j - 1) / 2 ≤ n then dig96 X (n - j * (3 * j - 1) / 2) else 0) +
         (if j * (3 * j + 1) / 2 ≤ n then dig96 X (n - j * (3 * j + 1) / 2) else 0)) else 0 : ℕ)
           : ℤ) -
    ((∑ j ∈ Finset.Icc 1 21, if j % 2 = 0 then
        ((if j * (3 * j - 1) / 2 ≤ n then dig96 X (n - j * (3 * j - 1) / 2) else 0) +
         (if j * (3 * j + 1) / 2 ≤ n then dig96 X (n - j * (3 * j + 1) / 2) else 0)) else 0 : ℕ)
           : ℤ) =
    ∑ j ∈ Finset.Icc 1 21, (-1 : ℤ) ^ (j - 1) *
      ((if j * (3 * j - 1) / 2 ≤ n then (dig96 X (n - j * (3 * j - 1) / 2) : ℤ) else 0) +
       (if j * (3 * j + 1) / 2 ≤ n then (dig96 X (n - j * (3 * j + 1) / 2) : ℤ) else 0)) := by
  push_cast; rw [← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
  by_cases ho : j % 2 = 1
  · have hev : Even (j - 1) := ⟨(j - 1) / 2, by omega⟩
    rw [if_pos ho, if_neg (show j % 2 ≠ 0 by omega), hev.neg_one_pow, one_mul]; ring
  · have hod : Odd (j - 1) := ⟨(j - 2) / 2, by omega⟩
    rw [if_neg ho, if_pos (show j % 2 = 0 by omega), hod.neg_one_pow, neg_one_mul]; ring

private lemma pent_congr_step (X : ℕ) (f : ℕ → ℕ) (u : ℕ) (hn : u + 1 ≤ 640)
    (ih : ∀ m < u + 1, m ≤ 640 → dig96 X m = f m) :
    ∑ j ∈ Finset.Icc 1 (u + 1), (-1 : ℤ) ^ (j - 1) *
      ((if j * (3 * j - 1) / 2 ≤ u + 1 then (dig96 X (u + 1 - j * (3 * j - 1) / 2) : ℤ) else 0) +
       (if j * (3 * j + 1) / 2 ≤ u + 1 then (dig96 X (u + 1 - j * (3 * j + 1) / 2) : ℤ) else 0)) =
    ∑ j ∈ Finset.Icc 1 (u + 1), (-1 : ℤ) ^ (j - 1) *
      ((if j * (3 * j - 1) / 2 ≤ u + 1 then (f (u + 1 - j * (3 * j - 1) / 2) : ℤ) else 0) +
       (if j * (3 * j + 1) / 2 ≤ u + 1 then (f (u + 1 - j * (3 * j + 1) / 2) : ℤ) else 0)) := by
  refine sum_congr rfl fun j hj => ?_
  have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
  have hg1 : 1 ≤ j * (3 * j - 1) / 2 := by
    have : 1 * 2 ≤ j * (3 * j - 1) := Nat.mul_le_mul hj1 (by omega); omega
  have hg2 : 1 ≤ j * (3 * j + 1) / 2 := by
    have : 1 * 4 ≤ j * (3 * j + 1) := Nat.mul_le_mul hj1 (by omega); omega
  congr 1; congr 1
  · split_ifs <;> [rw [ih _ (by omega) (by omega)]; rfl]
  · split_ifs <;> [rw [ih _ (by omega) (by omega)]; rfl]

private lemma pent_zero_sum1 (X r : ℕ) :
    ∑ j ∈ Finset.Icc 1 21, (if j % 2 = r then
      ((if j * (3 * j - 1) / 2 ≤ 0 then dig96 X (0 - j * (3 * j - 1) / 2) else 0) +
       (if j * (3 * j + 1) / 2 ≤ 0 then dig96 X (0 - j * (3 * j + 1) / 2) else 0)) else 0) = 0 :=
  sum_eq_zero fun j hj => by
    have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
    have h1 : 1 * 2 ≤ j * (3 * j - 1) := Nat.mul_le_mul hj1 (by omega)
    have h2 : 1 * 4 ≤ j * (3 * j + 1) := Nat.mul_le_mul hj1 (by omega)
    rw [if_neg (not_le_of_gt (by omega)), if_neg (not_le_of_gt (by omega)), add_zero, ite_self]

private lemma pent_zero_sum2 (r : ℕ) :
    ∑ j ∈ Finset.Icc 1 15, (if j % 2 = r then
      ((if j * (3 * j - 1) = 0 then 1 else 0) +
       (if j * (3 * j + 1) = 0 then 1 else 0)) else 0) = 0 :=
  sum_eq_zero fun j hj => by
    have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
    have h1 : 1 * 2 ≤ j * (3 * j - 1) := Nat.mul_le_mul hj1 (by omega)
    have h2 : 1 * 4 ≤ j * (3 * j + 1) := Nat.mul_le_mul hj1 (by omega)
    rw [if_neg (show j * (3 * j - 1) ≠ 0 by omega),
      if_neg (show j * (3 * j + 1) ≠ 0 by omega), add_zero, ite_self]

private lemma pq_le_digits (pF qF : ℕ → ℕ) (hp0 : pF 0 = 1) (hq0 : qF 0 = 1)
    (hp_rec : ∀ n, 1 ≤ n → (pF n : ℤ) =
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (k - 1) *
        ((if k * (3 * k - 1) / 2 ≤ n then (pF (n - k * (3 * k - 1) / 2) : ℤ) else 0) +
         (if k * (3 * k + 1) / 2 ≤ n then (pF (n - k * (3 * k + 1) / 2) : ℤ) else 0)))
    (hq_rec : ∀ n, 1 ≤ n → n ≤ 640 → (qF n : ℤ) =
      ((qInitPN n 15).1 : ℤ) - ((qInitPN n 15).2 : ℤ) +
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (k - 1) *
        ((if k * (3 * k - 1) / 2 ≤ n then (qF (n - k * (3 * k - 1) / 2) : ℤ) else 0) +
         (if k * (3 * k + 1) / 2 ≤ n then (qF (n - k * (3 * k + 1) / 2) : ℤ) else 0)))
    (e11 e12 e21 e22 bigP bigQ : ℕ)
    (he1_1 : e11 = 1 + eSum 1 21 0) (he1_2 : e12 = eSum 1 21 1)
    (he2_1 : e21 = 1 + eSum 2 15 0) (he2_2 : e22 = eSum 2 15 1)
    (hdigP : ∀ m ≤ 640, dig96 bigP m < 2 ^ 88) (hdigQ : ∀ m ≤ 640, dig96 bigQ m < 2 ^ 88)
    (heqP : ∀ n ≤ 640, dig96 (e11 * bigP) n = dig96 (1 + e12 * bigP) n)
    (heqQ : ∀ n ≤ 640, dig96 (e11 * bigQ + e22) n = dig96 (e21 + e12 * bigQ) n)
    (hmo_all : ∀ m, 5 < m → m < 640 →
      dig96 bigP m * dig96 bigQ (m + 1) ≤ dig96 bigP (m + 1) * dig96 bigQ m) :
    ∀ n, 5 < n → n < 640 → (pF n : ℤ) * qF (n + 1) ≤ (pF (n + 1) : ℤ) * qF n := by
  have h44 : 2 ^ 88 + 42 * 2 ^ 88 + 30 < 2 ^ 96 := by
    have h1 : 44 * 2 ^ 88 ≤ 2 ^ 96 := by
      rw [show (96 : ℕ) = 8 + 88 from rfl, pow_add]
      exact Nat.mul_le_mul_right _ (by norm_num)
    have h2 : 30 < 2 ^ 88 := lt_trans (by norm_num : 30 < 2 ^ 5)
      (Nat.pow_lt_pow_right (by norm_num) (by norm_num))
    linarith only [h1, h2]
  have hP_eq : ∀ n ≤ 640, dig96 bigP n = pF n := by
    intro n; induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      have hd : dig96 (e11 * bigP) n = dig96 (1 + e12 * bigP) n := heqP n hn
      rw [he1_1, add_mul, one_mul, dig96_add_no_carry _ _ n (fun m hm =>
          lt_of_le_of_lt (Nat.add_le_add (hdigP m (hm.trans hn)).le
            (dig96_eSum1_mul_le bigP hdigP 0 m (hm.trans hn)))
            (lt_of_le_of_lt (Nat.le_add_right _ 30) h44)),
        dig96_eSum1_mul bigP hdigP 0 n hn,
        he1_2, dig96_add_no_carry _ _ n (fun m hm => by
          have h1 : dig96 1 m ≤ 1 := by rw [dig96_one]; split_ifs <;> norm_num
          linarith only [h1, dig96_eSum1_mul_le bigP hdigP 1 m (hm.trans hn), h44]),
        dig96_one, dig96_eSum1_mul bigP hdigP 1 n hn] at hd
      cases n with
      | zero =>
        rw [pent_zero_sum1, pent_zero_sum1, if_pos rfl, add_zero, add_zero] at hd
        rw [hd, hp0]
      | succ u =>
        rw [if_neg (Nat.succ_ne_zero u), zero_add] at hd
        have hd' := congr_arg (Nat.cast (R := ℤ)) hd
        rw [Nat.cast_add] at hd'
        have hdz := eq_sub_of_add_eq hd'
        rw [pent_alt_diff, pent_sum_trim (dig96 bigP) (u + 1) hn,
          pent_congr_step bigP pF u hn ih, ← hp_rec (u + 1) (Nat.succ_pos u)] at hdz
        exact Int.ofNat.inj hdz
  have he2_le : ∀ r m : ℕ, m ≤ 640 → dig96 (eSum 2 15 r) m ≤ 30 := fun r m hm => by
    rw [dig96_eSum2 r m hm]
    calc _ ≤ ∑ _j ∈ Finset.Icc 1 15, 2 := sum_le_sum fun _ _ => by split_ifs <;> norm_num
      _ = 30 := by rw [sum_const, Nat.card_Icc, smul_eq_mul]
  have hQ_eq : ∀ n ≤ 640, dig96 bigQ n = qF n := by
    intro n; induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      have hd : dig96 (e11 * bigQ + e22) n = dig96 (e21 + e12 * bigQ) n := heqQ n hn
      have hde1 : ∀ m ≤ 640,
          dig96 (e11 * bigQ) m = dig96 bigQ m + dig96 (eSum 1 21 0 * bigQ) m :=
        fun m hm => by
          rw [he1_1, add_mul, one_mul, dig96_add_no_carry _ _ m (fun i hi => by
            linarith only [hdigQ i (hi.trans hm), dig96_eSum1_mul_le bigQ hdigQ 0 i (hi.trans hm),
              h44])]
      have hde2 : ∀ m ≤ 640, dig96 e21 m = dig96 1 m + dig96 (eSum 2 15 0) m :=
        fun m hm => by
          rw [he2_1, dig96_add_no_carry _ _ m (fun i hi => by
            have h1 : dig96 1 i ≤ 1 := by rw [dig96_one]; split_ifs <;> norm_num
            linarith only [h1, he2_le 0 i (hi.trans hm), h44])]
      rw [dig96_add_no_carry _ _ n (fun m hm => by
          rw [hde1 m (hm.trans hn), he2_2]
          linarith only [hdigQ m (hm.trans hn), dig96_eSum1_mul_le bigQ hdigQ 0 m (hm.trans hn),
            he2_le 1 m (hm.trans hn), h44]),
        hde1 n hn, dig96_eSum1_mul bigQ hdigQ 0 n hn, he2_2, dig96_eSum2 1 n hn,
        dig96_add_no_carry _ _ n (fun m hm => by
          rw [hde2 m (hm.trans hn), he1_2]
          have h1 : dig96 1 m ≤ 1 := by rw [dig96_one]; split_ifs <;> norm_num
          linarith only [h1, he2_le 0 m (hm.trans hn),
            dig96_eSum1_mul_le bigQ hdigQ 1 m (hm.trans hn), h44]),
        hde2 n hn, dig96_one, dig96_eSum2 0 n hn, he1_2, dig96_eSum1_mul bigQ hdigQ 1 n hn] at hd
      cases n with
      | zero =>
        rw [pent_zero_sum1, pent_zero_sum1, pent_zero_sum2, pent_zero_sum2, if_pos rfl,
          add_zero, add_zero, add_zero, add_zero] at hd
        rw [hd, hq0]
      | succ u =>
        rw [if_neg (Nat.succ_ne_zero u), zero_add] at hd
        have hdz : (dig96 bigQ (u + 1) : ℤ) =
            ((qInitPN (u + 1) 15).1 : ℤ) - ((qInitPN (u + 1) 15).2 : ℤ) +
            ∑ j ∈ Finset.Icc 1 21, (-1 : ℤ) ^ (j - 1) *
              ((if j * (3 * j - 1) / 2 ≤ u + 1 then (dig96 bigQ (u + 1 - j * (3 * j - 1) / 2) : ℤ)
                else 0) +
               (if j * (3 * j + 1) / 2 ≤ u + 1 then (dig96 bigQ (u + 1 - j * (3 * j + 1) / 2) : ℤ)
                 else 0)) := by
          have hd' := congr_arg (Nat.cast (R := ℤ)) hd
          rw [Nat.cast_add, Nat.cast_add, Nat.cast_add] at hd'
          linarith only [hd', qInitPN_eq_e2 (u + 1) (Nat.succ_pos u) 15,
            pent_alt_diff bigQ (u + 1)]
        rw [pent_sum_trim (dig96 bigQ) (u + 1) hn, pent_congr_step bigQ qF u hn ih,
          ← hq_rec (u + 1) (Nat.succ_pos u) hn] at hdz
        exact Int.ofNat.inj hdz
  intro n hn5 hn640
  have hmo := hmo_all n hn5 hn640
  rw [hP_eq n hn640.le, hQ_eq n hn640.le, hP_eq (n + 1) hn640, hQ_eq (n + 1) hn640] at hmo
  exact_mod_cast hmo

private lemma pq_le_of_lt_640 (pF qF : ℕ → ℕ) (hp0 : pF 0 = 1) (hq0 : qF 0 = 1)
    (hp_rec : ∀ n, 1 ≤ n → (pF n : ℤ) =
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (k - 1) *
        ((if k * (3 * k - 1) / 2 ≤ n then (pF (n - k * (3 * k - 1) / 2) : ℤ) else 0) +
         (if k * (3 * k + 1) / 2 ≤ n then (pF (n - k * (3 * k + 1) / 2) : ℤ) else 0)))
    (hq_rec : ∀ n, 1 ≤ n → n ≤ 640 → (qF n : ℤ) =
      ((qInitPN n 15).1 : ℤ) - ((qInitPN n 15).2 : ℤ) +
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (k - 1) *
        ((if k * (3 * k - 1) / 2 ≤ n then (qF (n - k * (3 * k - 1) / 2) : ℤ) else 0) +
         (if k * (3 * k + 1) / 2 ≤ n then (qF (n - k * (3 * k + 1) / 2) : ℤ) else 0))) :
    ∀ n, 5 < n → n < 640 → (pF n : ℤ) * qF (n + 1) ≤ (pF (n + 1) : ℤ) * qF n := by
  have hv := check640_ok
  unfold verifyAll at hv; dsimp only at hv
  set md := Nat.shiftLeft 1 61536
  set mk := Nat.sub md 1
  set e1 := mkEuler 1 21 1 true 1 0
  set e2 := mkEuler 2 15 1 true 1 0
  set bigP := hensel (Nat.sub (Nat.add md e1.1) e1.2) 10 1 1
  set bigQ := Nat.land (Nat.mul (Nat.sub (Nat.add md e2.1) e2.2) bigP) mk
  set st := chkIter 7 (chkIter 9 (0, bigP, bigQ, true))
  rcases Bool.and_eq_true_iff.mp hv with ⟨hokP, hv1⟩
  rcases Bool.and_eq_true_iff.mp hv1 with ⟨hokQ, hv2⟩
  rcases Bool.and_eq_true_iff.mp hv2 with ⟨hst_ok, htop⟩
  rcases Bool.and_eq_true_iff.mp htop with ⟨htopP, htopQ⟩
  -- Step 1: Extract digit bounds `< 2^88` and adjacent monotonicity from `chkIter`.
  have hland96 : ∀ x : ℕ, Nat.land x m96 = x % 2 ^ 96 := fun x => land_mk_eq x 96
  have hb88 : b88 = 2 ^ 88 := shl_one_eq 88
  let CInv : Nat × Nat × Nat × Bool → Prop := fun s =>
    s.2.1 = bigP / 2 ^ (96 * s.1) ∧ s.2.2.1 = bigQ / 2 ^ (96 * s.1) ∧
    (∀ m < s.1, dig96 bigP m < 2 ^ 88 ∧ dig96 bigQ m < 2 ^ 88) ∧
    (∀ m, 5 < m → m < s.1 → dig96 bigP m * dig96 bigQ (m + 1) ≤ dig96 bigP (m + 1) * dig96 bigQ m)
  have hcstep : ∀ s, CInv s → (chkStep s).2.2.2 = true →
      (chkStep s).1 = s.1 + 1 ∧ CInv (chkStep s) := by
    rintro ⟨n, pw, qw, _ | _⟩ ⟨hpw, hqw, hlt, hmo⟩ hok
    · cases hok
    · unfold chkStep at hok ⊢; dsimp only [cond] at hok ⊢
      dsimp only at hpw hqw hlt hmo
      set okb := Bool.and (Nat.ble (Nat.succ (Nat.land pw m96)) b88)
        (Bool.and (Nat.ble (Nat.succ (Nat.land qw m96)) b88)
          (Bool.or (Nat.ble n 5) (Nat.ble (Nat.mul (Nat.land pw m96)
            (Nat.land (Nat.shiftRight qw 96) m96))
            (Nat.mul (Nat.land (Nat.shiftRight pw 96) m96) (Nat.land qw m96)))))
      have hokb : okb = true := by cases hb : okb <;> [simp [hb] at hok; rfl]
      rw [hokb]; dsimp only [cond]
      have hsh : ∀ X : ℕ, Nat.shiftRight (X / 2 ^ (96 * n)) 96 = X / 2 ^ (96 * (n + 1)) :=
        fun X => by
          change (X / 2 ^ (96 * n)) >>> 96 = _
          rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add,
            show 96 * n + 96 = 96 * (n + 1) by ring]
      rcases Bool.and_eq_true_iff.mp hokb with ⟨hpB, h2⟩
      rcases Bool.and_eq_true_iff.mp h2 with ⟨hqB, h3⟩
      have hp0 : Nat.land pw m96 = dig96 bigP n := by rw [hland96, hpw]; rfl
      have hq0 : Nat.land qw m96 = dig96 bigQ n := by rw [hland96, hqw]; rfl
      have hp1 : Nat.land (Nat.shiftRight pw 96) m96 = dig96 bigP (n + 1) := by
        rw [hland96, hpw, hsh]; rfl
      have hq1 : Nat.land (Nat.shiftRight qw 96) m96 = dig96 bigQ (n + 1) := by
        rw [hland96, hqw, hsh]; rfl
      have hp_lt : dig96 bigP n < 2 ^ 88 := by
        have := Nat.le_of_ble_eq_true hpB; rw [← hb88, ← hp0]; exact this
      have hq_lt : dig96 bigQ n < 2 ^ 88 := by
        have := Nat.le_of_ble_eq_true hqB; rw [← hb88, ← hq0]; exact this
      refine ⟨rfl, by dsimp only; rw [hpw, hsh], by dsimp only; rw [hqw, hsh], fun m hm => ?_,
        fun m hm5 hm => ?_⟩
      · dsimp only at hm
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with h | rfl
        · exact hlt m h
        · exact ⟨hp_lt, hq_lt⟩
      · dsimp only at hm
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with h | rfl
        · exact hmo m hm5 h
        · rcases Bool.or_eq_true_iff.mp h3 with h5 | hle
          · have := Nat.le_of_ble_eq_true h5; omega
          · have := Nat.le_of_ble_eq_true hle
            simpa only [Nat.mul_eq, hp0, hq0, hp1, hq1] using this
  have hciter : ∀ k s, CInv s → (chkIter k s).2.2.2 = true →
      (chkIter k s).1 = s.1 + 2 ^ k ∧ CInv (chkIter k s) := by
    intro k; induction k with
    | zero => intro s hi ho; exact hcstep s hi ho
    | succ k ih =>
      intro s hi ho; unfold chkIter at ho ⊢; dsimp only at ho ⊢
      have h1 : (chkIter k s).2.2.2 = true := by
        cases hb : (chkIter k s).2.2.2 <;> [simp [hb] at ho; rfl]
      rw [h1] at ho ⊢; dsimp only [cond] at ho ⊢
      obtain ⟨hn1, hi1⟩ := ih s hi h1
      obtain ⟨hn2, hi2⟩ := ih (chkIter k s) hi1 ho
      exact ⟨by rw [hn2, hn1]; ring, hi2⟩
  have hci0 : CInv (0, bigP, bigQ, true) :=
    ⟨by simp, by simp, fun _ h => by dsimp at h; omega, fun _ _ h => by dsimp at h; omega⟩
  have hs9 : (chkIter 9 (0, bigP, bigQ, true)).2.2.2 = true := by
    cases hb : (chkIter 9 (0, bigP, bigQ, true)).2.2.2
    · rw [chkIter_false 7 _ hb] at hst_ok; cases hst_ok
    · rfl
  obtain ⟨hn9, hi9⟩ := hciter 9 _ hci0 hs9
  obtain ⟨hn7, hi7⟩ := hciter 7 _ hi9 hst_ok
  have hst_n : st.1 = 640 := by
    change (chkIter 7 _).1 = 640
    rw [hn7, hn9, show (0, bigP, bigQ, true).1 = 0 from rfl]; norm_num
  have hdigP : ∀ m ≤ 640, dig96 bigP m < 2 ^ 88 := fun m hm => by
    rcases lt_or_eq_of_le hm with h | rfl
    · exact (hi7.2.2.1 m (by rw [hst_n]; exact h)).1
    · have := Nat.le_of_ble_eq_true htopP
      rw [hland96, hi7.1, hst_n, hb88] at this; exact this
  have hdigQ : ∀ m ≤ 640, dig96 bigQ m < 2 ^ 88 := fun m hm => by
    rcases lt_or_eq_of_le hm with h | rfl
    · exact (hi7.2.2.1 m (by rw [hst_n]; exact h)).2
    · have := Nat.le_of_ble_eq_true htopQ
      rw [hland96, hi7.2.1, hst_n, hb88] at this; exact this
  -- Step 2: Abstract away `e1`, `e2`, `bigP`, `bigQ` and expand digits with zero carry.
  have h641 : (61536 : ℕ) = 96 * 641 := rfl
  have heqP0 : (e1.1 * bigP) % 2 ^ (96 * 641) = (1 + e1.2 * bigP) % 2 ^ (96 * 641) := by
    have h := Nat.beq_eq.mp hokP
    have h1 := land_mk_eq (Nat.mul e1.1 bigP) 61536
    have h2 := land_mk_eq (Nat.add 1 (Nat.mul e1.2 bigP)) 61536
    rw [h1, h2, h641] at h; exact h
  have heqQ0 : (e1.1 * bigQ + e2.2) % 2 ^ (96 * 641) =
      (e2.1 + e1.2 * bigQ) % 2 ^ (96 * 641) := by
    have h := Nat.beq_eq.mp hokQ
    have h1 := land_mk_eq (Nat.add (Nat.mul e1.1 bigQ) e2.2) 61536
    have h2 := land_mk_eq (Nat.add e2.1 (Nat.mul e1.2 bigQ)) 61536
    rw [h1, h2, h641] at h; exact h
  have hmo0 : ∀ m, 5 < m → m < 640 →
      dig96 bigP m * dig96 bigQ (m + 1) ≤ dig96 bigP (m + 1) * dig96 bigQ m :=
    fun m hm5 hm => hi7.2.2.2 m hm5 (by rw [hst_n]; exact hm)
  exact pq_le_digits pF qF hp0 hq0 hp_rec hq_rec e1.1 e1.2 e2.1 e2.2 bigP bigQ
    (mkEuler_fst 1 21) (mkEuler_snd 1 21) (mkEuler_fst 2 15) (mkEuler_snd 2 15) hdigP hdigQ
    (fun n hn => by
      have h1 := Nat.lt_succ_of_le hn
      rw [← dig96_mod _ n 641 h1, heqP0, dig96_mod _ n 641 h1])
    (fun n hn => by
      have h1 := Nat.lt_succ_of_le hn
      rw [← dig96_mod _ n 641 h1, heqQ0, dig96_mod _ n 641 h1])
    hmo0

private lemma pent_cast (m : ℤ) : ((pent m : ℕ) : ℤ) = m * (3 * m - 1) / 2 := by
  unfold pent
  refine Int.toNat_of_nonneg (Int.ediv_nonneg ?_ (by norm_num))
  rcases le_or_gt m 0 with hm | hm
  · nlinarith
  · have : 1 ≤ m := hm; nlinarith

private lemma two_mul_pent_int (m : ℤ) : 2 * ((pent m : ℕ) : ℤ) = m * (3 * m - 1) := by
  rw [pent_cast]
  have hev : 2 ∣ m * (3 * m - 1) := by
    rcases Int.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨j * (3 * (j + j) - 1), by ring⟩
    · exact ⟨(2 * j + 1) * (3 * j + 1), by ring⟩
  exact Int.mul_ediv_cancel' hev

private lemma two_mul_pent_complex (m : ℤ) :
    (2 : ℂ) * (pent m : ℂ) = (m : ℂ) * (3 * (m : ℂ) - 1) := by
  exact_mod_cast two_mul_pent_int m

private lemma natAbs_le_pent (m : ℤ) : m.natAbs ≤ pent m := by
  zify
  have h2 := two_mul_pent_int m
  have habs := Int.natAbs_eq m
  rcases le_or_gt 0 m with hm | hm
  · rw [abs_of_nonneg hm]
    rcases eq_or_lt_of_le hm with rfl | hpos
    · omega
    · nlinarith
  · rw [abs_of_neg hm]; nlinarith

private noncomputable def genE (z : ℂ) : ℂ :=
  ∑' m : ℤ, (-1 : ℂ) ^ m * z ^ pent m

private lemma summable_genE {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun m : ℤ => (-1 : ℂ) ^ m * z ^ pent m) := by
  have hgeom : Summable (fun k : ℕ => ‖z‖ ^ k) := summable_geometric_of_lt_one (norm_nonneg z) hz
  have hmaj : Summable (fun m : ℤ => ‖z‖ ^ m.natAbs) := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨by simpa using hgeom, by simpa using hgeom⟩
  refine Summable.of_norm_bounded hmaj fun m => ?_
  rw [norm_mul, show ‖(-1 : ℂ) ^ m‖ = 1 by simp, one_mul, norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg z) hz.le (natAbs_le_pent m)

private lemma cpow_half_mul_pos {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : 0 < z.re) :
    ((r : ℂ) * z) ^ (1 / 2 : ℂ) = (Real.sqrt r : ℂ) * z ^ (1 / 2 : ℂ) := by
  have hrz : (r : ℂ) * z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne')
    (fun h => by simp [h] at hz)
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  rw [cpow_def_of_ne_zero hrz, cpow_def_of_ne_zero hz0, Complex.log_ofReal_mul hr hz0,
    add_mul, Complex.exp_add]
  congr 1
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hr.le, cpow_def_of_ne_zero
    (Complex.ofReal_ne_zero.mpr hr.ne'), Complex.ofReal_log hr.le]
  push_cast; rfl

/-- Dedekind's modular transformation for Euler's product `genE (exp (-w))`, proved directly from
`Complex.tsum_exp_neg_quadratic`. -/
private lemma genE_exp_neg_transform {w : ℂ} (hw : 0 < w.re) :
    genE (Complex.exp (-w)) =
      ((2 * Real.pi : ℂ) / w) ^ (1 / 2 : ℂ) *
        Complex.exp (w / 24 - (Real.pi : ℂ) ^ 2 / (6 * w)) *
        genE (Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / w)) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi.ne'
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  let a : ℂ := 3 * w / (2 * Real.pi)
  have ha : 0 < a.re := by
    have : a = ((3 / (2 * Real.pi) : ℝ) : ℂ) * w := by simp [a]; ring
    rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    positivity
  let b : ℂ := w / (4 * Real.pi) + Complex.I / 2
  have hlhs : genE (Complex.exp (-w)) =
      ∑' m : ℤ, Complex.exp (-(Real.pi : ℂ) * a * (m : ℂ) ^ 2 + 2 * Real.pi * b * m) := by
    unfold genE
    refine tsum_congr fun m => ?_
    have hexp : -(Real.pi : ℂ) * a * (m : ℂ) ^ 2 + 2 * Real.pi * b * m =
        -w * (pent m : ℂ) + (m : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
      have hp := two_mul_pent_complex m
      simp only [a, b]
      field_simp
      linear_combination (4 * w) * hp
    rw [hexp, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I, mul_comm,
      ← Complex.exp_nat_mul]
    ring_nf
  rw [hlhs, Complex.tsum_exp_neg_quadratic ha b]
  let f : ℤ → ℂ := fun r => Complex.exp (-(Real.pi : ℂ) / a * ((r : ℂ) + Complex.I * b) ^ 2)
  have hf_eq : ∀ r : ℤ, f r =
      Complex.exp (w / 24) *
        (Complex.exp (-(Real.pi : ℂ) ^ 2 * (2 * (r : ℂ) - 1) ^ 2 / (6 * w)) *
         Complex.exp (-(Real.pi : ℂ) * Complex.I * (2 * (r : ℂ) - 1) / 6)) := by
    intro r
    simp only [f, ← Complex.exp_add]
    congr 1
    simp only [a, b]
    field_simp
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    have hI4 : Complex.I ^ 4 = 1 := by rw [show 4 = 2 + 2 from rfl, pow_add, Complex.I_sq]; ring
    ring_nf; simp only [hI2, hI3, hI4]; ring
  have hw_inv_re : 0 < (w⁻¹).re := by
    rw [Complex.inv_re]; exact div_pos hw (Complex.normSq_pos.mpr hw0)
  have hf_sum : Summable f := by
    have hu : 0 < ((Real.pi : ℂ) ^ 2 / (6 * w)).re := by
      have : (Real.pi : ℂ) ^ 2 / (6 * w) = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) * w⁻¹ := by
        push_cast; ring
      rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      positivity
    set c0 : ℝ := ((Real.pi : ℂ) ^ 2 / (6 * w)).re
    have hmaj : Summable (fun r : ℤ => ‖Complex.exp (w / 24)‖ * Real.exp (-c0 * r.natAbs)) := by
      refine Summable.mul_left _ ?_
      have hg : Summable (fun k : ℕ => (Real.exp (-c0)) ^ k) :=
        summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
      have hg' : Summable (fun k : ℕ => Real.exp (-c0 * k)) :=
        hg.congr fun k => by rw [← Real.exp_nat_mul]; ring_nf
      rw [summable_int_iff_summable_nat_and_neg]
      exact ⟨by simpa using hg', by simpa using hg'⟩
    refine Summable.of_norm_bounded hmaj fun r => ?_
    rw [hf_eq r, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp, Complex.norm_exp]
    have him : (-(Real.pi : ℂ) * Complex.I * (2 * (r : ℂ) - 1) / 6).re = 0 := by
      have : -(Real.pi : ℂ) * Complex.I * (2 * (r : ℂ) - 1) / 6 =
          ((-(Real.pi * (2 * (r : ℝ) - 1) / 6) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero]
    rw [him, Real.exp_zero, mul_one]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    have hre : (-(Real.pi : ℂ) ^ 2 * (2 * (r : ℂ) - 1) ^ 2 / (6 * w)).re =
        -c0 * (2 * (r : ℝ) - 1) ^ 2 := by
      have : -(Real.pi : ℂ) ^ 2 * (2 * (r : ℂ) - 1) ^ 2 / (6 * w) =
          (-((2 * (r : ℝ) - 1) ^ 2) : ℝ) * ((Real.pi : ℂ) ^ 2 / (6 * w)) := by push_cast; ring
      rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      simp [c0]; ring
    rw [hre]
    have hsq : ((r.natAbs : ℕ) : ℝ) ≤ (2 * (r : ℝ) - 1) ^ 2 := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      rcases le_or_gt 0 (r : ℝ) with hr | hr
      · rw [abs_of_nonneg hr]
        rcases le_or_gt 1 r with hr1 | hr1
        · have : (1 : ℝ) ≤ r := by exact_mod_cast hr1
          nlinarith
        · have hr0 : r = 0 := by
            have : (0 : ℤ) ≤ r := by exact_mod_cast hr
            omega
          subst hr0; norm_num
      · rw [abs_of_neg hr]; nlinarith
    nlinarith
  -- Split `∑' r : ℤ, f r` into residue classes `3*k`, `3*k+1`, `3*k+2`.
  have hsplit3 : (∑' r : ℤ, f r) =
      (∑' k : ℤ, f (3 * k)) + (∑' k : ℤ, f (3 * k + 1)) + (∑' k : ℤ, f (3 * k + 2)) := by
    let e : (Fin 3 × ℤ) ≃ ℤ :=
      { toFun := fun p => 3 * p.2 + (p.1.1 : ℤ)
        invFun := fun r => (⟨(r % 3).toNat, by
            have h1 := Int.emod_nonneg r (by norm_num : (3 : ℤ) ≠ 0)
            have h2 := Int.emod_lt_of_pos r (by norm_num : (0 : ℤ) < 3)
            omega⟩, r / 3)
        left_inv := fun ⟨⟨i, hi⟩, k⟩ => by
          ext <;> dsimp <;> omega
        right_inv := fun r => by
          dsimp
          have h1 := Int.emod_nonneg r (by norm_num : (3 : ℤ) ≠ 0)
          rw [Int.toNat_of_nonneg h1]; omega }
    rw [← Equiv.tsum_eq e f, Summable.tsum_prod (f := fun p : Fin 3 × ℤ =>
      f (e p)) (hf_sum.comp_injective e.injective), tsum_fintype, Fin.sum_univ_three]
    simp [e, add_assoc]
  let q' : ℂ := Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / w)
  have hq'_lt : ‖q'‖ < 1 := by
    simp only [q', Complex.norm_exp, Real.exp_lt_one_iff]
    have : -4 * (Real.pi : ℂ) ^ 2 / w = ((-4 * Real.pi ^ 2 : ℝ) : ℂ) * w⁻¹ := by push_cast; ring
    rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_neg_of_neg_of_pos (by nlinarith [sq_pos_of_pos hpi]) hw_inv_re
  have hmod2 : (∑' k : ℤ, f (3 * k + 2)) = 0 := by
    have hpair : ∀ k : ℤ, f (3 * k + 2) + f (3 * (-k - 1) + 2) = 0 := fun k => by
      rw [hf_eq, hf_eq]
      have hsq : (2 * ((3 * (-k - 1) + 2 : ℤ) : ℂ) - 1) ^ 2 =
          (2 * ((3 * k + 2 : ℤ) : ℂ) - 1) ^ 2 := by push_cast; ring
      have he1 : -(Real.pi : ℂ) * Complex.I * (2 * ((3 * k + 2 : ℤ) : ℂ) - 1) / 6 =
          -(k : ℂ) * ((Real.pi : ℂ) * Complex.I) - (Real.pi : ℂ) * Complex.I / 2 := by
        push_cast; ring
      have he2 : -(Real.pi : ℂ) * Complex.I * (2 * ((3 * (-k - 1) + 2 : ℤ) : ℂ) - 1) / 6 =
          ((k + 1 : ℤ) : ℂ) * ((Real.pi : ℂ) * Complex.I) - (Real.pi : ℂ) * Complex.I / 2 := by
        push_cast; ring
      rw [hsq, he1, he2, sub_eq_add_neg (-(k : ℂ) * _), sub_eq_add_neg (((k + 1 : ℤ) : ℂ) * _),
        Complex.exp_add, Complex.exp_add,
        show -(k : ℂ) = ((-k : ℤ) : ℂ) by push_cast; ring,
        Complex.exp_int_mul, Complex.exp_int_mul, Complex.exp_pi_mul_I]
      have hneg : (-1 : ℂ) ^ (-k) + (-1 : ℂ) ^ (k + 1) = 0 := by
        have : (-1 : ℂ) ^ k = 1 ∨ (-1 : ℂ) ^ k = -1 := by
          rcases Int.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
          · left; rw [show j + j = 2 * j by ring, zpow_mul]; norm_num
          · right; rw [zpow_add_one₀ (by norm_num), zpow_mul]; norm_num
        rw [zpow_neg, zpow_add_one₀ (by norm_num)]
        rcases this with h | h <;> norm_num [h]
      linear_combination
        (Complex.exp (w / 24) *
          Complex.exp (-(Real.pi : ℂ) ^ 2 * (2 * ((3 * k + 2 : ℤ) : ℂ) - 1) ^ 2 / (6 * w)) *
          Complex.exp (-((Real.pi : ℂ) * Complex.I / 2))) * hneg
    have hs2 : Summable (fun k : ℤ => f (3 * k + 2)) :=
      hf_sum.comp_injective (fun _ _ h => by omega)
    let inv : ℤ ≃ ℤ := ⟨fun k => -k - 1, fun k => -k - 1, fun k => by dsimp; omega, fun k =>
        by dsimp; omega⟩
    have h2 : (2 : ℂ) * (∑' k : ℤ, f (3 * k + 2)) = 0 := by
      rw [two_mul]
      nth_rw 2 [← Equiv.tsum_eq inv (fun k => f (3 * k + 2))]
      rw [← Summable.tsum_add hs2 (g := fun k => f (3 * inv k +
        2)) (hs2.comp_injective inv.injective)]
      simp only [inv, Equiv.coe_fn_mk, hpair, tsum_zero]
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hmod0 : (∑' k : ℤ, f (3 * k)) =
      Complex.exp ((Real.pi : ℂ) * Complex.I / 6) *
        Complex.exp (w / 24 - (Real.pi : ℂ) ^ 2 / (6 * w)) * genE q' := by
    unfold genE
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [hf_eq]
    have hsq : -(Real.pi : ℂ) ^ 2 * (2 * ((3 * k : ℤ) : ℂ) - 1) ^ 2 / (6 * w) =
        -(Real.pi : ℂ) ^ 2 / (6 * w) + (pent k : ℂ) * (-4 * (Real.pi : ℂ) ^ 2 / w) := by
      have hp := two_mul_pent_complex k
      push_cast; field_simp
      linear_combination 12 * hp
    have hang : -(Real.pi : ℂ) * Complex.I * (2 * ((3 * k : ℤ) : ℂ) - 1) / 6 =
        ((-k : ℤ) : ℂ) * ((Real.pi : ℂ) * Complex.I) + (Real.pi : ℂ) * Complex.I / 6 := by
      push_cast; ring
    have hpm : (-1 : ℂ) ^ (-k) = (-1 : ℂ) ^ k := by
      rcases Int.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [zpow_neg, show j + j = 2 * j by ring, zpow_mul]; norm_num
      · rw [zpow_neg, zpow_add_one₀ (by norm_num), zpow_mul]; norm_num
    rw [hsq, hang, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I,
      hpm, sub_eq_add_neg (w / 24), Complex.exp_add, ← Complex.exp_nat_mul]
    ring
  have hmod1 : (∑' k : ℤ, f (3 * k + 1)) =
      Complex.exp (-(Real.pi : ℂ) * Complex.I / 6) *
        Complex.exp (w / 24 - (Real.pi : ℂ) ^ 2 / (6 * w)) * genE q' := by
    rw [← Equiv.tsum_eq (Equiv.neg ℤ) (fun k => f (3 * k + 1))]
    unfold genE
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    change f (3 * -k + 1) = _; rw [hf_eq]
    have hsq : -(Real.pi : ℂ) ^ 2 * (2 * ((3 * -k + 1 : ℤ) : ℂ) - 1) ^ 2 / (6 * w) =
        -(Real.pi : ℂ) ^ 2 / (6 * w) + (pent k : ℂ) * (-4 * (Real.pi : ℂ) ^ 2 / w) := by
      have hp := two_mul_pent_complex k
      push_cast; field_simp
      linear_combination 12 * hp
    have hang : -(Real.pi : ℂ) * Complex.I * (2 * ((3 * -k + 1 : ℤ) : ℂ) - 1) / 6 =
        (k : ℂ) * ((Real.pi : ℂ) * Complex.I) + (-(Real.pi : ℂ) * Complex.I / 6) := by
      push_cast; ring
    rw [hsq, hang, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I,
      sub_eq_add_neg (w / 24), Complex.exp_add, ← Complex.exp_nat_mul]
    ring
  have hcos : Complex.exp ((Real.pi : ℂ) * Complex.I / 6) +
      Complex.exp (-(Real.pi : ℂ) * Complex.I / 6) = (Real.sqrt 3 : ℂ) := by
    have h1 : (Real.pi : ℂ) * Complex.I / 6 = ((Real.pi / 6 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have h2 : -(Real.pi : ℂ) * Complex.I / 6 = -(((Real.pi / 6 : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [h1, h2]
    rw [Complex.exp_mul_I, Complex.exp_neg, Complex.exp_mul_I]
    have hc : Complex.cos ((Real.pi / 6 : ℝ) : ℂ) = (Real.sqrt 3 : ℂ) / 2 := by
      rw [← Complex.ofReal_cos, Real.cos_pi_div_six]; push_cast; ring
    have hs : Complex.sin ((Real.pi / 6 : ℝ) : ℂ) = 1 / 2 := by
      rw [← Complex.ofReal_sin, Real.sin_pi_div_six]; push_cast; ring
    have hinv : ((Real.sqrt 3 : ℂ) / 2 + 1 / 2 * Complex.I)⁻¹ =
        (Real.sqrt 3 : ℂ) / 2 - 1 / 2 * Complex.I := by
      apply inv_eq_of_mul_eq_one_right
      have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
        exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
      linear_combination (1 / 4 : ℂ) * h3 - (1 / 4 : ℂ) * Complex.I_sq
    rw [hc, hs, hinv]; ring
  have hpref : 1 / a ^ (1 / 2 : ℂ) * (Real.sqrt 3 : ℂ) =
      ((2 * Real.pi : ℂ) / w) ^ (1 / 2 : ℂ) := by
    have hw2 : 0 < (w / (2 * Real.pi)).re := by
      have : w / (2 * Real.pi) = ((1 / (2 * Real.pi) : ℝ) : ℂ) * w := by push_cast; ring
      rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      positivity
    have ha_eq : a = ((3 : ℝ) : ℂ) * (w / (2 * Real.pi)) := by simp [a]; ring
    rw [ha_eq, cpow_half_mul_pos (by norm_num : (0 : ℝ) < 3) hw2]
    have hs3 : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hinv_cpow : ((2 * Real.pi : ℂ) / w) ^ (1 / 2 : ℂ) =
        ((w / (2 * Real.pi)) ^ (1 / 2 : ℂ))⁻¹ := by
      rw [show (2 * Real.pi : ℂ) / w = (w / (2 * Real.pi))⁻¹ by field_simp]
      have harg : (w / (2 * Real.pi)).arg ≠ Real.pi := fun h => by
        have := Complex.arg_eq_pi_iff.mp h; linarith [this.1]
      rw [Complex.inv_cpow _ _ harg]
    rw [hinv_cpow]
    field_simp
  rw [hsplit3, hmod2, add_zero, hmod0, hmod1]
  calc 1 / a ^ (1 / 2 : ℂ) *
        (Complex.exp ((Real.pi : ℂ) * Complex.I / 6) *
          Complex.exp (w / 24 - (Real.pi : ℂ) ^ 2 / (6 * w)) * genE q' +
         Complex.exp (-(Real.pi : ℂ) * Complex.I / 6) *
          Complex.exp (w / 24 - (Real.pi : ℂ) ^ 2 / (6 * w)) * genE q')
      = (1 / a ^ (1 / 2 : ℂ) * (Complex.exp ((Real.pi : ℂ) * Complex.I / 6) +
          Complex.exp (-(Real.pi : ℂ) * Complex.I / 6))) *
          Complex.exp (w / 24 - (Real.pi : ℂ) ^ 2 / (6 * w)) * genE q' := by ring
    _ = _ := by rw [hcos, hpref]

/-- Tail bound `‖genE z - 1‖ ≤ 4 * ‖z‖` whenever `‖z‖ ≤ 1 / 2`. -/
private lemma norm_genE_sub_one_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖genE z - 1‖ ≤ 4 * ‖z‖ := by
  have hlt : ‖z‖ < 1 := lt_of_le_of_lt hz (by norm_num)
  have hs := summable_genE hlt
  have h0 : (-1 : ℂ) ^ (0 : ℤ) * z ^ pent 0 = 1 := by simp [pent]
  have hsplit : genE z - 1 = (∑' k : ℕ, (-1 : ℂ) ^ ((k + 1 : ℕ) : ℤ) * z ^ pent (k + 1)) +
      (∑' k : ℕ, (-1 : ℂ) ^ (-((k + 1 : ℕ) : ℤ)) * z ^ pent (-((k + 1 : ℕ) : ℤ))) := by
    unfold genE
    rw [tsum_int_eq_zero_add_tsum_pnat hs, h0, add_assoc, add_sub_cancel_left]
    have heq : ∀ f : ℤ → ℂ, (∑' p : ℕ+, f p) = ∑' k : ℕ, f (k + 1) := fun f => by
      let ep : ℕ ≃ ℕ+ := ⟨fun k => ⟨k + 1, Nat.succ_pos k⟩, fun p => p.1 - 1,
        fun k => rfl, fun p => Subtype.ext (Nat.sub_add_cancel p.2)⟩
      rw [← Equiv.tsum_eq ep]; congr 1
    rw [heq (fun m => (-1 : ℂ) ^ m * z ^ pent m), heq (fun m => (-1 : ℂ) ^ (-m) * z ^ pent (-m))]
    simp only [Nat.cast_add, Nat.cast_one]
  have hbd : ∀ sgn : ℕ → ℤ, (∀ k, k + 1 ≤ (sgn k).natAbs) →
      ‖∑' k : ℕ, (-1 : ℂ) ^ (sgn k) * z ^ pent (sgn k)‖ ≤ 2 * ‖z‖ := by
    intro sgn hsgn
    have hg : Summable (fun k : ℕ => ‖z‖ ^ (k + 1)) :=
      (summable_geometric_of_lt_one (norm_nonneg z) hlt).comp_injective Nat.succ_injective
    refine le_trans (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => ?_) hg)) ?_
    · rw [norm_mul, show ‖(-1 : ℂ) ^ sgn k‖ = 1 by simp, one_mul, norm_pow]
      exact pow_le_pow_of_le_one (norm_nonneg z) hlt.le
        (le_trans (hsgn k) (natAbs_le_pent (sgn k)))
    · have hle_k : ∀ k, ‖(-1 : ℂ) ^ sgn k * z ^ pent (sgn k)‖ ≤ ‖z‖ ^ (k + 1) := fun k => by
        rw [norm_mul, show ‖(-1 : ℂ) ^ sgn k‖ = 1 by simp, one_mul, norm_pow]
        exact pow_le_pow_of_le_one (norm_nonneg z) hlt.le
          (le_trans (hsgn k) (natAbs_le_pent (sgn k)))
      refine le_trans (Summable.tsum_le_tsum hle_k
        (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle_k hg) hg) ?_
      · have hts : (∑' k : ℕ, ‖z‖ ^ (k + 1)) = ‖z‖ * (1 - ‖z‖)⁻¹ := by
          simp_rw [pow_succ']
          rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg z) hlt]
        rw [hts]
        have hpos : 0 < 1 - ‖z‖ := by linarith
        rw [← div_eq_mul_inv, div_le_iff₀ hpos]; nlinarith [norm_nonneg z]
  rw [hsplit]
  refine le_trans (norm_add_le _ _) ?_
  have h1 := hbd (fun k => ((k + 1 : ℕ) : ℤ)) (fun k => by omega)
  have h2 := hbd (fun k => -((k + 1 : ℕ) : ℤ)) (fun k => by omega)
  simp only [Nat.cast_add, Nat.cast_one] at h1 h2 ⊢
  linarith

/-! ### Section 4: Generating functions, Cauchy integral, and minor-arc bounds -/

/-- Absolute convergence of `∑ a(n) z^n` from uniform finite-sum bounds on `∑ a(n) ‖z‖^n`. -/
private lemma summable_of_partial_bounded {a : ℕ → ℕ} {z : ℂ}
    (hbd : ∃ M : ℝ, ∀ N : ℕ, ∑ n ∈ Finset.range N, (a n : ℝ) * ‖z‖ ^ n ≤ M) :
    Summable (fun n : ℕ => (a n : ℂ) * z ^ n) := by
  obtain ⟨M, hM⟩ := hbd
  have hreal : Summable (fun n : ℕ => (a n : ℝ) * ‖z‖ ^ n) :=
    summable_of_sum_range_le (fun n => by positivity) hM
  refine Summable.of_norm_bounded hreal fun n => ?_
  rw [norm_mul, Complex.norm_natCast, norm_pow]

/-- Finite Euler product bound for `pNat`: for any `0 ≤ r < 1` and `N : ℕ`,
`∑_{n ≤ N} pNat n * r ^ n ≤ ∏_{k = 1}^N (1 - r ^ k)⁻¹`. -/
private lemma sum_pNat_le_prod (N : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑ n ∈ Finset.range (N + 1), (Fintype.card (Nat.Partition n) : ℝ) * r ^ n ≤
      ∏ k ∈ Finset.Icc 1 N, (1 - r ^ k)⁻¹ := by
  -- Expand `∏_{k=1}^N ∑_{m=0}^N r^(k*m) ≤ ∏_{k=1}^N (1 - r^k)⁻¹`, and map each `pt : Partition n`
  -- (`n ≤ N`) injectively to its multiplicity vector `k ↦ pt.parts.count k ∈ range (N + 1)`.
  have hfac : ∀ k ∈ Finset.Icc 1 N,
      ∑ m ∈ Finset.range (N + 1), (r ^ k) ^ m ≤ (1 - r ^ k)⁻¹ := fun k hk => by
    have hrk0 : 0 ≤ r ^ k := pow_nonneg hr0 k
    have hrk1 : r ^ k < 1 := pow_lt_one₀ hr0 hr1 (Nat.pos_iff_ne_zero.mp (mem_Icc.mp hk).1)
    exact (summable_geometric_of_lt_one hrk0 hrk1).sum_le_tsum (Finset.range (N + 1)) (fun m _ =>
      pow_nonneg hrk0 m) |>.trans_eq (tsum_geometric_of_lt_one hrk0 hrk1)
  refine le_trans ?_ (Finset.prod_le_prod (fun k _ => sum_nonneg fun m _ => by positivity) hfac)
  rw [Finset.prod_sum]
  let idx : (Σ n : Fin (N + 1), Nat.Partition n.1) → (∀ k, k ∈ Finset.Icc 1 N → ℕ) :=
    fun s k _ => s.2.parts.count k
  have hmem : ∀ s : Σ n : Fin (N + 1), Nat.Partition n.1,
      idx s ∈ (Finset.Icc 1 N).pi (fun _ => Finset.range (N + 1)) := by
    rintro ⟨⟨n, hn⟩, pt⟩
    rw [mem_pi]; intro k hk; rw [mem_range]
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    have hle : pt.parts.count k * k ≤ pt.parts.sum := by
      obtain ⟨t, ht⟩ :=
        Multiset.le_iff_exists_add.mp (Multiset.le_count_iff_replicate_le.mp (le_refl
          (pt.parts.count k)))
      conv_rhs => rw [ht, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
      omega
    have hs : pt.parts.sum = n := pt.parts_sum
    have hm : pt.parts.count k * 1 ≤ pt.parts.count k * k := Nat.mul_le_mul_left _ hk1
    dsimp only [idx]; omega
  have hinj : Function.Injective idx := by
    rintro ⟨⟨n₁, hn₁⟩, pt₁⟩ ⟨⟨n₂, hn₂⟩, pt₂⟩ h
    have hparts : pt₁.parts = pt₂.parts := by
      ext k
      by_cases hk : k ∈ Finset.Icc 1 N
      · exact congrFun (congrFun h k) hk
      · have hc : ∀ (n : ℕ) (_ : n < N + 1) (pt : Nat.Partition n), pt.parts.count k = 0 := by
          intro n hn pt; rw [Multiset.count_eq_zero]; intro hkm
          have h1 : 1 ≤ k := pt.parts_pos hkm
          have h2 : k ≤ n := pt.parts_sum ▸ Multiset.le_sum_of_mem hkm
          exact hk (mem_Icc.mpr ⟨h1, by omega⟩)
        rw [hc n₁ hn₁ pt₁, hc n₂ hn₂ pt₂]
    have hn : n₁ = n₂ := pt₁.parts_sum.symm.trans (by rw [hparts]; exact pt₂.parts_sum)
    subst hn
    exact Sigma.ext rfl (heq_of_eq (Nat.Partition.ext hparts))
  have hwt : ∀ s : Σ n : Fin (N + 1), Nat.Partition n.1,
      ∏ k ∈ (Finset.Icc 1 N).attach, (r ^ k.1) ^ idx s k.1 k.2 = r ^ s.1.1 := by
    rintro ⟨⟨n, hn⟩, pt⟩
    simp only [idx, ← pow_mul]
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    rw [sum_attach (Finset.Icc 1 N) (fun k => k * pt.parts.count k)]
    have hsub : pt.parts.toFinset ⊆ Finset.Icc 1 N := fun k hk => by
      rw [Multiset.mem_toFinset] at hk
      exact mem_Icc.mpr ⟨pt.parts_pos hk,
        le_trans (pt.parts_sum ▸ Multiset.le_sum_of_mem hk) (by omega)⟩
    rw [← sum_subset hsub (fun k _ hk => by
      rw [Multiset.mem_toFinset] at hk; rw [Multiset.count_eq_zero.mpr hk, mul_zero])]
    have : ∑ k ∈ pt.parts.toFinset, k * pt.parts.count k =
        ∑ k ∈ pt.parts.toFinset, pt.parts.count k • k :=
      sum_congr rfl fun k _ => by rw [smul_eq_mul, mul_comm]
    rw [this, ← Finset.sum_multiset_count, pt.parts_sum]
  calc ∑ n ∈ Finset.range (N + 1), (Fintype.card (Nat.Partition n) : ℝ) * r ^ n
      = ∑ s : Σ n : Fin (N + 1), Nat.Partition n.1, r ^ s.1.1 := by
        rw [Fintype.sum_sigma, Fin.sum_univ_eq_sum_range (fun n =>
          ∑ _ : Nat.Partition n, r ^ n)]
        simp [sum_const, nsmul_eq_mul]
    _ = ∑ f ∈ (Finset.univ.image idx),
          ∏ k ∈ (Finset.Icc 1 N).attach, (r ^ k.1) ^ f k.1 k.2 := by
        rw [sum_image (fun a _ b _ h => hinj h)]
        exact sum_congr rfl fun s _ => (hwt s).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (fun _ hf => by obtain ⟨s, _, rfl⟩ := mem_image.mp hf; exact hmem s)
        (fun _ _ _ => prod_nonneg fun _ _ => by positivity)

private lemma prod_inv_one_sub_pow_bounded {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ M : ℝ, ∀ N : ℕ, ∏ k ∈ Finset.Icc 1 N, (1 - r ^ k)⁻¹ ≤ M := by
  -- For `0 ≤ x < 1`, `(1 - x)⁻¹ ≤ exp (x / (1 - r))` when `x ≤ r`.
  refine ⟨Real.exp ((r / (1 - r)) / (1 - r)), fun N => ?_⟩
  have h1r : 0 < 1 - r := by linarith
  have hterm : ∀ k ∈ Finset.Icc 1 N, (1 - r ^ k)⁻¹ ≤ Real.exp (r ^ k / (1 - r)) := fun k hk => by
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    have hrk : r ^ k ≤ r := le_trans (pow_le_pow_of_le_one hr0 hr1.le hk1) (by simp)
    have hpos : 0 < 1 - r ^ k := by linarith
    rw [inv_le_iff_one_le_mul₀ hpos]
    have h1 : 1 + r ^ k / (1 - r) ≤ Real.exp (r ^ k / (1 - r)) := by
      linarith [Real.add_one_le_exp (r ^ k / (1 - r))]
    have h2 : 1 ≤ (1 - r ^ k) * (1 + r ^ k / (1 - r)) := by
      have hsub : r ^ k ≤ r := hrk
      have : (1 - r ^ k) * (1 + r ^ k / (1 - r)) - 1 = r ^ k * (r - r ^ k) / (1 - r) := by
        field_simp; ring
      have hnn : 0 ≤ r ^ k * (r - r ^ k) / (1 - r) :=
        div_nonneg (mul_nonneg (pow_nonneg hr0 k) (by linarith)) h1r.le
      linarith
    exact h2.trans (by nlinarith)
  refine le_trans (Finset.prod_le_prod (fun k hk => by
    have : r ^ k < 1 := pow_lt_one₀ hr0 hr1 (Nat.pos_iff_ne_zero.mp (mem_Icc.mp hk).1)
    exact inv_nonneg.mpr (by linarith)) hterm) ?_
  rw [← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  rw [← sum_div]
  refine div_le_div_of_nonneg_right ?_ h1r.le
  have hsh : ∑ k ∈ Finset.Icc 1 N, r ^ k = r * ∑ j ∈ Finset.range N, r ^ j := by
    have : Finset.Icc 1 N = (Finset.range N).image (· + 1) := by
      ext k; simp only [mem_Icc, mem_image, mem_range]
      exact ⟨fun h => ⟨k - 1, by omega, by omega⟩, fun ⟨j, hj, he⟩ => by omega⟩
    rw [this, sum_image (fun _ _ _ _ h => by omega), mul_sum]
    exact sum_congr rfl fun j _ => by rw [pow_succ']
  rw [hsh, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left
    (((summable_geometric_of_lt_one hr0 hr1).sum_le_tsum (Finset.range N) (fun j _ =>
      pow_nonneg hr0 j)).trans_eq (tsum_geometric_of_lt_one hr0 hr1)) hr0

/-- Cauchy integral formula for coefficients of any absolutely convergent power series on `‖z‖ < 1`.
-/
private lemma cauchy_coeff_real {a : ℕ → ℕ} {α : ℝ} (hα : 0 < α)
    (hsum : Summable (fun m : ℕ => (a m : ℝ) * (Real.exp (-α)) ^ m)) (n : ℕ) :
    (a n : ℝ) = (1 / (2 * Real.pi)) *
      ∫ θ in (-Real.pi)..Real.pi,
        ((∑' m : ℕ, (a m : ℂ) * (Complex.exp (-((α : ℂ) - Complex.I * θ))) ^ m) *
          Complex.exp ((n : ℂ) * ((α : ℂ) - Complex.I * θ))).re := by
  let r : ℝ := Real.exp (-α)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hnorm : ∀ θ : ℝ, ‖Complex.exp (-((α : ℂ) - Complex.I * θ))‖ = r := fun θ => by
    rw [Complex.norm_exp]
    have : (-((α : ℂ) - Complex.I * θ)).re = -α := by simp
    rw [this]
  let g : ℕ → ℝ → ℝ := fun m θ =>
    ((a m : ℂ) * (Complex.exp (-((α : ℂ) - Complex.I * θ))) ^ m *
      Complex.exp ((n : ℂ) * ((α : ℂ) - Complex.I * θ))).re
  have hg_eq : ∀ m θ, g m θ = (a m : ℝ) * r ^ m * Real.exp (n * α) *
      Real.cos (((m : ℤ) - (n : ℤ)) * θ) := fun m θ => by
    simp only [g]
    have hexp : (Complex.exp (-((α : ℂ) - Complex.I * θ))) ^ m *
        Complex.exp ((n : ℂ) * ((α : ℂ) - Complex.I * θ)) =
        ((r ^ m * Real.exp (n * α) : ℝ) : ℂ) *
          Complex.exp (((((m : ℤ) - (n : ℤ)) : ℝ) * θ : ℝ) * Complex.I) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_pow,
        show (r : ℂ) = Complex.exp (-(α : ℂ)) by simp [r, Complex.ofReal_exp],
        ← Complex.exp_nat_mul, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [mul_assoc, hexp, ← mul_assoc,
      show (a m : ℂ) * ((r ^ m * Real.exp (n * α) : ℝ) : ℂ) =
        (((a m : ℝ) * r ^ m * Real.exp (n * α) : ℝ) : ℂ) by push_cast; ring,
      Complex.exp_mul_I, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero,
        add_zero]
  have hM_sum : Summable (fun m : ℕ => (a m : ℝ) * r ^ m * Real.exp (n * α)) :=
    hsum.mul_right _
  have hpoint : ∀ θ : ℝ,
      ((∑' m : ℕ, (a m : ℂ) * (Complex.exp (-((α : ℂ) - Complex.I * θ))) ^ m) *
        Complex.exp ((n : ℂ) * ((α : ℂ) - Complex.I * θ))).re = ∑' m : ℕ, g m θ := fun θ => by
    have hcs : Summable (fun m : ℕ =>
        (a m : ℂ) * (Complex.exp (-((α : ℂ) - Complex.I * θ))) ^ m) :=
      Summable.of_norm_bounded hsum fun m => by
        rw [norm_mul, Complex.norm_natCast, norm_pow, hnorm θ]
    rw [← hcs.tsum_mul_right, Complex.re_tsum (hcs.mul_right _)]
  simp_rw [hpoint]
  have hsum_int : ∫ θ in (-Real.pi)..Real.pi, ∑' m : ℕ, g m θ =
      ∑' m : ℕ, ∫ θ in (-Real.pi)..Real.pi, g m θ := by
    have hunif : TendstoUniformly (fun K θ => ∑ m ∈ Finset.range K, g m θ)
        (fun θ => ∑' m : ℕ, g m θ) Filter.atTop :=
      tendstoUniformly_tsum_nat hM_sum fun m θ => by
        rw [hg_eq m θ, norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
        exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    have hcont : ∀ m, Continuous (g m) := fun m => by
      rw [show g m = _ from funext (hg_eq m)]
      exact continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    have hcont_inf : Continuous (fun θ => ∑' m : ℕ, g m θ) :=
      hunif.continuous (Filter.Frequently.of_forall fun K => continuous_finsetSum _ fun m _ =>
        hcont m)
    have hlim1 : Filter.Tendsto (fun K => ∑ m ∈ Finset.range K, ∫ θ in (-Real.pi)..Real.pi, g m θ)
        Filter.atTop (nhds (∫ θ in (-Real.pi)..Real.pi, ∑' m : ℕ, g m θ)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      have hε' : 0 < ε / (2 * Real.pi + 1) := div_pos hε (by positivity)
      obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp (Metric.tendstoUniformly_iff.mp hunif (ε / (2 *
        Real.pi + 1)) hε')
      refine ⟨N0, fun K hK => ?_⟩
      rw [dist_eq_norm, ← intervalIntegral.integral_finsetSum (fun m _ =>
        (hcont m).intervalIntegrable _ _),
        ← intervalIntegral.integral_sub
          ((continuous_finsetSum _ fun m _ => hcont m).intervalIntegrable _ _)
          (hcont_inf.intervalIntegrable _ _)]
      refine lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ =>
        le_of_lt (by simpa [dist_eq_norm, norm_sub_rev] using hN0 K hK θ)) ?_
      rw [show |Real.pi - -Real.pi| = 2 * Real.pi by rw [sub_neg_eq_add, ← two_mul,
        abs_of_pos (by positivity)],
        mul_left_comm]
      have hlt1 : 2 * Real.pi / (2 * Real.pi + 1) < 1 :=
        (div_lt_one (by linarith [Real.pi_pos])).mpr (by linarith)
      calc 2 * (ε / (2 * Real.pi + 1) * Real.pi)
          = ε * (2 * Real.pi / (2 * Real.pi + 1)) := by ring
        _ < ε := mul_lt_of_lt_one_right hε hlt1
    have hsumm_i : Summable (fun m : ℕ => ∫ θ in (-Real.pi)..Real.pi, g m θ) :=
      Summable.of_norm_bounded (hM_sum.mul_right (2 * Real.pi)) fun m => by
        refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C :=
          (a m : ℝ) * r ^ m * Real.exp (n * α)) fun θ _ => ?_) ?_
        · rw [hg_eq m θ, norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
          exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
        · rw [abs_of_nonneg (by linarith [Real.pi_pos])]; linarith
    exact tendsto_nhds_unique hlim1 hsumm_i.hasSum.tendsto_sum_nat
  rw [hsum_int]
  have hint_m : ∀ m : ℕ, ∫ θ in (-Real.pi)..Real.pi, g m θ =
      if m = n then (a n : ℝ) * (2 * Real.pi) else 0 := fun m => by
    simp_rw [hg_eq m, intervalIntegral.integral_const_mul]
    by_cases hmn : m = n
    · subst hmn; simp only [sub_self, zero_mul, Real.cos_zero, intervalIntegral.integral_const,
      smul_eq_mul, sub_neg_eq_add, ← two_mul, r, ← Real.exp_nat_mul, mul_neg, mul_assoc,
        ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, ↓reduceIte]
    · rw [if_neg hmn]
      set k : ℤ := (m : ℤ) - (n : ℤ)
      have hk : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
      have hderiv : ∀ θ : ℝ, HasDerivAt (fun t => Real.sin ((k : ℝ) * t) / (k : ℝ))
          (Real.cos ((k : ℝ) * θ)) θ := fun θ => by
        have := ((hasDerivAt_id θ).const_mul (k : ℝ)).sin.div_const (k : ℝ)
        simpa [mul_div_cancel_right₀ _ hk] using this
      have hi : ∫ θ in (-Real.pi)..Real.pi, Real.cos ((k : ℝ) * θ) = 0 := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hderiv θ)
          ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
        simp [mul_neg, Real.sin_neg, Real.sin_int_mul_pi]
      have : ∫ θ in (-Real.pi)..Real.pi, Real.cos (((m : ℤ) - (n : ℤ)) * θ) = 0 := by
          simpa [k] using hi
      rw [this, mul_zero]
  simp_rw [hint_m, tsum_ite_eq]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- Minor-arc bound for `Q(z) = ∏_{j≥0} (1 - z^(2j+1))⁻¹` retaining the `m = 1` AND `m = 2` terms.
Because `log((1 + x)/(1 - x)) = 2(x + x^3/3 + ...)` and `1 + 4x/(1-x)^2` gives:
`‖1 - x e^{iφ}‖ ≥ (1 - x) * exp(x*(1 - cos φ) + (x^2/2)*(1 - cos(2φ)))`! -/
private lemma norm_one_sub_ge_exp_m12 {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (φ : ℝ) :
    (1 - x) * Real.exp (x * (1 - Real.cos φ) + x ^ 2 / 2 * (1 - Real.cos (2 * φ))) ≤
      ‖1 - (x : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖ := by
  -- Use Mathlib's `Complex.hasSum_taylorSeries_neg_log`: `-log(1 - z) = ∑_{m≥1} z^m / m` for `‖z‖ <
  -- 1`.
  let z : ℂ := (x : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
  have hz : ‖z‖ = x := by
    simp only [z, norm_mul, Complex.norm_of_nonneg hx0.le]
    have : ‖Complex.exp ((φ : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
    rw [this, mul_one]
  have hz1 : ‖z‖ < 1 := hz.symm ▸ hx1
  have h1z : 1 - z ≠ 0 := fun h => by
    have : (1 : ℂ) = z := sub_eq_zero.mp h
    have := congrArg norm this; simp [hz] at this; linarith
  have hs_z := Complex.hasSum_taylorSeries_neg_log hz1
  have hxC : ‖(x : ℂ)‖ < 1 := by rwa [Complex.norm_of_nonneg hx0.le]
  have hs_x := Complex.hasSum_taylorSeries_neg_log hxC
  have hre_z : HasSum (fun m : ℕ => (z ^ m / (m : ℂ)).re) (-(Complex.log (1 - z)).re) := by
    simpa using (Complex.reCLM.hasSum hs_z)
  have hre_x : HasSum (fun m : ℕ => (((x : ℂ) ^ m / (m : ℂ)).re))
      (-(Complex.log (1 - (x : ℂ))).re) := by
    simpa using (Complex.reCLM.hasSum hs_x)
  have hdiff := hre_x.sub hre_z
  have hterm : ∀ m : ℕ, ((x : ℂ) ^ m / (m : ℂ)).re - (z ^ m / (m : ℂ)).re =
      if m = 0 then 0 else x ^ m / (m : ℝ) * (1 - Real.cos ((m : ℝ) * φ)) := fun m => by
    rcases m with _ | m'
    · simp
    · set m := m' + 1
      rw [if_neg (Nat.succ_ne_zero m')]
      have hzm : z ^ m = ((x ^ m : ℝ) : ℂ) * Complex.exp ((((m : ℝ) * φ : ℝ) : ℂ) * Complex.I) := by
        simp only [z, mul_pow, Complex.ofReal_pow, ← Complex.exp_nat_mul]; congr 2; push_cast; ring
      have h1 : ((x : ℂ) ^ m / (m : ℂ)).re = x ^ m / (m : ℝ) := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
      have h2 : (z ^ m / (m : ℂ)).re = x ^ m / (m : ℝ) * Real.cos ((m : ℝ) * φ) := by
        rw [hzm, div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv, ← Complex.ofReal_natCast,
          ← Complex.ofReal_div, Complex.exp_mul_I, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_re, Complex.ofReal_re,
          Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
            sub_zero, add_zero]
      rw [h1, h2]; ring
  have hnn : ∀ m : ℕ, 0 ≤ ((x : ℂ) ^ m / (m : ℂ)).re - (z ^ m / (m : ℂ)).re := fun m => by
    rw [hterm m]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (by positivity) (by linarith [Real.cos_le_one ((m : ℝ) * φ)])
  have hle3 := sum_le_hasSum (Finset.range 3) (fun m _ => hnn m) hdiff
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, hterm, ↓reduceIte,
    Nat.one_ne_zero, OfNat.ofNat_ne_zero, zero_add, Nat.cast_one, pow_one, div_one, one_mul,
    Nat.cast_ofNat] at hle3
  rw [Complex.log_re, Complex.log_re,
    show ‖1 - (x : ℂ)‖ = 1 - x by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_of_nonneg (by linarith)]] at hle3
  have hlog_le : Real.log (1 - x) + (x * (1 - Real.cos φ) + x ^ 2 / 2 * (1 - Real.cos (2 * φ))) ≤
      Real.log ‖1 - z‖ := by linarith
  have hexp := Real.exp_le_exp.mpr hlog_le
  rwa [Real.exp_add, Real.exp_log (by linarith), Real.exp_log (norm_pos_iff.mpr h1z)] at hexp

/-! ### Section 5A: Minor-arc algebraic inequalities & elementary transcendental bounds -/

private lemma pi_bounds : (31415 / 10000 : ℝ) < Real.pi ∧ Real.pi < 31416 / 10000 :=
  ⟨by linarith [Real.pi_gt_d4], by linarith [Real.pi_lt_d4]⟩

private lemma cq_bounds :
    (9068 / 10000 : ℝ) < Real.pi / Real.sqrt 12 ∧ Real.pi / Real.sqrt 12 < 9070 / 10000 := by
  have hs1 : (34641 / 10000 : ℝ) < Real.sqrt 12 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 34641 / 10000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs2 : Real.sqrt 12 < 34642 / 10000 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 34642 / 10000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpos : 0 < Real.sqrt 12 := by positivity
  exact ⟨by rw [lt_div_iff₀ hpos]; nlinarith [pi_bounds.1],
    by rw [div_lt_iff₀ hpos]; nlinarith [pi_bounds.2]⟩

private lemma cp_bounds :
    (12825 / 10000 : ℝ) < Real.pi / Real.sqrt 6 ∧ Real.pi / Real.sqrt 6 < 12826 / 10000 := by
  have hs1 : (24494 / 10000 : ℝ) < Real.sqrt 6 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 24494 / 10000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs2 : Real.sqrt 6 < 24495 / 10000 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 24495 / 10000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpos : 0 < Real.sqrt 6 := by positivity
  exact ⟨by rw [lt_div_iff₀ hpos]; nlinarith [pi_bounds.1],
    by rw [div_lt_iff₀ hpos]; nlinarith [pi_bounds.2]⟩

private lemma exp_ge_pow_div_fact (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ^ k / (k.factorial : ℝ) ≤ Real.exp x :=
  (single_le_sum (f := fun i : ℕ => x ^ i / (i.factorial : ℝ))
    (fun i _ => by positivity) (mem_range.mpr (Nat.lt_succ_self k))).trans
    (Real.sum_le_exp_of_nonneg hx (k + 1))

private lemma exp_le_one_add_add_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have habs : |x| ≤ 1 := by rw [abs_of_nonneg hx0]; linarith
  have h := Real.exp_bound habs (n := 3) (by norm_num)
  rw [abs_of_nonneg hx0] at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.cast_one, pow_zero, div_one, zero_add, pow_one, Nat.cast_mul, Nat.cast_ofNat] at h
  have := (abs_le.mp h).2
  norm_num at this
  nlinarith [sq_nonneg x, pow_nonneg hx0 3]

private lemma exp_ge_one_add_add_half_sq {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.cast_one, pow_zero, div_one, zero_add, pow_one, Nat.cast_mul] at h
  norm_num at h; linarith

private lemma one_sub_half_sq_le_cos (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  linarith [Real.one_sub_sq_div_two_le_cos (x := x)]

/-- Clean Taylor bounds for `sin` and `cos` on `[0, ∞)` by MVT. -/
private lemma sin_ge_sub_cube_div_six {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 3 / 6 ≤ Real.sin t := by
  let f : ℝ → ℝ := fun u => Real.sin u - (u - u ^ 3 / 6)
  have hdf : ∀ u : ℝ, HasDerivAt f (Real.cos u - (1 - u ^ 2 / 2)) u := fun u => by
    have h := (Real.hasDerivAt_sin u).sub
      ((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6))
    have heq : Real.cos u - (1 - (3 : ℝ) * u ^ (3 - 1) / 6) = Real.cos u - (1 - u ^ 2 / 2) := by
      ring
    exact heq ▸ h
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun u _ => (hdf u).continuousAt.continuousWithinAt)
      (fun u _ => (hdf u).hasDerivWithinAt)
      (fun u _ => sub_nonneg.mpr (one_sub_half_sq_le_cos u))
  have h0 : f 0 ≤ f t := hmono (Set.mem_Ici.mpr le_rfl) ht ht
  simp only [f] at h0; norm_num at h0; linarith

private lemma cos_le_one_sub_sq_add_fourth {t : ℝ} (ht : 0 ≤ t) :
    Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
  let f : ℝ → ℝ := fun u => 1 - u ^ 2 / 2 + u ^ 4 / 24 - Real.cos u
  have hdf : ∀ u : ℝ, HasDerivAt f (Real.sin u - (u - u ^ 3 / 6)) u := fun u => by
    have h1 := ((hasDerivAt_const u (1 : ℝ)).sub
      (((hasDerivAt_pow 2 u).div_const 2))).add (((hasDerivAt_pow 4 u).div_const 24))
    have h2 := h1.sub (Real.hasDerivAt_cos u)
    have heq : 0 - (2 : ℝ) * u ^ (2 - 1) / 2 + (4 : ℝ) * u ^ (4 - 1) / 24 - -Real.sin u =
        Real.sin u - (u - u ^ 3 / 6) := by ring
    exact heq ▸ h2
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun u _ => (hdf u).continuousAt.continuousWithinAt)
      (fun u _ => (hdf u).hasDerivWithinAt)
      (fun u hu => sub_nonneg.mpr (sin_ge_sub_cube_div_six (Set.mem_Ici.mp (interior_subset hu))))
  have h0 : f 0 ≤ f t := hmono (Set.mem_Ici.mpr le_rfl) ht ht
  simp only [f] at h0; norm_num at h0; linarith

/-- Geometric series for `P` minor arc: `∑' k : ℕ, x^(k+1)*(1 - cos((k+1)*θ)) ≥ (9/10) / b`
for `0 < b ≤ 53 / 1000` and `4 * b ≤ θ ≤ π`. -/
private lemma minor_drop_P {b θ : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 53 / 1000)
    (hθ0 : 4 * b ≤ θ) (hθ1 : θ ≤ Real.pi) :
    (9 / 10 : ℝ) / b ≤
      ∑' k : ℕ, Real.exp (-((k + 1 : ℕ) : ℝ) * b) * (1 - Real.cos (((k + 1 : ℕ) : ℝ) * θ)) := by
  set x : ℝ := Real.exp (-b)
  have hx0 : 0 < x := Real.exp_pos _
  have hx1 : x < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hx_ge : 1 - b ≤ x := by linarith [Real.add_one_le_exp (-b)]
  let z : ℂ := (x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hz : ‖z‖ = x := by
    rw [norm_mul, Complex.norm_of_nonneg hx0.le, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hs1 : HasSum (fun k : ℕ => x ^ (k + 1)) (x / (1 - x)) := by
    simpa [pow_succ', div_eq_mul_inv] using (hasSum_geometric_of_lt_one hx0.le hx1).mul_left x
  have hs2 : HasSum (fun k : ℕ => (z ^ (k + 1)).re) ((z / (1 - z)).re) := by
    have hc : HasSum (fun k : ℕ => z ^ (k + 1)) (z / (1 - z)) := by
      simpa [pow_succ', div_eq_mul_inv] using
        (hasSum_geometric_of_norm_lt_one (hz.symm ▸ hx1)).mul_left z
    exact Complex.reCLM.hasSum hc
  have hterm : ∀ k : ℕ, Real.exp (-((k + 1 : ℕ) : ℝ) * b) *
      (1 - Real.cos (((k + 1 : ℕ) : ℝ) * θ)) = x ^ (k + 1) - (z ^ (k + 1)).re := fun k => by
    have hxk : Real.exp (-((k + 1 : ℕ) : ℝ) * b) = x ^ (k + 1) := by
      simp only [x, ← Real.exp_nat_mul]; congr 1; ring
    have hzk : (z ^ (k + 1)).re = x ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * θ) := by
      have hzp : z ^ (k + 1) = ((x ^ (k + 1) : ℝ) : ℂ) *
          Complex.exp (((((k + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
        simp only [z, mul_pow, Complex.ofReal_pow, ← Complex.exp_nat_mul]
        congr 2; push_cast; ring
      rw [hzp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
    rw [hxk, hzk]; ring
  simp_rw [hterm]
  rw [(hs1.sub hs2).tsum_eq]
  set s : ℝ := 1 - Real.cos θ
  have hs_ge : 15 / 2 * b ^ 2 ≤ s := by
    have hc_mono : Real.cos θ ≤ Real.cos (4 * b) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hθ1 hθ0
    have hc4 := cos_le_one_sub_sq_add_fourth (show 0 ≤ 4 * b by linarith)
    have hb2 : b ^ 2 ≤ (53 / 1000) ^ 2 := sq_le_sq' (by linarith) hb1
    nlinarith [sq_nonneg b]
  have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) hs_ge
  have hd_pos : 0 < (1 - x) ^ 2 + 2 * x * s := by positivity
  have hclosed : x / (1 - x) - (z / (1 - z)).re =
      x * (1 + x) * s / ((1 - x) * ((1 - x) ^ 2 + 2 * x * s)) := by
    have h1z_ns : Complex.normSq (1 - z) = (1 - x) ^ 2 + 2 * x * s := by
      simp only [z, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.add_re, Complex.I_re, Complex.ofReal_im, Complex.add_im, Complex.mul_im,
        Complex.I_im, Complex.sub_im, Complex.one_im, mul_zero, sub_zero, add_zero, zero_mul,
        mul_one, zero_sub]
      have hsc := Real.sin_sq_add_cos_sq θ
      simp only [s]; nlinarith
    rw [Complex.div_re, h1z_ns, ← add_div]
    have hnum : z.re * (1 - z).re + z.im * (1 - z).im = x * Real.cos θ - x ^ 2 := by
      simp only [z, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.add_re,
        Complex.I_re, Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.I_im,
        Complex.sub_im, Complex.one_im, mul_zero, sub_zero, add_zero, zero_mul, mul_one, zero_sub]
      have hsc := Real.sin_sq_add_cos_sq θ
      nlinarith
    rw [hnum]
    have h1x : 1 - x ≠ 0 := by linarith
    have hd0 : (1 - x) ^ 2 + 2 * x * s ≠ 0 := hd_pos.ne'
    field_simp; simp only [s]; ring
  rw [hclosed, div_le_div_iff₀ hb0 (mul_pos (by linarith) hd_pos)]
  have h1x_le : 1 - x ≤ b := by linarith
  have h1x_sq : (1 - x) ^ 2 ≤ b ^ 2 := sq_le_sq' (by linarith) h1x_le
  have hx_lo : (1 - 53 / 1000 : ℝ) ≤ x := by linarith
  have hx1x : (1 - 53 / 1000) * (2 - 53 / 1000 : ℝ) ≤ x * (1 + x) := by nlinarith
  have hstep1 : 9 / 10 * ((1 - x) * ((1 - x) ^ 2 + 2 * x * s)) ≤
      9 / 10 * (b * ((1 - x) ^ 2 + 2 * x * s)) := by nlinarith [hd_pos]
  have hstep2 : 9 / 10 * ((1 - x) ^ 2 + 2 * x * s) ≤ x * (1 + x) * s := by
    have : 9 / 10 * (2 * x * s) ≤ 9 / 5 * x * s := by ring_nf; exact le_rfl
    have hrem : (1 - 53 / 1000) * (947 / 1000 - 4 / 5 : ℝ) ≤ x * (1 + x - 9 / 5) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hrem hs_pos.le]
  nlinarith [mul_le_mul_of_nonneg_left hstep2 hb0.le]

/-- Closed-form identity for odd-index geometric cosine series (used for `m = 1, 2` of `Q`). -/
private lemma tsum_odd_one_sub_cos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (φ : ℝ) :
    (∑' j : ℕ, x ^ (2 * j + 1) * (1 - Real.cos (((2 * j + 1 : ℕ) : ℝ) * φ))) =
      x / (1 - x ^ 2) -
        x * Real.cos φ * (1 - x ^ 2) / ((1 - x ^ 2) ^ 2 + 4 * x ^ 2 * (1 - Real.cos φ ^ 2)) := by
  have hx2 : x ^ 2 < 1 := by nlinarith
  let z : ℂ := (x : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
  have hz2 : ‖z ^ 2‖ < 1 := by
    rw [norm_pow, show ‖z‖ = x by
      rw [norm_mul, Complex.norm_of_nonneg hx0.le, Complex.norm_exp_ofReal_mul_I, mul_one]]
    exact hx2
  have hs1 : HasSum (fun j : ℕ => x ^ (2 * j + 1)) (x / (1 - x ^ 2)) := by
    have : (fun j : ℕ => x ^ (2 * j + 1)) = fun j => x * (x ^ 2) ^ j := by
      ext j; rw [← pow_mul, pow_succ']
    rw [this, div_eq_mul_inv]
    exact (hasSum_geometric_of_lt_one (sq_nonneg x) hx2).mul_left x
  have hs2 : HasSum (fun j : ℕ => (z ^ (2 * j + 1)).re) ((z / (1 - z ^ 2)).re) := by
    have hc : HasSum (fun j : ℕ => z ^ (2 * j + 1)) (z / (1 - z ^ 2)) := by
      have : (fun j : ℕ => z ^ (2 * j + 1)) = fun j => z * (z ^ 2) ^ j := by
        ext j; rw [← pow_mul, pow_succ']
      rw [this, div_eq_mul_inv]
      exact (hasSum_geometric_of_norm_lt_one hz2).mul_left z
    exact Complex.reCLM.hasSum hc
  have hterm : ∀ j : ℕ, x ^ (2 * j + 1) * (1 - Real.cos (((2 * j + 1 : ℕ) : ℝ) * φ)) =
      x ^ (2 * j + 1) - (z ^ (2 * j + 1)).re := fun j => by
    have hzj : (z ^ (2 * j + 1)).re = x ^ (2 * j + 1) * Real.cos (((2 * j + 1 : ℕ) : ℝ) * φ) := by
      have hzp : z ^ (2 * j + 1) = ((x ^ (2 * j + 1) : ℝ) : ℂ) *
          Complex.exp (((((2 * j + 1 : ℕ) : ℝ) * φ : ℝ) : ℂ) * Complex.I) := by
        simp only [z, mul_pow, Complex.ofReal_pow, ← Complex.exp_nat_mul]
        congr 2; push_cast; ring
      rw [hzp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
    rw [hzj]; ring
  simp_rw [hterm]
  rw [(hs1.sub hs2).tsum_eq]
  congr 1
  set c := Real.cos φ; set s := Real.sin φ
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  have hz_eq : z = ((x * c : ℝ) : ℂ) + ((x * s : ℝ) : ℂ) * Complex.I := by
    simp only [z, c, s, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  have hz2_eq : 1 - z ^ 2 = ((1 - x ^ 2 * (c ^ 2 - s ^ 2) : ℝ) : ℂ) +
      ((-2 * x ^ 2 * c * s : ℝ) : ℂ) * Complex.I := by
    rw [hz_eq]; push_cast
    linear_combination (-(x : ℂ) ^ 2 * (s : ℂ) ^ 2) * Complex.I_sq
  have hre2 : (1 - z ^ 2).re = 1 - x ^ 2 * (c ^ 2 - s ^ 2) := by
    rw [hz2_eq, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]; ring
  have him2 : (1 - z ^ 2).im = -2 * x ^ 2 * c * s := by
    rw [hz2_eq, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im]; ring
  have hns : Complex.normSq (1 - z ^ 2) = (1 - x ^ 2) ^ 2 + 4 * x ^ 2 * (1 - c ^ 2) := by
    rw [Complex.normSq_apply, hre2, him2]
    linear_combination (2 * x ^ 2 + x ^ 4 * (s ^ 2 + c ^ 2 + 1)) * hsc
  rw [Complex.div_re, hns, ← add_div]
  have hnum : z.re * (1 - z ^ 2).re + z.im * (1 - z ^ 2).im = x * c * (1 - x ^ 2) := by
    have hzre : z.re = x * c := by rw [hz_eq]; simp
    have hzim : z.im = x * s := by rw [hz_eq]; simp
    rw [hzre, hzim, hre2, him2]
    linear_combination (-x ^ 3 * c) * hsc
  rw [hnum]

private lemma odd_cos_term_ge {y u K : ℝ} (hy0 : 0 < y) (hy1 : 0 < 1 - y ^ 2)
    (hu : -1 ≤ u ∧ u ≤ 1) (hK : 0 ≤ K) (hD : K * (1 - y ^ 2) ^ 2 ≤ 4 * y ^ 2 * (1 - u ^ 2)) :
    y / (1 - y ^ 2) * (K / (1 + K)) ≤
      y / (1 - y ^ 2) - y * u * (1 - y ^ 2) / ((1 - y ^ 2) ^ 2 + 4 * y ^ 2 * (1 - u ^ 2)) := by
  have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith
  have hDp : 0 < (1 - y ^ 2) ^ 2 + 4 * y ^ 2 * (1 - u ^ 2) := by positivity
  have hyy : 0 < y * (1 - y ^ 2) := mul_pos hy0 hy1
  have hsub : y * u * (1 - y ^ 2) / ((1 - y ^ 2) ^ 2 + 4 * y ^ 2 * (1 - u ^ 2)) ≤
      y * (1 - y ^ 2) / ((1 + K) * (1 - y ^ 2) ^ 2) := by
    rcases le_or_gt u 0 with hu0 | hu0
    · have hnp : y * u * (1 - y ^ 2) ≤ 0 := by
        rw [mul_right_comm]; exact mul_nonpos_of_nonneg_of_nonpos hyy.le hu0
      exact le_trans (div_nonpos_of_nonpos_of_nonneg hnp hDp.le) (by positivity)
    · rw [div_le_div_iff₀ hDp (by positivity)]
      have h1 : y * u * (1 - y ^ 2) ≤ y * (1 - y ^ 2) := by
        rw [mul_right_comm]; exact mul_le_of_le_one_right hyy.le hu.2
      have h2 : (1 + K) * (1 - y ^ 2) ^ 2 ≤ (1 - y ^ 2) ^ 2 + 4 * y ^ 2 * (1 - u ^ 2) := by linarith
      calc y * u * (1 - y ^ 2) * ((1 + K) * (1 - y ^ 2) ^ 2)
          ≤ y * (1 - y ^ 2) * ((1 + K) * (1 - y ^ 2) ^ 2) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ y * (1 - y ^ 2) * ((1 - y ^ 2) ^ 2 + 4 * y ^ 2 * (1 - u ^ 2)) :=
            mul_le_mul_of_nonneg_left h2 hyy.le
  have hid : y / (1 - y ^ 2) - y * (1 - y ^ 2) / ((1 + K) * (1 - y ^ 2) ^ 2) =
      y / (1 - y ^ 2) * (K / (1 + K)) := by
    have : 1 - y ^ 2 ≠ 0 := hy1.ne'
    have : 1 + K ≠ 0 := by linarith
    field_simp; ring
  linarith

/-- Helper for `minor_drop_Q`: algebraic two-term inequality given `x` and `c`. -/
private lemma minor_drop_Q_c12 {a c : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 36 / 1000)
    (hcm : c < -1 / 2) (h1pc : 2 * a ^ 2 ≤ 1 + c) :
    12 * a ^ 2 ≤ 4 * c ^ 2 * (1 - c ^ 2) := by
  rw [mul_assoc]
  by_cases hc9 : c ≤ -9 / 10
  · have hnc : (9 / 10 : ℝ) ≤ -c := le_trans (by norm_num) (neg_le_neg hc9)
    have hc2_lo : (81 / 100 : ℝ) ≤ c ^ 2 :=
      le_trans (by norm_num) ((pow_le_pow_left₀ (by norm_num) hnc 2).trans_eq (neg_sq c))
    have h1mc : (19 / 10 : ℝ) ≤ 1 - c := by
      simpa only [sub_eq_add_neg, show (19 / 10 : ℝ) = 1 + 9 / 10 by norm_num] using
        add_le_add_right hnc 1
    have h1c_lo : (19 / 5 : ℝ) * a ^ 2 ≤ 1 - c ^ 2 := by
      simpa only [show (19 / 10 : ℝ) * (2 * a ^ 2) = (19 / 5) * a ^ 2 by ring,
        show (1 - c) * (1 + c) = 1 - c ^ 2 by ring] using
        mul_le_mul h1mc h1pc (by positivity) (le_trans (by norm_num) h1mc)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul hc2_lo h1c_lo (by positivity) (sq_nonneg c)) (by norm_num : (0 : ℝ) ≤ 4))
    rw [show (4 : ℝ) * (81 / 100 * (19 / 5 * a ^ 2)) = (3078 / 250) * a ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg a)
  · have hnc : (1 / 2 : ℝ) ≤ -c := le_trans (by norm_num) (neg_le_neg hcm.le)
    have hnc9 : -c ≤ 9 / 10 := (neg_le_neg (le_of_not_ge hc9)).trans (by norm_num)
    have hc2_lo : (1 / 4 : ℝ) ≤ c ^ 2 :=
      le_trans (by norm_num) ((pow_le_pow_left₀ (by norm_num) hnc 2).trans_eq (neg_sq c))
    have h1c_lo : (19 / 100 : ℝ) ≤ 1 - c ^ 2 :=
      le_trans (by norm_num) (sub_le_sub_left
        ((neg_sq c).symm.trans_le (pow_le_pow_left₀ (le_trans (by norm_num) hnc) hnc9 2)) 1)
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha0.le ha1 2)
      (by norm_num : (0 : ℝ) ≤ 12)).trans (le_trans (by norm_num)
        (mul_le_mul_of_nonneg_left (mul_le_mul hc2_lo h1c_lo (by norm_num) (sq_nonneg c))
          (by norm_num : (0 : ℝ) ≤ 4)))

private lemma minor_drop_Q_pos {a x c : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 36 / 1000)
    (hx0 : 0 < x) (hx_gt : (964 / 1000 : ℝ) ≤ x) (hx4_gt : (86 / 100 : ℝ) ≤ x ^ 4)
    (h1x2_pos : 0 < 1 - x ^ 2) (h1x2_le : 1 - x ^ 2 ≤ 2 * a)
    (h1x4_pos : 0 < 1 - x ^ 4) (h1x4_le : 1 - x ^ 4 ≤ 4 * a)
    (hc0 : 0 < c) (hc1 : c ≤ 1) (h1c2_ge : 15 / 2 * a ^ 2 ≤ 1 - c)
    (hbase1 : (482 / 1000 : ℝ) / a ≤ x / (1 - x ^ 2))
    (hbase2 : (232 / 1000 : ℝ) / a ≤ x ^ 2 / (1 - x ^ 4)) :
    (27 / 50 : ℝ) / a ≤
      (x / (1 - x ^ 2) -
        x * c * (1 - x ^ 2) / ((1 - x ^ 2) ^ 2 + 4 * x ^ 2 * (1 - c ^ 2))) +
      (1 / 2) * (x ^ 2 / (1 - x ^ 4) -
        x ^ 2 * (2 * c ^ 2 - 1) * (1 - x ^ 4) /
          ((1 - x ^ 4) ^ 2 + 4 * x ^ 4 * (1 - (2 * c ^ 2 - 1) ^ 2))) := by
  have hc2_le1 : c ^ 2 ≤ 1 := (pow_le_pow_left₀ hc0.le hc1 2).trans_eq (one_pow 2)
  have _h1c_nn : 0 ≤ 1 - c ^ 2 := sub_nonneg.mpr hc2_le1
  have hc_abs : -1 ≤ c ∧ c ≤ 1 := ⟨le_trans (by norm_num) hc0.le, hc1⟩
  set c2 : ℝ := 2 * c ^ 2 - 1
  have h1c22 : 1 - c2 ^ 2 = 4 * c ^ 2 * (1 - c ^ 2) := by simp only [c2]; ring
  have hd2 : 0 < (1 - x ^ 4) ^ 2 + 4 * x ^ 4 * (1 - c2 ^ 2) := by rw [h1c22]; positivity
  have hc2_abs : -1 ≤ c2 ∧ c2 ≤ 1 :=
    ⟨by have h0 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg c)
        simpa only [zero_sub] using sub_le_sub_right h0 1,
     (sub_le_sub_right (mul_le_of_le_one_right (by norm_num : (0 : ℝ) ≤ 2) hc2_le1) 1).trans
       (by norm_num)⟩
  have h2sq : (1 - x ^ 2) ^ 2 ≤ 4 * a ^ 2 :=
    (pow_le_pow_left₀ h1x2_pos.le h1x2_le 2).trans_eq (by ring)
  have h4sq : (1 - x ^ 4) ^ 2 ≤ 16 * a ^ 2 :=
    (pow_le_pow_left₀ h1x4_pos.le h1x4_le 2).trans_eq (by ring)
  have hx2_lo : (929 / 1000 : ℝ) ≤ x ^ 2 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hx_gt 2)
  have hscale1 : ∀ (r K : ℝ), 0 ≤ K → r ≤ (482 / 1000) * (K / (1 + K)) →
      r / a ≤ x / (1 - x ^ 2) * (K / (1 + K)) := fun r K hK hr =>
    (div_le_div_of_nonneg_right hr ha0.le).trans
      ((by ring : (482 / 1000 : ℝ) * (K / (1 + K)) / a =
        (482 / 1000) / a * (K / (1 + K))).trans_le
        (mul_le_mul_of_nonneg_right hbase1 (div_nonneg hK (by positivity))))
  have hscale2 : ∀ (r K : ℝ), 0 ≤ K → r ≤ (1 / 2) * ((232 / 1000) * (K / (1 + K))) →
      r / a ≤ (1 / 2) * (x ^ 2 / (1 - x ^ 4) * (K / (1 + K))) := fun r K hK hr =>
    (div_le_div_of_nonneg_right hr ha0.le).trans
      ((by ring : (1 / 2 : ℝ) * ((232 / 1000) * (K / (1 + K))) / a =
        (1 / 2) * ((232 / 1000) / a * (K / (1 + K)))).trans_le
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hbase2 (by positivity)) (by norm_num)))
  have hfin : ∀ {r1 r2 A B : ℝ}, (27 / 50 : ℝ) ≤ r1 + r2 → r1 / a ≤ A → r2 / a ≤ B →
      (27 / 50 : ℝ) / a ≤ A + B := fun hr hA hB =>
    (div_le_div_of_nonneg_right hr ha0.le).trans ((add_div _ _ a).trans_le (add_le_add hA hB))
  have hx22 : (x ^ 2) ^ 2 = x ^ 4 := by ring
  by_cases hc9 : c ≤ 9 / 10
  · have ha2 : a ^ 2 ≤ (36 / 1000) ^ 2 := pow_le_pow_left₀ ha0.le ha1 2
    have h1c_19 : (19 / 100 : ℝ) ≤ 1 - c ^ 2 :=
      le_trans (by norm_num) (sub_le_sub_left (pow_le_pow_left₀ hc0.le hc9 2) 1)
    have h1 := (hscale1 (477 / 1000) 100 (by norm_num) (by norm_num)).trans
      (odd_cos_term_ge hx0 h1x2_pos hc_abs (K := 100) (by norm_num) (by
        rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_left (h2sq.trans
          (mul_le_mul_of_nonneg_left ha2 (by norm_num))) (by norm_num)).trans
          (le_trans (by norm_num) (mul_le_mul_of_nonneg_left
            (mul_le_mul hx2_lo h1c_19 (by norm_num) (sq_nonneg x)) (by norm_num)))))
    by_cases hch : c ≤ 1 / 2
    · have hc2_neg : c2 ≤ 0 :=
        (sub_le_sub_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hc0.le hch 2) (by norm_num : (0 : ℝ) ≤ 2)) 1).trans (by norm_num)
      have hnp : 0 ≤ -(x ^ 2 * c2 * (1 - x ^ 4) /
          ((1 - x ^ 4) ^ 2 + 4 * x ^ 4 * (1 - c2 ^ 2))) :=
        neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) hc2_neg) h1x4_pos.le) hd2.le)
      have h2 : (116 / 1000 : ℝ) / a ≤ (1 / 2) * (x ^ 2 / (1 - x ^ 4) -
          x ^ 2 * c2 * (1 - x ^ 4) / ((1 - x ^ 4) ^ 2 + 4 * x ^ 4 * (1 - c2 ^ 2))) :=
        (show (116 / 1000 : ℝ) / a ≤ (1 / 2) * (x ^ 2 / (1 - x ^ 4)) by
          rw [show (116 / 1000 : ℝ) / a = (1 / 2) * ((232 / 1000) / a) by ring]
          exact mul_le_mul_of_nonneg_left hbase2 (by norm_num)).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hnp) (by norm_num))
      exact hfin (by norm_num) h1 h2
    · have hc2_lo : (1 / 4 : ℝ) ≤ c ^ 2 :=
        le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (le_of_not_ge hch) 2)
      have h2raw := odd_cos_term_ge (sq_pos_of_pos hx0) (hx22.symm ▸ h1x4_pos)
        hc2_abs (K := 2) (by norm_num) (by
          rw [hx22, h1c22, show 4 * x ^ 4 * (4 * c ^ 2 * (1 - c ^ 2)) =
            16 * (x ^ 4 * (c ^ 2 * (1 - c ^ 2))) by ring]
          exact (mul_le_mul_of_nonneg_left (h4sq.trans
            (mul_le_mul_of_nonneg_left ha2 (by norm_num))) (by norm_num)).trans
            (le_trans (by norm_num) (mul_le_mul_of_nonneg_left
              (mul_le_mul hx4_gt (mul_le_mul hc2_lo h1c_19 (by norm_num) (sq_nonneg c))
                (by norm_num) (by positivity)) (by norm_num))))
      rw [hx22] at h2raw
      exact hfin (by norm_num) h1 ((hscale2 (77 / 1000) 2 (by norm_num) (by norm_num)).trans
        (mul_le_mul_of_nonneg_left h2raw (by norm_num)))
  · have hc9' : (9 / 10 : ℝ) ≤ c := le_of_not_ge hc9
    have h1pc : (19 / 10 : ℝ) ≤ 1 + c := by
      simpa only [show (19 / 10 : ℝ) = 1 + 9 / 10 by norm_num] using add_le_add_right hc9' 1
    have h1c_lo : (1425 / 100 : ℝ) * a ^ 2 ≤ 1 - c ^ 2 := by
      simpa only [show (19 / 10 : ℝ) * (15 / 2 * a ^ 2) = (1425 / 100) * a ^ 2 by ring,
        show (1 + c) * (1 - c) = 1 - c ^ 2 by ring] using
        mul_le_mul h1pc h1c2_ge (by positivity) (by positivity)
    have h1 := (hscale1 (447 / 1000) 13 (by norm_num) (by norm_num)).trans
      (odd_cos_term_ge hx0 h1x2_pos hc_abs (K := 13) (by norm_num) (by
        rw [mul_assoc]
        refine (mul_le_mul_of_nonneg_left h2sq (by norm_num)).trans
          (le_trans ?_ (mul_le_mul_of_nonneg_left
            (mul_le_mul hx2_lo h1c_lo (by positivity) (sq_nonneg x)) (by norm_num)))
        rw [show (13 : ℝ) * (4 * a ^ 2) = 52 * a ^ 2 by ring,
          show (4 : ℝ) * (929 / 1000 * (1425 / 100 * a ^ 2)) =
            (4 * (929 / 1000) * (1425 / 100)) * a ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg a)))
    have hc2_lo : (81 / 100 : ℝ) ≤ c ^ 2 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hc9' 2)
    have h2raw := odd_cos_term_ge (sq_pos_of_pos hx0) (hx22.symm ▸ h1x4_pos)
      hc2_abs (K := 9) (by norm_num) (by
        rw [hx22, h1c22, show 4 * x ^ 4 * (4 * c ^ 2 * (1 - c ^ 2)) =
          16 * (x ^ 4 * (c ^ 2 * (1 - c ^ 2))) by ring]
        refine (mul_le_mul_of_nonneg_left h4sq (by norm_num)).trans
          (le_trans ?_ (mul_le_mul_of_nonneg_left
            (mul_le_mul hx4_gt (mul_le_mul hc2_lo h1c_lo (by positivity) (sq_nonneg c))
              (by positivity) (by positivity)) (by norm_num)))
        rw [show (9 : ℝ) * (16 * a ^ 2) = 144 * a ^ 2 by ring,
          show (16 : ℝ) * (86 / 100 * (81 / 100 * (1425 / 100 * a ^ 2))) =
            (16 * (86 / 100) * (81 / 100) * (1425 / 100)) * a ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg a))
    rw [hx22] at h2raw
    exact hfin (by norm_num) h1 ((hscale2 (104 / 1000) 9 (by norm_num) (by norm_num)).trans
      (mul_le_mul_of_nonneg_left h2raw (by norm_num)))

private lemma cos_term_nonneg {u c : ℝ} (hu0 : 0 < u) (h1u : 0 < 1 - u ^ 2)
    (hc : -1 ≤ c ∧ c ≤ 1) :
    0 ≤ u / (1 - u ^ 2) -
      u * c * (1 - u ^ 2) / ((1 - u ^ 2) ^ 2 + 4 * u ^ 2 * (1 - c ^ 2)) := by
  have h1c : 0 ≤ 1 - c ^ 2 := by nlinarith
  have hd : 0 < (1 - u ^ 2) ^ 2 + 4 * u ^ 2 * (1 - c ^ 2) := by positivity
  rcases le_or_gt c 0 with hc0 | hc0
  · have hnp : u * c * (1 - u ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hu0.le hc0) h1u.le
    linarith [div_nonpos_of_nonpos_of_nonneg hnp hd.le, div_pos hu0 h1u]
  · rw [sub_nonneg, div_le_div_iff₀ hd h1u]
    have h1 := mul_le_of_le_one_right (mul_nonneg hu0.le (sq_nonneg (1 - u ^ 2))) hc.2
    have h2 : 0 ≤ u * (4 * u ^ 2 * (1 - c ^ 2)) := by positivity
    linarith

private lemma minor_drop_Q_neg_lt {a x c : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 36 / 1000)
    (hx0 : 0 < x) (hx_gt : (964 / 1000 : ℝ) ≤ x) (hx4_gt : (86 / 100 : ℝ) ≤ x ^ 4)
    (h1x2_pos : 0 < 1 - x ^ 2) (h1x2_le : 1 - x ^ 2 ≤ 2 * a)
    (h1x2_ge : (188 / 100 : ℝ) * a ≤ 1 - x ^ 2)
    (h1x4_pos : 0 < 1 - x ^ 4) (h1x4_le : 1 - x ^ 4 ≤ 4 * a)
    (hc_lo : -1 ≤ c) (hc_hi : c < -1 / 2)
    (hbase1 : (482 / 1000 : ℝ) / a ≤ x / (1 - x ^ 2))
    (hbase2 : (232 / 1000 : ℝ) / a ≤ x ^ 2 / (1 - x ^ 4)) :
    (27 / 50 : ℝ) / a ≤
      (x / (1 - x ^ 2) -
        x * c * (1 - x ^ 2) / ((1 - x ^ 2) ^ 2 + 4 * x ^ 2 * (1 - c ^ 2))) +
      (1 / 2) * (x ^ 2 / (1 - x ^ 4) -
        x ^ 2 * (2 * c ^ 2 - 1) * (1 - x ^ 4) /
          ((1 - x ^ 4) ^ 2 + 4 * x ^ 4 * (1 - (2 * c ^ 2 - 1) ^ 2))) := by
  have hnc_pos : 0 ≤ -c := neg_nonneg.mpr (hc_hi.le.trans (by norm_num))
  have hnc_le1 : -c ≤ 1 := neg_le.mp hc_lo
  have hc2_le1 : c ^ 2 ≤ 1 :=
    (neg_sq c).symm.trans_le ((pow_le_pow_left₀ hnc_pos hnc_le1 2).trans_eq (one_pow 2))
  have h1c2 : 0 ≤ 1 - c ^ 2 := sub_nonneg.mpr hc2_le1
  set c2 : ℝ := 2 * c ^ 2 - 1
  have h1c22 : 1 - c2 ^ 2 = 4 * c ^ 2 * (1 - c ^ 2) := by simp only [c2]; ring
  have hd1 : 0 < (1 - x ^ 2) ^ 2 + 4 * x ^ 2 * (1 - c ^ 2) := by positivity
  have hc2_abs : -1 ≤ c2 ∧ c2 ≤ 1 :=
    ⟨by have h0 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg c)
        simpa only [zero_sub] using sub_le_sub_right h0 1,
     (sub_le_sub_right (mul_le_of_le_one_right (by norm_num : (0 : ℝ) ≤ 2) hc2_le1) 1).trans
       (by norm_num)⟩
  have hx22 : (x ^ 2) ^ 2 = x ^ 4 := by ring
  have h2_nn : 0 ≤ (1 / 2) * (x ^ 2 / (1 - x ^ 4) -
      x ^ 2 * c2 * (1 - x ^ 4) / ((1 - x ^ 4) ^ 2 + 4 * x ^ 4 * (1 - c2 ^ 2))) :=
    mul_nonneg (by norm_num)
      (hx22 ▸ cos_term_nonneg (sq_pos_of_pos hx0) (hx22.symm ▸ h1x4_pos) hc2_abs)
  by_cases hcl : c ≤ -1 + 2 * a ^ 2
  · have h1pc_ub : 1 + c ≤ 2 * a ^ 2 := by
      simpa only [show 1 + (-1 + 2 * a ^ 2) = 2 * a ^ 2 by ring] using add_le_add_right hcl 1
    have h1c2_ub : 1 - c ^ 2 ≤ 4 * a ^ 2 := by
      have h1mc_ub : 1 - c ≤ 2 := by
        simpa only [sub_eq_add_neg, show (1 : ℝ) + 1 = 2 by norm_num] using
          add_le_add_right hnc_le1 1
      have h1mc_nn : 0 ≤ 1 - c := by
        simpa only [sub_eq_add_neg] using add_nonneg zero_le_one hnc_pos
      simpa only [show (1 + c) * (1 - c) = 1 - c ^ 2 by ring,
        show 2 * a ^ 2 * 2 = 4 * a ^ 2 by ring] using
        mul_le_mul h1pc_ub h1mc_ub h1mc_nn (by positivity)
    have hc_neg : (9 / 10 : ℝ) ≤ -c :=
      le_trans (by norm_num) ((sub_le_sub_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha0.le ha1 2) (by norm_num : (0 : ℝ) ≤ 2))
        1).trans ((by ring : 1 - 2 * a ^ 2 = -(-1 + 2 * a ^ 2)).trans_le (neg_le_neg hcl)))
    have hd1_ub : (1 - x ^ 2) ^ 2 + 4 * x ^ 2 * (1 - c ^ 2) ≤ 20 * a ^ 2 := by
      have hs1 : (1 - x ^ 2) ^ 2 ≤ 4 * a ^ 2 :=
        (pow_le_pow_left₀ h1x2_pos.le h1x2_le 2).trans_eq (by ring)
      have hx2_le1 : x ^ 2 ≤ 1 := (sub_pos.mp h1x2_pos).le
      have hs2 : 4 * x ^ 2 * (1 - c ^ 2) ≤ 16 * a ^ 2 := by
        rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_left
          (mul_le_mul hx2_le1 h1c2_ub h1c2 zero_le_one) (by norm_num)).trans_eq (by ring)
      exact (add_le_add hs1 hs2).trans_eq (by ring)
    have hbon : (75 / 1000 : ℝ) / a ≤
        -(x * c * (1 - x ^ 2) / ((1 - x ^ 2) ^ 2 + 4 * x ^ 2 * (1 - c ^ 2))) := by
      rw [show -(x * c * (1 - x ^ 2) / ((1 - x ^ 2) ^ 2 + 4 * x ^ 2 * (1 - c ^ 2))) =
        (x * (-c) * (1 - x ^ 2)) / ((1 - x ^ 2) ^ 2 + 4 * x ^ 2 * (1 - c ^ 2)) by ring,
        div_le_div_iff₀ ha0 hd1]
      have h2 := mul_le_mul (mul_le_mul hx_gt hc_neg (by norm_num) hx0.le) h1x2_ge
        (by positivity) (by positivity)
      refine (mul_le_mul_of_nonneg_left hd1_ub (by norm_num)).trans
        (le_trans ?_ (mul_le_mul_of_nonneg_right h2 ha0.le))
      rw [show (75 / 1000 : ℝ) * (20 * a ^ 2) = (3 / 2) * a ^ 2 by ring,
        show (964 / 1000 : ℝ) * (9 / 10) * (188 / 100 * a) * a =
          (964 / 1000 * (9 / 10) * (188 / 100)) * a ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg a)
    exact (div_le_div_of_nonneg_right (by norm_num : (27 / 50 : ℝ) ≤ 482 / 1000 + 75 / 1000)
      ha0.le).trans ((add_div _ _ a).trans_le
        (le_add_of_le_of_nonneg (add_le_add hbase1 hbon) h2_nn))
  · have h1_full : (482 / 1000 : ℝ) / a ≤ x / (1 - x ^ 2) -
        x * c * (1 - x ^ 2) / ((1 - x ^ 2) ^ 2 + 4 * x ^ 2 * (1 - c ^ 2)) :=
      hbase1.trans (le_add_of_nonneg_right (neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos hx0.le (neg_nonneg.mp hnc_pos)) h1x2_pos.le) hd1.le)))
    have h1pc_ge : 2 * a ^ 2 ≤ 1 + c := by
      simpa only [show 1 + (-1 + 2 * a ^ 2) = 2 * a ^ 2 by ring] using
        add_le_add_right (le_of_not_ge hcl) 1
    have h12 : 12 * a ^ 2 ≤ 1 - c2 ^ 2 := h1c22.trans_ge (minor_drop_Q_c12 ha0 ha1 hc_hi h1pc_ge)
    have h2 := odd_cos_term_ge (sq_pos_of_pos hx0) (hx22.symm ▸ h1x4_pos)
      hc2_abs (K := 2) (by norm_num) (by
        rw [hx22, mul_assoc]
        have h4sq : (1 - x ^ 4) ^ 2 ≤ 16 * a ^ 2 :=
          (pow_le_pow_left₀ h1x4_pos.le h1x4_le 2).trans_eq (by ring)
        refine (mul_le_mul_of_nonneg_left h4sq (by norm_num)).trans
          (le_trans ?_ (mul_le_mul_of_nonneg_left
            (mul_le_mul hx4_gt h12 (by positivity) (by positivity)) (by norm_num)))
        rw [show (2 : ℝ) * (16 * a ^ 2) = 32 * a ^ 2 by ring,
          show (4 : ℝ) * (86 / 100 * (12 * a ^ 2)) = (4 * (86 / 100) * 12) * a ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg a))
    rw [hx22] at h2
    have h2s : (77 / 1000 : ℝ) / a ≤
        (1 / 2) * (x ^ 2 / (1 - x ^ 4) * (2 / (1 + 2))) :=
      (div_le_div_of_nonneg_right (by norm_num : (77 / 1000 : ℝ) ≤ 232 / 3000) ha0.le).trans
        ((by ring : (232 / 3000 : ℝ) / a = (1 / 2) * ((232 / 1000) / a * (2 / (1 + 2)))).trans_le
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hbase2 (by norm_num)) (by norm_num)))
    exact (div_le_div_of_nonneg_right (by norm_num : (27 / 50 : ℝ) ≤ 482 / 1000 + 77 / 1000)
      ha0.le).trans ((add_div _ _ a).trans_le
        (add_le_add h1_full (h2s.trans (mul_le_mul_of_nonneg_left h2 (by norm_num)))))

private lemma minor_drop_Q_alg {a x c : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 36 / 1000)
    (hx0 : 0 < x) (hx_gt : (964 / 1000 : ℝ) ≤ x)
    (h1x2_pos : 0 < 1 - x ^ 2) (h1x2_le : 1 - x ^ 2 ≤ 2 * a)
    (h1x2_ge : (188 / 100 : ℝ) * a ≤ 1 - x ^ 2)
    (h1x4_pos : 0 < 1 - x ^ 4) (h1x4_le : 1 - x ^ 4 ≤ 4 * a)
    (hc_abs : -1 ≤ c ∧ c ≤ 1) (h1c2_ge : 15 / 2 * a ^ 2 ≤ 1 - c) :
    (27 / 50 : ℝ) / a ≤
      (x / (1 - x ^ 2) -
        x * c * (1 - x ^ 2) / ((1 - x ^ 2) ^ 2 + 4 * x ^ 2 * (1 - c ^ 2))) +
      (1 / 2) * (x ^ 2 / (1 - x ^ 4) -
        x ^ 2 * (2 * c ^ 2 - 1) * (1 - x ^ 4) /
          ((1 - x ^ 4) ^ 2 + 4 * x ^ 4 * (1 - (2 * c ^ 2 - 1) ^ 2))) := by
  have h1c2 : 0 ≤ 1 - c ^ 2 := by nlinarith
  set c2 : ℝ := 2 * c ^ 2 - 1
  have h1c22 : 1 - c2 ^ 2 = 4 * c ^ 2 * (1 - c ^ 2) := by simp only [c2]; ring
  have hd1 : 0 < (1 - x ^ 2) ^ 2 + 4 * x ^ 2 * (1 - c ^ 2) := by positivity
  have hd2 : 0 < (1 - x ^ 4) ^ 2 + 4 * x ^ 4 * (1 - c2 ^ 2) := by rw [h1c22]; positivity
  have hbase1 : (482 / 1000 : ℝ) / a ≤ x / (1 - x ^ 2) := by
    rw [div_le_div_iff₀ ha0 h1x2_pos]; nlinarith
  have hbase2 : (232 / 1000 : ℝ) / a ≤ x ^ 2 / (1 - x ^ 4) := by
    rw [div_le_div_iff₀ ha0 h1x4_pos]; nlinarith [sq_nonneg (x - 964 / 1000)]
  have hx4_gt : (86 / 100 : ℝ) ≤ x ^ 4 := by
    have hx2_gt : (929 / 1000 : ℝ) ≤ x ^ 2 := by
      have := sq_le_sq' (show -x ≤ (964 / 1000 : ℝ) by linarith) hx_gt; linarith
    have := sq_le_sq' (show -(x ^ 2) ≤ (929 / 1000 : ℝ) by linarith) hx2_gt; linarith
  rcases le_or_gt c 0 with hc0 | hc0
  · have h1_full : x / (1 - x ^ 2) ≤ x / (1 - x ^ 2) -
        x * c * (1 - x ^ 2) / ((1 - x ^ 2) ^ 2 + 4 * x ^ 2 * (1 - c ^ 2)) := by
      have hnp : x * c * (1 - x ^ 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hx0.le hc0) h1x2_pos.le
      linarith [div_nonpos_of_nonpos_of_nonneg hnp hd1.le]
    by_cases hcm : -1 / 2 ≤ c
    · have hc2_neg : c2 ≤ 0 := by simp only [c2]; nlinarith
      have h2_full : x ^ 2 / (1 - x ^ 4) ≤ x ^ 2 / (1 - x ^ 4) -
          x ^ 2 * c2 * (1 - x ^ 4) / ((1 - x ^ 4) ^ 2 + 4 * x ^ 4 * (1 - c2 ^ 2)) := by
        have hnp : x ^ 2 * c2 * (1 - x ^ 4) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) hc2_neg)
            h1x4_pos.le
        linarith [div_nonpos_of_nonpos_of_nonneg hnp hd2.le]
      have : (27 / 50 : ℝ) / a ≤ (482 / 1000 : ℝ) / a + (1 / 2) * ((232 / 1000 : ℝ) / a) := by
        rw [show (482 / 1000 : ℝ) / a + (1 / 2) * ((232 / 1000 : ℝ) / a) = (598 / 1000 : ℝ) /
          a by ring]
        exact div_le_div_of_nonneg_right (by norm_num) ha0.le
      linarith
    · exact minor_drop_Q_neg_lt ha0 ha1 hx0 hx_gt hx4_gt h1x2_pos h1x2_le h1x2_ge
        h1x4_pos h1x4_le hc_abs.1 (by linarith) hbase1 hbase2
  · exact minor_drop_Q_pos ha0 ha1 hx0 hx_gt hx4_gt h1x2_pos h1x2_le h1x4_pos h1x4_le
      hc0 hc_abs.2 h1c2_ge hbase1 hbase2

/-- Two-term (`m = 1, 2`) minor-arc lower bound `≥ (27/50) / a` (`= 0.54 / a`) for `Q`
on `0 < a ≤ 36 / 1000` and `4 * a ≤ θ ≤ π` -/
private lemma minor_drop_Q {a θ : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 36 / 1000)
    (hθ0 : 4 * a ≤ θ) (hθ1 : θ ≤ Real.pi) :
    (27 / 50 : ℝ) / a ≤
      (∑' j : ℕ, Real.exp (-((2 * j + 1 : ℕ) : ℝ) * a) *
        (1 - Real.cos (((2 * j + 1 : ℕ) : ℝ) * θ))) +
      (1 / 2) * (∑' j : ℕ, (Real.exp (-((2 * j + 1 : ℕ) : ℝ) * a)) ^ 2 *
        (1 - Real.cos (2 * (((2 * j + 1 : ℕ) : ℝ) * θ)))) := by
  set x : ℝ := Real.exp (-a)
  have hx0 : 0 < x := Real.exp_pos _
  have hx1 : x < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hx_ge : 1 - a ≤ x := by linarith [Real.add_one_le_exp (-a)]
  have h1x2_ge : (188 / 100 : ℝ) * a ≤ 1 - x ^ 2 := by
    have hx_ub : x ≤ 1 - 96 / 100 * a := by
      have h1a : 1 + a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
      rw [show x = (Real.exp a)⁻¹ from Real.exp_neg a]
      exact (inv_anti₀ (by linarith) h1a).trans
        ((inv_le_iff_one_le_mul₀ (by linarith)).mpr (by nlinarith))
    have h1 : x ^ 2 ≤ (1 - 96 / 100 * a) ^ 2 := sq_le_sq' (by linarith) hx_ub
    nlinarith [show a ^ 2 ≤ 36 / 1000 * a by nlinarith]
  have hr1 : (fun j : ℕ => Real.exp (-((2 * j + 1 : ℕ) : ℝ) * a) *
      (1 - Real.cos (((2 * j + 1 : ℕ) : ℝ) * θ))) =
      fun j => x ^ (2 * j + 1) * (1 - Real.cos (((2 * j + 1 : ℕ) : ℝ) * θ)) := by
    ext j; congr 1; simp only [x, ← Real.exp_nat_mul]; congr 1; ring
  have hr2 : (fun j : ℕ => (Real.exp (-((2 * j + 1 : ℕ) : ℝ) * a)) ^ 2 *
      (1 - Real.cos (2 * (((2 * j + 1 : ℕ) : ℝ) * θ)))) =
      fun j => (x ^ 2) ^ (2 * j + 1) * (1 - Real.cos (((2 * j + 1 : ℕ) : ℝ) * (2 * θ))) := by
    ext j; congr 1
    · simp only [x, ← Real.exp_nat_mul]; congr 1; ring
    · congr 1; ring
  rw [hr1, hr2, tsum_odd_one_sub_cos hx0 hx1 θ,
    tsum_odd_one_sub_cos (sq_pos_of_pos hx0) (by nlinarith) (2 * θ),
    Real.cos_two_mul θ, show (x ^ 2) ^ 2 = x ^ 4 by ring]
  refine minor_drop_Q_alg ha0 ha1 hx0 (by linarith) (by nlinarith) (by nlinarith) h1x2_ge
    (by nlinarith) (by nlinarith) ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩ ?_
  have hm := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hθ1 hθ0
  have hc4 := cos_le_one_sub_sq_add_fourth (show 0 ≤ 4 * a by linarith)
  nlinarith [sq_nonneg a, sq_le_sq' (show -(36 / 1000 : ℝ) ≤ a by linarith) ha1]

/-! ### Section 5B: Elementary Gaussian integral upper & lower bounds -/

private lemma int_exp_neg_sq_ge (σ c : ℝ) (hσ : 0 < σ) (hc0 : 0 ≤ c) :
    σ * (c - c ^ 3 / 3 + c ^ 5 / 10 - c ^ 7 / 42) ≤
      ∫ t in (0 : ℝ)..(c * σ), Real.exp (-(t ^ 2 / σ ^ 2)) := by
  -- Use `exp(-u) ≥ 1 - u + u^2/2 - u^3/6` for ALL `u ≥ 0` (by MVT on `k = 0,1,2,3`).
  have hexp3 : ∀ u : ℝ, 0 ≤ u → 1 - u + u ^ 2 / 2 - u ^ 3 / 6 ≤ Real.exp (-u) := fun u hu => by
    let g0 : ℝ → ℝ := fun v => Real.exp (-v) - (1 - v)
    let g1 : ℝ → ℝ := fun v => Real.exp (-v) - (1 - v + v ^ 2 / 2)
    let g2 : ℝ → ℝ := fun v => Real.exp (-v) - (1 - v + v ^ 2 / 2 - v ^ 3 / 6)
    have h0 : ∀ v ≥ (0 : ℝ), 0 ≤ g0 v := fun v _ => by
      simp only [g0]; linarith [Real.add_one_le_exp (-v)]
    have h1 : ∀ v ≥ (0 : ℝ), g1 v ≤ 0 := fun v hv => by
      have hd : ∀ y : ℝ, HasDerivAt (fun z => -g1 z) (g0 y) y := fun y => by
        have h := ((Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_id y).neg).sub
          (((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)).add
            ((hasDerivAt_pow 2 y).div_const 2))
        have heq : -(Real.exp (-y) * -1 - (0 - 1 + (2 : ℝ) * y ^ (2 - 1) / 2)) = g0 y := by
          simp only [g0]; ring
        exact heq ▸ h.neg
      have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0 : ℝ))
        (fun y _ => (hd y).continuousAt.continuousWithinAt)
        (fun y _ => (hd y).hasDerivWithinAt)
        (fun y hy => h0 y (Set.mem_Ici.mp (interior_subset hy)))
      have hle := hm (Set.mem_Ici.mpr le_rfl) hv hv
      simp only [g1] at hle ⊢; norm_num at hle; linarith
    have hd2 : ∀ y : ℝ, HasDerivAt g2 (-g1 y) y := fun y => by
      have h := ((Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_id y).neg).sub
        ((((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)).add
          ((hasDerivAt_pow 2 y).div_const 2)).sub ((hasDerivAt_pow 3 y).div_const 6))
      have heq : Real.exp (-y) * -1 -
          (0 - 1 + (2 : ℝ) * y ^ (2 - 1) / 2 - (3 : ℝ) * y ^ (3 - 1) / 6) = -g1 y := by
        simp only [g1]; ring
      exact heq ▸ h
    have hm2 := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0 : ℝ))
      (fun y _ => (hd2 y).continuousAt.continuousWithinAt)
      (fun y _ => (hd2 y).hasDerivWithinAt)
      (fun y hy => by linarith [h1 y (Set.mem_Ici.mp (interior_subset hy))])
    have hle := hm2 (Set.mem_Ici.mpr le_rfl) hu hu
    simp only [g2] at hle; norm_num at hle; linarith
  have hchg : ∫ t in (0 : ℝ)..(c * σ), Real.exp (-(t ^ 2 / σ ^ 2)) =
      σ * ∫ u in (0 : ℝ)..c, Real.exp (-(u ^ 2)) := by
    have hcomp := intervalIntegral.integral_comp_mul_right (fun t => Real.exp (-(t ^ 2 / σ ^ 2)))
      hσ.ne' (a := 0) (b := c)
    simp only [zero_mul, smul_eq_mul] at hcomp
    have heq : (∫ u in (0 : ℝ)..c, Real.exp (-((u * σ) ^ 2 / σ ^ 2))) =
        ∫ u in (0 : ℝ)..c, Real.exp (-u ^ 2) := by
      congr 1; ext u; rw [mul_pow, mul_div_cancel_right₀ _ (pow_ne_zero 2 hσ.ne')]
    rw [← heq, hcomp, mul_inv_cancel_left₀ hσ.ne']
  rw [hchg]
  refine mul_le_mul_of_nonneg_left ?_ hσ.le
  have hpoly_cont : Continuous (fun u : ℝ => 1 - u ^ 2 + u ^ 4 / 2 - u ^ 6 / 6) :=
    (((continuous_const.sub (continuous_pow 2)).add
      ((continuous_pow 4).div_const 2)).sub ((continuous_pow 6).div_const 6))
  have hpoly : ∫ u in (0 : ℝ)..c, (1 - u ^ 2 + u ^ 4 / 2 - u ^ 6 / 6) =
      c - c ^ 3 / 3 + c ^ 5 / 10 - c ^ 7 / 42 := by
    have hd : ∀ u : ℝ, HasDerivAt (fun v => v - v ^ 3 / 3 + v ^ 5 / 10 - v ^ 7 / 42)
        (1 - u ^ 2 + u ^ 4 / 2 - u ^ 6 / 6) u := fun u => by
      have h := ((((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 3)).add
        ((hasDerivAt_pow 5 u).div_const 10)).sub ((hasDerivAt_pow 7 u).div_const 42))
      have heq : 1 - (3 : ℝ) * u ^ (3 - 1) / 3 + (5 : ℝ) * u ^ (5 - 1) / 10 -
          (7 : ℝ) * u ^ (7 - 1) / 42 = 1 - u ^ 2 + u ^ 4 / 2 - u ^ 6 / 6 := by ring
      exact heq ▸ h
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
      (hpoly_cont.intervalIntegrable _ _)]; norm_num
  rw [← hpoly]
  refine intervalIntegral.integral_mono_on hc0 (hpoly_cont.intervalIntegrable _ _)
    ((Real.continuous_exp.comp (continuous_pow 2).neg).intervalIntegrable _ _) fun u _ => ?_
  simpa [← pow_mul] using hexp3 (u ^ 2) (sq_nonneg u)

private lemma int_tail_exp_neg_sq {k a b : ℝ} (hk : 0 < k) (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, Real.exp (-k * t ^ 2) ≤ Real.exp (-k * a ^ 2) / (2 * k * a) := by
  have hle : ∀ t ∈ Set.Icc a b, Real.exp (-k * t ^ 2) ≤ (t / a) * Real.exp (-k * t ^ 2) :=
    fun t ht => le_mul_of_one_le_left (Real.exp_pos _).le ((one_le_div ha).mpr ht.1)
  have hc1 : Continuous (fun t : ℝ => Real.exp (-k * t ^ 2)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))
  have hc2 : Continuous (fun t : ℝ => (t / a) * Real.exp (-k * t ^ 2)) :=
    (continuous_id.div_const a).mul hc1
  have hd : ∀ t : ℝ, HasDerivAt (fun u => -(Real.exp (-k * u ^ 2) / (2 * k * a)))
      ((t / a) * Real.exp (-k * t ^ 2)) t := fun t => by
    have h := (((Real.hasDerivAt_exp (-k * t ^ 2)).comp t
      ((hasDerivAt_pow 2 t).const_mul (-k))).div_const (2 * k * a)).neg
    have heq : -(Real.exp (-k * t ^ 2) * (-k * ((2 : ℝ) * t ^ (2 - 1))) / (2 * k * a)) =
        (t / a) * Real.exp (-k * t ^ 2) := by
      have := hk.ne'; have := ha.ne'; field_simp; ring
    exact heq ▸ h
  calc ∫ t in a..b, Real.exp (-k * t ^ 2)
      ≤ ∫ t in a..b, (t / a) * Real.exp (-k * t ^ 2) :=
        intervalIntegral.integral_mono_on hab (hc1.intervalIntegrable _ _)
          (hc2.intervalIntegrable _ _) hle
    _ = -(Real.exp (-k * b ^ 2) / (2 * k * a)) - -(Real.exp (-k * a ^ 2) / (2 * k * a)) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
          (hc2.intervalIntegrable _ _)
    _ ≤ Real.exp (-k * a ^ 2) / (2 * k * a) := by
        have : 0 ≤ Real.exp (-k * b ^ 2) / (2 * k * a) := by positivity
        linarith

private lemma int_tail_mul_exp_neg_sq {k a b : ℝ} (hk : 0 < k) :
    ∫ t in a..b, t * Real.exp (-k * t ^ 2) ≤ Real.exp (-k * a ^ 2) / (2 * k) := by
  have hc : Continuous (fun t : ℝ => t * Real.exp (-k * t ^ 2)) :=
    continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))
  have hd : ∀ t : ℝ, HasDerivAt (fun u => -(Real.exp (-k * u ^ 2) / (2 * k)))
      (t * Real.exp (-k * t ^ 2)) t := fun t => by
    have h := (((Real.hasDerivAt_exp (-k * t ^ 2)).comp t
      ((hasDerivAt_pow 2 t).const_mul (-k))).div_const (2 * k)).neg
    have heq : -(Real.exp (-k * t ^ 2) * (-k * ((2 : ℝ) * t ^ (2 - 1))) / (2 * k)) =
        t * Real.exp (-k * t ^ 2) := by have := hk.ne'; field_simp; ring
    exact heq ▸ h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable _ _)]
  have : 0 ≤ Real.exp (-k * b ^ 2) / (2 * k) := by positivity
  linarith

private lemma int_sq_exp_neg_sq {k b : ℝ} (hk : 0 < k) (hb : 0 ≤ b) :
    ∫ t in (0 : ℝ)..b, t ^ 2 * Real.exp (-k * t ^ 2) ≤
      Real.sqrt Real.pi / (4 * k * Real.sqrt k) := by
  have hc0 : Continuous (fun t : ℝ => Real.exp (-k * t ^ 2) / (2 * k)) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).div_const (2 * k)
  have hc2 : Continuous (fun t : ℝ => t ^ 2 * Real.exp (-k * t ^ 2)) :=
    (continuous_pow 2).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))
  have hd : ∀ t : ℝ, HasDerivAt (fun u => -u * Real.exp (-k * u ^ 2) / (2 * k))
      (t ^ 2 * Real.exp (-k * t ^ 2) - Real.exp (-k * t ^ 2) / (2 * k)) t := fun t => by
    have h1 := ((hasDerivAt_id t).neg.mul ((Real.hasDerivAt_exp (-k * t ^ 2)).comp t
      ((hasDerivAt_pow 2 t).const_mul (-k)))).div_const (2 * k)
    have heq : (-1 * Real.exp (-k * t ^ 2) +
        -t * (Real.exp (-k * t ^ 2) * (-k * ((2 : ℝ) * t ^ (2 - 1))))) / (2 * k) =
        t ^ 2 * Real.exp (-k * t ^ 2) - Real.exp (-k * t ^ 2) / (2 * k) := by
      rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one]; have := hk.ne'; field_simp; ring
    exact heq ▸ h1
  have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := b)
    (fun t _ => hd t) ((hc2.sub hc0).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (hc2.intervalIntegrable _ _)
    (hc0.intervalIntegrable _ _)] at hibp
  have hg : ∫ t in (0 : ℝ)..b, Real.exp (-k * t ^ 2) ≤ Real.sqrt (Real.pi / k) / 2 := by
    have hint : Integrable (fun t : ℝ => Real.exp (-k * t ^ 2)) := integrable_exp_neg_mul_sq hk
    have hhalf : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-k * t ^ 2) = Real.sqrt (Real.pi / k) / 2 :=
      integral_gaussian_Ioi k
    rw [← hhalf, intervalIntegral.integral_of_le hb]
    exact setIntegral_mono_set hint.integrableOn
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
      (Filter.Eventually.of_forall fun _ ht => ht.1)
  have hneg : -b * Real.exp (-k * b ^ 2) / (2 * k) - -0 * Real.exp (-k * 0 ^ 2) / (2 * k) ≤ 0 := by
    simp only [neg_zero, zero_mul, zero_div, sub_zero, neg_mul]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
  have h1 : ∫ t in (0 : ℝ)..b, t ^ 2 * Real.exp (-k * t ^ 2) ≤
      (∫ t in (0 : ℝ)..b, Real.exp (-k * t ^ 2)) / (2 * k) := by
    have hle := hibp.trans_le hneg
    rw [intervalIntegral.integral_div] at hle
    exact sub_nonpos.mp hle
  calc ∫ t in (0 : ℝ)..b, t ^ 2 * Real.exp (-k * t ^ 2)
      ≤ (Real.sqrt (Real.pi / k) / 2) / (2 * k) :=
        h1.trans (div_le_div_of_nonneg_right hg (by positivity))
    _ = Real.sqrt Real.pi / (4 * k * Real.sqrt k) := by
        rw [Real.sqrt_div Real.pi_pos.le]; ring

private lemma int_fourth_exp_neg_sq {k b : ℝ} (hk : 0 < k) (hb : 0 ≤ b) :
    ∫ t in (0 : ℝ)..b, t ^ 4 * Real.exp (-k * t ^ 2) ≤
      3 * Real.sqrt Real.pi / (8 * k ^ 2 * Real.sqrt k) := by
  have hc2 : Continuous (fun t : ℝ => 3 / (2 * k) * (t ^ 2 * Real.exp (-k * t ^ 2))) :=
    continuous_const.mul ((continuous_pow 2).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))))
  have hc4 : Continuous (fun t : ℝ => t ^ 4 * Real.exp (-k * t ^ 2)) :=
    (continuous_pow 4).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))
  have hd : ∀ t : ℝ, HasDerivAt (fun u => -u ^ 3 * Real.exp (-k * u ^ 2) / (2 * k))
      (t ^ 4 * Real.exp (-k * t ^ 2) - 3 / (2 * k) * (t ^ 2 * Real.exp (-k * t ^ 2))) t :=
    fun t => by
      have h1 := (((hasDerivAt_pow 3 t).neg).mul ((Real.hasDerivAt_exp (-k * t ^ 2)).comp t
        ((hasDerivAt_pow 2 t).const_mul (-k)))).div_const (2 * k)
      have heq : (-((3 : ℝ) * t ^ (3 - 1)) * Real.exp (-k * t ^ 2) +
          -t ^ 3 * (Real.exp (-k * t ^ 2) * (-k * ((2 : ℝ) * t ^ (2 - 1))))) / (2 * k) =
          t ^ 4 * Real.exp (-k * t ^ 2) - 3 / (2 * k) * (t ^ 2 * Real.exp (-k * t ^ 2)) := by
        rw [show (3 - 1 : ℕ) = 2 from rfl, show (2 - 1 : ℕ) = 1 from rfl, pow_one]
        have := hk.ne'; field_simp; ring
      exact heq ▸ h1
  have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := b)
    (fun t _ => hd t) ((hc4.sub hc2).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (hc4.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at hibp
  have hneg : -b ^ 3 * Real.exp (-k * b ^ 2) / (2 * k) -
      -0 ^ 3 * Real.exp (-k * 0 ^ 2) / (2 * k) ≤ 0 := by
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_mul,
      zero_div, sub_zero, neg_mul]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
  have h1 : ∫ t in (0 : ℝ)..b, t ^ 4 * Real.exp (-k * t ^ 2) ≤
      3 / (2 * k) * ∫ t in (0 : ℝ)..b, t ^ 2 * Real.exp (-k * t ^ 2) :=
    sub_nonpos.mp (hibp.trans_le hneg)
  calc ∫ t in (0 : ℝ)..b, t ^ 4 * Real.exp (-k * t ^ 2)
      ≤ 3 / (2 * k) * (Real.sqrt Real.pi / (4 * k * Real.sqrt k)) :=
        h1.trans (mul_le_mul_of_nonneg_left (int_sq_exp_neg_sq hk hb) (by positivity))
    _ = 3 * Real.sqrt Real.pi / (8 * k ^ 2 * Real.sqrt k) := by ring

/-- Pure rational upper bound on `exp (-y)` for all `y ≥ 0` (zero decimal `exp` tables needed). -/
private lemma exp_neg_le_inv8 {y : ℝ} (hy : 0 ≤ y) :
    Real.exp (-y) ≤ ((1 + y / 8 + (y / 8) ^ 2 / 2 + (y / 8) ^ 3 / 6) ^ 8)⁻¹ := by
  have ht : 0 ≤ y / 8 := by linarith
  have h4 := Real.sum_le_exp_of_nonneg ht 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.cast_one, pow_zero, div_one, zero_add, pow_one, Nat.cast_mul] at h4
  have hcub : 1 + y / 8 + (y / 8) ^ 2 / 2 + (y / 8) ^ 3 / 6 ≤ Real.exp (y / 8) := by
    norm_num at h4; linarith
  have hpow : (1 + y / 8 + (y / 8) ^ 2 / 2 + (y / 8) ^ 3 / 6) ^ 8 ≤ Real.exp y := by
    calc (1 + y / 8 + (y / 8) ^ 2 / 2 + (y / 8) ^ 3 / 6) ^ 8
        ≤ (Real.exp (y / 8)) ^ 8 := pow_le_pow_left₀ (by positivity) hcub 8
      _ = Real.exp y := by rw [← Real.exp_nat_mul]; congr 1; ring
  rw [Real.exp_neg]
  exact inv_anti₀ (by positivity) hpow

/-- Monotonicity bound `exp (-m / u) / (√u)^k ≤ exp (-m / u0) / (√u0)^k` for `0 < u ≤ u0`
and `k * u0 ≤ 2 * m`. -/
private lemma exp_neg_div_le_sqrt_pow (k : ℕ) {m u u0 : ℝ}
    (hu0 : 0 < u) (hu1 : u ≤ u0) (hpk : (k : ℝ) * u0 ≤ 2 * m) :
    Real.exp (-m / u) ≤ (Real.exp (-m / u0) / (Real.sqrt u0) ^ k) * (Real.sqrt u) ^ k := by
  have hu0_pos : 0 < u0 := lt_of_lt_of_le hu0 hu1
  let g : ℝ → ℝ := fun t => -m / t - ((k : ℝ) / 2) * Real.log t
  have hdg : ∀ t ∈ Set.Icc u u0,
      HasDerivAt g (m / t ^ 2 - (k : ℝ) / (2 * t)) t := fun t ht => by
    have ht0 : 0 < t := lt_of_lt_of_le hu0 ht.1
    have h1 : HasDerivAt (fun s => -m / s) (-m * (-(t ^ 2)⁻¹)) t := by
      simpa only [div_eq_mul_inv] using (hasDerivAt_inv ht0.ne').const_mul (-m)
    have h2 : HasDerivAt (fun s => ((k : ℝ) / 2) * Real.log s) (((k : ℝ) / 2) * t⁻¹) t :=
      (Real.hasDerivAt_log ht0.ne').const_mul ((k : ℝ) / 2)
    have heq : -m * (-(t ^ 2)⁻¹) - ((k : ℝ) / 2) * t⁻¹ = m / t ^ 2 - (k : ℝ) / (2 * t) := by ring
    exact heq ▸ (h1.sub h2)
  have hmono : MonotoneOn g (Set.Icc u u0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc u u0)
      (fun t ht => (hdg t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hdg t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => by
        have ht' := interior_subset ht
        have ht0 : 0 < t := lt_of_lt_of_le hu0 ht'.1
        have hku : (k : ℝ) * t ≤ 2 * m :=
          (mul_le_mul_of_nonneg_left ht'.2 (Nat.cast_nonneg k)).trans hpk
        have : m / t ^ 2 - (k : ℝ) / (2 * t) = (2 * m - (k : ℝ) * t) / (2 * t ^ 2) := by
          have := ht0.ne'; field_simp
        rw [this]; exact div_nonneg (by linarith) (by positivity))
  have hle : g u ≤ g u0 := hmono ⟨le_rfl, hu1⟩ ⟨hu1, le_rfl⟩ hu1
  have heq : ∀ t : ℝ, 0 < t → Real.exp (g t) = Real.exp (-m / t) / (Real.sqrt t) ^ k := fun t ht =>
      by
    have hlog : -((k : ℝ) / 2 * Real.log t) = (k : ℝ) * (-Real.log (Real.sqrt t)) := by
      rw [Real.log_sqrt ht.le]; ring
    dsimp only [g]
    rw [sub_eq_add_neg, Real.exp_add, div_eq_mul_inv]
    congr 1
    rw [hlog, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (Real.sqrt_pos.mpr ht), inv_pow]
  have hexp := Real.exp_le_exp.mpr hle
  rw [heq u hu0, heq u0 hu0_pos, div_le_iff₀ (pow_pos (Real.sqrt_pos.mpr hu0) k)] at hexp
  exact hexp

/-! ### Section 6A: Analytic generating functions and Euler-product minor-arc bounds -/

private noncomputable def genP (z : ℂ) : ℂ := ∑' n : ℕ, (pNat n : ℂ) * z ^ n
private noncomputable def genQ (z : ℂ) : ℂ := ∑' n : ℕ, (qNat n : ℂ) * z ^ n

private lemma qNat_le_pNat (n : ℕ) : qNat n ≤ pNat n :=
  Finset.card_le_univ (Nat.Partition.distincts n)

private lemma summable_pNat_real {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => (pNat n : ℝ) * r ^ n) := by
  obtain ⟨M, hM⟩ := prod_inv_one_sub_pow_bounded hr0 hr1
  refine summable_of_sum_range_le (c := M) (fun _ => by positivity) fun N => ?_
  calc ∑ n ∈ Finset.range N, (pNat n : ℝ) * r ^ n
      ≤ ∑ n ∈ Finset.range (N + 1), (pNat n : ℝ) * r ^ n :=
        sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ N)) fun _ _ _ => by positivity
    _ ≤ ∏ k ∈ Finset.Icc 1 N, (1 - r ^ k)⁻¹ := sum_pNat_le_prod N hr0 hr1
    _ ≤ M := hM N

private lemma summable_qNat_real {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => (qNat n : ℝ) * r ^ n) :=
  Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun n => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (qNat_le_pNat n)) (pow_nonneg hr0 n))
    (summable_pNat_real hr0 hr1)

open Classical in
private lemma pentCoeff_eq_ite (n : ℕ) :
    (pentCoeff n : ℂ) = if h : ∃ m : ℤ, pent m = n then (-1 : ℂ) ^ (Classical.choose h) else 0 := by
  by_cases hn0 : n = 0
  · subst hn0
    have h0 : ∃ m : ℤ, pent m = 0 := ⟨0, by simp [pent]⟩
    rw [dif_pos h0]
    have hm0 : Classical.choose h0 = 0 :=
      pent_injective ((Classical.choose_spec h0).trans (by simp [pent]))
    simp [pentCoeff, hm0]
  · simp only [pentCoeff, if_neg hn0, Int.cast_sum, Int.cast_add]
    by_cases hex : ∃ m : ℤ, pent m = n
    · rw [dif_pos hex]
      set m := Classical.choose hex
      have hm : pent m = n := Classical.choose_spec hex
      have hm0 : m ≠ 0 := fun h => hn0 (by rw [← hm, h]; simp [pent])
      obtain ⟨k, hmk | hmk⟩ := Int.eq_nat_or_neg m
      · rw [hmk] at hm hm0 ⊢
        have hk1 : 1 ≤ k := by omega
        have hkn : n = pentPos k := (pent_ofNat k ▸ hm).symm
        have hkle : k ≤ n := hkn ▸ k_le_pentPos k
        rw [sum_add_distrib,
          sum_eq_single k (fun j hj hjk => by
            rw [if_neg (fun h => hjk (by
              have := pent_injective (show pent (j : ℤ) = pent (k : ℤ) by
                rw [pent_ofNat, pent_ofNat, ← h, ← hkn])
              omega))]; simp)
            (fun h => (h (mem_Icc.mpr ⟨hk1, hkle⟩)).elim),
          if_pos hkn,
          sum_eq_zero (fun j hj => by
            rw [if_neg (fun h => by
              have := pent_injective (show pent (k : ℤ) = pent (-(j : ℤ)) by
                rw [pent_ofNat, pent_neg_ofNat, ← hkn, ← h])
              have := (mem_Icc.mp hj).1; omega)]; simp),
          add_zero]
        simp
      · rw [hmk] at hm hm0 ⊢
        have hk1 : 1 ≤ k := by omega
        have hkn : n = pentNeg k := (pent_neg_ofNat k ▸ hm).symm
        have hkle : k ≤ n := hkn ▸ le_trans (k_le_pentPos k) (pentPos_strict k hk1).le
        rw [sum_add_distrib,
          sum_eq_zero (fun j hj => by
            rw [if_neg (fun h => by
              have := pent_injective (show pent (j : ℤ) = pent (-(k : ℤ)) by
                rw [pent_ofNat, pent_neg_ofNat, ← h, ← hkn])
              have := (mem_Icc.mp hj).1; omega)]; simp),
          zero_add,
          sum_eq_single k (fun j hj hjk => by
            rw [if_neg (fun h => hjk (by
              have := pent_injective (show pent (-(j : ℤ)) = pent (-(k : ℤ)) by
                rw [pent_neg_ofNat, pent_neg_ofNat, ← h, ← hkn])
              omega))]; simp)
            (fun h => (h (mem_Icc.mpr ⟨hk1, hkle⟩)).elim),
          if_pos hkn]
        push_cast; rw [zpow_neg, zpow_natCast]
        rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · rw [show r + r = 2 * r by ring, pow_mul]; norm_num
        · rw [pow_add, pow_mul]; norm_num
    · rw [dif_neg hex]
      refine sum_eq_zero fun k hk => ?_
      have h1 : n ≠ pentPos k := fun h => hex ⟨(k : ℤ), (pent_ofNat k).trans h.symm⟩
      have h2 : n ≠ pentNeg k := fun h => hex ⟨-(k : ℤ), (pent_neg_ofNat k).trans h.symm⟩
      simp [h1, h2]

private lemma norm_pentCoeff_le_one (n : ℕ) : ‖(pentCoeff n : ℂ)‖ ≤ 1 := by
  classical rw [pentCoeff_eq_ite]; split_ifs <;> simp

private lemma summable_pentCoeff_norm {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => ‖(pentCoeff n : ℂ) * z ^ n‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => by
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg z) n) (norm_pentCoeff_le_one n))
    (summable_geometric_of_lt_one (norm_nonneg z) hz)

private lemma genE_eq_tsum_nat (z : ℂ) :
    genE z = ∑' n : ℕ, (pentCoeff n : ℂ) * z ^ n := by
  classical
  unfold genE
  have hterm : ∀ n : ℕ, (pentCoeff n : ℂ) * z ^ n =
      if h : ∃ m : ℤ, pent m = n then
        (-1 : ℂ) ^ (Classical.choose h) * z ^ pent (Classical.choose h)
      else 0 := fun n => by
    rw [pentCoeff_eq_ite]
    split_ifs with h
    · rw [Classical.choose_spec h]
    · simp
  simp_rw [hterm]
  symm
  refine tsum_eq_tsum_of_ne_zero_bij (fun m : ↑(Function.support
      (fun m : ℤ => (-1 : ℂ) ^ m * z ^ pent m)) => pent m.1) ?_ ?_ ?_
  · intro a b hab; exact Subtype.ext (pent_injective hab)
  · intro n hn
    rw [Function.mem_support] at hn
    by_cases h : ∃ m : ℤ, pent m = n
    · refine Set.mem_range.mpr ⟨⟨Classical.choose h, ?_⟩, Classical.choose_spec h⟩
      rw [dif_pos h] at hn; exact hn
    · rw [dif_neg h] at hn; exact (hn rfl).elim
  · rintro ⟨m, hm⟩
    have h : ∃ m' : ℤ, pent m' = pent m := ⟨m, rfl⟩
    rw [dif_pos h, pent_injective (Classical.choose_spec h)]

private lemma genE_mul_genP {z : ℂ} (hz : ‖z‖ < 1) : genE z * genP z = 1 := by
  rw [genE_eq_tsum_nat z, genP]
  have hs1 := summable_pentCoeff_norm hz
  have hs2 : Summable (fun n : ℕ => ‖(pNat n : ℂ) * z ^ n‖) :=
    (summable_pNat_real (norm_nonneg z) hz).congr fun n => by
      rw [norm_mul, Complex.norm_natCast, norm_pow]
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hs1 hs2]
  have hc : ∀ n : ℕ, (∑ m ∈ Finset.range (n + 1),
      ((pentCoeff m : ℂ) * z ^ m) * ((pNat (n - m) : ℂ) * z ^ (n - m))) =
      if n = 0 then 1 else 0 := fun n => by
    have h1 : (∑ m ∈ Finset.range (n + 1),
        ((pentCoeff m : ℂ) * z ^ m) * ((pNat (n - m) : ℂ) * z ^ (n - m))) =
        ((∑ m ∈ Finset.range (n + 1), pentCoeff m * (pNat (n - m) : ℤ) : ℤ) : ℂ) * z ^ n := by
      push_cast; rw [sum_mul]
      refine sum_congr rfl fun m hm => ?_
      have hle : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
      calc (pentCoeff m : ℂ) * z ^ m * ((pNat (n - m) : ℂ) * z ^ (n - m))
          = (pentCoeff m : ℂ) * (pNat (n - m) : ℂ) * (z ^ m * z ^ (n - m)) := by ring
        _ = (pentCoeff m : ℂ) * (pNat (n - m) : ℂ) * z ^ n := by
            rw [← pow_add, Nat.add_sub_of_le hle]
    have hconv : (∑ m ∈ Finset.range (n + 1), pentCoeff m * (pNat (n - m) : ℤ)) =
        if n = 0 then 1 else 0 := by
      rw [← pNat_pentagonal_sum n, ← sum_fiberwise_of_maps_to (g := fun S => ∑ x ∈ S, x)
        (fun S hS => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hS).2))]
      refine sum_congr rfl fun m hm => ?_
      have hmle : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
      have hflt : ((Finset.Icc 1 n).powerset.filter (fun S => ∑ x ∈ S, x ≤ n)).filter
          (fun S => ∑ x ∈ S, x = m) =
          (Finset.Icc 1 n).powerset.filter (fun S => ∑ x ∈ S, x = m) := by
        ext S; simp only [mem_filter]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hmle⟩, h.2⟩⟩
      rw [hflt, ← euler_pentagonal_finset n m hmle, sum_mul]
      exact sum_congr rfl fun S hS => by rw [(mem_filter.mp hS).2]
    rw [h1, hconv]
    split_ifs with h0 <;> simp [h0]
  simp_rw [hc, tsum_ite_eq]

private lemma genE_ne_zero {z : ℂ} (hz : ‖z‖ < 1) : genE z ≠ 0 :=
  fun h => (zero_ne_one' ℂ) (by simpa [h] using genE_mul_genP hz)

private lemma genP_eq_inv {z : ℂ} (hz : ‖z‖ < 1) : genP z = (genE z)⁻¹ :=
  eq_inv_of_mul_eq_one_right (genE_mul_genP hz)

private lemma genE_mul_genQ {z : ℂ} (hz : ‖z‖ < 1) : genE z * genQ z = genE (z ^ 2) := by
  have hz2 : ‖z ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz (by norm_num)
  rw [genE_eq_tsum_nat z, genQ, genE_eq_tsum_nat (z ^ 2)]
  have hs1 := summable_pentCoeff_norm hz
  have hs2 : Summable (fun n : ℕ => ‖(qNat n : ℂ) * z ^ n‖) :=
    (summable_qNat_real (norm_nonneg z) hz).congr fun n => by
      rw [norm_mul, Complex.norm_natCast, norm_pow]
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hs1 hs2]
  have hc : ∀ n : ℕ, (∑ m ∈ Finset.range (n + 1),
      ((pentCoeff m : ℂ) * z ^ m) * ((qNat (n - m) : ℂ) * z ^ (n - m))) =
      if n % 2 = 0 then (pentCoeff (n / 2) : ℂ) * z ^ n else 0 := fun n => by
    have h1 : (∑ m ∈ Finset.range (n + 1),
        ((pentCoeff m : ℂ) * z ^ m) * ((qNat (n - m) : ℂ) * z ^ (n - m))) =
        ((∑ m ∈ Finset.range (n + 1), pentCoeff m * (qNat (n - m) : ℤ) : ℤ) : ℂ) * z ^ n := by
      push_cast; rw [sum_mul]
      refine sum_congr rfl fun m hm => ?_
      have hle : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
      calc (pentCoeff m : ℂ) * z ^ m * ((qNat (n - m) : ℂ) * z ^ (n - m))
          = (pentCoeff m : ℂ) * (qNat (n - m) : ℂ) * (z ^ m * z ^ (n - m)) := by ring
        _ = (pentCoeff m : ℂ) * (qNat (n - m) : ℂ) * z ^ n := by
            rw [← pow_add, Nat.add_sub_of_le hle]
    rw [h1, qNat_pentagonal_sum n]
    split_ifs <;> simp
  simp_rw [hc]
  let g2 : ℕ → ℂ := fun n => if n % 2 = 0 then (pentCoeff (n / 2) : ℂ) * z ^ n else 0
  change (∑' n : ℕ, g2 n) = _
  have h2 : (fun k : ℕ => (pentCoeff k : ℂ) * (z ^ 2) ^ k) = fun k => g2 (2 * k) := by
    ext k; simp [g2, pow_mul]
  rw [h2]
  exact tsum_eq_tsum_of_ne_zero_bij (fun k : ↑(Function.support (fun k => g2 (2 * k))) => 2 * k.1)
    (fun a b h => Subtype.ext (by dsimp at h; omega))
    (fun n hn => by
      rw [Function.mem_support] at hn
      by_cases he : n % 2 = 0
      · refine Set.mem_range.mpr ⟨⟨n / 2, ?_⟩, by dsimp; omega⟩
        rw [Function.mem_support, show 2 * (n / 2) = n by omega]; exact hn
      · exact (hn (if_neg he)).elim)
    (fun _ => rfl)

private lemma genQ_eq_div {z : ℂ} (hz : ‖z‖ < 1) : genQ z = genE (z ^ 2) / genE z := by
  rw [eq_div_iff (genE_ne_zero hz), mul_comm]; exact genE_mul_genQ hz

/-- Finite Euler product converges to `genE z` for every `‖z‖ < 1`. -/
private lemma tendsto_prodE {z : ℂ} (hz : ‖z‖ < 1) :
    Filter.Tendsto (fun N : ℕ => ∏ k ∈ Finset.Icc 1 N, (1 - z ^ k))
      Filter.atTop (nhds (genE z)) := by
  rw [genE_eq_tsum_nat z]
  have hmaj : Summable (fun n : ℕ => (qNat n : ℝ) * ‖z‖ ^ n) :=
    summable_qNat_real (norm_nonneg z) hz
  have hsp : Summable (fun n : ℕ => (pentCoeff n : ℂ) * z ^ n) :=
      (summable_pentCoeff_norm hz).of_norm
  have hexp : ∀ N : ℕ, ∏ k ∈ Finset.Icc 1 N, (1 - z ^ k) =
      ∑ n ∈ Finset.range (N + 1), (pentCoeff n : ℂ) * z ^ n +
      ∑ S ∈ (Finset.Icc 1 N).powerset.filter (fun S => N < ∑ x ∈ S, x),
        (-1 : ℂ) ^ S.card * z ^ (∑ x ∈ S, x) := fun N => by
    have h1 : ∏ k ∈ Finset.Icc 1 N, ((1 : ℂ) + (-z ^ k)) =
        ∑ S ∈ (Finset.Icc 1 N).powerset, (-1 : ℂ) ^ S.card * z ^ (∑ x ∈ S, x) := by
      rw [Finset.prod_one_add]
      refine sum_congr rfl fun S _ => ?_
      have : ∏ k ∈ S, (-z ^ k) = ∏ k ∈ S, ((-1 : ℂ) * z ^ k) := by simp
      rw [this, prod_mul_distrib, prod_const, prod_pow_eq_pow_sum]
    simp_rw [sub_eq_add_neg]
    rw [h1, ← sum_filter_add_sum_filter_not (Finset.Icc 1 N).powerset (fun S => (∑ x ∈ S, x) ≤ N)]
    congr 1
    · rw [← sum_fiberwise_of_maps_to (g := fun S : Finset ℕ => ∑ x ∈ S, x) (t := Finset.range (N +
      1))
        (fun S hS => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hS).2))]
      refine sum_congr rfl fun n hn => ?_
      have hle : n ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hn)
      have hfeq : ((Finset.Icc 1 N).powerset.filter (fun S => (∑ x ∈ S, x) ≤ N)).filter
          (fun S => (∑ x ∈ S, x) = n) =
          (Finset.Icc 1 N).powerset.filter (fun S => (∑ x ∈ S, x) = n) := by
        ext S; simp only [mem_filter]; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by omega⟩,
          h.2⟩⟩
      rw [hfeq, ← euler_pentagonal_finset N n hle, Int.cast_sum, sum_mul]
      exact sum_congr rfl fun S hS => by rw [(mem_filter.mp hS).2]; simp
    · congr 1; ext S; simp only [mem_filter, not_le]
  have htail_le : ∀ N : ℕ,
      ‖∑ S ∈ (Finset.Icc 1 N).powerset.filter (fun S => N < ∑ x ∈ S, x),
        (-1 : ℂ) ^ S.card * z ^ (∑ x ∈ S, x)‖ ≤
      ∑' n : ℕ, (qNat (n + N + 1) : ℝ) * ‖z‖ ^ (n + N + 1) := fun N => by
    set M := N * N + N
    have hmax : ∀ S ∈ (Finset.Icc 1 N).powerset, (∑ x ∈ S, x) ≤ M := fun S hS => by
      have h1 : ∑ x ∈ S, x ≤ ∑ _ ∈ S, N :=
        sum_le_sum fun x hx => (mem_Icc.mp (mem_powerset.mp hS hx)).2
      have h2 : S.card ≤ N := (card_le_card (mem_powerset.mp hS)).trans (by simp)
      rw [sum_const, smul_eq_mul] at h1
      exact h1.trans (le_trans (Nat.mul_le_mul_right N h2) (Nat.le_add_right _ _))
    refine (norm_sum_le _ _).trans ?_
    have hnorm : ∀ S : Finset ℕ, ‖(-1 : ℂ) ^ S.card * z ^ (∑ x ∈ S, x)‖ = ‖z‖ ^ (∑ x ∈ S, x) :=
      fun S => by simp
    simp_rw [hnorm]
    rw [← sum_fiberwise_of_maps_to (g := fun S : Finset ℕ => ∑ x ∈ S, x)
      (t := Finset.Icc (N + 1) M) (fun S hS => by
        obtain ⟨h1, h2⟩ := mem_filter.mp hS
        exact mem_Icc.mpr ⟨h2, hmax S h1⟩)]
    have hfib : ∀ n ∈ Finset.Icc (N + 1) M,
        (∑ S ∈ ((Finset.Icc 1 N).powerset.filter (fun S => N < ∑ x ∈ S, x)).filter
          (fun S => (∑ x ∈ S, x) = n), ‖z‖ ^ (∑ x ∈ S, x)) ≤ (qNat n : ℝ) * ‖z‖ ^ n := by
      intro n hn
      have hn1 : N + 1 ≤ n := (mem_Icc.mp hn).1
      have hnM : n ≤ M := (mem_Icc.mp hn).2
      calc _ = ∑ S ∈ ((Finset.Icc 1 N).powerset.filter (fun S => N < ∑ x ∈ S, x)).filter
              (fun S => (∑ x ∈ S, x) = n), ‖z‖ ^ n :=
            sum_congr rfl fun S hS => by rw [(mem_filter.mp hS).2]
        _ ≤ ((Finset.Icc 1 M).powerset.filter (fun S => (∑ x ∈ S, x) = n)).card * ‖z‖ ^ n := by
            rw [sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card fun S hS => ?_))
              (by positivity)
            simp only [mem_filter, mem_powerset] at hS ⊢
            exact ⟨hS.1.1.trans (Icc_subset_Icc_right (by omega)), hS.2⟩
        _ = (qNat n : ℝ) * ‖z‖ ^ n := by rw [qNat_eq_card_subsets M n hnM]
    refine (sum_le_sum hfib).trans ?_
    have himg : Finset.Icc (N + 1) M = (Finset.range (M - N)).image (fun k => k + N + 1) := by
      ext n; simp only [mem_Icc, mem_image, mem_range]
      exact ⟨fun h => ⟨n - (N + 1), by omega, by omega⟩, fun ⟨k, _, hk⟩ => by omega⟩
    rw [himg, sum_image (fun _ _ _ _ h => by omega)]
    exact (hmaj.comp_injective (fun a b (h : a + N + 1 = b + N + 1) => by omega)).sum_le_tsum _
      fun _ _ => by positivity
  have htail0 : Filter.Tendsto
      (fun N : ℕ => ∑ S ∈ (Finset.Icc 1 N).powerset.filter (fun S => N < ∑ x ∈ S, x),
        (-1 : ℂ) ^ S.card * z ^ (∑ x ∈ S, x)) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm htail_le ?_
    have hst : ∀ N : ℕ, (∑' n : ℕ, (qNat (n + N + 1) : ℝ) * ‖z‖ ^ (n + N + 1)) =
        (∑' n : ℕ, (qNat n : ℝ) * ‖z‖ ^ n) -
          ∑ n ∈ Finset.range (N + 1), (qNat n : ℝ) * ‖z‖ ^ n := fun N => by
      have := hmaj.sum_add_tsum_nat_add (N + 1)
      simp only [add_assoc] at this ⊢; linarith
    simp_rw [hst]
    have htr := (tendsto_const_nhds (x := ∑' n : ℕ, (qNat n : ℝ) * ‖z‖ ^ n)).sub
      (hmaj.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1))
    rw [sub_self] at htr; exact htr
  simp_rw [hexp]
  simpa using (hsp.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)).add htail0

private lemma norm_genP_minor {b θ : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 53 / 1000)
    (hθ0 : 4 * b ≤ θ) (hθ1 : θ ≤ Real.pi) :
    ‖genP (Complex.exp (-((b : ℂ) - Complex.I * θ)))‖ ≤
      ‖genP (Complex.exp (-(b : ℂ)))‖ * Real.exp (-((9 / 10 : ℝ) / b)) := by
  set z : ℂ := Complex.exp (-((b : ℂ) - Complex.I * θ))
  set x : ℝ := Real.exp (-b)
  have hz : ‖z‖ < 1 := by
    simp only [z, Complex.norm_exp, Real.exp_lt_one_iff]; simp [hb0]
  have hxC : ‖Complex.exp (-(b : ℂ))‖ < 1 := by
    simp only [Complex.norm_exp, Real.exp_lt_one_iff]; simp [hb0]
  have hsum : Summable (fun k : ℕ => Real.exp (-((k + 1 : ℕ) : ℝ) * b) *
      (1 - Real.cos (((k + 1 : ℕ) : ℝ) * θ))) := by
    have hg : Summable (fun k : ℕ => (2 : ℝ) * x ^ (k + 1)) :=
      ((summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by linarith))).comp_injective Nat.succ_injective).mul_left 2
    refine Summable.of_nonneg_of_le
      (fun k => mul_nonneg (Real.exp_pos _).le (by linarith [Real.cos_le_one (((k + 1 : ℕ) : ℝ) *
        θ)]))
      (fun k => ?_) hg
    have : Real.exp (-((k + 1 : ℕ) : ℝ) * b) = x ^ (k + 1) := by
      simp only [x, ← Real.exp_nat_mul]; congr 1; ring
    rw [this]; nlinarith [Real.neg_one_le_cos (((k + 1 : ℕ) : ℝ) * θ),
      pow_pos (Real.exp_pos (-b)) (k + 1)]
  have hprod_ge : ∀ N : ℕ,
      (∏ k ∈ Finset.Icc 1 N, ‖1 - (Complex.exp (-(b : ℂ))) ^ k‖) *
        Real.exp (∑ j ∈ Finset.range N, Real.exp (-((j + 1 : ℕ) : ℝ) * b) *
          (1 - Real.cos (((j + 1 : ℕ) : ℝ) * θ))) ≤
      ‖∏ k ∈ Finset.Icc 1 N, (1 - z ^ k)‖ := fun N => by
    have himg : Finset.Icc 1 N = (Finset.range N).image (· + 1) := by
      ext k; simp only [mem_Icc, mem_image, mem_range]
      exact ⟨fun h => ⟨k - 1, by omega, by omega⟩, fun ⟨j, _, hj⟩ => by omega⟩
    rw [norm_prod, himg, prod_image (fun _ _ _ _ h => by omega),
      prod_image (fun _ _ _ _ h => by omega), Real.exp_sum, ← prod_mul_distrib]
    refine prod_le_prod (fun _ _ => by positivity) fun j _ => ?_
    set rj := Real.exp (-((j + 1 : ℕ) : ℝ) * b)
    have hrj0 : 0 < rj := Real.exp_pos _
    have hrj1 : rj < 1 := Real.exp_lt_one_iff.mpr
      (by rw [neg_mul]; exact neg_neg_of_pos (by positivity))
    have hzk : z ^ (j + 1) = (rj : ℂ) * Complex.exp (((((j + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) *
        Complex.I) := by
      simp only [z, rj, ← Complex.exp_nat_mul, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hxk : ‖1 - (Complex.exp (-(b : ℂ))) ^ (j + 1)‖ = 1 - rj := by
      rw [← Complex.exp_nat_mul, show ((j + 1 : ℕ) : ℂ) * -(b : ℂ) = ((-((j + 1 : ℕ) : ℝ) *
        b : ℝ) : ℂ)
        by push_cast; ring, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_of_nonneg (by linarith)]
    rw [hzk, hxk]
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by linarith)).trans
      (norm_one_sub_ge_exp_m12 hrj0 hrj1 (((j + 1 : ℕ) : ℝ) * θ))
    have : 0 ≤ rj ^ 2 / 2 * (1 - Real.cos (2 * (((j + 1 : ℕ) : ℝ) * θ))) :=
      mul_nonneg (by positivity) (by linarith [Real.cos_le_one (2 * (((j + 1 : ℕ) : ℝ) * θ))])
    linarith
  have hlim_l : Filter.Tendsto (fun N : ℕ =>
      (∏ k ∈ Finset.Icc 1 N, ‖1 - (Complex.exp (-(b : ℂ))) ^ k‖) *
        Real.exp (∑ j ∈ Finset.range N, Real.exp (-((j + 1 : ℕ) : ℝ) * b) *
          (1 - Real.cos (((j + 1 : ℕ) : ℝ) * θ)))) Filter.atTop
      (nhds (‖genE (Complex.exp (-(b : ℂ)))‖ *
        Real.exp (∑' j : ℕ, Real.exp (-((j + 1 : ℕ) : ℝ) * b) *
          (1 - Real.cos (((j + 1 : ℕ) : ℝ) * θ))))) := by
    have h1 := (tendsto_prodE hxC).norm
    simp_rw [norm_prod] at h1
    exact h1.mul (Real.continuous_exp.continuousAt.tendsto.comp hsum.hasSum.tendsto_sum_nat)
  have hE_ge : ‖genE (Complex.exp (-(b : ℂ)))‖ * Real.exp ((9 / 10 : ℝ) / b) ≤ ‖genE z‖ :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (minor_drop_P hb0 hb1 hθ0 hθ1))
      (norm_nonneg _)).trans (le_of_tendsto_of_tendsto hlim_l (tendsto_prodE hz).norm
        (Filter.Eventually.of_forall hprod_ge))
  rw [genP_eq_inv hz, genP_eq_inv hxC, norm_inv, norm_inv, Real.exp_neg, ← mul_inv]
  exact inv_anti₀ (mul_pos (norm_pos_iff.mpr (genE_ne_zero hxC)) (Real.exp_pos _)) hE_ge

private lemma norm_genQ_minor {a θ : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 36 / 1000)
    (hθ0 : 4 * a ≤ θ) (hθ1 : θ ≤ Real.pi) :
    ‖genQ (Complex.exp (-((a : ℂ) - Complex.I * θ)))‖ ≤
      ‖genQ (Complex.exp (-(a : ℂ)))‖ * Real.exp (-((27 / 50 : ℝ) / a)) := by
  set z : ℂ := Complex.exp (-((a : ℂ) - Complex.I * θ))
  set x0 : ℂ := Complex.exp (-(a : ℂ))
  have hz : ‖z‖ < 1 := by simp [z, Complex.norm_exp, ha0]
  have hz2 : ‖z ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz (by norm_num)
  have hx0 : ‖x0‖ < 1 := by simp [x0, Complex.norm_exp, ha0]
  have hx02 : ‖x0 ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg x0) hx0 (by norm_num)
  have hsplit_odd : ∀ (u : ℂ) (N : ℕ),
      (∏ j ∈ Finset.range N, (1 - u ^ (2 * j + 1))) * (∏ k ∈ Finset.Icc 1 N, (1 - (u ^ 2) ^ k)) =
        ∏ k ∈ Finset.Icc 1 (2 * N), (1 - u ^ k) := fun u N => by
    induction N with
    | zero => simp
    | succ N ih =>
      have hI1 : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      have hI2 : Finset.Icc 1 (2 * (N + 1)) =
          insert (2 * N + 2) (insert (2 * N + 1) (Finset.Icc 1 (2 * N))) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      rw [prod_range_succ, hI1, prod_insert (by simp), hI2,
        prod_insert (by simp), prod_insert (by simp), ← ih, ← pow_mul]
      ring
  have htend_odd : ∀ {u : ℂ} (hu : ‖u‖ < 1) (hu2 : ‖u ^ 2‖ < 1),
      Filter.Tendsto (fun N : ℕ => ∏ j ∈ Finset.range N, (1 - u ^ (2 * j + 1)))
        Filter.atTop (nhds (genE u / genE (u ^ 2))) := fun {u} hu hu2 => by
    have hmul2 : Filter.Tendsto (fun N : ℕ => 2 * N) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩
    have h2N : Filter.Tendsto (fun N : ℕ => ∏ k ∈ Finset.Icc 1 (2 * N), (1 - u ^ k))
        Filter.atTop (nhds (genE u)) := (tendsto_prodE hu).comp hmul2
    have hdiv := h2N.div (tendsto_prodE hu2) (genE_ne_zero hu2)
    refine hdiv.congr' (Filter.Eventually.of_forall fun N => ?_)
    change (∏ k ∈ Finset.Icc 1 (2 * N), (1 - u ^ k)) / (∏ k ∈ Finset.Icc 1 N, (1 - (u ^ 2) ^ k)) = _
    have hnz : ∏ k ∈ Finset.Icc 1 N, (1 - (u ^ 2) ^ k) ≠ 0 :=
      prod_ne_zero_iff.mpr fun k hk => sub_ne_zero.mpr fun he => by
        have hlt : ‖(u ^ 2) ^ k‖ < 1 := by
          rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hu2 (by have := (mem_Icc.mp hk).1; omega)
        rw [← he, norm_one] at hlt; linarith
    rw [← hsplit_odd u N, mul_div_cancel_right₀ _ hnz]
  let f1 : ℕ → ℝ := fun j => Real.exp (-((2 * j + 1 : ℕ) : ℝ) * a) *
    (1 - Real.cos (((2 * j + 1 : ℕ) : ℝ) * θ))
  let f2 : ℕ → ℝ := fun j => (Real.exp (-((2 * j + 1 : ℕ) : ℝ) * a)) ^ 2 *
    (1 - Real.cos (2 * (((2 * j + 1 : ℕ) : ℝ) * θ)))
  have hs1 : Summable f1 := by
    refine Summable.of_nonneg_of_le
      (fun j => mul_nonneg (Real.exp_pos _).le (by linarith [Real.cos_le_one (((2 * j +
        1 : ℕ) : ℝ) * θ)]))
      (fun j => show f1 j ≤ 2 * (Real.exp (-a)) ^ (2 * j + 1) by
        dsimp only [f1]
        rw [show Real.exp (-((2 * j + 1 : ℕ) : ℝ) * a) = (Real.exp (-a)) ^ (2 * j + 1) by
          rw [← Real.exp_nat_mul]; congr 1; ring]
        nlinarith [Real.neg_one_le_cos (((2 * j + 1 : ℕ) : ℝ) * θ),
          pow_pos (Real.exp_pos (-a)) (2 * j + 1)])
      (((summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by linarith))).comp_injective (fun _ _ h => by omega)).mul_left 2)
  have hs2 : Summable f2 := by
    refine Summable.of_nonneg_of_le
      (fun j => mul_nonneg (by positivity) (by linarith [Real.cos_le_one (2 * (((2 * j +
        1 : ℕ) : ℝ) * θ))]))
      (fun j => show f2 j ≤ 2 * (Real.exp (-2 * a)) ^ (2 * j + 1) by
        dsimp only [f2]
        rw [show (Real.exp (-((2 * j + 1 : ℕ) : ℝ) * a)) ^ 2 = (Real.exp (-2 * a)) ^ (2 * j + 1) by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; ring]
        nlinarith [Real.neg_one_le_cos (2 * (((2 * j + 1 : ℕ) : ℝ) * θ)),
          pow_pos (Real.exp_pos (-2 * a)) (2 * j + 1)])
      (((summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by linarith))).comp_injective (fun _ _ h => by omega)).mul_left 2)
  have hprod_ge : ∀ N : ℕ,
      ‖∏ j ∈ Finset.range N, (1 - x0 ^ (2 * j + 1))‖ *
        Real.exp (∑ j ∈ Finset.range N, (f1 j + (1 / 2) * f2 j)) ≤
      ‖∏ j ∈ Finset.range N, (1 - z ^ (2 * j + 1))‖ := fun N => by
    rw [norm_prod, norm_prod, Real.exp_sum, ← prod_mul_distrib]
    refine prod_le_prod (fun _ _ => by positivity) fun j _ => ?_
    set rj := Real.exp (-((2 * j + 1 : ℕ) : ℝ) * a)
    have hrj0 : 0 < rj := Real.exp_pos _
    have hrj1 : rj < 1 := Real.exp_lt_one_iff.mpr
      (by rw [neg_mul]; exact neg_neg_of_pos (by positivity))
    have hzj : z ^ (2 * j + 1) =
        (rj : ℂ) * Complex.exp (((((2 * j + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
      simp only [z, rj, ← Complex.exp_nat_mul, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hxj : ‖1 - x0 ^ (2 * j + 1)‖ = 1 - rj := by
      rw [show x0 ^ (2 * j + 1) = (rj : ℂ) by
        simp only [x0, rj, ← Complex.exp_nat_mul, Complex.ofReal_exp]; congr 1; push_cast; ring,
        ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_of_nonneg (by linarith)]
    rw [hzj, hxj]
    have h12 := norm_one_sub_ge_exp_m12 hrj0 hrj1 (((2 * j + 1 : ℕ) : ℝ) * θ)
    have heq : f1 j + (1 / 2) * f2 j = rj * (1 - Real.cos (((2 * j + 1 : ℕ) : ℝ) * θ)) +
        rj ^ 2 / 2 * (1 - Real.cos (2 * (((2 * j + 1 : ℕ) : ℝ) * θ))) := by
      dsimp only [f1, f2, rj]; ring
    rwa [heq]
  have hs12 : HasSum (fun j => f1 j + (1 / 2) * f2 j) (∑' j, f1 j + (1 / 2) * ∑' j, f2 j) :=
    hs1.hasSum.add (hs2.hasSum.mul_left (1 / 2))
  have hlim_l := (htend_odd hx0 hx02).norm.mul
    (Real.continuous_exp.continuousAt.tendsto.comp hs12.tendsto_sum_nat)
  have hge : ‖genE x0 / genE (x0 ^ 2)‖ * Real.exp ((27 / 50 : ℝ) / a) ≤
      ‖genE z / genE (z ^ 2)‖ :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (minor_drop_Q ha0 ha1 hθ0 hθ1))
      (norm_nonneg _)).trans (le_of_tendsto_of_tendsto hlim_l (htend_odd hz hz2).norm
        (Filter.Eventually.of_forall hprod_ge))
  have hpos0 : 0 < ‖genE x0 / genE (x0 ^ 2)‖ :=
    norm_pos_iff.mpr (div_ne_zero (genE_ne_zero hx0) (genE_ne_zero hx02))
  have hinv := inv_anti₀ (mul_pos hpos0 (Real.exp_pos _)) hge
  simpa only [genQ_eq_div hz, genQ_eq_div hx0, norm_div, inv_div, mul_inv, Real.exp_neg] using hinv

/-! ### Section 6B: Half-interval Cauchy difference and shared saddle-point helpers -/

private lemma cauchy_diff_half {f : ℕ → ℕ} {α : ℝ} (hα : 0 < α)
    (hsum : Summable (fun m : ℕ => (f m : ℝ) * (Real.exp (-α)) ^ m)) (n : ℕ) (γ : ℝ) :
    (f (n + 1) : ℝ) - γ * (f n : ℝ) = (1 / Real.pi) *
      ∫ θ in (0 : ℝ)..Real.pi,
        ((∑' m : ℕ, (f m : ℂ) * (Complex.exp (-((α : ℂ) - Complex.I * θ))) ^ m) *
          Complex.exp ((n : ℂ) * ((α : ℂ) - Complex.I * θ)) *
          (Complex.exp ((α : ℂ) - Complex.I * θ) - (γ : ℂ))).re := by
  let w : ℝ → ℂ := fun θ => (α : ℂ) - Complex.I * θ
  let H : ℝ → ℂ := fun θ => ∑' m : ℕ, (f m : ℂ) * (Complex.exp (-w θ)) ^ m
  have hw_c : Continuous w :=
    continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)
  have hH_cont : Continuous H := by
    refine continuous_tsum (fun m => continuous_const.mul
      ((Complex.continuous_exp.comp hw_c.neg).pow m)) hsum fun m θ => ?_
    rw [norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_exp]
    have : (-w θ).re = -α := by simp [w]
    rw [this]
  have hc1 : Continuous (fun θ : ℝ => (H θ * Complex.exp (((n + 1 : ℕ) : ℂ) * w θ)).re) :=
    Complex.continuous_re.comp (hH_cont.mul
      (Complex.continuous_exp.comp (continuous_const.mul hw_c)))
  have hc0 : Continuous (fun θ : ℝ => (H θ * Complex.exp ((n : ℂ) * w θ)).re) :=
    Complex.continuous_re.comp (hH_cont.mul
      (Complex.continuous_exp.comp (continuous_const.mul hw_c)))
  rw [cauchy_coeff_real hα hsum (n + 1), cauchy_coeff_real hα hsum n]
  have hcomb : (1 / (2 * Real.pi)) * (∫ θ in (-Real.pi)..Real.pi,
        (H θ * Complex.exp (((n + 1 : ℕ) : ℂ) * w θ)).re) -
      γ * ((1 / (2 * Real.pi)) * (∫ θ in (-Real.pi)..Real.pi,
        (H θ * Complex.exp ((n : ℂ) * w θ)).re)) =
      (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi,
        (H θ * Complex.exp ((n : ℂ) * w θ) * (Complex.exp (w θ) - (γ : ℂ))).re := by
    rw [mul_left_comm γ, ← mul_sub, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _)
        ((hc0.const_mul γ).intervalIntegrable _ _)]
    congr 1; refine intervalIntegral.integral_congr fun θ _ => ?_
    have : H θ * Complex.exp ((n : ℂ) * w θ) * (Complex.exp (w θ) - (γ : ℂ)) =
        H θ * Complex.exp (((n + 1 : ℕ) : ℂ) * w θ) -
          (γ : ℂ) * (H θ * Complex.exp ((n : ℂ) * w θ)) := by
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Complex.exp_add]; ring
    rw [this, Complex.sub_re, Complex.re_ofReal_mul]
  change (1 / (2 * Real.pi)) * (∫ θ in (-Real.pi)..Real.pi,
        (H θ * Complex.exp (((n + 1 : ℕ) : ℂ) * w θ)).re) -
      γ * ((1 / (2 * Real.pi)) * (∫ θ in (-Real.pi)..Real.pi,
        (H θ * Complex.exp ((n : ℂ) * w θ)).re)) =
    (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
      (H θ * Complex.exp ((n : ℂ) * w θ) * (Complex.exp (w θ) - (γ : ℂ))).re
  rw [hcomb]
  let g : ℝ → ℝ := fun θ => (H θ * Complex.exp ((n : ℂ) * w θ) * (Complex.exp (w θ) - (γ : ℂ))).re
  have hg_cont : Continuous g :=
    Complex.continuous_re.comp ((hH_cont.mul
      (Complex.continuous_exp.comp (continuous_const.mul hw_c))).mul
      ((Complex.continuous_exp.comp hw_c).sub continuous_const))
  have heven : ∀ θ : ℝ, g (-θ) = g θ := fun θ => by
    have hw : w (-θ) = starRingEnd ℂ (w θ) := by
      apply Complex.ext <;> simp [w]
    have hH : H (-θ) = starRingEnd ℂ (H θ) := by
      dsimp only [H]
      rw [Complex.conj_tsum]
      refine tsum_congr fun m => ?_
      rw [hw, ← map_neg, map_mul, map_natCast, map_pow, Complex.exp_conj]
    dsimp only [g]
    have htot : H (-θ) * Complex.exp ((n : ℂ) * w (-θ)) * (Complex.exp (w (-θ)) - (γ : ℂ)) =
        starRingEnd ℂ (H θ * Complex.exp ((n : ℂ) * w θ) * (Complex.exp (w θ) - (γ : ℂ))) := by
      have hn1 : Complex.exp ((n : ℂ) * w (-θ)) = starRingEnd ℂ (Complex.exp ((n : ℂ) * w θ)) := by
        rw [← Complex.exp_conj, map_mul, map_natCast, hw]
      have hn2 : Complex.exp (w (-θ)) = starRingEnd ℂ (Complex.exp (w θ)) := by
        rw [← Complex.exp_conj, hw]
      rw [hH, hn1, hn2, map_mul, map_mul, map_sub, Complex.conj_ofReal]
    rw [htot, Complex.conj_re]
  have hsp := (intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) (-Real.pi) 0)
    (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 Real.pi)).symm
  have hneg : ∫ θ in (-Real.pi)..(0 : ℝ), g θ = ∫ θ in (0 : ℝ)..Real.pi, g θ := by
    have hd : ∀ θ : ℝ, g (-θ) = g θ := heven
    have hcomp : ∫ θ in (-Real.pi)..-(0 : ℝ), g θ = ∫ θ in (0 : ℝ)..Real.pi, g (-θ) :=
      (intervalIntegral.integral_comp_neg g).symm
    rw [neg_zero] at hcomp; rw [hcomp]
    exact intervalIntegral.integral_congr fun θ _ => hd θ
  show (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, g θ =
    (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, g θ
  rw [hsp, hneg]; ring

private lemma saddle_exponent_eq {α θ : ℝ} (hα : 0 < α) (n : ℕ) :
    let w : ℂ := (α : ℂ) - Complex.I * θ
    (n : ℂ) * (α : ℂ) ^ 2 / w + (n : ℂ) * w - 2 * (n : ℂ) * (α : ℂ) =
      ((-(n : ℝ) * α * θ ^ 2 / (α ^ 2 + θ ^ 2) : ℝ) : ℂ) -
        Complex.I * (((n : ℝ) * θ ^ 3 / (α ^ 2 + θ ^ 2) : ℝ) : ℂ) := by
  intro w
  have hd : (α ^ 2 + θ ^ 2 : ℝ) ≠ 0 := by positivity
  have hdC : ((α : ℂ) ^ 2 + (θ : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hd
  have hw_mul : w * ((α : ℂ) + Complex.I * θ) = (α : ℂ) ^ 2 + (θ : ℂ) ^ 2 := by
    dsimp only [w]; linear_combination -(θ : ℂ) ^ 2 * Complex.I_sq
  have hw0 : w ≠ 0 := fun h => hdC (by rw [← hw_mul, h, zero_mul])
  have h1 : ((n : ℂ) * (α : ℂ) ^ 2 / w + (n : ℂ) * w - 2 * (n : ℂ) * (α : ℂ)) *
      (w * ((α : ℂ) + Complex.I * θ)) =
      (((-(n : ℝ) * α * θ ^ 2 / (α ^ 2 + θ ^ 2) : ℝ) : ℂ) -
        Complex.I * (((n : ℝ) * θ ^ 3 / (α ^ 2 + θ ^ 2) : ℝ) : ℂ)) *
      ((α : ℂ) ^ 2 + (θ : ℂ) ^ 2) := by
    calc ((n : ℂ) * (α : ℂ) ^ 2 / w + (n : ℂ) * w - 2 * (n : ℂ) * (α : ℂ)) *
            (w * ((α : ℂ) + Complex.I * θ))
        = ((n : ℂ) * (α : ℂ) ^ 2 + (n : ℂ) * w ^ 2 - 2 * (n : ℂ) * (α : ℂ) * w) *
            ((α : ℂ) + Complex.I * θ) := by
          rw [← mul_assoc]; congr 1; field_simp [hw0]
      _ = (n : ℂ) * (-(α : ℂ) * (θ : ℂ) ^ 2 - Complex.I * (θ : ℂ) ^ 3) := by
          dsimp only [w]
          linear_combination
            ((n : ℂ) * ((α : ℂ) * (θ : ℂ) ^ 2 + Complex.I * (θ : ℂ) ^ 3)) * Complex.I_sq
      _ = _ := by push_cast; field_simp [hdC]
  rw [hw_mul] at h1
  exact mul_right_cancel₀ hdC h1

private lemma norm_exp_sub_real_le {α θ γ : ℝ} (hθ : 0 ≤ θ) :
    ‖Complex.exp ((α : ℂ) - Complex.I * θ) - (γ : ℂ)‖ ≤
      |Real.exp α - γ| + Real.exp α * θ := by
  set u : ℂ := Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)
  have hsplit : Complex.exp ((α : ℂ) - Complex.I * θ) - (γ : ℂ) =
      ((Real.exp α - γ : ℝ) : ℂ) + (Real.exp α : ℂ) * (u - 1) := by
    dsimp only [u]
    rw [sub_eq_add_neg (α : ℂ), Complex.exp_add, ← Complex.ofReal_exp,
      show -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    push_cast; ring
  have hunit : ‖u - 1‖ ≤ θ := by
    rw [← Real.sqrt_sq hθ, Complex.norm_eq_sqrt_sq_add_sq]
    refine Real.sqrt_le_sqrt ?_
    have hru : (u - 1).re = Real.cos θ - 1 := by
      dsimp only [u]; rw [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    have hiu : (u - 1).im = -Real.sin θ := by
      dsimp only [u]; rw [Complex.sub_im, Complex.one_im, sub_zero, Complex.exp_ofReal_mul_I_im,
        Real.sin_neg]
    rw [hru, hiu]
    nlinarith [Real.sin_sq_add_cos_sq θ, one_sub_half_sq_le_cos θ]
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_of_nonneg (Real.exp_pos α).le]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hunit (Real.exp_pos α).le) _

private lemma re_exp_neg_I_mul_G (α θ γ φ : ℝ) :
    (Complex.exp (-Complex.I * (φ : ℂ)) * (Complex.exp ((α : ℂ) - Complex.I * θ) - (γ : ℂ))).re =
      (Real.exp α * Real.cos θ - γ) * Real.cos φ - Real.exp α * Real.sin θ * Real.sin φ := by
  have h1 : Complex.exp (-Complex.I * (φ : ℂ)) =
      (Real.cos φ : ℂ) - (Real.sin φ : ℂ) * Complex.I := by
    rw [show -Complex.I * (φ : ℂ) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, sub_eq_add_neg]
  have h2 : Complex.exp ((α : ℂ) - Complex.I * θ) - (γ : ℂ) =
      ((Real.exp α * Real.cos θ - γ : ℝ) : ℂ) -
        ((Real.exp α * Real.sin θ : ℝ) : ℂ) * Complex.I := by
    have he : Complex.exp (-(Complex.I * (θ : ℂ))) =
        (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
      rw [show -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I]
      simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, sub_eq_add_neg]
    rw [sub_eq_add_neg (α : ℂ), Complex.exp_add, ← Complex.ofReal_exp, he]
    push_cast; ring
  rw [h1, h2, Complex.mul_re]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.sub_im, Complex.mul_im, mul_zero, mul_one, sub_zero, add_zero, zero_sub]
  ring

private lemma int_split6 {f : ℝ → ℝ} (hf : Continuous f) (x0 x1 x2 x3 x4 x5 x6 : ℝ) :
    ∫ t in x0..x6, f t =
      (∫ t in x0..x1, f t) + (∫ t in x1..x2, f t) + (∫ t in x2..x3, f t) +
      (∫ t in x3..x4, f t) + (∫ t in x4..x5, f t) + (∫ t in x5..x6, f t) := by
  have hi : ∀ u v, IntervalIntegrable f volume u v := fun u v => hf.intervalIntegrable u v
  symm
  rw [intervalIntegral.integral_add_adjacent_intervals (hi x0 x1) (hi x1 x2),
    intervalIntegral.integral_add_adjacent_intervals (hi x0 x2) (hi x2 x3),
    intervalIntegral.integral_add_adjacent_intervals (hi x0 x3) (hi x3 x4),
    intervalIntegral.integral_add_adjacent_intervals (hi x0 x4) (hi x4 x5),
    intervalIntegral.integral_add_adjacent_intervals (hi x0 x5) (hi x5 x6)]

private lemma int_le_const {f : ℝ → ℝ} (hf : Continuous f) {u v C : ℝ} (huv : u ≤ v)
    (hC : ∀ t ∈ Set.Icc u v, f t ≤ C) :
    ∫ t in u..v, f t ≤ (v - u) * C := by
  calc ∫ t in u..v, f t
      ≤ ∫ _ in u..v, C := intervalIntegral.integral_mono_on huv (hf.intervalIntegrable _ _)
          intervalIntegrable_const hC
    _ = (v - u) * C := by simp

/-! ### Section 6C: Upper ratio bound for `q(n)` (`n ≥ 640`, separator `c = 27 / 25`) -/

private lemma exp_neg_inv8_bound (y B : ℝ) (hy : 0 ≤ y)
    (hB : ((1 + y / 8 + (y / 8) ^ 2 / 2 + (y / 8) ^ 3 / 6) ^ 8)⁻¹ ≤ B) :
    Real.exp (-y) ≤ B := (exp_neg_le_inv8 hy).trans hB

/-- Modular decomposition for `genQ (exp (-w))` with `n * a ^ 2 = π ^ 2 / 12`. -/
private lemma genQ_modular_eq {a : ℝ} (ha_pos : 0 < a) {n : ℕ}
    (hna2 : (n : ℝ) * a ^ 2 = Real.pi ^ 2 / 12) (θ : ℝ) :
    let w : ℂ := (a : ℂ) - Complex.I * θ
    (Real.sqrt 2 : ℂ) * (Real.exp (-2 * (n : ℝ) * a) : ℂ) *
      genQ (Complex.exp (-w)) * Complex.exp ((n : ℂ) * w) =
    ((Real.exp (-(n : ℝ) * a * θ ^ 2 / (a ^ 2 + θ ^ 2) + a / 24) : ℂ) *
      Complex.exp (-Complex.I * (((n : ℝ) * θ ^ 3 / (a ^ 2 + θ ^ 2) + θ / 24 : ℝ) : ℂ))) *
    (genE (Complex.exp (-2 * (Real.pi : ℂ) ^ 2 / w)) /
      genE (Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / w))) := by
  intro w
  have hw : 0 < w.re := by simp [w, ha_pos]
  have hw2 : 0 < (2 * w).re := by simp [w, ha_pos]
  have hw0 : w ≠ 0 := fun h => by rw [h] at hw; simp at hw
  have hz : ‖Complex.exp (-w)‖ < 1 := by simp [w, Complex.norm_exp, ha_pos]
  rw [genQ_eq_div hz, show (Complex.exp (-w)) ^ 2 = Complex.exp (-(2 * w)) by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring,
    genE_exp_neg_transform hw2, genE_exp_neg_transform hw]
  have hpref : (Real.sqrt 2 : ℂ) * (((2 * Real.pi : ℂ) / (2 * w)) ^ (1 / 2 : ℂ) /
      ((2 * Real.pi : ℂ) / w) ^ (1 / 2 : ℂ)) = 1 := by
    have hpw : 0 < ((2 * Real.pi : ℂ) / w).re := by
      rw [div_eq_mul_inv, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.inv_re]
      exact mul_pos (by positivity) (div_pos hw (Complex.normSq_pos.mpr hw0))
    have hp0 : ((2 * Real.pi : ℂ) / w) ^ (1 / 2 : ℂ) ≠ 0 := fun h => by
      rw [cpow_def_of_ne_zero (fun h0 => by rw [h0] at hpw; simp at hpw)] at h
      exact Complex.exp_ne_zero _ h
    rw [show (2 * Real.pi : ℂ) / (2 * w) = ((1 / 2 : ℝ) : ℂ) * ((2 * Real.pi : ℂ) / w) by
      push_cast; ring, cpow_half_mul_pos (by norm_num) hpw, mul_div_cancel_right₀ _ hp0,
      ← Complex.ofReal_mul, ← Real.sqrt_mul (by norm_num)]; norm_num
  have hq2 : -4 * (Real.pi : ℂ) ^ 2 / (2 * w) = -2 * (Real.pi : ℂ) ^ 2 / w := by field_simp; ring
  have hexp : (Real.exp (-2 * (n : ℝ) * a) : ℂ) *
      (Complex.exp (2 * w / 24 - (Real.pi : ℂ) ^ 2 / (6 * (2 * w))) /
        Complex.exp (w / 24 - (Real.pi : ℂ) ^ 2 / (6 * w))) *
      Complex.exp ((n : ℂ) * w) =
      (Real.exp (-(n : ℝ) * a * θ ^ 2 / (a ^ 2 + θ ^ 2) + a / 24) : ℂ) *
        Complex.exp (-Complex.I * (((n : ℝ) * θ ^ 3 / (a ^ 2 + θ ^ 2) + θ / 24 : ℝ) : ℂ)) := by
    rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_sub, ← Complex.exp_add,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hna2C : (Real.pi : ℂ) ^ 2 / 12 = (n : ℂ) * (a : ℂ) ^ 2 := by exact_mod_cast hna2.symm
    have hcomb : -2 * (n : ℂ) * (a : ℂ) +
        (2 * w / 24 - (Real.pi : ℂ) ^ 2 / (6 * (2 * w)) -
          (w / 24 - (Real.pi : ℂ) ^ 2 / (6 * w))) + (n : ℂ) * w =
        w / 24 + ((n : ℂ) * (a : ℂ) ^ 2 / w + (n : ℂ) * w - 2 * (n : ℂ) * (a : ℂ)) := by
      rw [show (Real.pi : ℂ) ^ 2 / (6 * (2 * w)) = ((Real.pi : ℂ) ^ 2 / 12) / w by ring,
        show (Real.pi : ℂ) ^ 2 / (6 * w) = 2 * ((Real.pi : ℂ) ^ 2 / 12) / w by ring, hna2C]; ring
    have hsad := saddle_exponent_eq ha_pos n (θ := θ); dsimp only at hsad
    push_cast; rw [hcomb, hsad]; dsimp only [w]; push_cast; ring
  rw [hq2]
  calc _ = ((Real.sqrt 2 : ℂ) * (((2 * Real.pi : ℂ) / (2 * w)) ^ (1 / 2 : ℂ) /
          ((2 * Real.pi : ℂ) / w) ^ (1 / 2 : ℂ))) *
        ((Real.exp (-2 * (n : ℝ) * a) : ℂ) *
          (Complex.exp (2 * w / 24 - (Real.pi : ℂ) ^ 2 / (6 * (2 * w))) /
            Complex.exp (w / 24 - (Real.pi : ℂ) ^ 2 / (6 * w))) *
          Complex.exp ((n : ℂ) * w)) *
        (genE (Complex.exp (-2 * (Real.pi : ℂ) ^ 2 / w)) /
          genE (Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / w))) := by
        simp only [div_eq_mul_inv, mul_inv]; ring
    _ = _ := by rw [hpref, one_mul, hexp]

private lemma exp_tail_q_bounds {a : ℝ} (ha_pos : 0 < a) (ha_le : a ≤ 36 / 1000) :
    Real.exp (-(116 / 100 : ℝ) / a) ≤ 1 / 100 ∧
    Real.exp (-(116 / 100 : ℝ) / a) ≤ (1 / 1000000) * Real.sqrt a ∧
    Real.exp (-(27 / 50 : ℝ) / a) ≤ (38 / 10000) * (a ^ 2 * Real.sqrt a) ∧
    Real.exp (-(32 / 100 : ℝ) / a) ≤ (91 / 100000) * Real.sqrt a ∧
    Real.exp (-((79 / 100 : ℝ) * (19 / 10) ^ 2)) ≤ 6 / 100 ∧
    Real.exp (-((3 / 5 : ℝ) * (24 / 10) ^ 2)) ≤ 32 / 1000 := by
  have hs0 : (189 / 1000 : ℝ) ≤ Real.sqrt (36 / 1000) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 189 / 1000)]; exact Real.sqrt_le_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_,
    (exp_neg_le_inv8 (by norm_num)).trans (by norm_num),
    (exp_neg_le_inv8 (by norm_num)).trans (by norm_num)⟩
  · have h30 : (30 : ℝ) ≤ (116 / 100 : ℝ) / a := by rw [le_div_iff₀ ha_pos]; linarith
    exact (Real.exp_le_exp.mpr (show -(116 / 100 : ℝ) / a ≤ -(30 : ℝ) by
      rw [neg_div]; linarith)).trans
      ((exp_neg_le_inv8 (y := 30) (by norm_num)).trans (by norm_num))
  · have hm := exp_neg_div_le_sqrt_pow 1 (m := 116 / 100) (u0 := 36 /
    1000) ha_pos ha_le (by norm_num)
    simp only [pow_one] at hm
    have hc : Real.exp (-(116 / 100 : ℝ) / (36 / 1000)) / Real.sqrt (36 / 1000) ≤ 1 / 1000000 := by
      rw [div_le_iff₀ (by positivity)]
      have he := exp_neg_le_inv8 (y := (116 / 100 : ℝ) / (36 / 1000)) (by norm_num)
      rw [← neg_div] at he
      exact he.trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_left hs0 (by norm_num)))
    exact hm.trans (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg a))
  · have hm := exp_neg_div_le_sqrt_pow 5 (m := 27 / 50) (u0 := 36 / 1000) ha_pos ha_le (by norm_num)
    have hs5 : Real.sqrt a ^ 5 = a ^ 2 * Real.sqrt a := by
      rw [show 5 = 2 * 2 + 1 from rfl, pow_add, pow_mul, Real.sq_sqrt ha_pos.le, pow_one]
    have hs05 : (36 / 1000 : ℝ) ^ 2 * (189 / 1000) ≤ Real.sqrt (36 / 1000) ^ 5 := by
      rw [show 5 = 2 * 2 + 1 from rfl, pow_add, pow_mul, Real.sq_sqrt (by norm_num), pow_one]
      exact mul_le_mul_of_nonneg_left hs0 (by norm_num)
    have hc : Real.exp (-(27 / 50 : ℝ) / (36 / 1000)) / Real.sqrt (36 / 1000) ^ 5 ≤ 38 / 10000 := by
      rw [div_le_iff₀ (by positivity)]
      have he := exp_neg_le_inv8 (y := (27 / 50 : ℝ) / (36 / 1000)) (by norm_num)
      rw [← neg_div] at he
      exact he.trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_left hs05 (by norm_num)))
    rw [← hs5]; exact hm.trans (mul_le_mul_of_nonneg_right hc (by positivity))
  · have hm := exp_neg_div_le_sqrt_pow 1 (m := 32 / 100) (u0 := 36 /
    1000) ha_pos ha_le (by norm_num)
    simp only [pow_one] at hm
    have hc : Real.exp (-(32 / 100 : ℝ) / (36 / 1000)) / Real.sqrt (36 / 1000) ≤ 91 / 100000 := by
      rw [div_le_iff₀ (by positivity)]
      have he := exp_neg_le_inv8 (y := (32 / 100 : ℝ) / (36 / 1000)) (by norm_num)
      rw [← neg_div] at he
      exact he.trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_left hs0 (by norm_num)))
    exact hm.trans (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg a))

private lemma exp_tail_p_bounds {b : ℝ} (hb_pos : 0 < b) (hb_le : b ≤ 51 / 1000) :
    Real.exp (-(232 / 100 : ℝ) / b) ≤ 1 / 100 ∧
    Real.exp (-(232 / 100 : ℝ) / b) ≤ (1 / 1000000) * Real.sqrt b ∧
    Real.exp (-(9 / 10 : ℝ) / b) ≤ (19 / 100000) * (b ^ 2 * Real.sqrt b) ∧
    Real.exp (-(54 / 100 : ℝ) / b) ≤ (163 / 1000000) * Real.sqrt b ∧
    Real.exp (-((83 / 100 : ℝ) * (19 / 10) ^ 2)) ≤ 51 / 1000 ∧
    Real.exp (-((67 / 100 : ℝ) * (5 / 2) ^ 2)) ≤ 16 / 1000 := by
  have hs0 : (225 / 1000 : ℝ) ≤ Real.sqrt (51 / 1000) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 225 / 1000)]; exact Real.sqrt_le_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_,
    (exp_neg_le_inv8 (by norm_num)).trans (by norm_num),
    (exp_neg_le_inv8 (by norm_num)).trans (by norm_num)⟩
  · have h40 : (40 : ℝ) ≤ (232 / 100 : ℝ) / b := by rw [le_div_iff₀ hb_pos]; linarith
    exact (Real.exp_le_exp.mpr (show -(232 / 100 : ℝ) / b ≤ -(40 : ℝ) by
      rw [neg_div]; linarith)).trans
      ((exp_neg_le_inv8 (y := 40) (by norm_num)).trans (by norm_num))
  · have hm := exp_neg_div_le_sqrt_pow 1 (m := 232 / 100) (u0 := 51 /
    1000) hb_pos hb_le (by norm_num)
    simp only [pow_one] at hm
    have hc : Real.exp (-(232 / 100 : ℝ) / (51 / 1000)) / Real.sqrt (51 / 1000) ≤ 1 / 1000000 := by
      rw [div_le_iff₀ (by positivity)]
      have he := exp_neg_le_inv8 (y := (232 / 100 : ℝ) / (51 / 1000)) (by norm_num)
      rw [← neg_div] at he
      exact he.trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_left hs0 (by norm_num)))
    exact hm.trans (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg b))
  · have hm := exp_neg_div_le_sqrt_pow 5 (m := 9 / 10) (u0 := 51 / 1000) hb_pos hb_le (by norm_num)
    have hs5 : Real.sqrt b ^ 5 = b ^ 2 * Real.sqrt b := by
      rw [show 5 = 2 * 2 + 1 from rfl, pow_add, pow_mul, Real.sq_sqrt hb_pos.le, pow_one]
    have hs05 : (51 / 1000 : ℝ) ^ 2 * (225 / 1000) ≤ Real.sqrt (51 / 1000) ^ 5 := by
      rw [show 5 = 2 * 2 + 1 from rfl, pow_add, pow_mul, Real.sq_sqrt (by norm_num), pow_one]
      exact mul_le_mul_of_nonneg_left hs0 (by norm_num)
    have hc : Real.exp (-(9 / 10 : ℝ) / (51 / 1000)) / Real.sqrt (51 / 1000) ^ 5 ≤ 19 / 100000 := by
      rw [div_le_iff₀ (by positivity)]
      have he := exp_neg_le_inv8 (y := (9 / 10 : ℝ) / (51 / 1000)) (by norm_num)
      rw [← neg_div] at he
      exact he.trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_left hs05 (by norm_num)))
    rw [← hs5]; exact hm.trans (mul_le_mul_of_nonneg_right hc (by positivity))
  · have hm := exp_neg_div_le_sqrt_pow 1 (m := 54 / 100) (u0 := 51 /
    1000) hb_pos hb_le (by norm_num)
    simp only [pow_one] at hm
    have hc : Real.exp (-(54 / 100 : ℝ) / (51 / 1000)) / Real.sqrt (51 / 1000) ≤ 163 / 1000000 := by
      rw [div_le_iff₀ (by positivity)]
      have he := exp_neg_le_inv8 (y := (54 / 100 : ℝ) / (51 / 1000)) (by norm_num)
      rw [← neg_div] at he
      exact he.trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_left hs0 (by norm_num)))
    exact hm.trans (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg b))

private lemma qNat_major_12 {n : ℕ} {sn cq a σ Sq γ : ℝ} {A φ : ℝ → ℝ} {F0 G : ℝ → ℂ} {f0 : ℝ → ℝ}
    (hn_pos : (0 : ℝ) < (n : ℝ)) (_hn_real : (640 : ℝ) ≤ (n : ℝ)) (hsn_pos : 0 < sn)
    (_hcq : (9068 / 10000 : ℝ) < cq ∧ cq < 9070 / 10000)
    (_hcq2_lo : (8224 / 10000 : ℝ) < cq ^ 2) (_ha_eq : a = cq / sn)
    (ha_pos : 0 < a) (ha_le : a ≤ 36 / 1000) (_hna2_cq : (n : ℝ) * a ^ 2 = cq ^ 2)
    (hsna_ge : (478 / 100 : ℝ) ≤ Real.sqrt ((n : ℝ) * a)) (_hsa_le : Real.sqrt a ≤ 19 / 100)
    (hσ_pos : 0 < σ) (hσ_sq : σ ^ 2 = a / (n : ℝ)) (hσ_le : σ ≤ 21 / 100 * a)
    (hSq_pos : 0 < Sq) (hσ_div_sn : σ / sn = Sq)
    (_ha52_le : a ^ 2 * Real.sqrt a ≤ (1000 / 1215 : ℝ) * Sq)
    (hA_def : ∀ θ, A θ = Real.exp (-(n : ℝ) * a * θ ^ 2 / (a ^ 2 + θ ^ 2) + a / 24))
    (hφ_def : ∀ θ, φ θ = (n : ℝ) * θ ^ 3 / (a ^ 2 + θ ^ 2) + θ / 24)
    (_hF0_def : ∀ θ, F0 θ = (A θ : ℂ) * Complex.exp (-Complex.I * (φ θ : ℂ)))
    (_hf0_def : ∀ θ, f0 θ = (F0 θ * G θ).re)
    (hf0_cont : Continuous f0)
    (hf0_eq : ∀ θ, f0 θ = A θ * ((Real.exp a * Real.cos θ - γ) * Real.cos (φ θ) -
      Real.exp a * Real.sin θ * Real.sin (φ θ)))
    (_hea_num : Real.exp a ≤ 104 / 100)
    (_hA_le : ∀ θ, A θ ≤ (1002 / 1000) * Real.exp (-(n : ℝ) * a * θ ^ 2 / (a ^ 2 + θ ^ 2)))
    (hgap_lo : 14 / (100 * sn) ≤ γ - Real.exp a)
    (_hgap_hi : γ - Real.exp a ≤ 174 / (1000 * sn))
    (_hG_le : ∀ θ, 0 ≤ θ → ‖G θ‖ ≤ 18 / (100 * sn) + (104 / 100) * θ)
    (_hG_4a : ∀ θ ∈ Set.Icc (0 : ℝ) (4 * a), ‖G θ‖ ≤ 6 * a)
    (_heq_z3 : Real.exp (-((79 / 100 : ℝ) * (19 / 10) ^ 2)) ≤ 6 / 100)
    (_heq_z4 : Real.exp (-((3 / 5 : ℝ) * (24 / 10) ^ 2)) ≤ 32 / 1000)
    (_heq_z5 : Real.exp (-(32 / 100 : ℝ) / a) ≤ (91 / 100000) * Real.sqrt a) :
    (∫ θ in (0 : ℝ)..σ, f0 θ) + (∫ θ in σ..((19 / 10) * σ), f0 θ) ≤
      -(100 / 1000) * Sq := by
  -- Phase helper on `[0, 2.4*σ]`: `0 ≤ φ θ ≤ c^3 / 4.78 + θ / 24` when `0 ≤ θ ≤ c * σ`.
  have hφ_bd : ∀ {θ c : ℝ}, 0 ≤ θ → θ ≤ c * σ → 0 ≤ c →
      0 ≤ φ θ ∧ φ θ ≤ c ^ 3 / (478 / 100) + θ / 24 := fun {θ c} hθ0 hθc hc0 => by
    refine ⟨by rw [hφ_def]; positivity, ?_⟩
    have h1 : (n : ℝ) * θ ^ 3 / (a ^ 2 + θ ^ 2) ≤ (n : ℝ) * (c * σ) ^ 3 / a ^ 2 := by
      calc (n : ℝ) * θ ^ 3 / (a ^ 2 + θ ^ 2)
          ≤ (n : ℝ) * θ ^ 3 / a ^ 2 := by
            rcases eq_or_lt_of_le hθ0 with rfl | hp
            · simp
            · exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos ha_pos)
                (by linarith [sq_nonneg θ])
        _ ≤ (n : ℝ) * (c * σ) ^ 3 / a ^ 2 :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hθ0 hθc 3) hn_pos.le) (sq_nonneg a)
    have hid : (n : ℝ) * (c * σ) ^ 3 / a ^ 2 = c ^ 3 / Real.sqrt ((n : ℝ) * a) := by
      rw [mul_pow, show σ ^ 3 = σ ^ 2 * σ by ring, hσ_sq]
      have hna_pos : 0 < (n : ℝ) * a := by positivity
      have hσ_eq : σ = a / Real.sqrt ((n : ℝ) * a) := by
        rw [eq_div_iff (by positivity)]
        calc σ * Real.sqrt ((n : ℝ) * a)
            = Real.sqrt (σ ^ 2 * ((n : ℝ) * a)) := by
              rw [Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ_pos.le]
          _ = a := by
              rw [hσ_sq, show a / (n : ℝ) * ((n : ℝ) * a) = a ^ 2 by field_simp,
                Real.sqrt_sq ha_pos.le]
      rw [hσ_eq]; field_simp
    have h2 : c ^ 3 / Real.sqrt ((n : ℝ) * a) ≤ c ^ 3 / (478 / 100) := by
      rcases eq_or_lt_of_le hc0 with rfl | hcp
      · simp
      · exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hsna_ge
    rw [hφ_def]; linarith only [h1, hid, h2]
  -- Zone 1 `[0, σ]`: `≤ -(100 / 1000) * Sq`.
  have hZ1 : ∫ θ in (0 : ℝ)..σ, f0 θ ≤ -(100 / 1000) * Sq := by
    have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) σ,
        f0 θ ≤ -((97 / 100) * (14 / (100 * sn))) * Real.exp (-(θ ^ 2 / σ ^ 2)) := fun θ hθ => by
      rw [hf0_eq θ]
      obtain ⟨hφ0, hφ1⟩ := hφ_bd hθ.1 (by simpa using hθ.2) zero_le_one
      have hφ_ub : φ θ ≤ 22 / 100 := by linarith [hθ.2, hσ_le, ha_le]
      have hcosφ : 97 / 100 ≤ Real.cos (φ θ) := by
        have := one_sub_half_sq_le_cos (φ θ)
        nlinarith [sq_le_sq' (show -(22 / 100 : ℝ) ≤ φ θ by linarith) hφ_ub]
      have hsinφ : 0 ≤ Real.sin (φ θ) :=
          Real.sin_nonneg_of_nonneg_of_le_pi hφ0 (by linarith [pi_bounds.1])
      have hsinθ : 0 ≤ Real.sin θ :=
        Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, hσ_le, ha_le, pi_bounds.1])
      have hneg_c : Real.exp a * Real.cos θ - γ ≤ -(14 / (100 * sn)) := by
        have : Real.exp a * Real.cos θ ≤ Real.exp a :=
          mul_le_of_le_one_right (Real.exp_pos a).le (Real.cos_le_one θ)
        linarith
      have hbr : (Real.exp a * Real.cos θ - γ) * Real.cos (φ θ) -
          Real.exp a * Real.sin θ * Real.sin (φ θ) ≤ -((97 / 100) * (14 / (100 * sn))) := by
        have hs_nn : 0 ≤ Real.exp a * Real.sin θ * Real.sin (φ θ) := by positivity
        have h1 : (Real.exp a * Real.cos θ - γ) * Real.cos (φ θ) ≤
            -(14 / (100 * sn)) * Real.cos (φ θ) :=
          mul_le_mul_of_nonneg_right hneg_c (by linarith)
        have h2 : -(14 / (100 * sn)) * Real.cos (φ θ) ≤ -(14 / (100 * sn)) * (97 / 100) := by
          have : 0 ≤ 14 / (100 * sn) := by positivity
          nlinarith
        linarith
      have hA_ge : Real.exp (-(θ ^ 2 / σ ^ 2)) ≤ A θ := by
        rw [hA_def]; refine Real.exp_le_exp.mpr ?_
        have h1 : (n : ℝ) * a * θ ^ 2 / (a ^ 2 + θ ^ 2) ≤ (n : ℝ) * a * θ ^ 2 / a ^ 2 := by
          rcases eq_or_lt_of_le hθ.1 with rfl | hp
          · simp
          · exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos ha_pos)
              (by linarith [sq_nonneg θ])
        have h2 : (n : ℝ) * a * θ ^ 2 / a ^ 2 = θ ^ 2 / σ ^ 2 := by rw [hσ_sq]; field_simp
        rw [neg_mul, neg_mul, neg_div]; linarith
      calc A θ * ((Real.exp a * Real.cos θ - γ) * Real.cos (φ θ) -
              Real.exp a * Real.sin θ * Real.sin (φ θ))
          ≤ A θ * (-((97 / 100) * (14 / (100 * sn)))) :=
            mul_le_mul_of_nonneg_left hbr (by rw [hA_def θ]; positivity)
        _ ≤ -((97 / 100) * (14 / (100 * sn))) * Real.exp (-(θ ^ 2 / σ ^ 2)) := by
            have hm := mul_le_mul_of_nonneg_left hA_ge
              (show 0 ≤ (97 / 100) * (14 / (100 * sn)) by positivity)
            linarith
    have hcg : Continuous (fun θ : ℝ =>
        -((97 / 100) * (14 / (100 * sn))) * Real.exp (-(θ ^ 2 / σ ^ 2))) :=
      continuous_const.mul (Real.continuous_exp.comp (((continuous_pow 2).div_const _).neg))
    have hint : ∫ θ in (0 : ℝ)..σ, f0 θ ≤ ∫ θ in (0 : ℝ)..σ,
        -((97 / 100) * (14 / (100 * sn))) * Real.exp (-(θ ^ 2 / σ ^ 2)) :=
      intervalIntegral.integral_mono_on hσ_pos.le (hf0_cont.intervalIntegrable _ _)
        (hcg.intervalIntegrable _ _) hpt
    rw [intervalIntegral.integral_const_mul] at hint
    have hg := int_exp_neg_sq_ge σ 1 hσ_pos zero_le_one
    rw [one_mul] at hg
    have hmul : -((97 / 100) * (14 / (100 * sn))) *
        ∫ t in (0 : ℝ)..σ, Real.exp (-(t ^ 2 / σ ^ 2)) ≤
        -((97 / 100) * (14 / (100 * sn))) * (σ * (26 / 35)) := by
      have hg' : σ * (26 / 35) ≤ ∫ t in (0 : ℝ)..σ, Real.exp (-(t ^ 2 / σ ^ 2)) := by
        have := mul_le_mul_of_nonneg_left
          (show (26 / 35 : ℝ) ≤ 1 - 1 / 3 + 1 / 10 - 1 / 42 by norm_num) hσ_pos.le
        linarith
      have hm := mul_le_mul_of_nonneg_left hg'
        (show 0 ≤ (97 / 100) * (14 / (100 * sn)) by positivity)
      linarith
    have hid : -((97 / 100) * (14 / (100 * sn))) * (σ * (26 / 35)) =
        -(97 / 100 * (14 / 100) * (26 / 35)) * Sq := by
      rw [← hσ_div_sn]; ring
    linarith
  -- Zone 2 `[σ, 1.9*σ]`: `≤ 0`.
  have hZ2 : ∫ θ in σ..((19 / 10) * σ), f0 θ ≤ 0 := by
    refine (int_le_const hf0_cont (by linarith) (C := 0) fun θ hθ => ?_).trans (by simp)
    rw [hf0_eq θ]
    obtain ⟨hφ0, hφ1⟩ := hφ_bd (by linarith [hθ.1]) hθ.2 (by norm_num)
    have hφ_lt : φ θ ≤ Real.pi / 2 := by linarith [hθ.2, hσ_le, ha_le, pi_bounds.1]
    have hcosφ : 0 ≤ Real.cos (φ θ) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [pi_bounds.1], hφ_lt⟩
    have hsinφ : 0 ≤ Real.sin (φ θ) :=
        Real.sin_nonneg_of_nonneg_of_le_pi hφ0 (by linarith [pi_bounds.1])
    have hsinθ : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1])
        (by linarith [hθ.2, hσ_le, ha_le, pi_bounds.1])
    have hneg_c : Real.exp a * Real.cos θ - γ ≤ 0 := by
      have : Real.exp a * Real.cos θ ≤ Real.exp a :=
        mul_le_of_le_one_right (Real.exp_pos a).le (Real.cos_le_one θ)
      linarith [show (0 : ℝ) < 14 / (100 * sn) by positivity]
    refine mul_nonpos_of_nonneg_of_nonpos (by rw [hA_def θ]; positivity) ?_
    have h1 : (Real.exp a * Real.cos θ - γ) * Real.cos (φ θ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg_c hcosφ
    have h2 : 0 ≤ Real.exp a * Real.sin θ * Real.sin (φ θ) := by positivity
    linarith
  have hc_num := mul_le_mul_of_nonneg_right
    (show (100 / 1000 : ℝ) ≤ 97 / 100 * (14 / 100) * (26 / 35) by norm_num) hSq_pos.le
  linarith

private lemma qNat_major_345 {n : ℕ} {sn cq a σ Sq γ : ℝ} {A φ : ℝ → ℝ} {F0 G : ℝ → ℂ} {f0 : ℝ → ℝ}
    (hn_pos : (0 : ℝ) < (n : ℝ)) (hn_real : (640 : ℝ) ≤ (n : ℝ)) (hsn_pos : 0 < sn)
    (hcq : (9068 / 10000 : ℝ) < cq ∧ cq < 9070 / 10000)
    (hcq2_lo : (8224 / 10000 : ℝ) < cq ^ 2) (ha_eq : a = cq / sn)
    (ha_pos : 0 < a) (ha_le : a ≤ 36 / 1000) (hna2_cq : (n : ℝ) * a ^ 2 = cq ^ 2)
    (hsna_ge : (478 / 100 : ℝ) ≤ Real.sqrt ((n : ℝ) * a)) (hsa_le : Real.sqrt a ≤ 19 / 100)
    (hσ_pos : 0 < σ) (hσ_sq : σ ^ 2 = a / (n : ℝ)) (hσ_le : σ ≤ 21 / 100 * a)
    (hSq_pos : 0 < Sq) (hSq_eq : Real.sqrt a / (n : ℝ) = Sq) (hσ_div_sn : σ / sn = Sq)
    (ha52_le : a ^ 2 * Real.sqrt a ≤ (1000 / 1215 : ℝ) * Sq)
    (hA_def : ∀ θ, A θ = Real.exp (-(n : ℝ) * a * θ ^ 2 / (a ^ 2 + θ ^ 2) + a / 24))
    (hφ_def : ∀ θ, φ θ = (n : ℝ) * θ ^ 3 / (a ^ 2 + θ ^ 2) + θ / 24)
    (hF0_def : ∀ θ, F0 θ = (A θ : ℂ) * Complex.exp (-Complex.I * (φ θ : ℂ)))
    (hf0_def : ∀ θ, f0 θ = (F0 θ * G θ).re)
    (hf0_cont : Continuous f0)
    (hf0_eq : ∀ θ, f0 θ = A θ * ((Real.exp a * Real.cos θ - γ) * Real.cos (φ θ) -
      Real.exp a * Real.sin θ * Real.sin (φ θ)))
    (hea_num : Real.exp a ≤ 104 / 100)
    (hA_le : ∀ θ, A θ ≤ (1002 / 1000) * Real.exp (-(n : ℝ) * a * θ ^ 2 / (a ^ 2 + θ ^ 2)))
    (hgap_lo : 14 / (100 * sn) ≤ γ - Real.exp a)
    (hgap_hi : γ - Real.exp a ≤ 174 / (1000 * sn))
    (hG_le : ∀ θ, 0 ≤ θ → ‖G θ‖ ≤ 18 / (100 * sn) + (104 / 100) * θ)
    (hG_4a : ∀ θ ∈ Set.Icc (0 : ℝ) (4 * a), ‖G θ‖ ≤ 6 * a)
    (heq_z3 : Real.exp (-((79 / 100 : ℝ) * (19 / 10) ^ 2)) ≤ 6 / 100)
    (heq_z4 : Real.exp (-((3 / 5 : ℝ) * (24 / 10) ^ 2)) ≤ 32 / 1000)
    (heq_z5 : Real.exp (-(32 / 100 : ℝ) / a) ≤ (91 / 100000) * Real.sqrt a) :
    (∫ θ in ((19 / 10) * σ)..((24 / 10) * σ), f0 θ) +
      (∫ θ in ((24 / 10) * σ)..((8 / 10) * a), f0 θ) +
      (∫ θ in ((8 / 10) * a)..(4 * a), f0 θ) ≤ (29 / 1000) * Sq := by
  have hφ_bd : ∀ {θ c : ℝ}, 0 ≤ θ → θ ≤ c * σ → 0 ≤ c →
      0 ≤ φ θ ∧ φ θ ≤ c ^ 3 / (478 / 100) + θ / 24 := fun {θ c} hθ0 hθc hc0 => by
    refine ⟨by rw [hφ_def]; positivity, ?_⟩
    have h1 : (n : ℝ) * θ ^ 3 / (a ^ 2 + θ ^ 2) ≤ (n : ℝ) * (c * σ) ^ 3 / a ^ 2 := by
      calc (n : ℝ) * θ ^ 3 / (a ^ 2 + θ ^ 2)
          ≤ (n : ℝ) * θ ^ 3 / a ^ 2 := by
            rcases eq_or_lt_of_le hθ0 with rfl | hp
            · simp
            · exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos ha_pos)
                (by linarith [sq_nonneg θ])
        _ ≤ _ := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hθ0 hθc 3) hn_pos.le) (sq_nonneg a)
    have hσ_eq : σ = a / Real.sqrt ((n : ℝ) * a) := by
      rw [eq_div_iff (by positivity)]
      calc σ * Real.sqrt ((n : ℝ) * a)
          = Real.sqrt (σ ^ 2 * ((n : ℝ) * a)) := by
            rw [Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ_pos.le]
        _ = a := by
            rw [hσ_sq, show a / (n : ℝ) * ((n : ℝ) * a) = a ^ 2 by field_simp,
              Real.sqrt_sq ha_pos.le]
    have hid : (n : ℝ) * (c * σ) ^ 3 / a ^ 2 = c ^ 3 / Real.sqrt ((n : ℝ) * a) := by
      rw [mul_pow, show σ ^ 3 = σ ^ 2 * σ by ring, hσ_sq, hσ_eq]; field_simp
    have h2 : c ^ 3 / Real.sqrt ((n : ℝ) * a) ≤ c ^ 3 / (478 / 100) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hsna_ge
    rw [hφ_def]; linarith only [h1, hid, h2]
  -- Zone 3 `[1.9*σ, 2.4*σ]`: `≤ (6 / 1000) * Sq`.
  have hZ3 : ∫ θ in ((19 / 10) * σ)..((24 / 10) * σ), f0 θ ≤ (6 / 1000) * Sq := by
    refine (int_le_const hf0_cont (by linarith)
      (C := (1002 / 1000) * (6 / 100) * (18 / (100 * sn))) fun θ hθ => ?_).trans ?_
    · rw [hf0_eq θ]
      have hθ0 : 0 ≤ θ := by linarith [hθ.1]
      obtain ⟨hφ0, hφ1⟩ := hφ_bd hθ0 hθ.2 (by norm_num)
      have hsinφ : 0 ≤ Real.sin (φ θ) :=
        Real.sin_nonneg_of_nonneg_of_le_pi hφ0 (by linarith [hθ.2, hσ_le, ha_le, pi_bounds.1])
      have hsinθ : 0 ≤ Real.sin θ :=
        Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [hθ.2, hσ_le, ha_le, pi_bounds.1])
      have hgap2 : γ - Real.exp a * Real.cos θ ≤ 18 / (100 * sn) := by
        have hc := one_sub_half_sq_le_cos θ
        have h1 : γ - Real.exp a * Real.cos θ ≤ γ - Real.exp a + Real.exp a * (θ ^ 2 / 2) := by
          have := mul_le_mul_of_nonneg_left hc (Real.exp_pos a).le; linarith
        have hθ2 : θ ^ 2 ≤ (24 / 10) ^ 2 * (9070 / 10000 / 640) / sn := by
          have : θ ^ 2 ≤ (24 / 10) ^ 2 * σ ^ 2 := by
            rw [← mul_pow]; exact sq_le_sq' (by linarith) hθ.2
          rw [hσ_sq, show a / (n : ℝ) = (cq / (n : ℝ)) / sn by rw [ha_eq]; ring] at this
          refine this.trans ?_
          rw [mul_div_assoc]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hsn_pos.le) (by norm_num)
          refine (div_le_div_iff₀ hn_pos (by norm_num)).mpr ?_
          have hnr := mul_le_mul_of_nonneg_left hn_real (show (0 : ℝ) ≤ 9070 / 10000 by norm_num)
          linarith [hcq.2]
        have hcomb : 174 / (1000 * sn) + (104 / 100) *
            ((24 / 10) ^ 2 * (9070 / 10000 / 640) / sn / 2) ≤ 18 / (100 * sn) := by
          rw [show 174 / (1000 * sn) + (104 / 100) *
              ((24 / 10) ^ 2 * (9070 / 10000 / 640) / sn / 2) =
            (174 / 1000 + (104 / 100) * ((24 / 10) ^ 2 * (9070 / 10000 / 640)) / 2) / sn by ring,
            div_mul_eq_div_div]
          exact div_le_div_of_nonneg_right (by norm_num) hsn_pos.le
        have hexpθ : Real.exp a * (θ ^ 2 / 2) ≤ (104 / 100) *
            ((24 / 10) ^ 2 * (9070 / 10000 / 640) / sn / 2) :=
          mul_le_mul hea_num (div_le_div_of_nonneg_right hθ2 zero_le_two)
            (by positivity) (by norm_num)
        linarith
      have hbr : (Real.exp a * Real.cos θ - γ) * Real.cos (φ θ) -
          Real.exp a * Real.sin θ * Real.sin (φ θ) ≤ 18 / (100 * sn) := by
        have hs_nn : 0 ≤ Real.exp a * Real.sin θ * Real.sin (φ θ) := by positivity
        have hgp : 0 ≤ γ - Real.exp a * Real.cos θ := by
          have : Real.exp a * Real.cos θ ≤ Real.exp a :=
            mul_le_of_le_one_right (Real.exp_pos a).le (Real.cos_le_one θ)
          linarith [show (0 : ℝ) < 14 / (100 * sn) by positivity]
        have hcm : (γ - Real.exp a * Real.cos θ) * (-Real.cos (φ θ)) ≤
            (γ - Real.exp a * Real.cos θ) * 1 :=
          mul_le_mul_of_nonneg_left (neg_le.mp (Real.neg_one_le_cos (φ θ))) hgp
        linarith
      have hA_ub : A θ ≤ (1002 / 1000) * (6 / 100) := by
        refine (hA_le θ).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
        have hθa : θ ≤ (504 / 1000) * a := by linarith [hθ.2, hσ_le]
        have hd : a ^ 2 + θ ^ 2 ≤ (100 / 79) * a ^ 2 := by
          have hs := sq_le_sq' (show -((504 / 1000) * a) ≤ θ by linarith) hθa
          have hn := mul_le_mul_of_nonneg_right
            (show (1 : ℝ) + (504 / 1000) ^ 2 ≤ 100 / 79 by norm_num) (sq_nonneg a)
          linarith
        have hq : (79 / 100) * (19 / 10) ^ 2 ≤ (n : ℝ) * a * θ ^ 2 / (a ^ 2 + θ ^ 2) := by
          rw [le_div_iff₀ (by positivity)]
          have hθs : (19 / 10) ^ 2 * σ ^ 2 ≤ θ ^ 2 := by
            rw [← mul_pow]; exact sq_le_sq' (by linarith) hθ.1
          have hnaσ : (n : ℝ) * a * σ ^ 2 = a ^ 2 := by rw [hσ_sq]; field_simp
          have hm1 := mul_le_mul_of_nonneg_left hd
            (show (0 : ℝ) ≤ (79 / 100) * (19 / 10) ^ 2 by norm_num)
          have hm2 := mul_le_mul_of_nonneg_left hθs (show 0 ≤ (n : ℝ) * a by positivity)
          rw [show (n : ℝ) * a * ((19 / 10) ^ 2 * σ ^ 2) =
            (19 / 10) ^ 2 * ((n : ℝ) * a * σ ^ 2) by ring, hnaσ] at hm2
          linarith
        exact (Real.exp_le_exp.mpr (show -(n : ℝ) * a * θ ^ 2 / (a ^ 2 + θ ^ 2) ≤
          -((79 / 100) * (19 / 10) ^ 2) by rw [neg_mul, neg_mul, neg_div]; linarith)).trans heq_z3
      calc A θ * ((Real.exp a * Real.cos θ - γ) * Real.cos (φ θ) -
              Real.exp a * Real.sin θ * Real.sin (φ θ))
          ≤ A θ * (18 / (100 * sn)) :=
            mul_le_mul_of_nonneg_left hbr (by rw [hA_def θ]; positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right hA_ub (by positivity)
    · have hid : ((24 / 10) * σ - (19 / 10) * σ) *
          ((1002 / 1000) * (6 / 100) * (18 / (100 * sn))) =
          ((1 / 2) * (1002 / 1000) * (6 / 100) * (18 / 100)) * Sq := by
        rw [← hσ_div_sn]; ring
      rw [hid]; exact mul_le_mul_of_nonneg_right (by norm_num) hSq_pos.le
  -- Zone 4 `[2.4*σ, 0.8*a]`: `≤ (8 / 1000) * Sq`.
  have hZ4 : ∫ θ in ((24 / 10) * σ)..((8 / 10) * a), f0 θ ≤ (8 / 1000) * Sq := by
    have hab : (24 / 10) * σ ≤ (8 / 10) * a := by linarith
    set k : ℝ := (3 / 5) / σ ^ 2
    have hk : 0 < k := by positivity
    have hpt : ∀ θ ∈ Set.Icc ((24 / 10) * σ) ((8 / 10) * a),
        f0 θ ≤ (1002 / 1000) * (18 / (100 * sn)) * Real.exp (-k * θ ^ 2) +
          (1002 / 1000) * (104 / 100) * (θ * Real.exp (-k * θ ^ 2)) := fun θ hθ => by
      have hθ0 : 0 ≤ θ := by linarith [hθ.1]
      rw [hf0_def θ]; refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, show ‖F0 θ‖ = A θ by
        have hAnn : 0 ≤ A θ := by rw [hA_def θ]; positivity
        rw [hF0_def, norm_mul, Complex.norm_of_nonneg hAnn,
          show -Complex.I * (φ θ : ℂ) = ((-φ θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]]
      have hAk : A θ ≤ (1002 / 1000) * Real.exp (-k * θ ^ 2) := by
        refine (hA_le θ).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
        have hd : a ^ 2 + θ ^ 2 ≤ (5 / 3) * a ^ 2 := by
          nlinarith [sq_le_sq' (show -((8 / 10) * a) ≤ θ by linarith) hθ.2]
        have hq : k * θ ^ 2 ≤ (n : ℝ) * a * θ ^ 2 / (a ^ 2 + θ ^ 2) := by
          rw [le_div_iff₀ (by positivity)]
          have hkσ : k * a ^ 2 = (3 / 5) * ((n : ℝ) * a) := by
            simp only [k, hσ_sq]; field_simp
          have := mul_le_mul_of_nonneg_left hd (mul_nonneg hk.le (sq_nonneg θ))
          have hid : k * θ ^ 2 * (5 / 3 * a ^ 2) = (n : ℝ) * a * θ ^ 2 := by
            calc k * θ ^ 2 * (5 / 3 * a ^ 2) = (5 / 3) * (k * a ^ 2) * θ ^ 2 := by ring
              _ = (n : ℝ) * a * θ ^ 2 := by rw [hkσ]; ring
          linarith
        rw [neg_mul, neg_mul, neg_mul, neg_div]; linarith
      calc A θ * ‖G θ‖
          ≤ ((1002 / 1000) * Real.exp (-k * θ ^ 2)) * (18 / (100 * sn) + (104 / 100) * θ) :=
            mul_le_mul hAk (hG_le θ hθ0) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have hc1 : Continuous (fun θ : ℝ => Real.exp (-k * θ ^ 2)) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))
    have hc2 : Continuous (fun θ : ℝ => θ * Real.exp (-k * θ ^ 2)) := continuous_id.mul hc1
    have hint : ∫ θ in ((24 / 10) * σ)..((8 / 10) * a), f0 θ ≤
        ∫ θ in ((24 / 10) * σ)..((8 / 10) * a),
          (((1002 / 1000) * (18 / (100 * sn))) * Real.exp (-k * θ ^ 2) +
           ((1002 / 1000) * (104 / 100)) * (θ * Real.exp (-k * θ ^ 2))) :=
      intervalIntegral.integral_mono_on hab (hf0_cont.intervalIntegrable _ _)
        (((hc1.const_mul _).add (hc2.const_mul _)).intervalIntegrable _ _) hpt
    rw [intervalIntegral.integral_add ((hc1.const_mul _).intervalIntegrable _ _)
      ((hc2.const_mul _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint
    have ht1 := int_tail_exp_neg_sq hk (by positivity) hab
    have ht2 := int_tail_mul_exp_neg_sq (a := (24 / 10) * σ) (b := (8 / 10) * a) hk
    have hka : -k * ((24 / 10) * σ) ^ 2 = -((3 / 5) * (24 / 10) ^ 2) := by
      simp only [k]; field_simp
    have hexp_t : Real.exp (-k * ((24 / 10) * σ) ^ 2) ≤ 32 / 1000 := hka ▸ heq_z4
    have hb1 : Real.exp (-k * ((24 / 10) * σ) ^ 2) / (2 * k * ((24 / 10) * σ)) ≤
        (32 / 1000) / (2 * (3 / 5) * (24 / 10)) * σ := by
      have : 2 * k * ((24 / 10) * σ) = 2 * (3 / 5) * (24 / 10) / σ := by
        simp only [k]; field_simp
      rw [this, div_div_eq_mul_div, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hexp_t
          (show (0 : ℝ) ≤ 2 * (3 / 5) * (24 / 10) by norm_num)) hσ_pos.le
    have hb2 : Real.exp (-k * ((24 / 10) * σ) ^ 2) / (2 * k) ≤
        (32 / 1000) / (2 * (3 / 5)) * ((19 / 100) * Sq) := by
      have : Real.exp (-k * ((24 / 10) * σ) ^ 2) / (2 * k) =
          (Real.exp (-k * ((24 / 10) * σ) ^ 2) / (2 * (3 / 5))) * σ ^ 2 := by
        simp only [k]; field_simp
      have hσ2 : σ ^ 2 ≤ (19 / 100) * Sq := by
        rw [hσ_sq, show a = Real.sqrt a * Real.sqrt a from (Real.mul_self_sqrt ha_pos.le).symm,
          mul_div_assoc, hSq_eq]
        exact mul_le_mul_of_nonneg_right hsa_le hSq_pos.le
      rw [this]
      exact mul_le_mul (div_le_div_of_nonneg_right hexp_t (by norm_num)) hσ2
        (sq_nonneg σ) (by norm_num)
    have hterm1 : (1002 / 1000) * (18 / (100 * sn)) *
        ((32 / 1000) / (2 * (3 / 5) * (24 / 10)) * σ) =
        ((1002 / 1000) * (18 / 100) * ((32 / 1000) / (2 * (3 / 5) * (24 / 10)))) * Sq := by
      rw [← hσ_div_sn]; ring
    have hm1 := mul_le_mul_of_nonneg_left (ht1.trans hb1)
      (show 0 ≤ (1002 / 1000) * (18 / (100 * sn)) by positivity)
    have hm2 := mul_le_mul_of_nonneg_left (ht2.trans hb2)
      (show (0 : ℝ) ≤ (1002 / 1000) * (104 / 100) by norm_num)
    linarith only [hint, hm1, hm2, hterm1, hSq_pos]
  -- Zone 5 `[0.8*a, 4*a]`: `≤ (15 / 1000) * Sq`.
  have hZ5 : ∫ θ in ((8 / 10) * a)..(4 * a), f0 θ ≤ (15 / 1000) * Sq := by
    refine (int_le_const hf0_cont (by linarith only [ha_pos])
      (C := (1002 / 1000) * Real.exp (-(32 / 100 : ℝ) / a) * (6 * a)) fun θ hθ => ?_).trans ?_
    · rw [hf0_def θ]; refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, show ‖F0 θ‖ = A θ by
        have hAnn : 0 ≤ A θ := by rw [hA_def θ]; positivity
        rw [hF0_def, norm_mul, Complex.norm_of_nonneg hAnn,
          show -Complex.I * (φ θ : ℂ) = ((-φ θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]]
      have hA5 : A θ ≤ (1002 / 1000) * Real.exp (-(32 / 100 : ℝ) / a) := by
        refine (hA_le θ).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
        have hθ2 : (64 / 100) * a ^ 2 ≤ θ ^ 2 := by
          rw [show (64 / 100 : ℝ) * a ^ 2 = ((8 / 10) * a) ^ 2 by ring]
          exact sq_le_sq' (by linarith only [hθ.1, ha_pos]) hθ.1
        have hq : (32 / 100 : ℝ) / a ≤ (n : ℝ) * a * θ ^ 2 / (a ^ 2 + θ ^ 2) := by
          rw [div_le_div_iff₀ ha_pos (by positivity)]
          have hna2_lo : (8224 / 10000 : ℝ) ≤ (n : ℝ) * a ^ 2 := by
            rw [hna2_cq]; exact hcq2_lo.le
          have hstep : (8224 / 10000 : ℝ) * θ ^ 2 ≤ ((n : ℝ) * a ^ 2) * θ ^ 2 :=
            mul_le_mul_of_nonneg_right hna2_lo (sq_nonneg θ)
          rw [show (n : ℝ) * a * θ ^ 2 * a = ((n : ℝ) * a ^ 2) * θ ^ 2 by ring]
          linarith only [hθ2, hstep, sq_nonneg θ]
        rw [neg_mul, neg_mul, neg_div, neg_div]; exact neg_le_neg hq
      exact mul_le_mul hA5 (hG_4a θ ⟨by linarith only [hθ.1, ha_pos], hθ.2⟩)
        (norm_nonneg _) (by positivity)
    · have h2 : a ^ 2 * Real.exp (-(32 / 100 : ℝ) / a) ≤
          (91 / 100000) * (a ^ 2 * Real.sqrt a) := by
        linarith only [mul_le_mul_of_nonneg_left heq_z5 (sq_nonneg a)]
      rw [show (4 * a - 8 / 10 * a) *
          (1002 / 1000 * Real.exp (-(32 / 100 : ℝ) / a) * (6 * a)) =
          ((16 / 5) * (1002 / 1000) * 6) * (a ^ 2 * Real.exp (-(32 / 100 : ℝ) / a)) by ring]
      linarith only [h2, ha52_le, hSq_pos]
  linarith only [hZ3, hZ4, hZ5, hSq_pos]

private lemma qNat_major_le {n : ℕ} {sn cq a σ Sq γ : ℝ} {A φ : ℝ → ℝ} {F0 G : ℝ → ℂ} {f0 : ℝ → ℝ}
    (hn_pos : (0 : ℝ) < (n : ℝ)) (hn_real : (640 : ℝ) ≤ (n : ℝ)) (hsn_pos : 0 < sn)
    (hcq : (9068 / 10000 : ℝ) < cq ∧ cq < 9070 / 10000)
    (hcq2_lo : (8224 / 10000 : ℝ) < cq ^ 2) (ha_eq : a = cq / sn)
    (ha_pos : 0 < a) (ha_le : a ≤ 36 / 1000) (hna2_cq : (n : ℝ) * a ^ 2 = cq ^ 2)
    (hsna_ge : (478 / 100 : ℝ) ≤ Real.sqrt ((n : ℝ) * a)) (hsa_le : Real.sqrt a ≤ 19 / 100)
    (hσ_pos : 0 < σ) (hσ_sq : σ ^ 2 = a / (n : ℝ)) (hσ_le : σ ≤ 21 / 100 * a)
    (hSq_pos : 0 < Sq) (hSq_eq : Real.sqrt a / (n : ℝ) = Sq) (hσ_div_sn : σ / sn = Sq)
    (ha52_le : a ^ 2 * Real.sqrt a ≤ (1000 / 1215 : ℝ) * Sq)
    (hA_def : ∀ θ, A θ = Real.exp (-(n : ℝ) * a * θ ^ 2 / (a ^ 2 + θ ^ 2) + a / 24))
    (hφ_def : ∀ θ, φ θ = (n : ℝ) * θ ^ 3 / (a ^ 2 + θ ^ 2) + θ / 24)
    (hF0_def : ∀ θ, F0 θ = (A θ : ℂ) * Complex.exp (-Complex.I * (φ θ : ℂ)))
    (hf0_def : ∀ θ, f0 θ = (F0 θ * G θ).re)
    (hf0_cont : Continuous f0)
    (hf0_eq : ∀ θ, f0 θ = A θ * ((Real.exp a * Real.cos θ - γ) * Real.cos (φ θ) -
      Real.exp a * Real.sin θ * Real.sin (φ θ)))
    (hea_num : Real.exp a ≤ 104 / 100)
    (hA_le : ∀ θ, A θ ≤ (1002 / 1000) * Real.exp (-(n : ℝ) * a * θ ^ 2 / (a ^ 2 + θ ^ 2)))
    (hgap_lo : 14 / (100 * sn) ≤ γ - Real.exp a)
    (hgap_hi : γ - Real.exp a ≤ 174 / (1000 * sn))
    (hG_le : ∀ θ, 0 ≤ θ → ‖G θ‖ ≤ 18 / (100 * sn) + (104 / 100) * θ)
    (hG_4a : ∀ θ ∈ Set.Icc (0 : ℝ) (4 * a), ‖G θ‖ ≤ 6 * a)
    (heq_z3 : Real.exp (-((79 / 100 : ℝ) * (19 / 10) ^ 2)) ≤ 6 / 100)
    (heq_z4 : Real.exp (-((3 / 5 : ℝ) * (24 / 10) ^ 2)) ≤ 32 / 1000)
    (heq_z5 : Real.exp (-(32 / 100 : ℝ) / a) ≤ (91 / 100000) * Real.sqrt a) :
    ∫ θ in (0 : ℝ)..(4 * a), f0 θ ≤ -(71 / 1000) * Sq := by
  have h12 := qNat_major_12 hn_pos hn_real hsn_pos hcq hcq2_lo ha_eq ha_pos ha_le hna2_cq
    hsna_ge hsa_le hσ_pos hσ_sq hσ_le hSq_pos hσ_div_sn ha52_le hA_def hφ_def hF0_def
    hf0_def hf0_cont hf0_eq hea_num hA_le hgap_lo hgap_hi hG_le hG_4a heq_z3 heq_z4 heq_z5
  have h345 := qNat_major_345 hn_pos hn_real hsn_pos hcq hcq2_lo ha_eq ha_pos ha_le hna2_cq
    hsna_ge hsa_le hσ_pos hσ_sq hσ_le hSq_pos hSq_eq hσ_div_sn ha52_le hA_def hφ_def hF0_def
    hf0_def hf0_cont hf0_eq hea_num hA_le hgap_lo hgap_hi hG_le hG_4a heq_z3 heq_z4 heq_z5
  have h04 := int_split6 hf0_cont 0 σ ((19 / 10) * σ) ((24 / 10) * σ) ((8 / 10) * a) (4 * a) (4 * a)
  rw [intervalIntegral.integral_same, add_zero] at h04
  rw [h04]; linarith

private lemma qNat_RQ_err {a : ℝ} (ha_pos : 0 < a)
    (heq_sm : Real.exp (-(116 / 100 : ℝ) / a) ≤ 1 / 100)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) (4 * a)) :
    ‖genE (Complex.exp (-2 * (Real.pi : ℂ) ^ 2 / ((a : ℂ) - Complex.I * (θ : ℂ)))) /
      genE (Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / ((a : ℂ) - Complex.I * (θ : ℂ)))) - 1‖ ≤
      10 * Real.exp (-(116 / 100 : ℝ) / a) := by
  let w : ℂ := (a : ℂ) - Complex.I * (θ : ℂ)
  have hd_le : a ^ 2 + θ ^ 2 ≤ 17 * a ^ 2 :=
    (add_le_add_right (pow_le_pow_left₀ hθ.1 hθ.2 2) _).trans_eq (by ring)
  have hre_k : ∀ c0 : ℝ, (-c0 * (Real.pi : ℂ) ^ 2 / w).re =
      -c0 * Real.pi ^ 2 * a / (a ^ 2 + θ ^ 2) := fun c0 => by
    rw [show -c0 * (Real.pi : ℂ) ^ 2 / w = ((-c0 * Real.pi ^ 2 : ℝ) : ℂ) * w⁻¹ by
      push_cast; ring, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.inv_re]
    have hns : Complex.normSq w = a ^ 2 + θ ^ 2 := by
      dsimp only [w]; rw [Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, Complex.sub_im, Complex.mul_im, zero_mul, mul_zero,
        one_mul, sub_zero, zero_sub]; ring
    have hwr : w.re = a := by simp [w]
    rw [hns, hwr]; ring
  have hpi2 : (986 / 100 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [pi_bounds.1]
  have hq1 : ‖Complex.exp (-2 * (Real.pi : ℂ) ^ 2 / w)‖ ≤ Real.exp (-(116 / 100 : ℝ) / a) := by
    rw [Complex.norm_exp, show (-2 : ℂ) = -((2 : ℝ) : ℂ) by norm_num, hre_k 2]
    refine Real.exp_le_exp.mpr ?_
    rw [show -2 * Real.pi ^ 2 * a / (a ^ 2 + θ ^ 2) =
      -(2 * Real.pi ^ 2 * a / (a ^ 2 + θ ^ 2)) by ring,
      neg_div, neg_le_neg_iff, div_le_div_iff₀ ha_pos (by positivity)]
    nlinarith [sq_pos_of_pos ha_pos]
  have hq2 : ‖Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / w)‖ ≤ Real.exp (-(116 / 100 : ℝ) / a) := by
    rw [Complex.norm_exp, show (-4 : ℂ) = -((4 : ℝ) : ℂ) by norm_num, hre_k 4]
    refine Real.exp_le_exp.mpr ?_
    rw [show -4 * Real.pi ^ 2 * a / (a ^ 2 + θ ^ 2) =
      -(4 * Real.pi ^ 2 * a / (a ^ 2 + θ ^ 2)) by ring,
      neg_div, neg_le_neg_iff, div_le_div_iff₀ ha_pos (by positivity)]
    nlinarith [sq_pos_of_pos ha_pos]
  have he1 := (norm_genE_sub_one_le (hq1.trans (by linarith))).trans
    (mul_le_mul_of_nonneg_left hq1 (by norm_num))
  have he2 := (norm_genE_sub_one_le (hq2.trans (by linarith))).trans
    (mul_le_mul_of_nonneg_left hq2 (by norm_num))
  have hlo2 : (4 / 5 : ℝ) ≤ ‖genE (Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / w))‖ := by
    have := norm_sub_norm_le (1 : ℂ) (genE (Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / w)))
    rw [norm_one, norm_sub_rev] at this; linarith
  have hnz2 : genE (Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / w)) ≠ 0 :=
    norm_pos_iff.mp (by linarith)
  change ‖genE (Complex.exp (-2 * (Real.pi : ℂ) ^ 2 / w)) /
    genE (Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / w)) - 1‖ ≤ _
  rw [div_sub_one hnz2, norm_div, div_le_iff₀ (by linarith),
    show genE (Complex.exp (-2 * (Real.pi : ℂ) ^ 2 / w)) -
        genE (Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / w)) =
      (genE (Complex.exp (-2 * (Real.pi : ℂ) ^ 2 / w)) - 1) -
        (genE (Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / w)) - 1) by ring]
  have htr := norm_sub_le (genE (Complex.exp (-2 * (Real.pi : ℂ) ^ 2 / w)) - 1)
    (genE (Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / w)) - 1)
  have hm := mul_le_mul_of_nonneg_left hlo2
    (show 0 ≤ 10 * Real.exp (-(116 / 100 : ℝ) / a) by positivity)
  linarith

private lemma qNat_minor_le {n : ℕ} {sn a Sq γ : ℝ} {FQ G : ℝ → ℂ} {fq : ℝ → ℝ}
    (hsn_pos : 0 < sn) (hsn_ge : (2529 / 100 : ℝ) ≤ sn)
    (ha_pos : 0 < a) (ha_le : a ≤ 36 / 1000) (h4a_le_pi : 4 * a ≤ Real.pi)
    (hγ : γ = 1 + 27 / (25 * sn))
    (ha52_le : a ^ 2 * Real.sqrt a ≤ (1000 / 1215 : ℝ) * Sq)
    (hFQ_def : ∀ θ, FQ θ = (Real.sqrt 2 : ℂ) * (Real.exp (-2 * (n : ℝ) * a) : ℂ) *
      (genQ (Complex.exp (-((a : ℂ) - Complex.I * (θ : ℂ)))) *
        Complex.exp ((n : ℂ) * ((a : ℂ) - Complex.I * (θ : ℂ)))))
    (hG_def : ∀ θ, G θ = Complex.exp ((a : ℂ) - Complex.I * (θ : ℂ)) - (γ : ℂ))
    (hfq_def : ∀ θ, fq θ = (FQ θ * G θ).re) (hfq_cont : Continuous fq)
    (hFQ0 : ‖FQ 0‖ ≤ 6 / 5) (hea_num : Real.exp a ≤ 104 / 100)
    (heq_z6 : Real.exp (-(27 / 50 : ℝ) / a) ≤ (38 / 10000) * (a ^ 2 * Real.sqrt a)) :
    ∫ θ in (4 * a)..Real.pi, fq θ ≤ (30 / 1000) * Sq := by
  let w : ℝ → ℂ := fun θ => (a : ℂ) - Complex.I * (θ : ℂ)
  let cP : ℂ := (Real.sqrt 2 : ℂ) * (Real.exp (-2 * (n : ℝ) * a) : ℂ)
  refine (int_le_const hfq_cont h4a_le_pi
    (C := (6 / 5) * (5 / 2) * Real.exp (-((27 / 50 : ℝ) / a))) fun θ hθ => ?_).trans ?_
  · rw [hfq_def θ]; refine (Complex.re_le_norm _).trans ?_; rw [norm_mul]
    have hFQθ : ‖FQ θ‖ ≤ ‖FQ 0‖ * Real.exp (-((27 / 50 : ℝ) / a)) := by
      have hmn := norm_genQ_minor ha_pos ha_le hθ.1 hθ.2
      have hnw : ∀ t : ℝ, ‖Complex.exp ((n : ℂ) * w t)‖ = Real.exp ((n : ℝ) * a) := fun t => by
        rw [Complex.norm_exp]; congr 1; simp [w]
      have hθn : ‖FQ θ‖ = (‖cP‖ * Real.exp ((n : ℝ) * a)) * ‖genQ (Complex.exp (-w θ))‖ := by
        rw [hFQ_def θ]
        change ‖cP * (genQ (Complex.exp (-w θ)) * Complex.exp ((n : ℂ) * w θ))‖ = _
        rw [norm_mul cP, norm_mul (genQ _), hnw θ]; ring
      have h0n : ‖FQ 0‖ = (‖cP‖ * Real.exp ((n : ℝ) * a)) * ‖genQ (Complex.exp (-(a : ℂ)))‖ := by
        rw [hFQ_def 0]
        change ‖cP * (genQ (Complex.exp (-w 0)) * Complex.exp ((n : ℂ) * w 0))‖ = _
        rw [norm_mul cP, norm_mul (genQ _), hnw 0,
          show -w 0 = -(a : ℂ) by simp [w]]; ring
      rw [hθn, h0n, mul_assoc (‖cP‖ * Real.exp ((n : ℝ) * a))]
      exact mul_le_mul_of_nonneg_left hmn
        (mul_nonneg (norm_nonneg cP) (Real.exp_pos ((n : ℝ) * a)).le)
    have hGθ : ‖G θ‖ ≤ 5 / 2 := by
      rw [hG_def θ]; refine (norm_sub_le _ _).trans ?_
      have hγ_pos : 0 ≤ γ := by rw [hγ]; positivity
      rw [Complex.norm_exp, show ((a : ℂ) - Complex.I * (θ : ℂ)).re = a by simp,
        Complex.norm_of_nonneg hγ_pos, hγ]
      have : 27 / (25 * sn) ≤ 1 / 10 := by rw [div_le_iff₀ (by positivity)]; linarith
      linarith
    have hm := mul_le_mul (hFQθ.trans (mul_le_mul_of_nonneg_right hFQ0 (Real.exp_pos _).le))
      hGθ (norm_nonneg _) (by positivity)
    linarith
  · have h2 : Real.exp (-((27 / 50 : ℝ) / a)) ≤ (38 / 10000) * ((1000 / 1215) * Sq) := by
      rw [← neg_div]; exact heq_z6.trans (mul_le_mul_of_nonneg_left ha52_le (by norm_num))
    have hwidth : Real.pi - 4 * a ≤ 315 / 100 := by linarith [pi_bounds.2]
    have hm1 := mul_le_mul_of_nonneg_right hwidth
      (show 0 ≤ (6 / 5 : ℝ) * (5 / 2) * Real.exp (-((27 / 50 : ℝ) / a)) by positivity)
    have hSq0 : 0 ≤ Sq := by
      have h3 := mul_le_mul_of_nonneg_left ha52_le (show (0 : ℝ) ≤ 1215 / 1000 by norm_num)
      have h4 : 0 ≤ a ^ 2 * Real.sqrt a := by positivity
      linarith
    have hm2 := mul_le_mul_of_nonneg_left h2
      (show (0 : ℝ) ≤ (315 / 100) * ((6 / 5) * (5 / 2)) by norm_num)
    linarith

private lemma gen_integrand_cont {f : ℕ → ℕ} {n : ℕ} {α c γ : ℝ} (hα : 0 < α)
    (hs : Summable (fun m : ℕ => (f m : ℝ) * (Real.exp (-α)) ^ m)) :
    Continuous (fun θ : ℝ =>
      (((c : ℂ) * (Real.exp (-2 * (n : ℝ) * α) : ℂ) *
        ((∑' m : ℕ, (f m : ℂ) * (Complex.exp (-((α : ℂ) - Complex.I * (θ : ℂ)))) ^ m) *
          Complex.exp ((n : ℂ) * ((α : ℂ) - Complex.I * (θ : ℂ))))) *
        (Complex.exp ((α : ℂ) - Complex.I * (θ : ℂ)) - (γ : ℂ))).re) := by
  let _ := hα
  let w : ℝ → ℂ := fun θ => (α : ℂ) - Complex.I * (θ : ℂ)
  have hwc : Continuous w :=
    continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)
  have hre : ∀ θ : ℝ, (-w θ).re = -α := fun θ => by
    simp only [w, Complex.neg_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, zero_mul, Complex.I_im, one_mul, Complex.ofReal_im, sub_zero]
  have hF : Continuous (fun θ : ℝ => ∑' m : ℕ, (f m : ℂ) * (Complex.exp (-w θ)) ^ m) :=
    continuous_tsum (fun m => continuous_const.mul
      ((Complex.continuous_exp.comp hwc.neg).pow m)) hs fun m θ => by
      rw [norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_exp, hre θ]
  have h1 : Continuous (fun θ : ℝ =>
      (c : ℂ) * (Real.exp (-2 * (n : ℝ) * α) : ℂ) *
        ((∑' m : ℕ, (f m : ℂ) * (Complex.exp (-w θ)) ^ m) *
          Complex.exp ((n : ℂ) * w θ))) :=
    continuous_const.mul (hF.mul (Complex.continuous_exp.comp (continuous_const.mul hwc)))
  exact Complex.continuous_re.comp
    (h1.mul ((Complex.continuous_exp.comp hwc).sub continuous_const))

private lemma cauchy_sign_reduce {n : ℕ} {c a γ : ℝ} {gen : ℂ → ℂ} {f : ℕ → ℕ}
    (hc : 0 < c)
    (hint : (f (n + 1) : ℝ) - γ * (f n : ℝ) = (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
      (gen (Complex.exp (-((a : ℂ) - Complex.I * (θ : ℂ)))) *
        Complex.exp ((n : ℂ) * ((a : ℂ) - Complex.I * (θ : ℂ))) *
        (Complex.exp ((a : ℂ) - Complex.I * (θ : ℂ)) - (γ : ℂ))).re) :
    (f (n + 1) : ℝ) - γ * (f n : ℝ) =
      (1 / (Real.pi * (c * Real.exp (-2 * (n : ℝ) * a)))) *
      ∫ θ in (0 : ℝ)..Real.pi,
        (((c : ℂ) * (Real.exp (-2 * (n : ℝ) * a) : ℂ) *
          (gen (Complex.exp (-((a : ℂ) - Complex.I * (θ : ℂ)))) *
            Complex.exp ((n : ℂ) * ((a : ℂ) - Complex.I * (θ : ℂ))))) *
          (Complex.exp ((a : ℂ) - Complex.I * (θ : ℂ)) - (γ : ℂ))).re := by
  have hce : 0 < c * Real.exp (-2 * (n : ℝ) * a) := by positivity
  have hcongr : ∀ θ : ℝ,
      (((c : ℂ) * (Real.exp (-2 * (n : ℝ) * a) : ℂ) *
        (gen (Complex.exp (-((a : ℂ) - Complex.I * (θ : ℂ)))) *
          Complex.exp ((n : ℂ) * ((a : ℂ) - Complex.I * (θ : ℂ))))) *
        (Complex.exp ((a : ℂ) - Complex.I * (θ : ℂ)) - (γ : ℂ))).re =
      (c * Real.exp (-2 * (n : ℝ) * a)) *
        (gen (Complex.exp (-((a : ℂ) - Complex.I * (θ : ℂ)))) *
          Complex.exp ((n : ℂ) * ((a : ℂ) - Complex.I * (θ : ℂ))) *
          (Complex.exp ((a : ℂ) - Complex.I * (θ : ℂ)) - (γ : ℂ))).re := fun θ => by
    rw [show ((c : ℂ) * (Real.exp (-2 * (n : ℝ) * a) : ℂ) *
        (gen (Complex.exp (-((a : ℂ) - Complex.I * (θ : ℂ)))) *
          Complex.exp ((n : ℂ) * ((a : ℂ) - Complex.I * (θ : ℂ))))) *
        (Complex.exp ((a : ℂ) - Complex.I * (θ : ℂ)) - (γ : ℂ)) =
      ((c * Real.exp (-2 * (n : ℝ) * a) : ℝ) : ℂ) *
        (gen (Complex.exp (-((a : ℂ) - Complex.I * (θ : ℂ)))) *
          Complex.exp ((n : ℂ) * ((a : ℂ) - Complex.I * (θ : ℂ))) *
          (Complex.exp ((a : ℂ) - Complex.I * (θ : ℂ)) - (γ : ℂ))) by push_cast; ring,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  simp_rw [hcongr]
  rw [intervalIntegral.integral_const_mul]
  set I0 : ℝ := ∫ θ in (0 : ℝ)..Real.pi,
    (gen (Complex.exp (-((a : ℂ) - Complex.I * (θ : ℂ)))) *
      Complex.exp ((n : ℂ) * ((a : ℂ) - Complex.I * (θ : ℂ))) *
      (Complex.exp ((a : ℂ) - Complex.I * (θ : ℂ)) - (γ : ℂ))).re
  change (f (n + 1) : ℝ) - γ * (f n : ℝ) = (1 / Real.pi) * I0 at hint
  rw [hint]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hne : c * Real.exp (-2 * (n : ℝ) * a) ≠ 0 := hce.ne'
  field_simp

private lemma int_eta_le {a C B : ℝ} {f f0 : ℝ → ℝ} {F0 R G : ℝ → ℂ}
    (ha0 : 0 ≤ a) (hf : Continuous f) (hf0 : Continuous f0) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hsub : ∀ θ, f θ - f0 θ = (F0 θ * (R θ - 1) * G θ).re)
    (hF0 : ∀ θ ∈ Set.Icc (0 : ℝ) (4 * a), ‖F0 θ‖ ≤ C)
    (hR : ∀ θ ∈ Set.Icc (0 : ℝ) (4 * a), ‖R θ - 1‖ ≤ B)
    (hG : ∀ θ ∈ Set.Icc (0 : ℝ) (4 * a), ‖G θ‖ ≤ 6 * a) :
    |∫ θ in (0 : ℝ)..(4 * a), (f θ - f0 θ)| ≤ 24 * C * (a ^ 2 * B) := by
  have h4a : 0 ≤ 4 * a := by linarith
  have hbd : ∀ θ ∈ Set.Icc (0 : ℝ) (4 * a), |f θ - f0 θ| ≤ C * B * (6 * a) := fun θ hθ => by
    rw [hsub θ]; refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul (hF0 θ hθ) (hR θ hθ) (norm_nonneg _) hC)
      (hG θ hθ) (norm_nonneg _) (mul_nonneg hC hB)
  have hup : ∫ t in (0 : ℝ)..(4 * a), (f t - f0 t) ≤ (4 * a - 0) * (C * B * (6 * a)) :=
    int_le_const (f := fun t => f t - f0 t) (hf.sub hf0) h4a
      fun θ hθ => (le_abs_self _).trans (hbd θ hθ)
  have hdn := int_le_const (f := fun t => -(f t - f0 t)) (hf.sub hf0).neg h4a
    fun θ hθ => (neg_le_abs _).trans (hbd θ hθ)
  have heq : (4 * a - 0) * (C * B * (6 * a)) = 24 * C * (a ^ 2 * B) := by ring
  rw [intervalIntegral.integral_neg] at hdn
  rw [heq] at hup hdn
  exact abs_le.mpr ⟨by linarith, hup⟩

private lemma qNat_basic_bounds {n : ℕ} (hn : 640 ≤ n) :
    let sn := Real.sqrt n
    let cq := Real.pi / Real.sqrt 12
    let a := cq / sn
    let σ := Real.sqrt (a / (n : ℝ))
    let Sq := Real.sqrt a / (n : ℝ)
    let γ := 1 + 27 / (25 * sn)
    (0 : ℝ) < n ∧ (640 : ℝ) ≤ n ∧ 0 < sn ∧ (2529 / 100 : ℝ) ≤ sn ∧
    (8224 / 10000 : ℝ) < cq ^ 2 ∧ 0 < a ∧ a ≤ 36 / 1000 ∧
    (n : ℝ) * a ^ 2 = Real.pi ^ 2 / 12 ∧ (n : ℝ) * a ^ 2 = cq ^ 2 ∧
    (478 / 100 : ℝ) ≤ Real.sqrt ((n : ℝ) * a) ∧ Real.sqrt a ≤ 19 / 100 ∧
    0 < σ ∧ σ ^ 2 = a / (n : ℝ) ∧ σ ≤ 21 / 100 * a ∧
    0 < Sq ∧ σ / sn = Sq ∧ a ^ 2 * Real.sqrt a ≤ (1000 / 1215 : ℝ) * Sq ∧
    Real.exp a ≤ 104 / 100 ∧ Real.exp (a / 24) ≤ 1002 / 1000 ∧
    14 / (100 * sn) ≤ γ - Real.exp a ∧ γ - Real.exp a ≤ 174 / (1000 * sn) := by
  intro sn cq a σ Sq γ
  have hn_real : (640 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by norm_num) hn_real
  have hsn_pos : 0 < sn := Real.sqrt_pos.mpr hn_pos
  have hsn_sq : sn ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hsn_ge : (2529 / 100 : ℝ) ≤ sn := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2529 / 100)]
    exact Real.sqrt_le_sqrt (le_trans (by norm_num) hn_real)
  have hcq := cq_bounds
  have hcq_sq : cq ^ 2 = Real.pi ^ 2 / 12 := by
    simp only [cq, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12)]
  have hcq2 : (8224 / 10000 : ℝ) < cq ^ 2 ∧ cq ^ 2 < 8225 / 10000 := by
    rw [hcq_sq]
    have h1 := pow_le_pow_left₀ (by norm_num) pi_bounds.1.le 2
    have h2 := pow_lt_pow_left₀ pi_bounds.2 Real.pi_pos.le two_ne_zero
    constructor <;> linarith
  have ha_pos : 0 < a := div_pos (lt_trans (by norm_num) hcq.1) hsn_pos
  have ha_le : a ≤ 36 / 1000 := by rw [div_le_iff₀ hsn_pos]; linarith
  have hna2_cq : (n : ℝ) * a ^ 2 = cq ^ 2 := by simp only [a, div_pow, hsn_sq]; field_simp
  have hna2 : (n : ℝ) * a ^ 2 = Real.pi ^ 2 / 12 := hna2_cq.trans hcq_sq
  have hna_ge : (229 / 10 : ℝ) ≤ (n : ℝ) * a := by
    have h1 : (n : ℝ) * a = cq * sn := by simp only [a]; rw [← hsn_sq]; field_simp
    have h2 := mul_le_mul hcq.1.le hsn_ge (by norm_num) (by linarith)
    linarith
  have hsna_ge : (478 / 100 : ℝ) ≤ Real.sqrt ((n : ℝ) * a) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 478 / 100)]
    exact Real.sqrt_le_sqrt (le_trans (by norm_num) hna_ge)
  have hsa_le : Real.sqrt a ≤ 19 / 100 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 19 / 100)]
    exact Real.sqrt_le_sqrt (ha_le.trans (by norm_num))
  have hσ_pos : 0 < σ := by positivity
  have hσ_sq : σ ^ 2 = a / (n : ℝ) := Real.sq_sqrt (by positivity)
  have hσ_le : σ ≤ 21 / 100 * a := by
    have h1 : σ * Real.sqrt ((n : ℝ) * a) = a := by
      rw [← Real.sqrt_mul (by positivity), show a / (n : ℝ) * ((n : ℝ) * a) = a ^ 2 by field_simp,
        Real.sqrt_sq ha_pos.le]
    linarith [mul_le_mul_of_nonneg_left hsna_ge hσ_pos.le]
  have hSq_pos : 0 < Sq := by positivity
  have hσ_div_sn : σ / sn = Sq := by
    simp only [σ, Sq, sn, Real.sqrt_div ha_pos.le, div_div, ← sq, Real.sq_sqrt hn_pos.le]
  have ha52_le : a ^ 2 * Real.sqrt a ≤ (1000 / 1215 : ℝ) * Sq := by
    have hid : a ^ 2 * Real.sqrt a = (n : ℝ) * a ^ 2 * Sq := by simp only [Sq]; field_simp
    rw [hid, hna2_cq]; exact mul_le_mul_of_nonneg_right (hcq2.2.le.trans (by norm_num)) hSq_pos.le
  have hea_le : Real.exp a ≤ 1 + a + a ^ 2 := exp_le_one_add_add_sq ha_pos.le (ha_le.trans (by
    norm_num))
  have ha2_le : a ^ 2 ≤ (9 / 250) ^ 2 := (pow_le_pow_left₀ ha_pos.le ha_le 2).trans (by norm_num)
  have hea_num : Real.exp a ≤ 104 / 100 := by linarith
  have hea_gt1 : 1 + a ≤ Real.exp a := (add_comm 1 a).trans_le (Real.add_one_le_exp a)
  have hea24 : Real.exp (a / 24) ≤ 1002 / 1000 := by
    have h1 : Real.exp (a / 24) ≤ 1 + a / 24 + (a / 24) ^ 2 :=
      exp_le_one_add_add_sq (by positivity) (by linarith)
    have h2 : (a / 24) ^ 2 ≤ (36 / 1000 / 24) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right ha_le (by norm_num)) 2
    linarith
  have hgap_lo : 14 / (100 * sn) ≤ γ - Real.exp a := by
    have h1 : a + a ^ 2 ≤ (9070 / 10000) * (1 + 36 / 1000) / sn := by
      rw [show a + a ^ 2 = cq * (1 + a) / sn by simp only [a]; field_simp]
      exact div_le_div_of_nonneg_right
        (mul_le_mul hcq.2.le (by linarith) (by linarith) (by norm_num)) hsn_pos.le
    have h2 : 14 / (100 * sn) ≤ 27 / (25 * sn) - (9070 / 10000) * (1 + 36 / 1000) / sn := by
      rw [div_mul_eq_div_div, div_mul_eq_div_div, ← sub_div]
      exact div_le_div_of_nonneg_right (by norm_num) hsn_pos.le
    simp only [γ]; linarith
  have hgap_hi : γ - Real.exp a ≤ 174 / (1000 * sn) := by
    have h1 : (9068 / 10000) / sn ≤ a := div_le_div_of_nonneg_right hcq.1.le hsn_pos.le
    have h2 : 27 / (25 * sn) - (9068 / 10000) / sn ≤ 174 / (1000 * sn) := by
      rw [div_mul_eq_div_div, div_mul_eq_div_div, ← sub_div]
      exact div_le_div_of_nonneg_right (by norm_num) hsn_pos.le
    simp only [γ]; linarith
  exact ⟨hn_pos, hn_real, hsn_pos, hsn_ge, hcq2.1, ha_pos, ha_le, hna2, hna2_cq, hsna_ge,
    hsa_le, hσ_pos, hσ_sq, hσ_le, hSq_pos, hσ_div_sn, ha52_le, hea_num, hea24, hgap_lo, hgap_hi⟩

private lemma qNat_ratio_le {n : ℕ} (hn : 640 ≤ n) :
    (qNat (n + 1) : ℝ) ≤ (1 + 27 / (25 * Real.sqrt n)) * (qNat n : ℝ) := by
  set sn : ℝ := Real.sqrt n
  set cq : ℝ := Real.pi / Real.sqrt 12
  set a : ℝ := cq / sn
  set σ : ℝ := Real.sqrt (a / (n : ℝ))
  set Sq : ℝ := Real.sqrt a / (n : ℝ)
  set γ : ℝ := 1 + 27 / (25 * sn)
  obtain ⟨hn_pos, hn_real, hsn_pos, hsn_ge, hcq2_lo, ha_pos, ha_le, hna2, hna2_cq, hsna_ge,
    hsa_le, hσ_pos, hσ_sq, hσ_le, hSq_pos, hσ_div_sn, ha52_le, hea_num, hea24, hgap_lo,
    hgap_hi⟩ := qNat_basic_bounds hn
  let w : ℝ → ℂ := fun θ => (a : ℂ) - Complex.I * θ
  let G : ℝ → ℂ := fun θ => Complex.exp (w θ) - (γ : ℂ)
  let FQ : ℝ → ℂ := fun θ =>
    (Real.sqrt 2 : ℂ) * (Real.exp (-2 * (n : ℝ) * a) : ℂ) *
      (genQ (Complex.exp (-w θ)) * Complex.exp ((n : ℂ) * w θ))
  let fq : ℝ → ℝ := fun θ => (FQ θ * G θ).re
  obtain ⟨heq_sm, heq_eta, heq_z6, heq_z5, heq_z3, heq_z4⟩ := exp_tail_q_bounds ha_pos ha_le
  have hfq_cont : Continuous fq :=
    gen_integrand_cont ha_pos (summable_qNat_real (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha_pos)))
  suffices hI : ∫ θ in (0 : ℝ)..Real.pi, fq θ ≤ 0 by
    have hd := cauchy_sign_reduce (gen := genQ) (Real.sqrt_pos.mpr zero_lt_two)
      (cauchy_diff_half ha_pos (summable_qNat_real (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha_pos))) n γ)
    have hpos : 0 ≤ 1 / (Real.pi * (Real.sqrt 2 * Real.exp (-2 * (n : ℝ) * a))) := by positivity
    linarith [mul_nonpos_of_nonneg_of_nonpos hpos hI]
  -- Modular formula for `FQ θ` (valid for ALL `θ : ℝ`.):
  let A : ℝ → ℝ := fun θ => Real.exp (-(n : ℝ) * a * θ ^ 2 / (a ^ 2 + θ ^ 2) + a / 24)
  let φ : ℝ → ℝ := fun θ => (n : ℝ) * θ ^ 3 / (a ^ 2 + θ ^ 2) + θ / 24
  let F0 : ℝ → ℂ := fun θ => (A θ : ℂ) * Complex.exp (-Complex.I * (φ θ : ℂ))
  let RQ : ℝ → ℂ := fun θ =>
    genE (Complex.exp (-2 * (Real.pi : ℂ) ^ 2 / w θ)) /
      genE (Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / w θ))
  have hFQ_eq : ∀ θ : ℝ, FQ θ = F0 θ * RQ θ := fun θ => by
    simpa only [FQ, F0, RQ, A, φ, w, mul_assoc] using genQ_modular_eq ha_pos hna2 θ
  -- Basic elementary bounds on `exp a`, `exp (a/24)`, `γ - exp a`, `G`, and `RQ - 1`:
  have hA_le : ∀ θ : ℝ, A θ ≤ (1002 / 1000) *
      Real.exp (-(n : ℝ) * a * θ ^ 2 / (a ^ 2 + θ ^ 2)) := fun θ => by
    dsimp only [A]; rw [Real.exp_add, mul_comm]
    exact mul_le_mul_of_nonneg_right hea24 (Real.exp_pos _).le
  have hG_le : ∀ θ : ℝ, 0 ≤ θ → ‖G θ‖ ≤ 18 / (100 * sn) + (104 / 100) * θ := fun θ hθ => by
    refine (norm_exp_sub_real_le hθ).trans ?_
    rw [abs_of_neg (by linarith [show (0 : ℝ) < 14 / (100 * sn) by positivity]), neg_sub]
    have : 174 / (1000 * sn) ≤ 18 / (100 * sn) := by
      rw [div_mul_eq_div_div, div_mul_eq_div_div]
      exact div_le_div_of_nonneg_right (by norm_num) hsn_pos.le
    nlinarith
  have hG_4a : ∀ θ ∈ Set.Icc (0 : ℝ) (4 * a), ‖G θ‖ ≤ 6 * a := fun θ hθ => by
    have h1 := hG_le θ hθ.1
    have : 18 / (100 * sn) ≤ (20 / 100) * a := by
      have hcq1 : (9068 / 10000 : ℝ) < cq := cq_bounds.1
      rw [show (20 / 100) * a = ((20 / 100) * cq) / sn by simp only [a]; ring,
        div_mul_eq_div_div]
      exact div_le_div_of_nonneg_right (by linarith) hsn_pos.le
    linarith [hθ.2]
  have hRQ_err : ∀ θ ∈ Set.Icc (0 : ℝ) (4 * a),
      ‖RQ θ - 1‖ ≤ 10 * Real.exp (-(116 / 100 : ℝ) / a) := fun θ hθ =>
    qNat_RQ_err ha_pos heq_sm hθ
  -- Split `∫_0^π fq = ∫_0^{4a} f0 + ∫_0^{4a} (fq - f0) + ∫_{4a}^π fq`.
  let f0 : ℝ → ℝ := fun θ => (F0 θ * G θ).re
  have hf0_cont : Continuous f0 := by
    have hA_c : Continuous A := Real.continuous_exp.comp
      (((continuous_const.mul (continuous_pow 2)).div
        (continuous_const.add (continuous_pow 2))
          (fun x => ne_of_gt
            (add_pos_of_pos_of_nonneg (sq_pos_of_pos ha_pos) (sq_nonneg x)))).add continuous_const)
    have hφ_c : Continuous φ :=
      ((continuous_const.mul (continuous_pow 3)).div
        (continuous_const.add (continuous_pow 2))
          (fun x => ne_of_gt
            (add_pos_of_pos_of_nonneg (sq_pos_of_pos ha_pos) (sq_nonneg x)))).add
        (continuous_id.div_const 24)
    exact Complex.continuous_re.comp
      (((Complex.continuous_ofReal.comp hA_c).mul
        (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp hφ_c)))).mul
        ((Complex.continuous_exp.comp
          (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal))).sub
          continuous_const))
  have hf0_eq : ∀ θ : ℝ, f0 θ = A θ *
      ((Real.exp a * Real.cos θ - γ) * Real.cos (φ θ) -
        Real.exp a * Real.sin θ * Real.sin (φ θ)) := fun θ => by
    dsimp only [f0, F0]
    rw [mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      re_exp_neg_I_mul_G]
  have h4a_le_pi : 4 * a ≤ Real.pi :=
    (mul_le_mul_of_nonneg_left ha_le (by norm_num)).trans (le_trans (by norm_num) pi_bounds.1.le)
  have hmain_split : ∫ θ in (0 : ℝ)..Real.pi, fq θ =
      (∫ θ in (0 : ℝ)..(4 * a), f0 θ) +
      (∫ θ in (0 : ℝ)..(4 * a), (fq θ - f0 θ)) +
      (∫ θ in (4 * a)..Real.pi, fq θ) := by
    have hsub_i : IntervalIntegrable (fun θ => fq θ - f0 θ) MeasureTheory.volume 0 (4 * a) :=
      (hfq_cont.sub hf0_cont).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add (hf0_cont.intervalIntegrable _ _) hsub_i]
    simp only [add_sub_cancel]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hfq_cont.intervalIntegrable 0 (4 * a)) (hfq_cont.intervalIntegrable (4 * a) Real.pi)).symm
  -- Eta error on `[0, 4*a]`: `≤ (1 / 1000) * Sq`.
  have heta : ∫ θ in (0 : ℝ)..(4 * a), (fq θ - f0 θ) ≤ (1 / 1000) * Sq := by
    have hab := int_eta_le ha_pos.le hfq_cont hf0_cont (C := 1002 / 1000)
      (B := 10 * Real.exp (-(116 / 100 : ℝ) / a)) (by norm_num) (by positivity)
      (fun θ => by
        show (FQ θ * G θ).re - (F0 θ * G θ).re = _
        rw [← Complex.sub_re, hFQ_eq θ]; congr 1; ring)
      (fun θ _ => by
        dsimp only [F0]
        rw [norm_mul, Complex.norm_of_nonneg (by dsimp only [A]; positivity),
          show -Complex.I * (φ θ : ℂ) = ((-φ θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        refine (hA_le θ).trans (mul_le_of_le_one_right (by norm_num)
          (Real.exp_le_one_iff.mpr ?_))
        have : 0 ≤ (n : ℝ) * a * θ ^ 2 / (a ^ 2 + θ ^ 2) := by positivity
        rw [neg_mul, neg_mul, neg_div]; linarith)
      hRQ_err hG_4a
    have h1 := (le_abs_self _).trans hab
    have h2 : a ^ 2 * Real.exp (-(116 / 100 : ℝ) / a) ≤
        (1 / 1000000) * ((1000 / 1215) * Sq) := by
      have hm := mul_le_mul_of_nonneg_left heq_eta (sq_nonneg a)
      rw [show a ^ 2 * ((1 / 1000000 : ℝ) * Real.sqrt a) =
        (1 / 1000000) * (a ^ 2 * Real.sqrt a) by ring] at hm
      exact hm.trans (mul_le_mul_of_nonneg_left ha52_le (by norm_num))
    linarith [hSq_pos]
  have hZ6 : ∫ θ in (4 * a)..Real.pi, fq θ ≤ (30 / 1000) * Sq := by
    have hFQ0 : ‖FQ 0‖ ≤ 6 / 5 := by
      rw [hFQ_eq 0, norm_mul]
      have hF00 : ‖F0 0‖ ≤ 1002 / 1000 := by
        dsimp only [F0, A, φ]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
          zero_div, zero_add, Complex.ofReal_zero, Complex.exp_zero, mul_one]
        rw [Complex.norm_of_nonneg (Real.exp_pos _).le]; exact hea24
      have hRQ0 : ‖RQ 0‖ ≤ 11 / 10 := by
        have h1 := (hRQ_err 0 ⟨le_rfl, by linarith⟩).trans
          (mul_le_mul_of_nonneg_left heq_sm (by norm_num))
        have h3 := norm_sub_norm_le (RQ 0) 1
        rw [norm_one] at h3; linarith
      nlinarith [norm_nonneg (RQ 0)]
    exact qNat_minor_le hsn_pos hsn_ge ha_pos ha_le h4a_le_pi rfl ha52_le
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hfq_cont hFQ0 hea_num heq_z6
  have hmaj : ∫ θ in (0 : ℝ)..(4 * a), f0 θ ≤ -(71 / 1000) * Sq :=
    qNat_major_le hn_pos hn_real hsn_pos cq_bounds hcq2_lo rfl ha_pos ha_le
      hna2_cq hsna_ge hsa_le hσ_pos hσ_sq hσ_le hSq_pos rfl hσ_div_sn ha52_le
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hf0_cont hf0_eq hea_num hA_le
      hgap_lo hgap_hi hG_le hG_4a heq_z3 heq_z4 heq_z5
  rw [hmain_split]; linarith

/-! ### Section 6D: Lower ratio bound for `p(n)` (`n ≥ 640`, separator `c = 27 / 25`) -/

private lemma arctan_bounds_04 {u : ℝ} (hu0 : 0 ≤ u) :
    Real.arctan u ≤ u ∧ (u ≤ 4 → u / 17 ≤ Real.arctan u) := by
  have h1 : Real.arctan u ≤ u := by
    let f : ℝ → ℝ := fun t => t - Real.arctan t
    have hd : ∀ t : ℝ, HasDerivAt f (1 - 1 / (1 + t ^ 2)) t :=
      fun t => (hasDerivAt_id t).sub (Real.hasDerivAt_arctan t)
    have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0 : ℝ))
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).hasDerivWithinAt)
      (fun t _ => sub_nonneg.mpr (by
        rw [one_div]; exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg t])))
    have := hm (Set.mem_Ici.mpr le_rfl) hu0 hu0
    simp [f] at this; linarith
  refine ⟨h1, fun hu4 => ?_⟩
  let g : ℝ → ℝ := fun t => Real.arctan t - t / 17
  have hd : ∀ t : ℝ, HasDerivAt g (1 / (1 + t ^ 2) - 1 / 17) t :=
    fun t => (Real.hasDerivAt_arctan t).sub ((hasDerivAt_id t).div_const 17)
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) 4)
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).hasDerivWithinAt)
    (fun t ht => by
      have ht' := interior_subset ht
      have : 1 + t ^ 2 ≤ 17 := by nlinarith [ht'.1, ht'.2]
      exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) this))
  have := hm ⟨le_rfl, by norm_num⟩ ⟨hu0, hu4⟩ hu0
  simp [g] at this; linarith

private lemma one_sub_I_cpow_half {u : ℝ} :
    ((1 : ℂ) - Complex.I * (u : ℂ)) ^ (1 / 2 : ℂ) =
      (Real.sqrt (Real.sqrt (1 + u ^ 2)) : ℂ) *
        Complex.exp (-Complex.I * ((Real.arctan u / 2 : ℝ) : ℂ)) := by
  set z : ℂ := 1 - Complex.I * (u : ℂ)
  have hre : z.re = 1 := by simp [z]
  have him : z.im = -u := by simp [z]
  have hz0 : z ≠ 0 := fun h => by have := congrArg Complex.re h; simp [hre] at this
  have hnz : ‖z‖ = Real.sqrt (1 + u ^ 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, hre, him]; ring_nf
  have harg : z.arg = -Real.arctan u := by
    have hzeq : (‖z‖ : ℂ) * (Complex.cos ((-Real.arctan u : ℝ) : ℂ) +
        Complex.sin ((-Real.arctan u : ℝ) : ℂ) * Complex.I) = z := by
      have hc : Complex.cos ((-Real.arctan u : ℝ) : ℂ) = ((1 / Real.sqrt (1 + u ^ 2) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_cos, Real.cos_neg, Real.cos_arctan]
      have hs : Complex.sin ((-Real.arctan u : ℝ) : ℂ) =
          ((-(u / Real.sqrt (1 + u ^ 2)) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_sin, Real.sin_neg, Real.sin_arctan]
      rw [hc, hs, hnz]
      have hpos : (Real.sqrt (1 + u ^ 2) : ℝ) ≠ 0 := by positivity
      apply Complex.ext
      · rw [hre, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, mul_one_div, div_self hpos]
      · rw [him, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero,
          mul_neg, mul_div_cancel₀ _ hpos]
    rw [← hzeq]
    exact Complex.arg_mul_cos_add_sin_mul_I (norm_pos_iff.mpr hz0)
      ⟨by linarith [Real.arctan_lt_pi_div_two u, Real.pi_pos],
       by linarith [Real.neg_pi_div_two_lt_arctan u, Real.pi_pos]⟩
  have hlog : Complex.log z = (Real.log ‖z‖ : ℂ) + (z.arg : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.log_re, Complex.log_im]
  rw [cpow_def_of_ne_zero hz0, hlog, hnz, harg, add_mul, Complex.exp_add]
  congr 1
  · have hp : 0 < Real.sqrt (1 + u ^ 2) := by positivity
    rw [show (Real.log (Real.sqrt (1 + u ^ 2)) : ℂ) * (1 / 2 : ℂ) =
      ((Real.log (Real.sqrt (Real.sqrt (1 + u ^ 2))) : ℝ) : ℂ) by
        rw [Real.log_sqrt hp.le]; push_cast; ring,
      ← Complex.ofReal_exp, Real.exp_log (by positivity)]
  · congr 1; push_cast; ring

private lemma genP_modular_eq {b : ℝ} (hb_pos : 0 < b) {n : ℕ}
    (hnb2 : (n : ℝ) * b ^ 2 = Real.pi ^ 2 / 6) (θ : ℝ) :
    let w : ℂ := (b : ℂ) - Complex.I * θ
    (Real.sqrt (2 * Real.pi / b) : ℂ) * (Real.exp (-2 * (n : ℝ) * b) : ℂ) *
      genP (Complex.exp (-w)) * Complex.exp ((n : ℂ) * w) =
    (((Real.sqrt (Real.sqrt (1 + (θ / b) ^ 2)) *
        Real.exp (-(n : ℝ) * b * θ ^ 2 / (b ^ 2 + θ ^ 2) - b / 24) : ℝ) : ℂ) *
      Complex.exp (-Complex.I *
        (((Real.arctan (θ / b) / 2 + (n : ℝ) * θ ^ 3 / (b ^ 2 + θ ^ 2) - θ / 24 : ℝ) : ℂ)))) *
    (genE (Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / w)))⁻¹ := by
  intro w
  set pref : ℝ := Real.sqrt (2 * Real.pi / b)
  have hpref_pos : 0 < pref := by positivity
  have hw : 0 < w.re := by simp [w, hb_pos]
  have hz : ‖Complex.exp (-w)‖ < 1 := by simp [w, Complex.norm_exp, hb_pos]
  rw [genP_eq_inv hz, genE_exp_neg_transform hw]
  have hpr : (pref : ℂ) * (((2 * Real.pi : ℂ) / w) ^ (1 / 2 : ℂ))⁻¹ =
      (Real.sqrt (Real.sqrt (1 + (θ / b) ^ 2)) : ℂ) *
        Complex.exp (-Complex.I * ((Real.arctan (θ / b) / 2 : ℝ) : ℂ)) := by
    have hu_re : 0 < ((1 : ℂ) - Complex.I * ((θ / b : ℝ) : ℂ)).re := by simp
    have hinv_eq : ((2 * Real.pi : ℂ) / w) ^ (1 / 2 : ℂ) =
        (pref : ℂ) * (((1 : ℂ) - Complex.I * ((θ / b : ℝ) : ℂ))⁻¹) ^ (1 / 2 : ℂ) := by
      have hrew : (2 * Real.pi : ℂ) / w =
          ((2 * Real.pi / b : ℝ) : ℂ) * ((1 : ℂ) - Complex.I * ((θ / b : ℝ) : ℂ))⁻¹ := by
        have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb_pos.ne'
        have hwb : w = (b : ℂ) * ((1 : ℂ) - Complex.I * ((θ / b : ℝ) : ℂ)) := by
          dsimp only [w]; push_cast; field_simp
        rw [hwb]; push_cast; field_simp
      have hir : 0 < (((1 : ℂ) - Complex.I * ((θ / b : ℝ) : ℂ))⁻¹).re := by
        rw [Complex.inv_re]
        exact div_pos hu_re (Complex.normSq_pos.mpr fun h => by rw [h] at hu_re; simp at hu_re)
      rw [hrew, cpow_half_mul_pos (by positivity) hir]
    have harg : ((1 : ℂ) - Complex.I * ((θ / b : ℝ) : ℂ)).arg ≠ Real.pi := fun h => by
      linarith [(Complex.arg_eq_pi_iff.mp h).1]
    rw [hinv_eq, Complex.inv_cpow _ _ harg, mul_inv, inv_inv,
      ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hpref_pos.ne'), one_mul,
      one_sub_I_cpow_half]
  have hexp : (Real.exp (-2 * (n : ℝ) * b) : ℂ) *
      (Complex.exp (w / 24 - (Real.pi : ℂ) ^ 2 / (6 * w)))⁻¹ * Complex.exp ((n : ℂ) * w) =
      (Real.exp (-(n : ℝ) * b * θ ^ 2 / (b ^ 2 + θ ^ 2) - b / 24) : ℂ) *
        Complex.exp (-Complex.I * (((n : ℝ) * θ ^ 3 / (b ^ 2 + θ ^ 2) - θ / 24 : ℝ) : ℂ)) := by
    rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_neg, ← Complex.exp_add,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hnb2C : (Real.pi : ℂ) ^ 2 / 6 = (n : ℂ) * (b : ℂ) ^ 2 := by exact_mod_cast hnb2.symm
    have hsad := saddle_exponent_eq hb_pos n (θ := θ); dsimp only at hsad
    have hcomb : -2 * (n : ℂ) * (b : ℂ) + -(w / 24 - (Real.pi : ℂ) ^ 2 / (6 * w)) +
        (n : ℂ) * w =
        -w / 24 + ((n : ℂ) * (b : ℂ) ^ 2 / w + (n : ℂ) * w - 2 * (n : ℂ) * (b : ℂ)) := by
      rw [show (Real.pi : ℂ) ^ 2 / (6 * w) = ((Real.pi : ℂ) ^ 2 / 6) / w by ring, hnb2C]; ring
    push_cast; rw [hcomb, hsad]; dsimp only [w]; push_cast; ring
  calc _ = ((pref : ℂ) * (((2 * Real.pi : ℂ) / w) ^ (1 / 2 : ℂ))⁻¹) *
        ((Real.exp (-2 * (n : ℝ) * b) : ℂ) *
          (Complex.exp (w / 24 - (Real.pi : ℂ) ^ 2 / (6 * w)))⁻¹ * Complex.exp ((n : ℂ) * w)) *
        (genE (Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / w)))⁻¹ := by simp only [mul_inv]; ring
    _ = _ := by
        rw [hpr, hexp, Complex.ofReal_mul]
        set c1 := (Real.sqrt (Real.sqrt (1 + (θ / b) ^ 2)) : ℂ)
        set c2 := (Real.exp (-(n : ℝ) * b * θ ^ 2 / (b ^ 2 + θ ^ 2) - b / 24) : ℂ)
        rw [show c1 * Complex.exp (-Complex.I * ((Real.arctan (θ / b) / 2 : ℝ) : ℂ)) *
            (c2 * Complex.exp (-Complex.I * (((n : ℝ) * θ ^ 3 / (b ^ 2 + θ ^ 2) - θ /
              24 : ℝ) : ℂ))) =
            c1 * c2 * (Complex.exp (-Complex.I * ((Real.arctan (θ / b) / 2 : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * (((n : ℝ) * θ ^ 3 / (b ^ 2 + θ ^ 2) - θ / 24 : ℝ) : ℂ)))
            by ring, ← Complex.exp_add]
        congr 3; push_cast; ring

private lemma pNat_cos_12 {n : ℕ} {sn cp b σ Sp γ : ℝ} {r4 Ap ψ fcos : ℝ → ℝ}
    (hn_pos : (0 : ℝ) < (n : ℝ)) (hn_real : (640 : ℝ) ≤ (n : ℝ))
    (hsn_pos : 0 < sn) (hcp_hi : cp < 12826 / 10000) (hb_eq : b = cp / sn)
    (hb_pos : 0 < b) (hb_le : b ≤ 51 / 1000)
    (hsnb_ge : (569 / 100 : ℝ) ≤ Real.sqrt ((n : ℝ) * b))
    (hσ_pos : 0 < σ) (hσ_sq : σ ^ 2 = b / (n : ℝ)) (hσ_le : σ ≤ 176 / 1000 * b)
    (hSp_pos : 0 < Sp) (hσ_div_sn : σ / sn = Sp)
    (hAp_def : ∀ θ, Ap θ = r4 θ * Real.exp (-(n : ℝ) * b * θ ^ 2 / (b ^ 2 + θ ^ 2) - b / 24))
    (hAp_nn : ∀ θ, 0 ≤ Ap θ)
    (hψ_def : ∀ θ, ψ θ = Real.arctan (θ / b) / 2 + (n : ℝ) * θ ^ 3 / (b ^ 2 + θ ^ 2) - θ / 24)
    (hfcos_def : ∀ θ, fcos θ = Ap θ * ((Real.exp b * Real.cos θ - γ) * Real.cos (ψ θ)))
    (hfcos_c : Continuous fcos) (hr4_ge1 : ∀ θ, 1 ≤ r4 θ)
    (heb_num : Real.exp b ≤ 1054 / 1000) (heb24_ge : (997 / 1000 : ℝ) ≤ Real.exp (-b / 24))
    (hgap_lo : (2025 / 10000 : ℝ) / sn ≤ Real.exp b - γ) :
    (142 / 1000) * Sp ≤
      (∫ θ in (0 : ℝ)..((6 / 5) * σ), fcos θ) +
      (∫ θ in ((6 / 5) * σ)..((19 / 10) * σ), fcos θ) := by
  -- Phase bound for `ψ` on `[0, 4*b]`: `0 ≤ ψ θ ≤ θ / (2*b) + n * θ^3 / b^2`.
  have hψ_bd : ∀ θ ∈ Set.Icc (0 : ℝ) (4 * b),
      0 ≤ ψ θ ∧ ψ θ ≤ θ / (2 * b) + (n : ℝ) * θ ^ 3 / b ^ 2 := fun θ hθ => by
    have hu0 : 0 ≤ θ / b := div_nonneg hθ.1 hb_pos.le
    have hu4 : θ / b ≤ 4 := (div_le_iff₀ hb_pos).mpr hθ.2
    obtain ⟨ha1, ha2⟩ := arctan_bounds_04 hu0
    refine ⟨?_, ?_⟩
    · have h17 := ha2 hu4
      have : θ / 24 ≤ (θ / b) / 34 := by
        rw [div_div]; exact div_le_div_of_nonneg_left hθ.1 (by positivity) (by linarith)
      have hnn : 0 ≤ (n : ℝ) * θ ^ 3 / (b ^ 2 + θ ^ 2) := by
        have := hθ.1; positivity
      rw [hψ_def]; linarith
    · have h1 : (n : ℝ) * θ ^ 3 / (b ^ 2 + θ ^ 2) ≤ (n : ℝ) * θ ^ 3 / b ^ 2 := by
        rcases eq_or_lt_of_le hθ.1 with rfl | hp
        · simp
        · exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hb_pos)
            (by linarith [sq_nonneg θ])
      have : Real.arctan (θ / b) / 2 ≤ θ / (2 * b) := by
        rw [show θ / (2 * b) = (θ / b) / 2 by ring]; linarith
      rw [hψ_def]; linarith [hθ.1]
  have hψ_c : ∀ {θ c : ℝ}, 0 ≤ θ → θ ≤ c * σ → 0 ≤ c → c * σ ≤ 4 * b →
      0 ≤ ψ θ ∧ ψ θ ≤ (c / 2 + c ^ 3) / (569 / 100) := fun {θ c} hθ0 hθc hc0 hc4 => by
    obtain ⟨h0, h1⟩ := hψ_bd θ ⟨hθ0, hθc.trans hc4⟩
    refine ⟨h0, h1.trans ?_⟩
    have hσ_eq : σ = b / Real.sqrt ((n : ℝ) * b) := by
      rw [eq_div_iff (by positivity)]
      calc σ * Real.sqrt ((n : ℝ) * b)
          = Real.sqrt (σ ^ 2 * ((n : ℝ) * b)) := by
            rw [Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ_pos.le]
        _ = b := by
            rw [hσ_sq, show b / (n : ℝ) * ((n : ℝ) * b) = b ^ 2 by field_simp,
              Real.sqrt_sq hb_pos.le]
    have ht1 : θ / (2 * b) ≤ (c / 2) / Real.sqrt ((n : ℝ) * b) := by
      calc θ / (2 * b) ≤ (c * σ) / (2 * b) := div_le_div_of_nonneg_right hθc (by positivity)
        _ = (c / 2) / Real.sqrt ((n : ℝ) * b) := by rw [hσ_eq]; field_simp
    have ht2 : (n : ℝ) * θ ^ 3 / b ^ 2 ≤ c ^ 3 / Real.sqrt ((n : ℝ) * b) := by
      calc (n : ℝ) * θ ^ 3 / b ^ 2
          ≤ (n : ℝ) * (c * σ) ^ 3 / b ^ 2 := div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hθ0 hθc 3) hn_pos.le) (sq_nonneg b)
        _ = c ^ 3 / Real.sqrt ((n : ℝ) * b) := by
            rw [mul_pow, show σ ^ 3 = σ ^ 2 * σ by ring, hσ_sq, hσ_eq]; field_simp
    refine (add_le_add ht1 ht2).trans ?_
    rw [← add_div]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hsnb_ge
  -- Cosine Zone 1 `[0, 1.2*σ]`: `≥ (142 / 1000) * Sp`.
  have hC1 : (142 / 1000) * Sp ≤ ∫ θ in (0 : ℝ)..((6 / 5) * σ), fcos θ := by
    have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) ((6 / 5) * σ),
        ((997 / 1000) * (91 / 100) * ((1 / 5) / sn)) * Real.exp (-(θ ^ 2 / σ ^ 2)) ≤ fcos θ :=
      fun θ hθ => by
        rw [hfcos_def θ]
        obtain ⟨hψ0, hψ1⟩ := hψ_c hθ.1 hθ.2 (by norm_num) (by linarith)
        have hψ_ub : ψ θ ≤ 41 / 100 := by linarith
        have hcosψ : 91 / 100 ≤ Real.cos (ψ θ) := by
          have := one_sub_half_sq_le_cos (ψ θ)
          nlinarith [sq_le_sq' (show -(41 / 100 : ℝ) ≤ ψ θ by linarith) hψ_ub]
        have hc_lo : (1 / 5 : ℝ) / sn ≤ Real.exp b * Real.cos θ - γ := by
          have hc := one_sub_half_sq_le_cos θ
          have h1 : Real.exp b - γ - Real.exp b * (θ ^ 2 / 2) ≤ Real.exp b * Real.cos θ - γ := by
            nlinarith [Real.exp_pos b]
          have hθ2 : θ ^ 2 ≤ (6 / 5) ^ 2 * (12826 / 10000 / 640) / sn := by
            have : θ ^ 2 ≤ (6 / 5) ^ 2 * σ ^ 2 := by
              rw [← mul_pow]; exact sq_le_sq' (by linarith [hθ.1]) hθ.2
            have hbn : b / (n : ℝ) ≤ (12826 / 10000 / 640) / sn := by
              rw [hb_eq, show cp / sn / (n : ℝ) = (cp / (n : ℝ)) / sn by ring]
              refine div_le_div_of_nonneg_right ?_ hsn_pos.le
              rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith
            rw [hσ_sq] at this
            exact this.trans (by
              rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hbn (by norm_num))
          have hsub : Real.exp b * (θ ^ 2 / 2) ≤ (25 / 10000) / sn := by
            refine (mul_le_mul heb_num (div_le_div_of_nonneg_right hθ2 zero_le_two)
              (by positivity) (by norm_num)).trans ?_
            rw [show (1054 / 1000) * ((6 / 5) ^ 2 * (12826 / 10000 / 640) / sn / 2) =
              ((1054 / 1000) * ((6 / 5) ^ 2 * (12826 / 10000 / 640)) / 2) / sn by ring]
            exact div_le_div_of_nonneg_right (by norm_num) hsn_pos.le
          have : (1 / 5 : ℝ) / sn = (2025 / 10000) / sn - (25 / 10000) / sn := by ring
          linarith
        have hAp_ge : (997 / 1000) * Real.exp (-(θ ^ 2 / σ ^ 2)) ≤ Ap θ := by
          have he1 : Real.exp (-(θ ^ 2 / σ ^ 2)) ≤
              Real.exp (-(n : ℝ) * b * θ ^ 2 / (b ^ 2 + θ ^ 2)) := by
            refine Real.exp_le_exp.mpr ?_
            have : (n : ℝ) * b * θ ^ 2 / (b ^ 2 + θ ^ 2) ≤ (n : ℝ) * b * θ ^ 2 / b ^ 2 := by
              rcases eq_or_lt_of_le hθ.1 with rfl | hp
              · simp
              · exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hb_pos)
                  (by linarith [sq_nonneg θ])
            rw [show (n : ℝ) * b * θ ^ 2 / b ^ 2 = θ ^ 2 / σ ^ 2 by rw [hσ_sq]; field_simp] at this
            rw [neg_mul, neg_mul, neg_div]; linarith
          calc (997 / 1000) * Real.exp (-(θ ^ 2 / σ ^ 2))
              ≤ 1 * (Real.exp (-(n : ℝ) * b * θ ^ 2 / (b ^ 2 + θ ^ 2)) * Real.exp (-(b / 24))) := by
                rw [one_mul, mul_comm (997 / 1000), show -(b / 24) = -b / 24 by ring]
                exact mul_le_mul he1 heb24_ge (by positivity) (by positivity)
            _ ≤ Ap θ := by
                rw [hAp_def θ, sub_eq_add_neg, Real.exp_add, ← neg_div]
                exact mul_le_mul_of_nonneg_right (hr4_ge1 θ) (by positivity)
        calc ((997 / 1000) * (91 / 100) * ((1 / 5) / sn)) * Real.exp (-(θ ^ 2 / σ ^ 2))
            = ((997 / 1000) * Real.exp (-(θ ^ 2 / σ ^ 2))) * (((1 / 5) / sn) * (91 / 100)) := by
              ring
          _ ≤ Ap θ * ((Real.exp b * Real.cos θ - γ) * Real.cos (ψ θ)) :=
              mul_le_mul hAp_ge (mul_le_mul hc_lo hcosψ (by norm_num)
                (le_trans (by positivity) hc_lo)) (by positivity)
                (hAp_nn θ)
    have hcg : Continuous (fun θ : ℝ =>
        ((997 / 1000) * (91 / 100) * ((1 / 5) / sn)) * Real.exp (-(θ ^ 2 / σ ^ 2))) :=
      continuous_const.mul (Real.continuous_exp.comp (((continuous_pow 2).div_const _).neg))
    have hint : ∫ θ in (0 : ℝ)..((6 / 5) * σ),
          ((997 / 1000) * (91 / 100) * ((1 / 5) / sn)) * Real.exp (-(θ ^ 2 / σ ^ 2)) ≤
        ∫ θ in (0 : ℝ)..((6 / 5) * σ), fcos θ :=
      intervalIntegral.integral_mono_on (by positivity)
        (hcg.intervalIntegrable _ _) (hfcos_c.intervalIntegrable _ _) hpt
    rw [intervalIntegral.integral_const_mul] at hint
    have hg := int_exp_neg_sq_ge σ (6 / 5) hσ_pos (by norm_num)
    have hg' : σ * (787 / 1000) ≤ ∫ t in (0 : ℝ)..((6 / 5) * σ), Real.exp (-(t ^ 2 / σ ^ 2)) :=
      (mul_le_mul_of_nonneg_left (by norm_num) hσ_pos.le).trans hg
    have hm := mul_le_mul_of_nonneg_left hg'
      (show 0 ≤ (997 / 1000) * (91 / 100) * ((1 / 5) / sn) by positivity)
    have hid : ((997 / 1000) * (91 / 100) * ((1 / 5) / sn)) * (σ * (787 / 1000)) =
        ((997 / 1000) * (91 / 100) * (1 / 5) * (787 / 1000)) * Sp := by
      rw [← hσ_div_sn]; ring
    linarith
  -- Cosine Zone 2 `[1.2*σ, 1.9*σ]`: `≥ 0`.
  have hC2 : 0 ≤ ∫ θ in ((6 / 5) * σ)..((19 / 10) * σ), fcos θ := by
    refine intervalIntegral.integral_nonneg (by linarith) fun θ hθ => ?_
    rw [hfcos_def θ]
    obtain ⟨hψ0, hψ1⟩ := hψ_c (by linarith [hθ.1]) hθ.2 (by norm_num) (by linarith)
    have hcosψ : 0 ≤ Real.cos (ψ θ) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [pi_bounds.1], by linarith [pi_bounds.1]⟩
    have hc_pos : 0 ≤ Real.exp b * Real.cos θ - γ := by
      have hc := one_sub_half_sq_le_cos θ
      have hθ2 : θ ^ 2 ≤ (19 / 10) ^ 2 * (12826 / 10000 / 640) / sn := by
        have : θ ^ 2 ≤ (19 / 10) ^ 2 * σ ^ 2 := by
          rw [← mul_pow]; exact sq_le_sq' (by linarith [hθ.1]) hθ.2
        have hbn : b / (n : ℝ) ≤ (12826 / 10000 / 640) / sn := by
          rw [hb_eq, show cp / sn / (n : ℝ) = (cp / (n : ℝ)) / sn by ring]
          refine div_le_div_of_nonneg_right ?_ hsn_pos.le
          rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith
        rw [hσ_sq] at this
        exact this.trans (by
          rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hbn (by norm_num))
      have hsub : Real.exp b * (θ ^ 2 / 2) ≤ (1 / 100) / sn :=
        (mul_le_mul heb_num (div_le_div_of_nonneg_right hθ2 zero_le_two)
          (by positivity) (by norm_num)).trans (by
          rw [show (1054 / 1000) * ((19 / 10) ^ 2 * (12826 / 10000 / 640) / sn / 2) =
            ((1054 / 1000) * ((19 / 10) ^ 2 * (12826 / 10000 / 640)) / 2) / sn by ring]
          exact div_le_div_of_nonneg_right (by norm_num) hsn_pos.le)
      have : (0 : ℝ) ≤ (2025 / 10000) / sn - (1 / 100) / sn := by
        rw [← sub_div]; exact div_nonneg (by norm_num) hsn_pos.le
      nlinarith [Real.exp_pos b]
    exact mul_nonneg (hAp_nn θ) (mul_nonneg hc_pos hcosψ)
  linarith

private lemma pNat_sin_le {n : ℕ} {sn b σ Sp : ℝ} {r4 Ap ψ fsin : ℝ → ℝ}
    (hn_pos : (0 : ℝ) < (n : ℝ)) (hsn_pos : 0 < sn)
    (hsn_sq : sn ^ 2 = (n : ℝ)) (hsn_ge : (2529 / 100 : ℝ) ≤ sn)
    (hb_pos : 0 < b) (hσ_pos : 0 < σ) (hσ_sq : σ ^ 2 = b / (n : ℝ))
    (hσ_le : σ ≤ 176 / 1000 * b) (hSp_pos : 0 < Sp) (hσ_div_sn : σ / sn = Sp)
    (hAp_nn : ∀ θ, 0 ≤ Ap θ)
    (hfsin_def : ∀ θ, fsin θ = Ap θ * (Real.exp b * Real.sin θ * Real.sin (ψ θ)))
    (hfsin_c : Continuous fsin) (heb_num : Real.exp b ≤ 1054 / 1000)
    (hAp_le : ∀ θ, Ap θ ≤ r4 θ * Real.exp (-(n : ℝ) * b * θ ^ 2 / (b ^ 2 + θ ^ 2)))
    (hψ_bd : ∀ θ ∈ Set.Icc (0 : ℝ) (4 * b),
      0 ≤ ψ θ ∧ ψ θ ≤ θ / (2 * b) + (n : ℝ) * θ ^ 3 / b ^ 2)
    (hr4_25 : ∀ θ ∈ Set.Icc (0 : ℝ) ((5 / 2) * σ), r4 θ ≤ 105 / 100)
    (hdec25 : ∀ θ ∈ Set.Icc (0 : ℝ) ((5 / 2) * σ),
      Real.exp (-(n : ℝ) * b * θ ^ 2 / (b ^ 2 + θ ^ 2)) ≤
        Real.exp (-((83 / 100) / σ ^ 2) * θ ^ 2)) :
    ∫ θ in (0 : ℝ)..((5 / 2) * σ), fsin θ ≤ (61 / 1000) * Sp := by
  set k : ℝ := (83 / 100) / σ ^ 2
  have hk : 0 < k := by positivity
  have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) ((5 / 2) * σ),
      fsin θ ≤ ((111 / 100) / (2 * b)) * (θ ^ 2 * Real.exp (-k * θ ^ 2)) +
        ((111 / 100) * (n : ℝ) / b ^ 2) * (θ ^ 4 * Real.exp (-k * θ ^ 2)) := fun θ hθ => by
    rw [hfsin_def θ]
    obtain ⟨hψ0, hψ1⟩ := hψ_bd θ ⟨hθ.1, by linarith [hθ.2, hσ_le, hb_pos]⟩
    have hsθ : |Real.sin θ| ≤ θ := Real.abs_sin_le_abs.trans_eq (abs_of_nonneg hθ.1)
    have hsψ : |Real.sin (ψ θ)| ≤ θ / (2 * b) + (n : ℝ) * θ ^ 3 / b ^ 2 :=
      (Real.abs_sin_le_abs.trans_eq (abs_of_nonneg hψ0)).trans hψ1
    have hAp_s : Ap θ ≤ (105 / 100) * Real.exp (-k * θ ^ 2) :=
      (hAp_le θ).trans (mul_le_mul (hr4_25 θ hθ) (hdec25 θ hθ) (Real.exp_pos _).le (by norm_num))
    calc Ap θ * (Real.exp b * Real.sin θ * Real.sin (ψ θ))
        ≤ Ap θ * (Real.exp b * |Real.sin θ| * |Real.sin (ψ θ)|) := by
          refine mul_le_mul_of_nonneg_left ?_ (hAp_nn θ)
          rw [mul_assoc, mul_assoc, ← abs_mul]
          exact mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos b).le
      _ ≤ ((105 / 100) * Real.exp (-k * θ ^ 2)) *
            ((1054 / 1000) * θ * (θ / (2 * b) + (n : ℝ) * θ ^ 3 / b ^ 2)) :=
          mul_le_mul hAp_s (mul_le_mul (mul_le_mul heb_num hsθ (abs_nonneg _) (by norm_num))
            hsψ (abs_nonneg _) (by linarith [hθ.1])) (by positivity) (by positivity)
      _ ≤ ((111 / 100) * Real.exp (-k * θ ^ 2)) *
            (θ * (θ / (2 * b) + (n : ℝ) * θ ^ 3 / b ^ 2)) := by
          have hnn : 0 ≤ Real.exp (-k * θ ^ 2) *
              (θ * (θ / (2 * b) + (n : ℝ) * θ ^ 3 / b ^ 2)) := by
            have := hθ.1; positivity
          nlinarith
      _ = _ := by ring
  have hc2 : Continuous (fun θ : ℝ => θ ^ 2 * Real.exp (-k * θ ^ 2)) :=
    (continuous_pow 2).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))
  have hc4 : Continuous (fun θ : ℝ => θ ^ 4 * Real.exp (-k * θ ^ 2)) :=
    (continuous_pow 4).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))
  have hint : ∫ θ in (0 : ℝ)..((5 / 2) * σ), fsin θ ≤
      ∫ θ in (0 : ℝ)..((5 / 2) * σ),
        (((111 / 100) / (2 * b)) * (θ ^ 2 * Real.exp (-k * θ ^ 2)) +
         ((111 / 100) * (n : ℝ) / b ^ 2) * (θ ^ 4 * Real.exp (-k * θ ^ 2))) :=
    intervalIntegral.integral_mono_on (by positivity) (hfsin_c.intervalIntegrable _ _)
      (((hc2.const_mul _).add (hc4.const_mul _)).intervalIntegrable _ _) hpt
  rw [intervalIntegral.integral_add ((hc2.const_mul _).intervalIntegrable _ _)
    ((hc4.const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint
  have hspi : Real.sqrt Real.pi ≤ 178 / 100 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 178 / 100)]
    exact Real.sqrt_le_sqrt (pi_bounds.2.le.trans (by norm_num))
  have hsk : Real.sqrt (83 / 100) / σ = Real.sqrt k := by
    simp only [k, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 83 / 100), Real.sqrt_sq hσ_pos.le]
  have hb' : b = σ ^ 2 * sn ^ 2 := by rw [hσ_sq, hsn_sq, div_mul_cancel₀ _ hn_pos.ne']
  have h83_15 : (75 / 100 : ℝ) ≤ (83 / 100) * Real.sqrt (83 / 100) := by
    have : (75 / 83 : ℝ) ≤ Real.sqrt (83 / 100) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 75 / 83)]; exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have h83_25 : (62 / 100 : ℝ) ≤ (83 / 100) ^ 2 * Real.sqrt (83 / 100) := by
    have : (6200 / 6889 : ℝ) ≤ Real.sqrt (83 / 100) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6200 / 6889)]
      exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith
  have hi2 : ((111 / 100) / (2 * b)) * ∫ θ in (0 : ℝ)..((5 / 2) * σ),
      θ ^ 2 * Real.exp (-k * θ ^ 2) ≤
      ((111 / 100) * ((1 / 2) * (178 / 100) / (4 * (75 / 100))) / (2529 / 100)) * Sp := by
    have h1 := mul_le_mul_of_nonneg_left
      (int_sq_exp_neg_sq hk (show 0 ≤ (5 / 2) * σ by positivity))
      (show 0 ≤ (111 / 100) / (2 * b) by positivity)
    have hid : ((111 / 100) / (2 * b)) * (Real.sqrt Real.pi / (4 * k * Real.sqrt k)) =
        ((111 / 100) * ((1 / 2) * Real.sqrt Real.pi /
          (4 * ((83 / 100) * Real.sqrt (83 / 100)))) / sn) * Sp := by
      rw [← hsk, ← hσ_div_sn]; simp only [k]; rw [hb']; field_simp
    rw [hid] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hSp_pos.le)
    refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
      (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hspi (by norm_num))
          (by norm_num) (mul_le_mul_of_nonneg_left h83_15 (by norm_num))) (by norm_num))
      (by norm_num) hsn_ge
  have hi4 : ((111 / 100) * (n : ℝ) / b ^ 2) * ∫ θ in (0 : ℝ)..((5 / 2) * σ),
      θ ^ 4 * Real.exp (-k * θ ^ 2) ≤
      ((111 / 100) * (3 * (178 / 100) / (8 * (62 / 100))) / (2529 / 100)) * Sp := by
    have h1 := mul_le_mul_of_nonneg_left
      (int_fourth_exp_neg_sq hk (show 0 ≤ (5 / 2) * σ by positivity))
      (show 0 ≤ (111 / 100) * (n : ℝ) / b ^ 2 by positivity)
    have hid : ((111 / 100) * (n : ℝ) / b ^ 2) *
        (3 * Real.sqrt Real.pi / (8 * k ^ 2 * Real.sqrt k)) =
        ((111 / 100) * (3 * Real.sqrt Real.pi /
          (8 * ((83 / 100) ^ 2 * Real.sqrt (83 / 100)))) / sn) * Sp := by
      rw [← hsk, ← hσ_div_sn]; simp only [k]; rw [hb', ← hsn_sq]; field_simp
    rw [hid] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hSp_pos.le)
    refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
      (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hspi (by norm_num))
          (by norm_num) (mul_le_mul_of_nonneg_left h83_25 (by norm_num))) (by norm_num))
      (by norm_num) hsn_ge
  linarith

private lemma pNat_cos3_sin {n : ℕ} {sn cp b σ Sp γ : ℝ} {r4 Ap ψ fcos fsin : ℝ → ℝ}
    (hn_pos : (0 : ℝ) < (n : ℝ)) (hn_real : (640 : ℝ) ≤ (n : ℝ))
    (hsn_pos : 0 < sn) (hsn_sq : sn ^ 2 = (n : ℝ)) (hsn_ge : (2529 / 100 : ℝ) ≤ sn)
    (hcp_hi : cp < 12826 / 10000) (hb_eq : b = cp / sn)
    (hb_pos : 0 < b) (hb_le : b ≤ 51 / 1000)
    (hσ_pos : 0 < σ) (hσ_sq : σ ^ 2 = b / (n : ℝ)) (hσ_le : σ ≤ 176 / 1000 * b)
    (hSp_pos : 0 < Sp) (hσ_div_sn : σ / sn = Sp)
    (hAp_nn : ∀ θ, 0 ≤ Ap θ)
    (hψ_def : ∀ θ, ψ θ = Real.arctan (θ / b) / 2 + (n : ℝ) * θ ^ 3 / (b ^ 2 + θ ^ 2) - θ / 24)
    (hfcos_def : ∀ θ, fcos θ = Ap θ * ((Real.exp b * Real.cos θ - γ) * Real.cos (ψ θ)))
    (hfsin_def : ∀ θ, fsin θ = Ap θ * (Real.exp b * Real.sin θ * Real.sin (ψ θ)))
    (hfcos_c : Continuous fcos) (hfsin_c : Continuous fsin)
    (hr4_le : ∀ {θ C : ℝ}, 0 ≤ C → 1 + (θ / b) ^ 2 ≤ C ^ 4 → r4 θ ≤ C)
    (heb_num : Real.exp b ≤ 1054 / 1000)
    (hAp_le : ∀ θ, Ap θ ≤ r4 θ * Real.exp (-(n : ℝ) * b * θ ^ 2 / (b ^ 2 + θ ^ 2)))
    (hgap_lo : (2025 / 10000 : ℝ) / sn ≤ Real.exp b - γ)
    (hgap_hi : Real.exp b - γ ≤ (27 / 100 : ℝ) / sn)
    (hep_c3 : Real.exp (-((83 / 100 : ℝ) * (19 / 10) ^ 2)) ≤ 51 / 1000) :
    -(72 / 1000) * Sp ≤
      (∫ θ in ((19 / 10) * σ)..((5 / 2) * σ), fcos θ) -
      (∫ θ in (0 : ℝ)..((5 / 2) * σ), fsin θ) := by
  have hnorm_bound : ∀ {f : ℝ → ℝ} (hf : Continuous f) {u v C : ℝ} (huv : u ≤ v),
      (∀ t ∈ Set.Icc u v, -f t ≤ C) → -(v - u) * C ≤ ∫ t in u..v, f t :=
    fun {f} hf {u v C} huv h => by
      have := int_le_const (f := fun t => -f t) hf.neg huv h
      rw [intervalIntegral.integral_neg] at this; linarith
  -- Phase bound for `ψ` on `[0, 4*b]`: `0 ≤ ψ θ ≤ θ / (2*b) + n * θ^3 / b^2`.
  have hψ_bd : ∀ θ ∈ Set.Icc (0 : ℝ) (4 * b),
      0 ≤ ψ θ ∧ ψ θ ≤ θ / (2 * b) + (n : ℝ) * θ ^ 3 / b ^ 2 := fun θ hθ => by
    have hu0 : 0 ≤ θ / b := div_nonneg hθ.1 hb_pos.le
    have hu4 : θ / b ≤ 4 := (div_le_iff₀ hb_pos).mpr hθ.2
    obtain ⟨ha1, ha2⟩ := arctan_bounds_04 hu0
    refine ⟨?_, ?_⟩
    · have h17 := ha2 hu4
      have : θ / 24 ≤ (θ / b) / 34 := by
        rw [div_div]; exact div_le_div_of_nonneg_left hθ.1 (by positivity) (by linarith)
      have hnn : 0 ≤ (n : ℝ) * θ ^ 3 / (b ^ 2 + θ ^ 2) := by
        have := hθ.1; positivity
      rw [hψ_def]; linarith
    · have h1 : (n : ℝ) * θ ^ 3 / (b ^ 2 + θ ^ 2) ≤ (n : ℝ) * θ ^ 3 / b ^ 2 := by
        rcases eq_or_lt_of_le hθ.1 with rfl | hp
        · simp
        · exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hb_pos)
            (by linarith [sq_nonneg θ])
      have : Real.arctan (θ / b) / 2 ≤ θ / (2 * b) := by
        rw [show θ / (2 * b) = (θ / b) / 2 by ring]; linarith
      rw [hψ_def]; linarith [hθ.1]
  -- Helper Gaussian decay on `[0, 2.5*σ]`: `exp (-n*b*θ^2/(b^2+θ^2)) ≤ exp (-(83/100)/σ^2 * θ^2)`.
  have hdec25 : ∀ θ ∈ Set.Icc (0 : ℝ) ((5 / 2) * σ),
      Real.exp (-(n : ℝ) * b * θ ^ 2 / (b ^ 2 + θ ^ 2)) ≤
        Real.exp (-((83 / 100) / σ ^ 2) * θ ^ 2) := fun θ hθ => by
    refine Real.exp_le_exp.mpr ?_
    have hθb : θ ≤ (44 / 100) * b := by linarith [hθ.2, hσ_le]
    have hd : b ^ 2 + θ ^ 2 ≤ (100 / 83) * b ^ 2 := by
      nlinarith [sq_le_sq' (show -((44 / 100) * b) ≤ θ by linarith [hθ.1]) hθb]
    have hq : ((83 / 100) / σ ^ 2) * θ ^ 2 ≤ (n : ℝ) * b * θ ^ 2 / (b ^ 2 + θ ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have hid : ((83 / 100) / σ ^ 2) * θ ^ 2 * ((100 / 83) * b ^ 2) = (n : ℝ) * b * θ ^ 2 := by
        rw [hσ_sq]; field_simp
      linarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ ((83 / 100) / σ ^ 2) * θ ^ 2 by positivity)]
    rw [neg_mul, neg_mul, neg_mul, neg_div]; linarith
  have hr4_25 : ∀ θ ∈ Set.Icc (0 : ℝ) ((5 / 2) * σ), r4 θ ≤ 105 / 100 := fun θ hθ =>
    hr4_le (by norm_num) (by
      have h1 : θ / b ≤ 44 / 100 := (div_le_iff₀ hb_pos).mpr (by linarith [hθ.2, hσ_le])
      have h0 : 0 ≤ θ / b := div_nonneg hθ.1 hb_pos.le
      refine (add_le_add_right (pow_le_pow_left₀ h0 h1 2) 1).trans ?_; norm_num)
  -- Cosine Zone 3 `[1.9*σ, 2.5*σ]`: `≥ -(11 / 1000) * Sp`.
  have hC3 : -(11 / 1000) * Sp ≤ ∫ θ in ((19 / 10) * σ)..((5 / 2) * σ), fcos θ := by
    have h1 := hnorm_bound hfcos_c
      (mul_le_mul_of_nonneg_right (by norm_num : (19 / 10 : ℝ) ≤ 5 / 2) hσ_pos.le)
      (C := (6 / 5) * (51 / 1000) * ((28 / 100) / sn)) fun θ hθ => by
        rw [hfcos_def θ]
        have hθ0 : 0 ≤ θ := by linarith [hθ.1]
        have hAp3 : Ap θ ≤ (6 / 5) * (51 / 1000) := by
          refine (hAp_le θ).trans (mul_le_mul ((hr4_25 θ ⟨hθ0, hθ.2⟩).trans (by norm_num)) ?_
            (Real.exp_pos _).le (by norm_num))
          refine (hdec25 θ ⟨hθ0, hθ.2⟩).trans ?_
          have hle : (19 / 10) ^ 2 * σ ^ 2 ≤ θ ^ 2 := by
            rw [← mul_pow]; exact sq_le_sq' (by linarith) hθ.1
          have : -((83 / 100) / σ ^ 2) * θ ^ 2 ≤ -((83 / 100) * (19 / 10) ^ 2) := by
            have := mul_le_mul_of_nonneg_left hle (show 0 ≤ (83 / 100) / σ ^ 2 by positivity)
            have hid : ((83 / 100) / σ ^ 2) * ((19 / 10) ^ 2 * σ ^ 2) =
                (83 / 100) * (19 / 10) ^ 2 := by field_simp
            linarith
          exact (Real.exp_le_exp.mpr this).trans hep_c3
        have hbr : |Real.exp b * Real.cos θ - γ| ≤ (28 / 100) / sn := by
          rw [abs_le]; constructor
          · have hc := one_sub_half_sq_le_cos θ
            have hθ2 : θ ^ 2 ≤ (5 / 2) ^ 2 * (12826 / 10000 / 640) / sn := by
              have : θ ^ 2 ≤ (5 / 2) ^ 2 * σ ^ 2 := by
                rw [← mul_pow]; exact sq_le_sq' (by linarith) hθ.2
              have hbn : b / (n : ℝ) ≤ (12826 / 10000 / 640) / sn := by
                rw [hb_eq, show cp / sn / (n : ℝ) = (cp / (n : ℝ)) / sn by ring]
                refine div_le_div_of_nonneg_right ?_ hsn_pos.le
                rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith
              rw [hσ_sq] at this
              exact this.trans (by
                rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hbn (by norm_num))
            have hsub : Real.exp b * (θ ^ 2 / 2) ≤ (1 / 100) / sn :=
              (mul_le_mul heb_num (div_le_div_of_nonneg_right hθ2 zero_le_two)
                (by positivity) (by norm_num)).trans (by
                rw [show (1054 / 1000) * ((5 / 2) ^ 2 * (12826 / 10000 / 640) / sn / 2) =
                  ((1054 / 1000) * ((5 / 2) ^ 2 * (12826 / 10000 / 640)) / 2) / sn by ring]
                exact div_le_div_of_nonneg_right (by norm_num) hsn_pos.le)
            have : -((28 / 100) / sn) ≤ (2025 / 10000) / sn - (1 / 100) / sn := by
              rw [← neg_div, ← sub_div]; exact div_le_div_of_nonneg_right (by norm_num) hsn_pos.le
            nlinarith [Real.exp_pos b]
          · have : Real.exp b * Real.cos θ ≤ Real.exp b :=
              mul_le_of_le_one_right (Real.exp_pos b).le (Real.cos_le_one θ)
            have : (27 / 100 : ℝ) / sn ≤ (28 / 100) / sn :=
              div_le_div_of_nonneg_right (by norm_num) hsn_pos.le
            linarith
        calc -(Ap θ * ((Real.exp b * Real.cos θ - γ) * Real.cos (ψ θ)))
            ≤ |Ap θ * ((Real.exp b * Real.cos θ - γ) * Real.cos (ψ θ))| := neg_le_abs _
          _ = Ap θ * (|Real.exp b * Real.cos θ - γ| * |Real.cos (ψ θ)|) := by
              rw [abs_mul, abs_mul, abs_of_nonneg (hAp_nn θ)]
          _ ≤ _ := mul_le_mul hAp3 ((mul_le_of_le_one_right (abs_nonneg _)
              (Real.abs_cos_le_one _)).trans hbr) (by positivity) (by norm_num)
    have hid : -((5 / 2) * σ - (19 / 10) * σ) * ((6 / 5) * (51 / 1000) * ((28 / 100) / sn)) =
        -((3 / 5) * (6 / 5) * (51 / 1000) * (28 / 100)) * Sp := by
      rw [← hσ_div_sn]; ring
    rw [hid] at h1; linarith
  have hSin : ∫ θ in (0 : ℝ)..((5 / 2) * σ), fsin θ ≤ (61 / 1000) * Sp :=
    pNat_sin_le hn_pos hsn_pos hsn_sq hsn_ge hb_pos hσ_pos hσ_sq hσ_le hSp_pos hσ_div_sn
      hAp_nn hfsin_def hfsin_c heb_num hAp_le hψ_bd hr4_25 hdec25
  linarith

private lemma pNat_core_ge {n : ℕ} {sn cp b σ Sp γ : ℝ} {r4 Ap ψ fcos fsin : ℝ → ℝ}
    (hn_pos : (0 : ℝ) < (n : ℝ)) (hn_real : (640 : ℝ) ≤ (n : ℝ))
    (hsn_pos : 0 < sn) (hsn_sq : sn ^ 2 = (n : ℝ)) (hsn_ge : (2529 / 100 : ℝ) ≤ sn)
    (hcp_hi : cp < 12826 / 10000) (hb_eq : b = cp / sn)
    (hb_pos : 0 < b) (hb_le : b ≤ 51 / 1000)
    (hsnb_ge : (569 / 100 : ℝ) ≤ Real.sqrt ((n : ℝ) * b))
    (hσ_pos : 0 < σ) (hσ_sq : σ ^ 2 = b / (n : ℝ)) (hσ_le : σ ≤ 176 / 1000 * b)
    (hSp_pos : 0 < Sp) (hσ_div_sn : σ / sn = Sp)
    (hAp_def : ∀ θ, Ap θ = r4 θ * Real.exp (-(n : ℝ) * b * θ ^ 2 / (b ^ 2 + θ ^ 2) - b / 24))
    (hAp_nn : ∀ θ, 0 ≤ Ap θ)
    (hψ_def : ∀ θ, ψ θ = Real.arctan (θ / b) / 2 + (n : ℝ) * θ ^ 3 / (b ^ 2 + θ ^ 2) - θ / 24)
    (hfcos_def : ∀ θ, fcos θ = Ap θ * ((Real.exp b * Real.cos θ - γ) * Real.cos (ψ θ)))
    (hfsin_def : ∀ θ, fsin θ = Ap θ * (Real.exp b * Real.sin θ * Real.sin (ψ θ)))
    (hfcos_c : Continuous fcos) (hfsin_c : Continuous fsin)
    (hr4_ge1 : ∀ θ, 1 ≤ r4 θ)
    (hr4_le : ∀ {θ C : ℝ}, 0 ≤ C → 1 + (θ / b) ^ 2 ≤ C ^ 4 → r4 θ ≤ C)
    (heb_num : Real.exp b ≤ 1054 / 1000) (heb24_ge : (997 / 1000 : ℝ) ≤ Real.exp (-b / 24))
    (hAp_le : ∀ θ, Ap θ ≤ r4 θ * Real.exp (-(n : ℝ) * b * θ ^ 2 / (b ^ 2 + θ ^ 2)))
    (hgap_lo : (2025 / 10000 : ℝ) / sn ≤ Real.exp b - γ)
    (hgap_hi : Real.exp b - γ ≤ (27 / 100 : ℝ) / sn)
    (hep_c3 : Real.exp (-((83 / 100 : ℝ) * (19 / 10) ^ 2)) ≤ 51 / 1000) :
    (70 / 1000) * Sp ≤
      (∫ θ in (0 : ℝ)..((6 / 5) * σ), fcos θ) +
      (∫ θ in ((6 / 5) * σ)..((19 / 10) * σ), fcos θ) +
      (∫ θ in ((19 / 10) * σ)..((5 / 2) * σ), fcos θ) -
      (∫ θ in (0 : ℝ)..((5 / 2) * σ), fsin θ) := by
  have h12 := pNat_cos_12 hn_pos hn_real hsn_pos hcp_hi hb_eq hb_pos hb_le hsnb_ge
    hσ_pos hσ_sq hσ_le hSp_pos hσ_div_sn hAp_def hAp_nn hψ_def hfcos_def
    hfcos_c hr4_ge1 heb_num heb24_ge hgap_lo
  have h3s := pNat_cos3_sin hn_pos hn_real hsn_pos hsn_sq hsn_ge hcp_hi hb_eq hb_pos hb_le
    hσ_pos hσ_sq hσ_le hSp_pos hσ_div_sn hAp_nn hψ_def hfcos_def hfsin_def
    hfcos_c hfsin_c hr4_le heb_num hAp_le hgap_lo hgap_hi hep_c3
  linarith

private lemma pNat_RP_err {b : ℝ} (hb_pos : 0 < b)
    (hep_sm : Real.exp (-(232 / 100 : ℝ) / b) ≤ 1 / 100)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) (4 * b)) :
    ‖(genE (Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / ((b : ℂ) - Complex.I * (θ : ℂ)))))⁻¹ - 1‖ ≤
      5 * Real.exp (-(232 / 100 : ℝ) / b) := by
  let w : ℂ := (b : ℂ) - Complex.I * (θ : ℂ)
  have hd_le : b ^ 2 + θ ^ 2 ≤ 17 * b ^ 2 :=
    (add_le_add_right (pow_le_pow_left₀ hθ.1 hθ.2 2) _).trans_eq (by ring)
  have hq : ‖Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / w)‖ ≤ Real.exp (-(232 / 100 : ℝ) / b) := by
    rw [Complex.norm_exp, show -4 * (Real.pi : ℂ) ^ 2 / w =
        ((-4 * Real.pi ^ 2 : ℝ) : ℂ) * w⁻¹ by push_cast; ring,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.inv_re,
      show Complex.normSq w = b ^ 2 + θ ^ 2 by simp [w, Complex.normSq_apply]; ring,
      show w.re = b by simp [w]]
    refine Real.exp_le_exp.mpr ?_
    rw [neg_div, show -4 * Real.pi ^ 2 * (b / (b ^ 2 + θ ^ 2)) =
      -(4 * Real.pi ^ 2 * b / (b ^ 2 + θ ^ 2)) by ring, neg_le_neg_iff,
      div_le_div_iff₀ hb_pos (by positivity)]
    have : (986 / 100 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [pi_bounds.1]
    nlinarith [sq_pos_of_pos hb_pos]
  have he := (norm_genE_sub_one_le (hq.trans (by linarith))).trans
    (mul_le_mul_of_nonneg_left hq (by norm_num))
  have hlo : (4 / 5 : ℝ) ≤ ‖genE (Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / w))‖ := by
    have := norm_sub_norm_le (1 : ℂ) (genE (Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / w)))
    rw [norm_one, norm_sub_rev] at this; linarith
  have hnz : genE (Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / w)) ≠ 0 :=
    norm_pos_iff.mp (by linarith)
  change ‖(genE (Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / w)))⁻¹ - 1‖ ≤ _
  rw [inv_eq_one_div, div_sub_one hnz, norm_div, norm_sub_rev, div_le_iff₀ (by linarith)]
  have hm := mul_le_mul_of_nonneg_left hlo
    (show 0 ≤ 5 * Real.exp (-(232 / 100 : ℝ) / b) by positivity)
  linarith

private lemma pNat_z45_ge {n : ℕ} {sn b σ Sp : ℝ} {r4 Ap f0 : ℝ → ℝ} {F0 G : ℝ → ℂ}
    (hsn_pos : 0 < sn) (hb_pos : 0 < b) (hsb_le : Real.sqrt b ≤ 226 / 1000)
    (hnb2_lo : (16448 / 10000 : ℝ) ≤ (n : ℝ) * b ^ 2)
    (hσ_pos : 0 < σ) (hσ_sq : σ ^ 2 = b / (n : ℝ)) (hσ_le : σ ≤ 176 / 1000 * b)
    (hSp_pos : 0 < Sp) (hσ_div_sn : σ / sn = Sp) (hSp_eq : Real.sqrt b / (n : ℝ) = Sp)
    (hb52_le : b ^ 2 * Real.sqrt b ≤ (1000 / 607 : ℝ) * Sp)
    (hf0_def : ∀ θ, f0 θ = (F0 θ * G θ).re) (hf0_c : Continuous f0)
    (hnorm_F0 : ∀ θ, ‖F0 θ‖ = Ap θ)
    (hr4_le : ∀ {θ C : ℝ}, 0 ≤ C → 1 + (θ / b) ^ 2 ≤ C ^ 4 → r4 θ ≤ C)
    (hAp_le : ∀ θ, Ap θ ≤ r4 θ * Real.exp (-(n : ℝ) * b * θ ^ 2 / (b ^ 2 + θ ^ 2)))
    (hG_le : ∀ θ, 0 ≤ θ → ‖G θ‖ ≤ (27 / 100) / sn + (106 / 100) * θ)
    (hG_4b : ∀ θ ∈ Set.Icc (0 : ℝ) (4 * b), ‖G θ‖ ≤ 6 * b)
    (hep_z4 : Real.exp (-((67 / 100 : ℝ) * (5 / 2) ^ 2)) ≤ 16 / 1000)
    (hep_z5 : Real.exp (-(54 / 100 : ℝ) / b) ≤ (163 / 1000000) * Real.sqrt b) :
    -(17 / 1000) * Sp ≤
      (∫ θ in ((5 / 2) * σ)..((7 / 10) * b), f0 θ) +
      (∫ θ in ((7 / 10) * b)..(4 * b), f0 θ) := by
  have hZ4 : -(5 / 1000) * Sp ≤ ∫ θ in ((5 / 2) * σ)..((7 / 10) * b), f0 θ := by
    have hab : (5 / 2) * σ ≤ (7 / 10) * b := by linarith
    set k : ℝ := (67 / 100) / σ ^ 2
    have hk : 0 < k := by positivity
    have hpt : ∀ θ ∈ Set.Icc ((5 / 2) * σ) ((7 / 10) * b), -f0 θ ≤
        ((111 / 100) * ((27 / 100) / sn)) * Real.exp (-k * θ ^ 2) +
        ((111 / 100) * (106 / 100)) * (θ * Real.exp (-k * θ ^ 2)) := fun θ hθ => by
      have hθ0 : 0 ≤ θ := by linarith [hθ.1]
      rw [hf0_def θ, show -(F0 θ * G θ).re = (-(F0 θ * G θ)).re from (Complex.neg_re _).symm]
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_neg, norm_mul, hnorm_F0]
      have hr4_4 : r4 θ ≤ 111 / 100 := hr4_le (by norm_num) (by
        have h1 : θ / b ≤ 7 / 10 := (div_le_iff₀ hb_pos).mpr hθ.2
        have h0 : 0 ≤ θ / b := div_nonneg hθ0 hb_pos.le
        have := sq_le_sq' (show -(7 / 10 : ℝ) ≤ θ / b by linarith) h1; linarith)
      have hdec4 : Real.exp (-(n : ℝ) * b * θ ^ 2 / (b ^ 2 + θ ^ 2)) ≤
          Real.exp (-k * θ ^ 2) := by
        refine Real.exp_le_exp.mpr ?_
        have hd : b ^ 2 + θ ^ 2 ≤ (100 / 67) * b ^ 2 := by
          have h1 := sq_le_sq' (show -((7 / 10) * b) ≤ θ by linarith) hθ.2
          have h2 := mul_le_mul_of_nonneg_right
            (show (1 : ℝ) + (7 / 10) ^ 2 ≤ 100 / 67 by norm_num) (sq_nonneg b)
          linarith
        have hq : k * θ ^ 2 ≤ (n : ℝ) * b * θ ^ 2 / (b ^ 2 + θ ^ 2) := by
          rw [le_div_iff₀ (by positivity)]
          have hid : k * θ ^ 2 * ((100 / 67) * b ^ 2) = (n : ℝ) * b * θ ^ 2 := by
            simp only [k, hσ_sq]; field_simp
          linarith [mul_le_mul_of_nonneg_left hd (mul_nonneg hk.le (sq_nonneg θ))]
        rw [neg_mul, neg_mul, neg_mul, neg_div]; linarith
      calc Ap θ * ‖G θ‖
          ≤ ((111 / 100) * Real.exp (-k * θ ^ 2)) * ((27 / 100) / sn + (106 / 100) * θ) :=
            mul_le_mul ((hAp_le θ).trans (mul_le_mul hr4_4 hdec4 (Real.exp_pos _).le (by norm_num)))
              (hG_le θ hθ0) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have hc1 : Continuous (fun θ : ℝ => Real.exp (-k * θ ^ 2)) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))
    have hc2 : Continuous (fun θ : ℝ => θ * Real.exp (-k * θ ^ 2)) := continuous_id.mul hc1
    have hfn : Continuous (fun θ : ℝ => -f0 θ) := hf0_c.neg
    have hint : ∫ θ in ((5 / 2) * σ)..((7 / 10) * b), -f0 θ ≤
        ∫ θ in ((5 / 2) * σ)..((7 / 10) * b),
          (((111 / 100) * ((27 / 100) / sn)) * Real.exp (-k * θ ^ 2) +
           ((111 / 100) * (106 / 100)) * (θ * Real.exp (-k * θ ^ 2))) :=
      intervalIntegral.integral_mono_on hab (hfn.intervalIntegrable _ _)
        (((hc1.const_mul _).add (hc2.const_mul _)).intervalIntegrable _ _) hpt
    rw [intervalIntegral.integral_neg,
      intervalIntegral.integral_add ((hc1.const_mul _).intervalIntegrable _ _)
        ((hc2.const_mul _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint
    have hexp_t : Real.exp (-k * ((5 / 2) * σ) ^ 2) ≤ 16 / 1000 := by
      rw [show -k * ((5 / 2) * σ) ^ 2 = -((67 / 100) * (5 / 2) ^ 2) by simp only [k]; field_simp]
      exact hep_z4
    have hb1 : (∫ t in ((5 / 2) * σ)..((7 / 10) * b), Real.exp (-k * t ^ 2)) ≤
        (16 / 1000) / (2 * (67 / 100) * (5 / 2)) * σ :=
      (int_tail_exp_neg_sq hk (by positivity) hab).trans (by
        rw [show 2 * k * ((5 / 2) * σ) = (2 * (67 / 100) * (5 / 2)) / σ by
          simp only [k]; field_simp,
          show Real.exp (-k * ((5 / 2) * σ) ^ 2) / ((2 * (67 / 100) * (5 / 2)) / σ) =
            Real.exp (-k * ((5 / 2) * σ) ^ 2) / (2 * (67 / 100) * (5 / 2)) * σ by
            rw [div_div_eq_mul_div, mul_div_right_comm]]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hexp_t (by norm_num))
          hσ_pos.le)
    have hb2 : (∫ t in ((5 / 2) * σ)..((7 / 10) * b), t * Real.exp (-k * t ^ 2)) ≤
        (16 / 1000) / (2 * (67 / 100)) * ((226 / 1000) * Sp) :=
      (int_tail_mul_exp_neg_sq hk).trans (by
        rw [show Real.exp (-k * ((5 / 2) * σ) ^ 2) / (2 * k) =
          (Real.exp (-k * ((5 / 2) * σ) ^ 2) / (2 * (67 / 100))) * σ ^ 2 by
            simp only [k]; field_simp]
        have hσ2 : σ ^ 2 ≤ (226 / 1000) * Sp := by
          rw [hσ_sq, show b = Real.sqrt b * Real.sqrt b from (Real.mul_self_sqrt hb_pos.le).symm,
            mul_div_assoc, hSp_eq]
          exact mul_le_mul_of_nonneg_right hsb_le hSp_pos.le
        exact mul_le_mul (div_le_div_of_nonneg_right hexp_t (by norm_num)) hσ2
          (sq_nonneg σ) (by norm_num))
    have hm1 := mul_le_mul_of_nonneg_left hb1
      (show 0 ≤ (111 / 100) * ((27 / 100) / sn) by positivity)
    have hm2 := mul_le_mul_of_nonneg_left hb2
      (show (0 : ℝ) ≤ (111 / 100) * (106 / 100) by norm_num)
    have hid : (111 / 100) * ((27 / 100) / sn) * ((16 / 1000) / (2 * (67 / 100) * (5 / 2)) * σ) =
        ((111 / 100) * (27 / 100) * ((16 / 1000) / (2 * (67 / 100) * (5 / 2)))) * Sp := by
      rw [← hσ_div_sn]; ring
    linarith
  have hZ5 : -(12 / 1000) * Sp ≤ ∫ θ in ((7 / 10) * b)..(4 * b), f0 θ := by
    have h1 := int_le_const (f := fun t => -f0 t) hf0_c.neg (show (7 / 10) * b ≤ 4 * b by linarith)
      (C := (21 / 10) * Real.exp (-(54 / 100 : ℝ) / b) * (6 * b)) fun θ hθ => by
        have hθ0 : 0 ≤ θ := by linarith [hθ.1]
        rw [hf0_def θ, show -(F0 θ * G θ).re = (-(F0 θ * G θ)).re from (Complex.neg_re _).symm]
        refine (Complex.re_le_norm _).trans ?_
        rw [norm_neg, norm_mul, hnorm_F0]
        have hr4_21 : r4 θ ≤ 21 / 10 := hr4_le (by norm_num) (by
          have h1 : θ / b ≤ 4 := (div_le_iff₀ hb_pos).mpr hθ.2
          have h0 : 0 ≤ θ / b := div_nonneg hθ0 hb_pos.le
          refine (add_le_add_right (pow_le_pow_left₀ h0 h1 2) 1).trans ?_; norm_num)
        have hdec5 : Real.exp (-(n : ℝ) * b * θ ^ 2 / (b ^ 2 + θ ^ 2)) ≤
            Real.exp (-(54 / 100 : ℝ) / b) := by
          refine Real.exp_le_exp.mpr ?_
          have hθ2 : (49 / 100) * b ^ 2 ≤ θ ^ 2 := by
            have := sq_le_sq' (show -θ ≤ (7 / 10) * b by linarith) hθ.1; linarith
          have hq : (54 / 100 : ℝ) / b ≤ (n : ℝ) * b * θ ^ 2 / (b ^ 2 + θ ^ 2) := by
            rw [div_le_div_iff₀ hb_pos (by positivity),
              show (n : ℝ) * b * θ ^ 2 * b = ((n : ℝ) * b ^ 2) * θ ^ 2 by ring]
            have hm := mul_le_mul_of_nonneg_right hnb2_lo (sq_nonneg θ)
            nlinarith [sq_pos_of_pos hb_pos]
          rw [neg_div, neg_mul, neg_mul, neg_div]; linarith
        exact mul_le_mul ((hAp_le θ).trans (mul_le_mul hr4_21 hdec5 (Real.exp_pos _).le
          (by norm_num))) (hG_4b θ ⟨hθ0, hθ.2⟩) (norm_nonneg _) (by positivity)
    rw [intervalIntegral.integral_neg] at h1
    have h2 : b ^ 2 * Real.exp (-(54 / 100 : ℝ) / b) ≤
        (163 / 1000000) * ((1000 / 607) * Sp) := by
      have hm := mul_le_mul_of_nonneg_left hep_z5 (sq_nonneg b)
      rw [show b ^ 2 * ((163 / 1000000 : ℝ) * Real.sqrt b) =
        (163 / 1000000) * (b ^ 2 * Real.sqrt b) by ring] at hm
      exact hm.trans (mul_le_mul_of_nonneg_left hb52_le (by norm_num))
    have h3 : (4 * b - (7 / 10) * b) *
        ((21 / 10) * Real.exp (-(54 / 100 : ℝ) / b) * (6 * b)) =
        ((33 / 10) * (21 / 10) * 6) * (b ^ 2 * Real.exp (-(54 / 100 : ℝ) / b)) := by ring
    linarith
  linarith

private lemma pNat_minor_ge {n : ℕ} {sn b pref Sp γ : ℝ} {FP G : ℝ → ℂ} {fp : ℝ → ℝ}
    (hsn_pos : 0 < sn) (hsn_ge : (2529 / 100 : ℝ) ≤ sn)
    (hb_pos : 0 < b) (hb_le : b ≤ 51 / 1000) (h4b_le_pi : 4 * b ≤ Real.pi)
    (hγ : γ = 1 + 27 / (25 * sn))
    (hb52_le : b ^ 2 * Real.sqrt b ≤ (1000 / 607 : ℝ) * Sp)
    (hFP_def : ∀ θ, FP θ = (pref : ℂ) * (Real.exp (-2 * (n : ℝ) * b) : ℂ) *
      (genP (Complex.exp (-((b : ℂ) - Complex.I * (θ : ℂ)))) *
        Complex.exp ((n : ℂ) * ((b : ℂ) - Complex.I * (θ : ℂ)))))
    (hG_def : ∀ θ, G θ = Complex.exp ((b : ℂ) - Complex.I * (θ : ℂ)) - (γ : ℂ))
    (hfp_def : ∀ θ, fp θ = (FP θ * G θ).re) (hfp_cont : Continuous fp)
    (hFP0 : ‖FP 0‖ ≤ 11 / 10) (heb_num : Real.exp b ≤ 1054 / 1000)
    (hep_z6 : Real.exp (-(9 / 10 : ℝ) / b) ≤ (19 / 100000) * (b ^ 2 * Real.sqrt b)) :
    -(3 / 1000) * Sp ≤ ∫ θ in (4 * b)..Real.pi, fp θ := by
  let w : ℝ → ℂ := fun θ => (b : ℂ) - Complex.I * (θ : ℂ)
  let cP : ℂ := (pref : ℂ) * (Real.exp (-2 * (n : ℝ) * b) : ℂ)
  have h1 := int_le_const (f := fun t => -fp t) hfp_cont.neg h4b_le_pi
    (C := (11 / 10) * (11 / 5) * Real.exp (-((9 / 10 : ℝ) / b))) fun θ hθ => by
      rw [hfp_def θ, ← Complex.neg_re]; refine (Complex.re_le_norm _).trans ?_
      rw [norm_neg, norm_mul]
      have hFPθ : ‖FP θ‖ ≤ ‖FP 0‖ * Real.exp (-((9 / 10 : ℝ) / b)) := by
        have hmn := norm_genP_minor hb_pos (by linarith) hθ.1 hθ.2
        have hnw : ∀ t : ℝ, ‖Complex.exp ((n : ℂ) * w t)‖ = Real.exp ((n : ℝ) * b) := fun t => by
          rw [Complex.norm_exp]; congr 1; simp [w]
        have hθn : ‖FP θ‖ = (‖cP‖ * Real.exp ((n : ℝ) * b)) * ‖genP (Complex.exp (-w θ))‖ := by
          rw [hFP_def θ]
          change ‖cP * (genP (Complex.exp (-w θ)) * Complex.exp ((n : ℂ) * w θ))‖ = _
          rw [norm_mul cP, norm_mul (genP _), hnw θ]; ring
        have h0n : ‖FP 0‖ = (‖cP‖ * Real.exp ((n : ℝ) * b)) * ‖genP (Complex.exp (-(b : ℂ)))‖ := by
          rw [hFP_def 0]
          change ‖cP * (genP (Complex.exp (-w 0)) * Complex.exp ((n : ℂ) * w 0))‖ = _
          rw [norm_mul cP, norm_mul (genP _), hnw 0,
            show -w 0 = -(b : ℂ) by simp [w]]; ring
        rw [hθn, h0n, mul_assoc (‖cP‖ * Real.exp ((n : ℝ) * b))]
        exact mul_le_mul_of_nonneg_left hmn
          (mul_nonneg (norm_nonneg cP) (Real.exp_pos ((n : ℝ) * b)).le)
      have hGθ : ‖G θ‖ ≤ 11 / 5 := by
        rw [hG_def θ]; refine (norm_sub_le _ _).trans ?_
        have hγ_pos : 0 ≤ γ := by rw [hγ]; positivity
        rw [Complex.norm_exp, show ((b : ℂ) - Complex.I * (θ : ℂ)).re = b by simp,
          Complex.norm_of_nonneg hγ_pos, hγ]
        have : 27 / (25 * sn) ≤ 1 / 10 := by rw [div_le_iff₀ (by positivity)]; linarith
        linarith
      have hm := mul_le_mul (hFPθ.trans (mul_le_mul_of_nonneg_right hFP0 (Real.exp_pos _).le))
        hGθ (norm_nonneg _) (by positivity)
      linarith
  rw [intervalIntegral.integral_neg] at h1
  have h2 : Real.exp (-((9 / 10 : ℝ) / b)) ≤ (19 / 100000) * ((1000 / 607) * Sp) := by
    rw [← neg_div]; exact hep_z6.trans (mul_le_mul_of_nonneg_left hb52_le (by norm_num))
  have hwidth : Real.pi - 4 * b ≤ 315 / 100 := by linarith [pi_bounds.2]
  have hm1 := mul_le_mul_of_nonneg_right hwidth
    (show 0 ≤ (11 / 10 : ℝ) * (11 / 5) * Real.exp (-((9 / 10 : ℝ) / b)) by positivity)
  have hSp0 : 0 ≤ Sp := by
    have h3 := mul_le_mul_of_nonneg_left hb52_le (show (0 : ℝ) ≤ 607 / 1000 by norm_num)
    have h4 : 0 ≤ b ^ 2 * Real.sqrt b := by positivity
    linarith
  have hm2 := mul_le_mul_of_nonneg_left h2
    (show (0 : ℝ) ≤ (315 / 100) * ((11 / 10) * (11 / 5)) by norm_num)
  linarith

private lemma pNat_basic_bounds {n : ℕ} (hn : 640 ≤ n) :
    let sn := Real.sqrt n
    let cp := Real.pi / Real.sqrt 6
    let b := cp / sn
    let σ := Real.sqrt (b / (n : ℝ))
    let Sp := Real.sqrt b / (n : ℝ)
    let γ := 1 + 27 / (25 * sn)
    (0 : ℝ) < n ∧ (640 : ℝ) ≤ n ∧ 0 < sn ∧ (2529 / 100 : ℝ) ≤ sn ∧
    cp < 12826 / 10000 ∧ (16448 / 10000 : ℝ) ≤ (n : ℝ) * b ^ 2 ∧
    0 < b ∧ b ≤ 51 / 1000 ∧ (n : ℝ) * b ^ 2 = Real.pi ^ 2 / 6 ∧
    (569 / 100 : ℝ) ≤ Real.sqrt ((n : ℝ) * b) ∧ Real.sqrt b ≤ 226 / 1000 ∧
    0 < σ ∧ σ ^ 2 = b / (n : ℝ) ∧ σ ≤ 176 / 1000 * b ∧
    0 < Sp ∧ σ / sn = Sp ∧ b ^ 2 * Real.sqrt b ≤ (1000 / 607 : ℝ) * Sp ∧
    Real.exp b ≤ 1054 / 1000 ∧ (997 / 1000 : ℝ) ≤ Real.exp (-b / 24) ∧
    (2025 / 10000 : ℝ) / sn ≤ Real.exp b - γ ∧ Real.exp b - γ ≤ (27 / 100 : ℝ) / sn := by
  intro sn cp b σ Sp γ
  have hn_real : (640 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by norm_num) hn_real
  have hsn_pos : 0 < sn := Real.sqrt_pos.mpr hn_pos
  have hsn_sq : sn ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hsn_ge : (2529 / 100 : ℝ) ≤ sn := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2529 / 100)]
    exact Real.sqrt_le_sqrt (le_trans (by norm_num) hn_real)
  have hcp := cp_bounds
  have hcp_sq : cp ^ 2 = Real.pi ^ 2 / 6 := by
    simp only [cp, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
  have hcp2 : (16448 / 10000 : ℝ) < cp ^ 2 ∧ cp ^ 2 < 16450 / 10000 := by
    rw [hcp_sq]
    have h1 := pow_le_pow_left₀ (by norm_num) pi_bounds.1.le 2
    have h2 := pow_lt_pow_left₀ pi_bounds.2 Real.pi_pos.le two_ne_zero
    constructor <;> linarith
  have hb_pos : 0 < b := div_pos (lt_trans (by norm_num) hcp.1) hsn_pos
  have hb_le : b ≤ 51 / 1000 := by rw [div_le_iff₀ hsn_pos]; linarith
  have hnb2_cp : (n : ℝ) * b ^ 2 = cp ^ 2 := by simp only [b, div_pow, hsn_sq]; field_simp
  have hnb2 : (n : ℝ) * b ^ 2 = Real.pi ^ 2 / 6 := hnb2_cp.trans hcp_sq
  have hnb_ge : (324 / 10 : ℝ) ≤ (n : ℝ) * b := by
    have h1 : (n : ℝ) * b = cp * sn := by simp only [b]; rw [← hsn_sq]; field_simp
    have h2 := mul_le_mul hcp.1.le hsn_ge (by norm_num) (by linarith)
    linarith
  have hsnb_ge : (569 / 100 : ℝ) ≤ Real.sqrt ((n : ℝ) * b) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 569 / 100)]
    exact Real.sqrt_le_sqrt (le_trans (by norm_num) hnb_ge)
  have hsb_le : Real.sqrt b ≤ 226 / 1000 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 226 / 1000)]
    exact Real.sqrt_le_sqrt (hb_le.trans (by norm_num))
  have hσ_pos : 0 < σ := by positivity
  have hσ_sq : σ ^ 2 = b / (n : ℝ) := Real.sq_sqrt (by positivity)
  have hσ_le : σ ≤ 176 / 1000 * b := by
    have h1 : σ * Real.sqrt ((n : ℝ) * b) = b := by
      rw [← Real.sqrt_mul (by positivity), show b / (n : ℝ) * ((n : ℝ) * b) = b ^ 2 by field_simp,
        Real.sqrt_sq hb_pos.le]
    linarith [mul_le_mul_of_nonneg_left hsnb_ge hσ_pos.le]
  have hSp_pos : 0 < Sp := by positivity
  have hσ_div_sn : σ / sn = Sp := by
    simp only [σ, Sp, sn, Real.sqrt_div hb_pos.le, div_div, ← sq, Real.sq_sqrt hn_pos.le]
  have hb52_le : b ^ 2 * Real.sqrt b ≤ (1000 / 607 : ℝ) * Sp := by
    have hid : b ^ 2 * Real.sqrt b = (n : ℝ) * b ^ 2 * Sp := by simp only [Sp]; field_simp
    rw [hid, hnb2_cp]; exact mul_le_mul_of_nonneg_right (hcp2.2.le.trans (by norm_num)) hSp_pos.le
  have heb_le : Real.exp b ≤ 1 + b + b ^ 2 := exp_le_one_add_add_sq hb_pos.le (hb_le.trans (by
    norm_num))
  have hb2_le : b ^ 2 ≤ (51 / 1000) ^ 2 := pow_le_pow_left₀ hb_pos.le hb_le 2
  have heb_num : Real.exp b ≤ 1054 / 1000 := by linarith
  have heb_gt1 : 1 + b ≤ Real.exp b := (add_comm 1 b).trans_le (Real.add_one_le_exp b)
  have heb24_ge : (997 / 1000 : ℝ) ≤ Real.exp (-b / 24) := by
    linarith [Real.add_one_le_exp (-b / 24)]
  have hgap_lo : (2025 / 10000 : ℝ) / sn ≤ Real.exp b - γ := by
    have h1 : (12825 / 10000) / sn ≤ b := div_le_div_of_nonneg_right hcp.1.le hsn_pos.le
    have h2 : (2025 / 10000 : ℝ) / sn ≤ (12825 / 10000) / sn - 27 / (25 * sn) := by
      rw [div_mul_eq_div_div, ← sub_div]; exact div_le_div_of_nonneg_right (by norm_num) hsn_pos.le
    simp only [γ]; linarith
  have hgap_hi : Real.exp b - γ ≤ (27 / 100 : ℝ) / sn := by
    have h1 : b + b ^ 2 ≤ (12826 / 10000) * (1 + 51 / 1000) / sn := by
      rw [show b + b ^ 2 = cp * (1 + b) / sn by simp only [b]; field_simp]
      exact div_le_div_of_nonneg_right
        (mul_le_mul hcp.2.le (by linarith) (by linarith) (by norm_num)) hsn_pos.le
    have h2 : (12826 / 10000) * (1 + 51 / 1000) / sn - 27 / (25 * sn) ≤ (27 / 100) / sn := by
      rw [div_mul_eq_div_div, ← sub_div]; exact div_le_div_of_nonneg_right (by norm_num) hsn_pos.le
    simp only [γ]; linarith
  exact ⟨hn_pos, hn_real, hsn_pos, hsn_ge, hcp.2, by linarith [hnb2_cp, hcp2.1], hb_pos, hb_le,
    hnb2, hsnb_ge, hsb_le, hσ_pos, hσ_sq, hσ_le, hSp_pos, hσ_div_sn, hb52_le, heb_num, heb24_ge,
    hgap_lo, hgap_hi⟩

private lemma pNat_ratio_ge {n : ℕ} (hn : 640 ≤ n) :
    (1 + 27 / (25 * Real.sqrt n)) * (pNat n : ℝ) ≤ (pNat (n + 1) : ℝ) := by
  set sn : ℝ := Real.sqrt n
  set cp : ℝ := Real.pi / Real.sqrt 6
  set b : ℝ := cp / sn
  set σ : ℝ := Real.sqrt (b / (n : ℝ))
  set Sp : ℝ := Real.sqrt b / (n : ℝ)
  set γ : ℝ := 1 + 27 / (25 * sn)
  obtain ⟨hn_pos, hn_real, hsn_pos, hsn_ge, hcp_hi, hnb2_lo, hb_pos, hb_le, hnb2, hsnb_ge,
    hsb_le, hσ_pos, hσ_sq, hσ_le, hSp_pos, hσ_div_sn, hb52_le, heb_num, heb24_ge, hgap_lo,
    hgap_hi⟩ := pNat_basic_bounds hn
  let w : ℝ → ℂ := fun θ => (b : ℂ) - Complex.I * θ
  let G : ℝ → ℂ := fun θ => Complex.exp (w θ) - (γ : ℂ)
  set pref : ℝ := Real.sqrt (2 * Real.pi / b)
  have hpref_pos : 0 < pref := by positivity
  let FP : ℝ → ℂ := fun θ =>
    (pref : ℂ) * (Real.exp (-2 * (n : ℝ) * b) : ℂ) *
      (genP (Complex.exp (-w θ)) * Complex.exp ((n : ℂ) * w θ))
  let fp : ℝ → ℝ := fun θ => (FP θ * G θ).re
  obtain ⟨hep_sm, hep_eta, hep_z6, hep_z5, hep_c3, hep_z4⟩ := exp_tail_p_bounds hb_pos hb_le
  have hfp_cont : Continuous fp :=
    gen_integrand_cont hb_pos (summable_pNat_real (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hb_pos)))
  suffices hI : 0 ≤ ∫ θ in (0 : ℝ)..Real.pi, fp θ by
    have hd := cauchy_sign_reduce (gen := genP) hpref_pos
      (cauchy_diff_half hb_pos (summable_pNat_real (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hb_pos))) n γ)
    have hpos : 0 ≤ 1 / (Real.pi * (pref * Real.exp (-2 * (n : ℝ) * b))) := by positivity
    linarith [mul_nonneg hpos hI]
  -- Modular formula for `FP θ`:
  let r4 : ℝ → ℝ := fun θ => Real.sqrt (Real.sqrt (1 + (θ / b) ^ 2))
  let Ap : ℝ → ℝ := fun θ => r4 θ * Real.exp (-(n : ℝ) * b * θ ^ 2 / (b ^ 2 + θ ^ 2) - b / 24)
  let ψ : ℝ → ℝ := fun θ => Real.arctan (θ / b) / 2 + (n : ℝ) * θ ^ 3 / (b ^ 2 + θ ^ 2) - θ / 24
  let F0 : ℝ → ℂ := fun θ => (Ap θ : ℂ) * Complex.exp (-Complex.I * (ψ θ : ℂ))
  let RP : ℝ → ℂ := fun θ => (genE (Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / w θ)))⁻¹
  have hr4_le : ∀ {θ C : ℝ}, 0 ≤ C → 1 + (θ / b) ^ 2 ≤ C ^ 4 → r4 θ ≤ C := fun {θ C} hC h4 => by
    dsimp only [r4]
    have h2 : Real.sqrt (1 + (θ / b) ^ 2) ≤ C ^ 2 := by
      rw [← Real.sqrt_sq (sq_nonneg C)]
      exact Real.sqrt_le_sqrt (by linarith [show (C ^ 2) ^ 2 = C ^ 4 by ring])
    rw [← Real.sqrt_sq hC]; exact Real.sqrt_le_sqrt h2
  have hr4_ge1 : ∀ θ : ℝ, 1 ≤ r4 θ := fun θ => by
    dsimp only [r4]
    have h1 : (1 : ℝ) ≤ Real.sqrt (1 + (θ / b) ^ 2) :=
      Real.one_le_sqrt.mpr (by linarith [sq_nonneg (θ / b)])
    exact Real.one_le_sqrt.mpr h1
  have hFP_eq : ∀ θ : ℝ, FP θ = F0 θ * RP θ := fun θ => by
    simpa only [FP, F0, RP, Ap, r4, ψ, pref, w, mul_assoc] using genP_modular_eq hb_pos hnb2 θ
  -- Basic elementary bounds for `P`:
  have hAp_le : ∀ θ : ℝ, Ap θ ≤
      r4 θ * Real.exp (-(n : ℝ) * b * θ ^ 2 / (b ^ 2 + θ ^ 2)) := fun θ => by
    dsimp only [Ap]; refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    linarith
  have hnorm_F0 : ∀ θ : ℝ, ‖F0 θ‖ = Ap θ := fun θ => by
    have hnn : 0 ≤ Ap θ := by dsimp only [Ap, r4]; positivity
    dsimp only [F0]
    rw [norm_mul, Complex.norm_of_nonneg hnn,
      show -Complex.I * (ψ θ : ℂ) = ((-ψ θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hG_le : ∀ θ : ℝ, 0 ≤ θ → ‖G θ‖ ≤ (27 / 100) / sn + (106 / 100) * θ := fun θ hθ => by
    refine (norm_exp_sub_real_le hθ).trans ?_
    rw [abs_of_pos (lt_of_lt_of_le (by positivity) hgap_lo)]
    linarith [mul_le_mul_of_nonneg_right heb_num hθ]
  have hG_4b : ∀ θ ∈ Set.Icc (0 : ℝ) (4 * b), ‖G θ‖ ≤ 6 * b := fun θ hθ => by
    have h1 := hG_le θ hθ.1
    have : (27 / 100) / sn ≤ (22 / 100) * b := by
      have hcp1 : (12825 / 10000 : ℝ) < cp := cp_bounds.1
      rw [show (22 / 100) * b = ((22 / 100) * cp) / sn by simp only [b]; ring]
      exact div_le_div_of_nonneg_right (by linarith) hsn_pos.le
    linarith [hθ.2]
  have hRP_err : ∀ θ ∈ Set.Icc (0 : ℝ) (4 * b),
      ‖RP θ - 1‖ ≤ 5 * Real.exp (-(232 / 100 : ℝ) / b) := fun θ hθ =>
    pNat_RP_err hb_pos hep_sm hθ
  -- Continuity of `f0`, `fcos`, `fsin`:
  let f0 : ℝ → ℝ := fun θ => (F0 θ * G θ).re
  let fcos : ℝ → ℝ := fun θ => Ap θ * ((Real.exp b * Real.cos θ - γ) * Real.cos (ψ θ))
  let fsin : ℝ → ℝ := fun θ => Ap θ * (Real.exp b * Real.sin θ * Real.sin (ψ θ))
  have hAp_c : Continuous Ap :=
    (Real.continuous_sqrt.comp (Real.continuous_sqrt.comp
      (continuous_const.add ((continuous_id.div_const b).pow 2)))).mul
      (Real.continuous_exp.comp (((continuous_const.mul (continuous_pow 2)).div
        (continuous_const.add (continuous_pow 2))
          (fun x => ne_of_gt
            (add_pos_of_pos_of_nonneg (sq_pos_of_pos hb_pos) (sq_nonneg x)))).sub continuous_const))
  have hψ_c : Continuous ψ :=
    (((Real.continuous_arctan.comp (continuous_id.div_const b)).div_const 2).add
      ((continuous_const.mul (continuous_pow 3)).div
        (continuous_const.add (continuous_pow 2))
          (fun x => ne_of_gt
            (add_pos_of_pos_of_nonneg (sq_pos_of_pos hb_pos) (sq_nonneg x))))).sub
      (continuous_id.div_const 24)
  have hfcos_c : Continuous fcos :=
    hAp_c.mul (((continuous_const.mul Real.continuous_cos).sub continuous_const).mul
      (Real.continuous_cos.comp hψ_c))
  have hfsin_c : Continuous fsin :=
    hAp_c.mul ((continuous_const.mul Real.continuous_sin).mul (Real.continuous_sin.comp hψ_c))
  have hf0_eq : ∀ θ : ℝ, f0 θ = fcos θ - fsin θ := fun θ => by
    dsimp only [f0, F0, fcos, fsin]
    rw [mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      re_exp_neg_I_mul_G, mul_sub]
  have hf0_c : Continuous f0 := by rw [show f0 = _ from funext hf0_eq]; exact hfcos_c.sub hfsin_c
  have h4b_le_pi : 4 * b ≤ Real.pi :=
    (mul_le_mul_of_nonneg_left hb_le (by norm_num)).trans (le_trans (by norm_num) pi_bounds.1.le)
  have hnorm_bound : ∀ {f : ℝ → ℝ} (hf : Continuous f) {u v C : ℝ} (huv : u ≤ v),
      (∀ t ∈ Set.Icc u v, -f t ≤ C) → -(v - u) * C ≤ ∫ t in u..v, f t :=
    fun {f} hf {u v C} huv h => by
      have := int_le_const (f := fun t => -f t) hf.neg huv h
      rw [intervalIntegral.integral_neg] at this; linarith
  -- Eta error on `[0, 4*b]`: `≥ -(1 / 1000) * Sp`.
  have heta : -(1 / 1000) * Sp ≤ ∫ θ in (0 : ℝ)..(4 * b), (fp θ - f0 θ) := by
    have hab := int_eta_le hb_pos.le hfp_cont hf0_c (C := 21 / 10)
      (B := 5 * Real.exp (-(232 / 100 : ℝ) / b)) (by norm_num) (by positivity)
      (fun θ => by
        show (FP θ * G θ).re - (F0 θ * G θ).re = _
        rw [← Complex.sub_re, hFP_eq θ]; congr 1; ring)
      (fun θ hθ => by
        rw [hnorm_F0]
        have hr : r4 θ ≤ 21 / 10 := hr4_le (by norm_num) (by
          have h1 : θ / b ≤ 4 := (div_le_iff₀ hb_pos).mpr hθ.2
          have h0 : 0 ≤ θ / b := div_nonneg hθ.1 hb_pos.le
          refine (add_le_add_right (pow_le_pow_left₀ h0 h1 2) 1).trans ?_; norm_num)
        refine (hAp_le θ).trans ((mul_le_of_le_one_right (by dsimp only [r4]; positivity)
          (Real.exp_le_one_iff.mpr ?_)).trans hr)
        have : 0 ≤ (n : ℝ) * b * θ ^ 2 / (b ^ 2 + θ ^ 2) := by positivity
        rw [neg_mul, neg_mul, neg_div]; linarith)
      hRP_err hG_4b
    have h1 := (neg_le_abs _).trans hab
    have h2 : b ^ 2 * Real.exp (-(232 / 100 : ℝ) / b) ≤
        (1 / 1000000) * ((1000 / 607) * Sp) := by
      have hm := mul_le_mul_of_nonneg_left hep_eta (sq_nonneg b)
      rw [show b ^ 2 * ((1 / 1000000 : ℝ) * Real.sqrt b) =
        (1 / 1000000) * (b ^ 2 * Real.sqrt b) by ring] at hm
      exact hm.trans (mul_le_mul_of_nonneg_left hb52_le (by norm_num))
    linarith [hSp_pos]
  have hZ6 : -(3 / 1000) * Sp ≤ ∫ θ in (4 * b)..Real.pi, fp θ := by
    have hFP0 : ‖FP 0‖ ≤ 11 / 10 := by
      rw [hFP_eq 0, norm_mul, hnorm_F0]
      have hA0 : Ap 0 ≤ 1 := (hAp_le 0).trans (by
        simp only [r4, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          add_zero, Real.sqrt_one, mul_zero, Real.exp_zero, mul_one]; exact le_rfl)
      have hR0 : ‖RP 0‖ ≤ 11 / 10 := by
        have h1 := (hRP_err 0 ⟨le_rfl, by linarith⟩).trans
          (mul_le_mul_of_nonneg_left hep_sm (by norm_num))
        have h3 := norm_sub_norm_le (RP 0) 1
        rw [norm_one] at h3; linarith
      have hm := mul_le_mul hA0 hR0 (norm_nonneg _) zero_le_one
      linarith
    exact pNat_minor_ge hsn_pos hsn_ge hb_pos hb_le h4b_le_pi rfl hb52_le
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hfp_cont hFP0 heb_num hep_z6
  have hcore : (70 / 1000) * Sp ≤
      ((∫ θ in (0 : ℝ)..((6 / 5) * σ), fcos θ) +
       (∫ θ in ((6 / 5) * σ)..((19 / 10) * σ), fcos θ) +
       (∫ θ in ((19 / 10) * σ)..((5 / 2) * σ), fcos θ)) -
      ∫ θ in (0 : ℝ)..((5 / 2) * σ), fsin θ :=
    pNat_core_ge hn_pos hn_real hsn_pos (Real.sq_sqrt (Nat.cast_nonneg n))
    hsn_ge hcp_hi rfl hb_pos hb_le hsnb_ge
    hσ_pos hσ_sq hσ_le hSp_pos hσ_div_sn (fun _ => rfl)
    (fun _ => by dsimp only [Ap, r4]; positivity) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    hfcos_c hfsin_c hr4_ge1 hr4_le heb_num heb24_ge hAp_le hgap_lo hgap_hi hep_c3
  have hZ45 : -(17 / 1000) * Sp ≤
      (∫ θ in ((5 / 2) * σ)..((7 / 10) * b), f0 θ) +
      (∫ θ in ((7 / 10) * b)..(4 * b), f0 θ) :=
    pNat_z45_ge hsn_pos hb_pos hsb_le hnb2_lo
      hσ_pos hσ_sq hσ_le hSp_pos hσ_div_sn rfl hb52_le (fun _ => rfl) hf0_c hnorm_F0
      hr4_le hAp_le hG_le hG_4b hep_z4 hep_z5
  -- Combine all zones: `(142 + 0 - 11 - 61 - 5 - 12 - 1 - 3) / 1000 * Sp = +49 / 1000 * Sp > 0`.
  have hmain : ∫ θ in (0 : ℝ)..Real.pi, fp θ =
      (∫ θ in (0 : ℝ)..(4 * b), f0 θ) +
      (∫ θ in (0 : ℝ)..(4 * b), (fp θ - f0 θ)) +
      (∫ θ in (4 * b)..Real.pi, fp θ) := by
    have hsub_i : IntervalIntegrable (fun θ => fp θ - f0 θ) MeasureTheory.volume 0 (4 * b) :=
      (hfp_cont.sub hf0_c).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add (hf0_c.intervalIntegrable _ _) hsub_i]
    simp only [add_sub_cancel]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hfp_cont.intervalIntegrable 0 (4 * b)) (hfp_cont.intervalIntegrable (4 * b) Real.pi)).symm
  have h04 : ∫ θ in (0 : ℝ)..(4 * b), f0 θ =
      ((∫ θ in (0 : ℝ)..((6 / 5) * σ), fcos θ) +
       (∫ θ in ((6 / 5) * σ)..((19 / 10) * σ), fcos θ) +
       (∫ θ in ((19 / 10) * σ)..((5 / 2) * σ), fcos θ) -
       (∫ θ in (0 : ℝ)..((5 / 2) * σ), fsin θ)) +
      (∫ θ in ((5 / 2) * σ)..((7 / 10) * b), f0 θ) +
      (∫ θ in ((7 / 10) * b)..(4 * b), f0 θ) := by
    have hs1 := int_split6 hf0_c 0 ((5 / 2) * σ) ((7 / 10) * b) (4 * b) (4 * b) (4 * b) (4 * b)
    simp only [intervalIntegral.integral_same, add_zero] at hs1
    have hs2 : ∫ θ in (0 : ℝ)..((5 / 2) * σ), f0 θ =
        (∫ θ in (0 : ℝ)..((5 / 2) * σ), fcos θ) - (∫ θ in (0 : ℝ)..((5 / 2) * σ), fsin θ) := by
      simp_rw [hf0_eq]
      exact intervalIntegral.integral_sub (hfcos_c.intervalIntegrable _ _)
        (hfsin_c.intervalIntegrable _ _)
    have hs3 := int_split6 hfcos_c 0 ((6 / 5) * σ) ((19 / 10) * σ) ((5 / 2) * σ)
      ((5 / 2) * σ) ((5 / 2) * σ) ((5 / 2) * σ)
    simp only [intervalIntegral.integral_same, add_zero] at hs3
    rw [hs1, hs2, hs3]
  rw [hmain, h04]
  linarith

/-! ### Section 7: Connecting `qInitPN` and closing the main theorem for all `n > 5` -/

private lemma qInitPN_spec (n : ℕ) (hn1 : 1 ≤ n) (hnle : n ≤ 640) :
    ((qInitPN n 15).1 : ℤ) - ((qInitPN n 15).2 : ℤ) =
      if n % 2 = 0 then pentCoeff (n / 2) else 0 := by
  have haux : ∀ m : ℕ, ((qInitPN n m).1 : ℤ) - ((qInitPN n m).2 : ℤ) =
      ∑ k ∈ Finset.Icc 1 m,
        ((if n = 2 * pentPos k then (-1 : ℤ) ^ k else 0) +
         (if n = 2 * pentNeg k then (-1 : ℤ) ^ k else 0)) := by
    intro m; induction m with
    | zero => simp [qInitPN]
    | succ m ih =>
      set k := m + 1
      have hk1 : 1 ≤ k := Nat.succ_pos m
      have h2p : 2 * pentPos k = k * (3 * k - 1) := two_mul_pentPos k
      have h2n : 2 * pentNeg k = k * (3 * k + 1) := two_mul_pentNeg k
      have hsp : Finset.Icc 1 k = insert k (Finset.Icc 1 m) := by
        ext j; simp only [mem_Icc, mem_insert]; omega
      rw [hsp, sum_insert (by simp [k])]
      change ((if (Nat.beq n (k * (3 * k - 1)) || Nat.beq n (k * (3 * k + 1))) = true then
          if Nat.beq (k % 2) 1 = true then ((0 : ℕ), (1 : ℕ)) else (1, 0)
        else qInitPN n m).1 : ℤ) -
        ((if (Nat.beq n (k * (3 * k - 1)) || Nat.beq n (k * (3 * k + 1))) = true then
          if Nat.beq (k % 2) 1 = true then ((0 : ℕ), (1 : ℕ)) else (1, 0)
        else qInitPN n m).2 : ℤ) = _
      by_cases hhit : n = k * (3 * k - 1) ∨ n = k * (3 * k + 1)
      · have hcond : (Nat.beq n (k * (3 * k - 1)) || Nat.beq n (k * (3 * k + 1))) = true := by
          rcases hhit with h | h <;> simp [Nat.beq_eq.mpr h]
        rw [if_pos hcond]
        have hrest : (∑ j ∈ Finset.Icc 1 m,
            ((if n = 2 * pentPos j then (-1 : ℤ) ^ j else 0) +
             (if n = 2 * pentNeg j then (-1 : ℤ) ^ j else 0))) = 0 := by
          refine sum_eq_zero fun j hj => ?_
          have hjm : j < k := by have := (mem_Icc.mp hj).2; omega
          have h1 : 2 * pentNeg j < k * (3 * k - 1) := by
            rw [two_mul_pentNeg]
            have : j + 1 ≤ k := hjm
            have h3 : 3 * k - 1 = 3 * (k - 1) + 2 := by omega
            have hle1 : j * (3 * j + 1) ≤ (k - 1) * (3 * (k - 1) + 1) :=
              Nat.mul_le_mul (by omega) (by omega)
            have hlt1 : (k - 1) * (3 * (k - 1) + 1) < k * (3 * (k - 1) + 2) := by
              set u := k - 1
              have hk_u : k = u + 1 := by omega
              rw [hk_u]; nlinarith
            rw [h3]; exact lt_of_le_of_lt hle1 hlt1
          have h0 : 2 * pentPos j ≤ 2 * pentNeg j :=
            Nat.mul_le_mul_left 2 (pentPos_strict j (mem_Icc.mp hj).1).le
          have : k * (3 * k - 1) < k * (3 * k + 1) :=
            Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
          rcases hhit with h | h <;> (rw [if_neg (by omega), if_neg (by omega)]; rfl)
        have hterm : ((if n = 2 * pentPos k then (-1 : ℤ) ^ k else 0) +
            (if n = 2 * pentNeg k then (-1 : ℤ) ^ k else 0)) = (-1 : ℤ) ^ k := by
          rw [h2p, h2n]
          have hlt : k * (3 * k - 1) < k * (3 * k + 1) :=
            Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
          rcases hhit with h | h
          · rw [if_pos h, if_neg (by omega), add_zero]
          · rw [if_neg (by omega), if_pos h, zero_add]
        rw [hrest, add_zero, hterm]
        by_cases ho : k % 2 = 1
        · rw [if_pos (Nat.beq_eq.mpr ho), Odd.neg_one_pow ⟨k / 2, by omega⟩]; norm_num
        · rw [if_neg (by simp [nat_beq_false ho]), Even.neg_one_pow ⟨k / 2, by omega⟩]; norm_num
      · push Not at hhit
        have hcond : (Nat.beq n (k * (3 * k - 1)) || Nat.beq n (k * (3 * k + 1))) = false := by
          rw [nat_beq_false hhit.1, nat_beq_false hhit.2]; rfl
        rw [if_neg (by simp [hcond]), ih, h2p, h2n, if_neg hhit.1, if_neg hhit.2, add_zero,
          zero_add]
  rw [haux 15]
  by_cases hev : n % 2 = 0
  · rw [if_pos hev]
    have hn2 : 1 ≤ n / 2 := by omega
    simp only [pentCoeff, if_neg (show n / 2 ≠ 0 by omega)]
    have heq_t : ∀ k : ℕ,
        ((if n = 2 * pentPos k then (-1 : ℤ) ^ k else 0) +
         (if n = 2 * pentNeg k then (-1 : ℤ) ^ k else 0)) =
        ((if n / 2 = pentPos k then (-1 : ℤ) ^ k else 0) +
         (if n / 2 = pentNeg k then (-1 : ℤ) ^ k else 0)) := fun k => by
      have h1 : (n = 2 * pentPos k) ↔ (n / 2 = pentPos k) := by omega
      have h2 : (n = 2 * pentNeg k) ↔ (n / 2 = pentNeg k) := by omega
      simp only [h1, h2]
    simp_rw [heq_t]
    by_cases h15 : n / 2 ≤ 15
    · refine (sum_subset (Icc_subset_Icc_right h15) fun k hk hnot => ?_).symm
      rw [mem_Icc] at hk hnot
      have hp := k_le_pentPos k
      have hq := (pentPos_strict k hk.1).le
      rw [if_neg (by omega), if_neg (by omega), add_zero]
    · refine sum_subset (Icc_subset_Icc_right (by omega)) fun k hk hnot => ?_
      rw [mem_Icc] at hk hnot
      have hk16 : 16 ≤ k := by omega
      have h2p : 16 * 47 ≤ 2 * pentPos k := by
        rw [two_mul_pentPos]; exact Nat.mul_le_mul hk16 (by omega)
      have h2q : 2 * pentPos k ≤ 2 * pentNeg k :=
        Nat.mul_le_mul_left 2 (pentPos_strict k hk.1).le
      rw [if_neg (by omega), if_neg (by omega), add_zero]
  · rw [if_neg hev]
    exact sum_eq_zero fun k _ => by rw [if_neg (by omega), if_neg (by omega), add_zero]

private lemma pNat_zero : pNat 0 = 1 := by
  rw [pNat]; exact Fintype.card_unique

private lemma qNat_zero : qNat 0 = 1 := by
  rw [qNat_eq_card_subsets 0 0 le_rfl]
  have : ((Finset.Icc 1 0).powerset.filter (fun S => (∑ x ∈ S, x) = 0)) = {∅} := by
    ext S; simp only [Icc_eq_empty (show ¬(1 ≤ 0) by omega), powerset_empty, mem_filter,
      mem_singleton, and_iff_left_iff_imp]
    rintro rfl; rfl
  rw [this, card_singleton]

private lemma qNat_pos (n : ℕ) : 0 < qNat n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [qNat_zero]; exact Nat.one_pos
  · rw [qNat_eq_card_subsets n n le_rfl]
    refine Finset.card_pos.mpr ⟨{n}, mem_filter.mpr ⟨mem_powerset.mpr ?_, by simp⟩⟩
    intro x hx; rw [mem_singleton.mp hx]; exact mem_Icc.mpr ⟨by omega, le_rfl⟩

private theorem pNat_div_qNat_mono (n : ℕ) (hn : 5 < n) :
    (pNat n : ℚ) / (qNat n : ℚ) ≤ (pNat (n + 1) : ℚ) / (qNat (n + 1) : ℚ) := by
  have hq1 : (0 : ℚ) < (qNat n : ℚ) := Nat.cast_pos.mpr (qNat_pos n)
  have hq2 : (0 : ℚ) < (qNat (n + 1) : ℚ) := Nat.cast_pos.mpr (qNat_pos (n + 1))
  rw [div_le_div_iff₀ hq1 hq2]
  suffices hint : (pNat n : ℤ) * (qNat (n + 1) : ℤ) ≤ (pNat (n + 1) : ℤ) * (qNat n : ℤ) by
    exact_mod_cast hint
  rcases lt_or_ge n 640 with hlt | hge
  · refine pq_le_of_lt_640 pNat qNat pNat_zero qNat_zero
      (fun m hm => pNat_recurrence m hm)
      (fun m hm1 hmle => ?_) n hn hlt
    rw [qNat_recurrence m, qInitPN_spec m hm1 hmle]; rfl
  · suffices hreal : ((pNat n : ℝ) * (qNat (n + 1) : ℝ)) ≤ (pNat (n + 1) : ℝ) * (qNat n : ℝ) by
      exact_mod_cast hreal
    have hqr := qNat_ratio_le hge
    have hpr := pNat_ratio_ge hge
    calc (pNat n : ℝ) * (qNat (n + 1) : ℝ)
        ≤ (pNat n : ℝ) * ((1 + 27 / (25 * Real.sqrt n)) * (qNat n : ℝ)) :=
          mul_le_mul_of_nonneg_left hqr (Nat.cast_nonneg _)
      _ = ((1 + 27 / (25 * Real.sqrt n)) * (pNat n : ℝ)) * (qNat n : ℝ) := by ring
      _ ≤ (pNat (n + 1) : ℝ) * (qNat n : ℝ) :=
          mul_le_mul_of_nonneg_right hpr (Nat.cast_nonneg _)

end OeisA330996

theorem OMA.solution : type_of% @OMA.S_oeis_a330996.main :=
  fun n hn => OeisA330996.pNat_div_qNat_mono n hn
