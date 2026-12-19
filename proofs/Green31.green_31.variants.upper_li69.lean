import FormalConjectures.GreensOpenProblems.«31»

open Finset

namespace OMA.G31

private lemma sum_ge (D : Finset ℕ) (hD : ∀ x ∈ D, 1 ≤ x) :
    D.card * (D.card + 1) ≤ 2 * ∑ x ∈ D, x := by
  let e := D.orderIsoOfFin rfl
  have hge : ∀ i (hi : i < D.card), i + 1 ≤ (e ⟨i, hi⟩ : ℕ) := fun i => by
    induction i with
    | zero => exact fun hi => hD _ (e ⟨0, hi⟩).2
    | succ i ih =>
      intro hi
      have hlt : (e ⟨i, by omega⟩ : ℕ) < e ⟨i + 1, hi⟩ := e.strictMono (Fin.mk_lt_mk.2 (Nat.lt_succ_self i))
      have := ih (by omega); omega
  have hsum : ∑ x ∈ D, x = ∑ i : Fin D.card, (e i : ℕ) := by
    rw [← sum_coe_sort D (fun x => x)]
    exact (Fintype.sum_equiv e.toEquiv (fun i => (e i : ℕ)) (fun x : ↥D => (x : ℕ)) fun _ => rfl).symm
  have hle : ∑ i : Fin D.card, (i.1 + 1) ≤ ∑ i : Fin D.card, (e i : ℕ) :=
    sum_le_sum fun i _ => hge i.1 i.2
  have hid : 2 * ∑ i : Fin D.card, (i.1 + 1) = D.card * (D.card + 1) := by
    rw [Fin.sum_univ_eq_sum_range (· + 1)]
    induction D.card with
    | zero => simp
    | succ m ih => rw [sum_range_succ, mul_add, ih]; ring
  omega

private lemma lindstrom (N : ℕ) (A : Finset ℕ) (hA : A ⊆ Icc 1 N) (hS : IsSidon (A : Set ℕ)) :
    (A.card : ℝ) ≤ (N : ℝ).sqrt + (N : ℝ) ^ (4⁻¹ : ℝ) + 1 := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp [subset_empty.1 (by simpa using hA)]
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN0)
  set k := A.card; set u : ℝ := (N : ℝ) ^ (4⁻¹ : ℝ); set r : ℕ := ⌊u⌋₊ + 1
  have hu : 0 ≤ u := by positivity
  have hr_gt : u < r := by push_cast [r]; exact Nat.lt_floor_add_one u
  have hr_le : (r : ℝ) ≤ u + 1 := by push_cast [r]; linarith [Nat.floor_le hu]
  by_cases hkr : k ≤ r
  · linarith [show (k : ℝ) ≤ r from Nat.cast_le.2 hkr, Real.sqrt_nonneg (N : ℝ)]
  let e := A.orderIsoOfFin rfl
  let a : Fin k → ℕ := fun i => (e i : ℕ)
  have hm : StrictMono a := fun _ _ h => e.strictMono h
  let P : Finset (ℕ × ℕ) := (Icc 1 r).biUnion fun d => (range (k - d)).image (d, ·)
  have hP : ∀ p ∈ P, 1 ≤ p.1 ∧ p.1 ≤ r ∧ p.2 + p.1 < k := fun ⟨d, j⟩ hp => by
    simp only [P, mem_biUnion, mem_Icc, mem_image, mem_range] at hp
    rcases hp with ⟨d', ⟨h1, h2⟩, j', hj', h⟩
    rcases Prod.ext_iff.1 h with ⟨rfl, rfl⟩; exact ⟨h1, h2, by omega⟩
  let f : ℕ × ℕ → ℕ := fun p => if h : p.2 + p.1 < k then a ⟨p.2 + p.1, h⟩ - a ⟨p.2, by omega⟩ else 0
  have hinj : Set.InjOn f (P : Set (ℕ × ℕ)) := fun ⟨d₁, j₁⟩ h1 ⟨d₂, j₂⟩ h2 heq => by
    have m1 := hP _ (mem_coe.1 h1); have m2 := hP _ (mem_coe.1 h2)
    simp only [f, dif_pos m1.2.2, dif_pos m2.2.2] at heq
    have hp := Finset.IsSidon.eq_of_tsub hS
      (e ⟨j₁ + d₁, m1.2.2⟩).2 (e ⟨j₁, by omega⟩).2 (e ⟨j₂ + d₂, m2.2.2⟩).2 (e ⟨j₂, by omega⟩).2
      (hm (Fin.mk_lt_mk.2 (by omega))) (hm (Fin.mk_lt_mk.2 (by omega))) heq
    have e1 : j₁ + d₁ = j₂ + d₂ := congrArg Fin.val (hm.injective hp.1)
    have e2 : j₁ = j₂ := congrArg Fin.val (hm.injective hp.2)
    ext <;> omega
  have hdisj : (Icc 1 r : Set ℕ).PairwiseDisjoint fun d => (range (k - d)).image (d, ·) := fun _ _ _ _ hne =>
    disjoint_left.2 fun _ h1 h2 => by
      simp only [mem_image] at h1 h2; rcases h1 with ⟨_, _, e1⟩; rcases h2 with ⟨_, _, e2⟩
      exact hne (congrArg Prod.fst (e1.trans e2.symm))
  have htri : 2 * ∑ d ∈ Icc 1 r, d = r * (r + 1) := by
    induction r with
    | zero => simp
    | succ m ih => rw [sum_Icc_succ_top (by omega), mul_add, ih]; ring
  have hPcard : P.card = r * k - r * (r + 1) / 2 := by
    dsimp [P]; rw [card_biUnion hdisj, sum_congr rfl fun d _ => by
      rw [card_image_of_injective _ fun _ _ h => congrArg Prod.snd h, card_range]]
    have h1 : ∑ d ∈ Icc 1 r, (k - d) + ∑ d ∈ Icc 1 r, d = r * k := by
      rw [← sum_add_distrib, sum_congr rfl fun d hd => Nat.sub_add_cancel (by have := (mem_Icc.1 hd).2; omega)]
      simp [Nat.card_Icc]
    rw [Nat.eq_sub_of_add_eq h1, show ∑ d ∈ Icc 1 r, d = r * (r + 1) / 2 by omega]
  have hlow := sum_ge (P.image f) fun x hx => by
    rcases mem_image.1 hx with ⟨⟨d, j⟩, hp, rfl⟩
    have m := hP _ hp
    have hlt : a ⟨j, by omega⟩ < a ⟨j + d, m.2.2⟩ := hm (Fin.mk_lt_mk.2 (by omega))
    simp only [f, dif_pos m.2.2]; omega
  rw [card_image_of_injOn hinj, sum_image hinj] at hlow
  have hup : ∑ p ∈ P, f p ≤ (r * (r + 1) / 2) * N := by
    dsimp [P]; rw [sum_biUnion hdisj]
    have heach d (hd : d ∈ Icc 1 r) : ∑ p ∈ (range (k - d)).image (d, ·), f p ≤ d * N := by
      have ⟨hd1, hdr⟩ := mem_Icc.1 hd
      rw [sum_image fun _ _ _ _ h => congrArg Prod.snd h]
      let g : ℕ → ℝ := fun i => if h : i < k then (a ⟨i, h⟩ : ℝ) else 0
      have hcast : ((∑ j ∈ range (k - d), f (d, j) : ℕ) : ℝ) = ∑ j ∈ range (k - d), (g (j + d) - g j) := by
        rw [Nat.cast_sum]; refine sum_congr rfl fun j hj => ?_
        rw [mem_range] at hj
        have h1 : j + d < k := by omega
        have h2 : j < k := by omega
        simp only [f, g, dif_pos h1, dif_pos h2]
        exact Nat.cast_sub (hm.monotone (Fin.mk_le_mk.2 (by omega)))
      have htele : ∑ j ∈ range (k - d), (g (j + d) - g j) ≤ (d : ℝ) * N := by
        rw [sum_sub_distrib, show ∑ j ∈ range (k - d), g (j + d) = ∑ i ∈ Ico d k, g i from
          sum_bij (fun j _ => j + d) (fun j hj => mem_Ico.2 (by rw [mem_range] at hj; omega))
            (fun _ _ _ _ h => by omega) (fun i hi => ⟨i - d, mem_range.2 (by rw [mem_Ico] at hi; omega), by rw [mem_Ico] at hi; omega⟩)
            fun _ _ => rfl]
        rw [← sum_inter_add_sum_sdiff (Ico d k) (range (k - d)),
            ← sum_inter_add_sum_sdiff (range (k - d)) (Ico d k), inter_comm (range (k - d))]
        have hnn : 0 ≤ ∑ i ∈ range (k - d) \ Ico d k, g i := sum_nonneg fun i _ => by dsimp [g]; split_ifs <;> positivity
        have hsub : Ico d k \ range (k - d) ⊆ Ico (k - d) k := fun x hx => by
          simp only [mem_sdiff, mem_Ico, mem_range] at hx ⊢; omega
        have hcard : ((Ico d k \ range (k - d)).card : ℝ) ≤ d := by
          exact_mod_cast (card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
        have hbd : ∑ i ∈ Ico d k \ range (k - d), g i ≤ (Ico d k \ range (k - d)).card * (N : ℝ) :=
          (sum_le_sum (g := fun _ => (N : ℝ)) fun i hi => by
            have hik : i < k := (mem_Ico.1 (mem_sdiff.1 hi).1).2
            simp only [g, dif_pos hik]; exact_mod_cast (mem_Icc.1 (hA (e ⟨i, hik⟩).2)).2).trans_eq (by simp)
        nlinarith [Nat.cast_nonneg (α := ℝ) N]
      exact_mod_cast hcast.symm ▸ htele
    calc _ ≤ ∑ d ∈ Icc 1 r, d * N := sum_le_sum heach
      _ = (∑ d ∈ Icc 1 r, d) * N := (sum_mul ..).symm
      _ = (r * (r + 1) / 2) * N := by congr 1; omega
  have hev : 2 ∣ r * (r + 1) := (Nat.even_mul_succ_self r).two_dvd
  have hnat : P.card * (P.card + 1) ≤ r * (r + 1) * N := by
    have : 2 * (r * (r + 1) / 2 * N) = r * (r + 1) * N := by rw [← mul_assoc, Nat.mul_div_cancel' hev]
    linarith
  have hPr : (P.card : ℝ) = r * k - r * ((r : ℝ) + 1) / 2 := by
    have hle : r * (r + 1) / 2 ≤ r * k := Nat.div_le_of_le_mul (by nlinarith [show r + 1 ≤ k by omega])
    rw [hPcard, Nat.cast_sub hle, Nat.cast_div hev (by norm_num)]; push_cast; ring
  have hsq : (P.card : ℝ) ^ 2 ≤ r * ((r : ℝ) + 1) * N := by
    have : (P.card : ℝ) * (P.card + 1) ≤ r * ((r : ℝ) + 1) * N := by exact_mod_cast hnat
    nlinarith [Nat.cast_nonneg (α := ℝ) P.card]
  by_contra! hgt
  have hu2 : u ^ 2 = (N : ℝ).sqrt := by
    dsimp [u]; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hNr.le]; norm_num
  have hrr : (0 : ℝ) < r := Nat.cast_pos.2 (by omega)
  have hPgt : (r : ℝ) * ((N : ℝ).sqrt + u / 2) < P.card := by rw [hPr]; nlinarith
  have hPsq : (r : ℝ) ^ 2 * ((N : ℝ) + u * (N : ℝ).sqrt + u ^ 2 / 4) < (P.card : ℝ) ^ 2 := by
    have h1 : ((r : ℝ) * ((N : ℝ).sqrt + u / 2)) ^ 2 < (P.card : ℝ) ^ 2 := by
      nlinarith [show (0 : ℝ) ≤ (r : ℝ) * ((N : ℝ).sqrt + u / 2) by positivity]
    have h2 : ((r : ℝ) * ((N : ℝ).sqrt + u / 2)) ^ 2 = (r : ℝ) ^ 2 * ((N : ℝ) + u * (N : ℝ).sqrt + u ^ 2 / 4) := by
      linear_combination (r : ℝ) ^ 2 * Real.sq_sqrt hNr.le
    linarith
  have hru : (N : ℝ) < r * u * (N : ℝ).sqrt := by
    have : (N : ℝ) = u * u * (N : ℝ).sqrt := by
      calc (N : ℝ) = (N : ℝ).sqrt ^ 2 := (Real.sq_sqrt hNr.le).symm
        _ = u ^ 2 * (N : ℝ).sqrt := by rw [sq, hu2]
        _ = u * u * (N : ℝ).sqrt := by ring
    nlinarith [Real.rpow_pos_of_pos hNr 4⁻¹, Real.sqrt_pos.2 hNr]
  nlinarith [show (0 : ℝ) ≤ (r : ℝ) ^ 2 * (u ^ 2 / 4) by positivity]

end OMA.G31

open OMA.G31 in
theorem OMA.solution : type_of% @Green31.green_31.variants.upper_li69 := by
  refine ⟨1, Filter.Eventually.of_forall fun N => ?_⟩
  dsimp only [Green31.F, Finset.maxSidonSubsetCard]
  exact (Nat.cast_le (α := ℝ).2 (Finset.sup_le fun B hB => by
    rw [mem_filter, mem_powerset] at hB
    exact Nat.le_floor (lindstrom N B hB.1 hB.2))).trans (Nat.floor_le (by positivity))
