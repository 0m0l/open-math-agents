import OMAStatements.S_mo_110769

open OMA.S_mo_110769
open Finset

namespace OMA.P_mo_110769

/-! ### Shared lemmas about wins and balanced -/

lemma sum_wins {R A : Type*} [Fintype R] [DecidableEq A]
    (rank : R → A → ℕ) (hinj : ∀ i, Function.Injective (rank i))
    (S : Finset A) (hS : S.Nonempty) :
    ∑ a ∈ S, wins rank S a = (Fintype.card R : ℝ) := by
  unfold wins
  rw [Finset.sum_comm]
  have hrow : ∀ i : R,
      (∑ a ∈ S, if ∀ b ∈ S.erase a, rank i a < rank i b then (1 : ℝ) else 0) = 1 := by
    intro i
    obtain ⟨a₀, ha₀S, ha₀min⟩ := S.exists_min_image (fun y => rank i y) hS
    rw [Finset.sum_eq_single a₀]
    · rw [if_pos]
      intro b hb
      have hbS : b ∈ S := Finset.mem_of_mem_erase hb
      have hne : b ≠ a₀ := Finset.ne_of_mem_erase hb
      have hle : rank i a₀ ≤ rank i b := ha₀min b hbS
      have hvalne : rank i a₀ ≠ rank i b := fun heq => hne (hinj i heq).symm
      exact lt_of_le_of_ne hle hvalne
    · intro a haS hne
      rw [if_neg]
      intro hlt
      have h1 : rank i a < rank i a₀ := hlt a₀ (Finset.mem_erase.mpr ⟨hne.symm, ha₀S⟩)
      have h2 : rank i a₀ ≤ rank i a := ha₀min a haS
      omega
    · intro hnot
      exact False.elim (hnot ha₀S)
  simp_rw [hrow]; simp

lemma wins_eq_card_filter {R A : Type*} [Fintype R] [DecidableEq A]
    (rank : R → A → ℕ) (S : Finset A) (a : A) :
    wins rank S a =
      ((Finset.univ.filter (fun i : R => ∀ b ∈ S.erase a, rank i a < rank i b)).card : ℝ) := by
  unfold wins
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  split_ifs <;> simp

lemma abs_wins_sub_avg_le {R A : Type*} [Fintype R] [DecidableEq A]
    (rank : R → A → ℕ) (hinj : ∀ i, Function.Injective (rank i))
    (S : Finset A) (a : A) (ha : a ∈ S) (g : ℝ)
    (hbal : ∀ x ∈ S, ∀ y ∈ S, |wins rank S x - wins rank S y| ≤ g) :
    |wins rank S a - (Fintype.card R : ℝ) / (S.card : ℝ)| ≤ g := by
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨a, ha⟩)
  have hsum : ∑ b ∈ S, wins rank S b = (Fintype.card R : ℝ) :=
    sum_wins rank hinj S ⟨a, ha⟩
  have hdiff : (S.card : ℝ) *
      (wins rank S a - (Fintype.card R : ℝ) / (S.card : ℝ)) =
      ∑ b ∈ S, (wins rank S a - wins rank S b) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsum]
    field_simp [ne_of_gt hSpos]
  have habs : (S.card : ℝ) *
      |wins rank S a - (Fintype.card R : ℝ) / (S.card : ℝ)| ≤
      (S.card : ℝ) * g := by
    nth_rewrite 1 [← abs_of_pos hSpos]
    rw [← abs_mul, hdiff]
    calc |∑ b ∈ S, (wins rank S a - wins rank S b)|
        ≤ ∑ b ∈ S, |wins rank S a - wins rank S b| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b ∈ S, g := Finset.sum_le_sum (fun b hb => hbal a ha b hb)
      _ = (S.card : ℝ) * g := by simp
  exact le_of_mul_le_mul_left habs hSpos

lemma nat_wins_eq_of_gap_le_one {R A : Type*} [Fintype R] [DecidableEq A]
    (rank : R → A → ℕ) (hinj : ∀ i, Function.Injective (rank i))
    (S : Finset A) (q : ℕ)
    (hS : S.Nonempty) (hdiv : Fintype.card R = q * S.card)
    (hbal : ∀ x ∈ S, ∀ y ∈ S, |wins rank S x - wins rank S y| ≤ 1) :
    ∀ a ∈ S, wins rank S a = (q : ℝ) := by
  let w : A → ℕ := fun a =>
    (Finset.univ.filter (fun i : R => ∀ b ∈ S.erase a, rank i a < rank i b)).card
  have hw : ∀ a, wins rank S a = (w a : ℝ) := fun a =>
    wins_eq_card_filter rank S a
  have hsum_nat : ∑ a ∈ S, w a = q * S.card := by
    have hsum_real := sum_wins rank hinj S hS
    simp_rw [hw] at hsum_real
    rw [← Nat.cast_sum, hdiv] at hsum_real
    exact Nat.cast_injective hsum_real
  have hgap_nat : ∀ x ∈ S, ∀ y ∈ S, w x ≤ w y + 1 := by
    intro x hx y hy
    have h := hbal x hx y hy
    rw [hw x, hw y] at h
    have h1 : (w x : ℝ) - (w y : ℝ) ≤ 1 := (abs_le.mp h).2
    have h2 : (w x : ℝ) ≤ ((w y + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact Nat.cast_le.mp h2
  intro a ha
  rw [hw a]
  suffices h : w a = q by exact_mod_cast h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : ∀ b ∈ S, w b ≤ q := by
      intro b hb
      have := hgap_nat b hb a ha
      omega
    have hlt_sum : ∑ b ∈ S, w b < ∑ _b ∈ S, q :=
      Finset.sum_lt_sum hle ⟨a, ha, hlt⟩
    simp only [Finset.sum_const, smul_eq_mul] at hlt_sum
    rw [mul_comm] at hlt_sum
    omega
  · have hge : ∀ b ∈ S, q ≤ w b := by
      intro b hb
      have := hgap_nat a ha b hb
      omega
    have hgt_sum : ∑ _b ∈ S, q < ∑ b ∈ S, w b :=
      Finset.sum_lt_sum hge ⟨a, ha, hgt⟩
    simp only [Finset.sum_const, smul_eq_mul] at hgt_sum
    rw [mul_comm] at hgt_sum
    omega

/-! ### Part 1: Existential builder -/

lemma part1 :
    ∃ build : (n m g : ℕ) → Option (Fin m → Equiv.Perm (Fin n)), ∀ n m g,
      ((build n m g).isSome ↔ ∃ r : Fin m → Equiv.Perm (Fin n),
        balanced (fun i a => (r i a).val) g) ∧
      ∀ r, build n m g = some r → balanced (fun i a => (r i a).val) g := by
  classical
  refine ⟨fun n m g =>
    if h : ∃ r : Fin m → Equiv.Perm (Fin n), balanced (fun i a => (r i a).val) g
    then some (Classical.choose h) else none, ?_⟩
  intro n m g
  by_cases h : ∃ r : Fin m → Equiv.Perm (Fin n), balanced (fun i a => (r i a).val) g
  · simp only [dif_pos h, Option.isSome_some, true_iff, Option.some.injEq]
    refine ⟨h, fun r hr => ?_⟩
    rw [← hr]
    exact Classical.choose_spec h
  · simp only [dif_neg h, Option.isSome_none, false_iff, reduceCtorEq, false_implies, implies_true,
      and_true]
    exact h

/-! ### Part 5: Opposite orderings have gap 1 -/

lemma part5 (n : ℕ) : balanced (@opposite n) 1 := by
  intro S a b ha hb
  by_cases hab : a = b
  · subst hab; simp
  have hle1 : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → wins (@opposite n) S x ≤ 1 := by
    intro x _ y hy hxy
    unfold wins
    rw [Fintype.sum_bool]
    have hnotboth : ¬ ((∀ z ∈ S.erase x, opposite true x < opposite true z) ∧
        (∀ z ∈ S.erase x, opposite false x < opposite false z)) := by
      rintro ⟨ht, hf⟩
      have h1 := ht y (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩)
      have h2 := hf y (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩)
      unfold opposite at h1 h2
      simp only [ite_true, Bool.false_eq_true, ite_false] at h1 h2
      omega
    by_cases ht : ∀ z ∈ S.erase x, opposite true x < opposite true z
    · have hf : ¬ (∀ z ∈ S.erase x, opposite false x < opposite false z) :=
        fun hf => hnotboth ⟨ht, hf⟩
      rw [if_pos ht, if_neg hf]
      norm_num
    · simp only [ht, ite_false, zero_add]
      split_ifs <;> norm_num
  have hge0 : ∀ x, 0 ≤ wins (@opposite n) S x := by
    intro x
    unfold wins
    exact Finset.sum_nonneg (fun i _ => by split_ifs <;> norm_num)
  have ha1 := hle1 a ha b hb hab
  have hb1 := hle1 b hb a ha (Ne.symm hab)
  have ha0 := hge0 a
  have hb0 := hge0 b
  rw [abs_le]
  constructor <;> linarith

/-! ### Part 4: 840 rows on 32 buckets, subsets of size 4 to 7 -/

lemma hockey_stick (k n : ℕ) :
    ∑ s ∈ Finset.Icc k n, s.choose k = (n + 1).choose (k + 1) := by
  induction n with
  | zero =>
    cases k with
    | zero => simp
    | succ k' =>
      simp only [Finset.Icc_eq_empty (by omega : ¬ (k' + 1 ≤ 0)), Finset.sum_empty]
      symm; exact Nat.choose_eq_zero_of_lt (by omega)
  | succ n ih =>
    by_cases hkn : k ≤ n + 1
    · rw [Finset.sum_Icc_succ_top hkn, ih, add_comm]
      exact (Nat.choose_succ_succ (n + 1) k).symm
    · have h1 : Finset.Icc k (n + 1) = ∅ := Finset.Icc_eq_empty hkn
      rw [h1, Finset.sum_empty, Nat.choose_eq_zero_of_lt (by omega)]

lemma sum_choose_inv_eq (n k : ℕ) (hk : k ≤ n) :
    ∑ s ∈ Finset.Icc k n, ((n - k).choose (s - k) : ℝ) / ((n.choose s : ℝ)) =
      ((n + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) := by
  have hnk_pos : (0 : ℝ) < (n.choose k : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hk)
  have hterm : ∀ s ∈ Finset.Icc k n,
      ((n - k).choose (s - k) : ℝ) / (n.choose s : ℝ) =
      (s.choose k : ℝ) / (n.choose k : ℝ) := by
    intro s hs
    rw [Finset.mem_Icc] at hs
    have hns_pos : (0 : ℝ) < (n.choose s : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hs.2)
    rw [div_eq_div_iff (ne_of_gt hns_pos) (ne_of_gt hnk_pos)]
    have hmul : (n.choose s) * (s.choose k) = (n.choose k) * ((n - k).choose (s - k)) :=
      Nat.choose_mul (n := n) (k := s) (s := k) hs.1
    have hmulR : ((n.choose s : ℝ) * (s.choose k : ℝ)) =
        ((n.choose k : ℝ) * ((n - k).choose (s - k) : ℝ)) := by exact_mod_cast hmul
    linarith
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Nat.cast_sum, hockey_stick]
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  rw [div_eq_div_iff (ne_of_gt hnk_pos) (ne_of_gt hk1_pos)]
  have hstep : (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1) :=
    Nat.add_one_mul_choose_eq n k
  have hstepR : (((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ)) =
      (((n + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) := by exact_mod_cast hstep
  linarith

lemma sum_weight_superset {α : Type*} [Fintype α] [DecidableEq α] (T : Finset α) :
    ∑ A : Finset α,
      (if T ⊆ A then (1 : ℝ) / (((Fintype.card α + 1 : ℕ) : ℝ) * ((Fintype.card α).choose A.card : ℝ))
       else 0) = 1 / ((T.card + 1 : ℕ) : ℝ) := by
  let n := Fintype.card α
  have hcard : T.card ≤ n := Finset.card_le_univ T
  have hpart :
      ∑ A : Finset α,
        (if T ⊆ A then (1 : ℝ) / (((n + 1 : ℕ) : ℝ) * (n.choose A.card : ℝ)) else 0) =
      ∑ s ∈ Finset.Icc T.card n,
        ∑ A ∈ (Finset.univ : Finset (Finset α)).filter (fun A => T ⊆ A ∧ A.card = s),
          (1 : ℝ) / (((n + 1 : ℕ) : ℝ) * (n.choose s : ℝ)) := by
    rw [← Finset.sum_filter]
    have hmap : ∀ A ∈ (Finset.univ : Finset (Finset α)).filter (fun A => T ⊆ A),
        A.card ∈ Finset.Icc T.card n := by
      intro A hA
      rw [Finset.mem_filter] at hA
      exact Finset.mem_Icc.mpr ⟨Finset.card_le_card hA.2, Finset.card_le_univ A⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [Finset.filter_filter]
    refine Finset.sum_congr rfl (fun A hA => ?_)
    rw [Finset.mem_filter] at hA
    rw [hA.2.2]
  rw [hpart]
  have hcount : ∀ s ∈ Finset.Icc T.card n,
      ((Finset.univ : Finset (Finset α)).filter (fun A => T ⊆ A ∧ A.card = s)).card =
      (n - T.card).choose (s - T.card) := by
    intro s hs
    rw [Finset.mem_Icc] at hs
    have hbij :
        ((Finset.univ : Finset (Finset α)).filter (fun A => T ⊆ A ∧ A.card = s)).card =
        ((Finset.univ \ T).powersetCard (s - T.card)).card := by
      refine Finset.card_bij (fun A _ => A \ T) ?_ ?_ ?_
      · intro A hA
        rw [Finset.mem_filter] at hA
        rw [Finset.mem_powersetCard]
        refine ⟨?_, ?_⟩
        · intro x hx
          rw [Finset.mem_sdiff] at hx ⊢
          exact ⟨Finset.mem_univ x, hx.2⟩
        · rw [Finset.card_sdiff_of_subset hA.2.1, hA.2.2]
      · intro A₁ hA₁ A₂ hA₂ heq
        rw [Finset.mem_filter] at hA₁ hA₂
        rw [← Finset.sdiff_union_of_subset hA₁.2.1, ← Finset.sdiff_union_of_subset hA₂.2.1, heq]
      · intro B hB
        rw [Finset.mem_powersetCard] at hB
        refine ⟨B ∪ T, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, Finset.subset_union_right, ?_⟩
          have hdisj : Disjoint B T := by
            rw [Finset.disjoint_left]
            intro x hxB hxT
            have := hB.1 hxB
            rw [Finset.mem_sdiff] at this
            exact this.2 hxT
          rw [Finset.card_union_of_disjoint hdisj, hB.2]
          omega
        · have hdisj : Disjoint B T := by
            rw [Finset.disjoint_left]
            intro x hxB hxT
            have := hB.1 hxB
            rw [Finset.mem_sdiff] at this
            exact this.2 hxT
          exact Finset.union_sdiff_cancel_right hdisj
    rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ]
  have hsum2 :
      ∑ s ∈ Finset.Icc T.card n,
        ∑ _A ∈ (Finset.univ : Finset (Finset α)).filter (fun A => T ⊆ A ∧ A.card = s),
          (1 : ℝ) / (((n + 1 : ℕ) : ℝ) * (n.choose s : ℝ)) =
      (1 / ((n + 1 : ℕ) : ℝ)) *
        ∑ s ∈ Finset.Icc T.card n, ((n - T.card).choose (s - T.card) : ℝ) / (n.choose s : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s hs => ?_)
    rw [Finset.sum_const, nsmul_eq_mul, hcount s hs]
    ring
  rw [hsum2, sum_choose_inv_eq n T.card hcard]
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  field_simp [hn1]

lemma part4 (r : Fin 840 → Option (Fin 31) ≃ Fin 32) :
    ∃ S : Finset (Option (Fin 31)), none ∈ S ∧ 4 ≤ S.card ∧ S.card ≤ 7 ∧
      ∃ a ∈ S, ∃ d ∈ S,
        1 < |wins (fun i y => (r i y).val) S a - wins (fun i y => (r i y).val) S d| := by
  by_contra hno
  push Not at hno
  have hinj : ∀ i : Fin 840, Function.Injective (fun y => (r i y).val) :=
    fun i a b h => (r i).injective (Fin.ext h)
  let A : Fin 840 → Finset (Fin 31) := fun i =>
    Finset.univ.filter (fun x : Fin 31 => (r i none).val < (r i (some x)).val)
  have hwins_T : ∀ T : Finset (Fin 31),
      wins (fun i y => (r i y).val) (insert none (T.image some)) none =
      ∑ i : Fin 840, if T ⊆ A i then (1 : ℝ) else 0 := by
    intro T
    unfold wins
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have herase : (insert (none : Option (Fin 31)) (T.image some)).erase none = T.image some := by
      refine Finset.erase_insert ?_
      simp
    rw [herase]
    have hiff : (∀ b ∈ T.image some, (r i none).val < (r i b).val) ↔ T ⊆ A i := by
      constructor
      · intro h x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, h (some x) (Finset.mem_image_of_mem some hx)⟩
      · intro h b hb
        rcases Finset.mem_image.mp hb with ⟨x, hx, rfl⟩
        exact (Finset.mem_filter.mp (h hx)).2
    by_cases hc : T ⊆ A i
    · rw [if_pos (hiff.mpr hc), if_pos hc]
    · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]
  have hf_exact : ∀ T : Finset (Fin 31), 3 ≤ T.card → T.card ≤ 6 →
      (∑ i : Fin 840, if T ⊆ A i then (1 : ℝ) else 0) = (840 : ℝ) / ((T.card + 1 : ℕ) : ℝ) := by
    intro T hT3 hT6
    let S : Finset (Option (Fin 31)) := insert none (T.image some)
    have hnone_not : (none : Option (Fin 31)) ∉ T.image some := by simp
    have hScard : S.card = T.card + 1 := by
      rw [Finset.card_insert_of_notMem hnone_not,
        Finset.card_image_of_injective T (Option.some_injective _)]
    have hS4 : 4 ≤ S.card := by omega
    have hS7 : S.card ≤ 7 := by omega
    have hbal : ∀ x ∈ S, ∀ y ∈ S,
        |wins (fun i z => (r i z).val) S x - wins (fun i z => (r i z).val) S y| ≤ 1 :=
      fun x hx y hy => hno S (Finset.mem_insert_self _ _) hS4 hS7 x hx y hy
    have hdiv : Fintype.card (Fin 840) = (840 / S.card) * S.card := by
      rw [Fintype.card_fin]
      interval_cases hSc : S.card <;> norm_num
    have heq := nat_wins_eq_of_gap_le_one (fun i z => (r i z).val) hinj S (840 / S.card)
      ⟨none, Finset.mem_insert_self _ _⟩ hdiv hbal none (Finset.mem_insert_self _ _)
    have heq' : wins (fun i y => (r i y).val) (insert none (T.image some)) none = ((840 / S.card : ℕ) : ℝ) := heq
    rw [← hwins_T T, heq']
    have hdivR : (840 : ℝ) = ((840 / S.card : ℕ) : ℝ) * (S.card : ℝ) := by
      have h' : 840 = (840 / S.card) * S.card := by
        simpa [Fintype.card_fin] using hdiv
      exact_mod_cast h'
    have hSpos : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← hScard]
    field_simp [hSpos]
    linarith
  let K := { X : Finset (Fin 31) // X.card = 3 }
  have hKcard : Fintype.card K = (31 : ℕ).choose 3 := by
    have h1 : Fintype.card K = ((Finset.univ : Finset (Fin 31)).powersetCard 3).card := by
      refine Fintype.card_of_subtype ((Finset.univ : Finset (Fin 31)).powersetCard 3) ?_
      intro X
      simp [Finset.mem_powersetCard]
    rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  let L : (K → ℝ) →ₗ[ℝ] (Fin 840 → ℝ) :=
    { toFun := fun v i => ∑ X : K, v X * (if X.val ⊆ A i then (1 : ℝ) else 0)
      map_add' := fun u v => by
        ext i
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        ext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    have hdom : Module.finrank ℝ (K → ℝ) = (31 : ℕ).choose 3 := by
      rw [Module.finrank_fintype_fun_eq_card, hKcard]
    have hrng : Module.finrank ℝ (LinearMap.range L) ≤ 840 := by
      calc Module.finrank ℝ (LinearMap.range L)
          ≤ Module.finrank ℝ (Fin 840 → ℝ) := Submodule.finrank_le _
        _ = 840 := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    have hlt : 840 < (31 : ℕ).choose 3 := by decide
    omega
  have hker_ne_bot : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    omega
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
  have hLv : ∀ i : Fin 840, ∑ X : K, v X * (if X.val ⊆ A i then (1 : ℝ) else 0) = 0 := by
    intro i
    have h0 : L v = 0 := LinearMap.mem_ker.mp hv_ker
    exact congrFun h0 i
  have hquad0 : ∑ X : K, ∑ Y : K, v X * v Y * ((840 : ℝ) / (((X.val ∪ Y.val).card + 1 : ℕ) : ℝ)) = 0 := by
    have h1 : ∑ i : Fin 840, (∑ X : K, v X * (if X.val ⊆ A i then (1 : ℝ) else 0)) ^ 2 = 0 := by
      simp_rw [hLv]; simp
    have h2 : ∑ i : Fin 840, (∑ X : K, v X * (if X.val ⊆ A i then (1 : ℝ) else 0)) ^ 2 =
        ∑ X : K, ∑ Y : K, v X * v Y * (∑ i : Fin 840, if X.val ∪ Y.val ⊆ A i then (1 : ℝ) else 0) := by
      calc ∑ i : Fin 840, (∑ X : K, v X * (if X.val ⊆ A i then (1 : ℝ) else 0)) ^ 2
          = ∑ i : Fin 840, ∑ X : K, ∑ Y : K,
              v X * v Y * (if X.val ∪ Y.val ⊆ A i then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun X _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun Y _ => ?_)
            by_cases hX : X.val ⊆ A i <;> by_cases hY : Y.val ⊆ A i
            · rw [if_pos hX, if_pos hY, if_pos (Finset.union_subset hX hY)]; ring
            · rw [if_pos hX, if_neg hY, if_neg (fun h => hY (Finset.Subset.trans Finset.subset_union_right h))]; ring
            · rw [if_neg hX, if_pos hY, if_neg (fun h => hX (Finset.Subset.trans Finset.subset_union_left h))]; ring
            · rw [if_neg hX, if_neg hY, if_neg (fun h => hX (Finset.Subset.trans Finset.subset_union_left h))]; ring
        _ = ∑ X : K, ∑ Y : K, ∑ i : Fin 840,
              v X * v Y * (if X.val ∪ Y.val ⊆ A i then (1 : ℝ) else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun X _ => Finset.sum_comm)
        _ = ∑ X : K, ∑ Y : K, v X * v Y * (∑ i : Fin 840, if X.val ∪ Y.val ⊆ A i then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl (fun X _ => Finset.sum_congr rfl (fun Y _ => ?_))
            rw [← Finset.mul_sum]
    rw [← h1, h2]
    refine Finset.sum_congr rfl (fun X _ => Finset.sum_congr rfl (fun Y _ => ?_))
    have hge3 : 3 ≤ (X.val ∪ Y.val).card := by
      calc 3 = X.val.card := X.property.symm
        _ ≤ (X.val ∪ Y.val).card := Finset.card_le_card Finset.subset_union_left
    have hle6 : (X.val ∪ Y.val).card ≤ 6 := by
      calc (X.val ∪ Y.val).card ≤ X.val.card + Y.val.card := Finset.card_union_le _ _
        _ = 6 := by rw [X.property, Y.property]
    rw [hf_exact (X.val ∪ Y.val) hge3 hle6]
  let w : Finset (Fin 31) → ℝ := fun B =>
    (840 : ℝ) / (((32 : ℕ) : ℝ) * ((31 : ℕ).choose B.card : ℝ))
  have hw_pos : ∀ B : Finset (Fin 31), 0 < w B := by
    intro B
    apply div_pos (by norm_num)
    apply mul_pos (by norm_num)
    exact Nat.cast_pos.mpr (Nat.choose_pos (by
      have := Finset.card_le_univ B
      simpa using this))
  have hsum_sq_zero :
      ∑ B : Finset (Fin 31), w B * (∑ X : K, v X * (if X.val ⊆ B then (1 : ℝ) else 0)) ^ 2 = 0 := by
    have hexpand :
        ∑ B : Finset (Fin 31), w B * (∑ X : K, v X * (if X.val ⊆ B then (1 : ℝ) else 0)) ^ 2 =
        ∑ X : K, ∑ Y : K, v X * v Y *
          (∑ B : Finset (Fin 31), if X.val ∪ Y.val ⊆ B then w B else 0) := by
      calc ∑ B : Finset (Fin 31), w B * (∑ X : K, v X * (if X.val ⊆ B then (1 : ℝ) else 0)) ^ 2
          = ∑ B : Finset (Fin 31), ∑ X : K, ∑ Y : K,
              v X * v Y * (if X.val ∪ Y.val ⊆ B then w B else 0) := by
            refine Finset.sum_congr rfl (fun B _ => ?_)
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun X _ => ?_)
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun Y _ => ?_)
            by_cases hX : X.val ⊆ B <;> by_cases hY : Y.val ⊆ B
            · rw [if_pos hX, if_pos hY, if_pos (Finset.union_subset hX hY)]; ring
            · rw [if_pos hX, if_neg hY, if_neg (fun h => hY (Finset.Subset.trans Finset.subset_union_right h))]; ring
            · rw [if_neg hX, if_pos hY, if_neg (fun h => hX (Finset.Subset.trans Finset.subset_union_left h))]; ring
            · rw [if_neg hX, if_neg hY, if_neg (fun h => hX (Finset.Subset.trans Finset.subset_union_left h))]; ring
        _ = ∑ X : K, ∑ Y : K, ∑ B : Finset (Fin 31),
              v X * v Y * (if X.val ∪ Y.val ⊆ B then w B else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun X _ => Finset.sum_comm)
        _ = ∑ X : K, ∑ Y : K, v X * v Y *
              (∑ B : Finset (Fin 31), if X.val ∪ Y.val ⊆ B then w B else 0) := by
            refine Finset.sum_congr rfl (fun X _ => Finset.sum_congr rfl (fun Y _ => ?_))
            rw [← Finset.mul_sum]
    rw [hexpand]
    trans (∑ X : K, ∑ Y : K, v X * v Y * ((840 : ℝ) / (((X.val ∪ Y.val).card + 1 : ℕ) : ℝ)))
    · refine Finset.sum_congr rfl (fun X _ => Finset.sum_congr rfl (fun Y _ => ?_))
      congr 1
      have hsw := sum_weight_superset (X.val ∪ Y.val)
      simp only [Fintype.card_fin] at hsw
      calc (∑ B : Finset (Fin 31), if X.val ∪ Y.val ⊆ B then w B else 0)
          = (840 : ℝ) * ∑ B : Finset (Fin 31),
              if X.val ∪ Y.val ⊆ B then (1 : ℝ) / (((31 + 1 : ℕ) : ℝ) * ((31 : ℕ).choose B.card : ℝ))
              else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun B _ => ?_)
            split_ifs
            · simp only [w]; ring
            · ring
        _ = (840 : ℝ) * (1 / (((X.val ∪ Y.val).card + 1 : ℕ) : ℝ)) := by rw [hsw]
        _ = (840 : ℝ) / (((X.val ∪ Y.val).card + 1 : ℕ) : ℝ) := by ring
    · exact hquad0
  have hall_zero : ∀ B : Finset (Fin 31),
      ∑ X : K, v X * (if X.val ⊆ B then (1 : ℝ) else 0) = 0 := by
    intro B
    have hnonneg : ∀ B' ∈ (Finset.univ : Finset (Finset (Fin 31))),
        0 ≤ w B' * (∑ X : K, v X * (if X.val ⊆ B' then (1 : ℝ) else 0)) ^ 2 :=
      fun B' _ => mul_nonneg (le_of_lt (hw_pos B')) (sq_nonneg _)
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_sq_zero B (Finset.mem_univ B)
    rcases mul_eq_zero.mp hterm0 with hw0 | hsq0
    · exact False.elim ((ne_of_gt (hw_pos B)) hw0)
    · exact sq_eq_zero_iff.mp hsq0
  apply hv_ne
  ext X₀
  have hB := hall_zero X₀.val
  rw [Finset.sum_eq_single X₀] at hB
  · simpa using hB
  · intro X _ hne
    have hnsub : ¬ (X.val ⊆ X₀.val) := by
      intro hsub
      have heq : X.val = X₀.val := Finset.eq_of_subset_of_card_le hsub (by rw [X.property, X₀.property])
      exact hne (Subtype.ext heq)
    simp [hnsub]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ X₀))

/-! ### Part 3: General lower bound c t * sqrt m / (4 * 4^t) <= g -/

lemma beta_alt_sum (a b : ℕ) :
    ∑ k ∈ Finset.range (b + 1),
      (-1 : ℝ) ^ k * (b.choose k : ℝ) / ((a + k + 1 : ℕ) : ℝ) =
    (a.factorial : ℝ) * (b.factorial : ℝ) / ((a + b + 1).factorial : ℝ) := by
  induction b generalizing a with
  | zero =>
    simp [Nat.factorial_succ]
    have hfa : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hfa, ha1]
  | succ b ih =>
    have hsplit :
        ∑ k ∈ Finset.range (b + 2),
          (-1 : ℝ) ^ k * ((b + 1).choose k : ℝ) / ((a + k + 1 : ℕ) : ℝ) =
        (∑ k ∈ Finset.range (b + 1),
          (-1 : ℝ) ^ k * (b.choose k : ℝ) / ((a + k + 1 : ℕ) : ℝ)) -
        (∑ j ∈ Finset.range (b + 1),
          (-1 : ℝ) ^ j * (b.choose j : ℝ) / (((a + 1) + j + 1 : ℕ) : ℝ)) := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, add_zero, one_mul]
      have hsub :
          ∑ k ∈ Finset.range (b + 1),
            (-1 : ℝ) ^ (k + 1) * ((b + 1).choose (k + 1) : ℝ) / ((a + (k + 1) + 1 : ℕ) : ℝ) =
          (∑ k ∈ Finset.range b,
            (-1 : ℝ) ^ (k + 1) * (b.choose (k + 1) : ℝ) / ((a + (k + 1) + 1 : ℕ) : ℝ)) -
          (∑ k ∈ Finset.range (b + 1),
            (-1 : ℝ) ^ k * (b.choose k : ℝ) / (((a + 1) + k + 1 : ℕ) : ℝ)) := by
        have hstep :
            ∑ k ∈ Finset.range (b + 1),
              (-1 : ℝ) ^ (k + 1) * ((b + 1).choose (k + 1) : ℝ) / ((a + (k + 1) + 1 : ℕ) : ℝ) =
            (∑ k ∈ Finset.range (b + 1),
              (-1 : ℝ) ^ (k + 1) * (b.choose (k + 1) : ℝ) / ((a + (k + 1) + 1 : ℕ) : ℝ)) -
            (∑ k ∈ Finset.range (b + 1),
              (-1 : ℝ) ^ k * (b.choose k : ℝ) / (((a + 1) + k + 1 : ℕ) : ℝ)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
          have hidx : a + (k + 1) + 1 = a + 1 + k + 1 := by omega
          rw [hidx]
          ring
        rw [hstep]
        congr 1
        rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self b)]
        simp
      rw [hsub]
      have hfirst :
          (∑ k ∈ Finset.range (b + 1),
            (-1 : ℝ) ^ k * (b.choose k : ℝ) / ((a + k + 1 : ℕ) : ℝ)) =
          (∑ k ∈ Finset.range b,
            (-1 : ℝ) ^ (k + 1) * (b.choose (k + 1) : ℝ) / ((a + (k + 1) + 1 : ℕ) : ℝ)) +
          1 / ((a + 1 : ℕ) : ℝ) := by
        rw [Finset.sum_range_succ']
        simp
      linarith
    rw [hsplit, ih a, ih (a + 1)]
    have hfac1 : ((a + (b + 1) + 1).factorial : ℝ) =
        (((a + b + 2 : ℕ) : ℝ)) * ((a + b + 1).factorial : ℝ) := by
      have : a + (b + 1) + 1 = (a + b + 1) + 1 := by omega
      rw [this, Nat.factorial_succ, Nat.cast_mul]
    have hfac2 : (((a + 1) + b + 1).factorial : ℝ) =
        (((a + b + 2 : ℕ) : ℝ)) * ((a + b + 1).factorial : ℝ) := by
      have : (a + 1) + b + 1 = (a + b + 1) + 1 := by omega
      rw [this, Nat.factorial_succ, Nat.cast_mul]
    have hfaca : ((a + 1).factorial : ℝ) = ((a + 1 : ℕ) : ℝ) * (a.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hfacb : ((b + 1).factorial : ℝ) = ((b + 1 : ℕ) : ℝ) * (b.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hnz1 : ((a + b + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hnz2 : ((a + b + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    rw [hfac1, hfac2, hfaca, hfacb]
    field_simp [hnz1, hnz2]
    push_cast
    ring

def cXY {b : ℕ} (X Y : Finset (Fin b)) (j : Fin b) (U : Finset Bool) : ℝ :=
  if j ∈ X ∧ j ∈ Y then
    if U = {true} then 1
    else if U = {false} then 1
    else if U = {false, true} then -2
    else 0
  else
    if U = {true} then 1
    else if U = {false} then -1
    else 0

lemma sum_finset_bool (f : Finset Bool → ℝ) :
    ∑ U : Finset Bool, f U = f ∅ + f {true} + f {false} + f {false, true} := by
  have huniv : (Finset.univ : Finset (Finset Bool)) =
      {∅, {true}, {false}, {false, true}} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

lemma sum_cXY_ind {b : ℕ} (A : Finset (Fin b × Bool)) (X Y : Finset (Fin b)) (j : Fin b)
    (hj : j ∈ X ∪ Y) :
    (∑ U : Finset Bool, cXY X Y j U * (if ∀ e ∈ U, (j, e) ∈ A then (1 : ℝ) else 0)) =
      (if j ∈ X then ((if (j, true) ∈ A then (1 : ℝ) else 0) - (if (j, false) ∈ A then 1 else 0)) else 1) *
      (if j ∈ Y then ((if (j, true) ∈ A then (1 : ℝ) else 0) - (if (j, false) ∈ A then 1 else 0)) else 1) := by
  rw [sum_finset_bool]
  have h1 : (∅ : Finset Bool) ≠ {false, true} := by decide
  have h2 : ({true} : Finset Bool) ≠ {false, true} := by decide
  have h3 : ({false} : Finset Bool) ≠ {false, true} := by decide
  have h4 : ({false, true} : Finset Bool) ≠ {true} := by decide
  have h5 : ({false, true} : Finset Bool) ≠ {false} := by decide
  unfold cXY
  by_cases hX : j ∈ X <;> by_cases hY : j ∈ Y
  · simp only [hX, hY, and_self, ite_true, h1, h2, h3, h4, h5]
    by_cases hT : (j, true) ∈ A <;> by_cases hF : (j, false) ∈ A <;> (simp [hT, hF]; try ring)
  · simp only [hX, hY, and_false, ite_false, ite_true, mul_one, h1, h2, h3, h4, h5]
    by_cases hT : (j, true) ∈ A <;> by_cases hF : (j, false) ∈ A <;> simp [hT, hF]
  · simp only [hX, hY, false_and, ite_false, ite_true, one_mul, h1, h2, h3, h4, h5]
    by_cases hT : (j, true) ∈ A <;> by_cases hF : (j, false) ∈ A <;> simp [hT, hF]
  · exfalso
    rcases Finset.mem_union.mp hj with h | h
    · exact hX h
    · exact hY h

lemma sum_abs_cXY {b : ℕ} (X Y : Finset (Fin b)) (j : Fin b) :
    (∑ U : Finset Bool, |cXY X Y j U|) = if j ∈ X ∧ j ∈ Y then 4 else 2 := by
  rw [sum_finset_bool]
  have h1 : (∅ : Finset Bool) ≠ {false, true} := by decide
  have h2 : ({true} : Finset Bool) ≠ {false, true} := by decide
  have h3 : ({false} : Finset Bool) ≠ {false, true} := by decide
  have h4 : ({false, true} : Finset Bool) ≠ {true} := by decide
  have h5 : ({false, true} : Finset Bool) ≠ {false} := by decide
  unfold cXY
  by_cases h : j ∈ X ∧ j ∈ Y
  · simp [h, h1, h4, h5]; norm_num
  · simp [h, h4, h5]; norm_num

set_option maxHeartbeats 800000 in
lemma part3 (b t m : ℕ) (hm : 0 < m) (h2m : 2 * m ≤ b.choose t)
    (r : Fin m → Option (Fin b × Bool) ≃ Fin (2 * b + 1)) (g : ℝ)
    (hbal : balanced (fun i a => (r i a).val) g) :
    c t * Real.sqrt m / (4 * 4 ^ t) ≤ g := by
  have hg_nonneg : 0 ≤ g := by
    have h0 := hbal {none} none none (Finset.mem_singleton_self none) (Finset.mem_singleton_self none)
    simpa using h0
  have hinj : ∀ i : Fin m, Function.Injective (fun y => (r i y).val) :=
    fun i a b h => (r i).injective (Fin.ext h)
  let A : Fin m → Finset (Fin b × Bool) := fun i =>
    Finset.univ.filter (fun p => (r i none).val < (r i (some p)).val)
  have hwins_T : ∀ T : Finset (Fin b × Bool),
      wins (fun i y => (r i y).val) (insert none (T.image some)) none =
      ∑ i : Fin m, if T ⊆ A i then (1 : ℝ) else 0 := by
    intro T
    unfold wins
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have herase : (insert (none : Option (Fin b × Bool)) (T.image some)).erase none = T.image some := by
      refine Finset.erase_insert ?_; simp
    rw [herase]
    have hiff : (∀ y ∈ T.image some, (r i none).val < (r i y).val) ↔ T ⊆ A i := by
      constructor
      · intro h p hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, h (some p) (Finset.mem_image_of_mem some hp)⟩
      · intro h y hy
        rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
        exact (Finset.mem_filter.mp (h hp)).2
    by_cases hc : T ⊆ A i
    · rw [if_pos (hiff.mpr hc), if_pos hc]
    · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]
  have hf_approx : ∀ T : Finset (Fin b × Bool),
      |(∑ i : Fin m, if T ⊆ A i then (1 : ℝ) else 0) - (m : ℝ) / ((T.card + 1 : ℕ) : ℝ)| ≤ g := by
    intro T
    let S : Finset (Option (Fin b × Bool)) := insert none (T.image some)
    have hnone_not : (none : Option (Fin b × Bool)) ∉ T.image some := by simp
    have hScard : S.card = T.card + 1 := by
      rw [Finset.card_insert_of_notMem hnone_not,
        Finset.card_image_of_injective T (Option.some_injective _)]
    have h1 := abs_wins_sub_avg_le (fun i y => (r i y).val) hinj S none (Finset.mem_insert_self none _) g
      (fun x hx y hy => hbal S x y hx hy)
    rw [Fintype.card_fin, hScard] at h1
    dsimp only [S] at h1
    rw [hwins_T T] at h1
    exact h1
  let φ : Fin m → Finset (Fin b) → ℝ := fun i X =>
    ∏ j ∈ X, ((if (j, true) ∈ A i then (1 : ℝ) else 0) - (if (j, false) ∈ A i then 1 else 0))
  let K := { X : Finset (Fin b) // X.card = t }
  have hKcard : Fintype.card K = b.choose t := by
    have h1 : Fintype.card K = ((Finset.univ : Finset (Fin b)).powersetCard t).card := by
      refine Fintype.card_of_subtype ((Finset.univ : Finset (Fin b)).powersetCard t) ?_
      intro X; simp [Finset.mem_powersetCard]
    rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  let G : K → K → ℝ := fun X Y => ∑ i : Fin m, φ i X.val * φ i Y.val
  let M : K → K → ℝ := fun X Y => if X = Y then (m : ℝ) * c t else 0
  have hGM : ∀ X Y : K, |G X Y - M X Y| ≤ (4 : ℝ) ^ t * g := by
    intro X Y
    let D := X.val ∪ Y.val
    have hprod_expand : ∀ i : Fin m,
        φ i X.val * φ i Y.val =
        ∑ f : (∀ j ∈ D, Finset Bool),
          (∏ j ∈ D.attach, cXY X.val Y.val j.val (f j.val j.property)) *
          (if (D.attach.biUnion (fun j => (f j.val j.property).image (fun u => (j.val, u)))) ⊆ A i
           then (1 : ℝ) else 0) := by
      intro i
      have h1 : φ i X.val * φ i Y.val =
          ∏ j ∈ D,
            ((if j ∈ X.val then ((if (j, true) ∈ A i then (1 : ℝ) else 0) - (if (j, false) ∈ A i then 1 else 0)) else 1) *
             (if j ∈ Y.val then ((if (j, true) ∈ A i then (1 : ℝ) else 0) - (if (j, false) ∈ A i then 1 else 0)) else 1)) := by
        rw [Finset.prod_mul_distrib]
        congr 1
        · rw [Finset.prod_ite_mem, Finset.inter_eq_right.mpr Finset.subset_union_left]
        · rw [Finset.prod_ite_mem, Finset.inter_eq_right.mpr Finset.subset_union_right]
      rw [h1]
      have h2 : ∏ j ∈ D,
          ((if j ∈ X.val then ((if (j, true) ∈ A i then (1 : ℝ) else 0) - (if (j, false) ∈ A i then 1 else 0)) else 1) *
           (if j ∈ Y.val then ((if (j, true) ∈ A i then (1 : ℝ) else 0) - (if (j, false) ∈ A i then 1 else 0)) else 1)) =
          ∏ j ∈ D.attach, ∑ U : Finset Bool,
            cXY X.val Y.val j.val U * (if ∀ u ∈ U, (j.val, u) ∈ A i then (1 : ℝ) else 0) := by
        rw [← Finset.prod_attach D]
        refine Finset.prod_congr rfl (fun j _ => (sum_cXY_ind (A i) X.val Y.val j.val j.property).symm)
      rw [h2, ← Finset.univ_eq_attach, Fintype.prod_sum]
      refine Finset.sum_bij (fun f _ => fun j hj => f ⟨j, hj⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro f₁ _ f₂ _ h
        funext ⟨j, hj⟩
        exact congrFun (congrFun h j) hj
      · intro f _
        exact ⟨fun j => f j.val j.property, Finset.mem_univ _, rfl⟩
      · intro f _
        rw [Finset.univ_eq_attach, Finset.prod_mul_distrib]
        congr 1
        have hiff : (∀ j ∈ D.attach, ∀ u ∈ f j, (j.val, u) ∈ A i) ↔
            (D.attach.biUnion (fun j => (f j).image (fun u => (j.val, u)))) ⊆ A i := by
          simp [Finset.image_subset_iff]
        by_cases hc : ∀ j ∈ D.attach, ∀ u ∈ f j, (j.val, u) ∈ A i
        · rw [if_pos (hiff.mp hc)]
          refine Finset.prod_eq_one (fun j hj => if_pos (hc j hj))
        · rw [if_neg (fun h => hc (hiff.mpr h))]
          push Not at hc
          rcases hc with ⟨j, hj, u, hu, hnot⟩
          exact Finset.prod_eq_zero hj (if_neg (fun h => hnot (h u hu)))
    let Tfun : (∀ j ∈ D, Finset Bool) → Finset (Fin b × Bool) :=
      fun f => D.attach.biUnion (fun j => (f j.val j.property).image (fun u => (j.val, u)))
    let wfun : (∀ j ∈ D, Finset Bool) → ℝ :=
      fun f => ∏ j ∈ D.attach, cXY X.val Y.val j.val (f j.val j.property)
    have hTcard : ∀ f, (Tfun f).card = ∑ j ∈ D.attach, (f j.val j.property).card := by
      intro f
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl (fun j _ => ?_)
        exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
      · intro j₁ _ j₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        rcases Finset.mem_image.mp hp1 with ⟨u₁, _, rfl⟩
        rcases Finset.mem_image.mp hp2 with ⟨u₂, _, heq⟩
        exact hne (Subtype.ext (Prod.mk.inj heq).1.symm)
    have hG_eq : G X Y = ∑ f : (∀ j ∈ D, Finset Bool),
        wfun f * (∑ i : Fin m, if Tfun f ⊆ A i then (1 : ℝ) else 0) := by
      calc G X Y
          = ∑ i : Fin m, ∑ f : (∀ j ∈ D, Finset Bool),
              wfun f * (if Tfun f ⊆ A i then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl (fun i _ => hprod_expand i)
        _ = ∑ f : (∀ j ∈ D, Finset Bool), ∑ i : Fin m,
              wfun f * (if Tfun f ⊆ A i then (1 : ℝ) else 0) := Finset.sum_comm
        _ = ∑ f : (∀ j ∈ D, Finset Bool),
              wfun f * (∑ i : Fin m, if Tfun f ⊆ A i then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl (fun f _ => (Finset.mul_sum _ _ _).symm)
    have hw_l1 : ∑ f : (∀ j ∈ D, Finset Bool), |wfun f| = (4 : ℝ) ^ t := by
      have h1 : ∑ f : (∀ j ∈ D, Finset Bool), |wfun f| =
          ∏ j ∈ D, ∑ U : Finset Bool, |cXY X.val Y.val j U| := by
        rw [← Finset.prod_attach D, ← Finset.univ_eq_attach, Fintype.prod_sum]
        refine Finset.sum_bij (fun f _ => fun j => f j.val j.property) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro f₁ _ f₂ _ h
          funext j hj
          exact congrFun h ⟨j, hj⟩
        · intro f _
          exact ⟨fun j hj => f ⟨j, hj⟩, Finset.mem_univ _, rfl⟩
        · intro f _
          rw [Finset.univ_eq_attach]
          exact Finset.abs_prod _ _
      rw [h1]
      simp_rw [sum_abs_cXY]
      have hprod_val : (∏ j ∈ D, if j ∈ X.val ∧ j ∈ Y.val then (4 : ℝ) else 2) =
          (4 : ℝ) ^ (X.val ∩ Y.val).card * (2 : ℝ) ^ (D \ (X.val ∩ Y.val)).card := by
        rw [← Finset.prod_filter_mul_prod_filter_not D (fun j => j ∈ X.val ∧ j ∈ Y.val)]
        have hf1 : D.filter (fun j => j ∈ X.val ∧ j ∈ Y.val) = X.val ∩ Y.val := by
          ext j; simp [D, Finset.mem_union, Finset.mem_inter]; tauto
        have hf2 : D.filter (fun j => ¬ (j ∈ X.val ∧ j ∈ Y.val)) = D \ (X.val ∩ Y.val) := by
          ext j; simp [D, Finset.mem_sdiff, Finset.mem_inter]
        rw [hf1, hf2,
          Finset.prod_congr rfl (fun j hj => if_pos (Finset.mem_inter.mp hj)),
          Finset.prod_congr rfl (fun j hj => if_neg (fun h => (Finset.mem_sdiff.mp hj).2 (Finset.mem_inter.mpr h))),
          Finset.prod_const, Finset.prod_const]
      rw [hprod_val]
      have hcard_diff : (D \ (X.val ∩ Y.val)).card = 2 * (t - (X.val ∩ Y.val).card) := by
        have hsub : X.val ∩ Y.val ⊆ D := Finset.Subset.trans Finset.inter_subset_left Finset.subset_union_left
        have hle : (X.val ∩ Y.val).card ≤ t := by
          calc (X.val ∩ Y.val).card ≤ X.val.card := Finset.card_le_card Finset.inter_subset_left
            _ = t := X.property
        have hu := Finset.card_union_add_card_inter X.val Y.val
        rw [X.property, Y.property] at hu
        rw [Finset.card_sdiff_of_subset hsub]
        dsimp only [D]
        omega
      rw [hcard_diff, pow_mul]
      have h2sq : ((2 : ℝ) ^ 2) = 4 := by norm_num
      rw [h2sq, ← pow_add]
      have hle : (X.val ∩ Y.val).card ≤ t := by
        calc (X.val ∩ Y.val).card ≤ X.val.card := Finset.card_le_card Finset.inter_subset_left
          _ = t := X.property
      rw [Nat.add_sub_of_le hle]
    have hM_eq : M X Y = ∑ f : (∀ j ∈ D, Finset Bool),
        wfun f * ((m : ℝ) / (((Tfun f).card + 1 : ℕ) : ℝ)) := by
      by_cases hXY : X = Y
      · subst hXY
        simp only [M, ite_true]
        have hDX : D = X.val := Finset.union_idempotent _
        let swap_sum := ∑ f : (∀ j ∈ D, Finset Bool),
          wfun f * ((m : ℝ) / (((Tfun f).card + 1 : ℕ) : ℝ))
        -- Group by K2 = { j in D.attach | (f j).card = 2 }
        have hgroup :
            (∑ f : (∀ j ∈ D, Finset Bool),
              wfun f / (((Tfun f).card + 1 : ℕ) : ℝ)) = c t := by
          -- Only f with every f j nonempty contribute
          have hcard_eq : D.card = t := by rw [hDX, X.property]
          -- Sum over subsets S of D.attach (representing where f j = {false, true})
          let S_of : (∀ j ∈ D, Finset Bool) → Finset { j // j ∈ D } :=
            fun f => D.attach.filter (fun j => f j.val j.property = {false, true})
          have hfiber :
              (∑ f : (∀ j ∈ D, Finset Bool), wfun f / (((Tfun f).card + 1 : ℕ) : ℝ)) =
              ∑ S ∈ (Finset.univ : Finset (Finset { j // j ∈ D })),
                ∑ f ∈ (Finset.univ : Finset (∀ j ∈ D, Finset Bool)).filter (fun f => S_of f = S),
                  wfun f / (((Tfun f).card + 1 : ℕ) : ℝ) := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := S_of) (fun _ _ => Finset.mem_univ _)]
          rw [hfiber]
          have hinner : ∀ S : Finset { j // j ∈ D },
              (∑ f ∈ (Finset.univ : Finset (∀ j ∈ D, Finset Bool)).filter (fun f => S_of f = S),
                wfun f / (((Tfun f).card + 1 : ℕ) : ℝ)) =
              (2 : ℝ) ^ t * (-1 : ℝ) ^ S.card / ((t + S.card + 1 : ℕ) : ℝ) := by
            intro S
            have hterm : ∀ f ∈ (Finset.univ : Finset (∀ j ∈ D, Finset Bool)).filter (fun f => S_of f = S),
                wfun f / (((Tfun f).card + 1 : ℕ) : ℝ) =
                wfun f / ((t + S.card + 1 : ℕ) : ℝ) := by
              intro f hf
              by_cases hw0 : wfun f = 0
              · simp [hw0]
              · have hne_empty : ∀ j ∈ D.attach, f j.val j.property ≠ ∅ := by
                  intro j hj hempty
                  apply hw0
                  apply Finset.prod_eq_zero hj
                  have h1 : (∅ : Finset Bool) ≠ {false, true} := by decide
                  simp [cXY, hempty, h1]
                have hcard_f : (Tfun f).card = t + S.card := by
                  rw [hTcard f]
                  have hsplit_sum :
                      ∑ j ∈ D.attach, (f j.val j.property).card =
                      ∑ j ∈ D.attach, (1 + if f j.val j.property = {false, true} then 1 else 0) := by
                    refine Finset.sum_congr rfl (fun j hj => ?_)
                    have hne := hne_empty j hj
                    have hall : f j.val j.property = ∅ ∨ f j.val j.property = {true} ∨
                        f j.val j.property = {false} ∨ f j.val j.property = {false, true} := by
                      have : f j.val j.property ∈ ({∅, {true}, {false}, {false, true}} : Finset (Finset Bool)) := by
                        have huniv : (Finset.univ : Finset (Finset Bool)) =
                            {∅, {true}, {false}, {false, true}} := by decide
                        rw [← huniv]; exact Finset.mem_univ _
                      simpa using this
                    rcases hall with h | h | h | h
                    · exact False.elim (hne h)
                    · rw [h]; decide
                    · rw [h]; decide
                    · rw [h]; decide
                  rw [hsplit_sum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
                    Finset.card_attach, hcard_eq, ← Finset.card_filter]
                  have hS_eq : S_of f = S := (Finset.mem_filter.mp hf).2
                  rw [← hS_eq]
                rw [hcard_f]
            rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
            congr 1
            have hsum_w :
                (∑ f ∈ (Finset.univ : Finset (∀ j ∈ D, Finset Bool)).filter (fun f => S_of f = S),
                  wfun f) =
                ∏ j ∈ D.attach,
                  (if j ∈ S then cXY X.val X.val j.val {false, true}
                   else ∑ U ∈ ({ {true}, {false} } : Finset (Finset Bool)), cXY X.val X.val j.val U) := by
              -- Rewrite as product over j in D.attach of sum over allowed U
              have hprod :
                  ∏ j ∈ D.attach,
                    (∑ U : Finset Bool,
                      if (U = {false, true} ↔ j ∈ S) then cXY X.val X.val j.val U else 0) =
                  ∑ f : (∀ j ∈ D, Finset Bool),
                    ∏ j ∈ D.attach,
                      (if (f j.val j.property = {false, true} ↔ j ∈ S) then cXY X.val X.val j.val (f j.val j.property) else 0) := by
                rw [← Finset.univ_eq_attach, Fintype.prod_sum]
                refine Finset.sum_bij (fun f _ => fun j hj => f ⟨j, hj⟩) ?_ ?_ ?_ ?_
                · intro _ _; exact Finset.mem_univ _
                · intro f₁ _ f₂ _ h
                  funext ⟨j, hj⟩; exact congrFun (congrFun h j) hj
                · intro f _; exact ⟨fun j => f j.val j.property, Finset.mem_univ _, rfl⟩
                · intro _ _; rw [Finset.univ_eq_attach]
              have hlhs :
                  (∑ f ∈ (Finset.univ : Finset (∀ j ∈ D, Finset Bool)).filter (fun f => S_of f = S),
                    wfun f) =
                  ∑ f : (∀ j ∈ D, Finset Bool),
                    ∏ j ∈ D.attach,
                      (if (f j.val j.property = {false, true} ↔ j ∈ S) then cXY X.val X.val j.val (f j.val j.property) else 0) := by
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl (fun f _ => ?_)
                by_cases hSf : S_of f = S
                · rw [if_pos hSf]
                  refine Finset.prod_congr rfl (fun j hj => ?_)
                  have hiff : f j.val j.property = {false, true} ↔ j ∈ S := by
                    rw [← hSf]; simp [S_of, hj]
                  rw [if_pos hiff]
                · rw [if_neg hSf]
                  have hex : ∃ j ∈ D.attach, ¬ (f j.val j.property = {false, true} ↔ j ∈ S) := by
                    by_contra hall
                    push Not at hall
                    apply hSf
                    ext j
                    simp [S_of, hall j (Finset.mem_attach D j)]
                  rcases hex with ⟨j, hj, hnot⟩
                  exact (Finset.prod_eq_zero hj (if_neg hnot)).symm
              rw [hlhs, ← hprod]
              refine Finset.prod_congr rfl (fun j _ => ?_)
              rw [sum_finset_bool]
              have h1 : (∅ : Finset Bool) ≠ {false, true} := by decide
              have h2 : ({true} : Finset Bool) ≠ {false, true} := by decide
              have h3 : ({false} : Finset Bool) ≠ {false, true} := by decide
              have h4 : ({false, true} : Finset Bool) ≠ {true} := by decide
              have h5 : ({false, true} : Finset Bool) ≠ {false} := by decide
              by_cases hjS : j ∈ S
              · simp [hjS, cXY, h1, h2, h3, h4, h5]
              · simp [hjS, cXY, h1, h2, h3]
                by_cases hjX : j.val ∈ X.val <;> simp [hjX]
            rw [hsum_w]
            have heval :
                (∏ j ∈ D.attach,
                  (if j ∈ S then cXY X.val X.val j.val {false, true}
                   else ∑ U ∈ ({ {true}, {false} } : Finset (Finset Bool)), cXY X.val X.val j.val U)) =
                ∏ j ∈ D.attach, (if j ∈ S then (-2 : ℝ) else 2) := by
              refine Finset.prod_congr rfl (fun j _ => ?_)
              have hjX : j.val ∈ X.val := by rw [← hDX]; exact j.property
              by_cases hjS : j ∈ S
              · have hne1 : ({false, true} : Finset Bool) ≠ {true} := by decide
                have hne2 : ({false, true} : Finset Bool) ≠ {false} := by decide
                simp [hjS, cXY, hjX, hne1, hne2]
              · simp [hjS, cXY, hjX]; norm_num
            rw [heval]
            rw [← Finset.prod_filter_mul_prod_filter_not D.attach (fun j => j ∈ S)]
            have hf1 : D.attach.filter (fun j => j ∈ S) = S := by
              ext j; simp
            have hf2 : D.attach.filter (fun j => j ∉ S) = D.attach \ S := by
              ext j; simp
            rw [hf1, hf2,
              Finset.prod_congr rfl (fun j hj => if_pos hj),
              Finset.prod_congr rfl (fun j hj => if_neg (Finset.mem_sdiff.mp hj).2),
              Finset.prod_const, Finset.prod_const]
            have hS_le : S.card ≤ t := by
              calc S.card ≤ D.attach.card := Finset.card_le_univ S
                _ = t := by rw [Finset.card_attach, hcard_eq]
            have hdiff_card : (D.attach \ S).card = t - S.card := by
              rw [Finset.card_sdiff_of_subset (fun j _ => Finset.mem_attach D j), Finset.card_attach, hcard_eq]
            rw [hdiff_card]
            have hneg2 : (-2 : ℝ) ^ S.card = (-1 : ℝ) ^ S.card * (2 : ℝ) ^ S.card := by
              rw [← mul_pow]; norm_num
            rw [hneg2]
            calc (-1 : ℝ) ^ S.card * (2 : ℝ) ^ S.card * (2 : ℝ) ^ (t - S.card)
                = (2 : ℝ) ^ (S.card + (t - S.card)) * (-1 : ℝ) ^ S.card := by
                  rw [pow_add]; ring
              _ = (2 : ℝ) ^ t * (-1 : ℝ) ^ S.card := by rw [Nat.add_sub_of_le hS_le]
          rw [Finset.sum_congr rfl (fun S _ => hinner S)]
          -- Group S by S.card in range (t + 1)
          have hmap : ∀ S ∈ (Finset.univ : Finset (Finset { j // j ∈ D })),
              S.card ∈ Finset.range (t + 1) := by
            intro S _
            rw [Finset.mem_range]
            have : S.card ≤ D.attach.card := Finset.card_le_univ S
            rw [Finset.card_attach, hcard_eq] at this
            omega
          rw [← Finset.sum_fiberwise_of_maps_to hmap]
          have hcard_fib : ∀ k ∈ Finset.range (t + 1),
              ((Finset.univ : Finset (Finset { j // j ∈ D })).filter (fun S => S.card = k)).card =
              t.choose k := by
            intro k _
            have h1 : (Finset.univ : Finset (Finset { j // j ∈ D })).filter (fun S => S.card = k) =
                (Finset.univ : Finset { j // j ∈ D }).powersetCard k := by
              ext S; simp [Finset.mem_powersetCard]
            rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_coe, hcard_eq]
          have hsum_k :
              (∑ k ∈ Finset.range (t + 1),
                ∑ S ∈ (Finset.univ : Finset (Finset { j // j ∈ D })).filter (fun S => S.card = k),
                  (2 : ℝ) ^ t * (-1 : ℝ) ^ S.card / ((t + S.card + 1 : ℕ) : ℝ)) =
              (2 : ℝ) ^ t * ∑ k ∈ Finset.range (t + 1),
                (-1 : ℝ) ^ k * (t.choose k : ℝ) / ((t + k + 1 : ℕ) : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun k hk => ?_)
            have hconst : ∀ S ∈ (Finset.univ : Finset (Finset { j // j ∈ D })).filter (fun S => S.card = k),
                (2 : ℝ) ^ t * (-1 : ℝ) ^ S.card / ((t + S.card + 1 : ℕ) : ℝ) =
                (2 : ℝ) ^ t * (-1 : ℝ) ^ k / ((t + k + 1 : ℕ) : ℝ) := by
              intro S hS; rw [(Finset.mem_filter.mp hS).2]
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hcard_fib k hk]
            ring
          rw [hsum_k, beta_alt_sum t t]
          unfold c
          have h2t : t + t + 1 = 2 * t + 1 := by omega
          rw [h2t]
          ring
        calc (m : ℝ) * c t
            = (m : ℝ) * ∑ f : (∀ j ∈ D, Finset Bool), wfun f / (((Tfun f).card + 1 : ℕ) : ℝ) := by
              rw [hgroup]
          _ = ∑ f : (∀ j ∈ D, Finset Bool), wfun f * ((m : ℝ) / (((Tfun f).card + 1 : ℕ) : ℝ)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun f _ => by ring)
      · simp only [M, if_neg hXY]
        -- X != Y: find j0 in X \ Y and use involution flipping {true} <-> {false} at j0
        have hex' : ∃ j0 ∈ D, ¬ (j0 ∈ X.val ∧ j0 ∈ Y.val) := by
          by_cases hsub : X.val ⊆ Y.val
          · have heq : X.val = Y.val := Finset.eq_of_subset_of_card_le hsub (by rw [X.property, Y.property])
            exact False.elim (hXY (Subtype.ext heq))
          · rw [Finset.not_subset] at hsub
            rcases hsub with ⟨j0, hj0X, hj0nY⟩
            exact ⟨j0, Finset.mem_union_left _ hj0X, fun h => hj0nY h.2⟩
        rcases hex' with ⟨j0, hj0D, hj0not⟩
        let flipU : Finset Bool → Finset Bool := fun U => U.image (!·)
        have hflip_invol : ∀ U : Finset Bool, flipU (flipU U) = U := by
          intro U
          simp only [flipU, Finset.image_image]
          have hid : ((fun x : Bool => !x) ∘ (fun x : Bool => !x)) = id := by
            funext x; cases x <;> rfl
          rw [hid, Finset.image_id]
        have hflip_card : ∀ U : Finset Bool, (flipU U).card = U.card := by
          intro U
          exact Finset.card_image_of_injective U (fun a b h => by cases a <;> cases b <;> simp_all)
        have hflip_cXY : ∀ U : Finset Bool, cXY X.val Y.val j0 (flipU U) = - cXY X.val Y.val j0 U := by
          intro U
          have hall : U = ∅ ∨ U = {true} ∨ U = {false} ∨ U = {false, true} := by
            have : U ∈ ({∅, {true}, {false}, {false, true}} : Finset (Finset Bool)) := by
              have huniv : (Finset.univ : Finset (Finset Bool)) =
                  {∅, {true}, {false}, {false, true}} := by decide
              rw [← huniv]; exact Finset.mem_univ _
            simpa using this
          rcases hall with rfl | rfl | rfl | rfl <;> simp [cXY, hj0not, flipU]
          have hne1 : ({true, false} : Finset Bool) ≠ {true} := by decide
          have hne2 : ({false, true} : Finset Bool) ≠ {false} := by decide
          simp [hne1, hne2]
        let inv : (∀ j ∈ D, Finset Bool) → (∀ j ∈ D, Finset Bool) :=
          fun f j hj => if j = j0 then flipU (f j hj) else f j hj
        have hinv_invol : ∀ f, inv (inv f) = f := by
          intro f; funext j hj
          by_cases h : j = j0
          · subst h; simp [inv, hflip_invol]
          · simp [inv, h]
        have hinv_card : ∀ f, (Tfun (inv f)).card = (Tfun f).card := by
          intro f
          rw [hTcard, hTcard]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          by_cases h : j.val = j0
          · simp [inv, h, hflip_card]
          · simp [inv, h]
        have hinv_w : ∀ f, wfun (inv f) = - wfun f := by
          intro f
          unfold wfun
          rw [← Finset.mul_prod_erase D.attach _ (Finset.mem_attach D ⟨j0, hj0D⟩)]
          rw [← Finset.mul_prod_erase D.attach _ (Finset.mem_attach D ⟨j0, hj0D⟩)]
          have h1 : cXY X.val Y.val j0 (inv f j0 hj0D) = - cXY X.val Y.val j0 (f j0 hj0D) := by
            simp [inv, hflip_cXY]
          have h2 : ∏ j ∈ D.attach.erase ⟨j0, hj0D⟩, cXY X.val Y.val j.val (inv f j.val j.property) =
              ∏ j ∈ D.attach.erase ⟨j0, hj0D⟩, cXY X.val Y.val j.val (f j.val j.property) := by
            refine Finset.prod_congr rfl (fun j hj => ?_)
            have hne : j.val ≠ j0 := fun heq => (Finset.ne_of_mem_erase hj) (Subtype.ext heq)
            simp [inv, hne]
          rw [h1, h2]; ring
        have hsum_neg :
            (∑ f : (∀ j ∈ D, Finset Bool), wfun f * ((m : ℝ) / (((Tfun f).card + 1 : ℕ) : ℝ))) =
            - (∑ f : (∀ j ∈ D, Finset Bool), wfun f * ((m : ℝ) / (((Tfun f).card + 1 : ℕ) : ℝ))) := by
          conv_lhs =>
            rw [← Finset.sum_bij (fun f _ => inv f) (fun _ _ => Finset.mem_univ _)
              (fun f₁ _ f₂ _ h => by
                have := congrArg inv h; rwa [hinv_invol, hinv_invol] at this)
              (fun f _ => ⟨inv f, Finset.mem_univ _, hinv_invol f⟩)
              (fun _ _ => rfl)]
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl (fun f _ => ?_)
          rw [hinv_w, hinv_card]; ring
        linarith
    rw [hG_eq, hM_eq, ← Finset.sum_sub_distrib]
    calc |∑ f : (∀ j ∈ D, Finset Bool),
            (wfun f * (∑ i : Fin m, if Tfun f ⊆ A i then (1 : ℝ) else 0) -
             wfun f * ((m : ℝ) / (((Tfun f).card + 1 : ℕ) : ℝ)))|
        ≤ ∑ f : (∀ j ∈ D, Finset Bool),
            |wfun f * (∑ i : Fin m, if Tfun f ⊆ A i then (1 : ℝ) else 0) -
             wfun f * ((m : ℝ) / (((Tfun f).card + 1 : ℕ) : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ f : (∀ j ∈ D, Finset Bool),
            |wfun f| * |(∑ i : Fin m, if Tfun f ⊆ A i then (1 : ℝ) else 0) -
              ((m : ℝ) / (((Tfun f).card + 1 : ℕ) : ℝ))| := by
          refine Finset.sum_congr rfl (fun f _ => ?_)
          rw [← mul_sub, abs_mul]
      _ ≤ ∑ f : (∀ j ∈ D, Finset Bool), |wfun f| * g :=
          Finset.sum_le_sum (fun f _ => mul_le_mul_of_nonneg_left (hf_approx (Tfun f)) (abs_nonneg _))
      _ = (∑ f : (∀ j ∈ D, Finset Bool), |wfun f|) * g := (Finset.sum_mul _ _ _).symm
      _ = (4 : ℝ) ^ t * g := by rw [hw_l1]
  -- Now trace(G)^2 <= m * sum_{X, Y} G(X, Y)^2
  let C : Fin m → Fin m → ℝ := fun i j => ∑ X : K, φ i X.val * φ j X.val
  have htr : ∑ X : K, G X X = ∑ i : Fin m, C i i := by
    simp only [G, C]
    exact Finset.sum_comm
  have htr2 : ∑ X : K, ∑ Y : K, (G X Y) ^ 2 = ∑ i : Fin m, ∑ j : Fin m, (C i j) ^ 2 := by
    have hL : ∑ X : K, ∑ Y : K, (G X Y) ^ 2 =
        ∑ X : K, ∑ Y : K, ∑ i : Fin m, ∑ j : Fin m,
          (φ i X.val * φ i Y.val) * (φ j X.val * φ j Y.val) := by
      refine Finset.sum_congr rfl (fun X _ => Finset.sum_congr rfl (fun Y _ => ?_))
      simp only [G, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    have hR : ∑ i : Fin m, ∑ j : Fin m, (C i j) ^ 2 =
        ∑ i : Fin m, ∑ j : Fin m, ∑ X : K, ∑ Y : K,
          (φ i X.val * φ j X.val) * (φ i Y.val * φ j Y.val) := by
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      simp only [C, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hL, hR]
    calc ∑ X : K, ∑ Y : K, ∑ i : Fin m, ∑ j : Fin m,
            (φ i X.val * φ i Y.val) * (φ j X.val * φ j Y.val)
        = ∑ X : K, ∑ i : Fin m, ∑ Y : K, ∑ j : Fin m,
            (φ i X.val * φ j X.val) * (φ i Y.val * φ j Y.val) := by
          refine Finset.sum_congr rfl (fun X _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun Y _ =>
            Finset.sum_congr rfl (fun j _ => by ring)))
      _ = ∑ i : Fin m, ∑ X : K, ∑ j : Fin m, ∑ Y : K,
            (φ i X.val * φ j X.val) * (φ i Y.val * φ j Y.val) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun X _ => Finset.sum_comm))
      _ = ∑ i : Fin m, ∑ j : Fin m, ∑ X : K, ∑ Y : K,
            (φ i X.val * φ j X.val) * (φ i Y.val * φ j Y.val) := by
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
  have htr_cs : (∑ X : K, G X X) ^ 2 ≤ (m : ℝ) * ∑ X : K, ∑ Y : K, (G X Y) ^ 2 := by
    rw [htr, htr2]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m)) (fun _ => (1 : ℝ)) (fun i => C i i)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at hcs
    calc (∑ i : Fin m, C i i) ^ 2
        ≤ (m : ℝ) * ∑ i : Fin m, (C i i) ^ 2 := hcs
      _ ≤ (m : ℝ) * ∑ i : Fin m, ∑ j : Fin m, (C i j) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m)
          refine Finset.sum_le_sum (fun i _ => ?_)
          exact Finset.single_le_sum (fun j _ => sq_nonneg (C i j)) (Finset.mem_univ i)
  -- Now finish the algebraic bound using N = b.choose t >= 2 * m
  let N : ℝ := (b.choose t : ℝ)
  have hN_eq : (Fintype.card K : ℝ) = N := by dsimp only [N]; exact_mod_cast hKcard
  have hN_ge : 2 * (m : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast h2m
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hN_pos : (0 : ℝ) < N := by linarith
  let E : ℝ := (4 : ℝ) ^ t * g
  have hE_nonneg : 0 ≤ E := mul_nonneg (by positivity) hg_nonneg
  let μ : ℝ := (∑ X : K, G X X) / N
  have htr_mu : ∑ X : K, G X X = N * μ := by
    simp only [μ]; field_simp [ne_of_gt hN_pos]
  have hdiag_var : ∑ X : K, (G X X) ^ 2 ≤ N * μ ^ 2 + N * E ^ 2 := by
    have h1 : ∑ X : K, (G X X - (m : ℝ) * c t) ^ 2 ≤ N * E ^ 2 := by
      calc ∑ X : K, (G X X - (m : ℝ) * c t) ^ 2
          ≤ ∑ _X : K, E ^ 2 := by
            refine Finset.sum_le_sum (fun X _ => ?_)
            have h := hGM X X
            simp only [M, ite_true] at h
            rw [← sq_abs]
            exact sq_le_sq' (by linarith [abs_nonneg (G X X - (m : ℝ) * c t)]) h
        _ = N * E ^ 2 := by simp [hN_eq]
    have h2 : ∑ X : K, (G X X - μ) ^ 2 ≤ ∑ X : K, (G X X - (m : ℝ) * c t) ^ 2 := by
      have hid : ∑ X : K, (G X X - (m : ℝ) * c t) ^ 2 =
          ∑ X : K, (G X X - μ) ^ 2 + N * (μ - (m : ℝ) * c t) ^ 2 := by
        have hstep : ∑ X : K, (G X X - (m : ℝ) * c t) ^ 2 =
            ∑ X : K, ((G X X - μ) ^ 2 + 2 * (μ - (m : ℝ) * c t) * (G X X - μ) + (μ - (m : ℝ) * c t) ^ 2) :=
          Finset.sum_congr rfl (fun X _ => by ring)
        rw [hstep, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hzero : ∑ X : K, (G X X - μ) = 0 := by
          rw [Finset.sum_sub_distrib, htr_mu, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN_eq]
          ring
        rw [hzero, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN_eq]
      nlinarith [sq_nonneg (μ - (m : ℝ) * c t)]
    have h3 : ∑ X : K, (G X X) ^ 2 = N * μ ^ 2 + ∑ X : K, (G X X - μ) ^ 2 := by
      have hstep : ∑ X : K, (G X X - μ) ^ 2 =
          ∑ X : K, (G X X) ^ 2 - 2 * μ * (∑ X : K, G X X) + N * μ ^ 2 := by
        have : ∑ X : K, (G X X - μ) ^ 2 =
            ∑ X : K, ((G X X) ^ 2 - 2 * μ * G X X + μ ^ 2) :=
          Finset.sum_congr rfl (fun X _ => by ring)
        rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN_eq]
      rw [hstep, htr_mu]; ring
    linarith
  have hoff_diag : ∑ X : K, ∑ Y ∈ Finset.univ.erase X, (G X Y) ^ 2 ≤ N * (N - 1) * E ^ 2 := by
    calc ∑ X : K, ∑ Y ∈ Finset.univ.erase X, (G X Y) ^ 2
        ≤ ∑ X : K, ∑ _Y ∈ Finset.univ.erase X, E ^ 2 := by
          refine Finset.sum_le_sum (fun X _ => Finset.sum_le_sum (fun Y hY => ?_))
          have hne : X ≠ Y := (Finset.ne_of_mem_erase hY).symm
          have h := hGM X Y
          simp only [M, if_neg hne, sub_zero] at h
          rw [← sq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (G X Y)]) h
      _ = N * (N - 1) * E ^ 2 := by
          have hcard_er : ∀ X : K, ((Finset.univ.erase X).card : ℝ) = N - 1 := by
            intro X
            rw [Finset.card_erase_of_mem (Finset.mem_univ X), Finset.card_univ,
              Nat.cast_sub (by rw [hKcard]; omega),
              hN_eq, Nat.cast_one]
          simp only [Finset.sum_const, nsmul_eq_mul, hcard_er, Finset.card_univ, hN_eq]
          ring
  have hsum_G2 : ∑ X : K, ∑ Y : K, (G X Y) ^ 2 ≤ N * μ ^ 2 + N ^ 2 * E ^ 2 := by
    have hsplit : ∑ X : K, ∑ Y : K, (G X Y) ^ 2 =
        (∑ X : K, (G X X) ^ 2) + ∑ X : K, ∑ Y ∈ Finset.univ.erase X, (G X Y) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun X _ => ?_)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ X)]
    rw [hsplit]
    nlinarith
  have hmu_sq : μ ^ 2 ≤ 2 * (m : ℝ) * E ^ 2 := by
    have h1 : (N * μ) ^ 2 ≤ (m : ℝ) * (N * μ ^ 2 + N ^ 2 * E ^ 2) := by
      calc (N * μ) ^ 2 = (∑ X : K, G X X) ^ 2 := by rw [htr_mu]
        _ ≤ (m : ℝ) * ∑ X : K, ∑ Y : K, (G X Y) ^ 2 := htr_cs
        _ ≤ (m : ℝ) * (N * μ ^ 2 + N ^ 2 * E ^ 2) := mul_le_mul_of_nonneg_left hsum_G2 (le_of_lt hm_pos)
    have h2 : N * ((N - (m : ℝ)) * μ ^ 2) ≤ N * ((m : ℝ) * N * E ^ 2) := by nlinarith
    have h3 : (N - (m : ℝ)) * μ ^ 2 ≤ (m : ℝ) * N * E ^ 2 := le_of_mul_le_mul_left h2 hN_pos
    have h4 : (N / 2) * μ ^ 2 ≤ (m : ℝ) * N * E ^ 2 := by
      have : N / 2 ≤ N - (m : ℝ) := by linarith
      nlinarith [sq_nonneg μ]
    have h5 : N * μ ^ 2 ≤ N * (2 * (m : ℝ) * E ^ 2) := by linarith
    exact le_of_mul_le_mul_left h5 hN_pos
  have hmu_ge : (m : ℝ) * c t - E ≤ μ := by
    have hsum_ge : N * ((m : ℝ) * c t - E) ≤ ∑ X : K, G X X := by
      calc N * ((m : ℝ) * c t - E) = ∑ _X : K, ((m : ℝ) * c t - E) := by simp [hN_eq]; ring
        _ ≤ ∑ X : K, G X X := by
          refine Finset.sum_le_sum (fun X _ => ?_)
          have h := hGM X X
          simp only [M, ite_true] at h
          linarith [(abs_le.mp h).1]
    rw [htr_mu] at hsum_ge
    exact le_of_mul_le_mul_left hsum_ge hN_pos
  have hmu_le : μ ≤ Real.sqrt (2 * (m : ℝ)) * E := by
    have hsq : μ ^ 2 ≤ (Real.sqrt (2 * (m : ℝ)) * E) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact hmu_sq
    nlinarith [mul_nonneg (Real.sqrt_nonneg (2 * (m : ℝ))) hE_nonneg]
  have hsqrt_le : Real.sqrt (2 * (m : ℝ)) + 1 ≤ 4 * Real.sqrt (m : ℝ) := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (le_of_lt hm_pos)]
      exact_mod_cast hm
    have h2 : Real.sqrt (2 * (m : ℝ)) ≤ 3 * Real.sqrt (m : ℝ) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (le_of_lt hm_pos)]
      linarith
    linarith
  have hE_ge : c t * Real.sqrt (m : ℝ) / 4 ≤ E := by
    have h1 : (m : ℝ) * c t ≤ (Real.sqrt (2 * (m : ℝ)) + 1) * E := by linarith
    have h2 : (m : ℝ) * c t ≤ (4 * Real.sqrt (m : ℝ)) * E := by
      calc (m : ℝ) * c t ≤ (Real.sqrt (2 * (m : ℝ)) + 1) * E := h1
        _ ≤ (4 * Real.sqrt (m : ℝ)) * E := mul_le_mul_of_nonneg_right hsqrt_le hE_nonneg
    have hsqrt_pos : (0 : ℝ) < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hmsq : (m : ℝ) = Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) := (Real.mul_self_sqrt (le_of_lt hm_pos)).symm
    nth_rewrite 1 [hmsq] at h2
    have h3 : Real.sqrt (m : ℝ) * (c t * Real.sqrt (m : ℝ)) ≤ Real.sqrt (m : ℝ) * (4 * E) := by linarith
    have h4 : c t * Real.sqrt (m : ℝ) ≤ 4 * E := le_of_mul_le_mul_left h3 hsqrt_pos
    linarith
  have h4t_pos : (0 : ℝ) < (4 : ℝ) ^ t := by positivity
  rw [div_le_iff₀ (by positivity)]
  calc c t * Real.sqrt (m : ℝ) = 4 * (c t * Real.sqrt (m : ℝ) / 4) := by ring
    _ ≤ 4 * E := mul_le_mul_of_nonneg_left hE_ge (by norm_num)
    _ = g * (4 * (4 : ℝ) ^ t) := by simp only [E]; ring

/-! ### Part 2b: violation r 29 1 (3 deletions force gap >= 2) -/

def wCount {m : ℕ} (r : Fin m → Fin 32 ≃ Fin 32) (S : Finset (Fin 32)) (a : Fin 32) : ℕ :=
  (Finset.univ.filter (fun i : Fin m => ∀ b ∈ S.erase a, (r i a).val < (r i b).val)).card

lemma wins_eq_wCount {m : ℕ} (r : Fin m → Fin 32 ≃ Fin 32) (S : Finset (Fin 32)) (a : Fin 32) :
    wins (fun i y => (r i y).val) S a = (wCount r S a : ℝ) := by
  unfold wCount
  convert wins_eq_card_filter (fun i y => (r i y).val) S a

lemma sum_wCount {m : ℕ} (r : Fin m → Fin 32 ≃ Fin 32) (S : Finset (Fin 32)) (hS : S.Nonempty) :
    ∑ a ∈ S, wCount r S a = m := by
  have hinj : ∀ i : Fin m, Function.Injective (fun y => (r i y).val) :=
    fun i a b h => (r i).injective (Fin.ext h)
  have h := sum_wins (fun i y => (r i y).val) hinj S hS
  simp_rw [wins_eq_wCount, Fintype.card_fin] at h
  rw [← Nat.cast_sum] at h
  exact Nat.cast_injective h

lemma wCount_le_of_gap {m : ℕ} (r : Fin m → Fin 32 ≃ Fin 32) (S : Finset (Fin 32)) (g : ℕ)
    (hS : S.Nonempty)
    (hbal : ∀ a ∈ S, ∀ b ∈ S,
      |wins (fun i y => (r i y).val) S a - wins (fun i y => (r i y).val) S b| ≤ (g : ℝ))
    (a : Fin 32) (ha : a ∈ S) :
    S.card * wCount r S a ≤ m + g * (S.card - 1) := by
  have hdiff : ∀ b ∈ S, wCount r S a ≤ wCount r S b + g := by
    intro b hb
    have h := hbal a ha b hb
    rw [wins_eq_wCount, wins_eq_wCount] at h
    have h1 : (wCount r S a : ℝ) - (wCount r S b : ℝ) ≤ (g : ℝ) := (abs_le.mp h).2
    have h2 : (wCount r S a : ℝ) ≤ ((wCount r S b + g : ℕ) : ℝ) := by push_cast; linarith
    exact Nat.cast_le.mp h2
  have hsum := sum_wCount r S hS
  have hle : ∑ b ∈ S.erase a, wCount r S a ≤ ∑ b ∈ S.erase a, (wCount r S b + g) :=
    Finset.sum_le_sum (fun b hb => hdiff b (Finset.mem_of_mem_erase hb))
  rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem ha,
    Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem ha] at hle
  have her : wCount r S a + ∑ b ∈ S.erase a, wCount r S b = m := by
    rw [Finset.add_sum_erase _ _ ha, hsum]
  have hS1 : 1 ≤ S.card := Finset.card_pos.mpr hS
  have hmul : S.card * wCount r S a = (S.card - 1) * wCount r S a + wCount r S a := by
    cases h : S.card with
    | zero => omega
    | succ k => simp [Nat.succ_mul]
  rw [mul_comm (S.card - 1) g] at hle
  omega

lemma wCount_ge_of_gap {m : ℕ} (r : Fin m → Fin 32 ≃ Fin 32) (S : Finset (Fin 32)) (g : ℕ)
    (hS : S.Nonempty)
    (hbal : ∀ a ∈ S, ∀ b ∈ S,
      |wins (fun i y => (r i y).val) S a - wins (fun i y => (r i y).val) S b| ≤ (g : ℝ))
    (a : Fin 32) (ha : a ∈ S) :
    m ≤ S.card * wCount r S a + g * (S.card - 1) := by
  have hdiff : ∀ b ∈ S, wCount r S b ≤ wCount r S a + g := by
    intro b hb
    have h := hbal b hb a ha
    rw [wins_eq_wCount, wins_eq_wCount] at h
    have h1 : (wCount r S b : ℝ) - (wCount r S a : ℝ) ≤ (g : ℝ) := (abs_le.mp h).2
    have h2 : (wCount r S b : ℝ) ≤ ((wCount r S a + g : ℕ) : ℝ) := by push_cast; linarith
    exact Nat.cast_le.mp h2
  have hsum := sum_wCount r S hS
  have hle : ∑ b ∈ S.erase a, wCount r S b ≤ ∑ b ∈ S.erase a, (wCount r S a + g) :=
    Finset.sum_le_sum (fun b hb => hdiff b (Finset.mem_of_mem_erase hb))
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.sum_const, smul_eq_mul,
    Finset.card_erase_of_mem ha] at hle
  have her : wCount r S a + ∑ b ∈ S.erase a, wCount r S b = m := by
    rw [Finset.add_sum_erase _ _ ha, hsum]
  have hS1 : 1 ≤ S.card := Finset.card_pos.mpr hS
  have hmul : S.card * wCount r S a = (S.card - 1) * wCount r S a + wCount r S a := by
    cases h : S.card with
    | zero => omega
    | succ k => simp [Nat.succ_mul]
  rw [mul_comm (S.card - 1) g] at hle
  omega

def beatSet {m : ℕ} (r : Fin m → Fin 32 ≃ Fin 32) (i : Fin m) (a : Fin 32) : Finset (Fin 32) :=
  Finset.univ.filter (fun b : Fin 32 => (r i b).val < (r i a).val)

lemma wCount_sdiff_eq {m : ℕ} (r : Fin m → Fin 32 ≃ Fin 32) (D : Finset (Fin 32))
    (a : Fin 32) (ha : a ∉ D) :
    wCount r (Finset.univ \ D) a =
      (Finset.univ.filter (fun i : Fin m => beatSet r i a ⊆ D)).card := by
  unfold wCount beatSet
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.subset_iff]
  constructor
  · intro h b hb
    by_contra hbD
    have hne : b ≠ a := by intro heq; subst heq; omega
    have hmem : b ∈ (Finset.univ \ D).erase a :=
      Finset.mem_erase.mpr ⟨hne, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hbD⟩⟩
    have := h b hmem
    omega
  · intro h b hb
    have hne : b ≠ a := Finset.ne_of_mem_erase hb
    have hbD : b ∉ D := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hb)).2
    have hnotlt : ¬ ((r i b).val < (r i a).val) := fun hlt => hbD (h hlt)
    have hvalne : (r i a).val ≠ (r i b).val := fun heq => hne ((r i).injective (Fin.ext heq)).symm
    omega

def c0 {m : ℕ} (r : Fin m → Fin 32 ≃ Fin 32) (a : Fin 32) : ℕ :=
  (Finset.univ.filter (fun i : Fin m => (r i a).val = 0)).card

def c1 {m : ℕ} (r : Fin m → Fin 32 ≃ Fin 32) (x a : Fin 32) : ℕ :=
  (Finset.univ.filter (fun i : Fin m => beatSet r i a = {x})).card

def c2 {m : ℕ} (r : Fin m → Fin 32 ≃ Fin 32) (x y a : Fin 32) : ℕ :=
  (Finset.univ.filter (fun i : Fin m => beatSet r i a = {x, y})).card

lemma beatSet_card {m : ℕ} (r : Fin m → Fin 32 ≃ Fin 32) (i : Fin m) (a : Fin 32) :
    (beatSet r i a).card = (r i a).val := by
  unfold beatSet
  have hbij : (Finset.univ.filter (fun b : Fin 32 => (r i b).val < (r i a).val)).card =
      (Finset.range (r i a).val).card := by
    refine Finset.card_bij (fun b _ => (r i b).val) ?_ ?_ ?_
    · intro b hb; exact Finset.mem_range.mpr (Finset.mem_filter.mp hb).2
    · intro b₁ _ b₂ _ h; exact (r i).injective (Fin.ext h)
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨(r i).symm ⟨k, lt_trans hk (r i a).isLt⟩, ?_, by simp⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hk⟩
  rw [hbij, Finset.card_range]

lemma beatSet_eq_empty_iff {m : ℕ} (r : Fin m → Fin 32 ≃ Fin 32) (i : Fin m) (a : Fin 32) :
    beatSet r i a = ∅ ↔ (r i a).val = 0 := by
  rw [← Finset.card_eq_zero, beatSet_card]

lemma wCount_univ_eq_c0 {m : ℕ} (r : Fin m → Fin 32 ≃ Fin 32) (a : Fin 32) :
    wCount r Finset.univ a = c0 r a := by
  have h := wCount_sdiff_eq r ∅ a (Finset.notMem_empty a)
  rw [Finset.sdiff_empty] at h
  rw [h]
  unfold c0
  congr 1; ext i
  simp [Finset.subset_empty, beatSet_eq_empty_iff]

lemma wCount_erase_one {m : ℕ} (r : Fin m → Fin 32 ≃ Fin 32) (x a : Fin 32) (hxa : x ≠ a) :
    wCount r (Finset.univ.erase x) a = c0 r a + c1 r x a := by
  have her : Finset.univ.erase x = Finset.univ \ ({x} : Finset (Fin 32)) := by
    ext z; simp [Finset.mem_erase, Finset.mem_sdiff]
  rw [her, wCount_sdiff_eq r {x} a (by simp [hxa.symm])]
  unfold c0 c1
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.subset_singleton_iff, beatSet_eq_empty_iff]
  · rw [Finset.disjoint_filter]
    intro i _ h0 h1
    have hcard := beatSet_card r i a
    rw [h0, h1, Finset.card_singleton] at hcard
    omega

lemma wCount_sdiff_two {m : ℕ} (r : Fin m → Fin 32 ≃ Fin 32) (x y a : Fin 32)
    (hxy : x ≠ y) (hxa : x ≠ a) (hya : y ≠ a) :
    wCount r (Finset.univ \ {x, y}) a = c0 r a + c1 r x a + c1 r y a + c2 r x y a := by
  rw [wCount_sdiff_eq r {x, y} a (by simp [hxa.symm, hya.symm])]
  let F0 := Finset.univ.filter (fun i : Fin m => beatSet r i a = ∅)
  let Fx := Finset.univ.filter (fun i : Fin m => beatSet r i a = {x})
  let Fy := Finset.univ.filter (fun i : Fin m => beatSet r i a = {y})
  let Fxy := Finset.univ.filter (fun i : Fin m => beatSet r i a = {x, y})
  have hc0 : F0.card = c0 r a := by
    unfold F0 c0; congr 1; ext i; simp [beatSet_eq_empty_iff]
  have hd0x : Disjoint F0 Fx := by
    rw [Finset.disjoint_filter]; intro i _ h0 hx; rw [h0] at hx; exact (Finset.singleton_ne_empty x) hx.symm
  have hd0xy : Disjoint (F0 ∪ Fx) Fy := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [F0, Fx, Fy, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with h0 | hx
    · rw [h0] at h2; exact (Finset.singleton_ne_empty y) h2.symm
    · rw [hx] at h2; exact hxy (Finset.singleton_injective h2)
  have hdall : Disjoint ((F0 ∪ Fx) ∪ Fy) Fxy := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [F0, Fx, Fy, Fxy, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have hc := congrArg Finset.card h2
    rw [Finset.card_pair hxy] at hc
    rcases h1 with (h0 | hx) | hy
    · rw [h0] at hc; simp at hc
    · rw [hx] at hc; simp at hc
    · rw [hy] at hc; simp at hc
  have hunion : Finset.univ.filter (fun i : Fin m => beatSet r i a ⊆ {x, y}) = ((F0 ∪ Fx) ∪ Fy) ∪ Fxy := by
    ext i
    simp only [F0, Fx, Fy, Fxy, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro hsub
      by_cases hx : x ∈ beatSet r i a <;> by_cases hy : y ∈ beatSet r i a
      · right; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hz; simpa using hsub hz
        · rintro (rfl | rfl) <;> assumption
      · left; left; right; ext z; simp only [Finset.mem_singleton]
        constructor
        · intro hz
          rcases (by simpa using hsub hz : z = x ∨ z = y) with rfl | rfl
          · rfl
          · exact False.elim (hy hz)
        · rintro rfl; exact hx
      · left; right; ext z; simp only [Finset.mem_singleton]
        constructor
        · intro hz
          rcases (by simpa using hsub hz : z = x ∨ z = y) with rfl | rfl
          · exact False.elim (hx hz)
          · rfl
        · rintro rfl; exact hy
      · left; left; left; ext z; simp only [Finset.notMem_empty, iff_false]
        intro hz
        rcases (by simpa using hsub hz : z = x ∨ z = y) with rfl | rfl
        · exact hx hz
        · exact hy hz
    · rintro (((h | h) | h) | h) <;> rw [h] <;> simp [Finset.subset_iff]
  rw [hunion, Finset.card_union_of_disjoint hdall, Finset.card_union_of_disjoint hd0xy,
    Finset.card_union_of_disjoint hd0x, hc0]
  rfl

lemma sum_c2_eq_c1_add_c1 {m : ℕ} (r : Fin m → Fin 32 ≃ Fin 32) (x y : Fin 32) (hxy : x ≠ y) :
    ∑ z ∈ (Finset.univ \ {x, y} : Finset (Fin 32)), c2 r x y z = c1 r x y + c1 r y x := by
  have hpart :
      ∑ z ∈ (Finset.univ \ {x, y} : Finset (Fin 32)), c2 r x y z =
      (Finset.univ.filter (fun i : Fin m => beatSet r i y = {x} ∨ beatSet r i x = {y})).card := by
    unfold c2
    rw [← Finset.card_biUnion]
    · congr 1; ext i
      simp only [Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter]
      constructor
      · rintro ⟨z, _, hbz⟩
        have hrx : (r i x).val < (r i z).val := by
          have : x ∈ beatSet r i z := by rw [hbz]; simp
          exact (Finset.mem_filter.mp this).2
        have hry : (r i y).val < (r i z).val := by
          have : y ∈ beatSet r i z := by rw [hbz]; simp
          exact (Finset.mem_filter.mp this).2
        have hrz : (r i z).val = 2 := by
          rw [← beatSet_card, hbz, Finset.card_pair hxy]
        have hne : (r i x).val ≠ (r i y).val := fun h => hxy ((r i).injective (Fin.ext h))
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · left
          have hrx0 : (r i x).val = 0 := by omega
          have hry1 : (r i y).val = 1 := by omega
          ext w
          simp only [beatSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hw; exact (r i).injective (Fin.ext (by omega))
          · rintro rfl; omega
        · right
          have hry0 : (r i y).val = 0 := by omega
          have hrx1 : (r i x).val = 1 := by omega
          ext w
          simp only [beatSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hw; exact (r i).injective (Fin.ext (by omega))
          · rintro rfl; omega
      · intro h
        refine ⟨(r i).symm ⟨2, by decide⟩, ?_, ?_⟩
        · rcases h with h | h
          · have hy1 : (r i y).val = 1 := by rw [← beatSet_card, h, Finset.card_singleton]
            have hx0 : (r i x).val = 0 := by
              have : x ∈ beatSet r i y := by rw [h]; simp
              have := (Finset.mem_filter.mp this).2; omega
            rintro (heq | heq)
            · have := congrArg (fun a => (r i a).val) heq; simp at this; omega
            · have := congrArg (fun a => (r i a).val) heq; simp at this; omega
          · have hx1 : (r i x).val = 1 := by rw [← beatSet_card, h, Finset.card_singleton]
            have hy0 : (r i y).val = 0 := by
              have : y ∈ beatSet r i x := by rw [h]; simp
              have := (Finset.mem_filter.mp this).2; omega
            rintro (heq | heq)
            · have := congrArg (fun a => (r i a).val) heq; simp at this; omega
            · have := congrArg (fun a => (r i a).val) heq; simp at this; omega
        · ext w
          simp only [beatSet, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply,
            Finset.mem_insert, Finset.mem_singleton]
          rcases h with h | h
          · have hy1 : (r i y).val = 1 := by rw [← beatSet_card, h, Finset.card_singleton]
            have hx0 : (r i x).val = 0 := by
              have : x ∈ beatSet r i y := by rw [h]; simp
              have := (Finset.mem_filter.mp this).2; omega
            constructor
            · intro hw
              have h01 : (r i w).val = 0 ∨ (r i w).val = 1 := by omega
              rcases h01 with h0 | h1
              · left; exact (r i).injective (Fin.ext (by omega))
              · right; exact (r i).injective (Fin.ext (by omega))
            · rintro (rfl | rfl) <;> omega
          · have hx1 : (r i x).val = 1 := by rw [← beatSet_card, h, Finset.card_singleton]
            have hy0 : (r i y).val = 0 := by
              have : y ∈ beatSet r i x := by rw [h]; simp
              have := (Finset.mem_filter.mp this).2; omega
            constructor
            · intro hw
              have h01 : (r i w).val = 0 ∨ (r i w).val = 1 := by omega
              rcases h01 with h0 | h1
              · right; exact (r i).injective (Fin.ext (by omega))
              · left; exact (r i).injective (Fin.ext (by omega))
            · rintro (rfl | rfl) <;> omega
    · intro z₁ _ z₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_filter]
      intro i _ h1 h2
      have hc1 : (r i z₁).val = 2 := by rw [← beatSet_card, h1, Finset.card_pair hxy]
      have hc2 : (r i z₂).val = 2 := by rw [← beatSet_card, h2, Finset.card_pair hxy]
      exact hne ((r i).injective (Fin.ext (by omega)))
  rw [hpart]
  unfold c1
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext i; simp [Finset.mem_union, Finset.mem_filter]
  · rw [Finset.disjoint_filter]
    intro i _ h1 h2
    have hx : (r i x).val < (r i y).val := (Finset.mem_filter.mp (by rw [h1]; simp : x ∈ beatSet r i y)).2
    have hy : (r i y).val < (r i x).val := (Finset.mem_filter.mp (by rw [h2]; simp : y ∈ beatSet r i x)).2
    omega

lemma part2b (r : Fin 1024 → Fin 32 ≃ Fin 32) : violation r 29 1 := by
  by_contra hno
  unfold violation at hno
  push Not at hno
  have hc0 : ∀ a : Fin 32, c0 r a = 32 := by
    intro a
    rw [← wCount_univ_eq_c0]
    have hle := wCount_le_of_gap r Finset.univ 1 ⟨a, Finset.mem_univ a⟩
      (fun x hx y hy => by simpa using hno Finset.univ (by simp) x hx y hy) a (Finset.mem_univ a)
    have hge := wCount_ge_of_gap r Finset.univ 1 ⟨a, Finset.mem_univ a⟩
      (fun x hx y hy => by simpa using hno Finset.univ (by simp) x hx y hy) a (Finset.mem_univ a)
    simp only [Finset.card_univ, Fintype.card_fin] at hle hge
    omega
  have hc1_bounds : ∀ x a : Fin 32, x ≠ a → c1 r x a = 1 ∨ c1 r x a = 2 := by
    intro x a hxa
    have hS : (Finset.univ.erase x : Finset (Fin 32)).Nonempty := ⟨a, Finset.mem_erase.mpr ⟨hxa.symm, Finset.mem_univ a⟩⟩
    have hScard : (Finset.univ.erase x : Finset (Fin 32)).card = 31 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
    have hle := wCount_le_of_gap r (Finset.univ.erase x) 1 hS
      (fun u hu v hv => by simpa using hno (Finset.univ.erase x) (by omega) u hu v hv)
      a (Finset.mem_erase.mpr ⟨hxa.symm, Finset.mem_univ a⟩)
    have hge := wCount_ge_of_gap r (Finset.univ.erase x) 1 hS
      (fun u hu v hv => by simpa using hno (Finset.univ.erase x) (by omega) u hu v hv)
      a (Finset.mem_erase.mpr ⟨hxa.symm, Finset.mem_univ a⟩)
    rw [hScard, wCount_erase_one r x a hxa, hc0 a] at hle hge
    omega
  have hc1_unique : ∀ x : Fin 32, ∃ y : Fin 32, y ≠ x ∧ c1 r x y = 2 := by
    intro x
    have hsum : ∑ a ∈ Finset.univ.erase x, c1 r x a = 32 := by
      have hS : (Finset.univ.erase x : Finset (Fin 32)).Nonempty := by
        by_cases hx0 : x = 0
        · refine ⟨1, Finset.mem_erase.mpr ⟨by subst hx0; decide, Finset.mem_univ _⟩⟩
        · refine ⟨0, Finset.mem_erase.mpr ⟨Ne.symm hx0, Finset.mem_univ _⟩⟩
      have h1 := sum_wCount r (Finset.univ.erase x) hS
      have h2 : ∑ a ∈ Finset.univ.erase x, wCount r (Finset.univ.erase x) a =
          ∑ a ∈ Finset.univ.erase x, (32 + c1 r x a) := by
        refine Finset.sum_congr rfl (fun a ha => ?_)
        rw [wCount_erase_one r x a (Finset.ne_of_mem_erase ha).symm, hc0 a]
      rw [h2, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
        Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin] at h1
      omega
    by_contra hno2
    push Not at hno2
    have hle1 : ∀ a ∈ Finset.univ.erase x, c1 r x a ≤ 1 := by
      intro a ha
      have hne := Finset.ne_of_mem_erase ha
      rcases hc1_bounds x a hne.symm with h1 | h2
      · omega
      · exact False.elim (hno2 a hne h2)
    have hle31 : ∑ a ∈ Finset.univ.erase x, c1 r x a ≤ 31 := by
      calc ∑ a ∈ Finset.univ.erase x, c1 r x a
          ≤ ∑ _a ∈ Finset.univ.erase x, 1 := Finset.sum_le_sum hle1
        _ = 31 := by simp [Finset.card_erase_of_mem]
    omega
  let f : Fin 32 → Fin 32 := fun x => Classical.choose (hc1_unique x)
  have hf_ne : ∀ x, f x ≠ x := fun x => (Classical.choose_spec (hc1_unique x)).1
  have hf_val : ∀ x, c1 r x (f x) = 2 := fun x => (Classical.choose_spec (hc1_unique x)).2
  -- From |S| = 30, f is injective, hence bijective!
  have hf_inj : Function.Injective f := by
    intro x y hxy
    by_contra hne
    let z := f x
    have hzx : z ≠ x := hf_ne x
    have hzy : z ≠ y := by dsimp only [z]; rw [hxy]; exact hf_ne y
    let S : Finset (Fin 32) := Finset.univ \ {x, y}
    have hScard : S.card = 30 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_pair hne]
    have hzS : z ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, by simp [hzx, hzy]⟩
    have hle := wCount_le_of_gap r S 1 ⟨z, hzS⟩
      (fun u hu v hv => by simpa using hno S (by omega) u hu v hv) z hzS
    rw [hScard, wCount_sdiff_two r x y z hne hzx.symm hzy.symm, hc0 z, hf_val x] at hle
    have hfy : c1 r y z = 2 := by dsimp only [z]; rw [hxy]; exact hf_val y
    omega
  have hf_bij : Function.Bijective f := Finite.injective_iff_bijective.mp hf_inj
  -- Pick x0 = 0, y0 = f x0. Then sum_{z in univ \ {x0, y0}} c2 r x0 y0 z = c1 x0 y0 + c1 y0 x0 >= 3.
  let x0 : Fin 32 := 0
  let y0 : Fin 32 := f x0
  have hx0y0 : x0 ≠ y0 := (hf_ne x0).symm
  have hsum_c2 : 3 ≤ ∑ z ∈ (Finset.univ \ {x0, y0} : Finset (Fin 32)), c2 r x0 y0 z := by
    rw [sum_c2_eq_c1_add_c1 r x0 y0 hx0y0, hf_val x0]
    rcases hc1_bounds y0 x0 hx0y0.symm with h1 | h2 <;> omega
  have hc2_le1 : ∀ z ∈ (Finset.univ \ {x0, y0} : Finset (Fin 32)), c2 r x0 y0 z ≤ 1 := by
    intro z hz
    let S : Finset (Fin 32) := Finset.univ \ {x0, y0}
    have hScard : S.card = 30 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_pair hx0y0]
    have hle := wCount_le_of_gap r S 1 ⟨z, hz⟩
      (fun u hu v hv => by simpa using hno S (by omega) u hu v hv) z hz
    have hzx : x0 ≠ z := fun h => (Finset.mem_sdiff.mp hz).2 (by simp [h])
    have hzy : y0 ≠ z := fun h => (Finset.mem_sdiff.mp hz).2 (by simp [h])
    rw [hScard, wCount_sdiff_two r x0 y0 z hx0y0 hzx hzy, hc0 z] at hle
    rcases hc1_bounds x0 z hzx with hx1 | hx2 <;>
    rcases hc1_bounds y0 z hzy with hy1 | hy2 <;> omega
  -- So there are at least 3 distinct z in univ \ {x0, y0} with c2 r x0 y0 z >= 1.
  -- At most one of them is f y0. So there exists z != f y0 with c2 r x0 y0 z >= 1!
  have hex_z : ∃ z ∈ (Finset.univ \ {x0, y0} : Finset (Fin 32)), z ≠ f y0 ∧ 1 ≤ c2 r x0 y0 z := by
    by_contra hall
    push Not at hall
    have hle1 : ∑ z ∈ (Finset.univ \ {x0, y0} : Finset (Fin 32)), c2 r x0 y0 z ≤ 1 := by
      calc ∑ z ∈ (Finset.univ \ {x0, y0} : Finset (Fin 32)), c2 r x0 y0 z
          ≤ ∑ z ∈ (Finset.univ \ {x0, y0} : Finset (Fin 32)), if z = f y0 then 1 else 0 := by
            refine Finset.sum_le_sum (fun z hz => ?_)
            by_cases hzf : z = f y0
            · rw [if_pos hzf]; exact hc2_le1 z hz
            · rw [if_neg hzf]; have := hall z hz hzf; omega
        _ ≤ 1 := by
            rw [Finset.sum_ite_eq']
            split_ifs <;> omega
    omega
  rcases hex_z with ⟨z, hzS, hzfy0, hc2pos⟩
  obtain ⟨w, hfw⟩ := hf_bij.2 z
  have hwx0 : w ≠ x0 := by
    intro h; subst h
    exact (Finset.mem_sdiff.mp hzS).2 (by simp [hfw.symm, y0])
  have hwy0 : w ≠ y0 := by
    intro h; subst h
    exact hzfy0 hfw.symm
  have hwz : w ≠ z := by
    rw [← hfw]; exact (hf_ne w).symm
  have hzx0 : x0 ≠ z := fun h => (Finset.mem_sdiff.mp hzS).2 (by simp [h])
  have hzy0 : y0 ≠ z := fun h => (Finset.mem_sdiff.mp hzS).2 (by simp [h])
  let D : Finset (Fin 32) := {x0, y0, w}
  have hDcard : D.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hx0y0, hwx0.symm]), Finset.card_pair hwy0.symm]
  let S3 : Finset (Fin 32) := Finset.univ \ D
  have hS3card : S3.card = 29 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hDcard]
  have hzS3 : z ∈ S3 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, by simp [D, hzx0.symm, hzy0.symm, hwz.symm]⟩
  have hle3 := wCount_le_of_gap r S3 1 ⟨z, hzS3⟩
    (fun u hu v hv => by simpa using hno S3 (by omega) u hu v hv) z hzS3
  rw [hS3card] at hle3
  -- Now lower bound wCount r S3 z >= c0 z + c1 x0 z + c1 y0 z + c1 w z + c2 x0 y0 z >= 32 + 1 + 1 + 2 + 1 = 37!
  have hge37 : 37 ≤ wCount r S3 z := by
    rw [wCount_sdiff_eq r D z (by simp [D, hzx0.symm, hzy0.symm, hwz.symm])]
    let F0 := Finset.univ.filter (fun i : Fin 1024 => beatSet r i z = ∅)
    let Fx := Finset.univ.filter (fun i : Fin 1024 => beatSet r i z = {x0})
    let Fy := Finset.univ.filter (fun i : Fin 1024 => beatSet r i z = {y0})
    let Fw := Finset.univ.filter (fun i : Fin 1024 => beatSet r i z = {w})
    let Fxy := Finset.univ.filter (fun i : Fin 1024 => beatSet r i z = {x0, y0})
    have hsub : (((F0 ∪ Fx) ∪ Fy) ∪ Fw) ∪ Fxy ⊆ Finset.univ.filter (fun i : Fin 1024 => beatSet r i z ⊆ D) := by
      intro i hi
      simp only [F0, Fx, Fy, Fw, Fxy, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rcases hi with (((h | h) | h) | h) | h <;> rw [h] <;> simp [D, Finset.subset_iff]
    have hd1 : Disjoint F0 Fx := by
      rw [Finset.disjoint_filter]; intro i _ h0 h1; rw [h0] at h1; exact (Finset.singleton_ne_empty x0) h1.symm
    have hd2 : Disjoint (F0 ∪ Fx) Fy := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [F0, Fx, Fy, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with h0 | hx
      · rw [h0] at h2; exact (Finset.singleton_ne_empty y0) h2.symm
      · rw [hx] at h2; exact hx0y0 (Finset.singleton_injective h2)
    have hd3 : Disjoint ((F0 ∪ Fx) ∪ Fy) Fw := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [F0, Fx, Fy, Fw, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with (h0 | hx) | hy
      · rw [h0] at h2; exact (Finset.singleton_ne_empty w) h2.symm
      · rw [hx] at h2; exact hwx0 (Finset.singleton_injective h2).symm
      · rw [hy] at h2; exact hwy0 (Finset.singleton_injective h2).symm
    have hd4 : Disjoint (((F0 ∪ Fx) ∪ Fy) ∪ Fw) Fxy := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [F0, Fx, Fy, Fw, Fxy, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      have hc := congrArg Finset.card h2; rw [Finset.card_pair hx0y0] at hc
      rcases h1 with ((h0 | hx) | hy) | hw
      · rw [h0] at hc; simp at hc
      · rw [hx] at hc; simp at hc
      · rw [hy] at hc; simp at hc
      · rw [hw] at hc; simp at hc
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd4, Finset.card_union_of_disjoint hd3,
      Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1] at hcard_le
    have hF0 : F0.card = 32 := by
      have : F0.card = c0 r z := by
        dsimp only [F0]; unfold c0
        rw [Finset.card_filter, Finset.card_filter]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp [beatSet_eq_empty_iff]
      rw [this, hc0 z]
    have hFx : 1 ≤ Fx.card := by
      rcases hc1_bounds x0 z hzx0 with h1 | h2 <;> unfold Fx c1 at * <;> omega
    have hFy : 1 ≤ Fy.card := by
      rcases hc1_bounds y0 z hzy0 with h1 | h2 <;> unfold Fy c1 at * <;> omega
    have hFw : Fw.card = 2 := by
      have : Fw.card = c1 r w z := rfl
      rw [this, ← hfw, hf_val w]
    have hFxy : 1 ≤ Fxy.card := hc2pos
    omega
  omega

/-! ### Part 2a: violation r 1 2 (gap >= 3 for 1024 rows on 32 buckets) -/

def Wsum (r : Fin 1024 → Fin 32 ≃ Fin 32) (a : Fin 32) : ℕ :=
  (Finset.univ.filter (fun i : Fin 1024 => (r i a).val = 1)).card

def Esum (r : Fin 1024 → Fin 32 ≃ Fin 32) (a : Fin 32) : ℕ :=
  (Finset.univ.filter (fun i : Fin 1024 => (r i a).val = 2)).card

lemma sum_c0_eq (r : Fin 1024 → Fin 32 ≃ Fin 32) : ∑ a : Fin 32, c0 r a = 1024 := by
  unfold c0
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have hrow : ∀ i : Fin 1024, (∑ a : Fin 32, if (r i a).val = 0 then 1 else 0) = 1 := by
    intro i
    rw [Finset.sum_eq_single ((r i).symm ⟨0, by decide⟩)]
    · simp
    · intro a _ hne
      rw [if_neg]
      intro h0
      exact hne ((r i).injective (Fin.ext (by simp [h0])))
    · intro h; exact False.elim (h (Finset.mem_univ _))
  simp_rw [hrow]; simp

lemma sum_Wsum_eq (r : Fin 1024 → Fin 32 ≃ Fin 32) : ∑ a : Fin 32, Wsum r a = 1024 := by
  unfold Wsum
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have hrow : ∀ i : Fin 1024, (∑ a : Fin 32, if (r i a).val = 1 then 1 else 0) = 1 := by
    intro i
    rw [Finset.sum_eq_single ((r i).symm ⟨1, by decide⟩)]
    · simp
    · intro a _ hne
      rw [if_neg]
      intro h1
      exact hne ((r i).injective (Fin.ext (by simp [h1])))
    · intro h; exact False.elim (h (Finset.mem_univ _))
  simp_rw [hrow]; simp

lemma sum_Esum_eq (r : Fin 1024 → Fin 32 ≃ Fin 32) : ∑ a : Fin 32, Esum r a = 1024 := by
  unfold Esum
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have hrow : ∀ i : Fin 1024, (∑ a : Fin 32, if (r i a).val = 2 then 1 else 0) = 1 := by
    intro i
    rw [Finset.sum_eq_single ((r i).symm ⟨2, by decide⟩)]
    · simp
    · intro a _ hne
      rw [if_neg]
      intro h2
      exact hne ((r i).injective (Fin.ext (by simp [h2])))
    · intro h; exact False.elim (h (Finset.mem_univ _))
  simp_rw [hrow]; simp

lemma Wsum_eq_sum_c1 (r : Fin 1024 → Fin 32 ≃ Fin 32) (a : Fin 32) :
    Wsum r a = ∑ x ∈ Finset.univ.erase a, c1 r x a := by
  unfold Wsum c1
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases h1 : (r i a).val = 1
  · rw [if_pos h1]
    have hcard1 : (beatSet r i a).card = 1 := by rw [beatSet_card, h1]
    rcases Finset.card_eq_one.mp hcard1 with ⟨x0, hx0⟩
    have hx0ne : x0 ≠ a := by
      intro heq; subst heq
      have : x0 ∈ beatSet r i x0 := by rw [hx0]; simp
      have := (Finset.mem_filter.mp this).2; omega
    rw [Finset.sum_eq_single x0]
    · simp [hx0]
    · intro x _ hne
      rw [if_neg]; intro h; rw [hx0] at h; exact hne (Finset.singleton_injective h.symm)
    · intro h; exact False.elim (h (Finset.mem_erase.mpr ⟨hx0ne, Finset.mem_univ x0⟩))
  · rw [if_neg h1]
    symm
    refine Finset.sum_eq_zero (fun x _ => ?_)
    rw [if_neg]; intro h
    have := beatSet_card r i a; rw [h, Finset.card_singleton] at this; exact h1 this.symm

def edgeW (r : Fin 1024 → Fin 32 ≃ Fin 32) (a : Fin 32) (e : Finset (Fin 32)) : ℕ :=
  (Finset.univ.filter (fun i : Fin 1024 => beatSet r i a = e)).card

lemma Esum_eq_sum_edgeW (r : Fin 1024 → Fin 32 ≃ Fin 32) (a : Fin 32) :
    Esum r a = ∑ e ∈ (Finset.univ.erase a).powersetCard 2, edgeW r a e := by
  unfold Esum edgeW
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases h2 : (r i a).val = 2
  · rw [if_pos h2]
    have hcard2 : (beatSet r i a).card = 2 := by rw [beatSet_card, h2]
    have hmem : beatSet r i a ∈ (Finset.univ.erase a).powersetCard 2 := by
      rw [Finset.mem_powersetCard]
      refine ⟨?_, hcard2⟩
      intro x hx
      have hlt := (Finset.mem_filter.mp hx).2
      exact Finset.mem_erase.mpr ⟨by intro heq; subst heq; omega, Finset.mem_univ x⟩
    rw [Finset.sum_eq_single (beatSet r i a)]
    · simp
    · intro e _ hne; simp [hne.symm]
    · intro h; exact False.elim (h hmem)
  · rw [if_neg h2]
    symm
    refine Finset.sum_eq_zero (fun e he => ?_)
    rw [if_neg]; intro h
    have hc := beatSet_card r i a
    rw [h, (Finset.mem_powersetCard.mp he).2] at hc
    exact h2 hc.symm

lemma gain_le_wCount (r : Fin 1024 → Fin 32 ≃ Fin 32) (a : Fin 32)
    (D : Finset (Fin 32)) (haD : a ∉ D) :
    c0 r a + (∑ x ∈ D, c1 r x a) + (∑ e ∈ D.powersetCard 2, edgeW r a e) ≤
      wCount r (Finset.univ \ D) a := by
  rw [wCount_sdiff_eq r D a haD]
  let F0 := Finset.univ.filter (fun i : Fin 1024 => (r i a).val = 0)
  let F1 := Finset.univ.filter (fun i : Fin 1024 => (r i a).val = 1 ∧ beatSet r i a ⊆ D)
  let F2 := Finset.univ.filter (fun i : Fin 1024 => (r i a).val = 2 ∧ beatSet r i a ⊆ D)
  have hsub : (F0 ∪ F1) ∪ F2 ⊆ Finset.univ.filter (fun i : Fin 1024 => beatSet r i a ⊆ D) := by
    intro i hi
    simp only [F0, F1, F2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rcases hi with (h0 | ⟨_, hsub⟩) | ⟨_, hsub⟩
    · rw [(beatSet_eq_empty_iff r i a).mpr h0]; exact Finset.empty_subset D
    · exact hsub
    · exact hsub
  have hd01 : Disjoint F0 F1 := by
    rw [Finset.disjoint_filter]; intro i _ h0 ⟨h1, _⟩; omega
  have hd012 : Disjoint (F0 ∪ F1) F2 := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [F0, F1, F2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with h0 | ⟨h1', _⟩ <;> omega
  have hF1 : F1.card = ∑ x ∈ D, c1 r x a := by
    unfold F1 c1
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hc : (r i a).val = 1 ∧ beatSet r i a ⊆ D
    · rw [if_pos hc]
      have hcard1 : (beatSet r i a).card = 1 := by rw [beatSet_card, hc.1]
      rcases Finset.card_eq_one.mp hcard1 with ⟨x0, hx0⟩
      have hx0D : x0 ∈ D := hc.2 (by rw [hx0]; simp)
      rw [Finset.sum_eq_single x0]
      · simp [hx0]
      · intro x _ hne; rw [if_neg]; intro h; rw [hx0] at h; exact hne (Finset.singleton_injective h.symm)
      · intro h; exact False.elim (h hx0D)
    · rw [if_neg hc]
      symm
      refine Finset.sum_eq_zero (fun x hx => ?_)
      rw [if_neg]; intro h
      apply hc
      refine ⟨by have := beatSet_card r i a; rw [h, Finset.card_singleton] at this; exact this.symm,
        by rw [h]; exact Finset.singleton_subset_iff.mpr hx⟩
  have hF2 : F2.card = ∑ e ∈ D.powersetCard 2, edgeW r a e := by
    unfold F2 edgeW
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hc : (r i a).val = 2 ∧ beatSet r i a ⊆ D
    · rw [if_pos hc]
      have hmem : beatSet r i a ∈ D.powersetCard 2 :=
        Finset.mem_powersetCard.mpr ⟨hc.2, by rw [beatSet_card, hc.1]⟩
      rw [Finset.sum_eq_single (beatSet r i a)]
      · simp
      · intro e _ hne; simp [hne.symm]
      · intro h; exact False.elim (h hmem)
    · rw [if_neg hc]
      symm
      refine Finset.sum_eq_zero (fun e he => ?_)
      rw [if_neg]; intro h
      apply hc
      rcases Finset.mem_powersetCard.mp he with ⟨hsubD, hcard2⟩
      refine ⟨by have := beatSet_card r i a; rw [h, hcard2] at this; exact this.symm, by rw [h]; exact hsubD⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01, hF1, hF2] at hle
  exact hle

lemma avg_d16_bound (r : Fin 1024 → Fin 32 ≃ Fin 32) (a : Fin 32) (B16 : ℕ)
    (hB : ∀ D ∈ (Finset.univ.erase a).powersetCard 16,
      (∑ x ∈ D, c1 r x a) + (∑ e ∈ D.powersetCard 2, edgeW r a e) ≤ B16) :
    16 * Wsum r a + 8 * Esum r a ≤ 31 * B16 := by
  let U := Finset.univ.erase a
  have hUcard : U.card = 31 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
  have hsum_le :
      (∑ D ∈ U.powersetCard 16, ∑ x ∈ D, c1 r x a) +
      (∑ D ∈ U.powersetCard 16, ∑ e ∈ D.powersetCard 2, edgeW r a e) ≤
      (31 : ℕ).choose 16 * B16 := by
    rw [← Finset.sum_add_distrib]
    calc ∑ D ∈ U.powersetCard 16, ((∑ x ∈ D, c1 r x a) + (∑ e ∈ D.powersetCard 2, edgeW r a e))
        ≤ ∑ _D ∈ U.powersetCard 16, B16 := Finset.sum_le_sum hB
      _ = (31 : ℕ).choose 16 * B16 := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, hUcard]
  have hW_sum :
      ∑ D ∈ U.powersetCard 16, ∑ x ∈ D, c1 r x a = (30 : ℕ).choose 15 * Wsum r a := by
    rw [Wsum_eq_sum_c1, Finset.mul_sum]
    have h1 : ∑ D ∈ U.powersetCard 16, ∑ x ∈ D, c1 r x a =
        ∑ D ∈ U.powersetCard 16, ∑ x ∈ U, if x ∈ D then c1 r x a else 0 := by
      refine Finset.sum_congr rfl (fun D hD => ?_)
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hD).1]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    congr 1
    have hbij : ((U.powersetCard 16).filter (fun D => x ∈ D)).card =
        ((U.erase x).powersetCard 15).card := by
      refine Finset.card_bij (fun D _ => D.erase x) ?_ ?_ ?_
      · intro D hD
        rcases Finset.mem_filter.mp hD with ⟨hDP, hxD⟩
        rcases Finset.mem_powersetCard.mp hDP with ⟨hDU, hD16⟩
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.erase_subset_erase x hDU, by rw [Finset.card_erase_of_mem hxD, hD16]⟩
      · intro D₁ hD₁ D₂ hD₂ heq
        have hx1 := (Finset.mem_filter.mp hD₁).2
        have hx2 := (Finset.mem_filter.mp hD₂).2
        rw [← Finset.insert_erase hx1, ← Finset.insert_erase hx2, heq]
      · intro B hB
        rcases Finset.mem_powersetCard.mp hB with ⟨hBU, hB15⟩
        have hxnB : x ∉ B := fun h => (Finset.notMem_erase x U) (hBU h)
        refine ⟨insert x B, ?_, Finset.erase_insert hxnB⟩
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨Finset.insert_subset hx (Finset.Subset.trans hBU (Finset.erase_subset x U)),
          by rw [Finset.card_insert_of_notMem hxnB, hB15]⟩, Finset.mem_insert_self x B⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hx, hUcard]
  have hE_sum :
      ∑ D ∈ U.powersetCard 16, ∑ e ∈ D.powersetCard 2, edgeW r a e =
      (29 : ℕ).choose 14 * Esum r a := by
    rw [Esum_eq_sum_edgeW, Finset.mul_sum]
    have h1 : ∑ D ∈ U.powersetCard 16, ∑ e ∈ D.powersetCard 2, edgeW r a e =
        ∑ D ∈ U.powersetCard 16, ∑ e ∈ U.powersetCard 2, if e ⊆ D then edgeW r a e else 0 := by
      refine Finset.sum_congr rfl (fun D hD => ?_)
      rw [← Finset.sum_filter]
      congr 1; ext e
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · intro ⟨heD, he2⟩; exact ⟨⟨Finset.Subset.trans heD (Finset.mem_powersetCard.mp hD).1, he2⟩, heD⟩
      · intro ⟨⟨_, he2⟩, heD⟩; exact ⟨heD, he2⟩
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun e he => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    congr 1
    rcases Finset.mem_powersetCard.mp he with ⟨heU, he2⟩
    have hbij : ((U.powersetCard 16).filter (fun D => e ⊆ D)).card =
        ((U \ e).powersetCard 14).card := by
      refine Finset.card_bij (fun D _ => D \ e) ?_ ?_ ?_
      · intro D hD
        rcases Finset.mem_filter.mp hD with ⟨hDP, heD⟩
        rcases Finset.mem_powersetCard.mp hDP with ⟨hDU, hD16⟩
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.sdiff_subset_sdiff hDU (Finset.Subset.refl e),
          by rw [Finset.card_sdiff_of_subset heD, hD16, he2]⟩
      · intro D₁ hD₁ D₂ hD₂ heq
        have he1 := (Finset.mem_filter.mp hD₁).2
        have he2' := (Finset.mem_filter.mp hD₂).2
        rw [← Finset.sdiff_union_of_subset he1, ← Finset.sdiff_union_of_subset he2', heq]
      · intro B hB
        rcases Finset.mem_powersetCard.mp hB with ⟨hBU, hB14⟩
        have hdisj : Disjoint B e := by
          rw [Finset.disjoint_left]; intro x hxB hxe
          exact (Finset.mem_sdiff.mp (hBU hxB)).2 hxe
        refine ⟨B ∪ e, ?_, Finset.union_sdiff_cancel_right hdisj⟩
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨Finset.union_subset (Finset.Subset.trans hBU Finset.sdiff_subset) heU,
          by rw [Finset.card_union_of_disjoint hdisj, hB14, he2]⟩, Finset.subset_union_right⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset heU, hUcard, he2]
  rw [hW_sum, hE_sum] at hsum_le
  have h1 : (30 : ℕ).choose 15 = 2 * (29 : ℕ).choose 14 := by decide
  have h2 : 8 * (31 : ℕ).choose 16 = 31 * (29 : ℕ).choose 14 := by decide
  have hpos : 0 < (29 : ℕ).choose 14 := by decide
  nlinarith

-- Graph helper: pad a subset of size <= k inside a larger set P of size >= k to exact size k
lemma exists_superset_card {α : Type*} [DecidableEq α] (S P : Finset α) (k : ℕ)
    (hSP : S ⊆ P) (hSk : S.card ≤ k) (hkP : k ≤ P.card) :
    ∃ D ⊆ P, S ⊆ D ∧ D.card = k := by
  have hdiff : k - S.card ≤ (P \ S).card := by
    rw [Finset.card_sdiff_of_subset hSP]; omega
  obtain ⟨T, hTP, hTk⟩ := Finset.exists_subset_card_eq hdiff
  refine ⟨S ∪ T, Finset.union_subset hSP (Finset.Subset.trans hTP Finset.sdiff_subset),
    Finset.subset_union_left, ?_⟩
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]; intro x hxS hxT
    exact (Finset.mem_sdiff.mp (hTP hxT)).2 hxS
  rw [Finset.card_union_of_disjoint hdisj, hTk]
  omega

-- Sum of edge weights on P is bounded if every 5-subset has <= 1 edge
lemma edges_le_one_of_five (P : Finset (Fin 32)) (ew : Finset (Fin 32) → ℕ)
    (hP5 : 5 ≤ P.card)
    (h5 : ∀ D ∈ P.powersetCard 5, ∑ e ∈ D.powersetCard 2, ew e ≤ 1) :
    ∑ e ∈ P.powersetCard 2, ew e ≤ 1 := by
  by_contra hgt
  push Not at hgt
  by_cases hex2 : ∃ e ∈ P.powersetCard 2, 2 ≤ ew e
  · rcases hex2 with ⟨e, heP, hew2⟩
    rcases Finset.mem_powersetCard.mp heP with ⟨heSub, heCard⟩
    obtain ⟨D, hDP, heD, hD5⟩ := exists_superset_card e P 5 heSub (by omega) hP5
    have hle := h5 D (Finset.mem_powersetCard.mpr ⟨hDP, hD5⟩)
    have hmem : e ∈ D.powersetCard 2 := Finset.mem_powersetCard.mpr ⟨heD, heCard⟩
    have hge := Finset.single_le_sum (f := ew) (fun _ _ => Nat.zero_le _) hmem
    omega
  · push Not at hex2
    have hpos_card : 2 ≤ ((P.powersetCard 2).filter (fun e => 1 ≤ ew e)).card := by
      by_contra hlt
      have hle1 : ((P.powersetCard 2).filter (fun e => 1 ≤ ew e)).card ≤ 1 := by omega
      have hsum_le : ∑ e ∈ P.powersetCard 2, ew e ≤ ((P.powersetCard 2).filter (fun e => 1 ≤ ew e)).card := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        refine Finset.sum_le_sum (fun e he => ?_)
        have hlt2 := hex2 e he
        split_ifs <;> omega
      omega
    obtain ⟨e1, he1, e2, he2, hne⟩ := Finset.one_lt_card.mp hpos_card
    rcases Finset.mem_filter.mp he1 with ⟨he1P, hw1⟩
    rcases Finset.mem_filter.mp he2 with ⟨he2P, hw2⟩
    rcases Finset.mem_powersetCard.mp he1P with ⟨h1Sub, h1C⟩
    rcases Finset.mem_powersetCard.mp he2P with ⟨h2Sub, h2C⟩
    have huCard : (e1 ∪ e2).card ≤ 4 := by
      calc (e1 ∪ e2).card ≤ e1.card + e2.card := Finset.card_union_le _ _
        _ = 4 := by omega
    obtain ⟨D, hDP, huD, hD5⟩ := exists_superset_card (e1 ∪ e2) P 5
      (Finset.union_subset h1Sub h2Sub) (by omega) hP5
    have hle := h5 D (Finset.mem_powersetCard.mpr ⟨hDP, hD5⟩)
    have hsub2 : ({e1, e2} : Finset (Finset (Fin 32))) ⊆ D.powersetCard 2 := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he'
      · exact Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans Finset.subset_union_left huD, h1C⟩
      · rw [Finset.mem_singleton.mp he']
        exact Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans Finset.subset_union_right huD, h2C⟩
    have hge : ew e1 + ew e2 ≤ ∑ e ∈ D.powersetCard 2, ew e := by
      rw [← Finset.sum_pair hne]
      exact Finset.sum_le_sum_of_subset hsub2
    omega

-- Sum of edge weights on P is <= P.card / 2 if every 5-subset has <= 2 edges and P.card >= 5
lemma edges_le_half_of_five (P : Finset (Fin 32)) (ew : Finset (Fin 32) → ℕ)
    (hP5 : 5 ≤ P.card)
    (h5 : ∀ D ∈ P.powersetCard 5, ∑ e ∈ D.powersetCard 2, ew e ≤ 2) :
    ∑ e ∈ P.powersetCard 2, ew e ≤ P.card / 2 := by
  let deg : Fin 32 → ℕ := fun v => ∑ e ∈ (P.powersetCard 2).filter (fun e => v ∈ e), ew e
  have hhand : ∑ v ∈ P, deg v = 2 * ∑ e ∈ P.powersetCard 2, ew e := by
    simp only [deg, Finset.sum_filter]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun e he => ?_)
    rcases Finset.mem_powersetCard.mp he with ⟨heP, he2⟩
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr heP,
      Finset.sum_const, smul_eq_mul, he2]
  by_cases hdeg1 : ∀ v ∈ P, deg v ≤ 1
  · have hle : ∑ v ∈ P, deg v ≤ P.card := by
      calc ∑ v ∈ P, deg v ≤ ∑ _v ∈ P, 1 := Finset.sum_le_sum hdeg1
        _ = P.card := by simp
    omega
  · push Not at hdeg1
    rcases hdeg1 with ⟨v, hvP, hdegv⟩
    -- v has >= 2 incident edges in P (using <= 3 vertices). Then NO OTHER edge can exist in P!
    suffices hle2 : ∑ e ∈ P.powersetCard 2, ew e ≤ 2 by omega
    by_contra hgt2
    push Not at hgt2
    -- Find subset S subset P with S.card <= 3 containing >= 2 incident edges of v
    have hexS : ∃ S ⊆ P, S.card ≤ 3 ∧ 2 ≤ ∑ e ∈ S.powersetCard 2, ew e := by
      by_cases hex2 : ∃ e ∈ (P.powersetCard 2).filter (fun e => v ∈ e), 2 ≤ ew e
      · rcases hex2 with ⟨e, he, hew⟩
        rcases Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1 with ⟨heP, he2⟩
        refine ⟨e, heP, by omega, ?_⟩
        exact le_trans hew (Finset.single_le_sum (f := ew) (fun _ _ => Nat.zero_le _)
          (Finset.mem_powersetCard.mpr ⟨Finset.Subset.refl e, he2⟩))
      · push Not at hex2
        have hpos2 : 2 ≤ (((P.powersetCard 2).filter (fun e => v ∈ e)).filter (fun e => 1 ≤ ew e)).card := by
          by_contra hlt
          have hsum_le : deg v ≤ (((P.powersetCard 2).filter (fun e => v ∈ e)).filter (fun e => 1 ≤ ew e)).card := by
            rw [Finset.card_eq_sum_ones, Finset.sum_filter]
            refine Finset.sum_le_sum (fun e he => ?_)
            have hlt2 := hex2 e he
            split_ifs <;> omega
          omega
        obtain ⟨e1, he1, e2, he2, hne⟩ := Finset.one_lt_card.mp hpos2
        rcases Finset.mem_filter.mp he1 with ⟨he1v, hw1⟩
        rcases Finset.mem_filter.mp he2 with ⟨he2v, hw2⟩
        rcases Finset.mem_filter.mp he1v with ⟨he1P, hv1⟩
        rcases Finset.mem_filter.mp he2v with ⟨he2P, hv2⟩
        rcases Finset.mem_powersetCard.mp he1P with ⟨h1P, h1C⟩
        rcases Finset.mem_powersetCard.mp he2P with ⟨h2P, h2C⟩
        have hinter : 1 ≤ (e1 ∩ e2).card := Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hv1, hv2⟩⟩
        have hu3 : (e1 ∪ e2).card ≤ 3 := by
          have := Finset.card_union_add_card_inter e1 e2; omega
        refine ⟨e1 ∪ e2, Finset.union_subset h1P h2P, hu3, ?_⟩
        have hsub2 : ({e1, e2} : Finset (Finset (Fin 32))) ⊆ (e1 ∪ e2).powersetCard 2 := by
          intro e he
          rcases Finset.mem_insert.mp he with rfl | he'
          · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_union_left, h1C⟩
          · rw [Finset.mem_singleton.mp he']
            exact Finset.mem_powersetCard.mpr ⟨Finset.subset_union_right, h2C⟩
        have hge : ew e1 + ew e2 ≤ ∑ e ∈ (e1 ∪ e2).powersetCard 2, ew e := by
          rw [← Finset.sum_pair hne]; exact Finset.sum_le_sum_of_subset hsub2
        omega
    rcases hexS with ⟨S, hSP, hS3, hSew⟩
    -- Since total sum >= 3, either S itself already has >= 3, or there is an edge e3 not in S.powersetCard 2 with ew e3 >= 1
    by_cases hSge3 : 3 ≤ ∑ e ∈ S.powersetCard 2, ew e
    · obtain ⟨D, hDP, hSD, hD5⟩ := exists_superset_card S P 5 hSP (by omega) hP5
      have hle := h5 D (Finset.mem_powersetCard.mpr ⟨hDP, hD5⟩)
      have hsub : S.powersetCard 2 ⊆ D.powersetCard 2 := Finset.powersetCard_mono hSD
      have hge := Finset.sum_le_sum_of_subset (f := ew) hsub
      omega
    · have hex3 : ∃ e3 ∈ P.powersetCard 2 \ S.powersetCard 2, 1 ≤ ew e3 := by
        by_contra hno3
        push Not at hno3
        have hsub : S.powersetCard 2 ⊆ P.powersetCard 2 := Finset.powersetCard_mono hSP
        have hsum_eq : ∑ e ∈ P.powersetCard 2, ew e = ∑ e ∈ S.powersetCard 2, ew e := by
          rw [← Finset.sum_sdiff hsub]
          have hz : ∑ e ∈ P.powersetCard 2 \ S.powersetCard 2, ew e = 0 :=
            Finset.sum_eq_zero (fun e he => by have := hno3 e he; omega)
          omega
        omega
      rcases hex3 with ⟨e3, he3, hw3⟩
      rcases Finset.mem_sdiff.mp he3 with ⟨he3P, he3nS⟩
      rcases Finset.mem_powersetCard.mp he3P with ⟨h3P, h3C⟩
      have hu5 : (S ∪ e3).card ≤ 5 := by
        calc (S ∪ e3).card ≤ S.card + e3.card := Finset.card_union_le _ _
          _ ≤ 5 := by omega
      obtain ⟨D, hDP, huD, hD5⟩ := exists_superset_card (S ∪ e3) P 5
        (Finset.union_subset hSP h3P) hu5 hP5
      have hle := h5 D (Finset.mem_powersetCard.mpr ⟨hDP, hD5⟩)
      have hsubD : insert e3 (S.powersetCard 2) ⊆ D.powersetCard 2 := by
        intro e he
        rcases Finset.mem_insert.mp he with rfl | heS
        · exact Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans Finset.subset_union_right huD, h3C⟩
        · exact Finset.powersetCard_mono (Finset.Subset.trans Finset.subset_union_left huD) heS
      have hge : ew e3 + ∑ e ∈ S.powersetCard 2, ew e ≤ ∑ e ∈ D.powersetCard 2, ew e := by
        rw [← Finset.sum_insert he3nS]
        exact Finset.sum_le_sum_of_subset hsubD
      omega

-- Sum of edge weights on U (card 31) is <= 31 if every 5-subset has <= 3 edges
lemma edges_le_31_of_five (U : Finset (Fin 32)) (ew : Finset (Fin 32) → ℕ)
    (hU31 : U.card = 31)
    (h5 : ∀ D ∈ U.powersetCard 5, ∑ e ∈ D.powersetCard 2, ew e ≤ 3) :
    ∑ e ∈ U.powersetCard 2, ew e ≤ 31 := by
  let deg : Fin 32 → ℕ := fun v => ∑ e ∈ (U.powersetCard 2).filter (fun e => v ∈ e), ew e
  have hhand : ∑ v ∈ U, deg v = 2 * ∑ e ∈ U.powersetCard 2, ew e := by
    simp only [deg, Finset.sum_filter]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun e he => ?_)
    rcases Finset.mem_powersetCard.mp he with ⟨heU, he2⟩
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr heU,
      Finset.sum_const, smul_eq_mul, he2]
  -- Step 1: every v in U has deg v <= 3
  have hdeg_le3 : ∀ v ∈ U, deg v ≤ 3 := by
    intro v hvU
    by_contra hgt3
    push Not at hgt3
    -- Pick a subset of at most 4 incident edges of v whose weights sum to >= 4
    let inc := ((U.powersetCard 2).filter (fun e => v ∈ e)).filter (fun e => 1 ≤ ew e)
    have hsum_inc : ∑ e ∈ inc, ew e = deg v := by
      unfold inc deg
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      split_ifs <;> omega
    have hexF : ∃ F ⊆ inc, F.card ≤ 4 ∧ 4 ≤ ∑ e ∈ F, ew e := by
      by_cases hcard4 : inc.card ≤ 4
      · exact ⟨inc, Finset.Subset.refl _, hcard4, by omega⟩
      · obtain ⟨F, hFinc, hF4⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ inc.card)
        refine ⟨F, hFinc, by omega, ?_⟩
        calc 4 = ∑ _e ∈ F, 1 := by simp [hF4]
          _ ≤ ∑ e ∈ F, ew e := Finset.sum_le_sum (fun e he => (Finset.mem_filter.mp (hFinc he)).2)
    rcases hexF with ⟨F, hFinc, hF4, hFsum⟩
    let S : Finset (Fin 32) := insert v (F.biUnion (fun e => e.erase v))
    have hSU : S ⊆ U := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxB
      · exact hvU
      · rcases Finset.mem_biUnion.mp hxB with ⟨e, heF, hxe⟩
        have heP := (Finset.mem_filter.mp (Finset.mem_filter.mp (hFinc heF)).1).1
        exact (Finset.mem_powersetCard.mp heP).1 (Finset.mem_of_mem_erase hxe)
    have hS5 : S.card ≤ 5 := by
      calc S.card ≤ (F.biUnion (fun e => e.erase v)).card + 1 := Finset.card_insert_le _ _
        _ ≤ (∑ e ∈ F, (e.erase v).card) + 1 := by gcongr; exact Finset.card_biUnion_le
        _ = F.card + 1 := by
            congr 1
            have h1 : ∀ e ∈ F, (e.erase v).card = 1 := by
              intro e he
              have hev := (Finset.mem_filter.mp (hFinc he)).1
              have hv_in := (Finset.mem_filter.mp hev).2
              have he2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hev).1).2
              rw [Finset.card_erase_of_mem hv_in, he2]
            rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ 5 := by omega
    obtain ⟨D, hDU, hSD, hD5⟩ := exists_superset_card S U 5 hSU hS5 (by omega)
    have hle := h5 D (Finset.mem_powersetCard.mpr ⟨hDU, hD5⟩)
    have hFD : F ⊆ D.powersetCard 2 := by
      intro e heF
      have hev := (Finset.mem_filter.mp (hFinc heF)).1
      have he2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hev).1).2
      rw [Finset.mem_powersetCard]
      refine ⟨?_, he2⟩
      intro x hxe
      apply hSD
      by_cases hxv : x = v
      · rw [hxv]; exact Finset.mem_insert_self v _
      · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨e, heF, Finset.mem_erase.mpr ⟨hxv, hxe⟩⟩)
    have hge := Finset.sum_le_sum_of_subset (f := ew) hFD
    omega
  -- Step 2: if any edge has ew e >= 2 and v in e has deg v = 3, then total sum <= 3!
  by_cases hmult : ∃ v ∈ U, deg v = 3 ∧ ∃ e ∈ (U.powersetCard 2).filter (fun e => v ∈ e), 2 ≤ ew e
  · rcases hmult with ⟨v, hvU, hdegv, e0, he0, hw0⟩
    suffices hle3 : ∑ e ∈ U.powersetCard 2, ew e ≤ 3 by omega
    by_contra hgt3
    push Not at hgt3
    -- v's incident edges sum to 3 and use <= 3 vertices (since e0 has weight >= 2)!
    let inc := ((U.powersetCard 2).filter (fun e => v ∈ e)).filter (fun e => 1 ≤ ew e)
    have hsum_inc : ∑ e ∈ inc, ew e = 3 := by
      have : ∑ e ∈ inc, ew e = deg v := by
        unfold inc deg; rw [Finset.sum_filter]; refine Finset.sum_congr rfl (fun e _ => by split_ifs <;> omega)
      omega
    have he0_inc : e0 ∈ inc := Finset.mem_filter.mpr ⟨he0, by omega⟩
    have hinc_card : inc.card ≤ 2 := by
      have hrest : ∑ e ∈ inc.erase e0, ew e = 3 - ew e0 := by
        have := Finset.add_sum_erase inc ew he0_inc; omega
      have hle_rest : (inc.erase e0).card ≤ 3 - ew e0 := by
        calc (inc.erase e0).card = ∑ _e ∈ inc.erase e0, 1 := by simp
          _ ≤ ∑ e ∈ inc.erase e0, ew e := Finset.sum_le_sum (fun e he =>
              (Finset.mem_filter.mp (Finset.mem_of_mem_erase he)).2)
          _ = 3 - ew e0 := hrest
      have := Finset.card_erase_of_mem he0_inc
      omega
    let S : Finset (Fin 32) := insert v (inc.biUnion (fun e => e.erase v))
    have hSU : S ⊆ U := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxB
      · exact hvU
      · rcases Finset.mem_biUnion.mp hxB with ⟨e, heF, hxe⟩
        exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp heF).1).1).1
          (Finset.mem_of_mem_erase hxe)
    have hS3 : S.card ≤ 3 := by
      calc S.card ≤ (inc.biUnion (fun e => e.erase v)).card + 1 := Finset.card_insert_le _ _
        _ ≤ (∑ e ∈ inc, (e.erase v).card) + 1 := by gcongr; exact Finset.card_biUnion_le
        _ = inc.card + 1 := by
            congr 1
            have h1 : ∀ e ∈ inc, (e.erase v).card = 1 := by
              intro e he
              have hev := (Finset.mem_filter.mp he).1
              rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hev).2,
                (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hev).1).2]
            rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ 3 := by omega
    have hincS : inc ⊆ S.powersetCard 2 := by
      intro e he
      have hev := (Finset.mem_filter.mp he).1
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hxe => ?_, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hev).1).2⟩
      by_cases hxv : x = v
      · rw [hxv]; exact Finset.mem_insert_self v _
      · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_erase.mpr ⟨hxv, hxe⟩⟩)
    -- Total sum >= 4, so either S has >= 4 or there is e3 outside S with ew e3 >= 1
    by_cases hSge4 : 4 ≤ ∑ e ∈ S.powersetCard 2, ew e
    · obtain ⟨D, hDU, hSD, hD5⟩ := exists_superset_card S U 5 hSU (by omega) (by omega)
      have hle := h5 D (Finset.mem_powersetCard.mpr ⟨hDU, hD5⟩)
      have hge := Finset.sum_le_sum_of_subset (f := ew) (Finset.powersetCard_mono (n := 2) hSD)
      omega
    · have hex3 : ∃ e3 ∈ U.powersetCard 2 \ S.powersetCard 2, 1 ≤ ew e3 := by
        by_contra hno3; push Not at hno3
        have hsum_eq : ∑ e ∈ U.powersetCard 2, ew e = ∑ e ∈ S.powersetCard 2, ew e := by
          rw [← Finset.sum_sdiff (Finset.powersetCard_mono hSU)]
          have hz : ∑ e ∈ U.powersetCard 2 \ S.powersetCard 2, ew e = 0 :=
            Finset.sum_eq_zero (fun e he => by have := hno3 e he; omega)
          omega
        omega
      rcases hex3 with ⟨e3, he3, hw3⟩
      rcases Finset.mem_sdiff.mp he3 with ⟨he3U, he3nS⟩
      rcases Finset.mem_powersetCard.mp he3U with ⟨h3U, h3C⟩
      have hu5 : (S ∪ e3).card ≤ 5 := by
        calc (S ∪ e3).card ≤ S.card + e3.card := Finset.card_union_le _ _
          _ ≤ 5 := by omega
      obtain ⟨D, hDU, huD, hD5⟩ := exists_superset_card (S ∪ e3) U 5 (Finset.union_subset hSU h3U) hu5 (by omega)
      have hle := h5 D (Finset.mem_powersetCard.mpr ⟨hDU, hD5⟩)
      have hsubD : insert e3 (S.powersetCard 2) ⊆ D.powersetCard 2 := by
        intro e he
        rcases Finset.mem_insert.mp he with rfl | heS
        · exact Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans Finset.subset_union_right huD, h3C⟩
        · exact Finset.powersetCard_mono (Finset.Subset.trans Finset.subset_union_left huD) heS
      have hge : ew e3 + ∑ e ∈ S.powersetCard 2, ew e ≤ ∑ e ∈ D.powersetCard 2, ew e := by
        rw [← Finset.sum_insert he3nS]; exact Finset.sum_le_sum_of_subset hsubD
      have hSge3 : 3 ≤ ∑ e ∈ S.powersetCard 2, ew e := by
        calc 3 = ∑ e ∈ inc, ew e := hsum_inc.symm
          _ ≤ ∑ e ∈ S.powersetCard 2, ew e := Finset.sum_le_sum_of_subset hincS
      omega
  · -- Step 3: Every v with deg v = 3 has 3 distinct neighbors, each of deg = 1!
    push Not at hmult
    let T := U.filter (fun v => deg v = 3)
    let S1 := U.filter (fun v => deg v = 1)
    let N3 : Fin 32 → Finset (Fin 32) := fun v => U.filter (fun u => u ≠ v ∧ 1 ≤ ew {v, u})
    have hN3_card : ∀ v ∈ T, (N3 v).card = 3 := by
      intro v hvT
      rcases Finset.mem_filter.mp hvT with ⟨hvU, hdegv⟩
      have hbij : (N3 v).card = (((U.powersetCard 2).filter (fun e => v ∈ e)).filter (fun e => 1 ≤ ew e)).card := by
        refine Finset.card_bij (fun u _ => {v, u}) ?_ ?_ ?_
        · intro u hu
          rcases Finset.mem_filter.mp hu with ⟨huU, huv, hwu⟩
          rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powersetCard]
          exact ⟨⟨⟨Finset.insert_subset hvU (Finset.singleton_subset_iff.mpr huU), Finset.card_pair huv.symm⟩,
            Finset.mem_insert_self v {u}⟩, hwu⟩
        · intro u1 hu1 u2 hu2 heq
          have h1 : u1 ≠ v := (Finset.mem_filter.mp hu1).2.1
          have hmem : u1 ∈ ({v, u2} : Finset (Fin 32)) := by rw [← heq]; simp
          simpa [h1] using hmem
        · intro e he
          rcases Finset.mem_filter.mp he with ⟨hev, hwe⟩
          rcases Finset.mem_filter.mp hev with ⟨heP, hv_in⟩
          rcases Finset.mem_powersetCard.mp heP with ⟨heU, he2⟩
          have hc1 : (e.erase v).card = 1 := by rw [Finset.card_erase_of_mem hv_in, he2]
          rcases Finset.card_eq_one.mp hc1 with ⟨u, hu⟩
          have hu_in : u ∈ e.erase v := by rw [hu]; simp
          have huv : u ≠ v := Finset.ne_of_mem_erase hu_in
          have he_eq : {v, u} = e := by
            rw [← Finset.insert_erase hv_in, hu]
          refine ⟨u, Finset.mem_filter.mpr ⟨heU (Finset.mem_of_mem_erase hu_in), huv, by rw [he_eq]; exact hwe⟩, he_eq⟩
      rw [hbij]
      let inc := ((U.powersetCard 2).filter (fun e => v ∈ e)).filter (fun e => 1 ≤ ew e)
      have h1 : ∀ e ∈ inc, ew e = 1 := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨hev, hge1⟩
        have hlt2 := hmult v hvU hdegv e hev
        omega
      have hsum : ∑ e ∈ inc, ew e = 3 := by
        have : ∑ e ∈ inc, ew e = deg v := by
          unfold inc deg; rw [Finset.sum_filter]; refine Finset.sum_congr rfl (fun e _ => by split_ifs <;> omega)
        omega
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one] at hsum
      exact hsum
    have hN3_sub_S1 : ∀ v ∈ T, N3 v ⊆ S1 := by
      intro v hvT u hu
      rcases Finset.mem_filter.mp hvT with ⟨hvU, hdegv⟩
      rcases Finset.mem_filter.mp hu with ⟨huU, huv, hwu⟩
      rw [Finset.mem_filter]
      refine ⟨huU, ?_⟩
      have hge1 : 1 ≤ deg u := by
        have hmem : {v, u} ∈ (U.powersetCard 2).filter (fun e => u ∈ e) := by
          rw [Finset.mem_filter, Finset.mem_powersetCard]
          exact ⟨⟨Finset.insert_subset hvU (Finset.singleton_subset_iff.mpr huU), Finset.card_pair huv.symm⟩, by simp⟩
        exact le_trans hwu (Finset.single_le_sum (f := ew) (fun _ _ => Nat.zero_le _) hmem)
      by_contra hne1
      have hge2 : 2 ≤ deg u := by omega
      -- u has another incident edge e' != {v, u} with ew e' >= 1 (or ew {v, u} >= 2, impossible by hmult)
      have hwu1 : ew {v, u} = 1 := by
        have hmem : {v, u} ∈ (U.powersetCard 2).filter (fun e => v ∈ e) := by
          rw [Finset.mem_filter, Finset.mem_powersetCard]
          exact ⟨⟨Finset.insert_subset hvU (Finset.singleton_subset_iff.mpr huU), Finset.card_pair huv.symm⟩, by simp⟩
        have hlt2 := hmult v hvU hdegv {v, u} hmem
        omega
      have hex_e' : ∃ e' ∈ ((U.powersetCard 2).filter (fun e => u ∈ e)).erase {v, u}, 1 ≤ ew e' := by
        by_contra hno'; push Not at hno'
        have hmem : {v, u} ∈ (U.powersetCard 2).filter (fun e => u ∈ e) := by
          rw [Finset.mem_filter, Finset.mem_powersetCard]
          exact ⟨⟨Finset.insert_subset hvU (Finset.singleton_subset_iff.mpr huU), Finset.card_pair huv.symm⟩, by simp⟩
        have hsum := Finset.add_sum_erase ((U.powersetCard 2).filter (fun e => u ∈ e)) ew hmem
        have hz : ∑ e ∈ ((U.powersetCard 2).filter (fun e => u ∈ e)).erase {v, u}, ew e = 0 :=
          Finset.sum_eq_zero (fun e he => by have := hno' e he; omega)
        change ew {v, u} + _ = deg u at hsum
        omega
      rcases hex_e' with ⟨e', he', hwe'⟩
      have he'ne : e' ≠ {v, u} := Finset.ne_of_mem_erase he'
      have he'u := Finset.mem_of_mem_erase he'
      rcases Finset.mem_filter.mp he'u with ⟨he'P, hu_in⟩
      rcases Finset.mem_powersetCard.mp he'P with ⟨he'U, he'2⟩
      -- S = {v} u N3(v) u e' has card <= 1 + 3 + 1 = 5 (since u in N3(v) n e') and >= 4 edges!
      let S : Finset (Fin 32) := insert v (N3 v) ∪ e'
      have hSU : S ⊆ U := by
        refine Finset.union_subset (Finset.insert_subset hvU ?_) he'U
        intro x hx; exact (Finset.mem_filter.mp hx).1
      have hS5 : S.card ≤ 5 := by
        have h1 : (insert v (N3 v)).card ≤ 4 := by
          calc (insert v (N3 v)).card ≤ (N3 v).card + 1 := Finset.card_insert_le _ _
            _ = 4 := by rw [hN3_card v hvT]
        have hu_inter : 1 ≤ (insert v (N3 v) ∩ e').card :=
          Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hu, hu_in⟩⟩
        have := Finset.card_union_add_card_inter (insert v (N3 v)) e'
        dsimp only [S]
        omega
      obtain ⟨D, hDU, hSD, hD5⟩ := exists_superset_card S U 5 hSU hS5 (by omega)
      have hle := h5 D (Finset.mem_powersetCard.mpr ⟨hDU, hD5⟩)
      -- 3 edges from v to N3(v), plus e' (which is not among them!)
      let E3 : Finset (Finset (Fin 32)) := (N3 v).image (fun w => {v, w})
      have hE3_card : E3.card = 3 := by
        rw [Finset.card_image_of_injOn, hN3_card v hvT]
        intro w1 hw1 w2 hw2 heq
        dsimp only at heq
        have h1 : w1 ≠ v := (Finset.mem_filter.mp hw1).2.1
        have hmem : w1 ∈ ({v, w2} : Finset (Fin 32)) := by rw [← heq]; simp
        simpa [h1] using hmem
      have he'_not : e' ∉ E3 := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨w, hw, hweq⟩
        have huw : u ∈ ({v, w} : Finset (Fin 32)) := by rw [hweq]; exact hu_in
        have : u = w := by simpa [huv] using huw
        subst this
        exact he'ne hweq.symm
      have hsubD : insert e' E3 ⊆ D.powersetCard 2 := by
        intro e he
        rcases Finset.mem_insert.mp he with rfl | heE3
        · exact Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans Finset.subset_union_right hSD, he'2⟩
        · rcases Finset.mem_image.mp heE3 with ⟨w, hw, rfl⟩
          rw [Finset.mem_powersetCard]
          refine ⟨?_, Finset.card_pair (Finset.mem_filter.mp hw).2.1.symm⟩
          exact Finset.Subset.trans (Finset.insert_subset (Finset.mem_insert_self v _)
            (Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem hw)))
            (Finset.Subset.trans Finset.subset_union_left hSD)
      have hge4 : 4 ≤ ∑ e ∈ D.powersetCard 2, ew e := by
        calc 4 = 1 + ∑ _e ∈ E3, 1 := by simp [hE3_card]
          _ ≤ ew e' + ∑ e ∈ E3, ew e := by
              refine add_le_add hwe' (Finset.sum_le_sum (fun e he => ?_))
              rcases Finset.mem_image.mp he with ⟨w, hw, rfl⟩
              exact (Finset.mem_filter.mp hw).2.2
          _ = ∑ e ∈ insert e' E3, ew e := (Finset.sum_insert he'_not).symm
          _ ≤ ∑ e ∈ D.powersetCard 2, ew e := Finset.sum_le_sum_of_subset hsubD
      omega
    -- The sets N3 v (v in T) are pairwise disjoint!
    have hN3_disj : (T : Set (Fin 32)).PairwiseDisjoint N3 := by
      intro v1 hv1 v2 hv2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      have hdeg1 : deg u = 1 := (Finset.mem_filter.mp (hN3_sub_S1 v1 hv1 hu1)).2
      rcases Finset.mem_filter.mp hu1 with ⟨huU, huv1, hwu1⟩
      rcases Finset.mem_filter.mp hu2 with ⟨_, huv2, hwu2⟩
      have hv1U := (Finset.mem_filter.mp hv1).1
      have hv2U := (Finset.mem_filter.mp hv2).1
      have hpair_ne : ({v1, u} : Finset (Fin 32)) ≠ {v2, u} := by
        intro heq
        have hmem : v1 ∈ ({v2, u} : Finset (Fin 32)) := by rw [← heq]; simp
        rcases Finset.mem_insert.mp hmem with h | h
        · exact hne h
        · exact huv1 (Finset.mem_singleton.mp h).symm
      have hsub : ({ {v1, u}, {v2, u} } : Finset (Finset (Fin 32))) ⊆
          (U.powersetCard 2).filter (fun e => u ∈ e) := by
        intro e he
        rcases Finset.mem_insert.mp he with rfl | he'
        · rw [Finset.mem_filter, Finset.mem_powersetCard]
          exact ⟨⟨Finset.insert_subset hv1U (Finset.singleton_subset_iff.mpr huU), Finset.card_pair huv1.symm⟩, by simp⟩
        · rw [Finset.mem_singleton.mp he', Finset.mem_filter, Finset.mem_powersetCard]
          exact ⟨⟨Finset.insert_subset hv2U (Finset.singleton_subset_iff.mpr huU), Finset.card_pair huv2.symm⟩, by simp⟩
      have hge2 : 2 ≤ deg u := by
        calc 2 ≤ ew {v1, u} + ew {v2, u} := by omega
          _ = ∑ e ∈ ({ {v1, u}, {v2, u} } : Finset (Finset (Fin 32))), ew e := (Finset.sum_pair hpair_ne).symm
          _ ≤ deg u := Finset.sum_le_sum_of_subset hsub
      omega
    have hS1_ge : 3 * T.card ≤ S1.card := by
      have hsub : T.biUnion N3 ⊆ S1 := Finset.biUnion_subset.mpr hN3_sub_S1
      have hle := Finset.card_le_card hsub
      rw [Finset.card_biUnion hN3_disj] at hle
      rw [Finset.sum_congr rfl hN3_card, Finset.sum_const, smul_eq_mul] at hle
      omega
    -- Finally, sum_{v in U} deg v <= 3*|T| + 1*|S1| + 2*(31 - |T| - |S1|) = 62 + |T| - |S1| <= 62!
    have hdisjTS1 : Disjoint T S1 := by
      rw [Finset.disjoint_filter]; intro v _ h3 h1; omega
    have hTS1_sub : T ∪ S1 ⊆ U := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hsum_le : ∑ v ∈ U, deg v ≤ 62 := by
      rw [← Finset.sum_sdiff hTS1_sub, Finset.sum_union hdisjTS1]
      have hT_sum : ∑ v ∈ T, deg v = 3 * T.card := by
        rw [Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2),
          Finset.sum_const, smul_eq_mul]; ring
      have hS1_sum : ∑ v ∈ S1, deg v = S1.card := by
        rw [Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2),
          Finset.sum_const, smul_eq_mul, mul_one]
      have hrest_sum : ∑ v ∈ U \ (T ∪ S1), deg v ≤ 2 * (U \ (T ∪ S1)).card := by
        calc ∑ v ∈ U \ (T ∪ S1), deg v
            ≤ ∑ _v ∈ U \ (T ∪ S1), 2 := by
              refine Finset.sum_le_sum (fun v hv => ?_)
              rcases Finset.mem_sdiff.mp hv with ⟨hvU, hnot⟩
              have h3 := hdeg_le3 v hvU
              have hne3 : deg v ≠ 3 := fun h => hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvU, h⟩))
              omega
          _ = 2 * (U \ (T ∪ S1)).card := by rw [Finset.sum_const, smul_eq_mul]; ring
      have hcard_rest : (U \ (T ∪ S1)).card = 31 - (T.card + S1.card) := by
        rw [Finset.card_sdiff_of_subset hTS1_sub, Finset.card_union_of_disjoint hdisjTS1, hU31]
      have hle31 : T.card + S1.card ≤ 31 := by
        rw [← Finset.card_union_of_disjoint hdisjTS1, ← hU31]
        exact Finset.card_le_card hTS1_sub
      omega
    omega

-- Cross edges E(Z, P) <= c * |Z| if for every z in Z and 4-subset of P, sum of edges <= c
lemma cross_edges_le (Z P : Finset (Fin 32)) (ew : Finset (Fin 32) → ℕ) (c : ℕ)
    (hdisj : Disjoint Z P) (hP4 : 4 ≤ P.card) (hc : c ≤ 3)
    (h5 : ∀ z ∈ Z, ∀ Q ∈ P.powersetCard 4, ∑ u ∈ Q, ew {z, u} ≤ c) :
    ∑ z ∈ Z, ∑ u ∈ P, ew {z, u} ≤ c * Z.card := by
  rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum (fun z hz => ?_)
  by_contra hgt
  push Not at hgt
  let pos := P.filter (fun u => 1 ≤ ew {z, u})
  have hsum_pos : ∑ u ∈ pos, ew {z, u} = ∑ u ∈ P, ew {z, u} := by
    unfold pos; rw [Finset.sum_filter]; refine Finset.sum_congr rfl (fun u _ => by split_ifs <;> omega)
  have hexQ : ∃ Q ∈ P.powersetCard 4, c + 1 ≤ ∑ u ∈ Q, ew {z, u} := by
    by_cases hpos4 : pos.card ≤ 4
    · obtain ⟨Q, hQP, hposQ, hQ4⟩ := exists_superset_card pos P 4 (Finset.filter_subset _ _) hpos4 hP4
      refine ⟨Q, Finset.mem_powersetCard.mpr ⟨hQP, hQ4⟩, ?_⟩
      have hge := Finset.sum_le_sum_of_subset (f := fun u => ew {z, u}) hposQ
      omega
    · obtain ⟨Q, hQpos, hQ4⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ pos.card)
      refine ⟨Q, Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans hQpos (Finset.filter_subset _ _), hQ4⟩, ?_⟩
      calc c + 1 ≤ 4 := by omega
        _ = ∑ _u ∈ Q, 1 := by simp [hQ4]
        _ ≤ ∑ u ∈ Q, ew {z, u} := Finset.sum_le_sum (fun u hu => (Finset.mem_filter.mp (hQpos hu)).2)
  rcases hexQ with ⟨Q, hQP, hQge⟩
  have hle := h5 z hz Q hQP
  omega

lemma part2a (r : Fin 1024 → Fin 32 ≃ Fin 32) : violation r 1 2 := by
  by_contra hno
  unfold violation at hno
  push Not at hno
  have hbal : ∀ (S : Finset (Fin 32)), 1 ≤ S.card →
      ∀ a ∈ S, ∀ b ∈ S, |wins (fun i y => (r i y).val) S a - wins (fun i y => (r i y).val) S b| ≤ (2 : ℝ) :=
    fun S hS a ha b hb => hno S hS a ha b hb
  -- Helper: max allowed wins on |S| = 32 - d
  have hMmax : ∀ (a : Fin 32) (D : Finset (Fin 32)), a ∉ D → D.card ≤ 31 →
      (32 - D.card) * (c0 r a + (∑ x ∈ D, c1 r x a) + (∑ e ∈ D.powersetCard 2, edgeW r a e)) ≤
        1024 + 2 * (32 - D.card - 1) := by
    intro a D haD hD31
    let S := Finset.univ \ D
    have hScard : S.card = 32 - D.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ, Fintype.card_fin]
    have haS : a ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, haD⟩
    have hle := wCount_le_of_gap r S 2 ⟨a, haS⟩ (by
      intro x hx y hy; exact_mod_cast hbal S (by omega) x hx y hy) a haS
    rw [hScard] at hle
    have hgain := gain_le_wCount r a D haD
    nlinarith
  -- Prove 8 * (12 * c0 r a + 5 * Wsum r a + Esum r a) < 4608 for EVERY a : Fin 32!
  have hper_a : ∀ a : Fin 32, 8 * (12 * c0 r a + 5 * Wsum r a + Esum r a) < 4608 := by
    intro a
    -- Step 1: c0 r a in {31, 32, 33}
    have hc0_le : c0 r a ≤ 33 := by
      have h := wCount_le_of_gap r Finset.univ 2 ⟨a, Finset.mem_univ a⟩
        (fun x hx y hy => by exact_mod_cast hbal Finset.univ (by simp) x hx y hy) a (Finset.mem_univ a)
      rw [wCount_univ_eq_c0, Finset.card_univ, Fintype.card_fin] at h; omega
    have hc0_ge : 31 ≤ c0 r a := by
      have h := wCount_ge_of_gap r Finset.univ 2 ⟨a, Finset.mem_univ a⟩
        (fun x hx y hy => by exact_mod_cast hbal Finset.univ (by simp) x hx y hy) a (Finset.mem_univ a)
      rw [wCount_univ_eq_c0, Finset.card_univ, Fintype.card_fin] at h; omega
    -- Step 2: from |S| = 31, c0 r a + c1 r x a in {32, 33, 34}
    have hc1_range : ∀ x ∈ Finset.univ.erase a, 32 ≤ c0 r a + c1 r x a ∧ c0 r a + c1 r x a ≤ 34 := by
      intro x hx
      have hxa : x ≠ a := Finset.ne_of_mem_erase hx
      let S := Finset.univ.erase x
      have hScard : S.card = 31 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
      have haS : a ∈ S := Finset.mem_erase.mpr ⟨hxa.symm, Finset.mem_univ a⟩
      have hle := wCount_le_of_gap r S 2 ⟨a, haS⟩
        (fun u hu v hv => by exact_mod_cast hbal S (by omega) u hu v hv) a haS
      have hge := wCount_ge_of_gap r S 2 ⟨a, haS⟩
        (fun u hu v hv => by exact_mod_cast hbal S (by omega) u hu v hv) a haS
      rw [hScard, wCount_erase_one r x a hxa] at hle hge
      omega
    -- Step 3: d = 5 bound (c0 + w(D) + e(D) <= 39)
    have hd5 : ∀ D ∈ (Finset.univ.erase a).powersetCard 5,
        c0 r a + (∑ x ∈ D, c1 r x a) + (∑ e ∈ D.powersetCard 2, edgeW r a e) ≤ 39 := by
      intro D hD
      rcases Finset.mem_powersetCard.mp hD with ⟨hDU, hD5⟩
      have haD : a ∉ D := fun h => (Finset.notMem_erase a Finset.univ) (hDU h)
      have h := hMmax a D haD (by omega)
      rw [hD5] at h; omega
    -- Step 4: d = 16 bound (16 * W + 8 * E <= 31 * (65 - c0))
    have hd16 : 16 * Wsum r a + 8 * Esum r a ≤ 31 * (65 - c0 r a) := by
      refine avg_d16_bound r a (65 - c0 r a) (fun D hD => ?_)
      rcases Finset.mem_powersetCard.mp hD with ⟨hDU, hD16⟩
      have haD : a ∉ D := fun h => (Finset.notMem_erase a Finset.univ) (hDU h)
      have h := hMmax a D haD (by omega)
      rw [hD16] at h; omega
    let U := Finset.univ.erase a
    have hUcard : U.card = 31 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
    have hW_U : Wsum r a = ∑ x ∈ U, c1 r x a := Wsum_eq_sum_c1 r a
    have hE_U : Esum r a = ∑ e ∈ U.powersetCard 2, edgeW r a e := Esum_eq_sum_edgeW r a
    -- Split by c0 r a in {31, 32, 33}
    interval_cases hc0 : c0 r a
    · -- Case c0 = 31: c1(x) >= 1 for all x in U, W <= 34, E <= 31
      have hc1_ge1 : ∀ x ∈ U, 1 ≤ c1 r x a := fun x hx => by have := hc1_range x hx; omega
      have hW_le34 : Wsum r a ≤ 34 := by
        rw [hW_U]
        by_contra hgt
        push Not at hgt
        let pos := U.filter (fun x => 2 ≤ c1 r x a)
        have hsum_excess : 4 ≤ ∑ x ∈ pos, (c1 r x a - 1) := by
          have h1 : ∑ x ∈ U, (c1 r x a - 1) = (∑ x ∈ U, c1 r x a) - 31 := by
            have hadd : ∑ x ∈ U, (c1 r x a - 1) + 31 = ∑ x ∈ U, c1 r x a := by
              have h31 : 31 = ∑ _x ∈ U, 1 := by simp [hUcard]
              nth_rewrite 1 [h31]
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl (fun x hx => by have := hc1_ge1 x hx; omega)
            omega
          have h2 : ∑ x ∈ pos, (c1 r x a - 1) = ∑ x ∈ U, (c1 r x a - 1) := by
            unfold pos; rw [Finset.sum_filter]
            refine Finset.sum_congr rfl (fun x hx => by have := hc1_ge1 x hx; split_ifs <;> omega)
          omega
        have hexD : ∃ D ∈ U.powersetCard 5, 9 ≤ ∑ x ∈ D, c1 r x a := by
          by_cases hpos5 : pos.card ≤ 5
          · obtain ⟨D, hDU, hposD, hD5⟩ := exists_superset_card pos U 5 (Finset.filter_subset _ _) hpos5 (by omega)
            refine ⟨D, Finset.mem_powersetCard.mpr ⟨hDU, hD5⟩, ?_⟩
            have hge : ∑ x ∈ D, (c1 r x a - 1) ≥ 4 :=
              le_trans hsum_excess (Finset.sum_le_sum_of_subset hposD)
            have hadd : ∑ x ∈ D, (c1 r x a - 1) + 5 = ∑ x ∈ D, c1 r x a := by
              have h5' : 5 = ∑ _x ∈ D, 1 := by simp [hD5]
              nth_rewrite 1 [h5']
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl (fun x hx => by have := hc1_ge1 x (hDU hx); omega)
            omega
          · obtain ⟨D, hDpos, hD5⟩ := Finset.exists_subset_card_eq (by omega : 5 ≤ pos.card)
            refine ⟨D, Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans hDpos (Finset.filter_subset _ _), hD5⟩, ?_⟩
            calc 9 ≤ 10 := by omega
              _ = ∑ _x ∈ D, 2 := by simp [hD5]
              _ ≤ ∑ x ∈ D, c1 r x a := Finset.sum_le_sum (fun x hx => (Finset.mem_filter.mp (hDpos hx)).2)
        rcases hexD with ⟨D, hDU, hD9⟩
        have := hd5 D hDU
        omega
      have hE_le31 : Esum r a ≤ 31 := by
        rw [hE_U]
        refine edges_le_31_of_five U (edgeW r a) hUcard (fun D hD => ?_)
        have h1 := hd5 D hD
        have h2 : 5 ≤ ∑ x ∈ D, c1 r x a := by
          rcases Finset.mem_powersetCard.mp hD with ⟨hDU, hD5⟩
          calc 5 = ∑ _x ∈ D, 1 := by simp [hD5]
            _ ≤ ∑ x ∈ D, c1 r x a := Finset.sum_le_sum (fun x hx => hc1_ge1 x (hDU hx))
        omega
      omega
    · -- Case c0 = 32: if W <= 17, d=16 kills it; if W >= 18, split U into Z (c1=0) and P (c1>=1)
      by_cases hW17 : Wsum r a ≤ 17
      · omega
      · push Not at hW17
        let Z := U.filter (fun x => c1 r x a = 0)
        let P := U.filter (fun x => 1 ≤ c1 r x a)
        have hdisj : Disjoint Z P := by rw [Finset.disjoint_filter]; intro x _ h0 h1; omega
        have hunion : Z ∪ P = U := by
          ext x; simp only [Z, P, Finset.mem_union, Finset.mem_filter]; constructor
          · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
          · intro hx; by_cases h0 : c1 r x a = 0
            · left; exact ⟨hx, h0⟩
            · right; exact ⟨hx, by omega⟩
        have hZP_card : Z.card + P.card = 31 := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion, hUcard]
        have hc1_le2 : ∀ x ∈ U, c1 r x a ≤ 2 := fun x hx => by have := hc1_range x hx; omega
        -- Bound W <= P.card + 2 (when P.card >= 5)
        have hP_ge9 : 9 ≤ P.card := by
          have hW_le : Wsum r a ≤ 2 * P.card := by
            rw [hW_U, ← hunion, Finset.sum_union hdisj]
            have hZ0 : ∑ x ∈ Z, c1 r x a = 0 := Finset.sum_eq_zero (fun x hx => (Finset.mem_filter.mp hx).2)
            rw [hZ0, zero_add]
            calc ∑ x ∈ P, c1 r x a ≤ ∑ _x ∈ P, 2 := Finset.sum_le_sum (fun x hx => hc1_le2 x (Finset.filter_subset _ _ hx))
              _ = 2 * P.card := by rw [Finset.sum_const, smul_eq_mul]; ring
          omega
        have hW_le_P2 : Wsum r a ≤ P.card + 2 := by
          rw [hW_U, ← hunion, Finset.sum_union hdisj]
          have hZ0 : ∑ x ∈ Z, c1 r x a = 0 := Finset.sum_eq_zero (fun x hx => (Finset.mem_filter.mp hx).2)
          rw [hZ0, zero_add]
          let P2 := P.filter (fun x => c1 r x a = 2)
          have hP2_le2 : P2.card ≤ 2 := by
            by_contra hgt2
            obtain ⟨Q, hQP2, hQ3⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ P2.card)
            obtain ⟨D, hDP, hQD, hD5⟩ := exists_superset_card Q P 5
              (Finset.Subset.trans hQP2 (Finset.filter_subset _ _)) (by omega) (by omega)
            have hD_sum : 8 ≤ ∑ x ∈ D, c1 r x a := by
              rw [← Finset.sum_sdiff hQD]
              have hQ_sum : ∑ x ∈ Q, c1 r x a = 6 := by
                rw [Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp (hQP2 hx)).2),
                  Finset.sum_const, smul_eq_mul, hQ3]
              have hrest_sum : 2 ≤ ∑ x ∈ D \ Q, c1 r x a := by
                calc 2 = (D \ Q).card := by rw [Finset.card_sdiff_of_subset hQD, hD5, hQ3]
                  _ = ∑ _x ∈ D \ Q, 1 := by simp
                  _ ≤ ∑ x ∈ D \ Q, c1 r x a := Finset.sum_le_sum (fun x hx =>
                      (Finset.mem_filter.mp (hDP (Finset.mem_sdiff.mp hx).1)).2)
              omega
            have hle := hd5 D (Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans hDP (Finset.filter_subset _ _), hD5⟩)
            omega
          have hsplit : ∑ x ∈ P, c1 r x a = P.card + P2.card := by
            rw [← Finset.sum_sdiff (Finset.filter_subset (fun x => c1 r x a = 2) P)]
            have h1 : ∑ x ∈ P2, c1 r x a = 2 * P2.card := by
              rw [Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2),
                Finset.sum_const, smul_eq_mul]; ring
            have h2 : ∑ x ∈ P \ P2, c1 r x a = (P \ P2).card := by
              have hc : ∀ x ∈ P \ P2, c1 r x a = 1 := by
                intro x hx
                rcases Finset.mem_sdiff.mp hx with ⟨hxP, hxn⟩
                have hge1 := (Finset.mem_filter.mp hxP).2
                have hle2 := hc1_le2 x (Finset.filter_subset _ _ hxP)
                have hne2 : c1 r x a ≠ 2 := fun h => hxn (Finset.mem_filter.mpr ⟨hxP, h⟩)
                omega
              rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, mul_one]
            have hcs : (P \ P2).card = P.card - P2.card :=
              Finset.card_sdiff_of_subset (Finset.filter_subset (fun x => c1 r x a = 2) P)
            have hleP : P2.card ≤ P.card := Finset.card_le_card (Finset.filter_subset _ _)
            change ∑ x ∈ P \ P2, c1 r x a + ∑ x ∈ P2, c1 r x a = P.card + P2.card
            rw [h1, h2, hcs]
            omega
          omega
        -- So P.card >= 16 and Z.card <= 15!
        have hP16 : 16 ≤ P.card := by omega
        have hZ15 : Z.card ≤ 15 := by omega
        -- Split Esum = E(Z, Z) + E(Z, P) + E(P, P)
        have hE_split : Esum r a =
            (∑ e ∈ Z.powersetCard 2, edgeW r a e) +
            (∑ z ∈ Z, ∑ u ∈ P, edgeW r a {z, u}) +
            (∑ e ∈ P.powersetCard 2, edgeW r a e) := by
          rw [hE_U]
          let EZZ := Z.powersetCard 2
          let EPP := P.powersetCard 2
          let EZP := (Z ×ˢ P).image (fun p => ({p.1, p.2} : Finset (Fin 32)))
          have hd1 : Disjoint EZZ EPP := by
            rw [Finset.disjoint_left]; intro e he1 he2
            rcases Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp he1).2]; decide) with ⟨x, hxe⟩
            exact Finset.disjoint_left.mp hdisj ((Finset.mem_powersetCard.mp he1).1 hxe)
              ((Finset.mem_powersetCard.mp he2).1 hxe)
          have hd2 : Disjoint (EZZ ∪ EPP) EZP := by
            rw [Finset.disjoint_left]; intro e he1 he2
            rcases Finset.mem_image.mp he2 with ⟨⟨z, u⟩, hzu, rfl⟩
            rcases Finset.mem_product.mp hzu with ⟨hz, hu⟩
            rcases Finset.mem_union.mp he1 with hZ | hP
            · exact Finset.disjoint_left.mp hdisj ((Finset.mem_powersetCard.mp hZ).1 (by simp)) hu
            · exact Finset.disjoint_left.mp hdisj hz ((Finset.mem_powersetCard.mp hP).1 (by simp))
          have hall : U.powersetCard 2 = (EZZ ∪ EPP) ∪ EZP := by
            ext e; simp only [EZZ, EPP, EZP, Finset.mem_union, Finset.mem_powersetCard, Finset.mem_image,
              Finset.mem_product]
            constructor
            · rintro ⟨heU, he2⟩
              rcases Finset.card_eq_two.mp he2 with ⟨x, y, hxy, rfl⟩
              have hxU : x ∈ Z ∪ P := by rw [hunion]; exact heU (by simp)
              have hyU : y ∈ Z ∪ P := by rw [hunion]; exact heU (by simp)
              rcases Finset.mem_union.mp hxU with hxZ | hxP <;>
              rcases Finset.mem_union.mp hyU with hyZ | hyP
              · left; left; exact ⟨Finset.insert_subset hxZ (Finset.singleton_subset_iff.mpr hyZ), Finset.card_pair hxy⟩
              · right; exact ⟨(x, y), ⟨hxZ, hyP⟩, rfl⟩
              · right; exact ⟨(y, x), ⟨hyZ, hxP⟩, Finset.pair_comm y x⟩
              · left; right; exact ⟨Finset.insert_subset hxP (Finset.singleton_subset_iff.mpr hyP), Finset.card_pair hxy⟩
            · rintro ((⟨hsub, h2⟩ | ⟨hsub, h2⟩) | ⟨⟨z, u⟩, ⟨hz, hu⟩, rfl⟩)
              · exact ⟨Finset.Subset.trans hsub (Finset.filter_subset _ _), h2⟩
              · exact ⟨Finset.Subset.trans hsub (Finset.filter_subset _ _), h2⟩
              · have hne : z ≠ u := fun h => by subst h; exact Finset.disjoint_left.mp hdisj hz hu
                exact ⟨Finset.insert_subset (Finset.filter_subset _ _ hz)
                  (Finset.singleton_subset_iff.mpr (Finset.filter_subset _ _ hu)), Finset.card_pair hne⟩
          have hEZP_sum : ∑ e ∈ EZP, edgeW r a e = ∑ z ∈ Z, ∑ u ∈ P, edgeW r a {z, u} := by
            rw [← Finset.sum_product']
            unfold EZP
            rw [Finset.sum_image]
            rintro ⟨z1, u1⟩ h1 ⟨z2, u2⟩ h2 heq
            rcases Finset.mem_product.mp h1 with ⟨hz1, hu1⟩
            rcases Finset.mem_product.mp h2 with ⟨hz2, hu2⟩
            dsimp only at heq hz1 hu1 hz2 hu2
            have hz1_in : z1 ∈ ({z2, u2} : Finset (Fin 32)) := by rw [← heq]; simp
            have hz_eq : z1 = z2 := by
              rcases Finset.mem_insert.mp hz1_in with h | h
              · exact h
              · exfalso; exact Finset.disjoint_left.mp hdisj hz1 (by rw [Finset.mem_singleton.mp h]; exact hu2)
            have hu1_in : u1 ∈ ({z2, u2} : Finset (Fin 32)) := by rw [← heq]; simp
            have hu_eq : u1 = u2 := by
              rcases Finset.mem_insert.mp hu1_in with h | h
              · exfalso; exact Finset.disjoint_left.mp hdisj (by rw [h]; exact hz2) hu1
              · exact Finset.mem_singleton.mp h
            exact Prod.ext hz_eq hu_eq
          rw [hall, Finset.sum_union hd2, Finset.sum_union hd1, hEZP_sum]
          ring
        -- Bound each of the 3 pieces!
        have hEPP : ∑ e ∈ P.powersetCard 2, edgeW r a e ≤ P.card / 2 := by
          refine edges_le_half_of_five P (edgeW r a) (by omega) (fun D hD => ?_)
          rcases Finset.mem_powersetCard.mp hD with ⟨hDP, hD5⟩
          have h1 := hd5 D (Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans hDP (Finset.filter_subset _ _), hD5⟩)
          have h2 : 5 ≤ ∑ x ∈ D, c1 r x a := by
            calc 5 = ∑ _x ∈ D, 1 := by simp [hD5]
              _ ≤ ∑ x ∈ D, c1 r x a := Finset.sum_le_sum (fun x hx => (Finset.mem_filter.mp (hDP hx)).2)
          omega
        have hEZP : ∑ z ∈ Z, ∑ u ∈ P, edgeW r a {z, u} ≤ 3 * Z.card := by
          refine cross_edges_le Z P (edgeW r a) 3 hdisj (by omega) (by omega) (fun z hz Q hQ => ?_)
          rcases Finset.mem_powersetCard.mp hQ with ⟨hQP, hQ4⟩
          have hzQ : z ∉ Q := fun h => Finset.disjoint_left.mp hdisj hz (hQP h)
          let D := insert z Q
          have hD5 : D.card = 5 := by rw [Finset.card_insert_of_notMem hzQ, hQ4]
          have hDU : D ⊆ U := Finset.insert_subset (Finset.filter_subset _ _ hz)
            (Finset.Subset.trans hQP (Finset.filter_subset _ _))
          have h1 := hd5 D (Finset.mem_powersetCard.mpr ⟨hDU, hD5⟩)
          have h2 : 4 ≤ ∑ x ∈ D, c1 r x a := by
            calc 4 = ∑ _u ∈ Q, 1 := by simp [hQ4]
              _ ≤ ∑ u ∈ Q, c1 r u a := Finset.sum_le_sum (fun u hu => (Finset.mem_filter.mp (hQP hu)).2)
              _ ≤ ∑ x ∈ D, c1 r x a := Finset.sum_le_sum_of_subset (Finset.subset_insert z Q)
          have h3 : ∑ u ∈ Q, edgeW r a {z, u} ≤ ∑ e ∈ D.powersetCard 2, edgeW r a e := by
            have hinj : Set.InjOn (fun u => ({z, u} : Finset (Fin 32))) Q := by
              intro u1 hu1 u2 hu2 heq
              dsimp only at heq
              have hne1 : u1 ≠ z := fun h => hzQ (h ▸ hu1)
              have hmem : u1 ∈ ({z, u2} : Finset (Fin 32)) := by rw [← heq]; simp
              simpa [hne1] using hmem
            rw [← Finset.sum_image hinj]
            refine Finset.sum_le_sum_of_subset (fun e he => ?_)
            rcases Finset.mem_image.mp he with ⟨u, huQ, rfl⟩
            have hne : z ≠ u := fun h => hzQ (h ▸ huQ)
            exact Finset.mem_powersetCard.mpr ⟨Finset.insert_subset (Finset.mem_insert_self z Q)
              (Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem huQ)), Finset.card_pair hne⟩
          omega
        have hEZZ : (32 - Z.card) * (32 + ∑ e ∈ Z.powersetCard 2, edgeW r a e) ≤ 1024 + 2 * (31 - Z.card) := by
          have haZ : a ∉ Z := fun h => (Finset.notMem_erase a Finset.univ) (Finset.filter_subset _ _ h)
          have h := hMmax a Z haZ (by omega)
          have hZ0 : ∑ x ∈ Z, c1 r x a = 0 := Finset.sum_eq_zero (fun x hx => (Finset.mem_filter.mp hx).2)
          rw [hc0, hZ0, add_zero] at h
          have : 32 - Z.card - 1 = 31 - Z.card := by omega
          rw [this] at h
          exact h
        -- Now interval_cases on Z.card <= 15!
        interval_cases hZk : Z.card <;> omega
    · -- Case c0 = 33: if W <= 16, d=16 kills it; if W >= 17, split U into Z (c1=0) and P (c1=1)
      by_cases hW16 : Wsum r a ≤ 16
      · omega
      · push Not at hW16
        let Z := U.filter (fun x => c1 r x a = 0)
        let P := U.filter (fun x => c1 r x a = 1)
        have hc1_le1 : ∀ x ∈ U, c1 r x a ≤ 1 := fun x hx => by have := hc1_range x hx; omega
        have hdisj : Disjoint Z P := by rw [Finset.disjoint_filter]; intro x _ h0 h1; omega
        have hunion : Z ∪ P = U := by
          ext x; simp only [Z, P, Finset.mem_union, Finset.mem_filter]; constructor
          · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
          · intro hx; have hle1 := hc1_le1 x hx
            by_cases h0 : c1 r x a = 0
            · left; exact ⟨hx, h0⟩
            · right; exact ⟨hx, by omega⟩
        have hZP_card : Z.card + P.card = 31 := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion, hUcard]
        have hW_eq_P : Wsum r a = P.card := by
          rw [hW_U, ← hunion, Finset.sum_union hdisj]
          have hZ0 : ∑ x ∈ Z, c1 r x a = 0 := Finset.sum_eq_zero (fun x hx => (Finset.mem_filter.mp hx).2)
          have hP1 : ∑ x ∈ P, c1 r x a = P.card := by
            rw [Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2),
              Finset.sum_const, smul_eq_mul, mul_one]
          omega
        have hP17 : 17 ≤ P.card := by omega
        have hZ14 : Z.card ≤ 14 := by omega
        have hE_split : Esum r a =
            (∑ e ∈ Z.powersetCard 2, edgeW r a e) +
            (∑ z ∈ Z, ∑ u ∈ P, edgeW r a {z, u}) +
            (∑ e ∈ P.powersetCard 2, edgeW r a e) := by
          rw [hE_U]
          let EZZ := Z.powersetCard 2
          let EPP := P.powersetCard 2
          let EZP := (Z ×ˢ P).image (fun p => ({p.1, p.2} : Finset (Fin 32)))
          have hd1 : Disjoint EZZ EPP := by
            rw [Finset.disjoint_left]; intro e he1 he2
            rcases Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp he1).2]; decide) with ⟨x, hxe⟩
            exact Finset.disjoint_left.mp hdisj ((Finset.mem_powersetCard.mp he1).1 hxe)
              ((Finset.mem_powersetCard.mp he2).1 hxe)
          have hd2 : Disjoint (EZZ ∪ EPP) EZP := by
            rw [Finset.disjoint_left]; intro e he1 he2
            rcases Finset.mem_image.mp he2 with ⟨⟨z, u⟩, hzu, rfl⟩
            rcases Finset.mem_product.mp hzu with ⟨hz, hu⟩
            rcases Finset.mem_union.mp he1 with hZ | hP
            · exact Finset.disjoint_left.mp hdisj ((Finset.mem_powersetCard.mp hZ).1 (by simp)) hu
            · exact Finset.disjoint_left.mp hdisj hz ((Finset.mem_powersetCard.mp hP).1 (by simp))
          have hall : U.powersetCard 2 = (EZZ ∪ EPP) ∪ EZP := by
            ext e; simp only [EZZ, EPP, EZP, Finset.mem_union, Finset.mem_powersetCard, Finset.mem_image,
              Finset.mem_product]
            constructor
            · rintro ⟨heU, he2⟩
              rcases Finset.card_eq_two.mp he2 with ⟨x, y, hxy, rfl⟩
              have hxU : x ∈ Z ∪ P := by rw [hunion]; exact heU (by simp)
              have hyU : y ∈ Z ∪ P := by rw [hunion]; exact heU (by simp)
              rcases Finset.mem_union.mp hxU with hxZ | hxP <;>
              rcases Finset.mem_union.mp hyU with hyZ | hyP
              · left; left; exact ⟨Finset.insert_subset hxZ (Finset.singleton_subset_iff.mpr hyZ), Finset.card_pair hxy⟩
              · right; exact ⟨(x, y), ⟨hxZ, hyP⟩, rfl⟩
              · right; exact ⟨(y, x), ⟨hyZ, hxP⟩, Finset.pair_comm y x⟩
              · left; right; exact ⟨Finset.insert_subset hxP (Finset.singleton_subset_iff.mpr hyP), Finset.card_pair hxy⟩
            · rintro ((⟨hsub, h2⟩ | ⟨hsub, h2⟩) | ⟨⟨z, u⟩, ⟨hz, hu⟩, rfl⟩)
              · exact ⟨Finset.Subset.trans hsub (Finset.filter_subset _ _), h2⟩
              · exact ⟨Finset.Subset.trans hsub (Finset.filter_subset _ _), h2⟩
              · have hne : z ≠ u := fun h => by subst h; exact Finset.disjoint_left.mp hdisj hz hu
                exact ⟨Finset.insert_subset (Finset.filter_subset _ _ hz)
                  (Finset.singleton_subset_iff.mpr (Finset.filter_subset _ _ hu)), Finset.card_pair hne⟩
          have hEZP_sum : ∑ e ∈ EZP, edgeW r a e = ∑ z ∈ Z, ∑ u ∈ P, edgeW r a {z, u} := by
            rw [← Finset.sum_product']
            unfold EZP
            rw [Finset.sum_image]
            rintro ⟨z1, u1⟩ h1 ⟨z2, u2⟩ h2 heq
            rcases Finset.mem_product.mp h1 with ⟨hz1, hu1⟩
            rcases Finset.mem_product.mp h2 with ⟨hz2, hu2⟩
            dsimp only at heq hz1 hu1 hz2 hu2
            have hz1_in : z1 ∈ ({z2, u2} : Finset (Fin 32)) := by rw [← heq]; simp
            have hz_eq : z1 = z2 := by
              rcases Finset.mem_insert.mp hz1_in with h | h
              · exact h
              · exfalso; exact Finset.disjoint_left.mp hdisj hz1 (by rw [Finset.mem_singleton.mp h]; exact hu2)
            have hu1_in : u1 ∈ ({z2, u2} : Finset (Fin 32)) := by rw [← heq]; simp
            have hu_eq : u1 = u2 := by
              rcases Finset.mem_insert.mp hu1_in with h | h
              · exfalso; exact Finset.disjoint_left.mp hdisj (by rw [h]; exact hz2) hu1
              · exact Finset.mem_singleton.mp h
            exact Prod.ext hz_eq hu_eq
          rw [hall, Finset.sum_union hd2, Finset.sum_union hd1, hEZP_sum]
          ring
        have hEPP : ∑ e ∈ P.powersetCard 2, edgeW r a e ≤ 1 := by
          refine edges_le_one_of_five P (edgeW r a) (by omega) (fun D hD => ?_)
          rcases Finset.mem_powersetCard.mp hD with ⟨hDP, hD5⟩
          have h1 := hd5 D (Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans hDP (Finset.filter_subset _ _), hD5⟩)
          have h2 : ∑ x ∈ D, c1 r x a = 5 := by
            rw [Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp (hDP hx)).2),
              Finset.sum_const, smul_eq_mul, mul_one, hD5]
          omega
        have hEZP : ∑ z ∈ Z, ∑ u ∈ P, edgeW r a {z, u} ≤ 2 * Z.card := by
          refine cross_edges_le Z P (edgeW r a) 2 hdisj (by omega) (by omega) (fun z hz Q hQ => ?_)
          rcases Finset.mem_powersetCard.mp hQ with ⟨hQP, hQ4⟩
          have hzQ : z ∉ Q := fun h => Finset.disjoint_left.mp hdisj hz (hQP h)
          let D := insert z Q
          have hD5 : D.card = 5 := by rw [Finset.card_insert_of_notMem hzQ, hQ4]
          have hDU : D ⊆ U := Finset.insert_subset (Finset.filter_subset _ _ hz)
            (Finset.Subset.trans hQP (Finset.filter_subset _ _))
          have h1 := hd5 D (Finset.mem_powersetCard.mpr ⟨hDU, hD5⟩)
          have h2 : 4 ≤ ∑ x ∈ D, c1 r x a := by
            calc 4 = ∑ _u ∈ Q, 1 := by simp [hQ4]
              _ = ∑ u ∈ Q, c1 r u a := Finset.sum_congr rfl (fun u hu => (Finset.mem_filter.mp (hQP hu)).2.symm)
              _ ≤ ∑ x ∈ D, c1 r x a := Finset.sum_le_sum_of_subset (Finset.subset_insert z Q)
          have h3 : ∑ u ∈ Q, edgeW r a {z, u} ≤ ∑ e ∈ D.powersetCard 2, edgeW r a e := by
            have hinj : Set.InjOn (fun u => ({z, u} : Finset (Fin 32))) Q := by
              intro u1 hu1 u2 hu2 heq
              dsimp only at heq
              have hne1 : u1 ≠ z := fun h => hzQ (h ▸ hu1)
              have hmem : u1 ∈ ({z, u2} : Finset (Fin 32)) := by rw [← heq]; simp
              simpa [hne1] using hmem
            rw [← Finset.sum_image hinj]
            refine Finset.sum_le_sum_of_subset (fun e he => ?_)
            rcases Finset.mem_image.mp he with ⟨u, huQ, rfl⟩
            have hne : z ≠ u := fun h => hzQ (h ▸ huQ)
            exact Finset.mem_powersetCard.mpr ⟨Finset.insert_subset (Finset.mem_insert_self z Q)
              (Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem huQ)), Finset.card_pair hne⟩
          omega
        have hEZZ : (32 - Z.card) * (33 + ∑ e ∈ Z.powersetCard 2, edgeW r a e) ≤ 1024 + 2 * (31 - Z.card) := by
          have haZ : a ∉ Z := fun h => (Finset.notMem_erase a Finset.univ) (Finset.filter_subset _ _ h)
          have h := hMmax a Z haZ (by omega)
          have hZ0 : ∑ x ∈ Z, c1 r x a = 0 := Finset.sum_eq_zero (fun x hx => (Finset.mem_filter.mp hx).2)
          rw [hc0, hZ0, add_zero] at h
          have : 32 - Z.card - 1 = 31 - Z.card := by omega
          rw [this] at h
          exact h
        interval_cases hZk : Z.card <;> omega
  -- Sum hper_a over all 32 buckets a : Fin 32 to get contradiction!
  have hsum_lt : ∑ a : Fin 32, 8 * (12 * c0 r a + 5 * Wsum r a + Esum r a) <
      ∑ _a : Fin 32, 4608 :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun a _ => hper_a a)
  have hsum_eq : ∑ a : Fin 32, 8 * (12 * c0 r a + 5 * Wsum r a + Esum r a) = 32 * 4608 := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, sum_c0_eq, sum_Wsum_eq, sum_Esum_eq]
    norm_num
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_lt
  omega

end OMA.P_mo_110769

theorem OMA.solution : type_of% @OMA.S_mo_110769.main := by
  refine ⟨OMA.P_mo_110769.part1, fun r => ⟨OMA.P_mo_110769.part2a r, OMA.P_mo_110769.part2b r⟩,
    OMA.P_mo_110769.part3, OMA.P_mo_110769.part4, OMA.P_mo_110769.part5⟩
