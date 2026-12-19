import OMAStatements.S_mo_488583

/-!
# Isolated cliques in symmetrized k-NN graphs on Uniform[0, 1]^n (MO 488583)

Proves `OMA.S_mo_488583.main`:
1. Equivalence between `HasCliqueComponent x k` and the one-sided characterization
   (`∀ i ∈ S, chooses x k i j ↔ j ∈ S ∧ i ≠ j` and `∀ j ∉ S, ∀ i ∈ S, ¬ chooses x k j i`),
   proved via strict total order rank counting on `Finset.univ.erase i`.
2. Lower bound `1 - (1 - blockProbability k) ^ (n / (3 * (k + 1))) ≤ probability n k` for `0 < k`,
   using permutation symmetry over `Equiv.Perm (Fin n)` on the open order-statistics simplex,
   the scale-invariance identity relating `(Exp(1))^(n+1)` to Lebesgue measure on the simplex,
   and disjointness of `m = n / (3 * (k + 1))` blocks of `3 * (k + 1)` consecutive order statistics.
3. Convergence `Tendsto (fun n => probability n k) atTop (𝓝 1)` for `0 < k`,
   via probability upper bound `probability n k ≤ 1` and squeeze from the lower bound.
-/

namespace OMA.P_mo_488583

open Filter MeasureTheory
open scoped Topology Pointwise

private lemma hasCliqueComponent_iff {M : Type*} [Dist M] {n k : ℕ} (x : Fin n → M) :
    OMA.S_mo_488583.HasCliqueComponent x k ↔
      ∃ S : Finset (Fin n), S.card = k + 1 ∧
        (∀ i ∈ S, ∀ j, OMA.S_mo_488583.chooses x k i j ↔ j ∈ S ∧ i ≠ j) ∧
        ∀ j ∉ S, ∀ i ∈ S, ¬ OMA.S_mo_488583.chooses x k j i := by
  classical
  constructor
  · rintro ⟨S, hScard, _, hno⟩
    refine ⟨S, hScard, ?_, ?_⟩
    · intro i hiS
      let r : Fin n → Fin n → Prop := fun a b =>
        dist (x i) (x a) < dist (x i) (x b) ∨
          (dist (x i) (x a) = dist (x i) (x b) ∧ a < b)
      have hr_irrefl : ∀ a, ¬ r a a := fun a ha => by
        rcases ha with hlt | ⟨_, hlt⟩ <;> exact lt_irrefl _ hlt
      have hr_trans : ∀ a b c, r a b → r b c → r a c := by
        rintro a b c (hab | ⟨hab1, hab2⟩) (hbc | ⟨hbc1, hbc2⟩)
        · exact Or.inl (lt_trans hab hbc)
        · exact Or.inl (hbc1 ▸ hab)
        · exact Or.inl (hab1 ▸ hbc)
        · exact Or.inr ⟨hab1.trans hbc1, lt_trans hab2 hbc2⟩
      have hr_tri : ∀ a b, a ≠ b → r a b ∨ r b a := by
        intro a b hab
        rcases lt_trichotomy (dist (x i) (x a)) (dist (x i) (x b)) with hlt | heq | hgt
        · exact Or.inl (Or.inl hlt)
        · rcases lt_trichotomy a b with ha | ha | ha
          · exact Or.inl (Or.inr ⟨heq, ha⟩)
          · exact absurd ha hab
          · exact Or.inr (Or.inr ⟨heq.symm, ha⟩)
        · exact Or.inr (Or.inl hgt)
      let T : Finset (Fin n) := Finset.univ.erase i
      let rank : Fin n → ℕ := fun a => (T.filter (fun l => r l a)).card
      have hchooses_eq : ∀ j, OMA.S_mo_488583.chooses x k i j ↔ j ∈ T ∧ rank j < k := by
        intro j
        simp only [OMA.S_mo_488583.chooses, T, Finset.mem_erase, Finset.mem_univ, and_true,
          rank, r, ne_comm]
        constructor
        · rintro ⟨hij, hcard⟩
          refine ⟨hij, ?_⟩
          convert hcard using 2
          ext l
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
          tauto
        · rintro ⟨hji, hcard⟩
          refine ⟨hji, ?_⟩
          convert hcard using 2
          ext l
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
          tauto
      have hsub_S : T.filter (fun j => rank j < k) ⊆ S.erase i := by
        intro j hj
        simp only [Finset.mem_filter] at hj
        have hch : OMA.S_mo_488583.chooses x k i j := (hchooses_eq j).mpr hj
        have hjS : j ∈ S := by
          by_contra hjnot
          exact hno i hiS j hjnot (Or.inl hch)
        exact Finset.mem_erase.mpr ⟨hch.1.symm, hjS⟩
      have hrank_lt : ∀ a ∈ T, rank a < T.card := by
        intro a ha
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.filter_subset _ _, ?_⟩
        intro hEq
        have ha_in : a ∈ T.filter (fun l => r l a) := by rw [hEq]; exact ha
        simp only [Finset.mem_filter] at ha_in
        exact hr_irrefl a ha_in.2
      have hrank_inj : Set.InjOn rank T := by
        intro a ha b hb hEq
        by_contra hab
        rcases hr_tri a b hab with hrab | hrba
        · have hsub : T.filter (fun l => r l a) ⊂ T.filter (fun l => r l b) := by
            rw [Finset.ssubset_iff_of_subset (fun l hl => by
              simp only [Finset.mem_filter] at hl ⊢
              exact ⟨hl.1, hr_trans l a b hl.2 hrab⟩)]
            refine ⟨a, Finset.mem_filter.mpr ⟨ha, hrab⟩, ?_⟩
            simp only [Finset.mem_filter, not_and]
            intro _; exact hr_irrefl a
          exact absurd hEq (Nat.ne_of_lt (Finset.card_lt_card hsub))
        · have hsub : T.filter (fun l => r l b) ⊂ T.filter (fun l => r l a) := by
            rw [Finset.ssubset_iff_of_subset (fun l hl => by
              simp only [Finset.mem_filter] at hl ⊢
              exact ⟨hl.1, hr_trans l b a hl.2 hrba⟩)]
            refine ⟨b, Finset.mem_filter.mpr ⟨hb, hrba⟩, ?_⟩
            simp only [Finset.mem_filter, not_and]
            intro _; exact hr_irrefl b
          exact absurd hEq.symm (Nat.ne_of_lt (Finset.card_lt_card hsub))
      have hS_sub_T : S.erase i ⊆ T := by
        intro j hj
        simp only [T, Finset.mem_erase, Finset.mem_univ, and_true]
        exact (Finset.mem_erase.mp hj).1
      have hk_le_T : k ≤ T.card := by
        have hk_eq : (S.erase i).card = k := by
          rw [Finset.card_erase_of_mem hiS, hScard]; omega
        rw [← hk_eq]
        exact Finset.card_le_card hS_sub_T
      have hbij : (Finset.image rank T) = Finset.range T.card := by
        apply Finset.eq_of_subset_of_card_le
        · intro m hm
          rcases Finset.mem_image.mp hm with ⟨a, ha, rfl⟩
          exact Finset.mem_range.mpr (hrank_lt a ha)
        · rw [Finset.card_range, Finset.card_image_of_injOn hrank_inj]
      have hcard_filter : (T.filter (fun j => rank j < k)).card = k := by
        have himg : Finset.image rank (T.filter (fun j => rank j < k)) = Finset.range k := by
          ext m
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨a, ⟨_, hm⟩, rfl⟩; exact hm
          · intro hm
            have hmT : m ∈ Finset.range T.card := Finset.mem_range.mpr (lt_of_lt_of_le hm hk_le_T)
            rw [← hbij] at hmT
            rcases Finset.mem_image.mp hmT with ⟨a, ha, rfl⟩
            exact ⟨a, ⟨ha, hm⟩, rfl⟩
        rw [← Finset.card_image_of_injOn (hrank_inj.mono (Finset.filter_subset _ _)), himg,
          Finset.card_range]
      have hfilter_eq : T.filter (fun j => rank j < k) = S.erase i := by
        apply Finset.eq_of_subset_of_card_le hsub_S
        rw [hcard_filter, Finset.card_erase_of_mem hiS, hScard]
        omega
      intro j
      rw [hchooses_eq j, ← Finset.mem_filter (p := fun j => rank j < k), hfilter_eq,
        Finset.mem_erase]
      tauto
    · intro j hjS i hiS hji
      exact hno i hiS j hjS (Or.inr hji)
  · rintro ⟨S, hScard, hch, hno⟩
    refine ⟨S, hScard, ?_, ?_⟩
    · intro i hiS j hjS hij
      exact Or.inl ((hch i hiS j).mpr ⟨hjS, hij⟩)
    · rintro i hiS j hjS (hij | hji)
      · exact hjS ((hch i hiS j).mp hij).1
      · exact hno j hjS i hiS hji

private noncomputable def gap {n : ℕ} (y : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  fun t =>
    if ht0 : t.1 = 0 then
      if hn : 0 < n then y ⟨0, hn⟩ else 1
    else if htn : t.1 < n then
      y ⟨t.1, htn⟩ - y ⟨t.1 - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero ht0) Nat.one_pos) htn⟩
    else
      1 - y ⟨n - 1, Nat.sub_lt (by have := t.2; omega) Nat.one_pos⟩

private lemma gap_sum {n : ℕ} (y : Fin n → ℝ) : ∑ t : Fin (n + 1), gap y t = 1 := by
  by_cases hn0 : n = 0
  · subst hn0
    simp [gap]
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    have hprefix : ∀ (m : ℕ) (hm : m ≤ n),
        ∑ t : Fin (n + 1), (if t.1 < m then gap y t else 0) =
          if hmp : 0 < m then y ⟨m - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hmp Nat.one_pos) hm⟩ else 0 := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        have hm' : m ≤ n := Nat.le_of_succ_le hm
        have hsplit : (fun t : Fin (n + 1) => if t.1 < m + 1 then gap y t else 0) =
            fun t : Fin (n + 1) => (if t.1 < m then gap y t else 0) +
              if t.1 = m then gap y t else 0 := by
          funext t
          by_cases h1 : t.1 < m
          · have h2 : t.1 < m + 1 := Nat.lt_succ_of_lt h1
            have h3 : t.1 ≠ m := Nat.ne_of_lt h1
            rw [if_pos h1, if_pos h2, if_neg h3, add_zero]
          · by_cases h3 : t.1 = m
            · have h2 : t.1 < m + 1 := by omega
              rw [if_neg h1, if_pos h2, if_pos h3, zero_add]
            · have h2 : ¬ t.1 < m + 1 := by omega
              rw [if_neg h1, if_neg h2, if_neg h3, add_zero]
        rw [hsplit, Finset.sum_add_distrib, ih hm']
        have hlast : (∑ t : Fin (n + 1), if t.1 = m then gap y t else 0) =
            gap y ⟨m, Nat.lt_succ_of_le hm'⟩ := by
          rw [Finset.sum_eq_single ⟨m, Nat.lt_succ_of_le hm'⟩]
          · simp
          · intro b _ hb
            have : b.1 ≠ m := fun h => hb (Fin.ext h)
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hlast]
        by_cases hm0 : m = 0
        · subst hm0
          simp [gap, hn]
        · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
          have hmlt : m < n := hm
          have hgap : gap y ⟨m, Nat.lt_succ_of_le hm'⟩ =
              y ⟨m, hmlt⟩ - y ⟨m - 1, Nat.lt_trans (Nat.sub_lt hmpos Nat.one_pos) hmlt⟩ := by
            simp [gap, hm0, hmlt]
          simp [hmpos, hgap]
    have hfull := hprefix n le_rfl
    have hsplit_all : (∑ t : Fin (n + 1), gap y t) =
        (∑ t : Fin (n + 1), if t.1 < n then gap y t else 0) +
          (∑ t : Fin (n + 1), if t.1 = n then gap y t else 0) := by
      rw [← Finset.sum_add_distrib]
      congr 1; funext t
      have hlt : t.1 < n + 1 := t.2
      by_cases h1 : t.1 < n
      · have : t.1 ≠ n := Nat.ne_of_lt h1
        simp [h1, this]
      · have h2 : t.1 = n := by omega
        simp [h2]
    rw [hsplit_all, hfull]
    have hlast : (∑ t : Fin (n + 1), if t.1 = n then gap y t else 0) =
        gap y ⟨n, Nat.lt_succ_self n⟩ := by
      rw [Finset.sum_eq_single ⟨n, Nat.lt_succ_self n⟩]
      · simp
      · intro b _ hb
        have : b.1 ≠ n := fun h => hb (Fin.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hlast]
    have hgapn : gap y ⟨n, Nat.lt_succ_self n⟩ = 1 - y ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
      simp [gap, hn0]
    simp [hn, hgapn]

private lemma gap_pos_iff {n : ℕ} (y : Fin n → ℝ) :
    (∀ t : Fin (n + 1), 0 < gap y t) ↔ (∀ i : Fin n, 0 < y i ∧ y i < 1) ∧ StrictMono y := by
  by_cases hn0 : n = 0
  · subst hn0
    constructor
    · intro _; exact ⟨fun i => i.elim0, fun i => i.elim0⟩
    · intro _ t; fin_cases t; simp [gap]
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    constructor
    · intro hpos
      have hstep : ∀ i : ℕ, (hi : i + 1 < n) →
          y ⟨i, Nat.lt_of_succ_lt hi⟩ < y ⟨i + 1, hi⟩ := by
        intro i hi
        have hp := hpos ⟨i + 1, Nat.lt_succ_of_lt hi⟩
        simp only [gap, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, hi,
          Nat.add_sub_cancel] at hp
        linarith
      have hmono : StrictMono y := by
        intro a b hab
        rcases a with ⟨a, ha⟩
        rcases b with ⟨b, hb⟩
        rw [Fin.lt_def] at hab
        change a < b at hab
        have hd : ∀ d : ℕ, (hbd : a + d < n) → d > 0 →
            y ⟨a, ha⟩ < y ⟨a + d, hbd⟩ := by
          intro d
          induction d with
          | zero => intro _ hd0; omega
          | succ d ih =>
            intro hbd _
            by_cases hd0 : d = 0
            · subst hd0; simpa using hstep a hbd
            · have ha' : a + d < n := Nat.lt_of_succ_lt hbd
              exact lt_trans (ih ha' (Nat.pos_of_ne_zero hd0)) (hstep (a + d) hbd)
        have hdiff : b = a + (b - a) := by omega
        have hpos_d : 0 < b - a := by omega
        have hlt := hd (b - a) (by rw [← hdiff]; exact hb) hpos_d
        simpa [← hdiff] using hlt
      refine ⟨fun i => ⟨?_, ?_⟩, hmono⟩
      · have h0 := hpos ⟨0, Nat.succ_pos n⟩
        simp only [gap, ↓reduceDIte, hn] at h0
        have hi0 : (⟨0, hn⟩ : Fin n) ≤ i := Fin.le_def.mpr (Nat.zero_le _)
        rcases eq_or_lt_of_le hi0 with hEq | hlt
        · rwa [← hEq]
        · exact lt_trans h0 (hmono hlt)
      · have hn1 := hpos ⟨n, Nat.lt_succ_self n⟩
        simp only [gap, hn0, ↓reduceDIte, lt_self_iff_false] at hn1
        have hlast : i ≤ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
          rw [Fin.le_iff_val_le_val]
          dsimp
          have := i.2
          omega
        rcases eq_or_lt_of_le hlast with hEq | hlt
        · rw [hEq]; linarith
        · exact lt_trans (hmono hlt) (by linarith)
    · rintro ⟨hbd, hmono⟩ t
      rcases t with ⟨t, ht⟩
      by_cases ht0 : t = 0
      · subst ht0
        simp only [gap, ↓reduceDIte, hn]
        exact (hbd ⟨0, hn⟩).1
      · by_cases htn : t < n
        · simp only [gap, ht0, ↓reduceDIte, htn]
          have hlt : (⟨t - 1, by omega⟩ : Fin n) < ⟨t, htn⟩ := by
            rw [Fin.lt_def]; dsimp; omega
          linarith [hmono hlt]
        · have hnot : ¬ t < n := htn
          simp only [gap, ht0, ↓reduceDIte, hnot]
          linarith [(hbd ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).2]

private lemma gap_telescope {n : ℕ} (y : Fin n → ℝ) {p q : Fin n} (hpq : p ≤ q) :
    y q - y p = ∑ t : Fin (n + 1), if p.1 + 1 ≤ t.1 ∧ t.1 ≤ q.1 then gap y t else 0 := by
  have hprefix : ∀ (m : ℕ) (hm : m < n),
      ∑ t : Fin (n + 1), (if 1 ≤ t.1 ∧ t.1 ≤ m then gap y t else 0) =
        y ⟨m, hm⟩ - y ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le m) hm⟩ := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Nat.le_zero]
      rw [sub_self]
      refine Finset.sum_eq_zero fun t _ => ?_
      split_ifs with ht
      · exfalso; omega
      · rfl
    | succ m ih =>
      intro hm
      have hm' : m < n := Nat.lt_of_succ_lt hm
      have hsplit : (fun t : Fin (n + 1) => if 1 ≤ t.1 ∧ t.1 ≤ m + 1 then gap y t else 0) =
          fun t : Fin (n + 1) => (if 1 ≤ t.1 ∧ t.1 ≤ m then gap y t else 0) +
            if t.1 = m + 1 then gap y t else 0 := by
        funext t
        by_cases h1 : 1 ≤ t.1 ∧ t.1 ≤ m
        · have h2 : 1 ≤ t.1 ∧ t.1 ≤ m + 1 := ⟨h1.1, Nat.le_succ_of_le h1.2⟩
          have h3 : t.1 ≠ m + 1 := by omega
          rw [if_pos h1, if_pos h2, if_neg h3, add_zero]
        · by_cases h3 : t.1 = m + 1
          · have h2 : 1 ≤ t.1 ∧ t.1 ≤ m + 1 := by omega
            rw [if_neg h1, if_pos h2, if_pos h3, zero_add]
          · have h2 : ¬ (1 ≤ t.1 ∧ t.1 ≤ m + 1) := by omega
            rw [if_neg h1, if_neg h2, if_neg h3, add_zero]
      rw [hsplit, Finset.sum_add_distrib, ih hm']
      have hsingle : (∑ t : Fin (n + 1), if t.1 = m + 1 then gap y t else 0) =
          gap y ⟨m + 1, Nat.lt_succ_of_lt hm⟩ := by
        rw [Finset.sum_eq_single ⟨m + 1, Nat.lt_succ_of_lt hm⟩]
        · simp
        · intro b _ hb
          have : b.1 ≠ m + 1 := fun h => hb (Fin.ext h)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsingle]
      have hgap : gap y ⟨m + 1, Nat.lt_succ_of_lt hm⟩ = y ⟨m + 1, hm⟩ - y ⟨m, hm'⟩ := by
        simp [gap, hm]
      rw [hgap]
      ring
  have hdiff : (fun t : Fin (n + 1) => if p.1 + 1 ≤ t.1 ∧ t.1 ≤ q.1 then gap y t else 0) =
      fun t : Fin (n + 1) => (if 1 ≤ t.1 ∧ t.1 ≤ q.1 then gap y t else 0) -
        (if 1 ≤ t.1 ∧ t.1 ≤ p.1 then gap y t else 0) := by
    funext t
    have hle : p.1 ≤ q.1 := hpq
    split_ifs <;> first | omega | ring
  rw [hdiff, Finset.sum_sub_distrib, hprefix q.1 q.2, hprefix p.1 p.2]
  simp

private def blockGapGood {n : ℕ} (k r : ℕ) (u : Fin (n + 1) → ℝ) : Prop :=
  let B := 3 * (k + 1)
  let a := r * B
  ∀ t₁ : Fin (n + 1),
    ((a + 1 ≤ t₁.1 ∧ t₁.1 ≤ a + k) ∨
     (a + k + 2 ≤ t₁.1 ∧ t₁.1 ≤ a + 2 * k + 1) ∨
     (a + 2 * k + 3 ≤ t₁.1 ∧ t₁.1 ≤ a + 3 * k + 2)) →
    ∀ t₂ : Fin (n + 1), (t₂.1 = a + k + 1 ∨ t₂.1 = a + 2 * k + 2) →
      (k : ℝ) * u t₁ < u t₂

private def blockGood {n : ℕ} (k r : ℕ) (u : Fin (n + 1) → ℝ) : Prop :=
  let B := 3 * (k + 1)
  let a := r * B
  (∀ t : Fin (n + 1),
    ((a + 1 ≤ t.1 ∧ t.1 ≤ a + k) ∨
     (a + k + 2 ≤ t.1 ∧ t.1 ≤ a + 2 * k + 1) ∨
     (a + 2 * k + 3 ≤ t.1 ∧ t.1 ≤ a + 3 * k + 2)) → u t ≤ 1) ∧
  (∀ t : Fin (n + 1), t.1 = a + k + 1 → (k : ℝ) < u t) ∧
  (∀ t : Fin (n + 1), t.1 = a + 2 * k + 2 → (k : ℝ) < u t)

private lemma blockGapGood_scale {n k r : ℕ} {c : ℝ} (hc : 0 < c) {u : Fin (n + 1) → ℝ} :
    blockGapGood k r (fun t => c * u t) ↔ blockGapGood k r u := by
  simp only [blockGapGood]
  constructor
  · intro h t₁ ht₁ t₂ ht₂
    have hlt := h t₁ ht₁ t₂ ht₂
    have hmul : c * ((k : ℝ) * u t₁) < c * u t₂ := by linarith
    exact lt_of_mul_lt_mul_left hmul hc.le
  · intro h t₁ ht₁ t₂ ht₂
    have hlt := mul_lt_mul_of_pos_left (h t₁ ht₁ t₂ ht₂) hc
    linarith

private lemma blockGood_imp_blockGapGood {n k r : ℕ} {u : Fin (n + 1) → ℝ}
    (hbg : blockGood k r u) : blockGapGood k r u := by
  rcases hbg with ⟨hsmall, hL, hR⟩
  intro t₁ ht₁ t₂ ht₂
  have h1 : u t₁ ≤ 1 := hsmall t₁ ht₁
  have h2 : (k : ℝ) < u t₂ := by
    rcases ht₂ with h2 | h2
    · exact hL t₂ h2
    · exact hR t₂ h2
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hmul : (k : ℝ) * u t₁ ≤ (k : ℝ) := by
    calc (k : ℝ) * u t₁ ≤ (k : ℝ) * 1 := mul_le_mul_of_nonneg_left h1 hk_nonneg
      _ = (k : ℝ) := mul_one _
  exact lt_of_le_of_lt hmul h2

private lemma sorted_block_hasClique {n k r : ℕ} (hk : 0 < k)
    (hr : (r + 1) * (3 * (k + 1)) ≤ n)
    (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ)
    (hmono : StrictMono (x ∘ σ))
    {δ : ℝ} (hδ : 0 < δ)
    (hsmall : ∀ t : Fin (n + 1),
      ((r * (3 * (k + 1)) + 1 ≤ t.1 ∧ t.1 ≤ r * (3 * (k + 1)) + k) ∨
       (r * (3 * (k + 1)) + k + 2 ≤ t.1 ∧ t.1 ≤ r * (3 * (k + 1)) + 2 * k + 1) ∨
       (r * (3 * (k + 1)) + 2 * k + 3 ≤ t.1 ∧ t.1 ≤ r * (3 * (k + 1)) + 3 * k + 2)) →
        gap (x ∘ σ) t ≤ δ)
    (hgapL : ∀ t : Fin (n + 1), t.1 = r * (3 * (k + 1)) + k + 1 → (k : ℝ) * δ < gap (x ∘ σ) t)
    (hgapR : ∀ t : Fin (n + 1), t.1 = r * (3 * (k + 1)) + 2 * k + 2 → (k : ℝ) * δ < gap (x ∘ σ) t) :
    OMA.S_mo_488583.HasCliqueComponent x k := by
  classical
  let y := x ∘ σ
  let B := 3 * (k + 1)
  let a := r * B
  have hB_le : a + 3 * k + 3 ≤ n := by
    dsimp [a, B]
    rw [Nat.add_mul, Nat.one_mul] at hr
    omega
  have ha_end : a + 3 * k + 2 < n := by omega
  let Sidx : Finset (Fin n) := Finset.univ.filter (fun p => a + k + 1 ≤ p.1 ∧ p.1 ≤ a + 2 * k + 1)
  let Lidx : Finset (Fin n) := Finset.univ.filter (fun p => a ≤ p.1 ∧ p.1 ≤ a + k)
  let Ridx : Finset (Fin n) := Finset.univ.filter (fun p => a + 2 * k + 2 ≤ p.1 ∧ p.1 ≤ a + 3 * k + 2)
  have hS_card : Sidx.card = k + 1 := by
    let φ : Fin (k + 1) → Fin n := fun j => ⟨a + k + 1 + j.1, by have := j.2; omega⟩
    have hφ_inj : Function.Injective φ := fun j₁ j₂ h => Fin.ext (by
      have := congrArg Fin.val h; dsimp [φ] at this; omega)
    have hS_eq : Sidx = Finset.univ.image φ := by
      ext ⟨p, hp⟩
      simp only [Sidx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, φ]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨⟨p - (a + k + 1), by omega⟩, Fin.ext (by dsimp; omega)⟩
      · rintro ⟨j, hj⟩
        have := congrArg Fin.val hj
        dsimp at this
        have hj2 := j.2
        omega
    rw [hS_eq, Finset.card_image_of_injOn (fun a _ b _ h => hφ_inj h), Finset.card_fin]
  have hL_card : Lidx.card = k + 1 := by
    let φ : Fin (k + 1) → Fin n := fun j => ⟨a + j.1, by have := j.2; omega⟩
    have hφ_inj : Function.Injective φ := fun j₁ j₂ h => Fin.ext (by
      have := congrArg Fin.val h; dsimp [φ] at this; omega)
    have hL_eq : Lidx = Finset.univ.image φ := by
      ext ⟨p, hp⟩
      simp only [Lidx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, φ]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨⟨p - a, by omega⟩, Fin.ext (by dsimp; omega)⟩
      · rintro ⟨j, hj⟩
        have := congrArg Fin.val hj
        dsimp at this
        have hj2 := j.2
        omega
    rw [hL_eq, Finset.card_image_of_injOn (fun a _ b _ h => hφ_inj h), Finset.card_fin]
  have hR_card : Ridx.card = k + 1 := by
    let φ : Fin (k + 1) → Fin n := fun j => ⟨a + 2 * k + 2 + j.1, by have := j.2; omega⟩
    have hφ_inj : Function.Injective φ := fun j₁ j₂ h => Fin.ext (by
      have := congrArg Fin.val h; dsimp [φ] at this; omega)
    have hR_eq : Ridx = Finset.univ.image φ := by
      ext ⟨p, hp⟩
      simp only [Ridx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, φ]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨⟨p - (a + 2 * k + 2), by omega⟩, Fin.ext (by dsimp; omega)⟩
      · rintro ⟨j, hj⟩
        have := congrArg Fin.val hj
        dsimp at this
        have hj2 := j.2
        omega
    rw [hR_eq, Finset.card_image_of_injOn (fun a _ b _ h => hφ_inj h), Finset.card_fin]
  have hS_diam : ∀ p ∈ Sidx, ∀ q ∈ Sidx, dist (y p) (y q) ≤ (k : ℝ) * δ := by
    intro p hp q hq
    simp only [Sidx, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    let plo : Fin n := ⟨a + k + 1, by omega⟩
    let phi : Fin n := ⟨a + 2 * k + 1, by omega⟩
    have hle1 : y plo ≤ y p := hmono.monotone (by rw [Fin.le_iff_val_le_val]; exact hp.1)
    have hle2 : y p ≤ y phi := hmono.monotone (by rw [Fin.le_iff_val_le_val]; exact hp.2)
    have hle3 : y plo ≤ y q := hmono.monotone (by rw [Fin.le_iff_val_le_val]; exact hq.1)
    have hle4 : y q ≤ y phi := hmono.monotone (by rw [Fin.le_iff_val_le_val]; exact hq.2)
    have hdist : dist (y p) (y q) ≤ y phi - y plo := by
      rw [Real.dist_eq, abs_sub_le_iff]; constructor <;> linarith
    have htel := gap_telescope y (show plo ≤ phi by rw [Fin.le_iff_val_le_val]; dsimp [plo, phi]; omega)
    rw [htel] at hdist
    have hsum_le : (∑ t : Fin (n + 1), if plo.1 + 1 ≤ t.1 ∧ t.1 ≤ phi.1 then gap y t else 0) ≤
        ∑ t : Fin (n + 1), if plo.1 + 1 ≤ t.1 ∧ t.1 ≤ phi.1 then δ else 0 := by
      apply Finset.sum_le_sum
      intro t _
      split_ifs with ht
      · exact hsmall t (Or.inr (Or.inl (by dsimp [plo, phi] at ht; omega)))
      · exact le_rfl
    have hcount : (Finset.univ.filter (fun t : Fin (n + 1) => plo.1 + 1 ≤ t.1 ∧ t.1 ≤ phi.1)).card = k := by
      let ψ : Fin k → Fin (n + 1) := fun j => ⟨a + k + 2 + j.1, by have := j.2; omega⟩
      have hψ_inj : Function.Injective ψ := fun j₁ j₂ h => Fin.ext (by
        have := congrArg Fin.val h; dsimp [ψ] at this; omega)
      have hEq : Finset.univ.filter (fun t : Fin (n + 1) => plo.1 + 1 ≤ t.1 ∧ t.1 ≤ phi.1) =
          Finset.univ.image ψ := by
        ext ⟨t, ht⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, ψ, plo, phi]
        constructor
        · rintro ⟨h1, h2⟩; refine ⟨⟨t - (a + k + 2), by omega⟩, Fin.ext (by dsimp; omega)⟩
        · rintro ⟨j, hj⟩
          have := congrArg Fin.val hj; dsimp at this; have := j.2; omega
      rw [hEq, Finset.card_image_of_injOn (fun a _ b _ h => hψ_inj h), Finset.card_fin]
    have hsum_const : (∑ t : Fin (n + 1), if plo.1 + 1 ≤ t.1 ∧ t.1 ≤ phi.1 then δ else 0) = (k : ℝ) * δ := by
      rw [← Finset.sum_filter, Finset.sum_const, hcount, nsmul_eq_mul]
    linarith
  have hL_diam : ∀ p ∈ Lidx, ∀ q ∈ Lidx, dist (y p) (y q) ≤ (k : ℝ) * δ := by
    intro p hp q hq
    simp only [Lidx, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    let plo : Fin n := ⟨a, by omega⟩
    let phi : Fin n := ⟨a + k, by omega⟩
    have hle1 : y plo ≤ y p := hmono.monotone (by rw [Fin.le_iff_val_le_val]; exact hp.1)
    have hle2 : y p ≤ y phi := hmono.monotone (by rw [Fin.le_iff_val_le_val]; exact hp.2)
    have hle3 : y plo ≤ y q := hmono.monotone (by rw [Fin.le_iff_val_le_val]; exact hq.1)
    have hle4 : y q ≤ y phi := hmono.monotone (by rw [Fin.le_iff_val_le_val]; exact hq.2)
    have hdist : dist (y p) (y q) ≤ y phi - y plo := by
      rw [Real.dist_eq, abs_sub_le_iff]; constructor <;> linarith
    rw [gap_telescope y (show plo ≤ phi by rw [Fin.le_iff_val_le_val]; dsimp [plo, phi]; omega)] at hdist
    have hsum_le : (∑ t : Fin (n + 1), if plo.1 + 1 ≤ t.1 ∧ t.1 ≤ phi.1 then gap y t else 0) ≤
        ∑ t : Fin (n + 1), if plo.1 + 1 ≤ t.1 ∧ t.1 ≤ phi.1 then δ else 0 := by
      apply Finset.sum_le_sum
      intro t _
      split_ifs with ht
      · exact hsmall t (Or.inl (by dsimp [plo, phi] at ht; omega))
      · exact le_rfl
    have hcount : (Finset.univ.filter (fun t : Fin (n + 1) => plo.1 + 1 ≤ t.1 ∧ t.1 ≤ phi.1)).card = k := by
      let ψ : Fin k → Fin (n + 1) := fun j => ⟨a + 1 + j.1, by have := j.2; omega⟩
      have hψ_inj : Function.Injective ψ := fun j₁ j₂ h => Fin.ext (by
        have := congrArg Fin.val h; dsimp [ψ] at this; omega)
      have hEq : Finset.univ.filter (fun t : Fin (n + 1) => plo.1 + 1 ≤ t.1 ∧ t.1 ≤ phi.1) =
          Finset.univ.image ψ := by
        ext ⟨t, ht⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, ψ, plo, phi]
        constructor
        · rintro ⟨h1, h2⟩; refine ⟨⟨t - (a + 1), by omega⟩, Fin.ext (by dsimp; omega)⟩
        · rintro ⟨j, hj⟩
          have := congrArg Fin.val hj; dsimp at this; have := j.2; omega
      rw [hEq, Finset.card_image_of_injOn (fun a _ b _ h => hψ_inj h), Finset.card_fin]
    have hsum_const : (∑ t : Fin (n + 1), if plo.1 + 1 ≤ t.1 ∧ t.1 ≤ phi.1 then δ else 0) = (k : ℝ) * δ := by
      rw [← Finset.sum_filter, Finset.sum_const, hcount, nsmul_eq_mul]
    linarith
  have hR_diam : ∀ p ∈ Ridx, ∀ q ∈ Ridx, dist (y p) (y q) ≤ (k : ℝ) * δ := by
    intro p hp q hq
    simp only [Ridx, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    let plo : Fin n := ⟨a + 2 * k + 2, by omega⟩
    let phi : Fin n := ⟨a + 3 * k + 2, by omega⟩
    have hle1 : y plo ≤ y p := hmono.monotone (by rw [Fin.le_iff_val_le_val]; exact hp.1)
    have hle2 : y p ≤ y phi := hmono.monotone (by rw [Fin.le_iff_val_le_val]; exact hp.2)
    have hle3 : y plo ≤ y q := hmono.monotone (by rw [Fin.le_iff_val_le_val]; exact hq.1)
    have hle4 : y q ≤ y phi := hmono.monotone (by rw [Fin.le_iff_val_le_val]; exact hq.2)
    have hdist : dist (y p) (y q) ≤ y phi - y plo := by
      rw [Real.dist_eq, abs_sub_le_iff]; constructor <;> linarith
    rw [gap_telescope y (show plo ≤ phi by rw [Fin.le_iff_val_le_val]; dsimp [plo, phi]; omega)] at hdist
    have hsum_le : (∑ t : Fin (n + 1), if plo.1 + 1 ≤ t.1 ∧ t.1 ≤ phi.1 then gap y t else 0) ≤
        ∑ t : Fin (n + 1), if plo.1 + 1 ≤ t.1 ∧ t.1 ≤ phi.1 then δ else 0 := by
      apply Finset.sum_le_sum
      intro t _
      split_ifs with ht
      · exact hsmall t (Or.inr (Or.inr (by dsimp [plo, phi] at ht; omega)))
      · exact le_rfl
    have hcount : (Finset.univ.filter (fun t : Fin (n + 1) => plo.1 + 1 ≤ t.1 ∧ t.1 ≤ phi.1)).card = k := by
      let ψ : Fin k → Fin (n + 1) := fun j => ⟨a + 2 * k + 3 + j.1, by have := j.2; omega⟩
      have hψ_inj : Function.Injective ψ := fun j₁ j₂ h => Fin.ext (by
        have := congrArg Fin.val h; dsimp [ψ] at this; omega)
      have hEq : Finset.univ.filter (fun t : Fin (n + 1) => plo.1 + 1 ≤ t.1 ∧ t.1 ≤ phi.1) =
          Finset.univ.image ψ := by
        ext ⟨t, ht⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, ψ, plo, phi]
        constructor
        · rintro ⟨h1, h2⟩; refine ⟨⟨t - (a + 2 * k + 3), by omega⟩, Fin.ext (by dsimp; omega)⟩
        · rintro ⟨j, hj⟩
          have := congrArg Fin.val hj; dsimp at this; have := j.2; omega
      rw [hEq, Finset.card_image_of_injOn (fun a _ b _ h => hψ_inj h), Finset.card_fin]
    have hsum_const : (∑ t : Fin (n + 1), if plo.1 + 1 ≤ t.1 ∧ t.1 ≤ phi.1 then δ else 0) = (k : ℝ) * δ := by
      rw [← Finset.sum_filter, Finset.sum_const, hcount, nsmul_eq_mul]
    linarith
  have hcross : ∀ p ∈ Sidx, ∀ q ∉ Sidx, (k : ℝ) * δ < dist (y p) (y q) := by
    intro p hp q hq
    simp only [Sidx, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_le] at hp hq
    let pL : Fin n := ⟨a + k, by omega⟩
    let pSlo : Fin n := ⟨a + k + 1, by omega⟩
    let pShi : Fin n := ⟨a + 2 * k + 1, by omega⟩
    let pR : Fin n := ⟨a + 2 * k + 2, by omega⟩
    have hgap_L_eq : y pSlo - y pL = gap y ⟨a + k + 1, by omega⟩ := by
      simp [gap, pSlo, pL]; omega
    have hgap_R_eq : y pR - y pShi = gap y ⟨a + 2 * k + 2, by omega⟩ := by
      simp [gap, pR, pShi]; omega
    have hkd_L : (k : ℝ) * δ < y pSlo - y pL := by
      rw [hgap_L_eq]; exact hgapL ⟨a + k + 1, by omega⟩ rfl
    have hkd_R : (k : ℝ) * δ < y pR - y pShi := by
      rw [hgap_R_eq]; exact hgapR ⟨a + 2 * k + 2, by omega⟩ rfl
    have hkd_nn : (0 : ℝ) ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg k) hδ.le
    by_cases hq_lo : q.1 ≤ a + k
    · have h1 : y q ≤ y pL := hmono.monotone (by rw [Fin.le_iff_val_le_val]; exact hq_lo)
      have h2 : y pSlo ≤ y p := hmono.monotone (by rw [Fin.le_iff_val_le_val]; exact hp.1)
      have hpos : 0 < y p - y q := by linarith [hkd_nn]
      rw [Real.dist_eq, abs_of_pos hpos]
      linarith
    · have hq_hi : a + 2 * k + 2 ≤ q.1 := by
        by_cases h1 : a + k + 1 ≤ q.1
        · have := hq h1; omega
        · omega
      have h1 : y p ≤ y pShi := hmono.monotone (by rw [Fin.le_iff_val_le_val]; exact hp.2)
      have h2 : y pR ≤ y q := hmono.monotone (by rw [Fin.le_iff_val_le_val]; exact hq_hi)
      have hpos : 0 < y q - y p := by linarith [hkd_nn]
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos hpos]
      linarith
  let S : Finset (Fin n) := Sidx.image σ
  refine ⟨S, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn (fun a _ b _ h => σ.injective h), hS_card]
  · intro i hi j hj hij
    rcases Finset.mem_image.mp hi with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hj with ⟨q, hq, rfl⟩
    refine Or.inl ⟨hij, ?_⟩
    have hsub : Finset.univ.filter (fun l =>
        l ≠ σ p ∧ (dist (x (σ p)) (x l) < dist (x (σ p)) (x (σ q)) ∨
          (dist (x (σ p)) (x l) = dist (x (σ p)) (x (σ q)) ∧ l < σ q))) ⊆ S.erase (σ p) := by
      intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      have hlS : l ∈ S := by
        by_contra hlnot
        let t := σ.symm l
        have ht_eq : σ t = l := σ.apply_symm_apply l
        have ht_not : t ∉ Sidx := fun ht => hlnot (ht_eq ▸ Finset.mem_image_of_mem σ ht)
        have hlt1 := hcross p hp t ht_not
        have hle1 := hS_diam p hp q hq
        rcases hl.2 with hlt | ⟨heq, _⟩
        · rw [← ht_eq] at hlt; change dist (y p) (y t) < dist (y p) (y q) at hlt; linarith
        · rw [← ht_eq] at heq; change dist (y p) (y t) = dist (y p) (y q) at heq; linarith
      exact Finset.mem_erase.mpr ⟨hl.1, hlS⟩
    have hnot_q : σ q ∉ Finset.univ.filter (fun l =>
        l ≠ σ p ∧ (dist (x (σ p)) (x l) < dist (x (σ p)) (x (σ q)) ∨
          (dist (x (σ p)) (x l) = dist (x (σ p)) (x (σ q)) ∧ l < σ q))) := by
      simp only [Finset.mem_filter, Finset.mem_univ, lt_self_iff_false, or_self,
        and_false, not_false_eq_true]
    have hsub2 : Finset.univ.filter (fun l =>
        l ≠ σ p ∧ (dist (x (σ p)) (x l) < dist (x (σ p)) (x (σ q)) ∨
          (dist (x (σ p)) (x l) = dist (x (σ p)) (x (σ q)) ∧ l < σ q))) ⊆ (S.erase (σ p)).erase (σ q) := by
      intro l hl
      exact Finset.mem_erase.mpr ⟨fun h => hnot_q (h ▸ hl), hsub hl⟩
    have hcard_S : S.card = k + 1 := by
      rw [Finset.card_image_of_injOn (fun a _ b _ h => σ.injective h), hS_card]
    calc (Finset.univ.filter _).card
        ≤ ((S.erase (σ p)).erase (σ q)).card := Finset.card_le_card hsub2
      _ = k - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, hj⟩),
            Finset.card_erase_of_mem hi, hcard_S]; omega
      _ < k := by omega
  · rintro i hi j hj (hch | hch)
    · rcases Finset.mem_image.mp hi with ⟨p, hp, rfl⟩
      let t := σ.symm j
      have ht_eq : σ t = j := σ.apply_symm_apply j
      have ht_not : t ∉ Sidx := fun ht => hj (ht_eq ▸ Finset.mem_image_of_mem σ ht)
      have hsub : S.erase (σ p) ⊆ Finset.univ.filter (fun l =>
          l ≠ σ p ∧ (dist (x (σ p)) (x l) < dist (x (σ p)) (x j) ∨
            (dist (x (σ p)) (x l) = dist (x (σ p)) (x j) ∧ l < j))) := by
        intro l hl
        rcases Finset.mem_erase.mp hl with ⟨hlp, hlS⟩
        rcases Finset.mem_image.mp hlS with ⟨q, hq, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlp, Or.inl ?_⟩
        rw [← ht_eq]
        change dist (y p) (y q) < dist (y p) (y t)
        linarith [hS_diam p hp q hq, hcross p hp t ht_not]
      have hcard_S : S.card = k + 1 := by
        rw [Finset.card_image_of_injOn (fun a _ b _ h => σ.injective h), hS_card]
      have hle : k ≤ (Finset.univ.filter (fun l =>
          l ≠ σ p ∧ (dist (x (σ p)) (x l) < dist (x (σ p)) (x j) ∨
            (dist (x (σ p)) (x l) = dist (x (σ p)) (x j) ∧ l < j)))).card := by
        calc k = (S.erase (σ p)).card := by rw [Finset.card_erase_of_mem hi, hcard_S]; omega
          _ ≤ _ := Finset.card_le_card hsub
      exact absurd hch.2 (not_lt_of_ge hle)
    · rcases Finset.mem_image.mp hi with ⟨p, hp, rfl⟩
      let t := σ.symm j
      have ht_eq : σ t = j := σ.apply_symm_apply j
      have hp_mem := hp
      simp only [Sidx, Finset.mem_filter, Finset.mem_univ, true_and] at hp_mem
      have ht_not : t ∉ Sidx := fun ht => hj (ht_eq ▸ Finset.mem_image_of_mem σ ht)
      simp only [Sidx, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_le] at ht_not
      by_cases ht_le : t.1 ≤ a + k
      · by_cases ht_inL : a ≤ t.1
        · have htL : t ∈ Lidx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_inL, ht_le⟩
          let Lset := (Lidx.image σ).erase (σ t)
          have hsub : Lset ⊆ Finset.univ.filter (fun l =>
              l ≠ j ∧ (dist (x j) (x l) < dist (x j) (x (σ p)) ∨
                (dist (x j) (x l) = dist (x j) (x (σ p)) ∧ l < σ p))) := by
            intro l hl
            rcases Finset.mem_erase.mp hl with ⟨hlt, hlL⟩
            rcases Finset.mem_image.mp hlL with ⟨u, hu, rfl⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_eq ▸ hlt, Or.inl ?_⟩
            rw [← ht_eq]
            change dist (y t) (y u) < dist (y t) (y p)
            have hcross_tp : (k : ℝ) * δ < dist (y t) (y p) := by
              rw [dist_comm]; exact hcross p hp t (by
                simp only [Sidx, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_le]
                omega)
            linarith [hL_diam t htL u hu]
          have hLcard : Lset.card = k := by
            dsimp [Lset]
            rw [Finset.card_erase_of_mem (Finset.mem_image_of_mem σ htL),
              Finset.card_image_of_injOn (fun a _ b _ h => σ.injective h), hL_card]
            omega
          have hle : k ≤ (Finset.univ.filter (fun l =>
              l ≠ j ∧ (dist (x j) (x l) < dist (x j) (x (σ p)) ∨
                (dist (x j) (x l) = dist (x j) (x (σ p)) ∧ l < σ p)))).card := by
            rw [← hLcard]; exact Finset.card_le_card hsub
          exact absurd hch.2 (not_lt_of_ge hle)
        · have hsub : Lidx.image σ ⊆ Finset.univ.filter (fun l =>
              l ≠ j ∧ (dist (x j) (x l) < dist (x j) (x (σ p)) ∨
                (dist (x j) (x l) = dist (x j) (x (σ p)) ∧ l < σ p))) := by
            intro l hl
            rcases Finset.mem_image.mp hl with ⟨u, hu, rfl⟩
            have hu_mem := hu
            simp only [Lidx, Finset.mem_filter, Finset.mem_univ, true_and] at hu_mem
            have htu : t < u := Fin.lt_def.mpr (by omega)
            have hup : u < p := Fin.lt_def.mpr (by omega)
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, Or.inl ?_⟩
            · rw [← ht_eq]; intro h; exact absurd (σ.injective h) (ne_of_gt htu)
            · rw [← ht_eq]
              change dist (y t) (y u) < dist (y t) (y p)
              have h1 := hmono htu
              have h2 := hmono hup
              rw [Real.dist_eq, Real.dist_eq, abs_sub_comm, abs_sub_comm (y t) (y p),
                abs_of_pos (by linarith), abs_of_pos (by linarith)]
              linarith
          have hle : k + 1 ≤ (Finset.univ.filter (fun l =>
              l ≠ j ∧ (dist (x j) (x l) < dist (x j) (x (σ p)) ∨
                (dist (x j) (x l) = dist (x j) (x (σ p)) ∧ l < σ p)))).card := by
            calc k + 1 = (Lidx.image σ).card := by
                  rw [Finset.card_image_of_injOn (fun a _ b _ h => σ.injective h), hL_card]
              _ ≤ _ := Finset.card_le_card hsub
          exact absurd hch.2 (not_lt_of_ge (le_trans (Nat.le_succ k) hle))
      · have ht_hi : a + 2 * k + 2 ≤ t.1 := by
          by_cases h1 : a + k + 1 ≤ t.1
          · have := ht_not h1; omega
          · omega
        by_cases ht_inR : t.1 ≤ a + 3 * k + 2
        · have htR : t ∈ Ridx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_hi, ht_inR⟩
          let Rset := (Ridx.image σ).erase (σ t)
          have hsub : Rset ⊆ Finset.univ.filter (fun l =>
              l ≠ j ∧ (dist (x j) (x l) < dist (x j) (x (σ p)) ∨
                (dist (x j) (x l) = dist (x j) (x (σ p)) ∧ l < σ p))) := by
            intro l hl
            rcases Finset.mem_erase.mp hl with ⟨hlt, hlR⟩
            rcases Finset.mem_image.mp hlR with ⟨u, hu, rfl⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_eq ▸ hlt, Or.inl ?_⟩
            rw [← ht_eq]
            change dist (y t) (y u) < dist (y t) (y p)
            have hcross_tp : (k : ℝ) * δ < dist (y t) (y p) := by
              rw [dist_comm]; exact hcross p hp t (by
                simp only [Sidx, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_le]
                omega)
            linarith [hR_diam t htR u hu]
          have hRcard : Rset.card = k := by
            dsimp [Rset]
            rw [Finset.card_erase_of_mem (Finset.mem_image_of_mem σ htR),
              Finset.card_image_of_injOn (fun a _ b _ h => σ.injective h), hR_card]
            omega
          have hle : k ≤ (Finset.univ.filter (fun l =>
              l ≠ j ∧ (dist (x j) (x l) < dist (x j) (x (σ p)) ∨
                (dist (x j) (x l) = dist (x j) (x (σ p)) ∧ l < σ p)))).card := by
            rw [← hRcard]; exact Finset.card_le_card hsub
          exact absurd hch.2 (not_lt_of_ge hle)
        · have hsub : Ridx.image σ ⊆ Finset.univ.filter (fun l =>
              l ≠ j ∧ (dist (x j) (x l) < dist (x j) (x (σ p)) ∨
                (dist (x j) (x l) = dist (x j) (x (σ p)) ∧ l < σ p))) := by
            intro l hl
            rcases Finset.mem_image.mp hl with ⟨u, hu, rfl⟩
            have hu_mem := hu
            simp only [Ridx, Finset.mem_filter, Finset.mem_univ, true_and] at hu_mem
            have hpu : p < u := Fin.lt_def.mpr (by omega)
            have hut : u < t := Fin.lt_def.mpr (by omega)
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, Or.inl ?_⟩
            · rw [← ht_eq]; intro h; exact absurd (σ.injective h) (ne_of_lt hut)
            · rw [← ht_eq]
              change dist (y t) (y u) < dist (y t) (y p)
              have h1 := hmono hpu
              have h2 := hmono hut
              rw [Real.dist_eq, Real.dist_eq, abs_of_pos (by linarith), abs_of_pos (by linarith)]
              linarith
          have hle : k + 1 ≤ (Finset.univ.filter (fun l =>
              l ≠ j ∧ (dist (x j) (x l) < dist (x j) (x (σ p)) ∨
                (dist (x j) (x l) = dist (x j) (x (σ p)) ∧ l < σ p)))).card := by
            calc k + 1 = (Ridx.image σ).card := by
                  rw [Finset.card_image_of_injOn (fun a _ b _ h => σ.injective h), hR_card]
              _ ≤ _ := Finset.card_le_card hsub
          exact absurd hch.2 (not_lt_of_ge (le_trans (Nat.le_succ k) hle))

private noncomputable def expMeasure : Measure ℝ :=
  (volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun t => ENNReal.ofReal (Real.exp (-t)))

private lemma integral_pow_mul_exp_neg (m : ℕ) :
    (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ m * Real.exp (-t)) ∂volume) =
      (Nat.factorial m : ENNReal) := by
  let F : ℝ → ℝ := fun t =>
    -(∑ j ∈ Finset.range (m + 1), ((Nat.factorial m : ℝ) / (Nat.factorial j : ℝ)) * t ^ j) * Real.exp (-t)
  have hderiv : ∀ t : ℝ, HasDerivAt F (t ^ m * Real.exp (-t)) t := by
    intro t
    have hsum_deriv : HasDerivAt
        (fun s => ∑ j ∈ Finset.range (m + 1), ((Nat.factorial m : ℝ) / (Nat.factorial j : ℝ)) * s ^ j)
        (∑ j ∈ Finset.range (m + 1), ((Nat.factorial m : ℝ) / (Nat.factorial j : ℝ)) * ((j : ℝ) * t ^ (j - 1))) t := by
      apply HasDerivAt.fun_sum
      intro j _
      exact (hasDerivAt_pow j t).const_mul _
    have hshift :
        (∑ j ∈ Finset.range (m + 1), ((Nat.factorial m : ℝ) / (Nat.factorial j : ℝ)) * ((j : ℝ) * t ^ (j - 1))) =
          ∑ i ∈ Finset.range m, ((Nat.factorial m : ℝ) / (Nat.factorial i : ℝ)) * t ^ i := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hfac_ne : (Nat.factorial i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      have hi1_ne : ((i + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
      field_simp [hfac_ne, hi1_ne]
    have hsplit :
        (∑ j ∈ Finset.range (m + 1), ((Nat.factorial m : ℝ) / (Nat.factorial j : ℝ)) * t ^ j) =
          (∑ i ∈ Finset.range m, ((Nat.factorial m : ℝ) / (Nat.factorial i : ℝ)) * t ^ i) + t ^ m := by
      rw [Finset.sum_range_succ]
      have hm_ne : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      rw [div_self hm_ne, one_mul]
    have hF_deriv := (hsum_deriv.neg).mul ((hasDerivAt_id t).neg.exp)
    refine hF_deriv.congr_deriv ?_
    simp only [Pi.neg_apply, id_eq]
    rw [hshift, hsplit]
    ring
  have hF0 : F 0 = -(Nat.factorial m : ℝ) := by
    dsimp [F]
    rw [neg_zero, Real.exp_zero, mul_one]
    have hsum0 : (∑ j ∈ Finset.range (m + 1), ((Nat.factorial m : ℝ) / (Nat.factorial j : ℝ)) * (0 : ℝ) ^ j) =
        (Nat.factorial m : ℝ) := by
      rw [Finset.sum_range_succ']
      simp [Nat.factorial_zero]
    rw [hsum0]
  have hint_N : ∀ N : ℕ,
      (∫⁻ t in Set.Ioc (0 : ℝ) (N : ℝ), ENNReal.ofReal (t ^ m * Real.exp (-t)) ∂volume) =
        ENNReal.ofReal ((Nat.factorial m : ℝ) + F (N : ℝ)) := by
    intro N
    have hcont : Continuous (fun t : ℝ => t ^ m * Real.exp (-t)) := by continuity
    have hI : (∫ t in (0 : ℝ)..(N : ℝ), t ^ m * Real.exp (-t)) = (Nat.factorial m : ℝ) + F (N : ℝ) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
        (hcont.intervalIntegrable _ _), hF0]
      ring
    have hle : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    rw [intervalIntegral.integral_of_le hle] at hI
    have hnonneg : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) (N : ℝ))),
        0 ≤ t ^ m * Real.exp (-t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact mul_nonneg (pow_nonneg ht.1.le m) (Real.exp_pos _).le
    rw [← hI, ← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Ioc hnonneg]
  let g : ℕ → ℝ → ENNReal := fun N =>
    (Set.Ioc (0 : ℝ) (N : ℝ)).indicator (fun t => ENNReal.ofReal (t ^ m * Real.exp (-t)))
  have hg_meas : ∀ N, Measurable (g N) := fun N =>
    (ENNReal.continuous_ofReal.comp (by continuity)).measurable.indicator measurableSet_Ioc
  have hg_mono : Monotone g := by
    intro a b hab t
    by_cases ht : t ∈ Set.Ioc (0 : ℝ) (a : ℝ)
    · have ht' : t ∈ Set.Ioc (0 : ℝ) (b : ℝ) := ⟨ht.1, le_trans ht.2 (Nat.cast_le.mpr hab)⟩
      simp [g, ht, ht']
    · simp only [g, Set.indicator_of_notMem ht]
      exact bot_le
  have hg_sup : (⨆ N : ℕ, g N) =
      (Set.Ioi (0 : ℝ)).indicator (fun t => ENNReal.ofReal (t ^ m * Real.exp (-t))) := by
    funext t
    rw [iSup_apply]
    by_cases ht : 0 < t
    · obtain ⟨N, hN⟩ := exists_nat_ge t
      have hge : ENNReal.ofReal (t ^ m * Real.exp (-t)) ≤ ⨆ k : ℕ, g k t :=
        le_iSup_of_le N (by simp [g, Set.mem_Ioc, ht, hN])
      have hle : (⨆ k : ℕ, g k t) ≤ ENNReal.ofReal (t ^ m * Real.exp (-t)) := by
        refine iSup_le fun k => ?_
        by_cases hk : t ∈ Set.Ioc (0 : ℝ) (k : ℝ)
        · simp [g, hk]
        · simp [g, hk]
      rw [Set.indicator_of_mem (Set.mem_Ioi.mpr ht)]
      exact le_antisymm hle hge
    · have h0 : ∀ k : ℕ, g k t = 0 := fun k => by
        simp [g, Set.mem_Ioc, ht]
      rw [Set.indicator_of_notMem (mt Set.mem_Ioi.mp ht)]
      simp [h0]
  have hIoi_eq :
      (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ m * Real.exp (-t)) ∂volume) =
        ⨆ N : ℕ, ENNReal.ofReal ((Nat.factorial m : ℝ) + F (N : ℝ)) := by
    rw [← lintegral_indicator measurableSet_Ioi, ← hg_sup]
    simp_rw [iSup_apply]
    rw [lintegral_iSup hg_meas hg_mono]
    refine iSup_congr fun N => ?_
    dsimp only [g]
    rw [lintegral_indicator measurableSet_Ioc, hint_N N]
  have htend_F : Tendsto (fun N : ℕ => F (N : ℝ)) atTop (𝓝 0) := by
    have hsum_tend : Tendsto
        (fun t : ℝ => -(∑ j ∈ Finset.range (m + 1),
          ((Nat.factorial m : ℝ) / (Nat.factorial j : ℝ)) * (t ^ j * Real.exp (-t))))
        atTop (𝓝 0) := by
      have hzero : (0 : ℝ) = -(∑ _j ∈ Finset.range (m + 1),
          ((Nat.factorial m : ℝ) / (Nat.factorial _j : ℝ)) * (0 : ℝ)) := by
        simp
      rw [hzero]
      refine Tendsto.neg (tendsto_finsetSum _ fun j _ => ?_)
      simpa [mul_zero] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).const_mul
        ((Nat.factorial m : ℝ) / (Nat.factorial j : ℝ))
    have hF_eq : ∀ t : ℝ, F t =
        -(∑ j ∈ Finset.range (m + 1),
          ((Nat.factorial m : ℝ) / (Nat.factorial j : ℝ)) * (t ^ j * Real.exp (-t))) := by
      intro t
      dsimp [F]
      rw [neg_mul, Finset.sum_mul]
      refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ => mul_assoc _ _ _)
    simp_rw [hF_eq]
    exact hsum_tend.comp tendsto_natCast_atTop_atTop
  have htend_meas : Tendsto (fun N : ℕ => ENNReal.ofReal ((Nat.factorial m : ℝ) + F (N : ℝ)))
      atTop (𝓝 (Nat.factorial m : ENNReal)) := by
    have h1 : Tendsto (fun N : ℕ => (Nat.factorial m : ℝ) + F (N : ℝ)) atTop (𝓝 (Nat.factorial m : ℝ)) := by
      simpa using (tendsto_const_nhds.add htend_F)
    rw [← ENNReal.ofReal_natCast (Nat.factorial m)]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1
  have hmono_meas : Monotone (fun N : ℕ => ENNReal.ofReal ((Nat.factorial m : ℝ) + F (N : ℝ))) := by
    intro a b hab
    dsimp only
    rw [← hint_N a, ← hint_N b]
    exact lintegral_mono_set (Set.Ioc_subset_Ioc_right (Nat.cast_le.mpr hab))
  rw [hIoi_eq]
  exact tendsto_nhds_unique (tendsto_atTop_iSup hmono_meas) htend_meas

private lemma expMeasure_univ : expMeasure Set.univ = 1 := by
  have h := integral_pow_mul_exp_neg 0
  simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one] at h
  dsimp [expMeasure]
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact h

private lemma expMeasure_isProbabilityMeasure : IsProbabilityMeasure expMeasure :=
  ⟨expMeasure_univ⟩

private lemma expMeasure_Iic {c : ℝ} (hc : 0 ≤ c) :
    expMeasure (Set.Iic c) = ENNReal.ofReal (1 - Real.exp (-c)) := by
  dsimp [expMeasure]
  rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  have hinter : Set.Iic c ∩ Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) c := by
    ext t; simp [Set.mem_Ioc, Set.mem_Iic, Set.mem_Ioi, and_comm]
  rw [hinter]
  have hcont : Continuous (fun t : ℝ => Real.exp (-t)) := by continuity
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => -Real.exp (-s)) (Real.exp (-t)) t := by
    intro t
    refine (hasDerivAt_id t).neg.exp.neg.congr_deriv ?_
    simp only [Pi.neg_apply, id_eq, mul_neg, mul_one, neg_neg]
  have hI : (∫ t in (0 : ℝ)..c, Real.exp (-t)) = 1 - Real.exp (-c) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
      (hcont.intervalIntegrable _ _)]
    simp only [neg_zero, Real.exp_zero]; ring
  rw [intervalIntegral.integral_of_le hc] at hI
  have hnonneg : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) c)), 0 ≤ Real.exp (-t) :=
    Filter.Eventually.of_forall fun t => (Real.exp_pos _).le
  rw [← hI, ← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Ioc hnonneg]

private lemma expMeasure_Ioi {c : ℝ} (hc : 0 ≤ c) :
    expMeasure (Set.Ioi c) = ENNReal.ofReal (Real.exp (-c)) := by
  have := expMeasure_isProbabilityMeasure
  have hcompl : Set.Ioi c = (Set.Iic c)ᶜ := by
    ext t; simp [Set.mem_Ioi]
  rw [hcompl, measure_compl measurableSet_Iic (measure_ne_top _ _), expMeasure_univ, expMeasure_Iic hc]
  have h1 : Real.exp (-c) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h2 : 0 ≤ 1 - Real.exp (-c) := by linarith
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ h2]
  congr 1; ring

private lemma unitSamples_coord_isProbabilityMeasure :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  constructor
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

private lemma unitSamples_isProbabilityMeasure (n : ℕ) :
    IsProbabilityMeasure (OMA.S_mo_488583.unitSamples n) := by
  have := unitSamples_coord_isProbabilityMeasure
  dsimp [OMA.S_mo_488583.unitSamples]
  infer_instance

private lemma blockGapGood_hasClique {n k r : ℕ} (hk : 0 < k)
    (hr : (r + 1) * (3 * (k + 1)) ≤ n)
    (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ)
    (hpos : ∀ t : Fin (n + 1), 0 < gap (x ∘ σ) t)
    (hbg : blockGapGood k r (gap (x ∘ σ))) :
    OMA.S_mo_488583.HasCliqueComponent x k := by
  have hmono : StrictMono (x ∘ σ) := ((gap_pos_iff (x ∘ σ)).mp hpos).2
  let B := 3 * (k + 1)
  let a := r * B
  have hr' : a + 3 * k + 3 ≤ n := by
    dsimp [a, B]
    rw [Nat.add_mul, Nat.one_mul] at hr
    omega
  let Ssmall : Finset (Fin (n + 1)) := Finset.univ.filter (fun t =>
    (a + 1 ≤ t.1 ∧ t.1 ≤ a + k) ∨
    (a + k + 2 ≤ t.1 ∧ t.1 ≤ a + 2 * k + 1) ∨
    (a + 2 * k + 3 ≤ t.1 ∧ t.1 ≤ a + 3 * k + 2))
  have ha_lt : a + 1 < n + 1 := by omega
  have hne : Ssmall.Nonempty := by
    refine ⟨⟨a + 1, ha_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨le_rfl, by dsimp; omega⟩⟩⟩
  let δ := Ssmall.sup' hne (gap (x ∘ σ))
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := Finset.exists_mem_eq_sup' hne (gap (x ∘ σ))
  have hδ : 0 < δ := by dsimp [δ]; rw [ht₀_eq]; exact hpos t₀
  refine sorted_block_hasClique hk hr σ x hmono hδ ?_ ?_ ?_
  · intro t ht
    exact Finset.le_sup' (gap (x ∘ σ)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
  · intro t ht
    have ht₀_cond := (Finset.mem_filter.mp ht₀_mem).2
    dsimp [δ]; rw [ht₀_eq]
    exact hbg t₀ ht₀_cond t (Or.inl ht)
  · intro t ht
    have ht₀_cond := (Finset.mem_filter.mp ht₀_mem).2
    dsimp [δ]; rw [ht₀_eq]
    exact hbg t₀ ht₀_cond t (Or.inr ht)

private lemma lintegral_pi_withDensity (m : ℕ) (w : ℝ → ENNReal) (hw : Measurable w)
    [SigmaFinite (volume.withDensity w)] (f : (Fin m → ℝ) → ENNReal) (hf : Measurable f) :
    (∫⁻ x, f x ∂(Measure.pi fun _ : Fin m => volume.withDensity w)) =
      ∫⁻ x, f x * ∏ i : Fin m, w (x i) ∂(Measure.pi fun _ : Fin m => volume) := by
  induction m with
  | zero =>
    have : Unique (Fin 0 → ℝ) := inferInstance
    rw [lintegral_unique, lintegral_unique]
    have h_univ_eq : (Set.univ : Set (Fin 0 → ℝ)) =
        Set.univ.pi (fun _ : Fin 0 => (Set.univ : Set ℝ)) := by
      ext x; simp
    have h1 : (Measure.pi fun _ : Fin 0 => volume.withDensity w) Set.univ = 1 := by
      rw [h_univ_eq,
        Measure.pi_pi (fun _ : Fin 0 => (volume : Measure ℝ).withDensity w)
          (fun _ : Fin 0 => (Set.univ : Set ℝ))]
      simp
    have h2 : (Measure.pi fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = 1 := by
      rw [h_univ_eq,
        Measure.pi_pi (fun _ : Fin 0 => (volume : Measure ℝ))
          (fun _ : Fin 0 => (Set.univ : Set ℝ))]
      simp
    simp [h1, h2]
  | succ m ih =>
    let ν := volume.withDensity w
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have mp_ν : MeasurePreserving e (Measure.pi fun _ : Fin (m + 1) => ν)
        (ν.prod (Measure.pi fun _ : Fin m => ν)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ν) 0
    have mp_vol : MeasurePreserving e (Measure.pi fun _ : Fin (m + 1) => volume)
        (volume.prod (Measure.pi fun _ : Fin m => volume)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => volume) 0
    have he_symm : ∀ p : ℝ × (Fin m → ℝ), e.symm p = Fin.cons (α := fun _ => ℝ) p.1 p.2 := by
      intro p; ext i
      refine Fin.cases ?_ ?_ i <;> simp [e]
    have hcons_meas : Measurable (fun p : ℝ × (Fin m → ℝ) => Fin.cons (α := fun _ => ℝ) p.1 p.2) := by
      rw [show (fun p : ℝ × (Fin m → ℝ) => Fin.cons (α := fun _ => ℝ) p.1 p.2) = e.symm from
        funext fun p => (he_symm p).symm]
      exact e.symm.measurable
    rw [← mp_ν.symm.lintegral_comp hf]
    have hf_prod : Measurable (fun p : ℝ × (Fin m → ℝ) => f (Fin.cons (α := fun _ => ℝ) p.1 p.2)) :=
      hf.comp hcons_meas
    simp_rw [he_symm]
    rw [lintegral_prod _ hf_prod.aemeasurable]
    have h_inner : ∀ t : ℝ,
        (∫⁻ y : Fin m → ℝ, f (Fin.cons (α := fun _ => ℝ) t y) ∂(Measure.pi fun _ : Fin m => ν)) =
          ∫⁻ y : Fin m → ℝ, f (Fin.cons (α := fun _ => ℝ) t y) * ∏ i : Fin m, w (y i)
            ∂(Measure.pi fun _ : Fin m => volume) := by
      intro t
      have ht_meas : Measurable (fun y : Fin m → ℝ => f (Fin.cons (α := fun _ => ℝ) t y)) :=
        hf_prod.comp (measurable_const.prodMk measurable_id)
      exact ih (fun y => f (Fin.cons (α := fun _ => ℝ) t y)) ht_meas
    simp_rw [h_inner]
    let H : ℝ → ENNReal := fun t =>
      ∫⁻ y : Fin m → ℝ, f (Fin.cons (α := fun _ => ℝ) t y) * ∏ i : Fin m, w (y i)
        ∂(Measure.pi fun _ : Fin m => volume)
    have hH_meas : Measurable H := by
      refine Measurable.lintegral_prod_right'
        (f := fun p : ℝ × (Fin m → ℝ) =>
          f (Fin.cons (α := fun _ => ℝ) p.1 p.2) * ∏ i : Fin m, w (p.2 i)) ?_
      exact hf_prod.mul (Finset.measurable_prod _ fun i _ =>
        hw.comp ((continuous_apply i : Continuous fun y : Fin m → ℝ => y i).measurable.comp measurable_snd))
    have hmul : ∀ t : ℝ, H t * w t =
        ∫⁻ y : Fin m → ℝ, f (Fin.cons (α := fun _ => ℝ) t y) *
            ∏ i : Fin (m + 1), w (Fin.cons (α := fun _ => ℝ) t y i)
          ∂(Measure.pi fun _ : Fin m => volume) := by
      intro t
      calc H t * w t
          = ∫⁻ y : Fin m → ℝ,
              (f (Fin.cons (α := fun _ => ℝ) t y) * ∏ i : Fin m, w (y i)) * w t
            ∂(Measure.pi fun _ : Fin m => volume) :=
            (lintegral_mul_const (w t) ((hf_prod.comp (measurable_const.prodMk measurable_id)).mul
              (Finset.measurable_prod _ fun i _ =>
                hw.comp (continuous_apply i : Continuous fun y : Fin m → ℝ => y i).measurable))).symm
        _ = ∫⁻ y : Fin m → ℝ, f (Fin.cons (α := fun _ => ℝ) t y) *
              ∏ i : Fin (m + 1), w (Fin.cons (α := fun _ => ℝ) t y i)
            ∂(Measure.pi fun _ : Fin m => volume) := by
            refine lintegral_congr fun y => ?_
            rw [Fin.prod_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ]
            ring
    have hmul_step :
        (∫⁻ t, H t ∂ν) =
          ∫⁻ t,
            ∫⁻ y : Fin m → ℝ, f (Fin.cons (α := fun _ => ℝ) t y) *
                ∏ i : Fin (m + 1), w (Fin.cons (α := fun _ => ℝ) t y i)
              ∂(Measure.pi fun _ : Fin m => volume) ∂volume := by
      rw [lintegral_withDensity_eq_lintegral_mul _ hw hH_meas]
      refine lintegral_congr fun t => ?_
      first | exact hmul t | (rw [mul_comm]; exact hmul t)
    change ∫⁻ t, H t ∂ν = _
    rw [hmul_step]
    have hprod_meas : Measurable (fun p : ℝ × (Fin m → ℝ) =>
        f (Fin.cons (α := fun _ => ℝ) p.1 p.2) *
          ∏ i : Fin (m + 1), w (Fin.cons (α := fun _ => ℝ) p.1 p.2 i)) :=
      hf_prod.mul (Finset.measurable_prod _ fun i _ =>
        (hw.comp (continuous_apply i : Continuous fun x : Fin (m + 1) → ℝ => x i).measurable).comp
          hcons_meas)
    rw [← lintegral_prod _ hprod_meas.aemeasurable]
    have hvol := mp_vol.symm.lintegral_comp
      (f := fun x : Fin (m + 1) → ℝ => f x * ∏ i : Fin (m + 1), w (x i))
      (hf.mul (Finset.measurable_prod (Finset.univ : Finset (Fin (m + 1))) fun i _ =>
        hw.comp (continuous_apply i : Continuous fun x : Fin (m + 1) → ℝ => x i).measurable))
    simp_rw [he_symm] at hvol
    exact hvol

private lemma lintegral_mul_left_volume {c : ℝ} (hc : 0 < c)
    (f : ℝ → ENNReal) (hf : Measurable f) :
    (∫⁻ x : ℝ, f x ∂volume) = ENNReal.ofReal c * ∫⁻ y : ℝ, f (c * y) ∂volume := by
  have hmeas_mul : Measurable (fun y : ℝ => c * y) := (continuous_const_mul c).measurable
  have hmap : Measure.map (fun y : ℝ => c * y) volume = ENNReal.ofReal c⁻¹ • volume := by
    ext s hs
    rw [Measure.map_apply hmeas_mul hs, Measure.smul_apply, smul_eq_mul]
    have hpre : (fun y : ℝ => c * y) ⁻¹' s = c⁻¹ • s := by
      ext y
      rw [Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hc.ne'), inv_inv,
        smul_eq_mul]
    rw [hpre, Measure.addHaar_smul, Module.finrank_self, pow_one, abs_of_pos (inv_pos.mpr hc)]
  have hlin : (∫⁻ y : ℝ, f (c * y) ∂volume) =
      ∫⁻ x : ℝ, f x ∂(Measure.map (fun y : ℝ => c * y) volume) :=
    (lintegral_map hf hmeas_mul).symm
  rw [hlin, hmap, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul]

private lemma lintegral_pi_smul_volume (m : ℕ) {c : ℝ} (hc : 0 < c)
    (f : (Fin m → ℝ) → ENNReal) (hf : Measurable f) :
    (∫⁻ u : Fin m → ℝ, f u ∂(Measure.pi fun _ : Fin m => volume)) =
      ENNReal.ofReal (c ^ m) * ∫⁻ d : Fin m → ℝ, f (fun i => c * d i)
        ∂(Measure.pi fun _ : Fin m => volume) := by
  induction m with
  | zero =>
    have : Unique (Fin 0 → ℝ) := inferInstance
    simp only [pow_zero, ENNReal.ofReal_one, one_mul]
    congr 1; funext d; congr 1; funext i; exact Fin.elim0 i
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have mp_vol : MeasurePreserving e (Measure.pi fun _ : Fin (m + 1) => volume)
        (volume.prod (Measure.pi fun _ : Fin m => volume)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => volume) 0
    have he_symm : ∀ p : ℝ × (Fin m → ℝ), e.symm p = Fin.cons (α := fun _ => ℝ) p.1 p.2 := by
      intro p; ext i
      refine Fin.cases ?_ ?_ i <;> simp [e]
    have hcons_meas : Measurable (fun p : ℝ × (Fin m → ℝ) => Fin.cons (α := fun _ => ℝ) p.1 p.2) := by
      rw [show (fun p : ℝ × (Fin m → ℝ) => Fin.cons (α := fun _ => ℝ) p.1 p.2) = e.symm from
        funext fun p => (he_symm p).symm]
      exact e.symm.measurable
    have hf_prod : Measurable (fun p : ℝ × (Fin m → ℝ) => f (Fin.cons (α := fun _ => ℝ) p.1 p.2)) :=
      hf.comp hcons_meas
    rw [← mp_vol.symm.lintegral_comp hf]
    simp_rw [he_symm]
    rw [lintegral_prod _ hf_prod.aemeasurable]
    have h_inner : ∀ t : ℝ,
        (∫⁻ u' : Fin m → ℝ, f (Fin.cons (α := fun _ => ℝ) t u') ∂(Measure.pi fun _ : Fin m => volume)) =
          ENNReal.ofReal (c ^ m) *
            ∫⁻ d' : Fin m → ℝ, f (Fin.cons (α := fun _ => ℝ) t (fun j => c * d' j))
              ∂(Measure.pi fun _ : Fin m => volume) := by
      intro t
      exact ih (fun u' => f (Fin.cons (α := fun _ => ℝ) t u'))
        (hf_prod.comp (measurable_const.prodMk measurable_id))
    have hscaled_prod_meas : Measurable (fun p : ℝ × (Fin m → ℝ) =>
        f (Fin.cons (α := fun _ => ℝ) p.1 (fun j => c * p.2 j))) :=
      hf_prod.comp (measurable_fst.prodMk (measurable_pi_lambda _ fun j =>
        (continuous_const_mul c).measurable.comp
          ((continuous_apply j : Continuous fun x : Fin m → ℝ => x j).measurable.comp measurable_snd)))
    simp_rw [h_inner]
    rw [lintegral_const_mul _ (Measurable.lintegral_prod_right'
      (f := fun p : ℝ × (Fin m → ℝ) =>
        f (Fin.cons (α := fun _ => ℝ) p.1 (fun j => c * p.2 j))) hscaled_prod_meas)]
    rw [lintegral_mul_left_volume hc _ (Measurable.lintegral_prod_right'
      (f := fun p : ℝ × (Fin m → ℝ) =>
        f (Fin.cons (α := fun _ => ℝ) p.1 (fun j => c * p.2 j))) hscaled_prod_meas)]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hc.le m), ← pow_succ]
    congr 1
    dsimp only
    have hsmul_pi : Measurable (fun u : Fin (m + 1) → ℝ => fun i : Fin (m + 1) => c * u i) :=
      measurable_pi_lambda _ fun i => (continuous_const_mul c).measurable.comp (continuous_apply i).measurable
    have hf_prod2 : Measurable (fun p : ℝ × (Fin m → ℝ) =>
        f (fun i => c * Fin.cons (α := fun _ => ℝ) p.1 p.2 i)) :=
      (hf.comp hsmul_pi).comp hcons_meas
    have heq_cons : ∀ (t : ℝ) (d' : Fin m → ℝ),
        Fin.cons (α := fun _ => ℝ) (c * t) (fun j => c * d' j) =
          fun i => c * Fin.cons (α := fun _ => ℝ) t d' i := by
      intro t d'; ext i
      refine Fin.cases ?_ ?_ i <;> simp
    simp_rw [heq_cons]
    rw [← lintegral_prod _ hf_prod2.aemeasurable]
    have hvol := mp_vol.symm.lintegral_comp (hf.comp hsmul_pi)
    simp_rw [he_symm] at hvol
    simpa [Function.comp_apply] using hvol

private def cumsum {n : ℕ} (d : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ j : Fin n, if j.1 ≤ i.1 then d j else 0

private lemma measurable_cumsum (n : ℕ) : Measurable (cumsum (n := n)) := by
  refine measurable_pi_lambda _ fun i => ?_
  refine Finset.measurable_sum _ fun j _ => ?_
  by_cases hij : j.1 ≤ i.1
  · simp [hij, (continuous_apply j).measurable]
  · simp [hij]

private lemma cumsum_snoc {m : ℕ} (d' : Fin m → ℝ) (dlast : ℝ) :
    cumsum (Fin.snoc d' dlast) = Fin.snoc (cumsum d') (dlast + ∑ j : Fin m, d' j) := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [cumsum, Fin.snoc_last, Fin.val_last]
    have hall : ∀ t : Fin (m + 1), t.1 ≤ m := fun t => Nat.le_of_lt_succ t.isLt
    simp only [hall, ↓reduceIte, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    ring
  · simp only [cumsum, Fin.snoc_castSucc, Fin.val_castSucc, Fin.sum_univ_castSucc, Fin.val_last]
    have hfalse : ¬ (m ≤ j.1) := not_le.mpr j.isLt
    simp [hfalse]

private lemma gap_cumsum {n : ℕ} (d : Fin n → ℝ) :
    gap (cumsum d) = Fin.snoc d (1 - ∑ j : Fin n, d j) := by
  cases n with
  | zero =>
    ext t
    have htl : t = Fin.last 0 :=
      Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ t.isLt))
    rw [htl, Fin.snoc_last]
    simp [gap]
  | succ m =>
    ext t
    refine Fin.lastCases ?_ (fun j => ?_) t
    · simp only [gap, Fin.val_last, Nat.succ_ne_zero, ↓reduceDIte, lt_self_iff_false,
        Fin.snoc_last]
      congr 1
      dsimp [cumsum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : j.1 ≤ m := Nat.le_of_lt_succ j.isLt
      simp [hj]
    · simp only [Fin.snoc_castSucc]
      by_cases hj0 : j.1 = 0
      · have hj_eq : j = 0 := Fin.ext hj0
        subst hj_eq
        simp only [gap, Fin.val_castSucc, Fin.val_zero, ↓reduceDIte, Nat.succ_pos, cumsum]
        rw [Finset.sum_eq_single 0]
        · simp
        · intro b _ hb
          have hb0 : ¬ (b.1 ≤ 0) := fun h => hb (Fin.ext (Nat.eq_zero_of_le_zero h))
          simp [hb0]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hne0 : (j : Fin (m + 1)).1 ≠ 0 := hj0
        have hlt : (j : Fin (m + 1)).1 < m + 1 := j.isLt
        simp only [gap, Fin.val_castSucc, hne0, ↓reduceDIte, hlt, cumsum]
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
        · have hj2 : ¬ (j.1 ≤ j.1 - 1) := by omega
          simp [hj2]
        · intro b _ hb
          by_cases h1 : b.1 ≤ j.1
          · have h2 : b.1 ≤ j.1 - 1 := by
              by_contra hnot
              exact hb (Fin.ext (by omega))
            simp [h1, h2]
          · have h2 : ¬ (b.1 ≤ j.1 - 1) := by omega
            simp [h1, h2]
        · intro h; exact absurd (Finset.mem_univ _) h

private lemma lintegral_cumsum (n : ℕ) (g : (Fin n → ℝ) → ENNReal) (hg : Measurable g) :
    (∫⁻ x : Fin n → ℝ, g x ∂(Measure.pi fun _ : Fin n => volume)) =
      ∫⁻ d : Fin n → ℝ, g (cumsum d) ∂(Measure.pi fun _ : Fin n => volume) := by
  induction n with
  | zero =>
    have : Unique (Fin 0 → ℝ) := inferInstance
    congr 1; funext d; congr 1; funext i; exact Fin.elim0 i
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m)
    have mp_vol : MeasurePreserving e (Measure.pi fun _ : Fin (m + 1) => volume)
        (volume.prod (Measure.pi fun _ : Fin m => volume)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => volume) (Fin.last m)
    have he_symm : ∀ p : ℝ × (Fin m → ℝ), e.symm p = Fin.snoc (α := fun _ => ℝ) p.2 p.1 := by
      intro p; ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [e]
      · simp [e, ← Fin.succAbove_last]
    have hsnoc_meas : Measurable (fun p : ℝ × (Fin m → ℝ) => Fin.snoc (α := fun _ => ℝ) p.2 p.1) := by
      rw [show (fun p : ℝ × (Fin m → ℝ) => Fin.snoc (α := fun _ => ℝ) p.2 p.1) = e.symm from
        funext fun p => (he_symm p).symm]
      exact e.symm.measurable
    have hg_prod : Measurable (fun p : ℝ × (Fin m → ℝ) => g (Fin.snoc (α := fun _ => ℝ) p.2 p.1)) :=
      hg.comp hsnoc_meas
    have hgc_prod : Measurable (fun p : ℝ × (Fin m → ℝ) =>
        g (cumsum (Fin.snoc (α := fun _ => ℝ) p.2 p.1))) :=
      (hg.comp (measurable_cumsum (m + 1))).comp hsnoc_meas
    have hc_eq : (∫⁻ d : Fin (m + 1) → ℝ, g (cumsum d) ∂(Measure.pi fun _ : Fin (m + 1) => volume)) =
        ∫⁻ p : ℝ × (Fin m → ℝ), g (Fin.snoc (α := fun _ => ℝ) (cumsum p.2) (p.1 + ∑ j : Fin m, p.2 j))
          ∂(volume.prod (Measure.pi fun _ : Fin m => volume)) := by
      have hmp := (mp_vol.symm.lintegral_comp (hg.comp (measurable_cumsum (m + 1)))).symm
      simpa [he_symm, cumsum_snoc] using hmp
    have hgc_prod' : Measurable (fun p : ℝ × (Fin m → ℝ) =>
        g (Fin.snoc (α := fun _ => ℝ) (cumsum p.2) (p.1 + ∑ j : Fin m, p.2 j))) := by
      simpa only [cumsum_snoc] using hgc_prod
    rw [← mp_vol.symm.lintegral_comp hg, hc_eq]
    simp_rw [he_symm]
    rw [lintegral_prod_symm _ hgc_prod'.aemeasurable]
    have hshift : ∀ d' : Fin m → ℝ,
        (∫⁻ dlast : ℝ, g (Fin.snoc (cumsum d') (dlast + ∑ j : Fin m, d' j)) ∂volume) =
          ∫⁻ xlast : ℝ, g (Fin.snoc (cumsum d') xlast) ∂volume := by
      intro d'
      exact lintegral_add_right_eq_self
        (fun xlast => g (Fin.snoc (cumsum d') xlast)) (∑ j : Fin m, d' j)
    simp_rw [hshift]
    have hgc2_prod : Measurable (fun p : (Fin m → ℝ) × ℝ => g (Fin.snoc (α := fun _ => ℝ) (cumsum p.1) p.2)) :=
      hg_prod.comp (measurable_snd.prodMk ((measurable_cumsum m).comp measurable_fst))
    rw [lintegral_lintegral_swap
      (f := fun d' xlast => g (Fin.snoc (α := fun _ => ℝ) (cumsum d') xlast))
      hgc2_prod.aemeasurable]
    have h_inner : ∀ xlast : ℝ,
        (∫⁻ d' : Fin m → ℝ, g (Fin.snoc (cumsum d') xlast) ∂(Measure.pi fun _ : Fin m => volume)) =
          ∫⁻ x' : Fin m → ℝ, g (Fin.snoc x' xlast) ∂(Measure.pi fun _ : Fin m => volume) := by
      intro xlast
      have hx_meas : Measurable (fun x' : Fin m → ℝ => g (Fin.snoc x' xlast)) :=
        hg_prod.comp (measurable_const.prodMk measurable_id)
      exact (ih (fun x' => g (Fin.snoc x' xlast)) hx_meas).symm
    simp_rw [h_inner]
    exact lintegral_prod
      (μ := (volume : Measure ℝ))
      (ν := Measure.pi fun _ : Fin m => (volume : Measure ℝ))
      (fun p : ℝ × (Fin m → ℝ) => g (Fin.snoc (α := fun _ => ℝ) p.2 p.1))
      hg_prod.aemeasurable

private lemma gap_pos_mem_Icc {n : ℕ} {x : Fin n → ℝ} (hpos : ∀ t : Fin (n + 1), 0 < gap x t) :
    ∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1 := by
  intro i
  have hbd := ((gap_pos_iff x).mp hpos).1 i
  exact ⟨hbd.1.le, hbd.2.le⟩

private lemma measurable_gap (n : ℕ) : Measurable (gap (n := n)) := by
  refine measurable_pi_lambda _ fun t => ?_
  by_cases ht0 : t.1 = 0
  · by_cases hn : 0 < n
    · rw [show (fun c : Fin n → ℝ => gap c t) = fun c => c ⟨0, hn⟩ from
        funext fun c => by dsimp [gap]; rw [dif_pos ht0, dif_pos hn]]
      exact (continuous_apply (⟨0, hn⟩ : Fin n)).measurable
    · rw [show (fun c : Fin n → ℝ => gap c t) = fun _ => (1 : ℝ) from
        funext fun c => by dsimp [gap]; rw [dif_pos ht0, dif_neg hn]]
      exact measurable_const
  · by_cases htn : t.1 < n
    · rw [show (fun c : Fin n → ℝ => gap c t) =
          (fun c => c ⟨t.1, htn⟩) -
            (fun c => c ⟨t.1 - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero ht0) Nat.one_pos) htn⟩) from
        funext fun c => by dsimp [gap]; rw [dif_neg ht0, dif_pos htn]]
      exact ((continuous_apply (⟨t.1, htn⟩ : Fin n)).measurable).sub
        ((continuous_apply (⟨t.1 - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero ht0) Nat.one_pos) htn⟩ : Fin n)).measurable)
    · rw [show (fun c : Fin n → ℝ => gap c t) =
          (fun _ => (1 : ℝ)) -
            (fun c => c ⟨n - 1, Nat.sub_lt (by have := t.2; omega) Nat.one_pos⟩) from
        funext fun c => by dsimp [gap]; rw [dif_neg ht0, dif_neg htn]]
      exact measurable_const.sub
        ((continuous_apply (⟨n - 1, Nat.sub_lt (by have := t.2; omega) Nat.one_pos⟩ : Fin n)).measurable)

private lemma renyi_simplex_eq (n : ℕ) (A : Set (Fin (n + 1) → ℝ)) (hA : MeasurableSet A)
    (hscale : ∀ c : ℝ, 0 < c → ∀ u : Fin (n + 1) → ℝ, (fun t => c * u t) ∈ A ↔ u ∈ A) :
    (Measure.pi fun _ : Fin (n + 1) => expMeasure) A =
      (Nat.factorial n : ENNReal) * (OMA.S_mo_488583.unitSamples n)
        {x : Fin n → ℝ | (∀ t : Fin (n + 1), 0 < gap x t) ∧ gap x ∈ A} := by
  classical
  have := expMeasure_isProbabilityMeasure
  have := unitSamples_coord_isProbabilityMeasure
  let w_exp : ℝ → ENNReal :=
    (Set.Ioi (0 : ℝ)).indicator (fun t => ENNReal.ofReal (Real.exp (-t)))
  have hw_exp : Measurable w_exp :=
    (ENNReal.continuous_ofReal.comp (by continuity)).measurable.indicator measurableSet_Ioi
  have hexp_eq : expMeasure = volume.withDensity w_exp := by
    ext s hs
    dsimp [expMeasure]
    rw [withDensity_apply _ hs, withDensity_apply _ hs,
      ← lintegral_indicator hs, ← lintegral_indicator measurableSet_Ioi,
      ← lintegral_indicator hs]
    refine lintegral_congr fun t => ?_
    by_cases h1 : t ∈ s <;> by_cases h2 : t ∈ Set.Ioi (0 : ℝ) <;> simp [w_exp, h1, h2]
  have : IsProbabilityMeasure (volume.withDensity w_exp) :=
    hexp_eq ▸ expMeasure_isProbabilityMeasure
  have hL : (Measure.pi fun _ : Fin (n + 1) => expMeasure) A =
      ∫⁻ u : Fin (n + 1) → ℝ,
        A.indicator (fun u => ∏ t : Fin (n + 1), w_exp (u t)) u
        ∂(Measure.pi fun _ : Fin (n + 1) => volume) := by
    rw [← lintegral_indicator_one hA, hexp_eq]
    simpa [Set.indicator_apply] using
      lintegral_pi_withDensity (n + 1) w_exp hw_exp (A.indicator 1) (measurable_const.indicator hA)
  have hL2 : (Measure.pi fun _ : Fin (n + 1) => expMeasure) A =
      ∫⁻ u : Fin (n + 1) → ℝ,
        (if (∀ t : Fin (n + 1), 0 < u t) ∧ u ∈ A
         then ENNReal.ofReal (Real.exp (-∑ t : Fin (n + 1), u t)) else 0)
        ∂(Measure.pi fun _ : Fin (n + 1) => volume) := by
    rw [hL]
    refine lintegral_congr fun u => ?_
    by_cases hu : ∀ t : Fin (n + 1), 0 < u t
    · by_cases huA : u ∈ A
      · rw [Set.indicator_of_mem huA, if_pos ⟨hu, huA⟩]
        have hw_pos : ∀ t : Fin (n + 1), w_exp (u t) = ENNReal.ofReal (Real.exp (-u t)) :=
          fun t => Set.indicator_of_mem (hu t) _
        simp_rw [hw_pos]
        rw [← ENNReal.ofReal_prod_of_nonneg (fun t _ => (Real.exp_pos _).le)]
        congr 1
        rw [← Real.exp_sum, Finset.sum_neg_distrib]
      · rw [Set.indicator_of_notMem huA, if_neg (fun h => huA h.2)]
    · obtain ⟨t₀, ht₀⟩ := not_forall.mp hu
      have hw0 : w_exp (u t₀) = 0 := Set.indicator_of_notMem ht₀ _
      have hprod0 : (∏ t : Fin (n + 1), w_exp (u t)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ t₀) hw0
      rw [if_neg (fun h => hu h.1)]
      by_cases huA : u ∈ A
      · rw [Set.indicator_of_mem huA, hprod0]
      · rw [Set.indicator_of_notMem huA]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
  have mp_vol : MeasurePreserving e (Measure.pi fun _ : Fin (n + 1) => volume)
      (volume.prod (Measure.pi fun _ : Fin n => volume)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => volume) (Fin.last n)
  have he_symm : ∀ p : ℝ × (Fin n → ℝ), e.symm p = Fin.snoc (α := fun _ => ℝ) p.2 p.1 := by
    intro p; ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [e]
    · simp [e, ← Fin.succAbove_last]
  have hsnoc_meas : Measurable (fun p : ℝ × (Fin n → ℝ) => Fin.snoc (α := fun _ => ℝ) p.2 p.1) := by
    rw [show (fun p : ℝ × (Fin n → ℝ) => Fin.snoc (α := fun _ => ℝ) p.2 p.1) = e.symm from
      funext fun p => (he_symm p).symm]
    exact e.symm.measurable
  have hpos_set : MeasurableSet {u : Fin (n + 1) → ℝ | ∀ t : Fin (n + 1), 0 < u t} := by
    have : {u : Fin (n + 1) → ℝ | ∀ t : Fin (n + 1), 0 < u t} =
        ⋂ t : Fin (n + 1), (fun u : Fin (n + 1) → ℝ => u t) ⁻¹' Set.Ioi 0 := by
      ext u; simp
    rw [this]
    exact MeasurableSet.iInter fun t => measurableSet_Ioi.preimage (continuous_apply t).measurable
  let F_u : (Fin (n + 1) → ℝ) → ENNReal := fun u =>
    if (∀ t : Fin (n + 1), 0 < u t) ∧ u ∈ A
    then ENNReal.ofReal (Real.exp (-∑ t : Fin (n + 1), u t)) else 0
  have hF_u_meas : Measurable F_u := by
    refine Measurable.ite (hpos_set.inter hA) ?_ measurable_const
    exact ENNReal.continuous_ofReal.measurable.comp
      (Real.continuous_exp.measurable.comp
        ((Finset.measurable_sum _ fun t _ => (continuous_apply t).measurable).neg))
  have hF_prod : Measurable (fun p : ℝ × (Fin n → ℝ) => F_u (Fin.snoc p.2 p.1)) :=
    hF_u_meas.comp hsnoc_meas
  have hL3 : (Measure.pi fun _ : Fin (n + 1) => expMeasure) A =
      ∫⁻ u' : Fin n → ℝ,
        ∫⁻ s : ℝ,
          (if 0 < s ∧ (∀ i : Fin n, 0 < u' i) ∧ ∑ i : Fin n, u' i < s ∧
              Fin.snoc u' (s - ∑ i : Fin n, u' i) ∈ A
           then ENNReal.ofReal (Real.exp (-s)) else 0)
          ∂volume
        ∂(Measure.pi fun _ : Fin n => volume) := by
    rw [hL2]
    change ∫⁻ u, F_u u ∂(Measure.pi fun _ : Fin (n + 1) => volume) = _
    rw [← mp_vol.symm.lintegral_comp hF_u_meas]
    simp_rw [he_symm]
    rw [lintegral_prod_symm _ hF_prod.aemeasurable]
    refine lintegral_congr fun u' => ?_
    dsimp only
    have htr := (lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun s => F_u (Fin.snoc (α := fun _ => ℝ) u' (s - ∑ i : Fin n, u' i)))
      (∑ i : Fin n, u' i)).symm
    simp only [add_sub_cancel_right] at htr
    rw [← htr]
    refine lintegral_congr fun s => ?_
    have hall : (∀ t : Fin (n + 1), 0 < Fin.snoc (α := fun _ => ℝ) u' (s - ∑ i : Fin n, u' i) t) ↔
        0 < s - ∑ i : Fin n, u' i ∧ ∀ i : Fin n, 0 < u' i := by
      constructor
      · intro h
        exact ⟨by simpa using h (Fin.last n), fun i => by simpa using h (Fin.castSucc i)⟩
      · rintro ⟨hs, hu'⟩ t
        refine Fin.lastCases ?_ (fun j => ?_) t
        · simpa using hs
        · simpa using hu' j
    have hsum : (∑ t : Fin (n + 1), Fin.snoc (α := fun _ => ℝ) u' (s - ∑ i : Fin n, u' i) t) = s := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      ring
    have hcond :
        ((∀ t : Fin (n + 1), 0 < Fin.snoc (α := fun _ => ℝ) u' (s - ∑ i : Fin n, u' i) t) ∧
            Fin.snoc (α := fun _ => ℝ) u' (s - ∑ i : Fin n, u' i) ∈ A) ↔
          (0 < s ∧ (∀ i : Fin n, 0 < u' i) ∧ ∑ i : Fin n, u' i < s ∧
            Fin.snoc (α := fun _ => ℝ) u' (s - ∑ i : Fin n, u' i) ∈ A) := by
      rw [hall, sub_pos]
      constructor
      · rintro ⟨⟨hlt, hu'_pos⟩, hmem⟩
        have hnonneg : 0 ≤ ∑ i : Fin n, u' i := Finset.sum_nonneg fun i _ => (hu'_pos i).le
        exact ⟨by linarith, hu'_pos, hlt, hmem⟩
      · rintro ⟨_, hu'_pos, hlt, hmem⟩
        exact ⟨⟨hlt, hu'_pos⟩, hmem⟩
    dsimp [F_u]
    exact if_congr hcond (by rw [hsum]) rfl
  let G : ℝ × (Fin n → ℝ) → ENNReal := fun p =>
    if 0 < p.1 ∧ (∀ i : Fin n, 0 < p.2 i) ∧ ∑ i : Fin n, p.2 i < p.1 ∧
        Fin.snoc p.2 (p.1 - ∑ i : Fin n, p.2 i) ∈ A
    then ENNReal.ofReal (Real.exp (-p.1)) else 0
  have hG_meas : Measurable G := by
    have hs0_m : MeasurableSet {p : ℝ × (Fin n → ℝ) | 0 < p.1} :=
      measurableSet_Ioi.preimage measurable_fst
    have hu'_m : MeasurableSet {p : ℝ × (Fin n → ℝ) | ∀ i : Fin n, 0 < p.2 i} := by
      have : {p : ℝ × (Fin n → ℝ) | ∀ i : Fin n, 0 < p.2 i} =
          ⋂ i : Fin n, (fun p : ℝ × (Fin n → ℝ) => p.2 i) ⁻¹' Set.Ioi 0 := by
        ext p; simp
      rw [this]
      exact MeasurableSet.iInter fun i =>
        measurableSet_Ioi.preimage
          ((continuous_apply i : Continuous fun x : Fin n → ℝ => x i).measurable.comp measurable_snd)
    have hlt_m : MeasurableSet {p : ℝ × (Fin n → ℝ) | ∑ i : Fin n, p.2 i < p.1} :=
      measurableSet_lt
        (Finset.measurable_sum _ fun i _ =>
          (continuous_apply i : Continuous fun x : Fin n → ℝ => x i).measurable.comp measurable_snd)
        measurable_fst
    have hA_m : MeasurableSet {p : ℝ × (Fin n → ℝ) |
        Fin.snoc (α := fun _ => ℝ) p.2 (p.1 - ∑ i : Fin n, p.2 i) ∈ A} := by
      have hfn : Continuous (fun p : ℝ × (Fin n → ℝ) =>
          Fin.snoc (α := fun _ => ℝ) p.2 (p.1 - ∑ i : Fin n, p.2 i)) := by
        refine continuous_pi fun t => ?_
        refine Fin.lastCases ?_ (fun j => ?_) t
        · simp only [Fin.snoc_last]
          exact continuous_fst.sub (continuous_finsetSum _ fun i _ =>
            (continuous_apply i : Continuous fun x : Fin n → ℝ => x i).comp continuous_snd)
        · simp only [Fin.snoc_castSucc]
          exact (continuous_apply j : Continuous fun x : Fin n → ℝ => x j).comp continuous_snd
      exact hA.preimage hfn.measurable
    refine Measurable.ite (hs0_m.inter (hu'_m.inter (hlt_m.inter hA_m))) ?_ measurable_const
    exact ENNReal.continuous_ofReal.measurable.comp (Real.continuous_exp.measurable.comp measurable_fst.neg)
  let simplex : (Fin n → ℝ) → ENNReal := fun d' =>
    if (∀ i : Fin n, 0 < d' i) ∧ ∑ i : Fin n, d' i < 1 ∧
        Fin.snoc (α := fun _ => ℝ) d' (1 - ∑ i : Fin n, d' i) ∈ A
    then 1 else 0
  have hsimplex_meas : Measurable simplex := by
    have hd1 : MeasurableSet {d' : Fin n → ℝ | ∀ i : Fin n, 0 < d' i} := by
      have : {d' : Fin n → ℝ | ∀ i : Fin n, 0 < d' i} =
          ⋂ i : Fin n, (fun d' : Fin n → ℝ => d' i) ⁻¹' Set.Ioi 0 := by ext d'; simp
      rw [this]
      exact MeasurableSet.iInter fun i => measurableSet_Ioi.preimage (continuous_apply i).measurable
    have hd2 : MeasurableSet {d' : Fin n → ℝ | ∑ i : Fin n, d' i < 1} :=
      measurableSet_lt (Finset.measurable_sum _ fun i _ => (continuous_apply i).measurable)
        measurable_const
    have hd3 : MeasurableSet {d' : Fin n → ℝ |
        Fin.snoc (α := fun _ => ℝ) d' (1 - ∑ i : Fin n, d' i) ∈ A} := by
      have hfn : Continuous (fun d' : Fin n → ℝ =>
          Fin.snoc (α := fun _ => ℝ) d' (1 - ∑ i : Fin n, d' i)) := by
        refine continuous_pi fun t => ?_
        refine Fin.lastCases ?_ (fun j => ?_) t
        · simp only [Fin.snoc_last]
          exact continuous_const.sub (continuous_finsetSum _ fun i _ => continuous_apply i)
        · simp only [Fin.snoc_castSucc]
          exact continuous_apply j
      exact hA.preimage hfn.measurable
    exact Measurable.ite (hd1.inter (hd2.inter hd3)) measurable_const measurable_const
  let I_sim : ENNReal := ∫⁻ d' : Fin n → ℝ, simplex d' ∂(Measure.pi fun _ : Fin n => volume)
  have hL4 : (Measure.pi fun _ : Fin (n + 1) => expMeasure) A =
      (Nat.factorial n : ENNReal) * I_sim := by
    rw [hL3]
    change (∫⁻ u' : Fin n → ℝ, ∫⁻ s : ℝ, G (s, u') ∂volume
      ∂(Measure.pi fun _ : Fin n => volume)) = _
    rw [lintegral_lintegral_swap (f := fun u' s => G (s, u'))
      (hG_meas.comp measurable_swap).aemeasurable]
    have h_inner_s : ∀ s : ℝ,
        (∫⁻ u' : Fin n → ℝ, G (s, u') ∂(Measure.pi fun _ : Fin n => volume)) =
          if 0 < s then ENNReal.ofReal (s ^ n * Real.exp (-s)) * I_sim else 0 := by
      intro s
      by_cases hs : 0 < s
      · simp only [hs, ↓reduceIte]
        have hG_s : ∀ u' : Fin n → ℝ,
            G (s, u') = ENNReal.ofReal (Real.exp (-s)) *
              (if (∀ i : Fin n, 0 < u' i) ∧ ∑ i : Fin n, u' i < s ∧
                  Fin.snoc (α := fun _ => ℝ) u' (s - ∑ i : Fin n, u' i) ∈ A
               then 1 else 0) := by
          intro u'; dsimp [G]
          by_cases h1 : (∀ i : Fin n, 0 < u' i) ∧ ∑ i : Fin n, u' i < s ∧
              Fin.snoc (α := fun _ => ℝ) u' (s - ∑ i : Fin n, u' i) ∈ A <;> simp [hs, h1]
        simp_rw [hG_s]
        have hpred_meas : Measurable (fun u' : Fin n → ℝ =>
            if (∀ i : Fin n, 0 < u' i) ∧ ∑ i : Fin n, u' i < s ∧
                Fin.snoc (α := fun _ => ℝ) u' (s - ∑ i : Fin n, u' i) ∈ A
            then (1 : ENNReal) else 0) := by
          have hfn : Continuous (fun u' : Fin n → ℝ =>
              Fin.snoc (α := fun _ => ℝ) u' (s - ∑ i : Fin n, u' i)) := by
            refine continuous_pi fun t => ?_
            refine Fin.lastCases ?_ (fun j => ?_) t
            · simp only [Fin.snoc_last]
              exact continuous_const.sub (continuous_finsetSum _ fun i _ => continuous_apply i)
            · simp only [Fin.snoc_castSucc]; exact continuous_apply j
          have hm1 : MeasurableSet {u' : Fin n → ℝ | ∀ i : Fin n, 0 < u' i} := by
            have : {u' : Fin n → ℝ | ∀ i : Fin n, 0 < u' i} =
                ⋂ i : Fin n, (fun u' : Fin n → ℝ => u' i) ⁻¹' Set.Ioi 0 := by ext u'; simp
            rw [this]
            exact MeasurableSet.iInter fun i => measurableSet_Ioi.preimage (continuous_apply i).measurable
          have hm2 : MeasurableSet {u' : Fin n → ℝ | ∑ i : Fin n, u' i < s} :=
            measurableSet_lt (Finset.measurable_sum _ fun i _ => (continuous_apply i).measurable)
              measurable_const
          exact Measurable.ite (hm1.inter (hm2.inter (hA.preimage hfn.measurable)))
            measurable_const measurable_const
        rw [lintegral_const_mul _ hpred_meas, lintegral_pi_smul_volume n hs _ hpred_meas]
        have hscaled : (fun d' : Fin n → ℝ =>
            if (∀ i : Fin n, 0 < s * d' i) ∧ ∑ i : Fin n, s * d' i < s ∧
                Fin.snoc (α := fun _ => ℝ) (fun i => s * d' i) (s - ∑ i : Fin n, s * d' i) ∈ A
            then (1 : ENNReal) else 0) = simplex := by
          funext d'; dsimp [simplex]
          have h1 : (∀ i : Fin n, 0 < s * d' i) ↔ (∀ i : Fin n, 0 < d' i) :=
            forall_congr' fun i => mul_pos_iff_of_pos_left hs
          have h2 : (∑ i : Fin n, s * d' i < s) ↔ (∑ i : Fin n, d' i < 1) := by
            rw [← Finset.mul_sum]
            constructor
            · intro h; nlinarith
            · intro h; nlinarith
          have h3 : (Fin.snoc (α := fun _ => ℝ) (fun i => s * d' i) (s - ∑ i : Fin n, s * d' i) ∈ A) ↔
              (Fin.snoc (α := fun _ => ℝ) d' (1 - ∑ i : Fin n, d' i) ∈ A) := by
            have hsn : Fin.snoc (α := fun _ => ℝ) (fun i => s * d' i) (s - ∑ i : Fin n, s * d' i) =
                fun t => s * Fin.snoc (α := fun _ => ℝ) d' (1 - ∑ i : Fin n, d' i) t := by
              ext t
              refine Fin.lastCases ?_ (fun j => ?_) t
              · simp [← Finset.mul_sum, mul_sub]
              · simp
            rw [hsn]
            exact hscale s hs _
          simp only [h1, h2, h3]
        rw [hscaled]
        dsimp [I_sim]
        rw [← mul_assoc, mul_comm (ENNReal.ofReal (Real.exp (-s))),
          ← ENNReal.ofReal_mul (pow_nonneg hs.le n)]
      · simp only [hs, ↓reduceIte]
        have hG0 : ∀ u' : Fin n → ℝ, G (s, u') = 0 := fun u' => by simp [G, hs]
        simp [hG0]
    simp_rw [h_inner_s]
    have hpow_meas : Measurable (fun s : ℝ =>
        (Set.Ioi (0 : ℝ)).indicator (fun t => ENNReal.ofReal (t ^ n * Real.exp (-t))) s) :=
      (ENNReal.continuous_ofReal.comp
        ((continuous_pow n).mul (Real.continuous_exp.comp continuous_neg))).measurable.indicator
        measurableSet_Ioi
    have hpull : (∫⁻ s : ℝ, (if 0 < s then ENNReal.ofReal (s ^ n * Real.exp (-s)) * I_sim else 0)
        ∂volume) =
        (∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s ^ n * Real.exp (-s)) ∂volume) * I_sim := by
      calc (∫⁻ s : ℝ, (if 0 < s then ENNReal.ofReal (s ^ n * Real.exp (-s)) * I_sim else 0) ∂volume)
          = ∫⁻ s : ℝ,
              (Set.Ioi (0 : ℝ)).indicator (fun t => ENNReal.ofReal (t ^ n * Real.exp (-t))) s * I_sim
            ∂volume := by
              refine lintegral_congr fun s => ?_
              by_cases hs : 0 < s <;> simp [hs]
        _ = (∫⁻ s : ℝ,
              (Set.Ioi (0 : ℝ)).indicator (fun t => ENNReal.ofReal (t ^ n * Real.exp (-t))) s
            ∂volume) * I_sim := lintegral_mul_const I_sim hpow_meas
        _ = (∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s ^ n * Real.exp (-s)) ∂volume) * I_sim := by
              rw [lintegral_indicator measurableSet_Ioi]
    rw [hpull, integral_pow_mul_exp_neg n]
  have hI_sim : I_sim = (OMA.S_mo_488583.unitSamples n)
      {x : Fin n → ℝ | (∀ t : Fin (n + 1), 0 < gap x t) ∧ gap x ∈ A} := by
    let P_x : Set (Fin n → ℝ) := {x : Fin n → ℝ | (∀ t : Fin (n + 1), 0 < gap x t) ∧ gap x ∈ A}
    have hP_meas : MeasurableSet P_x := by
      have hm1 : MeasurableSet {x : Fin n → ℝ | ∀ t : Fin (n + 1), 0 < gap x t} := by
        have : {x : Fin n → ℝ | ∀ t : Fin (n + 1), 0 < gap x t} =
            ⋂ t : Fin (n + 1), (fun x : Fin n → ℝ => gap x t) ⁻¹' Set.Ioi 0 := by ext x; simp
        rw [this]
        exact MeasurableSet.iInter fun t =>
          measurableSet_Ioi.preimage ((continuous_apply t).measurable.comp (measurable_gap n))
      exact hm1.inter (hA.preimage (measurable_gap n))
    have hsim_eq : ∀ d' : Fin n → ℝ,
        simplex d' = P_x.indicator (fun _ => (1 : ENNReal)) (cumsum d') := by
      intro d'
      have hgap : gap (cumsum d') = Fin.snoc (α := fun _ => ℝ) d' (1 - ∑ i : Fin n, d' i) := gap_cumsum d'
      have hall : (∀ t : Fin (n + 1), 0 < Fin.snoc (α := fun _ => ℝ) d' (1 - ∑ i : Fin n, d' i) t) ↔
          (∀ i : Fin n, 0 < d' i) ∧ ∑ i : Fin n, d' i < 1 := by
        constructor
        · intro h
          refine ⟨fun i => by simpa using h (Fin.castSucc i), ?_⟩
          have hlast := h (Fin.last n)
          simp only [Fin.snoc_last] at hlast
          linarith
        · rintro ⟨h1, h2⟩ t
          refine Fin.lastCases ?_ (fun j => ?_) t
          · simp only [Fin.snoc_last]; linarith
          · simpa using h1 j
      have hiff :
          ((∀ i : Fin n, 0 < d' i) ∧ ∑ i : Fin n, d' i < 1 ∧
              Fin.snoc (α := fun _ => ℝ) d' (1 - ∑ i : Fin n, d' i) ∈ A) ↔
            ((∀ t : Fin (n + 1), 0 < gap (cumsum d') t) ∧ gap (cumsum d') ∈ A) := by
        rw [hgap, hall, and_assoc]
      dsimp [simplex, P_x]
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      exact if_congr hiff rfl rfl
    dsimp [I_sim]
    simp_rw [hsim_eq]
    rw [← lintegral_cumsum n (P_x.indicator fun _ => (1 : ENNReal)) (measurable_const.indicator hP_meas)]
    let w_icc : ℝ → ENNReal := (Set.Icc (0 : ℝ) 1).indicator 1
    have hw_icc : Measurable w_icc := measurable_const.indicator measurableSet_Icc
    have h_icc_eq : volume.restrict (Set.Icc (0 : ℝ) 1) = volume.withDensity w_icc := by
      ext s hs
      rw [Measure.restrict_apply hs, withDensity_apply _ hs, ← lintegral_indicator hs,
        ← lintegral_indicator_one (hs.inter measurableSet_Icc)]
      refine lintegral_congr fun t => ?_
      by_cases h1 : t ∈ s <;> by_cases h2 : t ∈ Set.Icc (0 : ℝ) 1 <;> simp [w_icc, h1, h2]
    have hRHS : (OMA.S_mo_488583.unitSamples n) P_x =
        ∫⁻ x : Fin n → ℝ, P_x.indicator (fun _ => (1 : ENNReal)) x * ∏ i : Fin n, w_icc (x i)
          ∂(Measure.pi fun _ : Fin n => volume) := by
      have : IsProbabilityMeasure (volume.withDensity w_icc) :=
        h_icc_eq ▸ unitSamples_coord_isProbabilityMeasure
      dsimp [OMA.S_mo_488583.unitSamples]
      rw [← lintegral_indicator_one hP_meas, h_icc_eq]
      simpa [Set.indicator_apply] using
        lintegral_pi_withDensity n w_icc hw_icc (P_x.indicator 1) (measurable_const.indicator hP_meas)
    rw [hRHS]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ P_x
    · have hIcc : ∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1 := gap_pos_mem_Icc hx.1
      have hw1 : (∏ i : Fin n, w_icc (x i)) = 1 :=
        Finset.prod_eq_one fun i _ => Set.indicator_of_mem (hIcc i) _
      simp [Set.indicator_of_mem hx, hw1]
    · simp [Set.indicator_of_notMem hx]
  rw [hL4, hI_sim]

private lemma measurableSet_blockGood {n k r : ℕ} :
    MeasurableSet {u : Fin (n + 1) → ℝ | blockGood k r u} := by
  let B := 3 * (k + 1)
  let a := r * B
  have h1 : MeasurableSet {u : Fin (n + 1) → ℝ | ∀ t : Fin (n + 1),
      ((a + 1 ≤ t.1 ∧ t.1 ≤ a + k) ∨
       (a + k + 2 ≤ t.1 ∧ t.1 ≤ a + 2 * k + 1) ∨
       (a + 2 * k + 3 ≤ t.1 ∧ t.1 ≤ a + 3 * k + 2)) → u t ≤ 1} := by
    have : {u : Fin (n + 1) → ℝ | ∀ t : Fin (n + 1),
        ((a + 1 ≤ t.1 ∧ t.1 ≤ a + k) ∨
         (a + k + 2 ≤ t.1 ∧ t.1 ≤ a + 2 * k + 1) ∨
         (a + 2 * k + 3 ≤ t.1 ∧ t.1 ≤ a + 3 * k + 2)) → u t ≤ 1} =
        ⋂ t : Fin (n + 1), if
          ((a + 1 ≤ t.1 ∧ t.1 ≤ a + k) ∨
           (a + k + 2 ≤ t.1 ∧ t.1 ≤ a + 2 * k + 1) ∨
           (a + 2 * k + 3 ≤ t.1 ∧ t.1 ≤ a + 3 * k + 2))
        then (fun u : Fin (n + 1) → ℝ => u t) ⁻¹' Set.Iic 1 else Set.univ := by
      ext u; simp
    rw [this]
    refine MeasurableSet.iInter fun t => ?_
    split_ifs
    · exact measurableSet_Iic.preimage (continuous_apply t).measurable
    · exact MeasurableSet.univ
  have h2 : MeasurableSet {u : Fin (n + 1) → ℝ | ∀ t : Fin (n + 1), t.1 = a + k + 1 → (k : ℝ) < u t} := by
    have : {u : Fin (n + 1) → ℝ | ∀ t : Fin (n + 1), t.1 = a + k + 1 → (k : ℝ) < u t} =
        ⋂ t : Fin (n + 1), if t.1 = a + k + 1
        then (fun u : Fin (n + 1) → ℝ => u t) ⁻¹' Set.Ioi (k : ℝ) else Set.univ := by
      ext u; simp
    rw [this]
    refine MeasurableSet.iInter fun t => ?_
    split_ifs
    · exact measurableSet_Ioi.preimage (continuous_apply t).measurable
    · exact MeasurableSet.univ
  have h3 : MeasurableSet {u : Fin (n + 1) → ℝ | ∀ t : Fin (n + 1), t.1 = a + 2 * k + 2 → (k : ℝ) < u t} := by
    have : {u : Fin (n + 1) → ℝ | ∀ t : Fin (n + 1), t.1 = a + 2 * k + 2 → (k : ℝ) < u t} =
        ⋂ t : Fin (n + 1), if t.1 = a + 2 * k + 2
        then (fun u : Fin (n + 1) → ℝ => u t) ⁻¹' Set.Ioi (k : ℝ) else Set.univ := by
      ext u; simp
    rw [this]
    refine MeasurableSet.iInter fun t => ?_
    split_ifs
    · exact measurableSet_Ioi.preimage (continuous_apply t).measurable
    · exact MeasurableSet.univ
  exact h1.inter (h2.inter h3)

private lemma measurableSet_blockGapGood {n k r : ℕ} :
    MeasurableSet {u : Fin (n + 1) → ℝ | blockGapGood k r u} := by
  let B := 3 * (k + 1)
  let a := r * B
  have : {u : Fin (n + 1) → ℝ | blockGapGood k r u} =
      ⋂ t₁ : Fin (n + 1), ⋂ t₂ : Fin (n + 1),
        if ((a + 1 ≤ t₁.1 ∧ t₁.1 ≤ a + k) ∨
            (a + k + 2 ≤ t₁.1 ∧ t₁.1 ≤ a + 2 * k + 1) ∨
            (a + 2 * k + 3 ≤ t₁.1 ∧ t₁.1 ≤ a + 3 * k + 2)) ∧
           (t₂.1 = a + k + 1 ∨ t₂.1 = a + 2 * k + 2)
        then {u : Fin (n + 1) → ℝ | (k : ℝ) * u t₁ < u t₂} else Set.univ := by
    ext u; simp only [Set.mem_ofPred_eq, blockGapGood, Set.mem_iInter, a, B]
    constructor
    · intro h t₁ t₂
      split_ifs with ht
      · exact h t₁ ht.1 t₂ ht.2
      · trivial
    · intro h t₁ ht₁ t₂ ht₂
      have h' := h t₁ t₂
      rw [if_pos ⟨ht₁, ht₂⟩] at h'
      exact h'
  rw [this]
  refine MeasurableSet.iInter fun t₁ => MeasurableSet.iInter fun t₂ => ?_
  split_ifs
  · exact measurableSet_lt ((continuous_const_mul (k : ℝ)).measurable.comp (continuous_apply t₁).measurable)
      (continuous_apply t₂).measurable
  · exact MeasurableSet.univ

private lemma expMeasure_blockGood_eq {n k r : ℕ} (hr : (r + 1) * (3 * (k + 1)) ≤ n) :
    (Measure.pi fun _ : Fin (n + 1) => expMeasure) {u | blockGood k r u} =
      ENNReal.ofReal (OMA.S_mo_488583.blockProbability k) := by
  have := expMeasure_isProbabilityMeasure
  let B := 3 * (k + 1)
  let a := r * B
  have hr' : a + 3 * k + 3 ≤ n := by
    dsimp [a, B]
    rw [Nat.add_mul, Nat.one_mul] at hr
    omega
  let S_small : Finset (Fin (n + 1)) := Finset.univ.filter (fun t =>
    (a + 1 ≤ t.1 ∧ t.1 ≤ a + k) ∨
    (a + k + 2 ≤ t.1 ∧ t.1 ≤ a + 2 * k + 1) ∨
    (a + 2 * k + 3 ≤ t.1 ∧ t.1 ≤ a + 3 * k + 2))
  let tL : Fin (n + 1) := ⟨a + k + 1, by omega⟩
  let tR : Fin (n + 1) := ⟨a + 2 * k + 2, by omega⟩
  let S_coord : Fin (n + 1) → Set ℝ := fun t =>
    if t ∈ S_small then Set.Iic 1
    else if t = tL ∨ t = tR then Set.Ioi (k : ℝ)
    else Set.univ
  have hS_eq : {u : Fin (n + 1) → ℝ | blockGood k r u} = Set.univ.pi S_coord := by
    ext u
    simp only [Set.mem_ofPred_eq, blockGood, Set.mem_univ_pi]
    constructor
    · rintro ⟨h1, h2, h3⟩ t
      dsimp [S_coord]
      split_ifs with hs hlr
      · exact h1 t (by simpa [S_small, a, B] using hs)
      · rcases hlr with rfl | rfl
        · exact h2 _ rfl
        · exact h3 _ rfl
      · trivial
    · intro h
      refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
      · have hmem : t ∈ S_small := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [a, B] using ht⟩
        simpa [S_coord, hmem] using h t
      · have heqL : t = tL := Fin.ext (by dsimp [tL, a, B]; exact ht)
        have hnotL : tL ∉ S_small := by simp [S_small, tL, a, B]; omega
        have hmem := h t
        rw [heqL] at hmem ⊢
        simp only [S_coord, hnotL, true_or, ↓reduceIte] at hmem
        exact Set.mem_Ioi.mp hmem
      · have heqR : t = tR := Fin.ext (by dsimp [tR, a, B]; exact ht)
        have hnotR : tR ∉ S_small := by simp [S_small, tR, a, B]; omega
        have hmem := h t
        rw [heqR] at hmem ⊢
        simp only [S_coord, hnotR, or_true, ↓reduceIte] at hmem
        exact Set.mem_Ioi.mp hmem
  have hmeas_coord : ∀ t, MeasurableSet (S_coord t) := by
    intro t; dsimp [S_coord]
    split_ifs
    · exact measurableSet_Iic
    · exact measurableSet_Ioi
    · exact MeasurableSet.univ
  rw [hS_eq, Measure.pi_pi _ S_coord]
  have hprod_val : ∀ t : Fin (n + 1), expMeasure (S_coord t) =
      if t ∈ S_small then ENNReal.ofReal (1 - Real.exp (-1))
      else if t = tL ∨ t = tR then ENNReal.ofReal (Real.exp (-(k : ℝ)))
      else 1 := by
    intro t; dsimp [S_coord]
    split_ifs
    · exact expMeasure_Iic zero_le_one
    · exact expMeasure_Ioi (Nat.cast_nonneg k)
    · exact expMeasure_univ
  simp_rw [hprod_val]
  let S_large : Finset (Fin (n + 1)) := {tL, tR}
  have hdisj : Disjoint S_small S_large := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [S_small, Finset.mem_filter, Finset.mem_univ, true_and] at ht1
    simp only [S_large, Finset.mem_insert, Finset.mem_singleton] at ht2
    rcases ht2 with rfl | rfl <;> simp only [tL, tR] at ht1 <;> omega
  have hsplit : (∏ t : Fin (n + 1),
      (if t ∈ S_small then ENNReal.ofReal (1 - Real.exp (-1))
       else if t = tL ∨ t = tR then ENNReal.ofReal (Real.exp (-(k : ℝ)))
       else 1)) =
      (∏ _t ∈ S_small, ENNReal.ofReal (1 - Real.exp (-1))) *
      (∏ _t ∈ S_large, ENNReal.ofReal (Real.exp (-(k : ℝ)))) := by
    rw [← Finset.prod_mul_prod_compl S_small]
    congr 1
    · refine Finset.prod_congr rfl fun t ht => by simp [ht]
    · have hsub_compl : S_large ⊆ S_smallᶜ :=
        Finset.subset_compl_iff_disjoint_left.mpr hdisj
      have hcompl_eq :
          (∏ t ∈ S_large,
            (if t ∈ S_small then ENNReal.ofReal (1 - Real.exp (-1))
             else if t = tL ∨ t = tR then ENNReal.ofReal (Real.exp (-(k : ℝ)))
             else 1)) =
          (∏ t ∈ S_smallᶜ,
            (if t ∈ S_small then ENNReal.ofReal (1 - Real.exp (-1))
             else if t = tL ∨ t = tR then ENNReal.ofReal (Real.exp (-(k : ℝ)))
             else 1)) := by
        refine Finset.prod_subset hsub_compl fun t ht_c ht_not => ?_
        have hs : t ∉ S_small := Finset.mem_compl.mp ht_c
        have h1 : ¬ (t = tL ∨ t = tR) := by
          intro h; apply ht_not; rcases h with rfl | rfl <;> simp [S_large]
        simp [hs, h1]
      rw [← hcompl_eq]
      refine Finset.prod_congr rfl fun t ht => ?_
      have hnot : t ∉ S_small := Finset.disjoint_right.mp hdisj ht
      simp only [S_large, Finset.mem_insert, Finset.mem_singleton] at ht
      simp [hnot, ht]
  have hcard_small : S_small.card = 3 * k := by
    let φ : Fin (3 * k) → Fin (n + 1) := fun i =>
      ⟨if i.1 < k then a + 1 + i.1
       else if i.1 < 2 * k then a + k + 2 + (i.1 - k)
       else a + 2 * k + 3 + (i.1 - 2 * k),
       by have hi := i.isLt; split_ifs <;> omega⟩
    have hφ_inj : Function.Injective φ := fun i j hij => by
      have hval : (φ i).1 = (φ j).1 := congrArg Fin.val hij
      dsimp [φ] at hval
      ext
      split_ifs at hval <;> omega
    have hS_eq' : S_small = Finset.univ.image φ := by
      ext ⟨t, ht⟩
      simp only [S_small, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, φ]
      constructor
      · rintro (h | h | h)
        · refine ⟨⟨t - (a + 1), by omega⟩, Fin.ext (by dsimp; split_ifs <;> omega)⟩
        · refine ⟨⟨k + (t - (a + k + 2)), by omega⟩, Fin.ext (by dsimp; split_ifs <;> omega)⟩
        · refine ⟨⟨2 * k + (t - (a + 2 * k + 3)), by omega⟩, Fin.ext (by dsimp; split_ifs <;> omega)⟩
      · rintro ⟨j, hj⟩
        have hval := congrArg Fin.val hj
        dsimp at hval
        have hj2 := j.isLt
        split_ifs at hval <;> omega
    rw [hS_eq', Finset.card_image_of_injOn (fun a _ b _ h => hφ_inj h), Finset.card_fin]
  have hcard_large : S_large.card = 2 := by
    have hne : tL ≠ tR := by
      intro h; have := congrArg Fin.val h; dsimp [tL, tR] at this; omega
    exact Finset.card_pair hne
  rw [hsplit, Finset.prod_const, Finset.prod_const, hcard_small, hcard_large]
  have hexp1 : 0 ≤ 1 - Real.exp (-1) := by
    linarith [Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0)]
  rw [← ENNReal.ofReal_pow hexp1, ← ENNReal.ofReal_pow (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (pow_nonneg hexp1 _)]
  congr 1
  dsimp [OMA.S_mo_488583.blockProbability]
  congr 1
  rw [← Real.exp_nat_mul]
  congr 1; ring

private lemma expMeasure_avoid_blocks_eq {n k m : ℕ} (hm : m * (3 * (k + 1)) ≤ n) :
    (Measure.pi fun _ : Fin (n + 1) => expMeasure) {u | ∀ r < m, ¬ blockGood k r u} =
      ENNReal.ofReal ((1 - OMA.S_mo_488583.blockProbability k) ^ m) := by
  have := expMeasure_isProbabilityMeasure
  let μ := Measure.pi fun _ : Fin (n + 1) => expMeasure
  induction m with
  | zero =>
    rw [show {u : Fin (n + 1) → ℝ | ∀ r < 0, ¬ blockGood k r u} = Set.univ by ext u; simp]
    simp only [pow_zero, ENNReal.ofReal_one]
    exact measure_univ (μ := μ)
  | succ m ih =>
    let B := 3 * (k + 1)
    let p : Fin (n + 1) → Prop := fun t => m * B + 1 ≤ t.1 ∧ t.1 ≤ m * B + 3 * k + 2
    let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin (n + 1) => ℝ) p
    have mp := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin (n + 1) => expMeasure) p
    let μ_blk := Measure.pi fun _ : {t : Fin (n + 1) // p t} => expMeasure
    let μ_rest := Measure.pi fun _ : {t : Fin (n + 1) // ¬ p t} => expMeasure
    have : IsProbabilityMeasure μ_blk := inferInstance
    have : IsProbabilityMeasure μ_rest := inferInstance
    have hmB : m * B + 3 * k + 3 ≤ n := by
      dsimp [B]; rw [Nat.add_mul, Nat.one_mul] at hm; omega
    have h_blk_dep : ∀ u₁ u₂ : Fin (n + 1) → ℝ,
        (∀ t : Fin (n + 1), p t → u₁ t = u₂ t) → (blockGood k m u₁ ↔ blockGood k m u₂) := by
      intro u₁ u₂ heq
      dsimp [blockGood]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
      all_goals
        have hpt : p t := by dsimp [p, B]; omega
        first | rw [← heq t hpt]; exact h1 t ht | rw [heq t hpt]; exact h1 t ht |
          rw [← heq t hpt]; exact h2 t ht | rw [heq t hpt]; exact h2 t ht |
          rw [← heq t hpt]; exact h3 t ht | rw [heq t hpt]; exact h3 t ht
    have h_rest_dep : ∀ r < m, ∀ u₁ u₂ : Fin (n + 1) → ℝ,
        (∀ t : Fin (n + 1), ¬ p t → u₁ t = u₂ t) → (blockGood k r u₁ ↔ blockGood k r u₂) := by
      intro r hr u₁ u₂ heq
      have h_rB : r * B + 3 * (k + 1) ≤ m * B := by
        have hmul := Nat.mul_le_mul_right B hr
        rw [Nat.succ_mul] at hmul
        dsimp [B] at hmul ⊢
        omega
      dsimp [blockGood]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
      all_goals
        have hnpt : ¬ p t := by dsimp [p, B] at *; omega
        first | rw [← heq t hnpt]; exact h1 t ht | rw [heq t hnpt]; exact h1 t ht |
          rw [← heq t hnpt]; exact h2 t ht | rw [heq t hnpt]; exact h2 t ht |
          rw [← heq t hnpt]; exact h3 t ht | rw [heq t hnpt]; exact h3 t ht
    let S_blk : Set ({t : Fin (n + 1) // p t} → ℝ) :=
      {v | ¬ blockGood k m (fun t => if ht : p t then v ⟨t, ht⟩ else 0)}
    let S_rest : Set ({t : Fin (n + 1) // ¬ p t} → ℝ) :=
      {w | ∀ r < m, ¬ blockGood k r (fun t => if ht : p t then 0 else w ⟨t, ht⟩)}
    have hS_prod : {u : Fin (n + 1) → ℝ | ∀ r < m + 1, ¬ blockGood k r u} =
        e ⁻¹' (S_blk ×ˢ S_rest) := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, S_blk, S_rest]
      have hu_blk : blockGood k m (fun t => if ht : p t then (e u).1 ⟨t, ht⟩ else 0) ↔
          blockGood k m u := by
        refine h_blk_dep _ u fun t ht => ?_
        simp [e, ht]
      have hu_rest : ∀ r < m,
          blockGood k r (fun t => if ht : p t then 0 else (e u).2 ⟨t, ht⟩) ↔
          blockGood k r u := by
        intro r hr
        refine h_rest_dep r hr _ u fun t ht => ?_
        simp [e, ht]
      rw [hu_blk]
      constructor
      · intro h
        refine ⟨h m (Nat.lt_succ_self m), fun r hr => (hu_rest r hr).not.mpr (h r (Nat.lt_succ_of_lt hr))⟩
      · rintro ⟨hm_not, hr_not⟩ r hr
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr_lt | rfl
        · exact (hu_rest r hr_lt).not.mp (hr_not r hr_lt)
        · exact hm_not
    have h_blk_univ : e ⁻¹' (S_blk ×ˢ Set.univ) = {u : Fin (n + 1) → ℝ | ¬ blockGood k m u} := by
      ext u
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true, Set.mem_ofPred_eq, S_blk]
      exact (h_blk_dep _ u fun t ht => by simp [e, ht]).not
    have h_rest_univ : e ⁻¹' (Set.univ ×ˢ S_rest) = {u : Fin (n + 1) → ℝ | ∀ r < m, ¬ blockGood k r u} := by
      ext u
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and, Set.mem_ofPred_eq, S_rest]
      refine forall₂_congr fun r hr => (h_rest_dep r hr _ u fun t ht => by simp [e, ht]).not
    have hS_blk_meas : MeasurableSet S_blk := by
      have hfn : Continuous (fun v : {t // p t} → ℝ => fun t : Fin (n + 1) => if ht : p t then v ⟨t, ht⟩ else 0) :=
        continuous_pi fun t => by split_ifs with ht <;> [exact continuous_apply _; exact continuous_const]
      exact (measurableSet_blockGood.compl).preimage hfn.measurable
    have hS_rest_meas : MeasurableSet S_rest := by
      have hfn : Continuous (fun w : {t // ¬ p t} → ℝ => fun t : Fin (n + 1) => if ht : p t then 0 else w ⟨t, ht⟩) :=
        continuous_pi fun t => by split_ifs with ht <;> [exact continuous_const; exact continuous_apply _]
      have : {u : Fin (n + 1) → ℝ | ∀ r < m, ¬ blockGood k r u} =
          ⋂ r ∈ Finset.range m, {u | blockGood k r u}ᶜ := by
        ext u; simp [Finset.mem_range]
      have hmeas_all : MeasurableSet {u : Fin (n + 1) → ℝ | ∀ r < m, ¬ blockGood k r u} := by
        rw [this]
        exact MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ => measurableSet_blockGood.compl
      exact hmeas_all.preimage hfn.measurable
    have hm1 : μ_blk S_blk = μ {u : Fin (n + 1) → ℝ | ¬ blockGood k m u} := by
      rw [← mul_one (μ_blk S_blk), ← measure_univ (μ := μ_rest), ← Measure.prod_prod]
      rw [← mp.measure_preimage (hS_blk_meas.prod MeasurableSet.univ).nullMeasurableSet, h_blk_univ]
    have hm2 : μ_rest S_rest = μ {u : Fin (n + 1) → ℝ | ∀ r < m, ¬ blockGood k r u} := by
      rw [← one_mul (μ_rest S_rest), ← measure_univ (μ := μ_blk), ← Measure.prod_prod]
      rw [← mp.measure_preimage (MeasurableSet.univ.prod hS_rest_meas).nullMeasurableSet, h_rest_univ]
    have hμ_prod : μ {u : Fin (n + 1) → ℝ | ∀ r < m + 1, ¬ blockGood k r u} =
        μ {u : Fin (n + 1) → ℝ | ¬ blockGood k m u} *
        μ {u : Fin (n + 1) → ℝ | ∀ r < m, ¬ blockGood k r u} := by
      rw [hS_prod, mp.measure_preimage (hS_blk_meas.prod hS_rest_meas).nullMeasurableSet,
        Measure.prod_prod, hm1, hm2]
    have hcompl_m : μ {u : Fin (n + 1) → ℝ | ¬ blockGood k m u} =
        ENNReal.ofReal (1 - OMA.S_mo_488583.blockProbability k) := by
      have : IsProbabilityMeasure μ := inferInstance
      have h_eq : {u : Fin (n + 1) → ℝ | ¬ blockGood k m u} = {u : Fin (n + 1) → ℝ | blockGood k m u}ᶜ := rfl
      rw [h_eq, measure_compl measurableSet_blockGood (measure_ne_top _ _),
        measure_univ, expMeasure_blockGood_eq hm]
      have hbp_le : OMA.S_mo_488583.blockProbability k ≤ 1 := by
        dsimp [OMA.S_mo_488583.blockProbability]
        have h1 : 0 ≤ 1 - Real.exp (-1) := by linarith [Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0)]
        have h2 : 1 - Real.exp (-1) ≤ 1 := by linarith [Real.exp_pos (-1)]
        have h3 : (1 - Real.exp (-1)) ^ (3 * k) ≤ 1 := pow_le_one₀ h1 h2
        have h4 : Real.exp (-(2 * (k : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
        have h5 : 0 ≤ Real.exp (-(2 * (k : ℝ))) := (Real.exp_pos _).le
        nlinarith [pow_nonneg h1 (3 * k)]
      have hbp_nonneg : 0 ≤ OMA.S_mo_488583.blockProbability k := by
        dsimp [OMA.S_mo_488583.blockProbability]
        have h1 : 0 ≤ 1 - Real.exp (-1) := by linarith [Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0)]
        exact mul_nonneg (pow_nonneg h1 _) (Real.exp_pos _).le
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hbp_nonneg]
    have hm_le : m * (3 * (k + 1)) ≤ n := le_trans (Nat.mul_le_mul_right _ (Nat.le_succ m)) hm
    have hbp_sub_nonneg : 0 ≤ 1 - OMA.S_mo_488583.blockProbability k := by
      dsimp [OMA.S_mo_488583.blockProbability]
      have h1 : 0 ≤ 1 - Real.exp (-1) := by linarith [Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0)]
      have h2 : 1 - Real.exp (-1) ≤ 1 := by linarith [Real.exp_pos (-1)]
      have h3 : (1 - Real.exp (-1)) ^ (3 * k) ≤ 1 := pow_le_one₀ h1 h2
      have h4 : Real.exp (-(2 * (k : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      nlinarith [pow_nonneg h1 (3 * k), (Real.exp_pos (-(2 * (k : ℝ)))).le]
    rw [hμ_prod, hcompl_m, ih hm_le, ← ENNReal.ofReal_mul hbp_sub_nonneg]
    congr 1
    rw [pow_succ']

private lemma strictMono_perm_eq {n : ℕ} {x : Fin n → ℝ} {σ₁ σ₂ : Equiv.Perm (Fin n)}
    (h1 : StrictMono (x ∘ σ₁)) (h2 : StrictMono (x ∘ σ₂)) : σ₁ = σ₂ := by
  have hpoint : ∀ i : ℕ, ∀ hi : i < n, σ₁ ⟨i, hi⟩ = σ₂ ⟨i, hi⟩ := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      let p : Fin n := ⟨i, hi⟩
      let q₁ : Fin n := σ₂.symm (σ₁ p)
      let q₂ : Fin n := σ₁.symm (σ₂ p)
      have hq₁_ge : p ≤ q₁ := by
        by_contra hlt
        rw [not_le] at hlt
        have heq := ih q₁.1 hlt q₁.isLt
        have hfin : (⟨q₁.1, q₁.isLt⟩ : Fin n) = q₁ := Fin.ext rfl
        rw [hfin] at heq
        have hdup : σ₁ q₁ = σ₁ p := by rw [heq]; exact σ₂.apply_symm_apply (σ₁ p)
        exact hlt.ne (σ₁.injective hdup)
      have hq₂_ge : p ≤ q₂ := by
        by_contra hlt
        rw [not_le] at hlt
        have heq := ih q₂.1 hlt q₂.isLt
        have hfin : (⟨q₂.1, q₂.isLt⟩ : Fin n) = q₂ := Fin.ext rfl
        rw [hfin] at heq
        have hdup : σ₂ q₂ = σ₂ p := by rw [← heq]; exact σ₁.apply_symm_apply (σ₂ p)
        exact hlt.ne (σ₂.injective hdup)
      have hle1 : (x ∘ σ₂) p ≤ (x ∘ σ₁) p := by
        have := h2.monotone hq₁_ge
        simpa [Function.comp_apply, q₁] using this
      have hle2 : (x ∘ σ₁) p ≤ (x ∘ σ₂) p := by
        have := h1.monotone hq₂_ge
        simpa [Function.comp_apply, q₂] using this
      have heq_val : (x ∘ σ₂) p = (x ∘ σ₂) q₁ := by
        have : (x ∘ σ₂) q₁ = (x ∘ σ₁) p := by simp [Function.comp_apply, q₁]
        linarith
      have hpq₁ : p = q₁ := h2.injective heq_val
      have : σ₂ p = σ₂ q₁ := congrArg σ₂ hpq₁
      simpa [q₁] using this.symm
  exact Equiv.ext fun i => hpoint i.1 i.isLt

private lemma hasCliqueComponent_lower_bound (n k : ℕ) (hk : 0 < k) :
    1 - (1 - OMA.S_mo_488583.blockProbability k) ^ (n / (3 * (k + 1))) ≤
      OMA.S_mo_488583.probability n k := by
  let m := n / (3 * (k + 1))
  have hm : m * (3 * (k + 1)) ≤ n := Nat.div_mul_le_self n (3 * (k + 1))
  let A_gap : Set (Fin (n + 1) → ℝ) := {u | ∃ r < m, blockGapGood k r u}
  let A_good : Set (Fin (n + 1) → ℝ) := {u | ∃ r < m, blockGood k r u}
  have hA_gap_meas : MeasurableSet A_gap := by
    have : A_gap = ⋃ r ∈ Finset.range m, {u | blockGapGood k r u} := by
      ext u; simp [A_gap, Finset.mem_range]
    rw [this]
    exact MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun _ => measurableSet_blockGapGood
  have hA_good_meas : MeasurableSet A_good := by
    have : A_good = ⋃ r ∈ Finset.range m, {u | blockGood k r u} := by
      ext u; simp [A_good, Finset.mem_range]
    rw [this]
    exact MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun _ => measurableSet_blockGood
  have hA_scale : ∀ c : ℝ, 0 < c → ∀ u, (fun t => c * u t) ∈ A_gap ↔ u ∈ A_gap := by
    intro c hc u
    simp only [A_gap, Set.mem_ofPred_eq]
    exact exists_congr fun r => and_congr_right fun _ => blockGapGood_scale hc
  have hA_sub : A_good ⊆ A_gap := by
    rintro u ⟨r, hr, hbg⟩
    exact ⟨r, hr, blockGood_imp_blockGapGood hbg⟩
  let event : Equiv.Perm (Fin n) → Set (Fin n → ℝ) := fun σ =>
    {x | (∀ t : Fin (n + 1), 0 < gap (x ∘ σ) t) ∧ gap (x ∘ σ) ∈ A_gap}
  have hevent_sub : ∀ σ, event σ ⊆ {x | OMA.S_mo_488583.HasCliqueComponent x k} := by
    rintro σ x ⟨hpos, r, hr, hbg⟩
    have hr_le : (r + 1) * (3 * (k + 1)) ≤ n :=
      le_trans (Nat.mul_le_mul_right _ hr) hm
    exact blockGapGood_hasClique hk hr_le σ x hpos hbg
  have hevent_disj : Pairwise fun σ₁ σ₂ => Disjoint (event σ₁) (event σ₂) := by
    intro σ₁ σ₂ hne
    rw [Set.disjoint_left]
    rintro x ⟨h1, _⟩ ⟨h2, _⟩
    exact hne (strictMono_perm_eq ((gap_pos_iff (x ∘ σ₁)).mp h1).2 ((gap_pos_iff (x ∘ σ₂)).mp h2).2)
  have hevent_meas : ∀ σ, MeasurableSet (event σ) := by
    intro σ
    have hm_perm : Measurable (fun x : Fin n → ℝ => x ∘ σ) :=
      (continuous_pi fun i => continuous_apply (σ i)).measurable
    have hm1 : MeasurableSet {u : Fin (n + 1) → ℝ | ∀ t : Fin (n + 1), 0 < u t} := by
      have : {u : Fin (n + 1) → ℝ | ∀ t : Fin (n + 1), 0 < u t} =
          ⋂ t : Fin (n + 1), (fun u : Fin (n + 1) → ℝ => u t) ⁻¹' Set.Ioi 0 := by ext u; simp
      rw [this]
      exact MeasurableSet.iInter fun t => measurableSet_Ioi.preimage (continuous_apply t).measurable
    exact ((hm1.inter hA_gap_meas).preimage (measurable_gap n)).preimage hm_perm
  have hevent_eq : ∀ σ, (OMA.S_mo_488583.unitSamples n) (event σ) =
      (OMA.S_mo_488583.unitSamples n) (event (Equiv.refl _)) := by
    intro σ
    let ν := volume.restrict (Set.Icc (0 : ℝ) 1)
    have := unitSamples_coord_isProbabilityMeasure
    let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ.symm
    have mp := measurePreserving_piCongrLeft (fun _ : Fin n => ν) σ.symm
    have he_apply : ∀ x : Fin n → ℝ, e x = x ∘ σ := by
      intro x; ext i
      dsimp [e, MeasurableEquiv.piCongrLeft]
      simp [Equiv.piCongrLeft]
    have hpre : event σ = e ⁻¹' event (Equiv.refl _) := by
      ext x; simp [event, he_apply]
    change (Measure.pi fun _ : Fin n => ν) (event σ) =
      (Measure.pi fun _ : Fin n => ν) (event (Equiv.refl _))
    rw [hpre, mp.measure_preimage (hevent_meas (Equiv.refl _)).nullMeasurableSet]
  have hI_exp :
      (Measure.pi fun _ : Fin (n + 1) => expMeasure) A_good =
        ENNReal.ofReal (1 - (1 - OMA.S_mo_488583.blockProbability k) ^ m) := by
    have := expMeasure_isProbabilityMeasure
    have hcompl : A_good = {u : Fin (n + 1) → ℝ | ∀ r < m, ¬ blockGood k r u}ᶜ := by
      ext u; simp [A_good]
    have hcompl_meas : MeasurableSet {u : Fin (n + 1) → ℝ | ∀ r < m, ¬ blockGood k r u} := by
      rw [show {u : Fin (n + 1) → ℝ | ∀ r < m, ¬ blockGood k r u} = A_goodᶜ by ext u; simp [A_good]]
      exact hA_good_meas.compl
    rw [hcompl, measure_compl hcompl_meas (measure_ne_top _ _), measure_univ,
      expMeasure_avoid_blocks_eq hm]
    have hbp_sub_nonneg : 0 ≤ 1 - OMA.S_mo_488583.blockProbability k := by
      dsimp [OMA.S_mo_488583.blockProbability]
      have h1 : 0 ≤ 1 - Real.exp (-1) := by linarith [Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0)]
      have h2 : 1 - Real.exp (-1) ≤ 1 := by linarith [Real.exp_pos (-1)]
      have h3 : (1 - Real.exp (-1)) ^ (3 * k) ≤ 1 := pow_le_one₀ h1 h2
      have h4 : Real.exp (-(2 * (k : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      nlinarith [pow_nonneg h1 (3 * k), (Real.exp_pos (-(2 * (k : ℝ)))).le]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (pow_nonneg hbp_sub_nonneg m)]
  have hchain :
      ENNReal.ofReal (1 - (1 - OMA.S_mo_488583.blockProbability k) ^ m) ≤
        (OMA.S_mo_488583.unitSamples n) {x | OMA.S_mo_488583.HasCliqueComponent x k} := by
    calc ENNReal.ofReal (1 - (1 - OMA.S_mo_488583.blockProbability k) ^ m)
        = (Measure.pi fun _ : Fin (n + 1) => expMeasure) A_good := hI_exp.symm
      _ ≤ (Measure.pi fun _ : Fin (n + 1) => expMeasure) A_gap := measure_mono hA_sub
      _ = (Nat.factorial n : ENNReal) * (OMA.S_mo_488583.unitSamples n) (event (Equiv.refl _)) :=
          renyi_simplex_eq n A_gap hA_gap_meas hA_scale
      _ = ∑ σ : Equiv.Perm (Fin n), (OMA.S_mo_488583.unitSamples n) (event σ) := by
          simp_rw [hevent_eq]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      _ = (OMA.S_mo_488583.unitSamples n) (⋃ σ : Equiv.Perm (Fin n), event σ) := by
          have htsum : ∑ σ : Equiv.Perm (Fin n), (OMA.S_mo_488583.unitSamples n) (event σ) =
              ∑' σ : Equiv.Perm (Fin n), (OMA.S_mo_488583.unitSamples n) (event σ) :=
            (tsum_fintype (L := SummationFilter.unconditional _) _).symm
          rw [htsum, measure_iUnion hevent_disj hevent_meas]
      _ ≤ (OMA.S_mo_488583.unitSamples n) {x | OMA.S_mo_488583.HasCliqueComponent x k} :=
          measure_mono (Set.iUnion_subset hevent_sub)
  have := unitSamples_isProbabilityMeasure n
  have htoReal := ENNReal.toReal_mono (measure_ne_top _ _) hchain
  have hnonneg : 0 ≤ 1 - (1 - OMA.S_mo_488583.blockProbability k) ^ m := by
    have hbp_sub_nonneg : 0 ≤ 1 - OMA.S_mo_488583.blockProbability k := by
      dsimp [OMA.S_mo_488583.blockProbability]
      have h1 : 0 ≤ 1 - Real.exp (-1) := by linarith [Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0)]
      have h2 : 1 - Real.exp (-1) ≤ 1 := by linarith [Real.exp_pos (-1)]
      have h3 : (1 - Real.exp (-1)) ^ (3 * k) ≤ 1 := pow_le_one₀ h1 h2
      have h4 : Real.exp (-(2 * (k : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      nlinarith [pow_nonneg h1 (3 * k), (Real.exp_pos (-(2 * (k : ℝ)))).le]
    have hbp_sub_le : 1 - OMA.S_mo_488583.blockProbability k ≤ 1 := by
      have hbp_nonneg : 0 ≤ OMA.S_mo_488583.blockProbability k := by
        dsimp [OMA.S_mo_488583.blockProbability]
        have h1 : 0 ≤ 1 - Real.exp (-1) := by linarith [Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0)]
        exact mul_nonneg (pow_nonneg h1 _) (Real.exp_pos _).le
      linarith
    linarith [pow_le_one₀ hbp_sub_nonneg hbp_sub_le (n := m)]
  rw [ENNReal.toReal_ofReal hnonneg] at htoReal
  exact htoReal

private lemma hasCliqueComponent_tendsto_one (k : ℕ) (hk : 0 < k) :
    Tendsto (fun n => OMA.S_mo_488583.probability n k) atTop (𝓝 1) := by
  have hupper : ∀ n, OMA.S_mo_488583.probability n k ≤ 1 := by
    intro n
    have := unitSamples_isProbabilityMeasure n
    have hm : (OMA.S_mo_488583.unitSamples n) {x | OMA.S_mo_488583.HasCliqueComponent x k} ≤ 1 := by
      calc (OMA.S_mo_488583.unitSamples n) {x | OMA.S_mo_488583.HasCliqueComponent x k}
          ≤ (OMA.S_mo_488583.unitSamples n) Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
    simpa [OMA.S_mo_488583.probability] using ENNReal.toReal_mono (by simp) hm
  have hbp_pos : 0 < OMA.S_mo_488583.blockProbability k := by
    dsimp [OMA.S_mo_488583.blockProbability]
    have h1 : 0 < 1 - Real.exp (-1) := by linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
    exact mul_pos (pow_pos h1 _) (Real.exp_pos _)
  have hbp_le : OMA.S_mo_488583.blockProbability k ≤ 1 := by
    dsimp [OMA.S_mo_488583.blockProbability]
    have h1 : 0 ≤ 1 - Real.exp (-1) := by linarith [Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0)]
    have h2 : 1 - Real.exp (-1) ≤ 1 := by linarith [Real.exp_pos (-1)]
    have h3 : (1 - Real.exp (-1)) ^ (3 * k) ≤ 1 := pow_le_one₀ h1 h2
    have h4 : Real.exp (-(2 * (k : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    nlinarith [pow_nonneg h1 (3 * k), (Real.exp_pos (-(2 * (k : ℝ)))).le]
  have hq0 : 0 ≤ 1 - OMA.S_mo_488583.blockProbability k := by linarith
  have hq1 : 1 - OMA.S_mo_488583.blockProbability k < 1 := by linarith
  have hpow : Tendsto (fun m : ℕ => (1 - OMA.S_mo_488583.blockProbability k) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  have hdiv : Tendsto (fun n : ℕ => n / (3 * (k + 1))) atTop atTop :=
    Nat.tendsto_div_const_atTop (by omega : 3 * (k + 1) ≠ 0)
  have hlower_tend : Tendsto
      (fun n : ℕ => 1 - (1 - OMA.S_mo_488583.blockProbability k) ^ (n / (3 * (k + 1))))
      atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub (hpow.comp hdiv))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlower_tend tendsto_const_nhds
    (fun n => hasCliqueComponent_lower_bound n k hk) hupper

end OMA.P_mo_488583

theorem OMA.solution : type_of% @OMA.S_mo_488583.main := by
  refine ⟨fun M _ n k x => OMA.P_mo_488583.hasCliqueComponent_iff x, ?_, ?_⟩
  · intro n k hk
    exact OMA.P_mo_488583.hasCliqueComponent_lower_bound n k hk
  · intro k hk
    exact OMA.P_mo_488583.hasCliqueComponent_tendsto_one k hk