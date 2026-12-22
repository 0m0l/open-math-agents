import OMAReductions.R_opg_wide_partition_conjecture_R2_H2_R1

/-!
A single repeated part in a wide partition admits a Latin filling. In the short rows,
rotate the extra row at a missing length and pass any remaining conflict to a longer row.
The first rotation extends the construction in Daugherty et al., Theorem 3.2
(https://arxiv.org/abs/2610.29291). Rows of length at least twice the repeated part
are then added by Hall's theorem.
-/

-- Credit: @Suaffeng


namespace WideExtension

open Finset

def longRows (lengths : List ℕ) (threshold : ℕ) : Finset ℕ :=
  (range lengths.length).filter fun i => threshold ≤ lengths.getD i 0

theorem longRows_card (lengths : List ℕ) (threshold : ℕ) :
    (longRows lengths threshold).card = (lengths.filter fun k => threshold ≤ k).length := by
  induction lengths with
  | nil => simp [longRows]
  | cons k ks ih =>
    let tail := (longRows ks threshold).map ⟨Nat.succ, Nat.succ_injective⟩
    have htail : tail.card = (longRows ks threshold).card := card_map _
    have hzero : 0 ∉ tail := by simp [tail]
    by_cases hk : threshold ≤ k
    · have hset : longRows (k :: ks) threshold = insert 0 tail := by
        ext i
        cases i <;> simp [longRows, tail, hk, Nat.succ_lt_succ_iff]
      rw [hset, card_insert_of_notMem hzero, htail, ih]
      simp [hk]
    · have hset : longRows (k :: ks) threshold = tail := by
        ext i
        cases i <;> simp [longRows, tail, hk, Nat.succ_lt_succ_iff]
      rw [hset, htail, ih]
      simp [hk]

theorem count_capacity (lam : Multiset ℕ) (a L threshold : ℕ)
    (hlt : ∀ b ∈ lam, b < L) (ha : lam.count a ≤ 2)
    (hrest : ∀ b ≠ a, lam.count b ≤ 1) :
    (lam.filter fun b => threshold ≤ b).card ≤ L - threshold + if threshold ≤ a then 1 else 0 := by
  classical
  let candidates := (Ico threshold L : Finset ℕ).val + if threshold ≤ a then {a} else 0
  have hsub : (lam.filter fun b => threshold ≤ b) ≤ candidates := by
    apply Multiset.le_iff_count.mpr
    intro b
    by_cases hb : b ∈ lam
    · by_cases ht : threshold ≤ b
      · have hbL := hlt b hb
        have hbI : b ∈ Ico threshold L := mem_Ico.mpr ⟨ht, hbL⟩
        have hbase : ((Ico threshold L : Finset ℕ).val).count b = 1 :=
          Multiset.count_eq_one_of_mem (Ico threshold L).nodup hbI
        by_cases he : b = a
        · subst b
          simpa [candidates, ht, hbase] using ha
        · have hb1 := hrest b he
          rw [show (lam.filter fun x => threshold ≤ x).count b = lam.count b by
            simp [ht]]
          dsimp [candidates]
          rw [Multiset.count_add, hbase]
          omega
      · simp [ht]
    · simp [Multiset.count_eq_zero_of_notMem hb, Multiset.count_filter]
  have hcard := Multiset.card_le_card hsub
  by_cases ht : threshold ≤ a
  · simpa [candidates, ht, Nat.card_Ico] using hcard
  · simpa [candidates, ht, Nat.card_Ico] using hcard

private theorem high_index {L : ℕ} (X : Finset (Fin L)) (hne : X.Nonempty) :
    ∃ c ∈ X, X.card ≤ c.val + 1 := by
  let c := X.max' hne
  have hsub : X ⊆ Iic c := fun j hj => mem_Iic.mpr (le_max' X j hj)
  refine ⟨c, max'_mem X hne, ?_⟩
  simpa only [Fin.card_Iic] using card_le_card hsub

theorem choose_row {L a : ℕ} {lengths : List ℕ} (T : ℕ → ℕ → ℕ)
    (rowBound : ∀ i j, j < lengths.getD i 0 → T i j ∈ Icc 1 (lengths.getD i 0))
    (rowInjective : ∀ i, Set.InjOn (T i) (Set.Iio (lengths.getD i 0)))
    (capacity : ∀ t, (longRows lengths t).card ≤ L - t + if t ≤ a then 1 else 0)
    (hL : 2 * a ≤ L) :
    ∃ f : Fin L → Fin L, Function.Injective f ∧
      ∀ j i, j.val < lengths.getD i 0 → T i j.val ≠ (f j).val + 1 := by
  classical
  let allowed (j : Fin L) := univ.filter fun s : Fin L =>
    ∀ i, j.val < lengths.getD i 0 → T i j.val ≠ s.val + 1
  have hall (X : Finset (Fin L)) : X.card ≤ (X.biUnion allowed).card := by
    by_contra! hfail
    let Y : Finset (Fin L) := univ \ X.biUnion allowed
    have hsize : Y.card = L - (X.biUnion allowed).card := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    have hXmax : X.card ≤ L := by simpa using X.card_le_univ
    have hlarge : L < X.card + Y.card := by omega
    have hX : X.Nonempty := card_pos.mp (by omega)
    have hY : Y.Nonempty := card_pos.mp (by omega)
    have occupied {j s : Fin L} (hj : j ∈ X) (hs : s ∈ Y) :
        ∃ i, j.val < lengths.getD i 0 ∧ T i j.val = s.val + 1 := by
      by_contra! habs
      have hmem : s ∈ allowed j := mem_filter.mpr ⟨mem_univ _, habs⟩
      exact (mem_sdiff.mp hs).2 (mem_biUnion.mpr ⟨j, hj, hmem⟩)
    have rowIndex {i j : ℕ} (h : j < lengths.getD i 0) : i ∈ range lengths.length := by
      rw [mem_range]
      by_contra! hle
      have hz : lengths.getD i 0 = 0 := List.getD_eq_default _ _ hle
      omega
    obtain ⟨c, hc, hcmax⟩ := high_index X hX
    obtain ⟨d, hd, hdmax⟩ := high_index Y hY
    let rowOfSymbol (s : Y) := Classical.choose (occupied hc s.property)
    have hrSym (s : Y) := Classical.choose_spec (occupied hc s.property)
    let rowsForColumn (s : Y) : longRows lengths (c.val + 1) :=
      ⟨rowOfSymbol s, mem_filter.mpr ⟨rowIndex (hrSym s).1, by
        exact (hrSym s).1⟩⟩
    have injS : Function.Injective rowsForColumn := by
      intro s t hst
      have hid : rowOfSymbol s = rowOfSymbol t := congrArg Subtype.val hst
      have hs := (hrSym s).2
      have ht := (hrSym t).2
      change T (rowOfSymbol s) c.val = s.val.val + 1 at hs
      change T (rowOfSymbol t) c.val = t.val.val + 1 at ht
      rw [hid, ht] at hs
      exact Subtype.ext (Fin.ext (by omega))
    have hcapY : Y.card ≤ L - (c.val + 1) + if c.val + 1 ≤ a then 1 else 0 := by
      have hinj : Y.card ≤ (longRows lengths (c.val + 1)).card := by
        simpa only [Fintype.card_coe] using Fintype.card_le_of_injective rowsForColumn injS
      exact hinj.trans (capacity (c.val + 1))
    let rowOfColumn (j : X) := Classical.choose (occupied j.property hd)
    have hrCol (j : X) := Classical.choose_spec (occupied j.property hd)
    let rowsForSymbol (j : X) : longRows lengths (d.val + 1) := by
      refine ⟨rowOfColumn j, mem_filter.mpr ⟨rowIndex (hrCol j).1, ?_⟩⟩
      have h := (mem_Icc.mp (rowBound _ _ (hrCol j).1)).2
      rwa [(hrCol j).2] at h
    have injC : Function.Injective rowsForSymbol := by
      intro j k hjk
      have hid : rowOfColumn j = rowOfColumn k := congrArg Subtype.val hjk
      have hj := hrCol j
      have hk := hrCol k
      change j.val.val < lengths.getD (rowOfColumn j) 0 ∧
        T (rowOfColumn j) j.val.val = d.val + 1 at hj
      change k.val.val < lengths.getD (rowOfColumn k) 0 ∧
        T (rowOfColumn k) k.val.val = d.val + 1 at hk
      rw [← hid] at hk
      exact Subtype.ext (Fin.ext (rowInjective (rowOfColumn j) hj.1 hk.1 (hj.2.trans hk.2.symm)))
    have hcapX : X.card ≤ L - (d.val + 1) + if d.val + 1 ≤ a then 1 else 0 := by
      have hinj : X.card ≤ (longRows lengths (d.val + 1)).card := by
        simpa only [Fintype.card_coe] using Fintype.card_le_of_injective rowsForSymbol injC
      exact hinj.trans (capacity (d.val + 1))
    have hcA : c.val + 1 ≤ a := by
      by_contra! hca
      simp [Nat.not_le.mpr hca] at hcapY
      have := c.isLt
      omega
    have hdA : d.val + 1 ≤ a := by
      by_contra! hda
      simp [Nat.not_le.mpr hda] at hcapX
      have := d.isLt
      omega
    omega
  obtain ⟨f, hf, hallowed⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' allowed).mp hall
  exact ⟨f, hf, fun j => (mem_filter.mp (hallowed j)).2⟩

end WideExtension

namespace WideExtension

open OMA.S_opg_wide_partition_conjecture
open Finset

theorem add_large_top {lam : Multiset ℕ} {a L : ℕ} (hL : 2 * a ≤ L)
    (hlt : ∀ b ∈ lam, b < L) (ha : lam.count a ≤ 2)
    (hrest : ∀ b ≠ a, lam.count b ≤ 1) (latin : IsLatin lam) : IsLatin (L ::ₘ lam) := by
  classical
  obtain ⟨T, hrow, hcol⟩ := latin
  have capacity (t : ℕ) :
      (longRows (sortedParts lam) t).card ≤ L - t + if t ≤ a then 1 else 0 := by
    rw [longRows_card]
    change (↑((sortedParts lam).filter fun b => t ≤ b) : Multiset ℕ).card ≤ _
    rw [← Multiset.filter_coe, sortedParts, Multiset.sort_eq]
    exact count_capacity lam a L t hlt ha hrest
  obtain ⟨f, hf, hfree⟩ := choose_row T
    (fun i j => (hrow i).1 j) (fun i => (hrow i).2) capacity hL
  let new : ℕ → ℕ → ℕ
    | 0, j => if hj : j < L then (f ⟨j, hj⟩).val + 1 else 0
    | i + 1, j => T i j
  have hsorted : sortedParts (L ::ₘ lam) = L :: sortedParts lam :=
    Multiset.sort_cons L lam (· ≥ ·) (fun b hb => (hlt b hb).le)
  have htop : rowLen (L ::ₘ lam) 0 = L := by simp [rowLen, hsorted]
  have hold (i : ℕ) : rowLen (L ::ₘ lam) (i + 1) = rowLen lam i := by
    simp [rowLen, hsorted]
  refine ⟨new, ?_, ?_⟩
  · intro i
    cases i with
    | zero =>
      rw [htop]
      constructor
      · intro j hj
        simp only [new, dif_pos hj, mem_Icc]
        exact ⟨by omega, (f ⟨j, hj⟩).isLt⟩
      · intro j hj k hk heq
        have hj' : j < L := hj
        have hk' : k < L := hk
        simp only [new, dif_pos hj', dif_pos hk'] at heq
        exact congrArg Fin.val (hf (Fin.ext (Nat.add_right_cancel heq)))
    | succ i =>
      rw [hold]
      exact hrow i
  · intro i i' j hne hj hj'
    cases i with
    | zero =>
      cases i' with
      | zero => exact (hne rfl).elim
      | succ i' =>
        rw [htop] at hj
        rw [hold] at hj'
        simpa [new, hj, ne_comm] using hfree ⟨j, hj⟩ i' hj'
    | succ i =>
      cases i' with
      | zero =>
        rw [hold] at hj
        rw [htop] at hj'
        simpa [new, hj'] using hfree ⟨j, hj'⟩ i hj
      | succ i' =>
        rw [hold] at hj hj'
        exact hcol i i' j (fun h => hne (congrArg Nat.succ h)) hj hj'

theorem reduce_to_small
    (core : ∀ (lam : Multiset ℕ) (a : ℕ), (∀ b ∈ lam, 0 < b) →
      lam.count a = 2 → (∀ b ≠ a, lam.count b ≤ 1) →
      (∀ b ∈ lam, b < 2 * a) → IsWide lam → IsLatin lam)
    (lam : Multiset ℕ) (a : ℕ) (positive : ∀ b ∈ lam, 0 < b) (dup : lam.count a = 2)
    (others : ∀ b ≠ a, lam.count b ≤ 1) (wide : IsWide lam) : IsLatin lam := by
  classical
  generalize hs : lam.card = n
  induction n using Nat.strong_induction_on generalizing lam with
  | h n ih =>
    by_cases small : ∀ b ∈ lam, b < 2 * a
    · exact core lam a positive dup others small wide
    · push Not at small
      obtain ⟨b, hb, hba⟩ := small
      have hnonempty : lam.toFinset.Nonempty := ⟨b, Multiset.mem_toFinset.mpr hb⟩
      let L := lam.toFinset.max' hnonempty
      have hL : 2 * a ≤ L := hba.trans (Finset.le_max' _ _ (Multiset.mem_toFinset.mpr hb))
      have hLmem : L ∈ lam := Multiset.mem_toFinset.mp (Finset.max'_mem _ hnonempty)
      have ha_mem : a ∈ lam := Multiset.count_pos.mp (by omega)
      have hapos : 0 < a := positive a ha_mem
      have hLa : L ≠ a := by omega
      have hcountL : lam.count L = 1 := by
        have h1 := others L hLa
        have h2 := Multiset.count_pos.mpr hLmem
        omega
      let sub := lam.erase L
      have hsub : sub ≤ lam := Multiset.erase_le _ _
      have subpos (b : ℕ) (hb : b ∈ sub) : 0 < b := positive b (Multiset.mem_of_le hsub hb)
      have subdup : sub.count a = 2 := by
        dsimp [sub]
        rwa [Multiset.count_erase_of_ne hLa.symm]
      have subother (b : ℕ) (hb : b ≠ a) : sub.count b ≤ 1 :=
        ((Multiset.le_iff_count.mp hsub) b).trans (others b hb)
      have subwide : IsWide sub := fun μ hμ => wide μ (hμ.trans hsub)
      have hcard : sub.card < n := by
        dsimp [sub]
        rw [Multiset.card_erase_of_mem hLmem, hs]
        have hn : 0 < n := by
          have hc := Multiset.count_le_card a lam
          rw [dup, hs] at hc
          omega
        exact Nat.pred_lt (by omega)
      have hless (b : ℕ) (hb : b ∈ sub) : b < L := by
        have hle : b ≤ L := Finset.le_max' _ _
          (Multiset.mem_toFinset.mpr (Multiset.mem_of_le hsub hb))
        apply lt_of_le_of_ne hle
        intro he
        subst b
        have hpos := Multiset.count_pos.mpr hb
        simp [sub, hcountL] at hpos
      have hl := ih sub.card hcard sub subpos subdup subother subwide rfl
      have hexpand : L ::ₘ sub = lam := Multiset.cons_erase hLmem
      rw [← hexpand]
      exact add_large_top hL hless (by omega) subother hl

end WideExtension

namespace WideCore

open Finset
open scoped BigOperators
open OMA.S_opg_wide_partition_conjecture

private structure PartialShifts
    (D : Finset ℕ) (a x : ℕ) (used : Finset ℕ) (s : ℕ → ℕ) : Prop where
  gaps : ∀ m ∈ used, 0 < m ∧ m < x ∧ m ∉ D
  shifted : ∀ b ∈ D, b ≠ x → s b ≠ 0 → s b ∈ used ∧ s b < b ∧ b + s b ≤ x
  high : ∀ b ∈ D, b ≠ x → b + s b ∈ D ∧ b + s b ≠ a
  high_inj : ∀ b ∈ D, ∀ c ∈ D, b ≠ x → c ≠ x → b + s b = c + s c → b = c
  low_inj : ∀ b ∈ D, ∀ c ∈ D, b ≠ x → c ≠ x → s b ≠ 0 → s b = s c → b = c

private structure FinishedShifts (D : Finset ℕ) (a : ℕ) (s : ℕ → ℕ) : Prop where
  valid : ∀ b ∈ D, s b = 0 ∨ s b < b
  low_ne_special : ∀ b ∈ D, s b ≠ a
  high_ne_special : ∀ b ∈ D, b + s b ≠ a
  low_inj : ∀ b ∈ D, ∀ c ∈ D, s b ≠ 0 → s b = s c → b = c
  high_inj : ∀ b ∈ D, ∀ c ∈ D, b + s b = c + s c → b = c
  cross : ∀ b ∈ D, ∀ c ∈ D, s b ≠ 0 → s b ≠ c + s c

private theorem finishShifts {D : Finset ℕ} {a : ℕ} (a_pos : 0 < a) (a_mem : a ∈ D)
    (small : ∀ b ∈ D, b < 2 * a)
    (gap : ∀ x ∈ D, a ≤ x → ∀ used : Finset ℕ,
      (∀ m ∈ used, 0 < m ∧ m < x ∧ m ∉ D) →
      ∑ m ∈ used, m = x - a → ∃ m, 0 < m ∧ m < x ∧ m ∉ D ∧ m ∉ used)
    (x : ℕ) (x_mem : x ∈ D) (a_le_x : a ≤ x)
    (used : Finset ℕ) (total : ∑ m ∈ used, m = x - a)
    (s : ℕ → ℕ) (hs : PartialShifts D a x used s) :
    ∃ r : ℕ → ℕ, FinishedShifts D a r := by
  obtain ⟨m, m_pos, m_lt, m_missing, m_unused⟩ := gap x x_mem a_le_x used hs.gaps total
  let y := x + m
  let g := Function.update s x m
  have g_x : g x = m := Function.update_self x m s
  have g_other {b : ℕ} (hb : b ≠ x) : g b = s b := Function.update_of_ne hb m s
  have x_lt_y : x < y := by dsimp [y]; omega
  have new_gap {v : ℕ} (hv : v ∈ insert m used) : 0 < v ∧ v < y ∧ v ∉ D := by
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact ⟨m_pos, m_lt.trans x_lt_y, m_missing⟩
    · obtain ⟨hp, hl, hD⟩ := hs.gaps v hv
      exact ⟨hp, hl.trans x_lt_y, hD⟩
  have new_shift {b : ℕ} (hb : b ∈ D) (hg : g b ≠ 0) :
      g b ∈ insert m used ∧ g b < b ∧ b + g b ≤ y := by
    by_cases bx : b = x
    · subst b
      rw [g_x]
      exact ⟨mem_insert_self _ _, m_lt, le_rfl⟩
    · rw [g_other bx] at hg ⊢
      obtain ⟨hm, hl, hh⟩ := hs.shifted b hb bx hg
      exact ⟨mem_insert_of_mem hm, hl, hh.trans x_lt_y.le⟩
  have new_low : ∀ b ∈ D, ∀ c ∈ D, g b ≠ 0 → g b = g c → b = c := by
    intro b hb c hc gb equal
    by_cases bx : b = x
    · subst b
      by_contra nx
      have cx : c ≠ x := fun hh => nx hh.symm
      rw [g_x, g_other cx] at equal
      have sc : s c ≠ 0 := by omega
      apply m_unused
      rw [equal]
      exact (hs.shifted c hc cx sc).1
    · by_cases cx : c = x
      · subst c
        rw [g_other bx] at gb
        rw [g_other bx, g_x] at equal
        exact (m_unused (equal ▸ (hs.shifted b hb bx gb).1)).elim
      · rw [g_other bx] at gb
        rw [g_other bx, g_other cx] at equal
        exact hs.low_inj b hb c hc bx cx gb equal
  have old_not_y {b : ℕ} (hb : b ∈ D) (bx : b ≠ x) (by' : b ≠ y) :
      b + g b ≠ y := by
    rw [g_other bx]
    by_cases hz : s b = 0
    · simpa only [hz, add_zero] using by'
    · exact ((hs.shifted b hb bx hz).2.2.trans_lt x_lt_y).ne
  have new_high_of_ne {b : ℕ} (hb : b ∈ D) (bx : b ≠ x) :
      b + g b ∈ D ∧ b + g b ≠ a := by
    rw [g_other bx]
    exact hs.high b hb bx
  have new_high_a {b : ℕ} (hb : b ∈ D) : b + g b ≠ a := by
    by_cases bx : b = x
    · subst b
      rw [g_x]
      omega
    · exact (new_high_of_ne hb bx).2
  have new_high_inj : ∀ b ∈ D, ∀ c ∈ D, b ≠ y → c ≠ y →
      b + g b = c + g c → b = c := by
    intro b hb c hc by' cy' equal
    by_cases bx : b = x
    · subst b
      by_cases cx : c = x
      · exact cx.symm
      · exact (old_not_y hc cx cy' (by simpa only [g_x] using equal.symm)).elim
    · by_cases cx : c = x
      · subst c
        exact (old_not_y hb bx by' (by simpa only [g_x] using equal)).elim
      · rw [g_other bx, g_other cx] at equal
        exact hs.high_inj b hb c hc bx cx equal
  by_cases y_mem : y ∈ D
  · have new_total : ∑ v ∈ insert m used, v = y - a := by
      rw [Finset.sum_insert m_unused, total]
      dsimp [y]
      omega
    apply finishShifts a_pos a_mem small gap y y_mem (a_le_x.trans x_lt_y.le)
      (insert m used) new_total g
    refine ⟨fun v hv => new_gap hv, fun b hb _ h => new_shift hb h, ?_,
      new_high_inj, fun b hb c hc _ _ h equal => new_low b hb c hc h equal⟩
    intro b hb _
    by_cases bx : b = x
    · subst b
      exact ⟨by simpa only [g_x] using y_mem, new_high_a x_mem⟩
    · exact new_high_of_ne hb bx
  · refine ⟨g, ?_⟩
    refine ⟨?_, ?_, fun _ hb => new_high_a hb, new_low, ?_, ?_⟩
    · intro b hb
      by_cases hz : g b = 0
      · exact Or.inl hz
      · exact Or.inr (new_shift hb hz).2.1
    · intro b hb he
      have hz : g b ≠ 0 := by omega
      apply (new_gap (new_shift hb hz).1).2.2
      rwa [he]
    · intro b hb c hc eq
      exact new_high_inj b hb c hc (fun e => y_mem (e ▸ hb)) (fun e => y_mem (e ▸ hc)) eq
    · intro b hb c hc hz eq
      have hg := new_gap (new_shift hb hz).1
      by_cases cx : c = x
      · subst c
        rw [g_x] at eq
        exact hg.2.1.ne eq
      · apply hg.2.2
        rw [eq]
        exact (new_high_of_ne hc cx).1
termination_by 2 * a - x
decreasing_by have := small y y_mem; omega

private theorem exists_finished {D : Finset ℕ} {a : ℕ} (a_pos : 0 < a) (a_mem : a ∈ D)
    (small : ∀ b ∈ D, b < 2 * a)
    (gap : ∀ x ∈ D, a ≤ x → ∀ used : Finset ℕ,
      (∀ m ∈ used, 0 < m ∧ m < x ∧ m ∉ D) →
      ∑ m ∈ used, m = x - a → ∃ m, 0 < m ∧ m < x ∧ m ∉ D ∧ m ∉ used) :
    ∃ s : ℕ → ℕ, FinishedShifts D a s := by
  apply finishShifts a_pos a_mem small gap a a_mem le_rfl ∅ (by simp) (fun _ => 0)
  constructor
  · simp
  · simp
  · intro b hb hn
    simpa using And.intro hb hn
  · intro b hb c hc hbc hcc eq
    simpa using eq
  · simp


private theorem count_rows (L : List ℕ) (b : ℕ) :
    ((range L.length).filter fun i => L.getD i 0 = b).card =
      (↑L : Multiset ℕ).count b := by
  have indexed : (List.range L.length).map (fun i => L.getD i 0) = L := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      simp only [List.getElem_map, List.getElem_range]
      exact List.getD_eq_getElem _ _ hi'
  have to_finset : (List.range L.length).toFinset = range L.length := by ext i; simp
  rw [Multiset.count]
  conv_rhs => rw [← indexed]
  rw [Multiset.coe_countP, List.countP_map]
  simpa only [to_finset, Function.comp_def, eq_comm] using
    ((List.nodup_range (n := L.length)).card_eq_countP
      (P := fun i => L.getD i 0 = b))

private def rowEntry (l s j : ℕ) : ℕ := if j < s then s - j else l + s - j

private theorem shifts_latin {lam : Multiset ℕ} {a : ℕ} (dup : lam.count a = 2)
    (others : ∀ b ≠ a, lam.count b ≤ 1) {s : ℕ → ℕ}
    (hs : FinishedShifts lam.toFinset a s) : IsLatin lam := by
  let L := sortedParts lam
  have hL : (↑L : Multiset ℕ) = lam := Multiset.sort_eq _ _
  let len (i : ℕ) := rowLen lam i
  let indices (b : ℕ) := (range L.length).filter fun i => len i = b
  have hcount (b : ℕ) : (indices b).card = lam.count b := by
    rw [← hL]
    exact count_rows L b
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (show 0 < (indices a).card by rw [hcount, dup]; decide)
  have length₀ : len i₀ = a := (mem_filter.mp hi₀).2
  have fits {i : ℕ} (hi : 0 < len i) : i < L.length := by
    by_contra! hh
    change 0 < L.getD i 0 at hi
    rw [List.getD_eq_default _ _ hh] at hi
    omega
  have hmem {i : ℕ} (hi : 0 < len i) : len i ∈ lam.toFinset := by
    rw [Multiset.mem_toFinset, ← hL, Multiset.mem_coe]
    change L.getD i 0 ∈ L
    rw [List.getD_eq_getElem _ _ (fits hi)]
    exact List.getElem_mem _
  have distinguish {i i' : ℕ} (hi : 0 < len i) (hi' : 0 < len i')
      (h0 : i ≠ i₀) (h0' : i' ≠ i₀) (e : len i = len i') : i = i' := by
    have hmi : i ∈ indices (len i) := mem_filter.mpr ⟨mem_range.mpr (fits hi), rfl⟩
    have hmj : i' ∈ indices (len i) := mem_filter.mpr ⟨mem_range.mpr (fits hi'), e.symm⟩
    by_cases same : len i = a
    · rw [same] at hmi hmj
      have card_one : ((indices a).erase i₀).card ≤ 1 := by
        rw [Finset.card_erase_of_mem hi₀, hcount, dup]
      exact Finset.card_le_one.mp card_one i (mem_erase.mpr ⟨h0, hmi⟩)
        i' (mem_erase.mpr ⟨h0', hmj⟩)
    · apply (Finset.card_le_one.mp ((hcount (len i)).trans_le (others _ same))) i hmi i' hmj
  let amt (i : ℕ) := if i = i₀ then 0 else s (len i)
  have amt_bound {i : ℕ} (hi : 0 < len i) : amt i ≤ len i := by
    by_cases e : i = i₀
    · simp [amt, e]
    · simp only [amt, e, if_false]
      rcases hs.valid _ (hmem hi) with hz | hl
      · omega
      · exact hl.le
  let tableau (i j : ℕ) := rowEntry (len i) (amt i) j
  have htag {i j : ℕ} (hj : j < len i) :
      j + tableau i j = if j < amt i then amt i else len i + amt i := by
    dsimp [tableau, rowEntry]
    split <;> omega
  refine ⟨tableau, ?_, ?_⟩
  · intro i
    constructor
    · intro j hj
      change j < len i at hj
      have hs := amt_bound (by omega : 0 < len i)
      rw [mem_Icc]
      change 1 ≤ tableau i j ∧ tableau i j ≤ len i
      unfold tableau rowEntry
      split <;> omega
    · intro j hj k hk eq
      change j < len i at hj
      change k < len i at hk
      change tableau i j = tableau i k at eq
      by_cases thisj : j < amt i <;> by_cases thisk : k < amt i <;>
        simp only [tableau, rowEntry, thisj, thisk, if_true, if_false] at eq <;> omega
  · intro i i' j hi hj hj' hEq
    change j < len i at hj
    change j < len i' at hj'
    have hmi := hmem (by omega : 0 < len i)
    have hmj := hmem (by omega : 0 < len i')
    have tags := (htag hj).symm.trans ((congrArg (j + ·) hEq).trans (htag hj'))
    by_cases h0 : i = i₀
    · subst i
      have hn : i' ≠ i₀ := Ne.symm hi
      simp only [amt, if_pos rfl, hn, if_false, Nat.not_lt_zero, add_zero, length₀] at tags
      split at tags
      · exact hs.low_ne_special _ hmj tags.symm
      · exact hs.high_ne_special _ hmj tags.symm
    · by_cases h0' : i' = i₀
      · subst i'
        simp only [amt, if_pos rfl, h0, if_false, Nat.not_lt_zero, add_zero, length₀] at tags
        split at tags
        · exact hs.low_ne_special _ hmi tags
        · exact hs.high_ne_special _ hmi tags
      · simp only [amt, h0, h0', if_false] at tags
        by_cases jl : j < s (len i) <;> by_cases jr : j < s (len i') <;>
          simp only [jl, jr, if_true, if_false] at tags
        · exact hi (distinguish (by omega) (by omega) h0 h0'
            (hs.low_inj _ hmi _ hmj (by omega) tags))
        · exact hs.cross _ hmi _ hmj (by omega) tags
        · exact hs.cross _ hmj _ hmi (by omega) tags.symm
        · exact hi (distinguish (by omega) (by omega) h0 h0'
            (hs.high_inj _ hmi _ hmj tags))

end WideCore


namespace WideCore

open Finset
open scoped BigOperators
open OMA.S_opg_wide_partition_conjecture

private theorem sum_prefix_indices (L : List ℕ) (k : ℕ) :
    (L.take k).sum = ∑ j ∈ range k, L.getD j 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    by_cases hk : k < L.length
    · rw [List.sum_take_succ _ _ hk, List.getD_eq_getElem _ _ hk]
    · have h := Nat.le_of_not_gt hk
      rw [(List.take_eq_self_iff L).mpr h, (List.take_eq_self_iff L).mpr (h.trans (Nat.le_succ _)),
        List.getD_eq_default _ _ h, add_zero]

private theorem sum_clipped (m : Multiset ℕ) (t : ℕ) :
    ∑ j ∈ range t, m.countP (fun p => j < p) = (m.map (fun p => min t p)).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons b m ih =>
    have filtered : (range t).filter (fun j => j < b) = range (min t b) := by
      ext j
      simp
    have hclip : (∑ j ∈ range t, if j < b then (1 : ℕ) else 0) = min t b := by
      rw [← Finset.sum_filter, filtered,
        Finset.sum_const_nat (m := 1) (by intros; rfl), Finset.card_range, mul_one]
    simp_rw [Multiset.countP_cons, Finset.sum_add_distrib, ih, hclip,
      Multiset.map_cons, Multiset.sum_cons]
    omega

private theorem conjugate_sum (m : Multiset ℕ) {t : ℕ} (ht : t ≤ m.sup) :
    ((conjugate m).take t).sum = (m.map (fun p => min t p)).sum := by
  rw [sum_prefix_indices, ← sum_clipped]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j < t := mem_range.mp hj
  have hlen : j < (conjugate m).length := by simpa [conjugate] using hj'.trans_le ht
  rw [List.getD_eq_getElem _ _ hlen]
  simp [conjugate]

private theorem bound_prefix (L : List ℕ) (a t : ℕ) :
    (L.take t).sum ≤ t * a + (L.map (fun b => b - a)).sum := by
  induction L generalizing t with
  | nil => simp
  | cons b L ih =>
    cases t with
    | zero => simp
    | succ t =>
      simp only [List.take_succ_cons, List.sum_cons, List.map_cons, Nat.succ_mul]
      have h := ih t
      omega

private theorem stair_excess (a x t : ℕ) (ha : 0 < a) (hax : a ≤ x) (ht : t = x - a + 1) :
    ∑ b ∈ Icc 1 x, (b - a) = ∑ j ∈ range t, j := by
  have sub : Icc a x ⊆ Icc 1 x := by
    intro b hb
    simp only [Finset.mem_Icc] at hb ⊢
    omega
  calc
    _ = ∑ b ∈ Icc a x, (b - a) := by
      symm
      apply Finset.sum_subset sub
      intro b hb hba
      simp only [Finset.mem_Icc] at hb hba
      omega
    _ = _ := by
      symm
      apply Finset.sum_bij (fun j _ => a + j)
      · intro j hj
        simp only [mem_range] at hj
        simp only [mem_Icc]
        omega
      · intro i _ j _ eq
        omega
      · intro b hb
        simp only [mem_Icc] at hb
        refine ⟨b - a, ?_, by omega⟩
        simp only [mem_range]
        omega
      · intro j _
        omega

private theorem stair_count (x j : ℕ) :
    (Icc 1 x).val.countP (fun p => j < p) = x - j := by
  have h : (Icc 1 x).filter (fun p => j < p) = Icc (j + 1) x := by
    ext b
    simp only [mem_filter, mem_Icc]
    omega
  rw [Multiset.countP_eq_card_filter, ← Finset.filter_val, h]
  change (Icc (j + 1) x).card = x - j
  rw [Nat.card_Icc]
  omega

private theorem stair_clipped (a x t : ℕ) (ha : 0 < a) (hax : a ≤ x) (ht : t = x - a + 1) :
    ∑ b ∈ Icc 1 x, min t b = t * a + ∑ b ∈ Icc 1 x, (b - a) := by
  change (((Icc 1 x).val.map (fun b => min t b)).sum) = _
  rw [← sum_clipped, stair_excess a x t ha hax ht]
  simp_rw [stair_count]
  calc
    _ = ∑ j ∈ range t, (a + (t - 1 - j)) := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [mem_range] at hj
      omega
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_range_reflect (fun j : ℕ => j),
        Finset.sum_const_nat (m := a) (by intros; rfl), Finset.card_range]

private theorem finite_count (D : Finset ℕ) (b : ℕ) :
    D.val.count b = if b ∈ D then 1 else 0 := by
  by_cases hb : b ∈ D
  · rw [if_pos hb]
    exact Multiset.nodup_iff_count_eq_one.mp D.nodup b hb
  · rw [if_neg hb]
    exact Multiset.count_eq_zero_of_notMem hb

theorem unused_gap {lam : Multiset ℕ} {a : ℕ}
    (positive : ∀ b ∈ lam, 0 < b) (dup : lam.count a = 2)
    (others : ∀ b ≠ a, lam.count b ≤ 1) (wide : IsWide lam)
    {x : ℕ} (xmem : x ∈ lam.toFinset) (a_le_x : a ≤ x) (x_small : x < 2 * a)
    (used : Finset ℕ)
    (gaps : ∀ m ∈ used, 0 < m ∧ m < x ∧ m ∉ lam.toFinset)
    (total : ∑ m ∈ used, m = x - a) :
    ∃ m, 0 < m ∧ m < x ∧ m ∉ lam.toFinset ∧ m ∉ used := by
  classical
  by_contra hn
  let μ := lam.filter (· ≤ x)
  let t := x - a + 1
  have amem : a ∈ lam := Multiset.count_pos.mp (by omega)
  have a_pos : 0 < a := positive a amem
  have t_le_a : t ≤ a := by dsimp [t]; omega
  have xm : x ∈ μ := by
    exact Multiset.mem_filter.mpr ⟨Multiset.mem_toFinset.mp xmem, le_rfl⟩
  have t_sup : t ≤ μ.sup := by
    have := Multiset.le_sup xm
    dsimp [t]
    omega
  have used_lt {b : ℕ} (hb : b ∈ used) : b < t := by
    have h := Finset.single_le_sum (f := fun m : ℕ => m) (fun m _ => Nat.zero_le m) hb
    dsimp [t]
    omega
  have used_lt_a {b : ℕ} (hb : b ∈ used) : b < a := (used_lt hb).trans_le t_le_a
  have same_parts : μ + used.val = a ::ₘ (Icc 1 x).val := by
    apply Multiset.ext.mpr
    intro b
    rw [Multiset.count_add, Multiset.count_cons, finite_count, finite_count]
    by_cases large : x < b
    · have bne : b ≠ a := by omega
      have bn : b ∉ used := fun hb => by have := (gaps b hb).2.1; omega
      have bi : b ∉ Icc 1 x := by simp [mem_Icc]; omega
      simp [μ, large, bne, bn, bi]
    · have bx : b ≤ x := by omega
      rw [show μ.count b = lam.count b from Multiset.count_filter_of_pos bx]
      by_cases bz : b = 0
      · subst b
        have no_zero : 0 ∉ lam := fun h => (Nat.lt_irrefl 0) (positive 0 h)
        have not_used : 0 ∉ used := fun h => (Nat.lt_irrefl 0) (gaps 0 h).1
        simp [no_zero, not_used, a_pos.ne]
      · have bi : b ∈ Icc 1 x := mem_Icc.mpr ⟨by omega, bx⟩
        by_cases ba : b = a
        · subst b
          have bn : a ∉ used := fun h => (gaps a h).2.2 (Multiset.mem_toFinset.mpr amem)
          simp [dup, bn, bi]
        · by_cases present : b ∈ lam
          · have bn : b ∉ used := fun h => (gaps b h).2.2 (Multiset.mem_toFinset.mpr present)
            have hc : lam.count b = 1 := by
              have := Multiset.count_pos.mpr present
              have := others b ba
              omega
            simp [hc, bn, bi, ba]
          · have missing : b ∉ lam.toFinset := by simpa using present
            have blt : b < x := by
              by_contra! h
              have be : b = x := by omega
              exact missing (be.symm ▸ xmem)
            have hm : b ∈ used := by
              by_contra h
              exact hn ⟨b, by omega, blt, missing, h⟩
            simp [Multiset.count_eq_zero_of_notMem present, hm, bi, ba]
  have sums (F : ℕ → ℕ) :
      (μ.map F).sum + ∑ b ∈ used, F b = F a + ∑ b ∈ Icc 1 x, F b := by
    have h := congrArg (fun m : Multiset ℕ => (m.map F).sum) same_parts
    simpa only [Multiset.map_add, Multiset.sum_add, Multiset.map_cons, Multiset.sum_cons,
      Finset.sum] using h
  have shift_clipped :
      (μ.map (fun b => min t b)).sum = (∑ b ∈ Icc 1 x, min t b) + 1 := by
    have h := sums (fun b => min t b)
    have hsum : ∑ b ∈ used, min t b = ∑ b ∈ used, b := by
      apply Finset.sum_congr rfl
      intro b hb
      exact min_eq_right (used_lt hb).le
    rw [hsum, min_eq_left t_le_a, total] at h
    dsimp [t] at *
    omega
  have ex_eq :
      (μ.map (fun b => b-a)).sum = ∑ b ∈ Icc 1 x, (b-a) := by
    have h := sums (fun b => b-a)
    have he : ∑ b ∈ used, (b-a) = 0 := by
      apply Finset.sum_eq_zero
      intro b hb
      exact Nat.sub_eq_zero_of_le (used_lt_a hb).le
    simpa only [he, Nat.sub_self, add_zero, zero_add] using h
  have bound := bound_prefix (sortedParts μ) a t
  have sorted_ex : ((sortedParts μ).map (fun b => b-a)).sum = (μ.map (fun b => b-a)).sum := by
    change ((↑((sortedParts μ).map (fun b => b-a)) : Multiset ℕ).sum) = _
    rw [← Multiset.map_coe, sortedParts, Multiset.sort_eq]
  rw [sorted_ex, ex_eq, ← stair_clipped a x t a_pos a_le_x rfl] at bound
  have hwide := wide μ (Multiset.filter_le _ _) t
  rw [conjugate_sum μ t_sup, shift_clipped] at hwide
  omega

end WideCore


namespace WideCore

open OMA.S_opg_wide_partition_conjecture

theorem core_latin (lam : Multiset ℕ) (a : ℕ)
    (positive : ∀ b ∈ lam, 0 < b) (dup : lam.count a = 2)
    (others : ∀ b ≠ a, lam.count b ≤ 1)
    (small : ∀ b ∈ lam, b < 2 * a) (wide : IsWide lam) : IsLatin lam := by
  have ha : a ∈ lam := Multiset.count_pos.mp (by omega)
  obtain ⟨s, hs⟩ :=
    exists_finished (D := lam.toFinset) (positive a ha)
      (Multiset.mem_toFinset.mpr ha)
      (fun b hb => small b (Multiset.mem_toFinset.mp hb))
      (fun x hx hax used hused hsum =>
        unused_gap positive dup others wide hx hax
          (small x (Multiset.mem_toFinset.mp hx)) used hused hsum)
  exact shifts_latin dup others hs

end WideCore

theorem oma_aux_c9be172788 : OMA.R_opg_wide_partition_conjecture_R2.H2 := by
  intro _ lam a dup others _ wide
  exact WideExtension.reduce_to_small WideCore.core_latin lam.parts a
    (fun b hb => lam.parts_pos hb) dup others wide

theorem OMA.solution : OMA.R_opg_wide_partition_conjecture_R2_H2_R1.H2 := by
  dsimp only [OMA.R_opg_wide_partition_conjecture_R2_H2_R1.H2]
  intros
  have aux2 := oma_aux_c9be172788
  dsimp only [OMA.R_opg_wide_partition_conjecture_R2.H2] at aux2
  apply aux2
  all_goals assumption
