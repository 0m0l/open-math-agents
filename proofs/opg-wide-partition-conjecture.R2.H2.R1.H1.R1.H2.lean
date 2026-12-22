-- Provenance and credit: the sections marked "copied from the closed-row development",
-- "spliced from w_shiftchain.lean", and "Copied list/multiset preliminaries"
-- are the owner's own earlier drafts (@MBimrose), not another author's work.
-- Credit: @MBimrose
import OMAReductions.R_opg_wide_partition_conjecture_R2_H2_R1_H1_R1
import Mathlib

-- Residual wide-partition case: one doubled part `a ≥ 7`, all other parts
-- simple, parts on both sides of `a`, the covering condition, and `1 ∈ λ`.
-- Reuses the merged reduction R2.H2.R1.H1.R1 by @saques.
--
-- This file is the assembled proof: brick (A) core (a doubled part with a free slot),
-- brick (B) top-row insertion (Hall), brick (C) the list/multiset assembly, and
-- brick (D) the consecutive-run ("cascade") filling, which is proved in this file.


/-!
# Core `H2` case: a doubled part `a` with everything else simple and below `a`

Let `a ≥ 2` and let `L` be a multiset of distinct positive integers, all `< a`; put
`m = {a, a} + L`.  This file supplies the two facts the `H2` residual needs for this shape.

* `exists_gap_of_isWide`: if `m` is wide then `L` misses some value `c` with `1 ≤ c < a`.
  Otherwise `L` would contain the staircase `1, …, a-1`, so `m` would have `a + 1` parts
  while its largest part is only `a`.  But a wide multiset `s` of positive integers
  satisfies `s.card ≤ s.sup` (`card_le_sup_of_isWide`), which is a contradiction.
* `core_latin`: if moreover every value occurs at most once in `L`, then `m` is Latin.  The
  gap `c` from above is a free slot: both `c` and `c + a` avoid `m`.  So the doubled-`a`
  tableau construction `latin_of_doubled_with_free_slot` applies to the decomposition
  `m = hi ++ a :: a :: lo` produced by `decompose_unique_double` (here `hi` is empty, as all
  other parts are below `a`).

All definitions in this section are fully proved and checked.
-/

namespace OMA.R_opg_wide_partition_conjecture_R2_H2_R1_H1_R1

open OMA.S_opg_wide_partition_conjecture

open OMA.R_opg_wide_partition_conjecture_R2_H2_R1
  (card_le_sup_of_isWide decompose_unique_double latin_of_doubled_with_free_slot)

/-- Membership in the doubled part `{a, a}`. -/
private lemma mem_pair {a p : ℕ} : p ∈ ({a, a} : Multiset ℕ) ↔ p = a := by
  simp [Multiset.insert_eq_cons]

/-- The doubled part `{a, a}` consists of two copies of `a`. -/
private lemma count_pair {a b : ℕ} : ({a, a} : Multiset ℕ).count b = if b = a then 2 else 0 := by
  rw [Multiset.insert_eq_cons]
  by_cases h : b = a
  · simp [h]
  · simp [h]

/-- Counts in `{a, a} + L`, split into the doubled part and the remainder. -/
private lemma count_doubled_add {a : ℕ} (L : Multiset ℕ) (b : ℕ) :
    ((({a, a} : Multiset ℕ) + L).count b) = (if b = a then 2 else 0) + L.count b := by
  rw [Multiset.count_add, count_pair]

/-- If `m = {a, a} + L` is wide, with `L` simple and below `a`, then `L` misses a value of
`{1, …, a-1}`. -/
theorem exists_gap_of_isWide {a : ℕ} (ha : 2 ≤ a) {L : Multiset ℕ}
    (hLpos : ∀ p ∈ L, 1 ≤ p) (hLlt : ∀ p ∈ L, p < a)
    (hwide : IsWide (({a, a} : Multiset ℕ) + L)) :
    ∃ c, 1 ≤ c ∧ c < a ∧ L.count c = 0 := by
  classical
  set m : Multiset ℕ := ({a, a} : Multiset ℕ) + L with hm
  have hwidem : IsWide m := by rw [hm]; exact hwide
  -- `m` has positive parts and maximum at most `a`
  have hposm : ∀ p ∈ m, 0 < p := by
    intro p hp
    rw [hm, Multiset.mem_add] at hp
    rcases hp with hp | hp
    · have := mem_pair.mp hp
      omega
    · have := hLpos p hp
      omega
  have hpaircard : ({a, a} : Multiset ℕ).card = 2 := by
    simp [Multiset.insert_eq_cons]
  have hcardm : m.card = L.card + 2 := by
    rw [hm, Multiset.card_add, hpaircard]
    omega
  have hsupm : m.sup ≤ a := by
    rw [Multiset.sup_le]
    intro p hp
    rw [hm, Multiset.mem_add] at hp
    rcases hp with hp | hp
    · rw [mem_pair] at hp
      omega
    · have := hLlt p hp
      omega
  by_contra hcon
  push Not at hcon
  -- `hcon : ∀ c, 1 ≤ c → c < a → L.count c ≠ 0`
  -- hence the staircase `1, …, a-1` sits inside `L`
  have hstair : ((Finset.Icc 1 (a - 1)).val : Multiset ℕ) ≤ L := by
    rw [Multiset.le_iff_count]
    intro p
    rw [Multiset.count_eq_of_nodup (Finset.Icc 1 (a - 1)).nodup]
    by_cases hp : p ∈ ((Finset.Icc 1 (a - 1)).val : Multiset ℕ)
    · rw [if_pos hp]
      have hmem : p ∈ Finset.Icc 1 (a - 1) := by simpa using hp
      rw [Finset.mem_Icc] at hmem
      have hne := hcon p hmem.1 (by omega)
      omega
    · rw [if_neg hp]
      omega
  have hLcard : a - 1 ≤ L.card := by
    have hstaircard : ((Finset.Icc 1 (a - 1)).val : Multiset ℕ).card = a - 1 := by
      simp
    have h := Multiset.card_le_card hstair
    omega
  have hcs := card_le_sup_of_isWide m hposm hwidem
  omega

/-- **Core case.**  `{a, a} + L`, where `L` is a multiset of distinct positive parts below
`a`: if this multiset is wide then it is Latin. -/
theorem core_latin {a : ℕ} (ha : 2 ≤ a) {L : Multiset ℕ}
    (hLpos : ∀ p ∈ L, 1 ≤ p) (hLlt : ∀ p ∈ L, p < a) (hLcount : ∀ p ∈ L, L.count p = 1)
    (hwide : IsWide (({a, a} : Multiset ℕ) + L)) :
    IsLatin (({a, a} : Multiset ℕ) + L) := by
  classical
  set m : Multiset ℕ := ({a, a} : Multiset ℕ) + L with hm
  have hLnd : L.Nodup := Multiset.nodup_iff_count_eq_one.mpr hLcount
  have hnota : a ∉ L := by
    intro h
    have := hLlt a h
    omega
  have hposm : ∀ p ∈ m, 0 < p := by
    intro p hp
    rw [hm, Multiset.mem_add] at hp
    rcases hp with hp | hp
    · have := mem_pair.mp hp
      omega
    · have := hLpos p hp
      omega
  -- every element of `m` is either `a` itself or an element of `L`
  have hmem_core : ∀ x, x ∈ m ↔ x = a ∨ x ∈ L := by
    intro x
    rw [hm, Multiset.mem_add]
    constructor
    · rintro (hx | hx)
      · exact Or.inl (mem_pair.mp hx)
      · exact Or.inr hx
    · rintro (rfl | hx)
      · exact Or.inl (mem_pair.mpr rfl)
      · exact Or.inr hx
  -- `a` occurs twice in `m`, everything else at most once
  have hcounta : m.count a = 2 := by
    rw [hm, count_doubled_add, if_pos rfl, Multiset.count_eq_zero.mpr hnota]
  have hrest : ∀ b ≠ a, m.count b ≤ 1 := by
    intro b hb
    rw [hm, count_doubled_add, if_neg hb]
    by_cases hmem : b ∈ L
    · rw [Multiset.count_eq_one_of_mem hLnd hmem]
    · rw [Multiset.count_eq_zero.mpr hmem]
      omega
  obtain ⟨hi, lo, hmdec, hhi, hlo, hhi_gt, hlo_lt, hlo_pos⟩ :=
    decompose_unique_double m a hposm hcounta hrest
  -- the two parts of `m` sit inside the decomposition
  have hhi_sub : ∀ x ∈ hi, x ∈ m := by
    intro x hx
    rw [hmdec, Multiset.mem_coe]
    simp [hx]
  have hlo_sub : ∀ x ∈ lo, x ∈ m := by
    intro x hx
    rw [hmdec, Multiset.mem_coe]
    simp [hx]
  -- the gap found above is a free slot
  obtain ⟨c, hc1, hca, hcountc⟩ := exists_gap_of_isWide ha hLpos hLlt hwide
  have hcnotL : c ∉ L := (Multiset.count_eq_zero).mp hcountc
  have hcnotm : c ∉ m := by
    intro hc
    rcases (hmem_core c).mp hc with h | h
    · omega
    · exact hcnotL h
  have hslot : ∃ v, 1 ≤ v ∧ v < a ∧ v ∉ hi ∧ v ∉ lo ∧ v + a ∉ hi ∧ v + a ∉ lo := by
    refine ⟨c, hc1, hca, ?_, ?_, ?_, ?_⟩
    · intro hc
      have := hhi_gt c hc
      omega
    · intro hc
      exact hcnotm (hlo_sub c hc)
    · intro hc
      rcases (hmem_core (c + a)).mp (hhi_sub (c + a) hc) with h | h
      · omega
      · have := hLlt (c + a) h
        omega
    · intro hc
      have := hlo_lt (c + a) hc
      omega
  rw [hmdec]
  exact latin_of_doubled_with_free_slot a hi lo hhi hlo hhi_gt hlo_lt hlo_pos hslot

end OMA.R_opg_wide_partition_conjecture_R2_H2_R1_H1_R1


open OMA.S_opg_wide_partition_conjecture

/-- In a weakly decreasing list of naturals, `getD` is weakly decreasing. -/
lemma w2_getD_antitone {m : List ℕ} (hm : m.Pairwise (· ≥ ·)) :
    ∀ {i j : ℕ}, i ≤ j → m.getD j 0 ≤ m.getD i 0 := by
  intro i j hij
  rcases lt_or_eq_of_le hij with hij' | rfl
  · rcases lt_or_ge j m.length with hj | hj
    · have hi : i < m.length := lt_trans hij' hj
      have hrel := hm.rel_get_of_lt (a := ⟨i, hi⟩) (b := ⟨j, hj⟩) hij'
      have h1 : m.getD i 0 = m.get ⟨i, hi⟩ := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]
        rfl
      have h2 : m.getD j 0 = m.get ⟨j, hj⟩ := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]
        rfl
      rw [h1, h2]
      exact hrel
    · rw [List.getD_eq_default m 0 hj]
      exact Nat.zero_le _
  · exact le_rfl

/-- Sorting a multiset after adjoining a new top part. -/
lemma w2_sortedParts_add {μ : Multiset ℕ} {L : ℕ} (hle : ∀ p ∈ μ, p ≤ L) :
    sortedParts (μ + {L}) = L :: sortedParts μ := by
  have h : μ + {L} = L ::ₘ μ := by
    rw [Multiset.add_comm]
    exact Multiset.singleton_add L μ
  show (μ + {L}).sort (· ≥ ·) = L :: μ.sort (· ≥ ·)
  rw [h]
  exact Multiset.sort_cons L μ (· ≥ ·) (fun b hb => hle b hb)

/-- **Top-row insertion.**  If `μ` has a Latin tableau and `L` is wide enough
(`rowLen μ i + i + 1 ≤ L` for every row), then `μ + {L}` has a Latin tableau
whose first row is the new row of length `L` and whose remaining rows are the
rows of the tableau of `μ`, shifted down by one. -/
theorem latin_insert_top {μ : Multiset ℕ} {L : ℕ}
    (hpos : ∀ p ∈ μ, 1 ≤ p)
    (hle : ∀ p ∈ μ, p ≤ L)
    (hrow : ∀ i, i < (sortedParts μ).length → (sortedParts μ).getD i 0 + i + 1 ≤ L)
    (h : IsLatin μ) : IsLatin (μ + {L}) := by
  classical
  have hpos' : ∀ p ∈ μ, 1 ≤ p := hpos
  obtain ⟨T, hTrow, hTcol⟩ := h
  set m : List ℕ := sortedParts μ with hmdef
  have hpw : m.Pairwise (· ≥ ·) := by
    rw [hmdef]
    exact Multiset.pairwise_sort μ (· ≥ ·)
  have hpanti : ∀ {i j : ℕ}, i ≤ j → m.getD j 0 ≤ m.getD i 0 := w2_getD_antitone hpw
  have hrowLen : ∀ i, rowLen μ i = m.getD i 0 := by
    intro i
    show (sortedParts μ).getD i 0 = m.getD i 0
    rw [← hmdef]
  have hpzero : ∀ {i : ℕ}, m.length ≤ i → m.getD i 0 = 0 := fun hi =>
    List.getD_eq_default m 0 hi
  have hidx : ∀ {i j : ℕ}, j < m.getD i 0 → i < m.length := by
    intro i j hj
    by_contra hge
    rw [hpzero (by omega)] at hj
    omega
  have hp_le_L : ∀ i, m.getD i 0 ≤ L := by
    intro i
    rcases lt_or_ge i m.length with hi | hi
    · have h1 := hrow i hi
      omega
    · rw [hpzero hi]
      exact Nat.zero_le L
  -- the new sorted part list and the two kinds of rows
  have hmL : sortedParts (μ + {L}) = L :: m := by
    rw [w2_sortedParts_add hle, ← hmdef]
  have hr0 : rowLen (μ + {L}) 0 = L := by
    show (sortedParts (μ + {L})).getD 0 0 = L
    rw [hmL]
    rfl
  have hrsucc : ∀ i, rowLen (μ + {L}) (i + 1) = m.getD i 0 := by
    intro i
    show (sortedParts (μ + {L})).getD (i + 1) 0 = m.getD i 0
    rw [hmL, List.getD_cons_succ]
  -- values already present in column `j` among the rows of `μ`
  set F : ℕ → Finset ℕ := fun j =>
    ((Finset.range m.length).filter (fun i => j < m.getD i 0)).image (fun i => T i j)
    with hFdef
  have hFmem : ∀ {i j : ℕ}, i < m.length → j < m.getD i 0 → T i j ∈ F j := by
    intro i j hi hj
    rw [hFdef]
    exact Finset.mem_image.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hj⟩, rfl⟩
  have hFIcc : ∀ {j v : ℕ}, v ∈ F j → v ∈ Finset.Icc 1 L := by
    intro j v hv
    rw [hFdef] at hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hir, hij⟩ := Finset.mem_filter.mp hi
    have hcell := (hTrow i).1 j (by rw [hrowLen]; exact hij)
    rw [Finset.mem_Icc, hrowLen] at hcell
    rw [Finset.mem_Icc]
    exact ⟨hcell.1, le_trans hcell.2 (hp_le_L i)⟩
  -- Hall-type bound: a common value of `j ∈ s` lies in at most `L - #s` columns
  have key : ∀ s : Finset (Fin L),
      ((Finset.Icc 1 L).filter (fun v => ∀ j ∈ s, v ∈ F (j : ℕ))).card ≤ L - s.card := by
    intro s
    by_cases hs : s.Nonempty
    · set k : ℕ := s.card with hk
      have hk1 : 1 ≤ k := by rw [hk]; exact Finset.card_pos.mpr hs
      have hkL : k ≤ L := by
        rw [hk]
        calc s.card ≤ Fintype.card (Fin L) := Finset.card_le_univ s
          _ = L := Fintype.card_fin L
      have hsub : (Finset.Icc 1 L).filter (fun v => ∀ j ∈ s, v ∈ F (j : ℕ))
          ⊆ Finset.Icc 1 (m.getD (k - 1) 0) := by
        intro v hv
        obtain ⟨hvin, hvall⟩ := Finset.mem_filter.mp hv
        rw [Finset.mem_Icc] at hvin ⊢
        refine ⟨hvin.1, ?_⟩
        by_contra hbig
        -- every `j ∈ s` supplies a distinct row containing `v`
        have hex : ∀ j : s,
            ∃ i, i < m.length ∧ (j : ℕ) < m.getD i 0 ∧ v ≤ m.getD i 0 ∧ T i (j : ℕ) = v := by
          intro j
          have hvj : v ∈ F (j : ℕ) := hvall j j.2
          rw [hFdef] at hvj
          obtain ⟨i, hi, hTi⟩ := Finset.mem_image.mp hvj
          obtain ⟨hir, hij⟩ := Finset.mem_filter.mp hi
          have hcell := (hTrow i).1 (j : ℕ) (by rw [hrowLen]; exact hij)
          rw [Finset.mem_Icc, hrowLen, hTi] at hcell
          exact ⟨i, Finset.mem_range.mp hir, hij, hcell.2, hTi⟩
        choose g hgm hgj hgle hgT using hex
        have ginj : Function.Injective g := by
          intro a b hab
          have hTa : T (g b) (a : ℕ) = v := by
            rw [← hab]
            exact hgT a
          have hTb : T (g b) (b : ℕ) = v := hgT b
          have hxa : (a : ℕ) < rowLen μ (g b) := by
            rw [hrowLen]
            rw [← hab]
            exact hgj a
          have hxb : (b : ℕ) < rowLen μ (g b) := by
            rw [hrowLen]
            exact hgj b
          have heq : (a : ℕ) = (b : ℕ) := (hTrow (g b)).2 hxa hxb (hTa.trans hTb.symm)
          exact Subtype.ext (Fin.ext heq)
        have hcount : k ≤ ((Finset.range m.length).filter (fun i => v ≤ m.getD i 0)).card := by
          calc k = s.card := by rw [hk]
            _ = (Finset.univ : Finset s).card := by rw [Finset.card_univ, Fintype.card_coe]
            _ = ((Finset.univ : Finset s).image g).card := by
                rw [Finset.card_image_of_injective _ ginj]
            _ ≤ ((Finset.range m.length).filter (fun i => v ≤ m.getD i 0)).card := by
                apply Finset.card_le_card
                intro i hi
                obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hi
                exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hgm j), hgle j⟩
        have hRv : (Finset.range m.length).filter (fun i => v ≤ m.getD i 0)
            ⊆ Finset.range (k - 1) := by
          intro i hi
          obtain ⟨hir, hile⟩ := Finset.mem_filter.mp hi
          rw [Finset.mem_range] at hir ⊢
          by_contra hik
          have hanti := hpanti (i := k - 1) (j := i) (by omega)
          omega
        have hcard : ((Finset.range m.length).filter (fun i => v ≤ m.getD i 0)).card ≤ k - 1 := by
          calc ((Finset.range m.length).filter (fun i => v ≤ m.getD i 0)).card
              ≤ (Finset.range (k - 1)).card := Finset.card_le_card hRv
            _ = k - 1 := Finset.card_range (k - 1)
        omega
      calc ((Finset.Icc 1 L).filter (fun v => ∀ j ∈ s, v ∈ F (j : ℕ))).card
          ≤ (Finset.Icc 1 (m.getD (k - 1) 0)).card := Finset.card_le_card hsub
        _ = m.getD (k - 1) 0 := by rw [Nat.card_Icc]; omega
        _ ≤ L - k := by
            rcases lt_or_ge (k - 1) m.length with hlt | hge
            · have h1 := hrow (k - 1) hlt
              omega
            · rw [hpzero hge]
              omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      rw [hs]
      have hfil : (Finset.Icc 1 L).filter
          (fun v => ∀ j ∈ (∅ : Finset (Fin L)), v ∈ F (j : ℕ)) = Finset.Icc 1 L := by
        ext v
        simp
      rw [hfil, Nat.card_Icc, Finset.card_empty]
      omega
  -- Hall's theorem: pick a distinct allowed value for every column of the top row
  have hhall : ∀ s : Finset (Fin L),
      s.card ≤ (s.biUnion (fun j : Fin L => Finset.Icc 1 L \ F (j : ℕ))).card := by
    intro s
    have hEq : Finset.Icc 1 L \ s.biUnion (fun j : Fin L => Finset.Icc 1 L \ F (j : ℕ))
        = (Finset.Icc 1 L).filter (fun v => ∀ j ∈ s, v ∈ F (j : ℕ)) := by
      ext v
      simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨hv, hnu⟩
        exact ⟨hv, fun j hj => by
          by_contra hvj
          exact hnu ⟨j, hj, hv, hvj⟩⟩
      · rintro ⟨hv, hall⟩
        refine ⟨hv, ?_⟩
        rintro ⟨j, hj, -, hvj⟩
        exact hvj (hall j hj)
    have hsub' : s.biUnion (fun j : Fin L => Finset.Icc 1 L \ F (j : ℕ))
        ⊆ Finset.Icc 1 L := by
      intro v hv
      obtain ⟨j, -, hvj⟩ := Finset.mem_biUnion.mp hv
      exact (Finset.mem_sdiff.mp hvj).1
    have hIcc : (Finset.Icc 1 L).card = L := by
      rw [Nat.card_Icc]
      omega
    have h1 : (Finset.Icc 1 L \ s.biUnion (fun j : Fin L => Finset.Icc 1 L \ F (j : ℕ))).card
        = L - (s.biUnion (fun j : Fin L => Finset.Icc 1 L \ F (j : ℕ))).card := by
      rw [Finset.card_sdiff_of_subset hsub', hIcc]
    rw [hEq] at h1
    have hb : (s.biUnion (fun j : Fin L => Finset.Icc 1 L \ F (j : ℕ))).card ≤ L := by
      calc _ ≤ (Finset.Icc 1 L).card := Finset.card_le_card hsub'
        _ = L := hIcc
    have hsL : s.card ≤ L := by
      calc s.card ≤ Fintype.card (Fin L) := Finset.card_le_univ s
        _ = L := Fintype.card_fin L
    have hkey := key s
    have h2 : L - (s.biUnion (fun j : Fin L => Finset.Icc 1 L \ F (j : ℕ))).card ≤ L - s.card := by
      rw [← h1]
      exact hkey
    have h3 : L - (L - s.card) ≤ L - (L - (s.biUnion (fun j : Fin L => Finset.Icc 1 L \ F (j : ℕ))).card) :=
      Nat.sub_le_sub_left h2 L
    rw [Nat.sub_sub_self hsL, Nat.sub_sub_self hb] at h3
    exact h3
  obtain ⟨f, hfinj, hfmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective'
      (t := fun j : Fin L => Finset.Icc 1 L \ F (j : ℕ))).mp hhall
  have hfIcc : ∀ j : Fin L, f j ∈ Finset.Icc 1 L := fun j =>
    (Finset.mem_sdiff.mp (hfmem j)).1
  have hfnot : ∀ j : Fin L, f j ∉ F (j : ℕ) := fun j =>
    (Finset.mem_sdiff.mp (hfmem j)).2
  -- the new first row, total on `ℕ`
  let σ : ℕ → ℕ := fun j => if h : j < L then f ⟨j, h⟩ else 0
  have hσeq : ∀ j (hj : j < L), σ j = f ⟨j, hj⟩ := by
    intro j hj
    show (if h : j < L then f ⟨j, h⟩ else 0) = f ⟨j, hj⟩
    rw [dif_pos hj]
  have hσIcc : ∀ j (hj : j < L), σ j ∈ Finset.Icc 1 L := by
    intro j hj
    rw [hσeq j hj]
    exact hfIcc ⟨j, hj⟩
  have hσinj : Set.InjOn σ (Set.Iio L) := by
    intro x hx y hy hxy
    rw [Set.mem_Iio] at hx hy
    rw [hσeq x hx, hσeq y hy] at hxy
    have hfinj' : (⟨x, hx⟩ : Fin L) = ⟨y, hy⟩ := hfinj hxy
    exact congrArg Fin.val hfinj'
  let T' : ℕ → ℕ → ℕ := fun i j => if i = 0 then σ j else T (i - 1) j
  have hT'0 : ∀ j, T' 0 j = σ j := by
    intro j
    show (if (0 : ℕ) = 0 then σ j else T (0 - 1) j) = σ j
    rw [if_pos rfl]
  have hT'succ : ∀ i j, T' (i + 1) j = T i j := by
    intro i j
    show (if (i + 1) = 0 then σ j else T (i + 1 - 1) j) = T i j
    rw [if_neg (by omega), Nat.add_sub_cancel]
  refine ⟨T', ?_, ?_⟩
  · intro i
    rcases i with - | k
    · constructor
      · intro j hj
        rw [hr0] at hj
        rw [hT'0, hr0]
        exact hσIcc j hj
      · intro x hx y hy hxy
        rw [Set.mem_Iio, hr0] at hx hy
        rw [hT'0, hT'0] at hxy
        exact hσinj hx hy hxy
    · constructor
      · intro j hj
        have hj' : j < rowLen μ k := by
          rw [hrowLen]
          rw [← hrsucc k]
          exact hj
        have hcell := (hTrow k).1 j hj'
        rw [hT'succ, hrsucc k, ← hrowLen]
        exact hcell
      · intro x hx y hy hxy
        rw [Set.mem_Iio] at hx hy
        rw [hrsucc k] at hx hy
        rw [hT'succ, hT'succ] at hxy
        have hx' : x < rowLen μ k := by rw [hrowLen]; exact hx
        have hy' : y < rowLen μ k := by rw [hrowLen]; exact hy
        exact (hTrow k).2 hx' hy' hxy
  · intro i i' j hne hji hji'
    rcases i with - | a <;> rcases i' with - | b
    · exact fun h => hne rfl
    · have hjiL : j < L := by rwa [hr0] at hji
      have hjib : j < m.getD b 0 := by rwa [hrsucc b] at hji'
      have hbj : b < m.length := hidx hjib
      have htbj : T b j ∈ F j := hFmem hbj hjib
      have hfnotj : f ⟨j, hjiL⟩ ∉ F j := hfnot ⟨j, hjiL⟩
      rw [hT'0, hT'succ, hσeq j hjiL]
      intro heq
      exact hfnotj (by rw [heq]; exact htbj)
    · have hja : j < m.getD a 0 := by rwa [hrsucc a] at hji
      have hjiL : j < L := by rwa [hr0] at hji'
      have haj : a < m.length := hidx hja
      have htaj : T a j ∈ F j := hFmem haj hja
      have hfnotj : f ⟨j, hjiL⟩ ∉ F j := hfnot ⟨j, hjiL⟩
      rw [hT'0, hT'succ, hσeq j hjiL]
      intro heq
      exact hfnotj (by rw [← heq]; exact htaj)
    · have hab : a ≠ b := by
        rintro rfl
        exact hne rfl
      have hja : j < m.getD a 0 := by rwa [hrsucc a] at hji
      have hjb : j < m.getD b 0 := by rwa [hrsucc b] at hji'
      rw [hT'succ, hT'succ]
      exact hTcol a b j hab (by rw [hrowLen]; exact hja) (by rw [hrowLen]; exact hjb)

/-- Variant of `latin_insert_top` with the row bound phrased in terms of
strict positivity of the row length (equivalent, since every part is positive). -/
theorem latin_insert_top' {μ : Multiset ℕ} {L : ℕ}
    (hpos : ∀ p ∈ μ, 1 ≤ p)
    (hle : ∀ p ∈ μ, p ≤ L)
    (hrow : ∀ i, 0 < rowLen μ i → rowLen μ i + i + 1 ≤ L)
    (h : IsLatin μ) : IsLatin (μ + {L}) := by
  refine latin_insert_top hpos hle (fun i hi => hrow i ?_) h
  have hm : (sortedParts μ).getD i 0 ∈ μ := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    exact (Multiset.mem_sort (s := μ) (a := (sortedParts μ)[i]) (· ≥ ·)).mp
      (List.getElem_mem hi)
  have h1 : 1 ≤ rowLen μ i := by
    show 1 ≤ (sortedParts μ).getD i 0
    exact hpos _ hm
  omega

open OMA.S_opg_wide_partition_conjecture

namespace OMA.R_opg_wide_partition_conjecture_R2_H2_R1_H1_R1

/-! ## List plumbing -/

lemma pairwise_gt_append {l₁ l₂ : List ℕ} (h₁ : l₁.Pairwise (· > ·)) (h₂ : l₂.Pairwise (· > ·))
    (h : ∀ x ∈ l₁, ∀ y ∈ l₂, x > y) : (l₁ ++ l₂).Pairwise (· > ·) :=
  List.pairwise_append.mpr ⟨h₁, h₂, h⟩

lemma pairwise_ge_append {l₁ l₂ : List ℕ} (h₁ : l₁.Pairwise (· ≥ ·)) (h₂ : l₂.Pairwise (· ≥ ·))
    (h : ∀ x ∈ l₁, ∀ y ∈ l₂, x ≥ y) : (l₁ ++ l₂).Pairwise (· ≥ ·) :=
  List.pairwise_append.mpr ⟨h₁, h₂, h⟩

lemma pairwise_ge_of_gt {l : List ℕ} (h : l.Pairwise (· > ·)) : l.Pairwise (· ≥ ·) := by
  induction h with
  | nil => exact List.Pairwise.nil
  | cons h1 _ ih => exact List.Pairwise.cons (fun b hb => le_of_lt (h1 b hb)) ih

lemma nodup_of_pairwise_gt {l : List ℕ} (h : l.Pairwise (· > ·)) : l.Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | cons h1 _ ih =>
    exact List.nodup_cons.mpr ⟨fun hc => by have := h1 _ hc; omega, ih⟩

lemma coe_pair (a : ℕ) : (([a, a] : List ℕ) : Multiset ℕ) = ({a, a} : Multiset ℕ) := by
  rw [show ([a, a] : List ℕ) = [a] ++ [a] from rfl, ← Multiset.coe_add, Multiset.coe_singleton,
    Multiset.singleton_add, Multiset.insert_eq_cons]

/-! ## 1. The staircase bound for a strictly decreasing list -/

private lemma getD_add_index_lt_aux : ∀ (l : List ℕ) (B : ℕ), l.Pairwise (· > ·) →
    (∀ x ∈ l, x < B) → ∀ i, i < l.length → l.getD i 0 + i + 1 ≤ B
  | [], B, _, _, i, hi => by simp at hi
  | a :: t, B, hmono, hlt, i, hi => by
    obtain ⟨hrel, hmono'⟩ := List.pairwise_cons.mp hmono
    have haB : a < B := hlt a (by simp)
    rcases i with _ | j
    · rw [List.getD_cons_zero]
      omega
    · have hj : j < t.length := by simpa using hi
      have hlt' : ∀ x ∈ t, x < B - 1 := by
        intro x hx
        have := hrel x hx
        omega
      have hih := getD_add_index_lt_aux t (B - 1) hmono' hlt' j hj
      rw [List.getD_cons_succ]
      omega

/-- **Deliverable (1).**  A strictly decreasing list whose entries are all below `B`
satisfies the staircase bound `l.getD i 0 + i + 1 ≤ B`. -/
lemma getD_add_index_lt {l : List ℕ} {B : ℕ} (hmono : l.Pairwise (· > ·))
    (hlt : ∀ x ∈ l, x < B) : ∀ i, i < l.length → l.getD i 0 + i + 1 ≤ B :=
  getD_add_index_lt_aux l B hmono hlt

/-! ## 2. `sortedParts` of a non-increasing list -/

/-- **Deliverable (2).**  Sorting a non-increasing multiset gives back the list. -/
lemma sortedParts_of_pairwise_ge {l : List ℕ} (h : l.Pairwise (· ≥ ·)) :
    sortedParts (l : Multiset ℕ) = l := by
  show (l : Multiset ℕ).sort (· ≥ ·) = l
  rw [Multiset.coe_sort]
  exact List.mergeSort_eq_self (r := (· ≥ ·)) h

/-! ## 3. The staircase bound for `done ++ run ++ [a, a] ++ lo` -/

/-- **Deliverable (3).**  Staircase bound for the assembled shape: `done` and `run` are
strictly decreasing blocks of parts above `a`, `lo` is a strictly decreasing block of
parts below `a`, and `a`, read as a row index shifted by `k + t + 2`, still fits below
`x`.  Then every row of `done ++ run ++ [a, a] ++ lo` is at most `x` wide. -/
lemma row_bound {a x k t : ℕ} {done run lo : List ℕ}
    (hdone : done.Pairwise (· > ·)) (hrun : run.Pairwise (· > ·)) (hlo : lo.Pairwise (· > ·))
    (hdr : ∀ y ∈ done, ∀ z ∈ run, y > z)
    (hbig : ∀ y ∈ done ++ run, a < y)
    (hloa : ∀ z ∈ lo, z < a)
    (hdx : ∀ y ∈ done, y < x) (hrx : ∀ z ∈ run, z < x)
    (hdlen : done.length = k) (hrlen : run.length = t)
    (hax : a + t + k + 2 ≤ x) :
    ∀ i, i < (done ++ run ++ [a, a] ++ lo).length →
      (done ++ run ++ [a, a] ++ lo).getD i 0 + i + 1 ≤ x := by
  intro i hi
  -- split the shape as `(done ++ run ++ [a]) ++ ([a] ++ lo)`
  have hsplit : done ++ run ++ [a, a] ++ lo = (done ++ run ++ [a]) ++ ([a] ++ lo) := by
    rw [List.append_assoc (done ++ run) [a, a] lo,
      List.append_assoc (done ++ run) [a] ([a] ++ lo)]
    rfl
  rw [hsplit] at hi ⊢
  have hd_gt : (done ++ run).Pairwise (· > ·) := pairwise_gt_append hdone hrun hdr
  have hax' : a < x := by omega
  -- first block: `done ++ run ++ [a]`
  have hA_gt : (done ++ run ++ [a]).Pairwise (· > ·) :=
    pairwise_gt_append hd_gt (List.pairwise_singleton _ _) fun y hy z hz => by
      have hz' : z = a := List.mem_singleton.mp hz
      subst hz'
      exact hbig y hy
  have hA_lt : ∀ y ∈ done ++ run ++ [a], y < x := by
    intro y hy
    rw [List.mem_append] at hy
    rcases hy with hy | hy
    · rw [List.mem_append] at hy
      rcases hy with hy | hy
      · exact hdx y hy
      · exact hrx y hy
    · have hy' : y = a := List.mem_singleton.mp hy
      omega
  -- second block: `[a] ++ lo`
  have hB_gt : ([a] ++ lo).Pairwise (· > ·) :=
    pairwise_gt_append (List.pairwise_singleton _ _) hlo fun y hy z hz => by
      have hy' : y = a := List.mem_singleton.mp hy
      subst hy'
      have := hloa z hz
      omega
  have hB_lt : ∀ y ∈ [a] ++ lo, y < a + 1 := by
    intro y hy
    rw [List.mem_append] at hy
    rcases hy with hy | hy
    · have hy' : y = a := List.mem_singleton.mp hy
      omega
    · have := hloa y hy
      omega
  have hlenA : (done ++ run ++ [a]).length = k + t + 1 := by
    simp only [List.length_append, List.length_singleton, hdlen, hrlen]
  by_cases hiA : i < (done ++ run ++ [a]).length
  · rw [List.getD_append _ _ _ _ hiA]
    exact getD_add_index_lt hA_gt hA_lt i hiA
  · have hiA' : (done ++ run ++ [a]).length ≤ i := by omega
    rw [List.getD_append_right _ _ _ _ hiA']
    have hj : i - (done ++ run ++ [a]).length < ([a] ++ lo).length := by
      rw [List.length_append] at hi
      omega
    have hb := getD_add_index_lt hB_gt hB_lt (i - (done ++ run ++ [a]).length) hj
    omega

/-! ## 4. The pigeonhole (cardinality) bound -/

/-- **Deliverable (4), used form.**  `k` parts above `a` (in `done`) and `t` parts above
`a` (in `run`), all distinct and all below `x`, plus the single value `a + t + 1`
(which is neither in `done` nor in `run`, and is itself `< x`), are `k + t + 1` distinct
integers in `(a, x)`; hence `a + t + k + 2 ≤ x`. -/
lemma count_bound' {a t k x : ℕ} {done run : List ℕ}
    (hdone : done.Nodup) (hrun : run.Nodup)
    (hdisj : ∀ y ∈ done, y ∉ run)
    (hdlen : done.length = k) (hrlen : run.length = t)
    (hdgt : ∀ y ∈ done, a < y) (hrgt : ∀ z ∈ run, a < z)
    (hdlt : ∀ y ∈ done, y < x) (hrlt : ∀ z ∈ run, z < x)
    (hnotd : a + t + 1 ∉ done) (hnotr : a + t + 1 ∉ run)
    (hxt : a + t + 1 < x) : a + t + k + 2 ≤ x := by
  have hcardd : done.toFinset.card = k := by
    rw [List.toFinset_card_of_nodup hdone, hdlen]
  have hcardr : run.toFinset.card = t := by
    rw [List.toFinset_card_of_nodup hrun, hrlen]
  have hdj : Disjoint done.toFinset run.toFinset := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    exact hdisj y (List.mem_toFinset.mp hy1) (List.mem_toFinset.mp hy2)
  have hnot : a + t + 1 ∉ done.toFinset ∪ run.toFinset := by
    rw [Finset.mem_union, not_or]
    exact ⟨fun h => hnotd (List.mem_toFinset.mp h), fun h => hnotr (List.mem_toFinset.mp h)⟩
  have hcard : (insert (a + t + 1) (done.toFinset ∪ run.toFinset)).card = k + t + 1 := by
    rw [Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint hdj, hcardd, hcardr]
  have hsub : insert (a + t + 1) (done.toFinset ∪ run.toFinset) ⊆ Finset.Ioo a x := by
    intro y hy
    rw [Finset.mem_insert, Finset.mem_union] at hy
    rw [Finset.mem_Ioo]
    rcases hy with rfl | hy | hy
    · omega
    · exact ⟨hdgt y (List.mem_toFinset.mp hy), hdlt y (List.mem_toFinset.mp hy)⟩
    · exact ⟨hrgt y (List.mem_toFinset.mp hy), hrlt y (List.mem_toFinset.mp hy)⟩
  have hle := Finset.card_le_card hsub
  rw [hcard, Nat.card_Ioo] at hle
  omega

/-- **Deliverable (4), as stated in the brief.**  The `k` parts of `done` are all `> a + t + 1`,
and the `t` parts of `run` lie in `(a, a + t]` (so none of them is `a + t + 1`); together
with the value `a + t + 1` itself this gives `k + t + 1` distinct integers below `x`, hence
`a + t + k + 2 ≤ x`. -/
lemma count_bound {a t k x : ℕ} {done run : List ℕ}
    (hdone : done.Nodup) (hrun : run.Nodup)
    (hdisj : ∀ y ∈ done, y ∉ run)
    (hdlen : done.length = k) (hrlen : run.length = t)
    (hdgt : ∀ y ∈ done, a + t + 1 < y) (hrgt : ∀ z ∈ run, a < z)
    (hrle : ∀ z ∈ run, z ≤ a + t)
    (hdlt : ∀ y ∈ done, y < x) (hrlt : ∀ z ∈ run, z < x)
    (hxt : a + t + 1 < x) : a + t + k + 2 ≤ x :=
  count_bound' hdone hrun hdisj hdlen hrlen
    (fun y hy => by have := hdgt y hy; omega)
    hrgt hdlt hrlt
    (fun h => by have := hdgt _ h; omega)
    (fun h => by have := hrle _ h; omega)
    hxt

/-! ## 5. Inserting all of `todo` -/

/-- **Deliverable (5).**  With `done` the parts already inserted (all `> a + t + 1`) and
`todo` the parts still to insert (in increasing order, all `> a + t + 1`, all above every
part of `done`), each step inserts the head of `todo` with `hins` on top of the current
shape; `mu` is the current shape, whose row lengths are bounded by the head `x` of `todo`
via `count_bound` + `row_bound`.

Hypotheses added to the brief's statement (reported in the result):
`hlo1 : ∀ z ∈ lo, 1 ≤ z` and `ha : 1 ≤ a` (positivity of the parts of `mu`), and
`hrunt : ∀ z ∈ run, z ≤ a + t` (the `run` block lies below the pending parts, so it is
`≤ x` and does not meet `a + t + 1`). -/
lemma insert_all {a t : ℕ} {run lo : List ℕ}
    (hrun : run.Pairwise (· > ·)) (hruna : ∀ z ∈ run, a < z)
    (hrunt : ∀ z ∈ run, z ≤ a + t) (hrt : run.length = t)
    (hlo : lo.Pairwise (· > ·)) (hloa : ∀ z ∈ lo, z < a) (hlo1 : ∀ z ∈ lo, 1 ≤ z)
    (ha : 1 ≤ a)
    (hins : ∀ (mu : Multiset ℕ) (L : ℕ), (∀ p ∈ mu, 1 ≤ p) → (∀ p ∈ mu, p ≤ L) →
      (∀ i, i < (sortedParts mu).length → (sortedParts mu).getD i 0 + i + 1 ≤ L) →
      IsLatin mu → IsLatin (mu + {L})) :
    ∀ (todo done : List ℕ), done.Pairwise (· > ·) → todo.Pairwise (· < ·) →
      (∀ y ∈ done, a + t + 1 < y) → (∀ y ∈ todo, a + t + 1 < y) →
      (∀ y ∈ done, ∀ z ∈ todo, y < z) →
      IsLatin (↑done + ↑run + ({a, a} : Multiset ℕ) + ↑lo) →
      IsLatin (↑done + ↑todo + ↑run + ({a, a} : Multiset ℕ) + ↑lo) := by
  intro todo
  induction todo with
  | nil =>
    intro done _ _ _ _ _ hlat
    simpa using hlat
  | cons x rest ih =>
    intro done hd hdinc hdgt hxgt hcross hlat
    obtain ⟨hx_lt_rest, hrest_inc⟩ := List.pairwise_cons.mp hdinc
    have hx_gt1 : a + t + 1 < x := hxgt x (by simp)
    have hxgt_rest : ∀ z ∈ rest, a + t + 1 < z := fun z hz => hxgt z (by simp [hz])
    have hdone_lt_x : ∀ y ∈ done, y < x := fun y hy => hcross y hy x (by simp)
    have hrun_lt_x : ∀ z ∈ run, z < x := fun z hz => by have := hrunt z hz; omega
    have hdone_gt_a : ∀ y ∈ done, a < y := fun y hy => by have := hdgt y hy; omega
    have hdisj : ∀ y ∈ done, y ∉ run := fun y hy hyr => by
      have h1 := hdgt y hy
      have h2 := hrunt y hyr
      omega
    -- the head `x` is at least `a + t + done.length + 2`
    have hk : a + t + done.length + 2 ≤ x :=
      count_bound (nodup_of_pairwise_gt hd) (nodup_of_pairwise_gt hrun) hdisj rfl hrt
        hdgt hruna hrunt hdone_lt_x hrun_lt_x hx_gt1
    -- the current shape and its list form
    set mu : Multiset ℕ := ↑done + ↑run + ({a, a} : Multiset ℕ) + ↑lo with hmu
    have hmu_eq : mu = ((done ++ run ++ [a, a] ++ lo : List ℕ) : Multiset ℕ) := by
      rw [hmu, ← Multiset.coe_add, ← Multiset.coe_add, ← Multiset.coe_add, coe_pair]
    have hdec : (done ++ run ++ [a, a] ++ lo).Pairwise (· ≥ ·) := by
      have hA : (done ++ run).Pairwise (· ≥ ·) :=
        pairwise_ge_append (pairwise_ge_of_gt hd) (pairwise_ge_of_gt hrun) fun y hy z hz => by
          have h1 := hdgt y hy
          have h2 := hrunt z hz
          omega
      have hAB : ((done ++ run) ++ ([a, a] ++ lo)).Pairwise (· ≥ ·) := by
        refine pairwise_ge_append hA ?_ fun y hy z hz => ?_
        · have hB : ([a, a] ++ lo).Pairwise (· ≥ ·) :=
            pairwise_ge_append (by simp) (pairwise_ge_of_gt hlo) fun y hy z hz => by
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
              rcases hy with rfl | rfl
              · have := hloa z hz; omega
              · have := hloa z hz; omega
          exact hB
        · have hy_gt : a < y := by
            rw [List.mem_append] at hy
            rcases hy with h | h
            · have := hdgt y h; omega
            · exact hruna y h
          rw [List.mem_append] at hz
          rcases hz with hz | hz
          · have hz' : z = a := by
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
              rcases hz with rfl | rfl
              · rfl
              · rfl
            subst hz'
            omega
          · have := hloa z hz
            omega
      simpa only [List.append_assoc] using hAB
    -- the three inputs of `hins`
    have hmem_mu : ∀ p : ℕ, p ∈ mu ↔ p ∈ done ∨ p ∈ run ∨ p = a ∨ p ∈ lo := by
      intro p
      rw [hmu]
      simp only [Multiset.mem_add, Multiset.mem_coe, Multiset.insert_eq_cons, Multiset.mem_cons,
        Multiset.mem_singleton]
      tauto
    have hpos : ∀ p ∈ mu, 1 ≤ p := by
      intro p hp
      rcases (hmem_mu p).mp hp with h | h | rfl | h
      · have := hdgt p h; omega
      · have := hruna p h; omega
      · omega
      · exact hlo1 p h
    have hmax : ∀ p ∈ mu, p ≤ x := by
      intro p hp
      rcases (hmem_mu p).mp hp with h | h | rfl | h
      · exact le_of_lt (hdone_lt_x p h)
      · have := hrunt p h; omega
      · omega
      · have := hloa p h; omega
    have hrow : ∀ i, i < (sortedParts mu).length →
        (sortedParts mu).getD i 0 + i + 1 ≤ x := by
      intro i hi
      have hsp : sortedParts mu = done ++ run ++ [a, a] ++ lo := by
        rw [hmu_eq, sortedParts_of_pairwise_ge hdec]
      rw [hsp] at hi ⊢
      exact row_bound hd hrun hlo
        (fun y hy z hz => by have := hdgt y hy; have := hrunt z hz; omega)
        (fun y hy => by
          rw [List.mem_append] at hy
          rcases hy with h | h
          · exact hdone_gt_a y h
          · exact hruna y h)
        hloa hdone_lt_x hrun_lt_x rfl hrt hk i hi
    -- one insertion
    have hstep : IsLatin ((↑done + ↑run + ({a, a} : Multiset ℕ) + ↑lo) + {x}) :=
      hins mu x hpos hmax hrow hlat
    have hcons_coe : ((x :: done : List ℕ) : Multiset ℕ) = {x} + ↑done := by
      rw [← Multiset.cons_coe, ← Multiset.singleton_add]
    have hgo : IsLatin (((x :: done : List ℕ) : Multiset ℕ) + ↑run +
        ({a, a} : Multiset ℕ) + ↑lo) := by
      rw [hcons_coe]
      have key : (({x} + ↑done) + ↑run + ({a, a} : Multiset ℕ) + ↑lo)
          = (↑done + ↑run + ({a, a} : Multiset ℕ) + ↑lo) + {x} := by
        ac_rfl
      rw [key]
      exact hstep
    -- induction hypothesis
    have hd' : (x :: done).Pairwise (· > ·) :=
      List.pairwise_cons.mpr ⟨fun y hy => hcross y hy x (by simp), hd⟩
    have hres := ih (x :: done) hd' hrest_inc
      (fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hx_gt1
        · exact hdgt y hy)
      hxgt_rest
      (fun y hy z hz => by
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hx_lt_rest z hz
        · exact hcross y hy z (by simp [hz]))
      hgo
    have hcoe2 : ((x :: rest : List ℕ) : Multiset ℕ) = {x} + ↑rest := by
      rw [← Multiset.cons_coe, ← Multiset.singleton_add]
    rw [hcons_coe] at hres
    rw [hcoe2]
    have key : ↑done + ({x} + ↑rest) + ↑run + ({a, a} : Multiset ℕ) + ↑lo
        = ({x} + ↑done) + ↑rest + ↑run + ({a, a} : Multiset ℕ) + ↑lo := by
      ac_rfl
    rw [key]
    exact hres

/-! ## Glue: the residual `H2` from the three tableau bricks

Everything tableau-theoretic is taken as a hypothesis:
`hcore` (core family `{a, a} + L`), `hin` (`latin_insert_top`) and `hcasc`
(the cascade family `{a+1, …, a+t} + {a, a} + L`).  What is proved here is the
arithmetic of the split of `lam.parts` into

  `rest` (parts above the first gap) + `run` (the consecutive staircase
  `a+1, …, a+t`) + `{a, a}` + `lo` (parts below `a`),

i.e. the instantiation of `insert_all`. -/

open OMA.R_opg_wide_partition_conjecture_R2_H2_R1

/-- `IsWide` passes to sub-multisets. -/
lemma isWide_of_le {m m' : Multiset ℕ} (hw : IsWide m) (h : m' ≤ m) : IsWide m' :=
  fun μ hμ => hw μ (le_trans hμ h)

/-- Every part of a multiset of naturals is at most the total sum. -/
lemma le_sum_of_mem {c : ℕ} {m : Multiset ℕ} (h : c ∈ m) : c ≤ m.sum := by
  induction m using Multiset.induction_on with
  | empty => simp at h
  | cons b s ih =>
    rw [Multiset.sum_cons]
    rcases Multiset.mem_cons.mp h with h' | h'
    · subst h'
      omega
    · have := ih h'
      omega

/-- If `1 ∈ m` and `m = hi + {a,a} + lo` with all parts of `hi` above `a ≥ 2`, then `1 ∈ lo`. -/
lemma one_mem_lo {m : Multiset ℕ} {a : ℕ} {hi lo : List ℕ}
    (hsplit : m = (↑hi : Multiset ℕ) + ({a, a} : Multiset ℕ) + (↑lo : Multiset ℕ))
    (hi_above : ∀ c ∈ hi, a < c) (ha : 2 ≤ a) (hone : (1 : ℕ) ∈ m) :
    (1 : ℕ) ∈ (↑lo : Multiset ℕ) := by
  rw [hsplit] at hone
  rcases Multiset.mem_add.mp hone with h | h
  · rcases Multiset.mem_add.mp h with h1 | h2
    · have hmem : (1 : ℕ) ∈ hi := by simpa using h1
      have := hi_above 1 hmem
      omega
    · have hpair : ({a, a} : Multiset ℕ) = a ::ₘ a ::ₘ 0 := by
        simp [Multiset.insert_eq_cons]
      rw [hpair] at h2
      rcases Multiset.mem_cons.mp h2 with h2 | h2
      · omega
      · rcases Multiset.mem_cons.mp h2 with h2 | h2
        · omega
        · exact absurd h2 (Multiset.notMem_zero 1)
  · exact h

/-- **The residual `H2` follows from the three tableau bricks.** -/
theorem h2_tableau_from_bricks
    (hcore : ∀ {a : ℕ} {L : Multiset ℕ}, 2 ≤ a → (∀ p ∈ L, 1 ≤ p) → (∀ p ∈ L, p < a) →
          (∀ p ∈ L, L.count p = 1) → IsWide (({a, a} : Multiset ℕ) + L) →
          IsLatin (({a, a} : Multiset ℕ) + L))
    (hin : ∀ (mu : Multiset ℕ) (L : ℕ), (∀ p ∈ mu, 1 ≤ p) → (∀ p ∈ mu, p ≤ L) →
          (∀ i, i < (sortedParts mu).length → (sortedParts mu).getD i 0 + i + 1 ≤ L) →
          IsLatin mu → IsLatin (mu + {L}))
    (hcasc : ∀ {a t : ℕ}, 3 ≤ a → 1 ≤ t → ∀ L : Multiset ℕ, (∀ p ∈ L, 1 ≤ p) →
          (∀ p ∈ L, p < a) → (∀ p ∈ L, L.count p = 1) →
          (1 : ℕ) ∈ L →
          IsWide (((Finset.Icc (a+1) (a+t)).val : Multiset ℕ) + ({a, a} : Multiset ℕ) + L) →
          IsLatin (((Finset.Icc (a+1) (a+t)).val : Multiset ℕ) + ({a, a} : Multiset ℕ) + L))
    (n : ℕ) (lam : Nat.Partition n) (a : ℕ) (_ha : 7 ≤ a)
    (hcount : lam.parts.count a = 2) (hrest : ∀ b ≠ a, lam.parts.count b ≤ 1)
    (_hlo : ∃ b ∈ lam.parts, b < a) (_hhi : ∃ b ∈ lam.parts, a < b)
    (_hcover : ∀ v, 1 ≤ v → v < a → v ∉ lam.parts → v + a ∈ lam.parts)
    (hone : 1 ∈ lam.parts) (hw : IsWide lam.parts) : IsLatin lam.parts := by
  classical
  -- 1. decompose `lam.parts` at the doubled part `a`
  obtain ⟨hi, lo, hdec, hi_dec, lo_dec, hi_above, lo_below, lo_pos⟩ :=
    decompose_unique_double lam.parts a (fun p hp => lam.parts_pos hp) hcount hrest
  have hsplit : lam.parts = (↑hi : Multiset ℕ) + ({a, a} : Multiset ℕ) + (↑lo : Multiset ℕ) := by
    rw [hdec, show hi ++ a :: a :: lo = hi ++ ([a, a] ++ lo) from rfl]
    rw [← coe_pair, ← Multiset.coe_add, ← Multiset.coe_add, Multiset.add_assoc]
  have ha_mem : a ∈ lam.parts := Multiset.one_le_count_iff_mem.mp (by omega)
  have hpart_iff : ∀ c, c ∈ lam.parts ↔ c ∈ hi ∨ c = a ∨ c ∈ lo := by
    intro c
    rw [hdec]
    simp only [Multiset.mem_coe, List.mem_append, List.mem_cons]
    tauto
  have hi_iff : ∀ c, c ∈ hi ↔ c ∈ lam.parts ∧ a < c := by
    intro c
    constructor
    · intro hc
      exact ⟨(hpart_iff c).mpr (Or.inl hc), hi_above c hc⟩
    · rintro ⟨hc, hlt⟩
      rcases (hpart_iff c).mp hc with h | h | h
      · exact h
      · omega
      · have := lo_below c h
        omega
  -- 2. the first gap above `a`: `b = Nat.find`, `t = b - 1`
  have hbex : ∃ m, a + m ∉ lam.parts := by
    refine ⟨lam.parts.sum + 1, ?_⟩
    intro hmem
    have hle := le_sum_of_mem hmem
    omega
  let b : ℕ := Nat.find hbex
  have hb_nmem : a + b ∉ lam.parts := Nat.find_spec hbex
  have hb_mem : ∀ j, j < b → a + j ∈ lam.parts := by
    intro j hj
    exact of_not_not (Nat.find_min hbex hj)
  have hb_pos : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · exfalso
      rw [h] at hb_nmem
      exact hb_nmem (by simpa using ha_mem)
    · exact h
  set t : ℕ := b - 1 with ht_def
  have hrun_nmem : a + t + 1 ∉ lam.parts := by
    rw [show a + t + 1 = a + b from by omega]
    exact hb_nmem
  have hrun_mem : ∀ j, j ≤ t → a + j ∈ lam.parts := by
    intro j hj
    exact hb_mem j (by omega)
  -- 3. the staircase `run = [a+t, …, a+1]`
  set run : List ℕ := (List.range' (a + 1) t).reverse with hrun_def
  have hrun_len : run.length = t := by simp [hrun_def]
  have hrun_dec : run.Pairwise (· > ·) := by
    rw [hrun_def, List.pairwise_reverse]
    exact List.pairwise_lt_range'
  have hrun_mem_iff : ∀ c, c ∈ run ↔ a < c ∧ c ≤ a + t := by
    intro c
    rw [hrun_def, List.mem_reverse, List.mem_range'_1]
    constructor
    · rintro ⟨h1, h2⟩; omega
    · rintro ⟨h1, h2⟩; omega
  have hrun_parts : ∀ c ∈ run, c ∈ lam.parts := by
    intro c hc
    obtain ⟨h1, h2⟩ := (hrun_mem_iff c).mp hc
    have h3 := hrun_mem (c - a) (by omega)
    rwa [show a + (c - a) = c from by omega] at h3
  -- 4. `rest` = the parts above the staircase
  set rest : List ℕ := hi.filter (fun z => decide (a + t < z)) with hrest_def
  have hrest_dec : rest.Pairwise (· > ·) := by
    rw [hrest_def]
    exact hi_dec.filter _
  have hrest_mem_iff : ∀ c, c ∈ rest ↔ c ∈ hi ∧ a + t < c := by
    intro c
    rw [hrest_def, List.mem_filter]
    simp
  -- 5. `hi = rest ++ run` as multisets
  have hH : (↑hi : Multiset ℕ) = (↑rest : Multiset ℕ) + (↑run : Multiset ℕ) := by
    have hhi_nd : hi.Nodup := nodup_of_pairwise_gt hi_dec
    have hrun_nd : run.Nodup := nodup_of_pairwise_gt hrun_dec
    have hrest_nd : rest.Nodup := by
      rw [hrest_def]
      exact hhi_nd.filter _
    have hcnt : ∀ (l : List ℕ), l.Nodup → ∀ c : ℕ,
        (↑l : Multiset ℕ).count c = if c ∈ l then 1 else 0 := by
      intro l hl c
      rw [Multiset.coe_count]
      by_cases hc : c ∈ l
      · rw [List.count_eq_one_of_mem hl hc, if_pos hc]
      · rw [List.count_eq_zero.mpr hc, if_neg hc]
    refine Multiset.ext.mpr ?_
    intro c
    rw [Multiset.count_add, hcnt hi hhi_nd c, hcnt rest hrest_nd c, hcnt run hrun_nd c]
    by_cases hr : c ∈ run
    · have hc : c ∈ hi :=
        (hi_iff c).mpr ⟨hrun_parts c hr, (hrun_mem_iff c).mp hr |>.1⟩
      have hnr : c ∉ rest := by
        intro h
        have h1 := (hrest_mem_iff c).mp h
        have h2 := (hrun_mem_iff c).mp hr
        omega
      rw [if_pos hc, if_neg hnr, if_pos hr]
    · by_cases hc : c ∈ hi
      · have hlt : a < c := (hi_iff c).mp hc |>.2
        have hgt : a + t < c := by
          by_contra h
          exact hr ((hrun_mem_iff c).mpr ⟨hlt, by omega⟩)
        have hrc : c ∈ rest := (hrest_mem_iff c).mpr ⟨hc, hgt⟩
        rw [if_pos hc, if_pos hrc, if_neg hr]
      · have hnr : c ∉ rest := fun h => hc ((hrest_mem_iff c).mp h).1
        rw [if_neg hc, if_neg hnr, if_neg hr]
  -- 6. `run` is the interval `{a+1, …, a+t}`
  have hrun_coe : ((run : List ℕ) : Multiset ℕ) =
      ((Finset.Icc (a + 1) (a + t)).val : Multiset ℕ) := by
    rw [hrun_def, Multiset.coe_reverse]
    show ((List.range' (a + 1) t : List ℕ) : Multiset ℕ) =
      ((List.range' (a + 1) (a + t + 1 - (a + 1)) : List ℕ) : Multiset ℕ)
    rw [show a + t + 1 - (a + 1) = t from by omega]
  -- 7. hypotheses on `lo`
  have hLpos : ∀ p ∈ (↑lo : Multiset ℕ), 1 ≤ p := by
    intro p hp
    exact lo_pos p (by simpa using hp)
  have hLlt : ∀ p ∈ (↑lo : Multiset ℕ), p < a := by
    intro p hp
    exact lo_below p (by simpa using hp)
  have hLcount : ∀ p ∈ (↑lo : Multiset ℕ), (↑lo : Multiset ℕ).count p = 1 := by
    intro p hp
    have hpm : p ∈ lo := by simpa using hp
    have hplt : p < a := lo_below p hpm
    have hpa : p ≠ a := by omega
    have hcount_eq : (↑lo : Multiset ℕ).count p = lam.parts.count p := by
      rw [hsplit, Multiset.count_add, Multiset.count_add]
      have h1 : (↑hi : Multiset ℕ).count p = 0 := by
        rw [Multiset.coe_count, List.count_eq_zero]
        intro hmem
        have := hi_above p hmem
        omega
      have h2 : (({a, a} : Multiset ℕ)).count p = 0 := by
        rw [show ({a, a} : Multiset ℕ) = {a} + {a} from rfl]
        simp [hpa]
      rw [h1, h2]
      omega
    have hge : 1 ≤ lam.parts.count p :=
      Multiset.one_le_count_iff_mem.mpr ((hpart_iff p).mpr (Or.inr (Or.inr hpm)))
    have hle : lam.parts.count p ≤ 1 := hrest p hpa
    omega
  -- 8. the base case: `run + {a, a} + lo` is Latin
  have hbase : IsLatin ((↑run : Multiset ℕ) + ({a, a} : Multiset ℕ) + (↑lo : Multiset ℕ)) := by
    by_cases ht : t = 0
    · have hrun_nil : run = [] := by
        rw [hrun_def, ht]
        rfl
      rw [hrun_nil]
      have hw0 : IsWide (({a, a} : Multiset ℕ) + (↑lo : Multiset ℕ)) := by
        refine isWide_of_le hw ?_
        rw [hsplit, Multiset.add_assoc]
        exact Multiset.le_add_left _ _
      simpa using hcore (by omega : 2 ≤ a) hLpos hLlt hLcount hw0
    · have ht1 : 1 ≤ t := by omega
      have hw1 : IsWide (((Finset.Icc (a + 1) (a + t)).val : Multiset ℕ) +
          ({a, a} : Multiset ℕ) + (↑lo : Multiset ℕ)) := by
        have hle : ((Finset.Icc (a + 1) (a + t)).val : Multiset ℕ) ≤ (↑hi : Multiset ℕ) := by
          rw [← hrun_coe, hH]
          exact Multiset.le_add_left _ _
        refine isWide_of_le hw ?_
        rw [hsplit]
        exact add_le_add (add_le_add hle (le_refl _)) (le_refl _)
      have honeL : (1 : ℕ) ∈ (↑lo : Multiset ℕ) :=
        one_mem_lo hsplit hi_above (by omega : 2 ≤ a) hone
      have hc := hcasc (by omega : 3 ≤ a) ht1 (↑lo) hLpos hLlt hLcount honeL hw1
      rwa [hrun_coe]
  -- 9. insert the remaining parts with `insert_all`
  have hfinal : lam.parts = (↑rest : Multiset ℕ) + (↑run : Multiset ℕ) +
      ({a, a} : Multiset ℕ) + (↑lo : Multiset ℕ) := by
    rw [hsplit, hH]
  have hres := insert_all (a := a) (t := t) (run := run) (lo := lo)
    hrun_dec (fun z hz => (hrun_mem_iff z).mp hz |>.1)
    (fun z hz => (hrun_mem_iff z).mp hz |>.2) hrun_len
    lo_dec lo_below lo_pos (by omega : 1 ≤ a) hin
    rest.reverse [] (List.Pairwise.nil) (List.pairwise_reverse.mpr hrest_dec)
    (by simp) (by
      intro y hy
      rw [List.mem_reverse] at hy
      have h1 := (hrest_mem_iff y).mp hy |>.2
      have hmem : y ∈ lam.parts := (hi_iff y).mp ((hrest_mem_iff y).mp hy).1 |>.1
      have hne : y ≠ a + t + 1 := fun h => hrun_nmem (h ▸ hmem)
      omega)
    (by simp) (by simpa using hbase)
  simpa [hfinal] using hres

end OMA.R_opg_wide_partition_conjecture_R2_H2_R1_H1_R1

namespace OMA.R_opg_wide_partition_conjecture_R2_H2_R1_H1_R1

open OMA.S_opg_wide_partition_conjecture

/-- Covering in the form used by the tableau construction: every missing
positive `v < a` forces the part `v + a`. -/
lemma h2_missing_low_forces_high {n : ℕ} {lam : Nat.Partition n} {a v : ℕ}
    (hcov : ∀ v, 1 ≤ v → v < a → v ∈ lam.parts ∨ v + a ∈ lam.parts)
    (hv1 : 1 ≤ v) (hva : v < a) (hv : v ∉ lam.parts) : v + a ∈ lam.parts :=
  (hcov v hv1 hva).resolve_left hv

/-- **Brick (D): the consecutive-run filling.**
Rows are `a+t, a+t-1, …, a+1, a, a` followed by the parts `L`.  Case A
(`some c in [t+1,a-1] misses L`) is filled by making only the second `a`-row
non-plain, with start value `min ([t+1,a-1] \\ L)`; the complementary case B
(`[t+1,a-1] ⊆ L`) is also proved (see `cascade_caseB`). -/
def cA_rowVal (Lh d j : ℕ) : ℕ := if j < d then d - j else Lh + d - j

/-- The decreasing chain `[a+t, a+t-1, …, a+1]` of the `t` rows above `a`. -/
def cA_chainL : ℕ → ℕ → List ℕ
  | _, 0 => []
  | a, t + 1 => (a + t + 1) :: cA_chainL a t

@[simp] theorem cA_chainL_zero (a : ℕ) : cA_chainL a 0 = [] := rfl
@[simp] theorem cA_chainL_succ (a t : ℕ) :
    cA_chainL a (t + 1) = (a + t + 1) :: cA_chainL a t := rfl

theorem cA_chainL_length (a t : ℕ) : (cA_chainL a t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [cA_chainL_succ, List.length_cons, ih]

theorem cA_chainL_getD {a : ℕ} : ∀ {t i : ℕ}, i < t → (cA_chainL a t).getD i 0 = a + t - i := by
  intro t
  induction t with
  | zero => intro i hi; omega
  | succ t ih =>
    intro i hi
    rcases i with _ | i
    · simp [cA_chainL_succ]
      omega
    · have hi' : i < t := by omega
      simp only [cA_chainL_succ, List.getD_cons_succ, ih hi']
      omega

theorem cA_chainL_mem {a t x : ℕ} : x ∈ cA_chainL a t ↔ a + 1 ≤ x ∧ x ≤ a + t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [cA_chainL_succ, List.mem_cons, ih]
    omega

/-! ### The two-element multiset `{a,a}` -/

theorem cA_pair_eq (a : ℕ) : ({a, a} : Multiset ℕ) = a ::ₘ a ::ₘ 0 := by
  simp [Multiset.insert_eq_cons]

theorem cA_mem_pair {a x : ℕ} (h : x ∈ ({a, a} : Multiset ℕ)) : x = a := by
  rw [cA_pair_eq] at h
  rcases Multiset.mem_cons.mp h with h | h
  · exact h
  · rcases Multiset.mem_cons.mp h with h | h
    · exact h
    · exact absurd h (Multiset.notMem_zero x)

/-! ### The sorted list of row lengths of `F`

`sortedParts F` is the concatenation of three weakly decreasing blocks:
the chain `a+t, …, a+1`, then the pair `a, a`, then `sort L`. -/

theorem cA_mem_cascade_le {a t x : ℕ} {L : Multiset ℕ} (hLlt : ∀ p ∈ L, p < a)
    (hx : x ∈ (((Finset.Icc (a + 1) (a + t)).val : Multiset ℕ) + ({a, a} : Multiset ℕ) + L)) :
    x ≤ a + t := by
  rcases Multiset.mem_add.mp hx with hx | hx
  · rcases Multiset.mem_add.mp hx with hx | hx
    · exact (Finset.mem_Icc.mp hx).2.trans (by omega)
    · have hx' := cA_mem_pair hx
      omega
  · have := hLlt x hx
    omega

theorem cA_notMem_cascade {a t : ℕ} {L : Multiset ℕ} {x : ℕ}
    (h1 : x ≠ a) (h2 : ¬ (a + 1 ≤ x ∧ x ≤ a + t)) (h3 : x ∉ L) :
    x ∉ (((Finset.Icc (a + 1) (a + t)).val : Multiset ℕ) + ({a, a} : Multiset ℕ) + L) := by
  intro hx
  rcases Multiset.mem_add.mp hx with hx | hx
  · rcases Multiset.mem_add.mp hx with hx | hx
    · exact h2 (Finset.mem_Icc.mp hx)
    · exact h1 (cA_mem_pair hx)
  · exact h3 hx

theorem cA_sortedParts_cascade {a t : ℕ} {L : Multiset ℕ} (hLlt : ∀ p ∈ L, p < a) :
    sortedParts ((((Finset.Icc (a + 1) (a + t)).val : Multiset ℕ) + ({a, a} : Multiset ℕ) + L))
      = cA_chainL a t ++ ([a, a] ++ L.sort (· ≥ ·)) := by
  induction t with
  | zero =>
    have hI : (Finset.Icc (a + 1) (a + 0) : Finset ℕ) = ∅ := by
      ext x
      simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
      omega
    rw [hI, cA_chainL_zero, cA_pair_eq]
    have hempty : (((∅ : Finset ℕ).val) : Multiset ℕ) = 0 := rfl
    rw [hempty]
    simp only [Multiset.zero_add, List.nil_append]
    rw [sortedParts]
    rw [Multiset.cons_add, Multiset.cons_add, Multiset.zero_add]
    have hs1 : Multiset.sort (a ::ₘ (a ::ₘ L)) (· ≥ ·)
        = a :: Multiset.sort (a ::ₘ L) (· ≥ ·) :=
      Multiset.sort_cons (a := a) (s := a ::ₘ L) (r := (· ≥ ·)) (by
        intro b hb
        rcases Multiset.mem_cons.mp hb with hb | hb
        · omega
        · have := hLlt b hb; omega)
    have hs2 : Multiset.sort (a ::ₘ L) (· ≥ ·) = a :: L.sort (· ≥ ·) :=
      Multiset.sort_cons (a := a) (s := L) (r := (· ≥ ·)) (by
        intro b hb; have := hLlt b hb; omega)
    rw [hs1, hs2]
    simp
  | succ t ih =>
    have hI : (Finset.Icc (a + 1) (a + (t + 1))) =
        insert (a + t + 1) (Finset.Icc (a + 1) (a + t)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hIns : ((insert (a + t + 1) (Finset.Icc (a + 1) (a + t))).val : Multiset ℕ)
        = (a + t + 1) ::ₘ (((Finset.Icc (a + 1) (a + t)).val : Multiset ℕ)) :=
      Finset.insert_val_of_notMem (s := Finset.Icc (a + 1) (a + t)) (a := a + t + 1)
        (by simp only [Finset.mem_Icc]; omega)
    rw [hI, hIns, cA_chainL_succ]
    have e1 : ((a + t + 1) ::ₘ ((Finset.Icc (a + 1) (a + t)).val : Multiset ℕ)) +
          ({a, a} : Multiset ℕ)
        = (a + t + 1) ::ₘ (((Finset.Icc (a + 1) (a + t)).val : Multiset ℕ) + ({a, a} : Multiset ℕ)) :=
      Multiset.cons_add _ _ _
    have e2 : ((a + t + 1) ::ₘ (((Finset.Icc (a + 1) (a + t)).val : Multiset ℕ) +
          ({a, a} : Multiset ℕ))) + L
        = (a + t + 1) ::ₘ (((Finset.Icc (a + 1) (a + t)).val : Multiset ℕ) +
          ({a, a} : Multiset ℕ) + L) :=
      Multiset.cons_add _ _ _
    rw [e1, e2]
    rw [sortedParts]
    have hs1 : Multiset.sort ((a + t + 1) ::ₘ (((Finset.Icc (a + 1) (a + t)).val : Multiset ℕ) +
        ({a, a} : Multiset ℕ) + L)) (· ≥ ·)
        = (a + t + 1) :: Multiset.sort ((((Finset.Icc (a + 1) (a + t)).val : Multiset ℕ) +
          ({a, a} : Multiset ℕ) + L)) (· ≥ ·) :=
      Multiset.sort_cons (a := a + t + 1) (s := ((Finset.Icc (a + 1) (a + t)).val : Multiset ℕ) +
        ({a, a} : Multiset ℕ) + L) (r := (· ≥ ·)) (by
          intro b hb
          have h1 := cA_mem_cascade_le (a := a) (t := t) hLlt hb
          omega)
    rw [hs1]
    simp only [sortedParts] at ih
    rw [ih]
    simp

/-! ### Row-value lemmas -/

theorem cA_rowVal_bounds {Lh d j : ℕ} (hd1 : 1 ≤ d) (hdL : d ≤ Lh) (hj : j < Lh) :
    1 ≤ cA_rowVal Lh d j ∧ cA_rowVal Lh d j ≤ Lh := by
  unfold cA_rowVal
  by_cases h : j < d
  · rw [if_pos h]; omega
  · rw [if_neg h]; omega

theorem cA_rowVal_inj {Lh d : ℕ} (hd1 : 1 ≤ d) (hdL : d ≤ Lh) {j₁ j₂ : ℕ}
    (h1 : j₁ < Lh) (h2 : j₂ < Lh) (he : cA_rowVal Lh d j₁ = cA_rowVal Lh d j₂) : j₁ = j₂ := by
  unfold cA_rowVal at he
  split_ifs at he <;> omega

/-- A plain row of length `P` against the shifted `a`-row: cases (1) `P = d`, (2) `P = a + d`. -/
theorem cA_rowVal_left {P a d j : ℕ} (h1 : P ≠ d) (h2 : P ≠ a + d)
    (hjP : j < P) (hjA : j < a) : cA_rowVal P P j ≠ cA_rowVal a d j := by
  unfold cA_rowVal
  split_ifs <;> omega

/-- The shifted `a`-row against a plain row of length `Q`: cases (1) `d = Q`, (3) `a + d = Q`. -/
theorem cA_rowVal_mid {a d Q j : ℕ} (h1 : d ≠ Q) (h3 : a + d ≠ Q)
    (hjA : j < a) (hjQ : j < Q) : cA_rowVal a d j ≠ cA_rowVal Q Q j := by
  unfold cA_rowVal
  split_ifs <;> omega

/-- Two plain rows of different lengths never collide on a common column. -/
theorem cA_rowVal_plain {P Q j : ℕ} (hPQ : P ≠ Q) (hjP : j < P) (hjQ : j < Q) :
    cA_rowVal P P j ≠ cA_rowVal Q Q j := by
  unfold cA_rowVal
  split_ifs <;> omega

/-! ### The case-A theorem -/

theorem cascade_caseA {a t : ℕ} (ha : 3 ≤ a) (ht : 1 ≤ t) (L : Multiset ℕ)
    (hLpos : ∀ p ∈ L, 1 ≤ p) (hLlt : ∀ p ∈ L, p < a) (hLcount : ∀ p ∈ L, L.count p = 1)
    (hne : ∃ c, t + 1 ≤ c ∧ c < a ∧ L.count c = 0) :
    IsLatin (((Finset.Icc (a+1) (a+t)).val : Multiset ℕ) + ({a, a} : Multiset ℕ) + L) := by
  classical
  obtain ⟨d, hdt, hdlt, hdcnt⟩ := hne
  have hdL : d ∉ L := by
    intro h
    rw [hLcount d h] at hdcnt
    omega
  have hdpos : 1 ≤ d := by omega
  have hd_le_a : d ≤ a := by omega
  set F : Multiset ℕ :=
    ((Finset.Icc (a+1) (a+t)).val : Multiset ℕ) + ({a, a} : Multiset ℕ) + L with hF
  set lo : List ℕ := L.sort (· ≥ ·) with hlo

  -- the sorted row-length list
  have hrows : sortedParts F = cA_chainL a t ++ ([a, a] ++ lo) := by
    rw [hF, hlo]
    exact cA_sortedParts_cascade hLlt

  -- facts about `lo = sort L`
  have hLnd : L.Nodup := by
    rw [Multiset.nodup_iff_count_le_one (s := L)]
    intro x
    by_cases hx : x ∈ L
    · rw [hLcount x hx]
    · rw [Multiset.count_eq_zero.mpr hx]
      exact Nat.zero_le 1
  have hlo_coe : (lo : Multiset ℕ) = L := by
    rw [hlo]
    exact Multiset.sort_eq (s := L) (r := (· ≥ ·))
  have hlo_nd : lo.Nodup := by
    have h : (lo : Multiset ℕ).Nodup := by rw [hlo_coe]; exact hLnd
    exact Multiset.coe_nodup.mp h
  have hlo_mem : ∀ {x : ℕ}, x ∈ lo ↔ x ∈ L := by
    intro x
    rw [hlo]
    exact Multiset.mem_sort (a := x) (s := L) (r := (· ≥ ·))
  have hlo_lt : ∀ x ∈ lo, x < a := by
    intro x hx
    exact hLlt x ((hlo_mem).mp hx)
  have hgetD_lt : ∀ k, lo.getD k 0 < a := by
    intro k
    rcases lt_or_ge k lo.length with h | h
    · have hget : lo.getD k 0 = lo[k] := List.getD_eq_getElem (l := lo) (d := 0) (n := k) h
      have : lo.getD k 0 ∈ lo := by rw [hget]; exact List.getElem_mem _
      exact hlo_lt _ this
    · rw [List.getD_eq_default (l := lo) (d := 0) (n := k) (by omega)]
      omega
  have hgetD_len : ∀ k, 0 < lo.getD k 0 → k < lo.length := by
    intro k hk
    by_contra h
    rw [List.getD_eq_default (l := lo) (d := 0) (n := k) (by omega)] at hk
    omega
  have hgetD_inj : ∀ k k', k < lo.length → k' < lo.length →
      lo.getD k 0 = lo.getD k' 0 → k = k' := by
    intro k k' h1 h2 h
    have e1 : lo.getD k 0 = lo[k] := List.getD_eq_getElem (l := lo) (d := 0) (n := k) h1
    have e2 : lo.getD k' 0 = lo[k'] := List.getD_eq_getElem (l := lo) (d := 0) (n := k') h2
    rw [e1, e2] at h
    exact hlo_nd.getElem_inj_iff.mp h

  -- row lengths, by block
  have hlen_chain : (cA_chainL a t).length = t := cA_chainL_length a t
  have rl_chain : ∀ i, i < t → rowLen F i = a + t - i := by
    intro i hi
    simp only [rowLen, hrows]
    rw [List.getD_append (l := cA_chainL a t) (l' := [a, a] ++ lo) (d := 0) (n := i) (by omega)]
    exact cA_chainL_getD hi
  have rl_t : rowLen F t = a := by
    simp only [rowLen, hrows]
    rw [List.getD_append_right (l := cA_chainL a t) (l' := [a, a] ++ lo) (d := 0) (n := t) (by omega)]
    rw [show t - (cA_chainL a t).length = 0 by omega, List.getD_append (l := [a, a]) (l' := lo)
      (d := 0) (n := 0) (by simp)]
    rfl
  have rl_t1 : rowLen F (t + 1) = a := by
    simp only [rowLen, hrows]
    rw [List.getD_append_right (l := cA_chainL a t) (l' := [a, a] ++ lo) (d := 0) (n := t + 1) (by omega)]
    rw [show t + 1 - (cA_chainL a t).length = 1 by omega, List.getD_append (l := [a, a]) (l' := lo)
      (d := 0) (n := 1) (by simp)]
    rfl
  have rl_lo : ∀ i, t + 2 ≤ i → rowLen F i = lo.getD (i - t - 2) 0 := by
    intro i hi
    simp only [rowLen, hrows]
    rw [List.getD_append_right (l := cA_chainL a t) (l' := [a, a] ++ lo) (d := 0) (n := i) (by omega)]
    rw [show i - (cA_chainL a t).length = i - t by omega]
    rw [List.getD_append_right (l := [a, a]) (l' := lo) (d := 0) (n := i - t)
      (by simp only [List.length_cons, List.length_nil]; omega)]
    simp

  -- row lengths occurring in `F`
  have rl_mem : ∀ i, 0 < rowLen F i → rowLen F i ∈ F := by
    intro i hi
    have hlen : i < (sortedParts F).length := by
      by_contra hle
      have hz : (sortedParts F).getD i 0 = 0 :=
        List.getD_eq_default (l := sortedParts F) (d := 0) (n := i) (by omega)
      simp only [rowLen] at hi
      rw [hz] at hi
      omega
    have hget : (sortedParts F).getD i 0 = (sortedParts F)[i] :=
      List.getD_eq_getElem (l := sortedParts F) (d := 0) (n := i) hlen
    have hmem : (sortedParts F).getD i 0 ∈ sortedParts F := by
      rw [hget]; exact List.getElem_mem _
    exact (Multiset.mem_sort (s := F) (r := (· ≥ ·))).mp hmem

  -- `d` and `a + d` are not row lengths
  have hdF : d ∉ F := by
    rw [hF]
    exact cA_notMem_cascade (by omega) (by omega) hdL
  have hadF : a + d ∉ F := by
    rw [hF]
    refine cA_notMem_cascade (a := a) (t := t) (L := L) (by omega) (by omega) ?_
    intro h
    have := hLlt (a + d) h
    omega

  -- distinct plain row lengths
  have rl_cases : ∀ i, (i < t ∧ rowLen F i = a + t - i) ∨ (i = t ∧ rowLen F i = a) ∨
      (i = t + 1 ∧ rowLen F i = a) ∨ (t + 2 ≤ i ∧ rowLen F i = lo.getD (i - t - 2) 0) := by
    intro i
    rcases lt_or_ge i t with h | h
    · exact Or.inl ⟨h, rl_chain i h⟩
    · rcases lt_or_ge i (t + 1) with h1 | h1
      · have hit : i = t := by omega
        subst hit
        exact Or.inr (Or.inl ⟨rfl, rl_t⟩)
      · rcases lt_or_ge i (t + 2) with h2 | h2
        · have hit : i = t + 1 := by omega
          subst hit
          exact Or.inr (Or.inr (Or.inl ⟨rfl, rl_t1⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨h2, rl_lo i h2⟩))

  -- distinct plain row lengths
  have rl_plain_inj : ∀ i i', i ≠ t + 1 → i' ≠ t + 1 → 0 < rowLen F i → 0 < rowLen F i' →
      i ≠ i' → rowLen F i ≠ rowLen F i' := by
    intro i i' h1 h1' hpos hpos' hii h
    rcases rl_cases i with ⟨hi, ri⟩ | ⟨hi, ri⟩ | ⟨hi, ri⟩ | ⟨hi, ri⟩ <;>
      rcases rl_cases i' with ⟨hi', ri'⟩ | ⟨hi', ri'⟩ | ⟨hi', ri'⟩ | ⟨hi', ri'⟩
    · omega
    · omega
    · omega
    · have := hgetD_lt (i' - t - 2)
      omega
    · omega
    · omega
    · omega
    · have := hgetD_lt (i' - t - 2)
      omega
    · omega
    · omega
    · omega
    · have := hgetD_lt (i' - t - 2)
      omega
    · have := hgetD_lt (i - t - 2)
      omega
    · have := hgetD_lt (i - t - 2)
      omega
    · have := hgetD_lt (i - t - 2)
      omega
    · have h1k : i - t - 2 < lo.length := hgetD_len _ (by rw [← ri]; exact hpos)
      have h2k : i' - t - 2 < lo.length := hgetD_len _ (by rw [← ri']; exact hpos')
      have := hgetD_inj _ _ h1k h2k (by rw [← ri, ← ri']; exact h)
      omega

  refine ⟨fun i j => cA_rowVal (rowLen F i) (if i = t + 1 then d else rowLen F i) j, ?_, ?_⟩
  · -- every row is a permutation of `{1, …, λᵢ}`
    intro i
    rcases eq_or_ne i (t + 1) with hi | hi
    · subst hi
      constructor
      · intro j hj
        simp only [rl_t1] at hj ⊢
        exact Finset.mem_Icc.mpr (cA_rowVal_bounds (Lh := a) (d := d) hdpos hd_le_a hj)
      · intro x hx y hy hxy
        simp only [Set.mem_Iio] at hx hy
        simp only [rl_t1] at hx hy hxy ⊢
        exact cA_rowVal_inj (Lh := a) (d := d) hdpos hd_le_a hx hy hxy
    · constructor
      · intro j hj
        simp only [if_neg hi] at hj ⊢
        exact Finset.mem_Icc.mpr
          (cA_rowVal_bounds (Lh := rowLen F i) (d := rowLen F i) (by omega) le_rfl hj)
      · intro x hx y hy hxy
        simp only [Set.mem_Iio] at hx hy
        simp only [if_neg hi] at hxy ⊢
        exact cA_rowVal_inj (Lh := rowLen F i) (d := rowLen F i) (by omega) le_rfl hx hy hxy
  · -- columns are distinct
    intro i i' j hii hj hj'
    rcases eq_or_ne i (t + 1) with hi | hi
    · rcases eq_or_ne i' (t + 1) with hi' | hi'
      · exact absurd (hi.trans hi'.symm) hii
      · -- shifted `a`-row against a plain row
        subst hi
        have hjA : j < a := by simpa only [rl_t1] using hj
        have hpos : 0 < rowLen F i' := by omega
        have hQmem : rowLen F i' ∈ F := rl_mem i' hpos
        simp only [rl_t1, if_neg hi'] at hj' ⊢
        show cA_rowVal a d j ≠ cA_rowVal (rowLen F i') (rowLen F i') j
        exact cA_rowVal_mid (Q := rowLen F i')
          (fun h => hdF (h ▸ hQmem)) (fun h => hadF (h ▸ hQmem)) hjA hj'
    · rcases eq_or_ne i' (t + 1) with hi' | hi'
      · -- a plain row against the shifted `a`-row
        subst hi'
        have hjA' : j < a := by simpa only [rl_t1] using hj'
        have hpos : 0 < rowLen F i := by omega
        have hPmem : rowLen F i ∈ F := rl_mem i hpos
        simp only [rl_t1, if_neg hi] at hj ⊢
        show cA_rowVal (rowLen F i) (rowLen F i) j ≠ cA_rowVal a d j
        exact cA_rowVal_left (P := rowLen F i) (a := a) (d := d)
          (fun h => hdF (h ▸ hPmem)) (fun h => hadF (h ▸ hPmem)) hj hjA'
      · -- two plain rows
        simp only [if_neg hi, if_neg hi'] at ⊢
        exact cA_rowVal_plain
          (rl_plain_inj i i' hi hi' (by omega) (by omega) hii) hj hj'

section CaseB_t1_vacuity


/-- The explicit witness submultiset `{2,3,…,a+1} ∪ {a}` of `F`. -/
def cB_mu (a : ℕ) : Multiset ℕ :=
  ((Finset.Icc 2 (a+1)).val : Multiset ℕ) + ({a} : Multiset ℕ)

theorem cB_mu_mem_le {a x : ℕ} (hx : x ∈ cB_mu a) : x ≤ a + 1 := by
  rcases Multiset.mem_add.mp hx with h | h
  · have h2 : x ∈ (Finset.Icc 2 (a+1) : Finset ℕ) := h
    exact (Finset.mem_Icc.mp h2).2
  · rw [Multiset.mem_singleton.mp h]; omega

/-- Decomposition of `cB_mu a` as `(a+1) :: a :: ((Icc 2 (a-1)) + {a})`. -/
theorem cB_mu_eq {a : ℕ} (ha : 2 ≤ a) :
    cB_mu a = (a+1) ::ₘ (a ::ₘ (((Finset.Icc 2 (a-1)).val : Multiset ℕ) + ({a} : Multiset ℕ))) := by
  have hI1 : (Finset.Icc 2 (a+1) : Finset ℕ) = insert (a+1) (Finset.Icc 2 a) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hI2 : (Finset.Icc 2 a : Finset ℕ) = insert a (Finset.Icc 2 (a-1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hv1 : ((insert (a+1) (Finset.Icc 2 a)).val : Multiset ℕ)
      = (a+1) ::ₘ ((Finset.Icc 2 a).val : Multiset ℕ) :=
    Finset.insert_val_of_notMem (by simp only [Finset.mem_Icc]; omega)
  have hv2 : ((insert a (Finset.Icc 2 (a-1))).val : Multiset ℕ)
      = a ::ₘ ((Finset.Icc 2 (a-1)).val : Multiset ℕ) :=
    Finset.insert_val_of_notMem (by simp only [Finset.mem_Icc]; omega)
  have e1 : ((a+1) ::ₘ (a ::ₘ ((Finset.Icc 2 (a-1)).val : Multiset ℕ))) + ({a} : Multiset ℕ)
      = (a+1) ::ₘ (a ::ₘ (((Finset.Icc 2 (a-1)).val : Multiset ℕ) + ({a} : Multiset ℕ))) := by
    rw [Multiset.cons_add, Multiset.cons_add]
  rw [cB_mu, hI1, hv1, hI2, hv2, e1]

/-- The multiset `F` decomposed with the two `a`'s at the front. -/
theorem cB_F_eq {a : ℕ} (L : Multiset ℕ) :
    (((Finset.Icc (a+1) (a+1)).val : Multiset ℕ) + ({a, a} : Multiset ℕ) + L)
      = (a+1) ::ₘ (a ::ₘ (a ::ₘ L)) := by
  have hI1 : ((Finset.Icc (a+1) (a+1)).val : Multiset ℕ) = (a+1) ::ₘ 0 := by
    rw [Finset.Icc_self]
    rfl
  have hpair : ({a, a} : Multiset ℕ) = a ::ₘ a ::ₘ 0 := by
    simp [Multiset.insert_eq_cons]
  simp only [hI1, hpair, Multiset.cons_add, Multiset.zero_add]

/-- The sorted list of `cB_mu a` starts with `a+1, a`. -/
theorem cB_mu_sorted (a : ℕ) (ha : 3 ≤ a) : (sortedParts (cB_mu a)).take 2 = [a+1, a] := by
  have key : ∀ b ∈ (((Finset.Icc 2 (a-1)).val : Multiset ℕ) + ({a} : Multiset ℕ)), b ≤ a := by
    intro b hb
    rcases Multiset.mem_add.mp hb with h | h
    · have h2 : b ∈ (Finset.Icc 2 (a-1) : Finset ℕ) := h
      have := (Finset.mem_Icc.mp h2).2; omega
    · rw [Multiset.mem_singleton.mp h]
  rw [cB_mu_eq (by omega), sortedParts]
  have hs1 : Multiset.sort ((a+1) ::ₘ (a ::ₘ (((Finset.Icc 2 (a-1)).val : Multiset ℕ) + ({a} : Multiset ℕ)))) (· ≥ ·)
      = (a+1) :: Multiset.sort (a ::ₘ (((Finset.Icc 2 (a-1)).val : Multiset ℕ) + ({a} : Multiset ℕ))) (· ≥ ·) :=
    Multiset.sort_cons (a := a+1) (s := _) (r := (· ≥ ·)) (by
      intro b hb
      rcases Multiset.mem_cons.mp hb with hb | hb
      · rw [← hb]; omega
      · have := key b hb; omega)
  rw [hs1]
  have hs2 : Multiset.sort (a ::ₘ (((Finset.Icc 2 (a-1)).val : Multiset ℕ) + ({a} : Multiset ℕ))) (· ≥ ·)
      = a :: Multiset.sort ((((Finset.Icc 2 (a-1)).val : Multiset ℕ) + ({a} : Multiset ℕ))) (· ≥ ·) :=
    Multiset.sort_cons (a := a) (s := _) (r := (· ≥ ·)) (by
      intro b hb; exact key b hb)
  rw [hs2]
  simp

theorem cB_mu_card (a : ℕ) : (cB_mu a).card = a + 1 := by
  have h1 : (((Finset.Icc 2 (a+1)).val : Multiset ℕ)).card = a := by
    rw [← Finset.card_def, Nat.card_Icc]; omega
  rw [cB_mu, Multiset.card_add, h1, Multiset.card_singleton]

theorem cB_mu_sup (a : ℕ) (ha : 1 ≤ a) : (cB_mu a).sup = a + 1 := by
  refine le_antisymm ?_ ?_
  · rw [Multiset.sup_le]; intro b hb; exact cB_mu_mem_le hb
  · apply Multiset.le_sup
    rw [cB_mu]
    exact Multiset.mem_add.mpr (Or.inl (by
      have h : a+1 ∈ (Finset.Icc 2 (a+1) : Finset ℕ) := by
        simp only [Finset.mem_Icc]; omega
      exact h))

/-- The conjugate of `cB_mu a` starts with `a+1, a+1`. -/
theorem cB_mu_conj (a : ℕ) (ha : 3 ≤ a) : (conjugate (cB_mu a)).take 2 = [a+1, a+1] := by
  have hcard := cB_mu_card a
  have hpos : ∀ b ∈ cB_mu a, 0 < b := by
    intro b hb
    have hle := cB_mu_mem_le hb
    rcases Multiset.mem_add.mp hb with h | h
    · have h2 : b ∈ (Finset.Icc 2 (a+1) : Finset ℕ) := h
      have := (Finset.mem_Icc.mp h2).1; omega
    · rw [Multiset.mem_singleton.mp h]; omega
  have hone : ∀ b ∈ cB_mu a, 1 < b := by
    intro b hb
    have hle := cB_mu_mem_le hb
    rcases Multiset.mem_add.mp hb with h | h
    · have h2 : b ∈ (Finset.Icc 2 (a+1) : Finset ℕ) := h
      have := (Finset.mem_Icc.mp h2).1; omega
    · rw [Multiset.mem_singleton.mp h]; omega
  have hc0 : Multiset.countP (fun p => 0 < p) (cB_mu a) = a + 1 := by
    rw [Multiset.countP_eq_card.mpr hpos, hcard]
  have hc1 : Multiset.countP (fun p => 1 < p) (cB_mu a) = a + 1 := by
    rw [Multiset.countP_eq_card.mpr hone, hcard]
  rw [conjugate, cB_mu_sup a (by omega)]
  rw [show List.range (a+1) = 0 :: 1 :: List.map Nat.succ (List.map Nat.succ (List.range (a-1))) by
    rw [List.range_succ_eq_map, show a = (a-1)+1 by omega, List.range_succ_eq_map]
    rw [List.map_cons]; rfl]
  simp only [List.map_cons]
  rw [List.take_succ_cons, List.take_succ_cons, hc0, hc1]
  simp

/-- `hfull` plus simplicity: every value of `[2, a-1]` occurs in `L`. -/
theorem cB_icc_le {a : ℕ} {L : Multiset ℕ}
    (hLcount : ∀ p ∈ L, L.count p = 1)
    (hfull : ∀ c, 2 ≤ c → c < a → L.count c ≠ 0) :
    ((Finset.Icc 2 (a-1)).val : Multiset ℕ) ≤ L := by
  rw [Multiset.le_iff_count]
  intro x
  by_cases hx : x ∈ (Finset.Icc 2 (a-1) : Finset ℕ)
  · have hcx : ((Finset.Icc 2 (a-1)).val : Multiset ℕ).count x = 1 := by
      apply Multiset.count_eq_one_of_mem (Finset.nodup _)
      rw [Finset.mem_val]; exact hx
    have hx' := Finset.mem_Icc.mp hx
    have hxL : x ∈ L := by
      rw [← Multiset.one_le_count_iff_mem]
      exact Nat.one_le_iff_ne_zero.mpr (hfull x hx'.1 (by omega))
    rw [hcx, hLcount x hxL]
  · have hcx : ((Finset.Icc 2 (a-1)).val : Multiset ℕ).count x = 0 := by
      apply Multiset.count_eq_zero.mpr
      rw [Finset.mem_val]; exact hx
    rw [hcx]; exact Nat.zero_le _

/-- The witness submultiset `cB_mu a` is contained in `F = {a+1} + {a,a} + L`. -/
theorem cB_mu_le {a : ℕ} (ha : 3 ≤ a) {L : Multiset ℕ}
    (hLlt : ∀ p ∈ L, p < a)
    (hLcount : ∀ p ∈ L, L.count p = 1)
    (hfull : ∀ c, 2 ≤ c → c < a → L.count c ≠ 0) :
    cB_mu a ≤ (((Finset.Icc (a+1) (a+1)).val : Multiset ℕ) + ({a, a} : Multiset ℕ) + L) := by
  have hK : ((Finset.Icc 2 (a-1)).val : Multiset ℕ) ≤ L := cB_icc_le hLcount hfull
  have h1 : ((Finset.Icc 2 (a-1)).val : Multiset ℕ) + ({a} : Multiset ℕ) ≤ a ::ₘ L := by
    have h2 := Multiset.add_le_add_right (u := ({a} : Multiset ℕ)) hK
    calc ((Finset.Icc 2 (a-1)).val : Multiset ℕ) + ({a} : Multiset ℕ) ≤ L + {a} := h2
      _ = a ::ₘ L := by
          rw [show ({a} : Multiset ℕ) = a ::ₘ 0 from rfl, Multiset.add_cons, Multiset.add_zero]
  have h3 : cB_mu a ≤ (a+1) ::ₘ (a ::ₘ (a ::ₘ L)) := by
    rw [cB_mu_eq (by omega)]
    exact Multiset.cons_le_cons _ (Multiset.cons_le_cons _ h1)
  rw [cB_F_eq]
  exact h3

/-- **Case B at `t = 1` is never wide**: the row multiset `{a+1, a, a} ∪ L` with
`[2, a-1] ⊆ L` always has the submultiset `{a+1, a, a, a-1, …, 2}`, whose conjugate exceeds it
in dominance at `k = 2`. -/
theorem not_wide_caseB_t1 {a : ℕ} (ha : 3 ≤ a) {L : Multiset ℕ}
    (hLpos : ∀ p ∈ L, 1 ≤ p) (hLlt : ∀ p ∈ L, p < a) (hLcount : ∀ p ∈ L, L.count p = 1)
    (hfull : ∀ c, 2 ≤ c → c < a → L.count c ≠ 0) :
    ¬ IsWide (((Finset.Icc (a+1) (a+1)).val : Multiset ℕ) + ({a, a} : Multiset ℕ) + L) := by
  intro hwide
  have hle := cB_mu_le ha hLlt hLcount hfull
  have hdom := hwide (cB_mu a) hle
  have h2 := hdom 2
  rw [cB_mu_conj a ha, cB_mu_sorted a ha] at h2
  simp at h2

end CaseB_t1_vacuity

/-
# Case B: the hole-sum bound `t < ΣH`

For the cascade family `F = Icc(a+1,a+t) + {a,a} + L` (`L` a simple multiset of parts in
`[1,a-1]`, `[t+1,a-1] ⊆ L`), Case B says that the holes `H = [1,t] \ L` have total sum `> t`.
This file defines `cB_holes` (the holes sorted decreasing) and proves the bound from
`IsWide F`, general in `a` and `t ≥ 2` (no finite check).
-/

/-- The hole multiset `[1,t] \ L`. -/
def cB_holeMs (L : Multiset ℕ) (t : ℕ) : Multiset ℕ :=
  ((Finset.Icc 1 t).val : Multiset ℕ).filter (fun h => h ∉ L)

/-- The holes of `[1,t]` in `L`, sorted in decreasing order. -/
def cB_holes (L : Multiset ℕ) (t : ℕ) : List ℕ :=
  (cB_holeMs L t).sort (· ≥ ·)

theorem cB_holes_mem {L : Multiset ℕ} {t h : ℕ} (hh : h ∈ cB_holes L t) :
    1 ≤ h ∧ h ≤ t ∧ h ∉ L := by
  unfold cB_holes cB_holeMs at hh
  rw [Multiset.mem_sort, Multiset.mem_filter, Finset.mem_val, Finset.mem_Icc] at hh
  exact ⟨hh.1.1, hh.1.2, hh.2⟩

theorem cB_holes_sorted (L : Multiset ℕ) (t : ℕ) :
    (cB_holes L t).Pairwise (· ≥ ·) := by
  unfold cB_holes
  exact Multiset.pairwise_sort _ _

/-- The sum of the sorted hole list is the sum of the hole multiset. -/
theorem cB_holes_sum_eq (L : Multiset ℕ) (t : ℕ) :
    (cB_holes L t).sum = (cB_holeMs L t).sum := by
  unfold cB_holes
  rw [← Multiset.sum_coe, Multiset.sort_eq]

/-- Counts of a `Finset`'s value multiset (which is `Nodup`). -/
theorem finset_val_count (s : Finset ℕ) (x : ℕ) :
    (s.val : Multiset ℕ).count x = if x ∈ s then 1 else 0 := by
  by_cases h : x ∈ s
  · rw [if_pos h]
    exact Multiset.count_eq_one_of_mem s.nodup (by simpa using h)
  · rw [if_neg h]
    exact Multiset.count_eq_zero_of_notMem (by simpa using h)

/-- For a simple multiset, the count function is the indicator of membership. -/
theorem count_eq_indicator {L : Multiset ℕ} (hLcount : ∀ p ∈ L, L.count p = 1) (x : ℕ) :
    L.count x = if x ∈ L then 1 else 0 := by
  by_cases hx : x ∈ L
  · rw [hLcount x hx, if_pos hx]
  · rw [Multiset.count_eq_zero_of_notMem hx, if_neg hx]

/-- In Case B (`t < a`), the parts of `L` together with the holes of `[1,t]` are exactly
`[1,a-1]`. -/
theorem cB_L_add_holes {a t : ℕ} (ha : 3 ≤ a) (hLpos : ∀ p ∈ L, 1 ≤ p)
    (hLlt : ∀ p ∈ L, p < a) (hLcount : ∀ p ∈ L, L.count p = 1)
    (hfull : ∀ c, t + 1 ≤ c → c < a → L.count c ≠ 0) (hta : t < a) :
    L + cB_holeMs L t = ((Finset.Icc 1 (a - 1)).val : Multiset ℕ) := by
  apply Multiset.ext.mpr
  intro x
  rw [Multiset.count_add]
  unfold cB_holeMs
  rw [Multiset.count_filter, count_eq_indicator hLcount x,
    finset_val_count (Finset.Icc 1 t) x, finset_val_count (Finset.Icc 1 (a - 1)) x]
  simp only [Finset.mem_Icc]
  by_cases hxL : x ∈ L
  · have h1 : 1 ≤ x := hLpos x hxL
    have h2 : x ≤ a - 1 := by have := hLlt x hxL; omega
    simp [hxL, h1, h2]
  · by_cases h1 : 1 ≤ x
    · by_cases h2 : x ≤ t
      · have h3 : x ≤ a - 1 := by omega
        simp [hxL, h1, h2, h3]
      · have h3 : ¬ x ≤ a - 1 := by
          intro h3
          have ht1 : t + 1 ≤ x := by omega
          have hxa : x < a := by omega
          exact (hfull x ht1 hxa) (Multiset.count_eq_zero_of_notMem hxL)
        simp [hxL, h1, h2, h3]
    · simp [hxL, h1]

/-! ### Conjugate-prefix helpers (copied from the closed-row development) -/

/-- The number of `j < t` with `j < a` is `min a t`. -/
theorem sum_range_ite_lt (a t : ℕ) :
    ((List.range t).map fun j => if j < a then 1 else 0).sum = min a t := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [List.sum_range_succ, ih]
    split_ifs with hk <;> omega

/-- Summing the prefix counts of `m` over `j < t` counts, for every part `p`, the number `min p t`
of `j < t` with `j < p`. -/
theorem sum_range_countP (m : Multiset ℕ) (t : ℕ) :
    ((List.range t).map fun j => m.countP fun p => j < p).sum =
      (m.map fun p => min p t).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hterm : ∀ j, (a ::ₘ s).countP (fun p => j < p) =
        s.countP (fun p => j < p) + if j < a then 1 else 0 := by
      intro j
      simp only [Multiset.countP_cons]
    calc ((List.range t).map fun j => (a ::ₘ s).countP fun p => j < p).sum
        = ((List.range t).map fun j =>
            s.countP (fun p => j < p) + (if j < a then 1 else 0)).sum := by
          simp only [hterm]
      _ = ((List.range t).map fun j => s.countP fun p => j < p).sum
            + ((List.range t).map fun j => if j < a then 1 else 0).sum := by
          rw [List.sum_map_add]
      _ = (s.map fun p => min p t).sum + min a t := by rw [ih, sum_range_ite_lt]
      _ = ((a ::ₘ s).map fun p => min p t).sum := by
          rw [Multiset.map_cons, Multiset.sum_cons, add_comm]

/-- Terms that vanish from `N` on do not contribute past `N`. -/
theorem sum_range_min_eq (f : ℕ → ℕ) (N : ℕ) (h : ∀ j, N ≤ j → f j = 0) (t : ℕ) :
    ((List.range t).map f).sum = ((List.range (min t N)).map f).sum := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [List.sum_range_succ, ih]
    rcases lt_or_ge k N with hk | hk
    · rw [Nat.min_eq_left (le_of_lt hk), Nat.min_eq_left (by omega), List.sum_range_succ]
    · rw [Nat.min_eq_right hk, Nat.min_eq_right (by omega), h k hk, add_zero]

/-- All conjugate entries past the maximum part vanish. -/
theorem countP_lt_eq_zero {m : Multiset ℕ} {j : ℕ} (h : m.sup ≤ j) :
    m.countP (fun p => j < p) = 0 := by
  rw [Multiset.countP_eq_zero]
  intro p hp
  have := Multiset.le_sup hp
  omega

/-- The first `t` parts of the conjugate of `m` sum to the sum of `min p t` over the parts of `m`. -/
theorem conjugate_take_sum (m : Multiset ℕ) (t : ℕ) :
    ((conjugate m).take t).sum = (m.map fun p => min p t).sum := by
  have hmap : (conjugate m).take t
      = (List.range (min t m.sup)).map fun j => m.countP (fun p => j < p) := by
    simp only [conjugate, ← List.map_take, List.take_range]
  rw [hmap, ← sum_range_min_eq (fun j => m.countP (fun p => j < p)) m.sup
    (fun j hj => countP_lt_eq_zero hj) t]
  exact sum_range_countP m t

/-! ### Min-sums of the component intervals -/

/-- The capped sum over the chain `{a+1,…,a+t}` is `t * (t+1)` when `t < a`. -/
theorem cB_Icc_chain_min_sum {a t : ℕ} (hta : t < a) :
    ((((Finset.Icc (a + 1) (a + t)).val : Multiset ℕ)).map
      (fun p => min p (t + 1))).sum = t * (t + 1) := by
  rw [Finset.sum_map_val]
  have hf : ∀ x ∈ Finset.Icc (a + 1) (a + t), min x (t + 1) = t + 1 := by
    intro x hx
    rw [Finset.mem_Icc] at hx
    omega
  rw [Finset.sum_const_nat hf, Nat.card_Icc]
  have : (a + t) + 1 - (a + 1) = t := by omega
  rw [this]

/-- The capped sum over the doubled part `{a,a}` is `2 * (t+1)` when `t < a`. -/
theorem cB_pair_min_sum {a t : ℕ} (hta : t < a) :
    ((({a, a} : Multiset ℕ).map (fun p => min p (t + 1))).sum = 2 * (t + 1)) := by
  have hmin : min a (t + 1) = t + 1 := by omega
  rw [cA_pair_eq]
  simp [hmin]
  ring

/-- On `[1,t]` the cap `t+1` never bites. -/
theorem cB_Icc_small_min_sum (t : ℕ) :
    ((((Finset.Icc 1 t).val : Multiset ℕ)).map (fun p => min p (t + 1))).sum
      = ((Finset.Icc 1 t).val : Multiset ℕ).sum := by
  rw [Finset.sum_map_val, Finset.sum_val]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.mem_Icc] at hx
  have hxt : x ≤ t := hx.2
  rw [Nat.min_eq_left (by omega : x ≤ t + 1)]
  rfl

/-- On `[t+1, a-1]` every cap `t+1` equals the whole part. -/
theorem cB_Icc_big_min_sum {a t : ℕ} (hta : t < a) :
    ((((Finset.Icc (t + 1) (a - 1)).val : Multiset ℕ)).map
      (fun p => min p (t + 1))).sum = (Finset.Icc (t + 1) (a - 1)).card * (t + 1) := by
  rw [Finset.sum_map_val]
  have hf : ∀ x ∈ Finset.Icc (t + 1) (a - 1), min x (t + 1) = t + 1 := by
    intro x hx
    rw [Finset.mem_Icc] at hx
    omega
  rw [Finset.sum_const_nat hf]

/-- Splitting `[1,a-1]` at `t` in Case B (`t < a`). -/
theorem cB_Icc_split {a t : ℕ} (hta : t < a) :
    ((Finset.Icc 1 (a - 1)).val : Multiset ℕ)
      = (Finset.Icc 1 t).val + (Finset.Icc (t + 1) (a - 1)).val := by
  apply Multiset.ext.mpr
  intro x
  rw [Multiset.count_add, finset_val_count, finset_val_count, finset_val_count]
  simp only [Finset.mem_Icc]
  by_cases h1 : 1 ≤ x
  · by_cases h2 : x ≤ t
    · have h3 : x ≤ a - 1 := by omega
      simp [h1, h2, h3]
    · by_cases h3 : x ≤ a - 1
      · have h4 : t + 1 ≤ x := by omega
        simp [h1, h2, h3, h4]
      · simp [h1, h2, h3]
  · have hx0 : x = 0 := by omega
    subst hx0
    simp

/-- The hole multiset has the same capped sum as its ordinary sum. -/
theorem cB_holes_min_sum (L : Multiset ℕ) (t : ℕ) :
    ((cB_holeMs L t).map (fun p => min p (t + 1))).sum = (cB_holeMs L t).sum := by
  have hmap : (cB_holeMs L t).map (fun p => min p (t + 1)) = (cB_holeMs L t).map id := by
    apply Multiset.map_congr rfl
    intro x hx
    rw [cB_holeMs, Multiset.mem_filter, Finset.mem_val, Finset.mem_Icc] at hx
    have hxt : x ≤ t := hx.1.2
    have hle : x ≤ t + 1 := by omega
    show min x (t + 1) = id x
    rw [Nat.min_eq_left hle]
    rfl
  rw [hmap, Multiset.map_id]

/-- Adding the top element to `[1,t]`. -/
theorem cB_Icc_sum_succ (t : ℕ) :
    ((Finset.Icc 1 (t + 1)).val : Multiset ℕ).sum
      = ((Finset.Icc 1 t).val : Multiset ℕ).sum + (t + 1) := by
  rw [Finset.sum_val, Finset.sum_val]
  simp only [id_eq]
  rw [Finset.sum_Icc_succ_top (by omega) (fun k => k)]

/-- The chain sum is `t*a` plus the sum of `[1,t]`. -/
theorem cA_chainL_sum (a t : ℕ) :
    (cA_chainL a t).sum = t * a + ((Finset.Icc 1 t).val : Multiset ℕ).sum := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [cA_chainL_succ, List.sum_cons, ih, cB_Icc_sum_succ]
    ring

/-- The head of the chain is the largest part `a+t`. -/
theorem cA_chainL_head {a t : ℕ} (ht : 1 ≤ t) :
    ((cA_chainL a t).take 1).sum = a + t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  rw [cA_chainL_succ]
  simp
  omega

/-- The first `t+1` sorted parts of the cascade are the chain followed by one copy of `a`. -/
theorem cB_sorted_take_sum {a t : ℕ} {L : Multiset ℕ} (hLlt : ∀ p ∈ L, p < a) :
    ((sortedParts ((((Finset.Icc (a + 1) (a + t)).val : Multiset ℕ) +
      ({a, a} : Multiset ℕ) + L))).take (t + 1)).sum
      = (cA_chainL a t).sum + a := by
  rw [cA_sortedParts_cascade hLlt]
  rw [List.take_append, cA_chainL_length]
  rw [List.take_of_length_le (by rw [cA_chainL_length]; omega)]
  have hsub : t + 1 - t = 1 := by omega
  rw [hsub]
  simp

/-! ### The main bound -/

theorem cB_holes_sum_gt {a t : ℕ} (ha : 3 ≤ a) (ht : 2 ≤ t) {L : Multiset ℕ}
    (hLpos : ∀ p ∈ L, 1 ≤ p) (hLlt : ∀ p ∈ L, p < a)
    (hLcount : ∀ p ∈ L, L.count p = 1)
    (hfull : ∀ c, t + 1 ≤ c → c < a → L.count c ≠ 0)
    (hwide : IsWide ((((Finset.Icc (a + 1) (a + t)).val : Multiset ℕ) +
      ({a, a} : Multiset ℕ) + L))) :
    t < (cB_holes L t).sum := by
  classical
  set F : Multiset ℕ := ((((Finset.Icc (a + 1) (a + t)).val : Multiset ℕ) +
    ({a, a} : Multiset ℕ) + L)) with hF
  have hwideF : IsWide F := by simpa [hF] using hwide
  set H : Multiset ℕ := cB_holeMs L t with hH
  have hHsum : (cB_holes L t).sum = H.sum := by
    rw [cB_holes_sum_eq, hH]
  rw [hHsum]
  by_contra hcon
  have hle : H.sum ≤ t := by omega
  by_cases hta : t < a
  · -- Case `t < a`: the main computation at `k = t+1`.
    have hLH : L + H = ((Finset.Icc 1 (a - 1)).val : Multiset ℕ) := by
      simpa [hH] using cB_L_add_holes ha hLpos hLlt hLcount hfull hta
    have hminH : (H.map (fun p => min p (t + 1))).sum = H.sum := by
      simpa [hH] using cB_holes_min_sum L t
    have hminL : (L.map (fun p => min p (t + 1))).sum + H.sum =
        (((Finset.Icc 1 (a - 1)).val : Multiset ℕ).map
          (fun p => min p (t + 1))).sum := by
      rw [← hminH, ← Multiset.sum_add, ← Multiset.map_add, hLH]
    have hIccMin : ((((Finset.Icc 1 (a - 1)).val : Multiset ℕ).map
          (fun p => min p (t + 1))).sum)
        = ((Finset.Icc 1 t).val : Multiset ℕ).sum
          + (Finset.Icc (t + 1) (a - 1)).card * (t + 1) := by
      rw [cB_Icc_split hta, Multiset.map_add, Multiset.sum_add,
        cB_Icc_small_min_sum, cB_Icc_big_min_sum hta]
    have hLsum : (L.map (fun p => min p (t + 1))).sum + H.sum =
        ((Finset.Icc 1 t).val : Multiset ℕ).sum
          + (Finset.Icc (t + 1) (a - 1)).card * (t + 1) := by
      rw [hminL, hIccMin]
    have hItot : (F.map (fun p => min p (t + 1))).sum =
        t * (t + 1) + 2 * (t + 1) + (L.map (fun p => min p (t + 1))).sum := by
      rw [hF]
      simp only [Multiset.map_add, Multiset.sum_add]
      rw [cB_Icc_chain_min_sum hta, cB_pair_min_sum hta]
    have htot : (F.map (fun p => min p (t + 1))).sum + H.sum =
        t * (t + 1) + 2 * (t + 1) + ((Finset.Icc 1 t).val : Multiset ℕ).sum
          + (Finset.Icc (t + 1) (a - 1)).card * (t + 1) := by
      omega
    have hdom := hwideF F le_rfl (t + 1)
    have hconjEq := conjugate_take_sum F (t + 1)
    have hAEq : ((sortedParts F).take (t + 1)).sum = (cA_chainL a t).sum + a := by
      simpa [hF] using cB_sorted_take_sum (a := a) (t := t) (L := L) hLlt
    have hleA : (F.map (fun p => min p (t + 1))).sum ≤ (cA_chainL a t).sum + a := by
      have h := hdom
      rw [hconjEq, hAEq] at h
      exact h
    have hchain : (cA_chainL a t).sum =
        t * a + ((Finset.Icc 1 t).val : Multiset ℕ).sum := cA_chainL_sum a t
    have hcb : (Finset.Icc (t + 1) (a - 1)).card + (t + 1) = a := by
      rw [Nat.card_Icc]
      omega
    have hAeq : (cA_chainL a t).sum + a + (t + 1) =
        t * (t + 1) + 2 * (t + 1) + ((Finset.Icc 1 t).val : Multiset ℕ).sum
          + (Finset.Icc (t + 1) (a - 1)).card * (t + 1) := by
      rw [hchain]
      nlinarith [hcb]
    have hbig : t + 1 ≤ H.sum := by omega
    omega
  · -- Case `a ≤ t`.
    by_cases hlt : a < t
    · -- `a < t`: the holes contain both `a` and `t`, so their sum exceeds `t`.
      have haH : a ∈ H := by
        rw [hH, cB_holeMs, Multiset.mem_filter, Finset.mem_val, Finset.mem_Icc]
        exact ⟨⟨by omega, by omega⟩, by intro h; have := hLlt a h; omega⟩
      have htH : t ∈ H := by
        rw [hH, cB_holeMs, Multiset.mem_filter, Finset.mem_val, Finset.mem_Icc]
        exact ⟨⟨by omega, le_rfl⟩, by intro h; have := hLlt t h; omega⟩
      obtain ⟨r, hr⟩ := Multiset.exists_cons_of_mem haH
      have htr : t ∈ r := by
        rw [hr] at htH
        rcases Multiset.mem_cons.mp htH with h | h
        · omega
        · exact h
      obtain ⟨r2, hr2⟩ := Multiset.exists_cons_of_mem htr
      have hsum : H.sum = a + (t + r2.sum) := by
        rw [hr, hr2, Multiset.sum_cons, Multiset.sum_cons]
      omega
    · -- `t = a`: the only hole is `a`; then `F` has `2a+1` parts and largest part `2a`.
      have hta' : t = a := by omega
      have haH : a ∈ H := by
        rw [hH, cB_holeMs, Multiset.mem_filter, Finset.mem_val, Finset.mem_Icc]
        exact ⟨⟨by omega, by omega⟩, by intro h; have := hLlt a h; omega⟩
      obtain ⟨r, hr⟩ := Multiset.exists_cons_of_mem haH
      have hsum : H.sum = a + r.sum := by rw [hr, Multiset.sum_cons]
      have hr0 : r.sum = 0 := by omega
      have hr0' : r = 0 := by
        by_contra hne
        obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
        have hxH : x ∈ H := by rw [hr]; exact Multiset.mem_cons_of_mem hx
        have h1x : 1 ≤ x := by
          rw [hH, cB_holeMs, Multiset.mem_filter, Finset.mem_val, Finset.mem_Icc] at hxH
          exact hxH.1.1
        have := Multiset.le_sum_of_mem hx
        omega
      have hHsingle : H = ({a} : Multiset ℕ) := by
        rw [hr, hr0']
        simp
      have hLeq : L = ((Finset.Icc 1 (a - 1)).val : Multiset ℕ) := by
        apply Multiset.ext.mpr
        intro x
        rw [count_eq_indicator hLcount x, finset_val_count (Finset.Icc 1 (a - 1)) x]
        by_cases hxL : x ∈ L
        · have h1 : 1 ≤ x := hLpos x hxL
          have h2 : x ≤ a - 1 := by have := hLlt x hxL; omega
          simp [hxL, h1, h2, Finset.mem_Icc]
        · have hnot : ¬ (1 ≤ x ∧ x ≤ a - 1) := by
            rintro ⟨h1, h2⟩
            have hxH : x ∈ H := by
              rw [hH, cB_holeMs, Multiset.mem_filter, Finset.mem_val, Finset.mem_Icc]
              exact ⟨⟨h1, by omega⟩, hxL⟩
            rw [hHsingle] at hxH
            have hxa : x = a := by simpa using hxH
            omega
          simp [hxL, hnot, Finset.mem_Icc]
      have hcardL : L.card = a - 1 := by
        rw [hLeq, ← Finset.card_def, Nat.card_Icc]
        omega
      have hcardI : (((Finset.Icc (a + 1) (a + t)).val : Multiset ℕ)).card = t := by
        rw [← Finset.card_def, Nat.card_Icc]
        omega
      have hcardF : F.card = 2 * a + 1 := by
        rw [hF]
        have hpair : (({a, a} : Multiset ℕ)).card = 2 := by
          rw [cA_pair_eq]
          simp
        rw [Multiset.card_add, Multiset.card_add, hcardI, hpair, hcardL]
        omega
      have hposF : ∀ p ∈ F, 1 ≤ p := by
        intro p hp
        rw [hF] at hp
        simp only [Multiset.mem_add] at hp
        rcases hp with hp | hp
        · rcases hp with hp | hp
          · rw [Finset.mem_val, Finset.mem_Icc] at hp
            omega
          · have := cA_mem_pair hp
            omega
        · exact hLpos p hp
      have hcard_conj : ((conjugate F).take 1).sum = F.card := by
        rw [conjugate_take_sum]
        have hmap : (F.map (fun p => min p 1)) = F.map (Function.const ℕ 1) := by
          apply Multiset.map_congr rfl
          intro p hp
          have h1 : 1 ≤ p := hposF p hp
          show min p 1 = (Function.const ℕ 1) p
          simp [Function.const, Nat.min_eq_right h1]
        rw [hmap, Multiset.map_const, Multiset.sum_replicate, Nat.nsmul_eq_mul, mul_one]
      have htop : ((sortedParts F).take 1).sum = a + t := by
        rw [hF, cA_sortedParts_cascade hLlt, List.take_append, cA_chainL_length]
        rw [show 1 - t = 0 by omega, List.take_zero, List.append_nil]
        exact cA_chainL_head (by omega)
      have hdom := hwideF F le_rfl 1
      rw [hcard_conj, htop] at hdom
      omega

/-- The holes of `[1,t]` in `L` are listed without repetitions (they come from a `Finset`). -/
theorem cB_holes_nodup (L : Multiset ℕ) (t : ℕ) : (cB_holes L t).Nodup := by
  have h1 : ((cB_holes L t : List ℕ) : Multiset ℕ) = cB_holeMs L t := by
    unfold cB_holes
    exact Multiset.sort_eq ..
  rw [← Multiset.coe_nodup, h1]
  exact Multiset.Nodup.filter _ (Finset.Icc 1 t).nodup

/-- The hole list is *strictly* decreasing, so its partial sums strictly increase — the
property the chain construction needs. -/
theorem cB_holes_pairwise_gt (L : Multiset ℕ) (t : ℕ) : (cB_holes L t).Pairwise (· > ·) := by
  have hne : (cB_holes L t).Pairwise (· ≠ ·) :=
    List.nodup_iff_pairwise_ne.mp (cB_holes_nodup L t)
  have h := (cB_holes_sorted L t).and hne
  exact h.imp (fun hab => lt_of_le_of_ne hab.1 (Ne.symm hab.2))



/-! ## Shift-chain construction (spliced from `w_shiftchain.lean`) -/

/-- A shifted row against a plain row: only dangers are `Q = d` and `Q = Lh + d`. -/
theorem cA_rowVal_shift_plain {Lh d Q j : ℕ} (h1 : d ≠ Q) (h2 : Lh + d ≠ Q)
    (hjL : j < Lh) (hjQ : j < Q) : cA_rowVal Lh d j ≠ cA_rowVal Q Q j := by
  unfold cA_rowVal
  split_ifs <;> omega

/-- Two shifted rows `(Lh₁, d₁)` and `(Lh₂, d₂)` with `d_i < a ≤ Lh_i`: a collision needs
`d₁ = d₂` or `Lh₁ + d₁ = Lh₂ + d₂`. -/
theorem cA_rowVal_shift_shift {Lh1 Lh2 d1 d2 a j : ℕ}
    (h1 : d1 ≠ d2) (h2 : Lh1 + d1 ≠ Lh2 + d2)
    (hd1 : d1 < a) (hd2 : d2 < a) (hL1 : a ≤ Lh1) (hL2 : a ≤ Lh2)
    (hj1 : j < Lh1) (hj2 : j < Lh2) :
    cA_rowVal Lh1 d1 j ≠ cA_rowVal Lh2 d2 j := by
  unfold cA_rowVal
  by_cases h1j : j < d1 <;> by_cases h2j : j < d2 <;>
    simp only [h1j, h2j, if_true, if_false] <;> omega

/-! ## Partial-sum and shift-index machinery -/

/-- The `k`-th partial sum of a list. -/
def Psum (s : List ℕ) (k : ℕ) : ℕ := (s.take k).sum

theorem Psum_zero (s : List ℕ) : Psum s 0 = 0 := by
  simp [Psum]

theorem Psum_succ {s : List ℕ} {k : ℕ} (hk : k < s.length) :
    Psum s (k + 1) = Psum s k + s[k] := by
  unfold Psum
  exact List.sum_take_succ s k hk

theorem Psum_mono {s : List ℕ} (hpos : ∀ x ∈ s, 1 ≤ x) :
    ∀ {i j : ℕ}, i ≤ j → j ≤ s.length → Psum s i ≤ Psum s j := by
  intro i j
  induction j with
  | zero =>
    intro hij hj
    have hi : i = 0 := by omega
    subst hi
    exact le_rfl
  | succ j ih =>
    intro hij hj
    rcases eq_or_lt_of_le hij with h | h
    · subst h
      exact le_rfl
    · have hj' : j ≤ s.length := by omega
      have h1 : Psum s i ≤ Psum s j := ih (by omega) hj'
      have hlt : Psum s j < Psum s (j + 1) := by
        rw [Psum_succ (by omega)]
        have hmem : s[j] ∈ s := List.getElem_mem (by omega)
        have := hpos s[j] hmem
        omega
      omega

theorem Psum_lt_of_lt {s : List ℕ} (hpos : ∀ x ∈ s, 1 ≤ x) {i j : ℕ}
    (hij : i < j) (hj : j ≤ s.length) : Psum s i < Psum s j := by
  have hi : i < s.length := by omega
  have h1 : Psum s i < Psum s (i + 1) := by
    rw [Psum_succ hi]
    have hmem : s[i] ∈ s := List.getElem_mem hi
    have := hpos s[i] hmem
    omega
  have h2 : Psum s (i + 1) ≤ Psum s j := Psum_mono hpos (by omega) hj
  omega

theorem Psum_strict_inj {s : List ℕ} (hpos : ∀ x ∈ s, 1 ≤ x) {i j : ℕ}
    (hi : i ≤ s.length) (hj : j ≤ s.length) (he : Psum s i = Psum s j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · have := Psum_lt_of_lt hpos h hj; omega
  · exact h
  · have := Psum_lt_of_lt hpos h hi; omega

theorem Psum_pos_of_pos {s : List ℕ} (hpos : ∀ x ∈ s, 1 ≤ x) {k : ℕ}
    (hk0 : 0 < k) (hk : k ≤ s.length) : 0 < Psum s k := by
  have h := Psum_lt_of_lt hpos hk0 hk
  rw [Psum_zero] at h
  exact h

/-- Row index of the shifted row corresponding to the `k`-th partial sum. -/
noncomputable def shiftIdx (t : ℕ) (s : List ℕ) (k : ℕ) : ℕ :=
  if Psum s k = 0 then t else t - Psum s k

theorem shiftIdx_inj {s : List ℕ} (hpos : ∀ x ∈ s, 1 ≤ x) {t k l : ℕ}
    (hk : k < s.length) (hl : l < s.length)
    (hPk : Psum s k ≤ t) (hPl : Psum s l ≤ t)
    (he : shiftIdx t s k = shiftIdx t s l) : k = l := by
  unfold shiftIdx at he
  by_cases hk0 : Psum s k = 0
  · by_cases hl0 : Psum s l = 0
    · have hk' : k = 0 := by
        by_contra h
        have := Psum_pos_of_pos hpos (by omega) (le_of_lt hk)
        omega
      have hl' : l = 0 := by
        by_contra h
        have := Psum_pos_of_pos hpos (by omega) (le_of_lt hl)
        omega
      omega
    · rw [if_pos hk0, if_neg hl0] at he
      have hlpos : 0 < Psum s l := Nat.pos_of_ne_zero hl0
      omega
  · by_cases hl0 : Psum s l = 0
    · rw [if_neg hk0, if_pos hl0] at he
      have hkpos : 0 < Psum s k := Nat.pos_of_ne_zero hk0
      omega
    · rw [if_neg hk0, if_neg hl0] at he
      have hP : Psum s k = Psum s l := by omega
      exact Psum_strict_inj hpos (le_of_lt hk) (le_of_lt hl) hP

/-- The shift parameter assigned to row `i` of `lam`: if `i` is the shifted row for some
`s[k]` (`k < s.length`), return `s[k]`; otherwise return the plain parameter `rowLen lam i`. -/
noncomputable def shiftD (lam : Multiset ℕ) (t : ℕ) (s : List ℕ) (i : ℕ) : ℕ := by
  classical
  exact if h : ∃ k, k < s.length ∧ shiftIdx t s k = i then
    s.getD (Classical.choose h) 0
  else rowLen lam i

theorem shiftD_of_shifted {lam : Multiset ℕ} {t : ℕ} {s : List ℕ}
    (hpos : ∀ x ∈ s, 1 ≤ x) (hs_le : ∀ i < s.length, Psum s i ≤ t)
    {i k : ℕ} (hk : k < s.length) (hi : shiftIdx t s k = i) :
    shiftD lam t s i = s.getD k 0 := by
  unfold shiftD
  have hex : ∃ k', k' < s.length ∧ shiftIdx t s k' = i := ⟨k, hk, hi⟩
  rw [dif_pos hex]
  have hkc : Classical.choose hex < s.length := (Classical.choose_spec hex).1
  have hisc : shiftIdx t s (Classical.choose hex) = i := (Classical.choose_spec hex).2
  have heq : Classical.choose hex = k :=
    shiftIdx_inj hpos hkc hk (hs_le _ hkc) (hs_le _ hk) (by rw [hisc, hi])
  rw [heq]

theorem shiftD_of_not_shifted {lam : Multiset ℕ} {t : ℕ} {s : List ℕ} {i : ℕ}
    (h : ¬ ∃ k, k < s.length ∧ shiftIdx t s k = i) :
    shiftD lam t s i = rowLen lam i := by
  unfold shiftD
  rw [dif_neg h]

/-! ## Holes and usable holes -/

/-- The usable holes: holes below `a`, i.e. valid shift parameters. -/
def usableHoleMs (a : ℕ) (L : Multiset ℕ) (t : ℕ) : Multiset ℕ :=
  (cB_holeMs L t).filter (fun h => h < a)

/-- The usable holes as a list (decreasing, hence without duplicates). -/
def usableHoles (a : ℕ) (L : Multiset ℕ) (t : ℕ) : List ℕ :=
  (usableHoleMs a L t).sort (· ≥ ·)

theorem cB_holeMs_mem {L : Multiset ℕ} {t h : ℕ} :
    h ∈ cB_holeMs L t ↔ 1 ≤ h ∧ h ≤ t ∧ h ∉ L := by
  unfold cB_holeMs
  rw [Multiset.mem_filter, Finset.mem_val, Finset.mem_Icc]
  tauto

theorem usableHoleMs_mem {a : ℕ} {L : Multiset ℕ} {t h : ℕ} :
    h ∈ usableHoleMs a L t ↔ 1 ≤ h ∧ h ≤ t ∧ h ∉ L ∧ h < a := by
  unfold usableHoleMs
  rw [Multiset.mem_filter, cB_holeMs_mem]
  tauto

theorem usableHoles_mem {a : ℕ} {L : Multiset ℕ} {t h : ℕ} :
    h ∈ usableHoles a L t ↔ h ∈ usableHoleMs a L t := by
  unfold usableHoles
  rw [Multiset.mem_sort]

theorem usableHoles_sum_eq (a : ℕ) (L : Multiset ℕ) (t : ℕ) :
    (usableHoles a L t).sum = (usableHoleMs a L t).sum := by
  unfold usableHoles
  rw [← Multiset.sum_coe, Multiset.sort_eq]

theorem usableHoles_nodup (a : ℕ) (L : Multiset ℕ) (t : ℕ) :
    (usableHoles a L t).Nodup := by
  have h1 : ((usableHoles a L t : List ℕ) : Multiset ℕ) = usableHoleMs a L t := by
    unfold usableHoles
    exact Multiset.sort_eq ..
  rw [← Multiset.coe_nodup, h1]
  unfold usableHoleMs
  exact Multiset.Nodup.filter _ (Multiset.Nodup.filter _ (Finset.Icc 1 t).nodup)

/-- When `t < a`, every hole is usable, so filtering by `h < a` changes nothing. -/
theorem usableHoleMs_eq_of_lt {a t : ℕ} (hta : t < a) (L : Multiset ℕ) :
    usableHoleMs a L t = cB_holeMs L t := by
  unfold usableHoleMs
  rw [Multiset.filter_eq_self]
  intro h hh
  have := (cB_holeMs_mem.mp hh).2.1
  omega

theorem usableHoleMs_sum_eq_of_lt {a t : ℕ} (hta : t < a) (L : Multiset ℕ) :
    (usableHoleMs a L t).sum = (cB_holeMs L t).sum := by
  rw [usableHoleMs_eq_of_lt hta L]

/-! ## Extracting a shift chain from a list of usable holes -/

/-- Prefix-sum step for lists. -/
theorem list_sum_take_succ {H : List ℕ} {k : ℕ} (hk : k < H.length) :
    (H.take (k + 1)).sum = (H.take k).sum + H.getD k 0 := by
  rw [List.sum_take_succ H k hk, List.getD_eq_getElem (l := H) (d := 0) (n := k) hk]

/-- Given a nodup list `H` of positive integers with total sum `> t`, take the shortest
initial segment whose sum exceeds `t`.  Cutting off its last element gives shifts
`s_0, …, s_m` with partial sums `P_k ≤ t` for `k ≤ m` and `P_{m+1} > t`. -/
theorem exists_shift_chain (H : List ℕ) (t : ℕ) (hHnd : H.Nodup)
    (hHpos : ∀ x ∈ H, 0 < x) (hsum : t < H.sum) :
    ∃ (m : ℕ) (P s : ℕ → ℕ),
      P 0 = 0 ∧
      (∀ k, k < m + 1 → P (k + 1) = P k + s k) ∧
      (∀ k, k ≤ m → 0 < s k) ∧
      (∀ k, k ≤ m → P k ≤ t) ∧
      t < P (m + 1) ∧
      (∀ k, k ≤ m → s k ∈ H) ∧
      (∀ k l, k ≤ m → l ≤ m → k ≠ l → s k ≠ s l) := by
  classical
  let pref : ℕ → ℕ := fun k => (H.take k).sum
  have hpref0 : pref 0 = 0 := by simp [pref]
  have hpreflen : pref H.length = H.sum := by simp [pref]
  have hex : ∃ k, pref k > t := ⟨H.length, by rw [hpreflen]; exact hsum⟩
  let k0 := Nat.find hex
  have hk0spec : pref k0 > t := Nat.find_spec hex
  have hk0min : ∀ i < k0, pref i ≤ t := by
    intro i hi
    have := Nat.find_min hex hi
    omega
  have hk0le : k0 ≤ H.length := by
    by_contra h
    have hlenlt : H.length < k0 := by omega
    have := hk0min H.length hlenlt
    rw [hpreflen] at this
    omega
  have hk0pos : 0 < k0 := by
    by_contra h
    have hz : k0 = 0 := by omega
    rw [hz, hpref0] at hk0spec
    omega
  let m := k0 - 1
  have hm1 : m + 1 = k0 := by omega
  refine ⟨m, pref, fun k => H.getD k 0, hpref0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    apply list_sum_take_succ
    omega
  · intro k hk
    have hkm : k < m + 1 := by omega
    have hklen : k < H.length := by omega
    show 0 < H.getD k 0
    rw [List.getD_eq_getElem (l := H) (d := 0) (n := k) hklen]
    exact hHpos H[k] (List.getElem_mem hklen)
  · intro k hk
    have hklt : k < k0 := by omega
    exact hk0min k hklt
  · rw [hm1]
    exact hk0spec
  · intro k hk
    have hklen : k < H.length := by omega
    show H.getD k 0 ∈ H
    rw [List.getD_eq_getElem (l := H) (d := 0) (n := k) hklen]
    exact List.getElem_mem hklen
  · intro k l hk hl hkl hEq
    have hklen : k < H.length := by omega
    have hllen : l < H.length := by omega
    have hEq' : H[k] = H[l] := by
      simpa only [List.getD_eq_getElem (l := H) (d := 0) (n := k) hklen,
        List.getD_eq_getElem (l := H) (d := 0) (n := l) hllen] using hEq
    exact hkl (hHnd.getElem_inj_iff.mp hEq')

/-! ## The shift-chain theorem -/

theorem shiftchain_latin {a t : ℕ} (ha : 3 ≤ a) (ht : 1 ≤ t) (L : Multiset ℕ)
    (hLpos : ∀ p ∈ L, 1 ≤ p) (hLlt : ∀ p ∈ L, p < a) (hLcount : ∀ p ∈ L, L.count p = 1)
    (s : List ℕ) (hs_pos : ∀ x ∈ s, 1 ≤ x) (hs_lt : ∀ x ∈ s, x < a)
    (hs_notMem : ∀ x ∈ s, x ∉ L) (hs_nd : s.Nodup)
    (hs_le : ∀ i < s.length, Psum s i ≤ t)
    (hs_gt : t < Psum s s.length) :
    IsLatin (((Finset.Icc (a+1) (a+t)).val : Multiset ℕ) + ({a, a} : Multiset ℕ) + L) := by
  classical
  have _ := hLpos
  set F : Multiset ℕ :=
    ((Finset.Icc (a+1) (a+t)).val : Multiset ℕ) + ({a, a} : Multiset ℕ) + L with hF
  set lo : List ℕ := L.sort (· ≥ ·) with hlo

  have hrows : sortedParts F = cA_chainL a t ++ ([a, a] ++ lo) := by
    rw [hF, hlo]
    exact cA_sortedParts_cascade hLlt

  have hLnd : L.Nodup := by
    rw [Multiset.nodup_iff_count_le_one (s := L)]
    intro x
    by_cases hx : x ∈ L
    · rw [hLcount x hx]
    · rw [Multiset.count_eq_zero.mpr hx]
      exact Nat.zero_le 1
  have hlo_coe : (lo : Multiset ℕ) = L := by
    rw [hlo]
    exact Multiset.sort_eq (s := L) (r := (· ≥ ·))
  have hlo_nd : lo.Nodup := by
    have h : (lo : Multiset ℕ).Nodup := by rw [hlo_coe]; exact hLnd
    exact Multiset.coe_nodup.mp h
  have hlo_mem : ∀ {x : ℕ}, x ∈ lo ↔ x ∈ L := by
    intro x
    rw [hlo]
    exact Multiset.mem_sort (a := x) (s := L) (r := (· ≥ ·))
  have hlo_lt : ∀ x ∈ lo, x < a := by
    intro x hx
    exact hLlt x ((hlo_mem).mp hx)
  have hgetD_lt : ∀ k, lo.getD k 0 < a := by
    intro k
    rcases lt_or_ge k lo.length with h | h
    · have hget : lo.getD k 0 = lo[k] := List.getD_eq_getElem (l := lo) (d := 0) (n := k) h
      have : lo.getD k 0 ∈ lo := by rw [hget]; exact List.getElem_mem _
      exact hlo_lt _ this
    · rw [List.getD_eq_default (l := lo) (d := 0) (n := k) (by omega)]
      omega
  have hgetD_len : ∀ k, 0 < lo.getD k 0 → k < lo.length := by
    intro k hk
    by_contra h
    rw [List.getD_eq_default (l := lo) (d := 0) (n := k) (by omega)] at hk
    omega
  have hgetD_inj : ∀ k k', k < lo.length → k' < lo.length →
      lo.getD k 0 = lo.getD k' 0 → k = k' := by
    intro k k' h1 h2 h
    have e1 : lo.getD k 0 = lo[k] := List.getD_eq_getElem (l := lo) (d := 0) (n := k) h1
    have e2 : lo.getD k' 0 = lo[k'] := List.getD_eq_getElem (l := lo) (d := 0) (n := k') h2
    rw [e1, e2] at h
    exact hlo_nd.getElem_inj_iff.mp h

  have hlen_chain : (cA_chainL a t).length = t := cA_chainL_length a t
  have rl_chain : ∀ i, i < t → rowLen F i = a + t - i := by
    intro i hi
    simp only [rowLen, hrows]
    rw [List.getD_append (l := cA_chainL a t) (l' := [a, a] ++ lo) (d := 0) (n := i) (by omega)]
    exact cA_chainL_getD hi
  have rl_t : rowLen F t = a := by
    simp only [rowLen, hrows]
    rw [List.getD_append_right (l := cA_chainL a t) (l' := [a, a] ++ lo) (d := 0) (n := t) (by omega)]
    rw [show t - (cA_chainL a t).length = 0 by omega, List.getD_append (l := [a, a]) (l' := lo)
      (d := 0) (n := 0) (by simp)]
    rfl
  have rl_t1 : rowLen F (t + 1) = a := by
    simp only [rowLen, hrows]
    rw [List.getD_append_right (l := cA_chainL a t) (l' := [a, a] ++ lo) (d := 0) (n := t + 1) (by omega)]
    rw [show t + 1 - (cA_chainL a t).length = 1 by omega, List.getD_append (l := [a, a]) (l' := lo)
      (d := 0) (n := 1) (by simp)]
    rfl
  have rl_lo : ∀ i, t + 2 ≤ i → rowLen F i = lo.getD (i - t - 2) 0 := by
    intro i hi
    simp only [rowLen, hrows]
    rw [List.getD_append_right (l := cA_chainL a t) (l' := [a, a] ++ lo) (d := 0) (n := i) (by omega)]
    rw [show i - (cA_chainL a t).length = i - t by omega]
    rw [List.getD_append_right (l := [a, a]) (l' := lo) (d := 0) (n := i - t)
      (by simp only [List.length_cons, List.length_nil]; omega)]
    simp

  have rl_mem : ∀ i, 0 < rowLen F i → rowLen F i ∈ F := by
    intro i hi
    have hlen : i < (sortedParts F).length := by
      by_contra hle
      have hz : (sortedParts F).getD i 0 = 0 :=
        List.getD_eq_default (l := sortedParts F) (d := 0) (n := i) (by omega)
      simp only [rowLen] at hi
      rw [hz] at hi
      omega
    have hget : (sortedParts F).getD i 0 = (sortedParts F)[i] :=
      List.getD_eq_getElem (l := sortedParts F) (d := 0) (n := i) hlen
    have hmem : (sortedParts F).getD i 0 ∈ sortedParts F := by
      rw [hget]; exact List.getElem_mem _
    exact (Multiset.mem_sort (s := F) (r := (· ≥ ·))).mp hmem

  have rl_cases : ∀ i, (i < t ∧ rowLen F i = a + t - i) ∨ (i = t ∧ rowLen F i = a) ∨
      (i = t + 1 ∧ rowLen F i = a) ∨ (t + 2 ≤ i ∧ rowLen F i = lo.getD (i - t - 2) 0) := by
    intro i
    rcases lt_or_ge i t with h | h
    · exact Or.inl ⟨h, rl_chain i h⟩
    · rcases lt_or_ge i (t + 1) with h1 | h1
      · have hit : i = t := by omega
        subst hit
        exact Or.inr (Or.inl ⟨rfl, rl_t⟩)
      · rcases lt_or_ge i (t + 2) with h2 | h2
        · have hit : i = t + 1 := by omega
          subst hit
          exact Or.inr (Or.inr (Or.inl ⟨rfl, rl_t1⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨h2, rl_lo i h2⟩))

  have rl_le : ∀ i, rowLen F i ≤ a + t := by
    intro i
    rcases rl_cases i with ⟨hi, ri⟩ | ⟨hi, ri⟩ | ⟨hi, ri⟩ | ⟨hi, ri⟩
    · omega
    · omega
    · omega
    · have := hgetD_lt (i - t - 2)
      omega

  have rl_eq_a : ∀ i, rowLen F i = a → i = t ∨ i = t + 1 := by
    intro i h
    rcases rl_cases i with ⟨hi, ri⟩ | ⟨hi, ri⟩ | ⟨hi, ri⟩ | ⟨hi, ri⟩
    · omega
    · exact Or.inl hi
    · exact Or.inr hi
    · have hlt := hgetD_lt (i - t - 2)
      omega

  have rl_gt_a : ∀ i, a < rowLen F i → i < t ∧ rowLen F i = a + t - i := by
    intro i hi
    rcases rl_cases i with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1, h2⟩
    · omega
    · omega
    · have hlt := hgetD_lt (i - t - 2)
      omega

  have rl_eq_shifted_index : ∀ i P, 0 < P → P ≤ t → rowLen F i = a + P → i = t - P := by
    intro i P hP hPt h
    rcases rl_cases i with ⟨hi, ri⟩ | ⟨hi, ri⟩ | ⟨hi, ri⟩ | ⟨hi, ri⟩
    · omega
    · omega
    · omega
    · have hlt := hgetD_lt (i - t - 2)
      omega

  have rowLen_eq_of_pos : ∀ i i', 0 < rowLen F i → 0 < rowLen F i' →
      rowLen F i = rowLen F i' →
      i = i' ∨ (i = t ∧ i' = t + 1) ∨ (i = t + 1 ∧ i' = t) := by
    intro i i' hpi hpi' heq
    rcases lt_trichotomy (rowLen F i) a with hlt | heq_a | hgt
    · have hi_lo : t + 2 ≤ i := by
        rcases rl_cases i with ⟨hi, ri⟩ | ⟨hi, ri⟩ | ⟨hi, ri⟩ | ⟨hi, _⟩
        · omega
        · omega
        · omega
        · exact hi
      have hi'_lt_a : rowLen F i' < a := by rw [← heq]; exact hlt
      have hi'_lo : t + 2 ≤ i' := by
        rcases rl_cases i' with ⟨hi, ri⟩ | ⟨hi, ri⟩ | ⟨hi, ri⟩ | ⟨hi, _⟩
        · omega
        · omega
        · omega
        · exact hi
      have hki : i - t - 2 < lo.length :=
        hgetD_len (i - t - 2) (by rw [← rl_lo i hi_lo]; exact hpi)
      have hki' : i' - t - 2 < lo.length :=
        hgetD_len (i' - t - 2) (by rw [← rl_lo i' hi'_lo]; exact hpi')
      have hget_eq : lo.getD (i - t - 2) 0 = lo.getD (i' - t - 2) 0 := by
        rw [← rl_lo i hi_lo, ← rl_lo i' hi'_lo]
        exact heq
      have hidx := hgetD_inj (i - t - 2) (i' - t - 2) hki hki' hget_eq
      exact Or.inl (by omega)
    · have hi := rl_eq_a i heq_a
      have hi' : i' = t ∨ i' = t + 1 := by
        apply rl_eq_a i'
        rw [← heq, heq_a]
      rcases hi with h1 | h1 <;> rcases hi' with h2 | h2
      · exact Or.inl (h1.trans h2.symm)
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
      · exact Or.inl (h1.trans h2.symm)
    · have hi : i < t ∧ rowLen F i = a + t - i := rl_gt_a i hgt
      have hi' : i' < t ∧ rowLen F i' = a + t - i' := by
        apply rl_gt_a i'
        rw [← heq]; exact hgt
      exact Or.inl (by omega)

  have hlen_pos : 0 < s.length := by
    by_contra h
    have hs0 : s.length = 0 := by omega
    have hgt := hs_gt
    rw [hs0, Psum_zero] at hgt
    omega

  have rl_shiftIdx : ∀ k, k < s.length → rowLen F (shiftIdx t s k) = a + Psum s k := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      have h0 : Psum s 0 = 0 := Psum_zero s
      simp [shiftIdx, h0, rl_t]
    · have hPpos : 0 < Psum s k := Psum_pos_of_pos hs_pos (by omega) (le_of_lt hk)
      have hPne : Psum s k ≠ 0 := by omega
      have hPle : Psum s k ≤ t := hs_le k hk
      have hsimp : shiftIdx t s k = t - Psum s k := by
        simp [shiftIdx, hPne]
      rw [hsimp]
      have hidxlt : t - Psum s k < t := by omega
      rw [rl_chain (t - Psum s k) hidxlt]
      omega

  have shiftD_bounds : ∀ i, 0 < rowLen F i →
      1 ≤ shiftD F t s i ∧ shiftD F t s i ≤ rowLen F i := by
    intro i hpos
    by_cases hsh : ∃ k, k < s.length ∧ shiftIdx t s k = i
    · rcases hsh with ⟨k, hk, hi⟩
      have hval : shiftD F t s i = s[k] := by
        rw [shiftD_of_shifted hs_pos hs_le hk hi]
        exact List.getD_eq_getElem (l := s) (d := 0) (n := k) hk
      have hLh : rowLen F i = a + Psum s k := by
        rw [← hi]
        exact rl_shiftIdx k hk
      have hmem : s[k] ∈ s := List.getElem_mem hk
      have h1 := hs_pos s[k] hmem
      have h2 := hs_lt s[k] hmem
      rw [hval]
      constructor <;> omega
    · have hval := shiftD_of_not_shifted (lam := F) (t := t) (s := s) (i := i) hsh
      rw [hval]
      omega

  have shifted_vs_plain : ∀ i i' j,
      (∃ k, k < s.length ∧ shiftIdx t s k = i) →
      (¬ ∃ k, k < s.length ∧ shiftIdx t s k = i') →
      j < rowLen F i → j < rowLen F i' →
      cA_rowVal (rowLen F i) (shiftD F t s i) j
        ≠ cA_rowVal (rowLen F i') (rowLen F i') j := by
    intro i i' j hsi hsi' hj hj'
    rcases hsi with ⟨k, hk, hi⟩
    have hd_i : shiftD F t s i = s[k] := by
      rw [shiftD_of_shifted hs_pos hs_le hk hi]
      exact List.getD_eq_getElem (l := s) (d := 0) (n := k) hk
    have hLh_i : rowLen F i = a + Psum s k := by
      rw [← hi]
      exact rl_shiftIdx k hk
    have hQ_mem : rowLen F i' ∈ F := rl_mem i' (by omega)
    have hd_ne_Q : shiftD F t s i ≠ rowLen F i' := by
      rw [hd_i]
      intro heq
      have hmemF : s[k] ∈ F := by rw [heq]; exact hQ_mem
      have hlt := hs_lt s[k] (List.getElem_mem hk)
      have hnotF : s[k] ∉ F := by
        rw [hF]
        exact cA_notMem_cascade (a := a) (t := t) (L := L) (x := s[k])
          (by omega)
          (by omega)
          (hs_notMem s[k] (List.getElem_mem hk))
      exact hnotF hmemF
    have hLhd_ne_Q : rowLen F i + shiftD F t s i ≠ rowLen F i' := by
      rw [hLh_i, hd_i]
      intro heq
      have hpair : a + Psum s k + s[k] = a + Psum s (k + 1) := by
        rw [Psum_succ hk]
        omega
      have hQ_eq : rowLen F i' = a + Psum s (k + 1) := by
        rw [hpair] at heq
        exact heq.symm
      have hk1_le : k + 1 ≤ s.length := by omega
      by_cases hlt : k + 1 < s.length
      · have hPpos : 0 < Psum s (k + 1) := Psum_pos_of_pos hs_pos (by omega) hk1_le
        have hPle : Psum s (k + 1) ≤ t := hs_le (k + 1) hlt
        have hidx := rl_eq_shifted_index i' (Psum s (k + 1)) hPpos hPle hQ_eq
        apply hsi'
        refine ⟨k + 1, hlt, ?_⟩
        simp only [shiftIdx, if_neg (by omega : Psum s (k + 1) ≠ 0)]
        exact hidx.symm
      · have hkeq : k + 1 = s.length := by omega
        have hPgt : t < Psum s (k + 1) := by rw [hkeq]; exact hs_gt
        have hle := rl_le i'
        omega
    exact cA_rowVal_shift_plain (Lh := rowLen F i) (d := shiftD F t s i)
      (Q := rowLen F i') hd_ne_Q hLhd_ne_Q hj hj'

  refine ⟨fun i j => cA_rowVal (rowLen F i) (shiftD F t s i) j, ?_, ?_⟩
  · -- row bounds and injectivity
    intro i
    constructor
    · intro j hj
      have hb := shiftD_bounds i (by omega)
      exact Finset.mem_Icc.mpr
        (cA_rowVal_bounds (Lh := rowLen F i) (d := shiftD F t s i) hb.1 hb.2 hj)
    · intro x hx y hy hxy
      simp only [Set.mem_Iio] at hx hy
      have hb := shiftD_bounds i (by omega)
      exact cA_rowVal_inj (Lh := rowLen F i) (d := shiftD F t s i) hb.1 hb.2 hx hy hxy
  · -- column distinctness
    intro i i' j hii hj hj'
    change cA_rowVal (rowLen F i) (shiftD F t s i) j ≠
      cA_rowVal (rowLen F i') (shiftD F t s i') j
    by_cases hsi : ∃ k, k < s.length ∧ shiftIdx t s k = i
    · rcases hsi with ⟨k, hk, hi⟩
      have hsi_ex : ∃ k, k < s.length ∧ shiftIdx t s k = i := ⟨k, hk, hi⟩
      by_cases hsi' : ∃ k, k < s.length ∧ shiftIdx t s k = i'
      · -- shifted vs shifted
        rcases hsi' with ⟨l, hl, hi'⟩
        have hkl : k ≠ l := by
          intro hEq
          apply hii
          rw [← hi, ← hi', hEq]
        have hd_i : shiftD F t s i = s[k] := by
          rw [shiftD_of_shifted hs_pos hs_le hk hi]
          exact List.getD_eq_getElem (l := s) (d := 0) (n := k) hk
        have hd_i' : shiftD F t s i' = s[l] := by
          rw [shiftD_of_shifted hs_pos hs_le hl hi']
          exact List.getD_eq_getElem (l := s) (d := 0) (n := l) hl
        have hLh_i : rowLen F i = a + Psum s k := by
          rw [← hi]
          exact rl_shiftIdx k hk
        have hLh_i' : rowLen F i' = a + Psum s l := by
          rw [← hi']
          exact rl_shiftIdx l hl
        have hd_ne : shiftD F t s i ≠ shiftD F t s i' := by
          rw [hd_i, hd_i']
          intro hEq
          exact hkl (hs_nd.getElem_inj_iff.mp hEq)
        have hsum_ne : rowLen F i + shiftD F t s i ≠ rowLen F i' + shiftD F t s i' := by
          rw [hLh_i, hLh_i', hd_i, hd_i']
          intro heq
          have hk1 := Psum_succ hk
          have hl1 := Psum_succ hl
          have hP : Psum s (k + 1) = Psum s (l + 1) := by omega
          have hkl1 := Psum_strict_inj hs_pos (by omega : k + 1 ≤ s.length)
            (by omega : l + 1 ≤ s.length) hP
          omega
        exact cA_rowVal_shift_shift (Lh1 := rowLen F i) (Lh2 := rowLen F i')
          (d1 := shiftD F t s i) (d2 := shiftD F t s i') (a := a) (j := j)
          hd_ne hsum_ne
          (by rw [hd_i]; exact hs_lt s[k] (List.getElem_mem hk))
          (by rw [hd_i']; exact hs_lt s[l] (List.getElem_mem hl))
          (by rw [hLh_i]; omega)
          (by rw [hLh_i']; omega)
          hj hj'
      · -- shifted vs plain
        rw [shiftD_of_not_shifted (lam := F) (t := t) (s := s) (i := i') hsi']
        exact shifted_vs_plain i i' j hsi_ex hsi' hj hj'
    · by_cases hsi' : ∃ k, k < s.length ∧ shiftIdx t s k = i'
      · -- plain vs shifted
        have h := shifted_vs_plain i' i j hsi' hsi hj' hj
        rw [shiftD_of_not_shifted (lam := F) (t := t) (s := s) (i := i) hsi]
        exact Ne.symm h
      · -- plain vs plain
        rw [shiftD_of_not_shifted (lam := F) (t := t) (s := s) (i := i) hsi,
          shiftD_of_not_shifted (lam := F) (t := t) (s := s) (i := i') hsi']
        have hpos_i : 0 < rowLen F i := by omega
        have hpos_i' : 0 < rowLen F i' := by omega
        have hlen_ne : rowLen F i ≠ rowLen F i' := by
          intro heq
          have hcases := rowLen_eq_of_pos i i' hpos_i hpos_i' heq
          rcases hcases with h | h | h
          · exact hii h
          · have ht_shift : ∃ k, k < s.length ∧ shiftIdx t s k = t :=
              ⟨0, hlen_pos, by simp [shiftIdx, Psum_zero s]⟩
            exact hsi (by rw [h.1]; exact ht_shift)
          · have ht_shift : ∃ k, k < s.length ∧ shiftIdx t s k = t :=
              ⟨0, hlen_pos, by simp [shiftIdx, Psum_zero s]⟩
            exact hsi' (by rw [h.2]; exact ht_shift)
        exact cA_rowVal_plain hlen_ne hj hj'

/-- Corollary reducing the chain hypothesis to the sum of the usable holes. -/
theorem shiftchain_latin_of_usable_sum {a t : ℕ} (ha : 3 ≤ a) (ht : 1 ≤ t)
    (L : Multiset ℕ)
    (hLpos : ∀ p ∈ L, 1 ≤ p) (hLlt : ∀ p ∈ L, p < a)
    (hLcount : ∀ p ∈ L, L.count p = 1)
    (hsum : t < (usableHoleMs a L t).sum) :
    IsLatin (((Finset.Icc (a+1) (a+t)).val : Multiset ℕ) + ({a, a} : Multiset ℕ) + L) := by
  classical
  have hHnd : (usableHoles a L t).Nodup := usableHoles_nodup a L t
  have hHpos : ∀ x ∈ usableHoles a L t, 0 < x := by
    intro x hx
    have hm := (usableHoles_mem (a := a) (L := L) (t := t)).mp hx
    have h1 := (usableHoleMs_mem.mp hm).1
    omega
  have hHsum : t < (usableHoles a L t).sum := by
    rw [usableHoles_sum_eq]
    exact hsum
  obtain ⟨m, P, sfun, hP0, hstep, hspos, hPle, hPgt, hsmem, hsinj⟩ :=
    exists_shift_chain (usableHoles a L t) t hHnd hHpos hHsum
  let sList : List ℕ := (List.range (m + 1)).map sfun
  have hs_len : sList.length = m + 1 := by
    simp [sList]
  have hs_get : ∀ k (hk : k < m + 1),
      sList[k]'(by rw [hs_len]; exact hk) = sfun k := by
    intro k hk
    have hk' : k < (List.range (m + 1)).length := by simpa using hk
    have h1 : sList[k]'(by rw [hs_len]; exact hk) =
        ((List.range (m + 1)).map sfun)[k]'(by simpa [sList] using hk') := rfl
    rw [h1, List.getElem_map]
    simp [List.getElem_range]
  have hPsum_eq : ∀ k, k ≤ m + 1 → Psum sList k = P k := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [Psum_zero, hP0]
    | succ k ih =>
      intro hk
      have hklt : k < sList.length := by omega
      have hss : sList[k] = sfun k := by
        have := hs_get k (by omega)
        simpa only [hs_len] using this
      calc Psum sList (k + 1) = Psum sList k + sList[k] := Psum_succ hklt
        _ = P k + sfun k := by rw [ih (by omega), hss]
        _ = P (k + 1) := (hstep k (by omega)).symm
  have hs_pos : ∀ x ∈ sList, 1 ≤ x := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨k, hk_range, rfl⟩
    have hk : k < m + 1 := by simpa using List.mem_range.mp hk_range
    have hk' : k ≤ m := by omega
    have hpos := hspos k hk'
    omega
  have hs_lt : ∀ x ∈ sList, x < a := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨k, hk_range, rfl⟩
    have hk : k < m + 1 := by simpa using List.mem_range.mp hk_range
    have hk' : k ≤ m := by omega
    have hmem := hsmem k hk'
    have hm := (usableHoles_mem (a := a) (L := L) (t := t)).mp hmem
    exact (usableHoleMs_mem.mp hm).2.2.2
  have hs_notMem : ∀ x ∈ sList, x ∉ L := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨k, hk_range, rfl⟩
    have hk : k < m + 1 := by simpa using List.mem_range.mp hk_range
    have hk' : k ≤ m := by omega
    have hmem := hsmem k hk'
    have hm := (usableHoles_mem (a := a) (L := L) (t := t)).mp hmem
    exact (usableHoleMs_mem.mp hm).2.2.1
  have hs_nd : sList.Nodup := by
    unfold sList
    refine List.nodup_range.map_on ?_
    intro k hk l hl he
    have hkm : k ≤ m := by
      have := List.mem_range.mp hk
      omega
    have hlm : l ≤ m := by
      have := List.mem_range.mp hl
      omega
    by_contra hkl
    exact hsinj k l hkm hlm hkl he
  have hs_le : ∀ i < sList.length, Psum sList i ≤ t := by
    intro i hi
    have hi' : i ≤ m + 1 := by omega
    have hi'' : i ≤ m := by omega
    rw [hPsum_eq i hi']
    exact hPle i hi''
  have hs_gt : t < Psum sList sList.length := by
    have hle : sList.length ≤ m + 1 := by omega
    rw [hPsum_eq sList.length hle, hs_len]
    exact hPgt
  exact shiftchain_latin ha ht L hLpos hLlt hLcount sList hs_pos hs_lt hs_notMem hs_nd hs_le hs_gt

/-! ## Arithmetic of the usable-hole sum

This section formalizes the usable-hole arithmetic for the exceptional branch of the cascade
`F(a,t,L) = [a+1, a+t] + {a,a} + L`, and proves the exceptional Latin theorem
(`cascade_caseB`).
-/

/-- The multiset of usable holes `{h ∈ [1,t] : h ∉ L, h < a}`. -/
def wWide_usableHoleMs (a : ℕ) (L : Multiset ℕ) (t : ℕ) : Multiset ℕ :=
  ((((Finset.Icc 1 t).val : Multiset ℕ).filter (fun h => h ∉ L)).filter (fun h => h < a))

/-- Sum of usable holes in `[2, a-1]`: the quantity asked for in the brief. -/
def wWide_usableHoleSum (a : ℕ) (L : Multiset ℕ) : ℕ :=
  (((Finset.Icc 2 (a - 1)).val : Multiset ℕ).filter (fun x => x ∉ L)).sum

/-! ### The cascade sorted-parts list -/

def wWide_chainL : ℕ → ℕ → List ℕ
  | _, 0 => []
  | a, t + 1 => (a + t + 1) :: wWide_chainL a t

@[simp] theorem wWide_chainL_zero (a : ℕ) : wWide_chainL a 0 = [] := rfl
@[simp] theorem wWide_chainL_succ (a t : ℕ) :
    wWide_chainL a (t + 1) = (a + t + 1) :: wWide_chainL a t := rfl

theorem wWide_chainL_length (a t : ℕ) : (wWide_chainL a t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [wWide_chainL_succ, List.length_cons, ih]

theorem wWide_chainL_getD {a : ℕ} : ∀ {t i : ℕ}, i < t → (wWide_chainL a t).getD i 0 = a + t - i := by
  intro t
  induction t with
  | zero => intro i hi; omega
  | succ t ih =>
    intro i hi
    rcases i with _ | i
    · simp [wWide_chainL_succ]
      omega
    · have hi' : i < t := by omega
      simp only [wWide_chainL_succ, List.getD_cons_succ, ih hi']
      omega

theorem wWide_chainL_mem {a t x : ℕ} : x ∈ wWide_chainL a t ↔ a + 1 ≤ x ∧ x ≤ a + t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [wWide_chainL_succ, List.mem_cons, ih]
    omega

/-! ### The two-element multiset `{a,a}` -/

theorem wWide_pair_eq (a : ℕ) : ({a, a} : Multiset ℕ) = a ::ₘ a ::ₘ 0 := by
  simp [Multiset.insert_eq_cons]

theorem wWide_mem_pair {a x : ℕ} (h : x ∈ ({a, a} : Multiset ℕ)) : x = a := by
  rw [wWide_pair_eq] at h
  rcases Multiset.mem_cons.mp h with h | h
  · exact h
  · rcases Multiset.mem_cons.mp h with h | h
    · exact h
    · exact absurd h (Multiset.notMem_zero x)

/-! ### The sorted list of row lengths of `F`

`sortedParts F` is the concatenation of three weakly decreasing blocks:
the chain `a+t, …, a+1`, then the pair `a, a`, then `sort L`. -/

theorem wWide_mem_cascade_le {a t x : ℕ} {L : Multiset ℕ} (hLlt : ∀ p ∈ L, p < a)
    (hx : x ∈ (((Finset.Icc (a + 1) (a + t)).val : Multiset ℕ) + ({a, a} : Multiset ℕ) + L)) :
    x ≤ a + t := by
  rcases Multiset.mem_add.mp hx with hx | hx
  · rcases Multiset.mem_add.mp hx with hx | hx
    · exact (Finset.mem_Icc.mp hx).2.trans (by omega)
    · have hx' := wWide_mem_pair hx
      omega
  · have := hLlt x hx
    omega

theorem wWide_notMem_cascade {a t : ℕ} {L : Multiset ℕ} {x : ℕ}
    (h1 : x ≠ a) (h2 : ¬ (a + 1 ≤ x ∧ x ≤ a + t)) (h3 : x ∉ L) :
    x ∉ (((Finset.Icc (a + 1) (a + t)).val : Multiset ℕ) + ({a, a} : Multiset ℕ) + L) := by
  intro hx
  rcases Multiset.mem_add.mp hx with hx | hx
  · rcases Multiset.mem_add.mp hx with hx | hx
    · exact h2 (Finset.mem_Icc.mp hx)
    · exact h1 (wWide_mem_pair hx)
  · exact h3 hx

theorem wWide_sortedParts_cascade {a t : ℕ} {L : Multiset ℕ} (hLlt : ∀ p ∈ L, p < a) :
    sortedParts ((((Finset.Icc (a + 1) (a + t)).val : Multiset ℕ) + ({a, a} : Multiset ℕ) + L))
      = wWide_chainL a t ++ ([a, a] ++ L.sort (· ≥ ·)) := by
  induction t with
  | zero =>
    have hI : (Finset.Icc (a + 1) (a + 0) : Finset ℕ) = ∅ := by
      ext x
      simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
      omega
    rw [hI, wWide_chainL_zero, wWide_pair_eq]
    have hempty : (((∅ : Finset ℕ).val) : Multiset ℕ) = 0 := rfl
    rw [hempty]
    simp only [Multiset.zero_add, List.nil_append]
    rw [sortedParts]
    rw [Multiset.cons_add, Multiset.cons_add, Multiset.zero_add]
    have hs1 : Multiset.sort (a ::ₘ (a ::ₘ L)) (· ≥ ·)
        = a :: Multiset.sort (a ::ₘ L) (· ≥ ·) :=
      Multiset.sort_cons (a := a) (s := a ::ₘ L) (r := (· ≥ ·)) (by
        intro b hb
        rcases Multiset.mem_cons.mp hb with hb | hb
        · omega
        · have := hLlt b hb; omega)
    have hs2 : Multiset.sort (a ::ₘ L) (· ≥ ·) = a :: L.sort (· ≥ ·) :=
      Multiset.sort_cons (a := a) (s := L) (r := (· ≥ ·)) (by
        intro b hb; have := hLlt b hb; omega)
    rw [hs1, hs2]
    simp
  | succ t ih =>
    have hI : (Finset.Icc (a + 1) (a + (t + 1))) =
        insert (a + t + 1) (Finset.Icc (a + 1) (a + t)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hIns : ((insert (a + t + 1) (Finset.Icc (a + 1) (a + t))).val : Multiset ℕ)
        = (a + t + 1) ::ₘ (((Finset.Icc (a + 1) (a + t)).val : Multiset ℕ)) :=
      Finset.insert_val_of_notMem (s := Finset.Icc (a + 1) (a + t)) (a := a + t + 1)
        (by simp only [Finset.mem_Icc]; omega)
    rw [hI, hIns, wWide_chainL_succ]
    have e1 : ((a + t + 1) ::ₘ ((Finset.Icc (a + 1) (a + t)).val : Multiset ℕ)) +
          ({a, a} : Multiset ℕ)
        = (a + t + 1) ::ₘ (((Finset.Icc (a + 1) (a + t)).val : Multiset ℕ) + ({a, a} : Multiset ℕ)) :=
      Multiset.cons_add _ _ _
    have e2 : ((a + t + 1) ::ₘ (((Finset.Icc (a + 1) (a + t)).val : Multiset ℕ) +
          ({a, a} : Multiset ℕ))) + L
        = (a + t + 1) ::ₘ (((Finset.Icc (a + 1) (a + t)).val : Multiset ℕ) +
          ({a, a} : Multiset ℕ) + L) :=
      Multiset.cons_add _ _ _
    rw [e1, e2]
    rw [sortedParts]
    have hs1 : Multiset.sort ((a + t + 1) ::ₘ (((Finset.Icc (a + 1) (a + t)).val : Multiset ℕ) +
        ({a, a} : Multiset ℕ) + L)) (· ≥ ·)
        = (a + t + 1) :: Multiset.sort ((((Finset.Icc (a + 1) (a + t)).val : Multiset ℕ) +
          ({a, a} : Multiset ℕ) + L)) (· ≥ ·) :=
      Multiset.sort_cons (a := a + t + 1) (s := ((Finset.Icc (a + 1) (a + t)).val : Multiset ℕ) +
        ({a, a} : Multiset ℕ) + L) (r := (· ≥ ·)) (by
          intro b hb
          have h1 := wWide_mem_cascade_le (a := a) (t := t) hLlt hb
          omega)
    rw [hs1]
    simp only [sortedParts] at ih
    rw [ih]
    simp


theorem wWide_Icc_one_sum_succ (t : ℕ) :
    ((Finset.Icc 1 (t + 1)).val : Multiset ℕ).sum
      = ((Finset.Icc 1 t).val : Multiset ℕ).sum + (t + 1) := by
  rw [Finset.sum_val, Finset.sum_val]
  simp only [id_eq]
  rw [Finset.sum_Icc_succ_top (by omega) (fun k => k)]

/-- The chain sum is `t*a` plus the sum of `[1,t]`. -/
theorem wWide_chainL_sum (a t : ℕ) :
    (wWide_chainL a t).sum = t * a + ((Finset.Icc 1 t).val : Multiset ℕ).sum := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [wWide_chainL_succ, List.sum_cons, ih, wWide_Icc_one_sum_succ]
    ring


/-! ### Conjugate-prefix helpers -/

theorem wWide_sum_range_ite_lt (a t : ℕ) :
    ((List.range t).map fun j => if j < a then 1 else 0).sum = min a t := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [List.sum_range_succ, ih]
    split_ifs with hk <;> omega

/-- Summing the prefix counts of `m` over `j < t` counts, for every part `p`, the number `min p t`
of `j < t` with `j < p`. -/
theorem wWide_sum_range_countP (m : Multiset ℕ) (t : ℕ) :
    ((List.range t).map fun j => m.countP fun p => j < p).sum =
      (m.map fun p => min p t).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hterm : ∀ j, (a ::ₘ s).countP (fun p => j < p) =
        s.countP (fun p => j < p) + if j < a then 1 else 0 := by
      intro j
      simp only [Multiset.countP_cons]
    calc ((List.range t).map fun j => (a ::ₘ s).countP fun p => j < p).sum
        = ((List.range t).map fun j =>
            s.countP (fun p => j < p) + (if j < a then 1 else 0)).sum := by
          simp only [hterm]
      _ = ((List.range t).map fun j => s.countP fun p => j < p).sum
            + ((List.range t).map fun j => if j < a then 1 else 0).sum := by
          rw [List.sum_map_add]
      _ = (s.map fun p => min p t).sum + min a t := by rw [ih, wWide_sum_range_ite_lt]
      _ = ((a ::ₘ s).map fun p => min p t).sum := by
          rw [Multiset.map_cons, Multiset.sum_cons, add_comm]

/-- Terms that vanish from `N` on do not contribute past `N`. -/
theorem wWide_sum_range_min_eq (f : ℕ → ℕ) (N : ℕ) (h : ∀ j, N ≤ j → f j = 0) (t : ℕ) :
    ((List.range t).map f).sum = ((List.range (min t N)).map f).sum := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [List.sum_range_succ, ih]
    rcases lt_or_ge k N with hk | hk
    · rw [Nat.min_eq_left (le_of_lt hk), Nat.min_eq_left (by omega), List.sum_range_succ]
    · rw [Nat.min_eq_right hk, Nat.min_eq_right (by omega), h k hk, add_zero]

/-- All conjugate entries past the maximum part vanish. -/
theorem wWide_countP_lt_eq_zero {m : Multiset ℕ} {j : ℕ} (h : m.sup ≤ j) :
    m.countP (fun p => j < p) = 0 := by
  rw [Multiset.countP_eq_zero]
  intro p hp
  have := Multiset.le_sup hp
  omega

/-- The first `t` parts of the conjugate of `m` sum to the sum of `min p t` over the parts of `m`. -/
theorem wWide_conjugate_take_sum (m : Multiset ℕ) (t : ℕ) :
    ((conjugate m).take t).sum = (m.map fun p => min p t).sum := by
  have hmap : (conjugate m).take t
      = (List.range (min t m.sup)).map fun j => m.countP (fun p => j < p) := by
    simp only [conjugate, ← List.map_take, List.take_range]
  rw [hmap, ← wWide_sum_range_min_eq (fun j => m.countP (fun p => j < p)) m.sup
    (fun j hj => wWide_countP_lt_eq_zero hj) t]
  exact wWide_sum_range_countP m t

/-! ### Basic counts and the complement identity for `L` -/

/-- Counts of a `Finset`'s value multiset (which is `Nodup`). -/
theorem wWide_finset_val_count (s : Finset ℕ) (x : ℕ) :
    (s.val : Multiset ℕ).count x = if x ∈ s then 1 else 0 := by
  by_cases h : x ∈ s
  · rw [if_pos h]
    exact Multiset.count_eq_one_of_mem s.nodup (by simpa using h)
  · rw [if_neg h]
    exact Multiset.count_eq_zero_of_notMem (by simpa using h)

/-- For a simple multiset, the count function is the indicator of membership. -/
theorem wWide_count_eq_indicator {L : Multiset ℕ} (hLcount : ∀ p ∈ L, L.count p = 1) (x : ℕ) :
    L.count x = if x ∈ L then 1 else 0 := by
  by_cases hx : x ∈ L
  · rw [hLcount x hx, if_pos hx]
  · rw [Multiset.count_eq_zero_of_notMem hx, if_neg hx]

/-- For `L` a simple subset of `[1,a-1]` containing `1`, `L` together with the
usable holes `[2,a-1] \ L` is exactly `[1,a-1]`. -/
theorem wWide_L_add_holes {a : ℕ} (ha : 3 ≤ a) {L : Multiset ℕ}
    (hLpos : ∀ p ∈ L, 1 ≤ p) (hLlt : ∀ p ∈ L, p < a)
    (hLcount : ∀ p ∈ L, L.count p = 1) (honeL : 1 ∈ L) :
    L + (((Finset.Icc 2 (a - 1)).val : Multiset ℕ).filter (fun x => x ∉ L))
      = ((Finset.Icc 1 (a - 1)).val : Multiset ℕ) := by
  apply Multiset.ext.mpr
  intro x
  rw [Multiset.count_add, Multiset.count_filter, wWide_count_eq_indicator hLcount x,
    wWide_finset_val_count (Finset.Icc 2 (a - 1)) x,
    wWide_finset_val_count (Finset.Icc 1 (a - 1)) x]
  simp only [Finset.mem_Icc]
  by_cases hxL : x ∈ L
  · have h1 : 1 ≤ x := hLpos x hxL
    have h2 : x ≤ a - 1 := by have := hLlt x hxL; omega
    simp [hxL, h1, h2]
  · by_cases h1 : 1 ≤ x
    · by_cases h2 : x ≤ a - 1
      · have hxne : x ≠ 1 := by
          intro h; apply hxL; rw [h]; exact honeL
        have h2' : 2 ≤ x := by omega
        simp [hxL, h1, h2, h2']
      · simp [hxL, h1, h2]
    · have h0 : x = 0 := by omega
      subst x
      simp [hxL]

/-- When `t ≥ a`, the usable holes of `[1,t]` below `a` are exactly the holes of
`[2,a-1]`. -/
theorem wWide_usableHoleMs_eq {a t : ℕ} (ha : 3 ≤ a) (hta : a ≤ t) {L : Multiset ℕ}
    (honeL : 1 ∈ L) :
    wWide_usableHoleMs a L t
      = (((Finset.Icc 2 (a - 1)).val : Multiset ℕ).filter (fun x => x ∉ L)) := by
  apply Multiset.ext.mpr
  intro x
  simp only [wWide_usableHoleMs]
  rw [Multiset.count_filter, Multiset.count_filter, Multiset.count_filter,
    wWide_finset_val_count (Finset.Icc 1 t) x,
    wWide_finset_val_count (Finset.Icc 2 (a - 1)) x]
  simp only [Finset.mem_Icc]
  by_cases hxL : x ∈ L
  · simp [hxL]
  · by_cases h1 : 1 ≤ x
    · by_cases h2 : x ≤ t
      · by_cases h3 : x < a
        · have hxne : x ≠ 1 := by
            intro h; apply hxL; rw [h]; exact honeL
          have h2' : 2 ≤ x := by omega
          have h3' : x ≤ a - 1 := by omega
          simp [hxL, h1, h2, h3, h2', h3']
        · have h3' : ¬ x ≤ a - 1 := by omega
          simp [hxL, h3, h3']
      · have h3' : ¬ x ≤ a - 1 := by omega
        simp [hxL, h1, h2, h3']
    · have h0 : x = 0 := by omega
      subst x
      simp [hxL]

theorem wWide_usableHoleMs_sum_eq {a t : ℕ} (ha : 3 ≤ a) (hta : a ≤ t) {L : Multiset ℕ}
    (honeL : 1 ∈ L) :
    (wWide_usableHoleMs a L t).sum = wWide_usableHoleSum a L := by
  rw [wWide_usableHoleMs_eq ha hta honeL]
  rfl

/-! ### Closed sums and capped sums -/

/-- Twice the sum of `[1,n]` is `n(n+1)`. -/
theorem wWide_Icc_one_sum_two (n : ℕ) :
    2 * (((Finset.Icc 1 n).val : Multiset ℕ).sum) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [wWide_Icc_one_sum_succ, Nat.mul_add, ih]
    ring

/-- The first `t+1` sorted parts of the cascade are the chain followed by one `a`. -/
theorem wWide_sorted_take_sum {a t : ℕ} {L : Multiset ℕ} (hLlt : ∀ p ∈ L, p < a) :
    ((sortedParts ((((Finset.Icc (a + 1) (a + t)).val : Multiset ℕ) +
      ({a, a} : Multiset ℕ) + L))).take (t + 1)).sum
      = (wWide_chainL a t).sum + a := by
  rw [wWide_sortedParts_cascade hLlt]
  rw [List.take_append, wWide_chainL_length]
  rw [List.take_of_length_le (by rw [wWide_chainL_length]; omega)]
  have hsub : t + 1 - t = 1 := by omega
  rw [hsub]
  simp

/-- Auxiliary capped-sum identity: over `[1,S+k]`, capping at `S+1` adds `k` copies of `S+1`. -/
theorem wWide_Icc_cap_sum_eq_aux (S k : ℕ) :
    ((((Finset.Icc 1 (S + k)).val : Multiset ℕ)).map (fun p => min p (S + 1))).sum
      = (((Finset.Icc 1 S).val : Multiset ℕ)).sum + k * (S + 1) := by
  induction k with
  | zero =>
    simp only [add_zero]
    have hmap : (((Finset.Icc 1 S).val : Multiset ℕ)).map (fun p => min p (S + 1))
        = (((Finset.Icc 1 S).val : Multiset ℕ)).map id := by
      apply Multiset.map_congr rfl
      intro x hx
      rw [Finset.mem_val, Finset.mem_Icc] at hx
      show min x (S + 1) = id x
      rw [Nat.min_eq_left (by omega : x ≤ S + 1)]
      rfl
    rw [hmap, Multiset.map_id, zero_mul, add_zero]
  | succ k ih =>
    have hI : Finset.Icc 1 (S + (k + 1)) = insert (S + k + 1) (Finset.Icc 1 (S + k)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hIns : ((Finset.Icc 1 (S + (k + 1))).val : Multiset ℕ)
        = (S + k + 1) ::ₘ ((Finset.Icc 1 (S + k)).val : Multiset ℕ) := by
      rw [hI]
      exact Finset.insert_val_of_notMem (s := Finset.Icc 1 (S + k)) (a := S + k + 1)
        (by simp only [Finset.mem_Icc]; omega)
    rw [hIns, Multiset.map_cons, Multiset.sum_cons, ih]
    have hmin : min (S + k + 1) (S + 1) = S + 1 := by
      rw [Nat.min_eq_right]
      omega
    rw [hmin]
    ring

/-- Capping `[1,a-1]` at `S+1` (with `S < a`) gives `sum [1,S]` plus `(a-S-1)` copies of `S+1`. -/
theorem wWide_Icc_cap_sum_eq {a S : ℕ} (hS : S < a) :
    ((((Finset.Icc 1 (a - 1)).val : Multiset ℕ)).map (fun p => min p (S + 1))).sum
      = (((Finset.Icc 1 S).val : Multiset ℕ)).sum + (a - S - 1) * (S + 1) := by
  have hk : a - 1 = S + (a - S - 1) := by omega
  rw [hk]
  exact wWide_Icc_cap_sum_eq_aux S (a - S - 1)

/-- The capped sum of the chain `{a+1,…,a+S}` at `S+1` is `S*(S+1)` when `S < a`. -/
theorem wWide_Icc_chain_min_sum {a S : ℕ} (hS : S < a) :
    ((((Finset.Icc (a + 1) (a + S)).val : Multiset ℕ)).map
      (fun p => min p (S + 1))).sum = S * (S + 1) := by
  rw [Finset.sum_map_val]
  have hf : ∀ x ∈ Finset.Icc (a + 1) (a + S), min x (S + 1) = S + 1 := by
    intro x hx
    rw [Finset.mem_Icc] at hx
    omega
  rw [Finset.sum_const_nat hf, Nat.card_Icc]
  have : (a + S) + 1 - (a + 1) = S := by omega
  rw [this]

/-- The capped sum of the doubled part `{a,a}` at `S+1` is `2*(S+1)` when `S < a`. -/
theorem wWide_pair_min_sum {a S : ℕ} (hS : S < a) :
    ((({a, a} : Multiset ℕ).map (fun p => min p (S + 1))).sum = 2 * (S + 1)) := by
  have hmin : min a (S + 1) = S + 1 := by omega
  rw [wWide_pair_eq]
  simp [hmin]
  ring

/-- Splitting `[1,a-1]` into `L` and the usable holes bounds the capped sum of `L` below. -/
theorem wWide_L_cap_lower {a : ℕ} (ha : 3 ≤ a) {L : Multiset ℕ}
    (hLpos : ∀ p ∈ L, 1 ≤ p) (hLlt : ∀ p ∈ L, p < a)
    (hLcount : ∀ p ∈ L, L.count p = 1) (honeL : 1 ∈ L) :
    ((((Finset.Icc 1 (a - 1)).val : Multiset ℕ)).map
        (fun p => min p (wWide_usableHoleSum a L + 1))).sum
      ≤ (L.map (fun p => min p (wWide_usableHoleSum a L + 1))).sum
        + wWide_usableHoleSum a L := by
  classical
  set S : ℕ := wWide_usableHoleSum a L with hSdef
  set H : Multiset ℕ :=
    (((Finset.Icc 2 (a - 1)).val : Multiset ℕ).filter (fun x => x ∉ L)) with hHdef
  have hLH : L + H = ((Finset.Icc 1 (a - 1)).val : Multiset ℕ) :=
    wWide_L_add_holes ha hLpos hLlt hLcount honeL
  have hmap := congrArg
    (fun m : Multiset ℕ => (m.map (fun p => min p (S + 1))).sum) hLH
  rw [Multiset.map_add, Multiset.sum_add] at hmap
  have hHcap : (H.map (fun p => min p (S + 1))).sum ≤ S := by
    have hle : (H.map (fun p => min p (S + 1))).sum ≤ H.sum := by
      induction H using Multiset.induction_on with
      | empty => simp
      | cons x s ih =>
        rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons]
        exact Nat.add_le_add (Nat.min_le_left _ _) ih
    have hHsum : H.sum = S := by
      rw [hHdef, hSdef]
      rfl
    omega
  omega

/-- The core strict arithmetic inequality behind the hole-sum bound. -/
theorem wWide_core_arith {a S : ℕ} (ha : 3 ≤ a) (hS : S < a) :
    S * a + (((Finset.Icc 1 S).val : Multiset ℕ).sum) + a + S
      < S * (S + 1) + 2 * (S + 1)
        + ((((Finset.Icc 1 S).val : Multiset ℕ)).sum + (a - S - 1) * (S + 1)) := by
  have _ : 3 ≤ a := ha
  set d : ℕ := a - S - 1 with hd
  have hdecomp : a = d + S + 1 := by omega
  nlinarith [hdecomp]

/-- **Usable-hole arithmetic.**  If `t ≥ a`, `a ≥ 3`, `L` is a simple subset of
`[1,a-1]` containing `1`, and the cascade `F(a,t,L)` is wide, then the sum of
usable holes is at least `a`. -/
theorem wWide_wide_imp_le_usableHoleSum {a t : ℕ} (ha : 3 ≤ a) (hta : a ≤ t)
    {L : Multiset ℕ}
    (hLpos : ∀ p ∈ L, 1 ≤ p) (hLlt : ∀ p ∈ L, p < a)
    (hLcount : ∀ p ∈ L, L.count p = 1) (honeL : 1 ∈ L)
    (hwide : IsWide ((((Finset.Icc (a + 1) (a + t)).val : Multiset ℕ) +
      ({a, a} : Multiset ℕ) + L))) :
    a ≤ wWide_usableHoleSum a L := by
  classical
  by_contra hcon
  have hSlt : wWide_usableHoleSum a L < a := by omega
  set S : ℕ := wWide_usableHoleSum a L with hSdef
  set F : Multiset ℕ := ((((Finset.Icc (a + 1) (a + t)).val : Multiset ℕ) +
      ({a, a} : Multiset ℕ) + L)) with hF
  set μ : Multiset ℕ := ((((Finset.Icc (a + 1) (a + S)).val : Multiset ℕ) +
      ({a, a} : Multiset ℕ) + L)) with hμ
  have hIccle : ((Finset.Icc (a + 1) (a + S)).val : Multiset ℕ) ≤
      ((Finset.Icc (a + 1) (a + t)).val : Multiset ℕ) := by
    rw [Finset.val_le_iff]
    intro x hx
    simp only [Finset.mem_Icc] at hx ⊢
    omega
  have hμle : μ ≤ F := by
    rw [hμ, hF]
    exact add_le_add (add_le_add hIccle le_rfl) le_rfl
  have hdom : Dominates (sortedParts μ) (conjugate μ) := hwide μ hμle
  have hconj : ((conjugate μ).take (S + 1)).sum =
      S * (S + 1) + 2 * (S + 1) + (L.map (fun p => min p (S + 1))).sum := by
    rw [wWide_conjugate_take_sum]
    rw [hμ]
    simp only [Multiset.map_add, Multiset.sum_add]
    rw [wWide_Icc_chain_min_sum hSlt, wWide_pair_min_sum hSlt]
  have hsorted : ((sortedParts μ).take (S + 1)).sum =
      (wWide_chainL a S).sum + a := by
    simpa [hμ] using wWide_sorted_take_sum (a := a) (t := S) (L := L) hLlt
  have hchain : (wWide_chainL a S).sum =
      S * a + ((Finset.Icc 1 S).val : Multiset ℕ).sum := wWide_chainL_sum a S
  have hcap : ((((Finset.Icc 1 (a - 1)).val : Multiset ℕ)).map
        (fun p => min p (S + 1))).sum
      ≤ (L.map (fun p => min p (S + 1))).sum + S := by
    simpa [hSdef] using wWide_L_cap_lower (a := a) ha (L := L) hLpos hLlt hLcount honeL
  have hTcap := wWide_Icc_cap_sum_eq (a := a) (S := S) hSlt
  have hcore := wWide_core_arith (a := a) (S := S) ha hSlt
  have hRHSlt : ((sortedParts μ).take (S + 1)).sum <
      ((conjugate μ).take (S + 1)).sum := by
    rw [hsorted, hchain, hconj]
    nlinarith [hcore, hcap, hTcap]
  have hle := hdom (S + 1)
  omega

/-! ## Copied list/multiset preliminaries -/

private lemma wX_getD_antitone {m : List ℕ} (hm : m.Pairwise (· ≥ ·)) :
    ∀ {i j : ℕ}, i ≤ j → m.getD j 0 ≤ m.getD i 0 := by
  intro i j hij
  rcases lt_or_eq_of_le hij with hij' | rfl
  · rcases lt_or_ge j m.length with hj | hj
    · have hi : i < m.length := lt_trans hij' hj
      have hrel := hm.rel_get_of_lt (a := ⟨i, hi⟩) (b := ⟨j, hj⟩) hij'
      have h1 : m.getD i 0 = m.get ⟨i, hi⟩ := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]
        rfl
      have h2 : m.getD j 0 = m.get ⟨j, hj⟩ := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]
        rfl
      rw [h1, h2]
      exact hrel
    · rw [List.getD_eq_default m 0 hj]
      exact Nat.zero_le _
  · exact le_rfl

private lemma wX_sortedParts_add {μ : Multiset ℕ} {L : ℕ} (hle : ∀ p ∈ μ, p ≤ L) :
    sortedParts (μ + {L}) = L :: sortedParts μ := by
  have h : μ + {L} = L ::ₘ μ := by
    rw [Multiset.add_comm]
    exact Multiset.singleton_add L μ
  show (μ + {L}).sort (· ≥ ·) = L :: μ.sort (· ≥ ·)
  rw [h]
  exact Multiset.sort_cons L μ (· ≥ ·) (fun b hb => hle b hb)

/-! ## The sorted cascade shape -/

private def wXcA_chainL : ℕ → ℕ → List ℕ
  | _, 0 => []
  | a, t + 1 => (a + t + 1) :: wXcA_chainL a t

@[simp] private theorem wXcA_chainL_zero (a : ℕ) : wXcA_chainL a 0 = [] := rfl

@[simp] private theorem wXcA_chainL_succ (a t : ℕ) :
    wXcA_chainL a (t + 1) = (a + t + 1) :: wXcA_chainL a t := rfl

private theorem wXcA_chainL_length (a t : ℕ) : (wXcA_chainL a t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [wXcA_chainL_succ, List.length_cons, ih]

private theorem wXcA_chainL_getD {a : ℕ} :
    ∀ {t i : ℕ}, i < t → (wXcA_chainL a t).getD i 0 = a + t - i := by
  intro t
  induction t with
  | zero => intro i hi; omega
  | succ t ih =>
    intro i hi
    rcases i with _ | i
    · simp [wXcA_chainL_succ]
      omega
    · have hi' : i < t := by omega
      simp only [wXcA_chainL_succ, List.getD_cons_succ, ih hi']
      omega

private theorem wXcA_pair_eq (a : ℕ) : ({a, a} : Multiset ℕ) = a ::ₘ a ::ₘ 0 := by
  simp [Multiset.insert_eq_cons]

private theorem wXcA_mem_pair {a x : ℕ} (h : x ∈ ({a, a} : Multiset ℕ)) : x = a := by
  rw [wXcA_pair_eq] at h
  rcases Multiset.mem_cons.mp h with h | h
  · exact h
  · rcases Multiset.mem_cons.mp h with h | h
    · exact h
    · exact absurd h (Multiset.notMem_zero x)

private theorem wXcA_mem_cascade_le {a t x : ℕ} {L : Multiset ℕ} (hLlt : ∀ p ∈ L, p < a)
    (hx : x ∈ (((Finset.Icc (a + 1) (a + t)).val : Multiset ℕ) +
      ({a, a} : Multiset ℕ) + L)) :
    x ≤ a + t := by
  rcases Multiset.mem_add.mp hx with hx | hx
  · rcases Multiset.mem_add.mp hx with hx | hx
    · exact (Finset.mem_Icc.mp hx).2.trans (by omega)
    · have hx' := wXcA_mem_pair hx
      omega
  · have := hLlt x hx
    omega

private theorem wXcA_sortedParts_cascade {a t : ℕ} {L : Multiset ℕ}
    (hLlt : ∀ p ∈ L, p < a) :
    sortedParts ((((Finset.Icc (a + 1) (a + t)).val : Multiset ℕ) +
      ({a, a} : Multiset ℕ) + L))
      = wXcA_chainL a t ++ ([a, a] ++ L.sort (· ≥ ·)) := by
  induction t with
  | zero =>
    have hI : (Finset.Icc (a + 1) (a + 0) : Finset ℕ) = ∅ := by
      ext x
      simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
      omega
    rw [hI, wXcA_chainL_zero, wXcA_pair_eq]
    have hempty : (((∅ : Finset ℕ).val) : Multiset ℕ) = 0 := rfl
    rw [hempty]
    simp only [Multiset.zero_add, List.nil_append]
    rw [sortedParts]
    rw [Multiset.cons_add, Multiset.cons_add, Multiset.zero_add]
    have hs1 : Multiset.sort (a ::ₘ (a ::ₘ L)) (· ≥ ·)
        = a :: Multiset.sort (a ::ₘ L) (· ≥ ·) :=
      Multiset.sort_cons (a := a) (s := a ::ₘ L) (r := (· ≥ ·)) (by
        intro b hb
        rcases Multiset.mem_cons.mp hb with hb | hb
        · omega
        · have := hLlt b hb; omega)
    have hs2 : Multiset.sort (a ::ₘ L) (· ≥ ·) = a :: L.sort (· ≥ ·) :=
      Multiset.sort_cons (a := a) (s := L) (r := (· ≥ ·)) (by
        intro b hb; have := hLlt b hb; omega)
    rw [hs1, hs2]
    simp
  | succ t ih =>
    have hI : (Finset.Icc (a + 1) (a + (t + 1))) =
        insert (a + t + 1) (Finset.Icc (a + 1) (a + t)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hIns : ((insert (a + t + 1) (Finset.Icc (a + 1) (a + t))).val : Multiset ℕ)
        = (a + t + 1) ::ₘ (((Finset.Icc (a + 1) (a + t)).val : Multiset ℕ)) :=
      Finset.insert_val_of_notMem (s := Finset.Icc (a + 1) (a + t)) (a := a + t + 1)
        (by simp only [Finset.mem_Icc]; omega)
    rw [hI, hIns, wXcA_chainL_succ]
    have e1 : ((a + t + 1) ::ₘ ((Finset.Icc (a + 1) (a + t)).val : Multiset ℕ)) +
          ({a, a} : Multiset ℕ)
        = (a + t + 1) ::ₘ (((Finset.Icc (a + 1) (a + t)).val : Multiset ℕ) +
            ({a, a} : Multiset ℕ)) :=
      Multiset.cons_add _ _ _
    have e2 : ((a + t + 1) ::ₘ (((Finset.Icc (a + 1) (a + t)).val : Multiset ℕ) +
          ({a, a} : Multiset ℕ))) + L
        = (a + t + 1) ::ₘ (((Finset.Icc (a + 1) (a + t)).val : Multiset ℕ) +
            ({a, a} : Multiset ℕ) + L) :=
      Multiset.cons_add _ _ _
    rw [e1, e2]
    rw [sortedParts]
    have hs1 : Multiset.sort ((a + t + 1) ::ₘ (((Finset.Icc (a + 1) (a + t)).val : Multiset ℕ) +
        ({a, a} : Multiset ℕ) + L)) (· ≥ ·)
        = (a + t + 1) :: Multiset.sort ((((Finset.Icc (a + 1) (a + t)).val : Multiset ℕ) +
          ({a, a} : Multiset ℕ) + L)) (· ≥ ·) :=
      Multiset.sort_cons (a := a + t + 1)
        (s := ((Finset.Icc (a + 1) (a + t)).val : Multiset ℕ) +
          ({a, a} : Multiset ℕ) + L) (r := (· ≥ ·)) (by
          intro b hb
          have h1 := wXcA_mem_cascade_le (a := a) (t := t) hLlt hb
          omega)
    rw [hs1]
    simp only [sortedParts] at ih
    rw [ih]
    simp

/-- The first `t+1` sorted row lengths of the cascade are `N-i`. -/
private theorem cascade_getD_eq {a t : ℕ} {L : Multiset ℕ}
    (hLlt : ∀ p ∈ L, p < a) {i : ℕ} (hi : i ≤ t) :
    (sortedParts ((((Finset.Icc (a + 1) (a + t)).val : Multiset ℕ) +
      ({a, a} : Multiset ℕ) + L))).getD i 0 = a + t - i := by
  rw [wXcA_sortedParts_cascade hLlt]
  rcases lt_or_eq_of_le hi with hlt | heq
  · rw [List.getD_append (l := wXcA_chainL a t)
      (l' := [a, a] ++ L.sort (· ≥ ·)) (d := 0) (n := i)
      (by rw [wXcA_chainL_length]; exact hlt)]
    exact wXcA_chainL_getD hlt
  · rw [heq]
    rw [List.getD_append_right (l := wXcA_chainL a t)
      (l' := [a, a] ++ L.sort (· ≥ ·)) (d := 0) (n := t)
      (by rw [wXcA_chainL_length])]
    rw [show t - (wXcA_chainL a t).length = 0 by rw [wXcA_chainL_length]; omega]
    simp

/-! ## The extension theorem -/

/-- **Cascade extension lemma.**  For `t ≥ a - 1` and `L` with all parts `< a`,
every Latin tableau of `F(a,t,L)` extends to a Latin tableau of `F(a,t+1,L)`
keeping all old rows. -/
theorem cascade_extend_latin {a t : ℕ} (ha : 3 ≤ a) (ht : a - 1 ≤ t)
    (L : Multiset ℕ) (hLlt : ∀ p ∈ L, p < a)
    (h : IsLatin ((((Finset.Icc (a + 1) (a + t)).val : Multiset ℕ) +
      ({a, a} : Multiset ℕ) + L))) :
    IsLatin ((((Finset.Icc (a + 1) (a + t + 1)).val : Multiset ℕ) +
      ({a, a} : Multiset ℕ) + L)) := by
  classical
  set μ : Multiset ℕ :=
    (((Finset.Icc (a + 1) (a + t)).val : Multiset ℕ) + ({a, a} : Multiset ℕ) + L)
    with hμdef
  set L0 : ℕ := a + t + 1 with hL0def
  have hI : (Finset.Icc (a + 1) (a + t + 1)) =
      insert (a + t + 1) (Finset.Icc (a + 1) (a + t)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hIns : ((Finset.Icc (a + 1) (a + t + 1)).val : Multiset ℕ)
      = (a + t + 1) ::ₘ (((Finset.Icc (a + 1) (a + t)).val : Multiset ℕ)) := by
    rw [hI]
    exact Finset.insert_val_of_notMem (s := Finset.Icc (a + 1) (a + t))
      (a := a + t + 1) (by simp only [Finset.mem_Icc]; omega)
  have hFsucc : ((((Finset.Icc (a + 1) (a + t + 1)).val : Multiset ℕ) +
      ({a, a} : Multiset ℕ) + L)) = μ + {L0} := by
    rw [hIns, hL0def]
    have e1 : (((a + t + 1) ::ₘ (((Finset.Icc (a + 1) (a + t)).val : Multiset ℕ))) +
          ({a, a} : Multiset ℕ))
        = (a + t + 1) ::ₘ ((((Finset.Icc (a + 1) (a + t)).val : Multiset ℕ)) +
            ({a, a} : Multiset ℕ)) :=
      Multiset.cons_add _ _ _
    have e2 : (((a + t + 1) ::ₘ ((((Finset.Icc (a + 1) (a + t)).val : Multiset ℕ)) +
          ({a, a} : Multiset ℕ))) + L)
        = (a + t + 1) ::ₘ (((((Finset.Icc (a + 1) (a + t)).val : Multiset ℕ)) +
            ({a, a} : Multiset ℕ)) + L) :=
      Multiset.cons_add _ _ _
    rw [e1, e2]
    rw [← hμdef]
    rw [Multiset.add_comm, Multiset.singleton_add]
  rw [hFsucc]
  obtain ⟨T, hTrow, hTcol⟩ := h
  set m : List ℕ := sortedParts μ with hmdef
  have hpw : m.Pairwise (· ≥ ·) := by
    rw [hmdef]
    exact Multiset.pairwise_sort μ (· ≥ ·)
  have hpanti : ∀ {i j : ℕ}, i ≤ j → m.getD j 0 ≤ m.getD i 0 :=
    wX_getD_antitone hpw
  have hrowLen : ∀ i, rowLen μ i = m.getD i 0 := by
    intro i
    show (sortedParts μ).getD i 0 = m.getD i 0
    rw [← hmdef]
  have hpzero : ∀ {i : ℕ}, m.length ≤ i → m.getD i 0 = 0 := fun hi =>
    List.getD_eq_default m 0 hi
  have hidx : ∀ {i j : ℕ}, j < m.getD i 0 → i < m.length := by
    intro i j hj
    by_contra hge
    rw [hpzero (by omega)] at hj
    omega
  have hle : ∀ p ∈ μ, p ≤ L0 := by
    intro p hp
    have hmem : p ∈ ((((Finset.Icc (a + 1) (a + t)).val : Multiset ℕ) +
        ({a, a} : Multiset ℕ) + L)) := by
      rw [← hμdef]
      exact hp
    have h1 := wXcA_mem_cascade_le (a := a) (t := t) (L := L) hLlt hmem
    rw [hL0def]
    omega
  have hmle : ∀ {i : ℕ}, i ≤ t → m.getD i 0 = a + t - i := by
    intro i hi
    rw [hmdef]
    exact cascade_getD_eq hLlt hi
  have hp_le_L : ∀ i, m.getD i 0 ≤ L0 := by
    intro i
    rcases lt_or_ge i m.length with hi | hi
    · have hmem : m.getD i 0 ∈ μ := by
        rw [hmdef]
        have hget : (sortedParts μ).getD i 0 = (sortedParts μ)[i] :=
          List.getD_eq_getElem (l := sortedParts μ) (d := 0) (n := i) hi
        have hmemlist : (sortedParts μ).getD i 0 ∈ sortedParts μ := by
          rw [hget]
          exact List.getElem_mem _
        exact (Multiset.mem_sort (s := μ) (r := (· ≥ ·))).mp hmemlist
      exact hle _ hmem
    · rw [hpzero hi]
      exact Nat.zero_le L0
  -- the new sorted part list and the two kinds of rows
  have hmL : sortedParts (μ + {L0}) = L0 :: m := by
    rw [wX_sortedParts_add hle, ← hmdef]
  have hr0 : rowLen (μ + {L0}) 0 = L0 := by
    show (sortedParts (μ + {L0})).getD 0 0 = L0
    rw [hmL]
    rfl
  have hrsucc : ∀ i, rowLen (μ + {L0}) (i + 1) = m.getD i 0 := by
    intro i
    show (sortedParts (μ + {L0})).getD (i + 1) 0 = m.getD i 0
    rw [hmL, List.getD_cons_succ]
  -- values already present in column `j` among the rows of `μ`
  set F : ℕ → Finset ℕ := fun j =>
    ((Finset.range m.length).filter (fun i => j < m.getD i 0)).image (fun i => T i j)
    with hFdef
  have hFmem : ∀ {i j : ℕ}, i < m.length → j < m.getD i 0 → T i j ∈ F j := by
    intro i j hi hj
    rw [hFdef]
    exact Finset.mem_image.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hj⟩, rfl⟩
  have hFIcc : ∀ {j v : ℕ}, v ∈ F j → v ∈ Finset.Icc 1 L0 := by
    intro j v hv
    rw [hFdef] at hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hir, hij⟩ := Finset.mem_filter.mp hi
    have hcell := (hTrow i).1 j (by rw [hrowLen]; exact hij)
    rw [Finset.mem_Icc, hrowLen] at hcell
    rw [Finset.mem_Icc]
    exact ⟨hcell.1, le_trans hcell.2 (hp_le_L i)⟩
  -- Hall-type key: common values of columns `s` are at most `L0 - s.card`
  have key : ∀ s : Finset (Fin L0),
      ((Finset.Icc 1 L0).filter (fun v => ∀ j ∈ s, v ∈ F (j : ℕ))).card ≤ L0 - s.card := by
    intro s
    by_cases hs : s.Nonempty
    · set k : ℕ := s.card with hk
      have hk1 : 1 ≤ k := by rw [hk]; exact Finset.card_pos.mpr hs
      have hkL : k ≤ L0 := by
        rw [hk]
        calc s.card ≤ Fintype.card (Fin L0) := Finset.card_le_univ s
          _ = L0 := Fintype.card_fin L0
      set S : Finset ℕ :=
        (Finset.Icc 1 L0).filter (fun v => ∀ j ∈ s, v ∈ F (j : ℕ)) with hSdef
      by_cases hkt : k ≤ t + 1
      · -- first regime: `m_{k-1} = L0 - k`
        have hsub : S ⊆ Finset.Icc 1 (m.getD (k - 1) 0) := by
          intro v hv
          rw [hSdef, Finset.mem_filter] at hv
          obtain ⟨hvin, hvall⟩ := hv
          rw [Finset.mem_Icc] at hvin ⊢
          refine ⟨hvin.1, ?_⟩
          by_contra hbig
          -- every `j ∈ s` supplies a distinct row containing `v`
          have hex : ∀ j : s,
              ∃ i, i < m.length ∧ (j : ℕ) < m.getD i 0 ∧ v ≤ m.getD i 0 ∧
                T i (j : ℕ) = v := by
            intro j
            have hvj : v ∈ F (j : ℕ) := hvall j j.2
            rw [hFdef] at hvj
            obtain ⟨i, hi, hTi⟩ := Finset.mem_image.mp hvj
            obtain ⟨hir, hij⟩ := Finset.mem_filter.mp hi
            have hcell := (hTrow i).1 (j : ℕ) (by rw [hrowLen]; exact hij)
            rw [Finset.mem_Icc, hrowLen, hTi] at hcell
            exact ⟨i, Finset.mem_range.mp hir, hij, hcell.2, hTi⟩
          choose g hgm hgj hgle hgT using hex
          have ginj : Function.Injective g := by
            intro a b hab
            have hTa : T (g b) (a : ℕ) = v := by
              rw [← hab]
              exact hgT a
            have hTb : T (g b) (b : ℕ) = v := hgT b
            have hxa : (a : ℕ) < rowLen μ (g b) := by
              rw [hrowLen]
              rw [← hab]
              exact hgj a
            have hxb : (b : ℕ) < rowLen μ (g b) := by
              rw [hrowLen]
              exact hgj b
            have heq : (a : ℕ) = (b : ℕ) :=
              (hTrow (g b)).2 hxa hxb (hTa.trans hTb.symm)
            exact Subtype.ext (Fin.ext heq)
          have hcount : k ≤
              ((Finset.range m.length).filter (fun i => v ≤ m.getD i 0)).card := by
            calc k = s.card := by rw [hk]
              _ = (Finset.univ : Finset s).card := by
                  rw [Finset.card_univ, Fintype.card_coe]
              _ = ((Finset.univ : Finset s).image g).card := by
                  rw [Finset.card_image_of_injective _ ginj]
              _ ≤ ((Finset.range m.length).filter (fun i => v ≤ m.getD i 0)).card := by
                  apply Finset.card_le_card
                  intro i hi
                  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hi
                  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hgm j), hgle j⟩
          have hRv : (Finset.range m.length).filter (fun i => v ≤ m.getD i 0)
              ⊆ Finset.range (k - 1) := by
            intro i hi
            obtain ⟨hir, hile⟩ := Finset.mem_filter.mp hi
            rw [Finset.mem_range] at hir ⊢
            by_contra hik
            have hanti := hpanti (i := k - 1) (j := i) (by omega)
            omega
          have hcard : ((Finset.range m.length).filter (fun i => v ≤ m.getD i 0)).card ≤ k - 1 := by
            calc ((Finset.range m.length).filter (fun i => v ≤ m.getD i 0)).card
                ≤ (Finset.range (k - 1)).card := Finset.card_le_card hRv
              _ = k - 1 := Finset.card_range (k - 1)
          omega
        calc S.card ≤ (Finset.Icc 1 (m.getD (k - 1) 0)).card := Finset.card_le_card hsub
          _ = m.getD (k - 1) 0 := by rw [Nat.card_Icc]; omega
          _ = L0 - k := by
              have h1 := hmle (i := k - 1) (by omega : k - 1 ≤ t)
              rw [h1, hL0def]
              omega
      · -- second regime: `t + 2 ≤ k`; bound by the largest column height
        have hkg : t + 2 ≤ k := by omega
        set J : Fin L0 := s.max' hs with hJdef
        let Jn : ℕ := (J : ℕ)
        have hJmem : J ∈ s := Finset.max'_mem s hs
        have hk_le_J1 : k ≤ Jn + 1 := by
          have himgcard : (s.image (fun x : Fin L0 => (x : ℕ))).card = k := by
            rw [hk]
            exact Finset.card_image_of_injective s Fin.val_injective
          have hsub_rangeJ :
              s.image (fun x : Fin L0 => (x : ℕ)) ⊆ Finset.range (Jn + 1) := by
            intro x hx
            rw [Finset.mem_image] at hx
            obtain ⟨j, hj, rfl⟩ := hx
            rw [Finset.mem_range]
            have hlefin : j ≤ J := Finset.le_max' s j hj
            have hle : (j : ℕ) ≤ Jn := Fin.le_iff_val_le_val.mp hlefin
            omega
          calc k = (s.image (fun x : Fin L0 => (x : ℕ))).card := himgcard.symm
            _ ≤ (Finset.range (Jn + 1)).card := Finset.card_le_card hsub_rangeJ
            _ = Jn + 1 := Finset.card_range _
        have hJgea : a ≤ Jn := by omega
        have hSsub : S ⊆ F Jn := by
          intro v hv
          rw [hSdef, Finset.mem_filter] at hv
          exact hv.2 J hJmem
        have hFcard : (F Jn).card ≤
            ((Finset.range m.length).filter (fun i => Jn < m.getD i 0)).card := by
          rw [hFdef]
          exact Finset.card_image_le
        have hsub_range : ((Finset.range m.length).filter (fun i => Jn < m.getD i 0))
            ⊆ Finset.range (a + t - Jn) := by
          intro i hi
          obtain ⟨hir, hiJ⟩ := Finset.mem_filter.mp hi
          rw [Finset.mem_range] at hir ⊢
          have hit : i < t := by
            by_contra hnot
            have hge : t ≤ i := by omega
            have hmt : m.getD t 0 = a := by
              have h1 := hmle (i := t) (le_refl t)
              rw [Nat.add_sub_cancel] at h1
              exact h1
            have hanti := hpanti (i := t) (j := i) hge
            omega
          have hmi := hmle (i := i) (by omega : i ≤ t)
          rw [hmi] at hiJ
          have hsum : i + Jn < a + t := by omega
          omega
        calc S.card ≤ (F Jn).card := Finset.card_le_card hSsub
          _ ≤ ((Finset.range m.length).filter (fun i => Jn < m.getD i 0)).card := hFcard
          _ ≤ (Finset.range (a + t - Jn)).card := Finset.card_le_card hsub_range
          _ = a + t - Jn := Finset.card_range _
          _ ≤ L0 - k := by
              rw [hL0def]
              omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      rw [hs]
      have hfil : (Finset.Icc 1 L0).filter
          (fun v => ∀ j ∈ (∅ : Finset (Fin L0)), v ∈ F (j : ℕ)) = Finset.Icc 1 L0 := by
        ext v
        simp
      rw [hfil, Nat.card_Icc, Finset.card_empty]
      omega
  -- Hall's theorem: pick a distinct allowed value for every column of the top row
  have hhall : ∀ s : Finset (Fin L0),
      s.card ≤ (s.biUnion (fun j : Fin L0 => Finset.Icc 1 L0 \ F (j : ℕ))).card := by
    intro s
    have hEq : Finset.Icc 1 L0 \ s.biUnion (fun j : Fin L0 => Finset.Icc 1 L0 \ F (j : ℕ))
        = (Finset.Icc 1 L0).filter (fun v => ∀ j ∈ s, v ∈ F (j : ℕ)) := by
      ext v
      simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨hv, hnu⟩
        exact ⟨hv, fun j hj => by
          by_contra hvj
          exact hnu ⟨j, hj, hv, hvj⟩⟩
      · rintro ⟨hv, hall⟩
        refine ⟨hv, ?_⟩
        rintro ⟨j, hj, -, hvj⟩
        exact hvj (hall j hj)
    have hsub' : s.biUnion (fun j : Fin L0 => Finset.Icc 1 L0 \ F (j : ℕ))
        ⊆ Finset.Icc 1 L0 := by
      intro v hv
      obtain ⟨j, -, hvj⟩ := Finset.mem_biUnion.mp hv
      exact (Finset.mem_sdiff.mp hvj).1
    have hIcc : (Finset.Icc 1 L0).card = L0 := by
      rw [Nat.card_Icc]
      omega
    have h1 : (Finset.Icc 1 L0 \ s.biUnion (fun j : Fin L0 => Finset.Icc 1 L0 \ F (j : ℕ))).card
        = L0 - (s.biUnion (fun j : Fin L0 => Finset.Icc 1 L0 \ F (j : ℕ))).card := by
      rw [Finset.card_sdiff_of_subset hsub', hIcc]
    rw [hEq] at h1
    have hb : (s.biUnion (fun j : Fin L0 => Finset.Icc 1 L0 \ F (j : ℕ))).card ≤ L0 := by
      calc _ ≤ (Finset.Icc 1 L0).card := Finset.card_le_card hsub'
        _ = L0 := hIcc
    have hsL : s.card ≤ L0 := by
      calc s.card ≤ Fintype.card (Fin L0) := Finset.card_le_univ s
        _ = L0 := Fintype.card_fin L0
    have hkey := key s
    have h2 : L0 - (s.biUnion (fun j : Fin L0 => Finset.Icc 1 L0 \ F (j : ℕ))).card ≤ L0 - s.card := by
      rw [← h1]
      exact hkey
    have h3 : L0 - (L0 - s.card) ≤
        L0 - (L0 - (s.biUnion (fun j : Fin L0 => Finset.Icc 1 L0 \ F (j : ℕ))).card) :=
      Nat.sub_le_sub_left h2 L0
    rw [Nat.sub_sub_self hsL, Nat.sub_sub_self hb] at h3
    exact h3
  obtain ⟨f, hfinj, hfmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective'
      (t := fun j : Fin L0 => Finset.Icc 1 L0 \ F (j : ℕ))).mp hhall
  have hfIcc : ∀ j : Fin L0, f j ∈ Finset.Icc 1 L0 := fun j =>
    (Finset.mem_sdiff.mp (hfmem j)).1
  have hfnot : ∀ j : Fin L0, f j ∉ F (j : ℕ) := fun j =>
    (Finset.mem_sdiff.mp (hfmem j)).2
  -- the new first row, total on `ℕ`
  let σ : ℕ → ℕ := fun j => if h : j < L0 then f ⟨j, h⟩ else 0
  have hσeq : ∀ j (hj : j < L0), σ j = f ⟨j, hj⟩ := by
    intro j hj
    show (if h : j < L0 then f ⟨j, h⟩ else 0) = f ⟨j, hj⟩
    rw [dif_pos hj]
  have hσIcc : ∀ j (hj : j < L0), σ j ∈ Finset.Icc 1 L0 := by
    intro j hj
    rw [hσeq j hj]
    exact hfIcc ⟨j, hj⟩
  have hσinj : Set.InjOn σ (Set.Iio L0) := by
    intro x hx y hy hxy
    rw [Set.mem_Iio] at hx hy
    rw [hσeq x hx, hσeq y hy] at hxy
    have hfinj' : (⟨x, hx⟩ : Fin L0) = ⟨y, hy⟩ := hfinj hxy
    exact congrArg Fin.val hfinj'
  let T' : ℕ → ℕ → ℕ := fun i j => if i = 0 then σ j else T (i - 1) j
  have hT'0 : ∀ j, T' 0 j = σ j := by
    intro j
    show (if (0 : ℕ) = 0 then σ j else T (0 - 1) j) = σ j
    rw [if_pos rfl]
  have hT'succ : ∀ i j, T' (i + 1) j = T i j := by
    intro i j
    show (if (i + 1) = 0 then σ j else T (i + 1 - 1) j) = T i j
    rw [if_neg (by omega), Nat.add_sub_cancel]
  refine ⟨T', ?_, ?_⟩
  · intro i
    rcases i with - | k
    · constructor
      · intro j hj
        rw [hr0] at hj
        rw [hT'0, hr0]
        exact hσIcc j hj
      · intro x hx y hy hxy
        rw [Set.mem_Iio, hr0] at hx hy
        rw [hT'0, hT'0] at hxy
        exact hσinj hx hy hxy
    · constructor
      · intro j hj
        have hj' : j < rowLen μ k := by
          rw [hrowLen]
          rw [← hrsucc k]
          exact hj
        have hcell := (hTrow k).1 j hj'
        rw [hT'succ, hrsucc k, ← hrowLen]
        exact hcell
      · intro x hx y hy hxy
        rw [Set.mem_Iio] at hx hy
        rw [hrsucc k] at hx hy
        rw [hT'succ, hT'succ] at hxy
        have hx' : x < rowLen μ k := by rw [hrowLen]; exact hx
        have hy' : y < rowLen μ k := by rw [hrowLen]; exact hy
        exact (hTrow k).2 hx' hy' hxy
  · intro i i' j hne hji hji'
    rcases i with - | a <;> rcases i' with - | b
    · exact fun h => hne rfl
    · have hjiL : j < L0 := by rwa [hr0] at hji
      have hjib : j < m.getD b 0 := by rwa [hrsucc b] at hji'
      have hbj : b < m.length := hidx hjib
      have htbj : T b j ∈ F j := hFmem hbj hjib
      have hfnotj : f ⟨j, hjiL⟩ ∉ F j := hfnot ⟨j, hjiL⟩
      rw [hT'0, hT'succ, hσeq j hjiL]
      intro heq
      exact hfnotj (by rw [heq]; exact htbj)
    · have hja : j < m.getD a 0 := by rwa [hrsucc a] at hji
      have hjiL : j < L0 := by rwa [hr0] at hji'
      have haj : a < m.length := hidx hja
      have htaj : T a j ∈ F j := hFmem haj hja
      have hfnotj : f ⟨j, hjiL⟩ ∉ F j := hfnot ⟨j, hjiL⟩
      rw [hT'0, hT'succ, hσeq j hjiL]
      intro heq
      exact hfnotj (by rw [← heq]; exact htaj)
    · have hab : a ≠ b := by
        rintro rfl
        exact hne rfl
      have hja : j < m.getD a 0 := by rwa [hrsucc a] at hji
      have hjb : j < m.getD b 0 := by rwa [hrsucc b] at hji'
      rw [hT'succ, hT'succ]
      exact hTcol a b j hab (by rw [hrowLen]; exact hja) (by rw [hrowLen]; exact hjb)

/-- Case B of the cascade filling: every value `t+1, …, a-1` does occur in `L`. -/
theorem cascade_caseB_ge2 {a t : ℕ} (ha : 3 ≤ a) (ht : 2 ≤ t) (L : Multiset ℕ)
    (hLpos : ∀ p ∈ L, 1 ≤ p) (hLlt : ∀ p ∈ L, p < a) (hLcount : ∀ p ∈ L, L.count p = 1)
    (honeL : (1 : ℕ) ∈ L)
    (hfull : ∀ c, t + 1 ≤ c → c < a → L.count c ≠ 0)
    (hwide : IsWide (((Finset.Icc (a+1) (a+t)).val : Multiset ℕ) + ({a, a} : Multiset ℕ) + L)) :
    IsLatin (((Finset.Icc (a+1) (a+t)).val : Multiset ℕ) + ({a, a} : Multiset ℕ) + L) := by
  by_cases hsum : t < (usableHoleMs a L t).sum
  · exact shiftchain_latin_of_usable_sum ha (by omega) L hLpos hLlt hLcount hsum
  · -- exceptional case: usable-hole sum ≤ t; prove t≥a, then S≥a, base at a-1, extend
    have hta : a ≤ t := by
      by_contra hlt
      have hlt' : t < a := by omega
      have hgt := cB_holes_sum_gt ha ht hLpos hLlt hLcount hfull hwide
      have heq : (usableHoleMs a L t).sum = (cB_holes L t).sum := by
        rw [usableHoleMs_sum_eq_of_lt hlt' L, cB_holes_sum_eq]
      omega
    have hSge : a ≤ (usableHoleMs a L t).sum := by
      have hW := wWide_wide_imp_le_usableHoleSum ha hta (L := L) hLpos hLlt hLcount honeL hwide
      have hms := wWide_usableHoleMs_sum_eq (a := a) (L := L) (t := t) ha hta honeL
      have hdef : (usableHoleMs a L t).sum = (wWide_usableHoleMs a L t).sum := rfl
      omega
    have hsum0 : a - 1 < (usableHoleMs a L (a - 1)).sum := by
      have hsame : (usableHoleMs a L (a - 1)).sum = (usableHoleMs a L t).sum := by
        congr 1
        apply Multiset.ext.mpr
        intro h
        by_cases h1 : 1 ≤ h
        · by_cases h3 : h < a
          · have h5 : h ≤ a - 1 := by omega
            have h2 : h ≤ t := by omega
            simp [usableHoleMs, cB_holeMs, Multiset.count_filter, finset_val_count,
              h1, h2, h3, h5]
          · have h5 : ¬ h ≤ a - 1 := by omega
            simp [usableHoleMs, cB_holeMs, Multiset.count_filter, finset_val_count,
              h1, h3, h5]
        · have h0 : h = 0 := by omega
          simp [usableHoleMs, cB_holeMs, Multiset.count_filter, finset_val_count,
            h1, h0]
      omega
    have hbase : IsLatin (((Finset.Icc (a+1) (a+(a-1))).val : Multiset ℕ) +
        ({a, a} : Multiset ℕ) + L) :=
      shiftchain_latin_of_usable_sum ha (by omega) L hLpos hLlt hLcount hsum0
    have hiter : ∀ k : ℕ, IsLatin (((Finset.Icc (a+1) (a+((a-1)+k))).val : Multiset ℕ) +
        ({a, a} : Multiset ℕ) + L) := by
      intro k
      induction k with
      | zero => simpa using hbase
      | succ k ih =>
          have hstep := cascade_extend_latin ha (by omega) L hLlt ih
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hstep
    have heq_idx : (a - 1) + (t - (a - 1)) = t := by omega
    have hfin := hiter (t - (a - 1))
    simpa [heq_idx] using hfin

theorem cascade_caseB {a t : ℕ} (ha : 3 ≤ a) (ht : 1 ≤ t) (L : Multiset ℕ)
    (hLpos : ∀ p ∈ L, 1 ≤ p) (hLlt : ∀ p ∈ L, p < a) (hLcount : ∀ p ∈ L, L.count p = 1)
    (honeL : (1 : ℕ) ∈ L)
    (hfull : ∀ c, t + 1 ≤ c → c < a → L.count c ≠ 0)
    (hwide : IsWide (((Finset.Icc (a+1) (a+t)).val : Multiset ℕ) + ({a, a} : Multiset ℕ) + L)) :
    IsLatin (((Finset.Icc (a+1) (a+t)).val : Multiset ℕ) + ({a, a} : Multiset ℕ) + L) := by
  rcases eq_or_lt_of_le ht with h1 | h1
  · -- `t = 1`: the shape is never wide, so the claim is vacuous
    subst h1
    exact absurd hwide (not_wide_caseB_t1 ha hLpos hLlt hLcount (by simpa using hfull))
  · exact cascade_caseB_ge2 ha (by omega) L hLpos hLlt hLcount honeL hfull hwide

theorem cascade_latin {a t : ℕ} (ha : 3 ≤ a) (ht : 1 ≤ t) (L : Multiset ℕ)
    (hLpos : ∀ p ∈ L, 1 ≤ p) (hLlt : ∀ p ∈ L, p < a) (hLcount : ∀ p ∈ L, L.count p = 1)
    (honeL : (1 : ℕ) ∈ L)
    (hwide : IsWide (((Finset.Icc (a+1) (a+t)).val : Multiset ℕ) + ({a, a} : Multiset ℕ) + L)) :
    IsLatin (((Finset.Icc (a+1) (a+t)).val : Multiset ℕ) + ({a, a} : Multiset ℕ) + L) := by
  by_cases hne : ∃ c, t + 1 ≤ c ∧ c < a ∧ L.count c = 0
  · exact cascade_caseA ha ht L hLpos hLlt hLcount hne
  · exact cascade_caseB ha ht L hLpos hLlt hLcount honeL
      (fun c h1 h2 hcnt => hne ⟨c, h1, h2, hcnt⟩) hwide

/-- The pinned residual, assembled from the four bricks. -/
theorem h2_nofree_ge7_tableau (n : ℕ) (lam : Nat.Partition n) (a : ℕ) (ha : 7 ≤ a)
    (hcount : lam.parts.count a = 2) (hrest : ∀ b ≠ a, lam.parts.count b ≤ 1)
    (hlo : ∃ b ∈ lam.parts, b < a) (hhi : ∃ b ∈ lam.parts, a < b)
    (hcover : ∀ v, 1 ≤ v → v < a → v ∉ lam.parts → v + a ∈ lam.parts)
    (hone : 1 ∈ lam.parts) (hw : IsWide lam.parts) : IsLatin lam.parts :=
  h2_tableau_from_bricks (fun ha hLpos hLlt hLcount hwide => core_latin ha hLpos hLlt hLcount hwide)
    (fun mu L hpos hle hrow h => latin_insert_top hpos hle hrow h)
    (fun ha ht L hLpos hLlt hLcount honeL hwide => cascade_latin ha ht L hLpos hLlt hLcount honeL hwide)
    n lam a ha hcount hrest hlo hhi hcover hone hw

end OMA.R_opg_wide_partition_conjecture_R2_H2_R1_H1_R1

theorem OMA.solution : OMA.R_opg_wide_partition_conjecture_R2_H2_R1_H1_R1.H2 := by
  intro n lam a ha hcount hrest hlo hhi hcov hone hw
  exact OMA.R_opg_wide_partition_conjecture_R2_H2_R1_H1_R1.h2_nofree_ge7_tableau
    n lam a ha hcount hrest hlo hhi
    (fun v hv1 hva hv => OMA.R_opg_wide_partition_conjecture_R2_H2_R1_H1_R1.h2_missing_low_forces_high
      hcov hv1 hva hv) hone hw
