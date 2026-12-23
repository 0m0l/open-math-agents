import OMAStatements.S_oeis_a225973
import Mathlib

-- Credit: @sunmy0619

open OMA.S_oeis_a225973

theorem bounded (n : ℕ) {F : Family} (h : realizes n F) : F ⊆ candidates n := by
  obtain ⟨hempty, hpos, _, hw⟩ := h
  intro A hA
  apply Finset.mem_erase.mpr
  refine ⟨fun e => hempty (e ▸ hA), Finset.mem_powerset.mpr ?_⟩
  intro i hi
  apply Finset.mem_Icc.mpr
  refine ⟨hpos A hA i hi, ?_⟩
  calc
    i ≤ blockWeight A := Finset.single_le_sum (fun j _ => Nat.zero_le j) hi
    _ ≤ weight F := Finset.single_le_sum (fun B _ => Nat.zero_le (blockWeight B)) hA
    _ = n := hw

theorem mem_enumerate {n : ℕ} {F : Family} : F ∈ enumerate n ↔ realizes n F := by
  simp only [enumerate, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨hsub, hc, hw⟩
    refine ⟨fun h => (Finset.mem_erase.mp (hsub h)).1 rfl, ?_, hc, hw⟩
    intro A hA i hi
    exact (Finset.mem_Icc.mp ((Finset.mem_powerset.mp (Finset.mem_erase.mp (hsub hA)).2) hi)).1
  · intro h
    exact ⟨bounded n h, h.2.2⟩

theorem count (n : ℕ) : Set.ncard {F | realizes n F} = (enumerate n).card := by
  have he : {F | realizes n F} = (enumerate n : Set Family) :=
    Set.ext fun _ => mem_enumerate.symm
  rw [he, Set.ncard_coe_finset]

theorem rawBlocks_spec (n : ℕ) (A : Block) :
    A ∈ rawBlocks n ↔ ∀ i ∈ A, 1 ≤ i ∧ i ≤ n := by
  induction n generalizing A with
  | zero =>
    simp only [rawBlocks, List.mem_singleton]
    constructor
    · rintro rfl i hi
      simp at hi
    · intro h
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have := h i hi
      omega
  | succ n ih =>
    simp only [rawBlocks, List.mem_append, List.mem_map]
    constructor
    · rintro (h | ⟨B, hB, rfl⟩) i hi
      · exact ⟨((ih A).1 h i hi).1, Nat.le_succ_of_le ((ih A).1 h i hi).2⟩
      · rcases Finset.mem_insert.mp hi with rfl | hi
        · omega
        · exact ⟨((ih B).1 hB i hi).1, Nat.le_succ_of_le ((ih B).1 hB i hi).2⟩
    · intro h
      by_cases hin : n+1 ∈ A
      · refine Or.inr ⟨A.erase (n+1), (ih _).2 ?_, Finset.insert_erase hin⟩
        intro i hi
        obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hi
        have := h i hm
        omega
      · apply Or.inl ((ih _).2 ?_)
        intro i hi
        have hne : i ≠ n+1 := fun h => hin (h ▸ hi)
        have := h i hi
        omega

theorem pack_spec (xs : List Block) (n : ℕ) (F : Family) :
    F ∈ pack xs n ↔ (∀ A ∈ F, A ∈ xs) ∧ weight F = n := by
  induction xs generalizing n F with
  | nil =>
    simp only [pack, List.not_mem_nil]
    by_cases hn : n = 0
    · subst n
      simp only [ite_true, Finset.mem_singleton]
      constructor
      · rintro rfl
        simp [weight]
      · intro h
        exact Finset.eq_empty_iff_forall_notMem.mpr h.1
    · simp only [if_neg hn, Finset.notMem_empty, false_iff, not_and]
      intro h hw
      have he := Finset.eq_empty_iff_forall_notMem.mpr h
      simp [he, weight] at hw
      omega
  | cons A xs ih =>
    simp only [pack, Finset.mem_union, List.mem_cons]
    constructor
    · rintro (h | h)
      · obtain ⟨hs,hw⟩ := (ih _ _).1 h
        exact ⟨fun B hB => Or.inr (hs B hB),hw⟩
      · split at h
        next hbound =>
          obtain ⟨H,hH,rfl⟩ := Finset.mem_image.mp h
          obtain ⟨hp,hout⟩ := Finset.mem_filter.mp hH
          obtain ⟨hs,hw⟩ := (ih _ _).1 hp
          refine ⟨?_, ?_⟩
          · intro B hb
            rcases Finset.mem_insert.mp hb with he | hi
            · exact Or.inl he
            · exact Or.inr (hs B hi)
          · change (∑ a ∈ insert A H, blockWeight a) = n
            rw [Finset.sum_insert hout]
            change blockWeight A + weight H = n
            omega
        next => simp at h
    · rintro ⟨hs,hw⟩
      by_cases hin : A ∈ F
      · have hsum : blockWeight A + weight (F.erase A) = n := by
          change blockWeight A + ∑ B ∈ F.erase A, blockWeight B = n
          rw [← Finset.sum_insert (Finset.notMem_erase A F), Finset.insert_erase hin]
          exact hw
        have hn : blockWeight A ≤ n := by omega
        apply Or.inr
        rw [if_pos hn, Finset.mem_image]
        refine ⟨F.erase A, Finset.mem_filter.mpr ⟨(ih _ _).2 ⟨?_,by omega⟩, Finset.notMem_erase _ _⟩,
          Finset.insert_erase hin⟩
        intro B hb
        obtain ⟨hn,hm⟩ := Finset.mem_erase.mp hb
        exact (hs B hm).resolve_left hn
      · apply Or.inl ((ih _ _).2 ⟨?_,hw⟩)
        intro B hb
        exact (hs B hb).resolve_left (fun he => hin (he ▸ hb))

theorem counted_spec (n : ℕ) (F : Family) : F ∈ counted n ↔ realizes n F := by
  simp only [counted, Finset.mem_filter, pack_spec, affordable, List.mem_filter,
    decide_eq_true_eq, rawBlocks_spec]
  constructor
  · rintro ⟨⟨h,hweight⟩,hc⟩
    refine ⟨fun h0 => (h ∅ h0).2.1 rfl, ?_,hc,hweight⟩
    exact fun A hA i hi => ((h A hA).1 i hi).1
  · intro h
    refine ⟨⟨?_,h.2.2.2⟩,h.2.2.1⟩
    intro A hA
    have hb := Finset.mem_erase.mp (bounded n h hA)
    refine ⟨fun i hi => Finset.mem_Icc.mp (Finset.mem_powerset.mp hb.2 hi),hb.1, ?_⟩
    calc
      blockWeight A ≤ weight F := Finset.single_le_sum (fun B _ => Nat.zero_le (blockWeight B)) hA
      _ = n := h.2.2.2

theorem OMA.solution : type_of% @OMA.S_oeis_a225973.main := by
  intro n
  refine ⟨Set.ext (fun _ => mem_enumerate.symm), ?_⟩
  rw [count]
  congr 1
  ext F
  exact mem_enumerate.trans (counted_spec _ _).symm
