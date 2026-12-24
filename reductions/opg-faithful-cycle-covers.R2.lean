import OMAStatements.S_opg_faithful_cycle_covers

namespace OMA.R_opg_faithful_cycle_covers_R2

open OMA.S_opg_faithful_cycle_covers

/-- Pure Cycle Double Cover regime (`∀ e, p e = 2` on a non-Eulerian bridgeless loopless
multigraph). -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (ends : E → Sym2 V),
    (∀ e, ¬ (ends e).IsDiag) → ∀ p : E → ℤ, Admissible ends p →
    (∀ e, p e = 2) → ¬ IsEven ends Finset.univ →
      ∃ L : Multiset (Finset E), (∀ C ∈ L, IsCycle ends C) ∧
        ∀ e, ((L.filter fun C => e ∈ C).card : ℤ) = p e

/-- Strictly positive high-weight regime: zero-weight edges eliminated (`∀ e, 2 ≤ p e`),
at least one edge of weight `≥ 4`, excluding constant-weight Eulerian multigraphs. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (ends : E → Sym2 V),
    (∀ e, ¬ (ends e).IsDiag) → ∀ p : E → ℤ, Admissible ends p → (∀ e, Even (p e)) →
    (∀ e, 2 ≤ p e) → (∃ e, 4 ≤ p e) →
    ¬ (IsEven ends Finset.univ ∧ ∃ k : ℕ, ∀ e, p e = 2 * (k : ℤ)) →
      ∃ L : Multiset (Finset E), (∀ C ∈ L, IsCycle ends C) ∧
        ∀ e, ((L.filter fun C => e ∈ C).card : ℤ) = p e

section

/-- Difference of nested even edge sets is even. -/
private lemma isEven_sdiff {V E : Type} [DecidableEq V] [DecidableEq E] (ends : E → Sym2 V)
    {C C' : Finset E} (hC : IsEven ends C) (hC' : IsEven ends C') (hsub : C' ⊆ C) :
    IsEven ends (C \ C') := by
  intro v
  have hdisj : Disjoint (C'.filter fun e => v ∈ ends e) ((C \ C').filter fun e => v ∈ ends e) := by
    refine Finset.disjoint_filter_filter ?_
    rw [Finset.disjoint_left]
    intro e he hnot
    exact (Finset.mem_sdiff.mp hnot).2 he
  have hunion : C'.filter (fun e => v ∈ ends e) ∪ (C \ C').filter (fun e => v ∈ ends e) =
      C.filter (fun e => v ∈ ends e) := by
    ext e
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro (⟨he, hv⟩ | ⟨⟨he, _⟩, hv⟩)
      · exact ⟨hsub he, hv⟩
      · exact ⟨he, hv⟩
    · rintro ⟨he, hv⟩
      by_cases he' : e ∈ C'
      · exact Or.inl ⟨he', hv⟩
      · exact Or.inr ⟨⟨he, he'⟩, hv⟩
  have hcard : (C'.filter fun e => v ∈ ends e).card +
      ((C \ C').filter fun e => v ∈ ends e).card = (C.filter fun e => v ∈ ends e).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  rcases hC v with ⟨a, ha⟩
  rcases hC' v with ⟨b, hb⟩
  exact ⟨a - b, by omega⟩

/-- Every nonempty even edge set contains a cycle (minimal nonempty even subset). -/
private lemma exists_cycle_subset {V E : Type} [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) :
    ∀ (n : ℕ) (C : Finset E), C.card ≤ n → C.Nonempty → IsEven ends C →
      ∃ B ⊆ C, IsCycle ends B := by
  intro n
  induction n with
  | zero =>
    intro C hle hne _
    have := Finset.card_pos.mpr hne
    omega
  | succ n ih =>
    intro C hle hne hC
    by_cases hmin : ∀ C' ⊆ C, C'.Nonempty → IsEven ends C' → C' = C
    · exact ⟨C, Finset.Subset.refl C, hne, hC, hmin⟩
    · push Not at hmin
      rcases hmin with ⟨C', hsub, hne', hC', hneq⟩
      have hssub : C' ⊂ C := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hneq⟩
      have hlt : C'.card < C.card := Finset.card_lt_card hssub
      rcases ih C' (by omega) hne' hC' with ⟨B, hBC', hBcyc⟩
      exact ⟨B, Finset.Subset.trans hBC' hsub, hBcyc⟩

/-- Every even edge set decomposes into a multiset of edge-disjoint cycles. -/
private lemma even_set_cycle_decomposition {V E : Type} [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) :
    ∀ (n : ℕ) (C : Finset E), C.card ≤ n → IsEven ends C →
      ∃ L : Multiset (Finset E), (∀ B ∈ L, IsCycle ends B) ∧
        ∀ e : E, (L.filter fun B => e ∈ B).card = if e ∈ C then 1 else 0 := by
  intro n
  induction n with
  | zero =>
    intro C hle _
    have hemp : C = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
    subst hemp
    exact ⟨0, fun B hB => (Multiset.notMem_zero B hB).elim, fun _ => by simp⟩
  | succ n ih =>
    intro C hle hC
    by_cases hemp : C = ∅
    · subst hemp
      exact ⟨0, fun B hB => (Multiset.notMem_zero B hB).elim, fun _ => by simp⟩
    · have hne : C.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
      rcases exists_cycle_subset ends (n + 1) C hle hne hC with ⟨B, hBC, hBcyc⟩
      have hBpos : 0 < B.card := Finset.card_pos.mpr hBcyc.1
      have hdiff_card : (C \ B).card ≤ n := by
        rw [Finset.card_sdiff_of_subset hBC]
        omega
      have hdiff_even : IsEven ends (C \ B) := isEven_sdiff ends hC hBcyc.2.1 hBC
      rcases ih (C \ B) hdiff_card hdiff_even with ⟨L, hLcyc, hLcov⟩
      refine ⟨B ::ₘ L, ?_, ?_⟩
      · intro D hD
        rcases Multiset.mem_cons.mp hD with rfl | hDL
        · exact hBcyc
        · exact hLcyc D hDL
      · intro e
        rw [Multiset.filter_cons]
        by_cases heB : e ∈ B
        · rw [if_pos heB, Multiset.card_add, Multiset.card_singleton, hLcov e]
          have heC : e ∈ C := hBC heB
          have heNotDiff : e ∉ C \ B := fun h => (Finset.mem_sdiff.mp h).2 heB
          simp [heC, heNotDiff]
        · rw [if_neg heB, zero_add, hLcov e]
          by_cases heC : e ∈ C
          · have heDiff : e ∈ C \ B := Finset.mem_sdiff.mpr ⟨heC, heB⟩
            simp [heC, heDiff]
          · have heNotDiff : e ∉ C \ B := fun h => heC (Finset.mem_sdiff.mp h).1
            simp [heC, heNotDiff]

/-- Constant even-weight Eulerian multigraphs unconditionally admit a faithful cycle cover. -/
private lemma faithful_cover_of_even_const {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) (p : E → ℤ) (heven : IsEven ends Finset.univ)
    (k : ℕ) (hconst : ∀ e : E, p e = 2 * (k : ℤ)) :
    ∃ L : Multiset (Finset E), (∀ C ∈ L, IsCycle ends C) ∧
      ∀ e, ((L.filter fun C => e ∈ C).card : ℤ) = p e := by
  rcases even_set_cycle_decomposition ends (Fintype.card E) Finset.univ (by simp) heven with
    ⟨L₀, hL₀cyc, hL₀cov⟩
  refine ⟨(2 * k) • L₀, ?_, ?_⟩
  · intro C hC
    exact hL₀cyc C (Multiset.mem_of_mem_nsmul hC)
  · intro e
    rw [Multiset.filter_nsmul, Multiset.card_nsmul, hL₀cov e, if_pos (Finset.mem_univ e),
      mul_one, hconst e]
    simp

/-- Sum of `p` over `cut ends X` equals the sum over the non-zero-weight edge subtype. -/
private lemma sum_cut_nonzero {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) (p : E → ℤ) (X : Set V) :
    let E' := {e : E // p e ≠ 0}
    (∑ e ∈ cut (fun e : E' => ends e.1) X, p e.1) = ∑ e ∈ cut ends X, p e := by
  classical
  intro E'
  have h1 : (∑ e ∈ cut (fun e : E' => ends e.1) X, p e.1) =
      ∑ e ∈ (cut ends X).filter (fun e => p e ≠ 0), p e := by
    refine Finset.sum_bij (fun (e : E') _ => e.1) ?_ ?_ ?_ ?_
    · intro e he
      simp only [cut, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact ⟨he, e.2⟩
    · intro a _ b _ hab; exact Subtype.ext hab
    · intro e he
      simp only [cut, Finset.mem_filter, Finset.mem_univ, true_and] at he
      exact ⟨⟨e, he.2⟩, by simp [cut, he.1], rfl⟩
    · intro _ _; rfl
  rw [h1]
  have hsplit := (Finset.sum_filter_add_sum_filter_not (cut ends X) (fun e => p e ≠ 0) p).symm
  have hzero : (∑ e ∈ (cut ends X).filter (fun e => ¬ p e ≠ 0), p e) = 0 := by
    refine Finset.sum_eq_zero fun e he => ?_
    have hnot := (Finset.mem_filter.mp he).2
    push Not at hnot
    exact hnot
  linarith

/-- Deleting zero-weight edges preserves `Admissible`. -/
private lemma admissible_nonzero {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) (p : E → ℤ) (hadm : Admissible ends p) :
    let E' := {e : E // p e ≠ 0}
    Admissible (fun e : E' => ends e.1) (fun e : E' => p e.1) := by
  classical
  intro E'
  refine ⟨fun e => hadm.1 e.1, fun X => ?_, fun X e he => ?_⟩
  · rw [sum_cut_nonzero ends p X]
    exact hadm.2.1 X
  · rw [sum_cut_nonzero ends p X]
    have he_orig : e.1 ∈ cut ends X := by
      simp only [cut, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact he
    exact hadm.2.2 X e.1 he_orig

/-- Lifting a cycle from a subtype `E' = {e : E // p e ≠ 0}` to `E` preserves `IsCycle`. -/
private lemma isCycle_map_val {V E : Type} [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) (P : E → Prop)
    {C : Finset {e : E // P e}} (hC : IsCycle (fun e : {e : E // P e} => ends e.1) C) :
    IsCycle ends (C.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  let emb : {e : E // P e} ↪ E := ⟨Subtype.val, Subtype.val_injective⟩
  have hfilt_card : ∀ (D : Finset {e : E // P e}) (v : V),
      ((D.map emb).filter fun e => v ∈ ends e).card =
      (D.filter fun e => v ∈ ends e.1).card := by
    intro D v
    have heq : (D.map emb).filter (fun e => v ∈ ends e) =
        (D.filter fun e => v ∈ ends e.1).map emb := by
      ext e
      simp [emb]
    rw [heq, Finset.card_map]
  refine ⟨Finset.Nonempty.map (f := emb) hC.1, ?_, ?_⟩
  · intro v
    rw [hfilt_card C v]
    exact hC.2.1 v
  · intro D hDsub hDne hDeven
    let D' : Finset {e : E // P e} := C.filter fun e => e.1 ∈ D
    have hD_eq : D = D'.map emb := by
      ext e
      simp only [Finset.mem_map, D', Finset.mem_filter, emb, Function.Embedding.coeFn_mk]
      constructor
      · intro heD
        rcases Finset.mem_map.mp (hDsub heD) with ⟨e', he'C, rfl⟩
        exact ⟨e', ⟨he'C, heD⟩, rfl⟩
      · rintro ⟨e', ⟨_, he'D⟩, rfl⟩
        exact he'D
    have hD'sub : D' ⊆ C := Finset.filter_subset _ _
    have hD'ne : D'.Nonempty := by
      rcases hDne with ⟨e, heD⟩
      rcases Finset.mem_map.mp (hDsub heD) with ⟨e', he'C, rfl⟩
      exact ⟨e', Finset.mem_filter.mpr ⟨he'C, heD⟩⟩
    have hD'even : IsEven (fun e : {e : E // P e} => ends e.1) D' := by
      intro v
      rw [← hfilt_card D' v, ← hD_eq]
      exact hDeven v
    have hD'eqC : D' = C := hC.2.2 D' hD'sub hD'ne hD'even
    rw [hD_eq, hD'eqC]

/-- Lifting a faithful cycle cover from the non-zero-weight edge subtype back to `E`. -/
private lemma lift_faithful_cover_nonzero {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) (p : E → ℤ)
    (L' : Multiset (Finset {e : E // p e ≠ 0}))
    (hcyc : ∀ C ∈ L', IsCycle (fun e : {e : E // p e ≠ 0} => ends e.1) C)
    (hcov : ∀ e : {e : E // p e ≠ 0}, ((L'.filter fun C => e ∈ C).card : ℤ) = p e.1) :
    ∃ L : Multiset (Finset E), (∀ C ∈ L, IsCycle ends C) ∧
      ∀ e, ((L.filter fun C => e ∈ C).card : ℤ) = p e := by
  let emb : {e : E // p e ≠ 0} ↪ E := ⟨Subtype.val, Subtype.val_injective⟩
  let L : Multiset (Finset E) := L'.map (Finset.map emb)
  refine ⟨L, ?_, ?_⟩
  · intro C hC
    rcases Multiset.mem_map.mp hC with ⟨C', hC'L', rfl⟩
    exact isCycle_map_val ends (fun e => p e ≠ 0) (hcyc C' hC'L')
  · intro e
    by_cases hpe : p e = 0
    · have hemp : L.filter (fun C => e ∈ C) = 0 := by
        rw [Multiset.eq_zero_iff_forall_notMem]
        intro C hC
        have ⟨hCL, heC⟩ := Multiset.mem_filter.mp hC
        rcases Multiset.mem_map.mp hCL with ⟨C', _, rfl⟩
        rcases Finset.mem_map.mp heC with ⟨e', _, he'eq⟩
        have hval : e'.1 = e := he'eq
        exact e'.2 (by rw [hval]; exact hpe)
      rw [hemp, Multiset.card_zero, Nat.cast_zero, hpe]
    · have hfilt : L.filter (fun C => e ∈ C) =
          (L'.filter fun C' => (⟨e, hpe⟩ : {x : E // p x ≠ 0}) ∈ C').map (Finset.map emb) := by
        rw [Multiset.filter_map]
        congr 1
        refine Multiset.filter_congr fun C' _ => ?_
        dsimp only [Function.comp_apply]
        rw [Finset.mem_map]
        constructor
        · rintro ⟨e', he'C', he'eq⟩
          have : e' = ⟨e, hpe⟩ := Subtype.ext he'eq
          rwa [← this]
        · intro hmem
          exact ⟨⟨e, hpe⟩, hmem, rfl⟩
      rw [hfilt, Multiset.card_map]
      exact hcov ⟨e, hpe⟩

end

theorem main : H1 → H2 → type_of% @OMA.S_opg_faithful_cycle_covers.main := by
  intro h1 h2 V E _ _ _ _ ends hndiag p hadm heven
  let E' := {e : E // p e ≠ 0}
  let ends' : E' → Sym2 V := fun e => ends e.1
  let p' : E' → ℤ := fun e => p e.1
  have hndiag' : ∀ e : E', ¬ (ends' e).IsDiag := fun e => hndiag e.1
  have hadm' : Admissible ends' p' := admissible_nonzero ends p hadm
  have heven' : ∀ e : E', Even (p' e) := fun e => heven e.1
  have hge2' : ∀ e : E', 2 ≤ p' e := by
    intro e
    have hnn := hadm.1 e.1
    have hne := e.2
    rcases heven e.1 with ⟨m, hm⟩
    change 2 ≤ p e.1
    omega
  suffices hcov' : ∃ L' : Multiset (Finset E'), (∀ C ∈ L', IsCycle ends' C) ∧
      ∀ e : E', ((L'.filter fun C => e ∈ C).card : ℤ) = p' e by
    rcases hcov' with ⟨L', hcyc', hcov_eq'⟩
    exact lift_faithful_cover_nonzero ends p L' hcyc' hcov_eq'
  by_cases hconst_even : IsEven ends' Finset.univ ∧ ∃ k : ℕ, ∀ e : E', p' e = 2 * (k : ℤ)
  · rcases hconst_even with ⟨hEv, k, hk⟩
    exact faithful_cover_of_even_const ends' p' hEv k hk
  · by_cases hall2 : ∀ e : E', p' e = 2
    · have hnotEv : ¬ IsEven ends' Finset.univ := fun hEv =>
        hconst_even ⟨hEv, 1, fun e => by rw [hall2 e]; norm_num⟩
      exact h1 V E' ends' hndiag' p' hadm' hall2 hnotEv
    · push Not at hall2
      rcases hall2 with ⟨e0, he0⟩
      have hex4 : ∃ e : E', 4 ≤ p' e := by
        refine ⟨e0, ?_⟩
        have h2 := hge2' e0
        rcases heven' e0 with ⟨m, hm⟩
        omega
      exact h2 V E' ends' hndiag' p' hadm' heven' hge2' hex4 hconst_even

end OMA.R_opg_faithful_cycle_covers_R2
