import OMAReductions.R_opg_faithful_cycle_covers_R1
import Mathlib

/-!
Cycle double cover (`p ≡ 2` faithful cycle covers): Jaeger–Matthews `4`-flow reduction and `|V| ≤ 2`.

-- Credit: @shc261392

Proves `OMA.R_opg_faithful_cycle_covers_R1.H1` unconditionally for:
1. all multigraphs covered by two even subgraphs `C₁, C₂` (`ℤ₂ × ℤ₂` nowhere-zero `4`-flow / Jaeger–Matthews
   Cycle Double Cover theorem, decomposing `C₁`, `C₂`, and `(C₁ \ C₂) ∪ (C₂ \ C₁)` into cycles), and
2. all multigraphs on `Fintype.card V ≤ 2` vertices,
splitting remaining `3 ≤ Fintype.card V` non-`4`-flow bridgeless multigraphs into cubic snarks (`H1`) and
non-cubic multigraphs (`H2`).
-/

namespace OMA.R_opg_faithful_cycle_covers_R1_H1_R1

open OMA.S_opg_faithful_cycle_covers

-- Credit: @shc261392
lemma card_filter_sdiff_add_inter (E : Type) [DecidableEq E]
    (A B : Finset E) (q : E → Prop) [DecidablePred q] :
    ((A \ B).filter q).card + ((A ∩ B).filter q).card = (A.filter q).card := by
  have hdisj : Disjoint ((A \ B).filter q) ((A ∩ B).filter q) := by
    refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2
      (Finset.mem_inter.mp (Finset.mem_filter.mp h2).1).2
  have hunion : ((A \ B).filter q) ∪ ((A ∩ B).filter q) = A.filter q := by
    ext e
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter]
    by_cases hB : e ∈ B <;> simp [hB]
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

lemma isEven_symm_union (V E : Type) [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) (C₁ C₂ : Finset E)
    (hC₁ : IsEven ends C₁) (hC₂ : IsEven ends C₂) :
    IsEven ends ((C₁ \ C₂) ∪ (C₂ \ C₁)) := by
  intro v
  let q : E → Prop := fun e => v ∈ ends e
  have h1 := card_filter_sdiff_add_inter E C₁ C₂ q
  have h2 := card_filter_sdiff_add_inter E C₂ C₁ q
  rw [Finset.inter_comm C₂ C₁] at h2
  have hdisj3 : Disjoint ((C₁ \ C₂).filter q) ((C₂ \ C₁).filter q) := by
    refine Finset.disjoint_left.mpr fun e ha hb => ?_
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb).1).2
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).1
  have h3 : (((C₁ \ C₂) ∪ (C₂ \ C₁)).filter q).card =
      ((C₁ \ C₂).filter q).card + ((C₂ \ C₁).filter q).card := by
    rw [Finset.filter_union, Finset.card_union_of_disjoint hdisj3]
  obtain ⟨a, ha⟩ := hC₁ v
  obtain ⟨b, hb⟩ := hC₂ v
  change (C₁.filter q).card = a + a at ha
  change (C₂.filter q).card = b + b at hb
  change Even (((C₁ \ C₂) ∪ (C₂ \ C₁)).filter q).card
  refine ⟨a + b - ((C₁ ∩ C₂).filter q).card, ?_⟩
  omega

lemma four_flow_cdc (V E : Type) [Fintype E] [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) (p : E → ℤ) (hp2 : ∀ e : E, p e = 2)
    (C₁ C₂ : Finset E) (hC₁ : IsEven ends C₁) (hC₂ : IsEven ends C₂)
    (hcov : ∀ e : E, e ∈ C₁ ∨ e ∈ C₂) :
    ∃ L : Multiset (Finset E), (∀ C ∈ L, IsCycle ends C) ∧
      ∀ e : E, ((L.filter fun C => e ∈ C).card : ℤ) = p e := by
  let C₃ : Finset E := (C₁ \ C₂) ∪ (C₂ \ C₁)
  have hC₃ : IsEven ends C₃ := isEven_symm_union V E ends C₁ C₂ hC₁ hC₂
  obtain ⟨L₁, hL₁_cyc, hL₁_cnt⟩ :=
    OMA.R_opg_faithful_cycle_covers_R1.even_set_cycle_decomposition ends C₁.card C₁ le_rfl hC₁
  obtain ⟨L₂, hL₂_cyc, hL₂_cnt⟩ :=
    OMA.R_opg_faithful_cycle_covers_R1.even_set_cycle_decomposition ends C₂.card C₂ le_rfl hC₂
  obtain ⟨L₃, hL₃_cyc, hL₃_cnt⟩ :=
    OMA.R_opg_faithful_cycle_covers_R1.even_set_cycle_decomposition ends C₃.card C₃ le_rfl hC₃
  refine ⟨L₁ + L₂ + L₃, fun C hC => ?_, fun e => ?_⟩
  · rcases Multiset.mem_add.mp hC with h12 | h3
    · rcases Multiset.mem_add.mp h12 with h1 | h2
      · exact hL₁_cyc C h1
      · exact hL₂_cyc C h2
    · exact hL₃_cyc C h3
  · rw [Multiset.filter_add, Multiset.filter_add, Multiset.card_add, Multiset.card_add,
      hL₁_cnt e, hL₂_cnt e, hL₃_cnt e, hp2 e]
    have hsum2 : (if e ∈ C₁ then 1 else 0) + (if e ∈ C₂ then 1 else 0) +
        (if e ∈ C₃ then 1 else 0) = 2 := by
      by_cases he1 : e ∈ C₁
      · by_cases he2 : e ∈ C₂
        · have he3 : e ∉ C₃ := by simp [C₃, he1, he2]
          simp [he1, he2, he3]
        · have he3 : e ∈ C₃ := by simp [C₃, he1, he2]
          simp [he1, he2, he3]
      · have he2 : e ∈ C₂ := (hcov e).resolve_left he1
        have he3 : e ∈ C₃ := by simp [C₃, he1, he2]
        simp [he1, he2, he3]
    exact_mod_cast hsum2

lemma card_le_two_cdc (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (hndiag : ∀ e : E, ¬ (ends e).IsDiag)
    (p : E → ℤ) (hadm : Admissible ends p)
    (hnot_even : ¬ IsEven ends (Finset.univ.filter fun e => p e = 2))
    (hp2 : ∀ e : E, p e = 2)
    (hV : Fintype.card V ≤ 2) :
    ∃ L : Multiset (Finset E), (∀ C ∈ L, IsCycle ends C) ∧
      ∀ e : E, ((L.filter fun C => e ∈ C).card : ℤ) = p e := by
  rcases (show Fintype.card V ≤ 1 ∨ Fintype.card V = 2 by omega) with hV1 | hV2
  · exfalso
    have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hV1
    have hno_edge : ∀ e : E, False := by
      intro e
      have hdiag_all : ∀ s : Sym2 V, s.IsDiag :=
        Sym2.ind fun x y => by
          rw [Subsingleton.elim x y]
          simp
      exact hndiag e (hdiag_all (ends e))
    apply hnot_even
    intro v
    have hemp : ((Finset.univ.filter fun e : E => p e = 2).filter fun e => v ∈ ends e) = ∅ := by
      ext e
      exact ⟨fun _ => (hno_edge e).elim, fun h => (Finset.notMem_empty e h).elim⟩
    rw [hemp]
    exact ⟨0, rfl⟩
  · let eV : V ≃ Fin 2 := Fintype.equivFinOfCardEq hV2
    let u : V := eV.symm 0
    let w : V := eV.symm 1
    have huw : u ≠ w := by
      intro h
      have heq := congrArg eV h
      simp [u, w] at heq
    have hV_two : ∀ x : V, x = u ∨ x = w := by
      intro x
      have hfin2 : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
      rcases hfin2 (eV x) with h0 | h1
      · exact Or.inl (by rw [← eV.symm_apply_apply x, h0])
      · exact Or.inr (by rw [← eV.symm_apply_apply x, h1])
    have hends_eq : ∀ e : E, ends e = s(u, w) := by
      intro e
      have haux : ∀ s : Sym2 V, ¬ s.IsDiag → s = s(u, w) :=
        Sym2.ind fun x y hnd => by
          have hxy : x ≠ y := by
            intro h
            apply hnd
            rw [h]
            simp
          rcases hV_two x with rfl | rfl <;> rcases hV_two y with rfl | rfl
          · exact absurd rfl hxy
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl hxy
      exact haux (ends e) (hndiag e)
    have hmem_ends : ∀ (v : V) (e : E), v ∈ ends e := by
      intro v e
      rw [hends_eq e]
      rcases hV_two v with rfl | rfl <;> simp
    have hfilt_eq : ∀ (C : Finset E) (v : V), (C.filter fun e => v ∈ ends e) = C := by
      intro C v
      ext e
      simp [hmem_ends v e]
    have huniv_p2 : (Finset.univ.filter fun e : E => p e = 2) = Finset.univ := by
      ext e
      simp [hp2 e]
    have hnot_even_card : ¬ Even (Fintype.card E) := by
      intro hev
      apply hnot_even
      rw [huniv_p2]
      intro v
      rw [hfilt_eq Finset.univ v, Finset.card_univ]
      exact hev
    have hodd_E : Odd (Fintype.card E) := Nat.not_even_iff_odd.mp hnot_even_card
    obtain ⟨m, hm⟩ := hodd_E
    have hpos_E : 0 < Fintype.card E := by omega
    have hne_E : Nonempty E := Fintype.card_pos_iff.mp hpos_E
    obtain ⟨e₁⟩ := hne_E
    have hcut_univ : cut ends ({u} : Set V) = Finset.univ := by
      unfold cut
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ⟨u, Set.mem_singleton u, w, fun h => huw (Set.mem_singleton_iff.mp h).symm, hends_eq e⟩
    have hadm_cut := hadm.2.2 ({u} : Set V) e₁ (by rw [hcut_univ]; exact Finset.mem_univ e₁)
    rw [hcut_univ, hp2 e₁] at hadm_cut
    have hsum_cut : (∑ f : E, p f) = 2 * (Fintype.card E : ℤ) := by
      simp_rw [hp2]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    rw [hsum_cut] at hadm_cut
    have hcard_ge3 : 3 ≤ Fintype.card E := by omega
    let C₁ : Finset E := Finset.univ.erase e₁
    have hC₁_card : C₁.card = Fintype.card E - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ e₁), Finset.card_univ]
    obtain ⟨e₂, he₂⟩ := Finset.card_pos.mp (by omega : 0 < C₁.card)
    have he₂_ne : e₁ ≠ e₂ := (Finset.mem_erase.mp he₂).1.symm
    let C₂ : Finset E := {e₁, e₂}
    have hC₁_even : IsEven ends C₁ := by
      intro v
      rw [hfilt_eq C₁ v, hC₁_card]
      exact ⟨m, by omega⟩
    have hC₂_even : IsEven ends C₂ := by
      intro v
      rw [hfilt_eq C₂ v, Finset.card_pair he₂_ne]
      exact ⟨1, rfl⟩
    have hcov : ∀ e : E, e ∈ C₁ ∨ e ∈ C₂ := by
      intro e
      by_cases he : e = e₁
      · exact Or.inr (by simp [C₂, he])
      · exact Or.inl (Finset.mem_erase.mpr ⟨he, Finset.mem_univ e⟩)
    exact four_flow_cdc V E ends p hp2 C₁ C₂ hC₁_even hC₂_even hcov

/-- Cycle Double Cover conjecture for cubic bridgeless loopless multigraphs on `3 ≤ |V|` with no `ℤ₂ × ℤ₂`-flow (snarks). -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (ends : E → Sym2 V),
    3 ≤ Fintype.card V → (∀ e, ¬ (ends e).IsDiag) →
    ∀ p : E → ℤ, Admissible ends p → (∀ e, Even (p e)) →
    ¬ IsEven ends (Finset.univ.filter fun e => p e = 2) → (∀ e, p e = 2) →
    ¬ (∃ C₁ C₂ : Finset E, IsEven ends C₁ ∧ IsEven ends C₂ ∧ ∀ e : E, e ∈ C₁ ∨ e ∈ C₂) →
    (∀ v : V, (Finset.univ.filter fun e => v ∈ ends e).card = 3) →
      ∃ L : Multiset (Finset E), (∀ C ∈ L, IsCycle ends C) ∧
        ∀ e, ((L.filter fun C => e ∈ C).card : ℤ) = p e

/-- Cycle Double Cover conjecture for non-cubic bridgeless loopless multigraphs on `3 ≤ |V|` with no `ℤ₂ × ℤ₂`-flow. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (ends : E → Sym2 V),
    3 ≤ Fintype.card V → (∀ e, ¬ (ends e).IsDiag) →
    ∀ p : E → ℤ, Admissible ends p → (∀ e, Even (p e)) →
    ¬ IsEven ends (Finset.univ.filter fun e => p e = 2) → (∀ e, p e = 2) →
    ¬ (∃ C₁ C₂ : Finset E, IsEven ends C₁ ∧ IsEven ends C₂ ∧ ∀ e : E, e ∈ C₁ ∨ e ∈ C₂) →
    ¬ (∀ v : V, (Finset.univ.filter fun e => v ∈ ends e).card = 3) →
      ∃ L : Multiset (Finset E), (∀ C ∈ L, IsCycle ends C) ∧
        ∀ e, ((L.filter fun C => e ∈ C).card : ℤ) = p e

theorem main : H1 → H2 → OMA.R_opg_faithful_cycle_covers_R1.H1 := by
  intro h1 h2 V E _ _ _ _ ends hndiag p hadm heven hnot_even hp2
  by_cases h4flow : ∃ C₁ C₂ : Finset E, IsEven ends C₁ ∧ IsEven ends C₂ ∧ ∀ e : E, e ∈ C₁ ∨ e ∈ C₂
  · rcases h4flow with ⟨C₁, C₂, hC₁, hC₂, hcov⟩
    exact four_flow_cdc V E ends p hp2 C₁ C₂ hC₁ hC₂ hcov
  · by_cases hV2 : Fintype.card V ≤ 2
    · exact card_le_two_cdc V E ends hndiag p hadm hnot_even hp2 hV2
    · have hV3 : 3 ≤ Fintype.card V := by omega
      by_cases hcub : ∀ v : V, (Finset.univ.filter fun e => v ∈ ends e).card = 3
      · exact h1 V E ends hV3 hndiag p hadm heven hnot_even hp2 h4flow hcub
      · exact h2 V E ends hV3 hndiag p hadm heven hnot_even hp2 h4flow hcub

end OMA.R_opg_faithful_cycle_covers_R1_H1_R1
