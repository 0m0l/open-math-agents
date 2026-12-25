import OMAStatements.S_mo_182266
import Mathlib

/-!
A cyclic subset is determined by membership at zero and by the residues where
membership changes on adding one. A difference set of order n has 2n such changes.
-/

open OMA.S_mo_182266 Finset

def shifted {v : ℕ} (D : Finset (ZMod v)) : Finset (ZMod v) :=
  D.map (Equiv.addRight (1 : ZMod v)).symm.toEmbedding

theorem mem_shifted {v : ℕ} (D : Finset (ZMod v)) (x : ZMod v) :
    x ∈ shifted D ↔ x + 1 ∈ D := by
  rw [shifted, mem_map_equiv, Equiv.symm_symm]
  rfl

theorem card_shifted {v : ℕ} (D : Finset (ZMod v)) :
    (shifted D).card = D.card := by
  simp [shifted]

def changes {v : ℕ} (D : Finset (ZMod v)) : Finset (ZMod v) :=
  (D \ shifted D) ∪ (shifted D \ D)

theorem mem_changes {v : ℕ} (D : Finset (ZMod v)) (x : ZMod v) :
    x ∈ changes D ↔ (x ∈ D ∧ x + 1 ∉ D) ∨ (x + 1 ∈ D ∧ x ∉ D) := by
  simp only [changes, mem_union, mem_sdiff, mem_shifted]

theorem card_changes {v n : ℕ} [NeZero v] [Fact (1 < v)]
    {D : Finset (ZMod v)} (hD : D ∈ ofOrder v n) : (changes D).card = 2 * n := by
  simp only [ofOrder, mem_filter, mem_univ, true_and] at hD
  have hfilter : D ∩ shifted D = D.filter (fun a => a + 1 ∈ D) := by
    ext a
    simp only [mem_inter, mem_filter, mem_shifted]
  have hinter : (D ∩ shifted D).card = D.card - n := by
    simpa only [hfilter, differenceCount] using hD.2 1 one_ne_zero
  have hdisjoint : Disjoint (D \ shifted D) (shifted D \ D) := by
    rw [disjoint_left]
    intro x hx hy
    exact (mem_sdiff.mp hy).2 (mem_sdiff.mp hx).1
  rw [changes, card_union_of_disjoint hdisjoint]
  have hleft := card_sdiff_add_card_inter D (shifted D)
  have hright := card_sdiff_add_card_inter (shifted D) D
  rw [hinter] at hleft
  rw [inter_comm (shifted D) D, hinter, card_shifted] at hright
  have horder := hD.1
  omega

def code {v : ℕ} (D : Finset (ZMod v)) : Bool × Finset (ZMod v) :=
  (decide ((0 : ZMod v) ∈ D), changes D)

theorem code_injective {v : ℕ} [NeZero v] :
    Function.Injective (code (v := v)) := by
  intro D E heq
  have hfirst : decide ((0 : ZMod v) ∈ D) = decide ((0 : ZMod v) ∈ E) :=
    congrArg Prod.fst heq
  have hsecond : changes D = changes E := congrArg Prod.snd heq
  have hzero := decide_eq_decide.mp hfirst
  have hmem (m : ℕ) : (m : ZMod v) ∈ D ↔ (m : ZMod v) ∈ E := by
    induction m with
    | zero =>
      simpa only [Nat.cast_zero] using hzero
    | succ m ih =>
      have hchange : (m : ZMod v) ∈ changes D ↔ (m : ZMod v) ∈ changes E := by
        rw [hsecond]
      simp only [mem_changes] at hchange
      rw [Nat.cast_succ]
      tauto
  ext x
  simpa only [ZMod.natCast_zmod_val] using hmem x.val

theorem count_bound (v n : ℕ) [NeZero v] :
    (ofOrder v n).card ≤ if v = 1 then 2 else 2 * v.choose (2 * n) := by
  by_cases hv : v = 1
  · subst v
    rw [if_pos rfl]
    calc
      (ofOrder 1 n).card ≤ Fintype.card (Finset (ZMod 1)) := card_le_univ _
      _ = 2 := by simp [Fintype.card_finset, ZMod.card]
  · rw [if_neg hv]
    have hpos : v ≠ 0 := NeZero.ne v
    letI : Fact (1 < v) := ⟨by omega⟩
    let target : Finset (Bool × Finset (ZMod v)) :=
      univ ×ˢ (univ.powersetCard (2 * n))
    have hle : (ofOrder v n).card ≤ target.card := by
      apply card_le_card_of_injOn code
      · intro D hD
        change code D ∈ target
        simp only [target, mem_product, mem_univ, true_and,
          mem_powersetCard_univ]
        exact card_changes hD
      · intro D _ E _ heq
        exact code_injective heq
    refine hle.trans_eq ?_
    simp [target, card_product, card_powersetCard, ZMod.card]

theorem OMA.solution : type_of% @OMA.S_mo_182266.main := count_bound
