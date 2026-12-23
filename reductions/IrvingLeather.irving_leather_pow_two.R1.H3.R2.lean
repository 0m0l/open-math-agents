import OMAReductions.R_IrvingLeather_irving_leather_pow_two_R1
import Mathlib

/-!
Profiles with at most two attainable partners per man have at most
2 to the floor of half the market size stable matchings. The remaining
cases distinguish profiles with maximum attainable degree three and
profiles with an attainable degree of at least four.
-/

namespace OMA.R_IrvingLeather_irving_leather_pow_two_R1_H3_R2


namespace BinaryAdmissible

open Finset Equiv

variable {α : Type*} [Fintype α] [DecidableEq α]

private def Admissible (A : α → Finset α) (σ : Perm α) : Prop := ∀ a, σ a ∈ A a

private instance (A : α → Finset α) (σ : Perm α) : Decidable (Admissible A σ) :=
  inferInstanceAs (Decidable (∀ a, σ a ∈ A a))

private theorem agree_on_moves (A : α → Finset α) (hid : ∀ a, a ∈ A a)
    (hcard : ∀ a, (A a).card ≤ 2) {σ τ : Perm α}
    (hσ : Admissible A σ) (hτ : Admissible A τ)
    {a : α} (hmσ : a ∈ σ.support) (hmτ : a ∈ τ.support) : σ a = τ a := by
  by_contra h
  have h₁ : σ a ≠ a := Perm.mem_support.mp hmσ
  have h₂ : τ a ≠ a := Perm.mem_support.mp hmτ
  have hsub : ({a, σ a, τ a} : Finset α) ⊆ A a := by
    intro b hb
    simp only [mem_insert, mem_singleton] at hb
    rcases hb with e | e | e
    · exact e.symm ▸ hid a
    · exact e.symm ▸ hσ a
    · exact e.symm ▸ hτ a
  have hc := Finset.card_le_card hsub
  simp [Ne.symm h₁, Ne.symm h₂, h] at hc
  have hb := hcard a
  omega

private theorem disjoint_cross_values {σ τ : Perm α}
    (h : ∀ a ∈ σ.support ∩ τ.support, σ a = τ a)
    {a b : α} (ha : a ∈ σ.support) (hb : b ∉ σ.support) :
    σ a ≠ τ b := by
  let I := σ.support ∩ τ.support
  have hmap : I.image σ ⊆ I := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
    rcases Finset.mem_inter.mp hc with ⟨hcs, hct⟩
    exact Finset.mem_inter.mpr ⟨Perm.apply_mem_support.mpr hcs,
      (h c hc).symm ▸ Perm.apply_mem_support.mpr hct⟩
  have himage : I.image σ = I :=
    Finset.eq_of_subset_of_card_le hmap
      (by rw [Finset.card_image_of_injective _ σ.injective])
  intro eq
  have hs : σ a ∈ σ.support := Perm.apply_mem_support.mpr ha
  have ht : b ∈ τ.support := by
    by_contra hfixed
    have hfix : τ b = b := by simpa [Perm.mem_support] using hfixed
    exact hb ((eq.trans hfix) ▸ hs)
  have hI : σ a ∈ I :=
    Finset.mem_inter.mpr ⟨hs, eq.symm ▸ Perm.apply_mem_support.mpr ht⟩
  obtain ⟨c, hc, hca⟩ := Finset.mem_image.mp (himage.symm ▸ hI)
  have hbc : c = b := τ.injective ((h c hc).symm.trans (hca.trans eq))
  exact hb (hbc ▸ (Finset.mem_inter.mp hc).1)

/-- Two admissible supports can be united without leaving the per-row constraints. -/
theorem union_admissible_support (A : α → Finset α)
    (hid : ∀ a, a ∈ A a) (hcard : ∀ a, (A a).card ≤ 2)
    {σ τ : Perm α} (hσ : Admissible A σ) (hτ : Admissible A τ) :
    ∃ ρ : Perm α, Admissible A ρ ∧ ρ.support = σ.support ∪ τ.support := by
  have ha : ∀ a ∈ σ.support ∩ τ.support, σ a = τ a := by
    intro a ha
    exact agree_on_moves A hid hcard hσ hτ (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp ha).2
  let f (a : α) := if a ∈ σ.support then σ a else τ a
  have hinj : Function.Injective f := by
    intro a b e
    by_cases ha' : a ∈ σ.support <;> by_cases hb' : b ∈ σ.support
    · exact σ.injective (by simpa only [f, if_pos ha', if_pos hb'] using e)
    · exact False.elim (disjoint_cross_values ha ha' hb'
        (by simpa only [f, if_pos ha', if_neg hb'] using e))
    · exact False.elim (disjoint_cross_values ha hb' ha'
        (by simpa only [f, if_neg ha', if_pos hb'] using e.symm))
    · exact τ.injective (by simpa only [f, if_neg ha', if_neg hb'] using e)
  let ρ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  refine ⟨ρ, ?_, ?_⟩
  · intro a
    change f a ∈ A a
    by_cases h : a ∈ σ.support
    · simpa only [f, if_pos h] using hσ a
    · simpa only [f, if_neg h] using hτ a
  · ext a
    simp only [Perm.mem_support, Finset.mem_union]
    change f a ≠ a ↔ σ a ≠ a ∨ τ a ≠ a
    by_cases h : a ∈ σ.support
    · simp [f, Perm.mem_support.mp h]
    · have hh : σ a = a := by simpa [Perm.mem_support] using h
      simp [f, hh]

/-- All binary-admissible permutations are restrictions of one permutation
to subsets of its support. -/
theorem exists_max_support (A : α → Finset α)
    (hid : ∀ a, a ∈ A a) (hcard : ∀ a, (A a).card ≤ 2) :
    ∃ ρ : Perm α, Admissible A ρ ∧
      ∀ σ : Perm α, Admissible A σ → σ.support ⊆ ρ.support ∧
        ∀ a, σ a = a ∨ σ a = ρ a := by
  classical
  let S := Finset.univ.filter (Admissible A)
  have hS : S.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => hid a⟩⟩
  obtain ⟨ρ, hρS, hmax⟩ := Finset.exists_max_image S (fun σ => σ.support.card) hS
  have hρ := (Finset.mem_filter.mp hρS).2
  refine ⟨ρ, hρ, fun σ hσ => ?_⟩
  obtain ⟨u, hu, huni⟩ := union_admissible_support A hid hcard hρ hσ
  have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
  have hle := hmax u huS
  rw [huni] at hle
  have heq := Finset.eq_of_subset_of_card_le (Finset.subset_union_left : ρ.support ⊆ ρ.support ∪ σ.support) hle
  have hsub : σ.support ⊆ ρ.support := heq ▸ Finset.subset_union_right
  refine ⟨hsub, fun a => ?_⟩
  by_cases hs : a ∈ σ.support
  · exact Or.inr (agree_on_moves A hid hcard hσ hρ hs (hsub hs))
  · exact Or.inl (by simpa [Perm.mem_support] using hs)


private theorem support_constant_on_cycles (ρ σ : Perm α)
    (hagree : ∀ a ∈ σ.support, σ a = ρ a) {a b : α} (h : ρ.SameCycle a b) :
    a ∈ σ.support ↔ b ∈ σ.support := by
  have step {a b : α} (hc : ρ.SameCycle a b) (ha : a ∈ σ.support) : b ∈ σ.support := by
    obtain ⟨i, hi⟩ := hc.exists_nat_pow_eq
    have hpow (j : ℕ) : (ρ ^ j) a ∈ σ.support := by
      induction j with
      | zero => simpa using ha
      | succ j ih =>
        simp only [pow_succ', Perm.mul_apply]
        rw [← hagree _ ih]
        exact Perm.apply_mem_support.mpr ih
    rw [← hi]
    exact hpow i
  exact ⟨step h, step h.symm⟩

/-- When each row allows the identity and at most one alternative, the
number of admissible permutations is at most 2 to the floor of half the size. -/
theorem card_le_pow_half [LinearOrder α] (A : α → Finset α)
    (hid : ∀ a, a ∈ A a) (hcard : ∀ a, (A a).card ≤ 2) :
    Fintype.card {σ : Perm α // Admissible A σ} ≤ 2 ^ (Fintype.card α / 2) := by
  classical
  obtain ⟨ρ, _, hρ⟩ := exists_max_support A hid hcard
  let R := ρ.support.filter fun a =>
    ∀ b ∈ ρ.support, ρ.SameCycle a b → a ≤ b
  have rep (a : α) (ha : a ∈ ρ.support) : ∃ b ∈ R, ρ.SameCycle a b := by
    let C := ρ.support.filter (ρ.SameCycle a)
    have hC : C.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, Perm.SameCycle.rfl⟩⟩
    obtain ⟨b, hbC, hmin⟩ := Finset.exists_min_image C id hC
    obtain ⟨hb, hcycle⟩ := Finset.mem_filter.mp hbC
    refine ⟨b, Finset.mem_filter.mpr ⟨hb, ?_⟩, hcycle⟩
    intro c hc hbc
    exact hmin c (Finset.mem_filter.mpr ⟨hc, hcycle.trans hbc⟩)
  have hdis : Disjoint R (R.image ρ) := by
    refine Finset.disjoint_left.mpr ?_
    intro b hb hb'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb'
    obtain ⟨has, ham⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbs, hbm⟩ := Finset.mem_filter.mp hb
    have hcycle : ρ.SameCycle a (ρ a) := Perm.SameCycle.rfl.apply_right
    have heq : ρ a = a := le_antisymm (hbm a has hcycle.symm) (ham (ρ a) hbs hcycle)
    exact (Perm.mem_support.mp has) heq
  have hcR : R.card ≤ Fintype.card α / 2 := by
    have hu := Finset.card_le_univ (R ∪ R.image ρ)
    rw [Finset.card_union_of_disjoint hdis, Finset.card_image_of_injective _ ρ.injective] at hu
    omega
  let f (σ : {σ : Perm α // Admissible A σ}) : {S // S ∈ R.powerset} :=
    ⟨R.filter fun a => a ∈ σ.val.support, Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
  have hf : Function.Injective f := by
    intro σ τ heq
    have hφ : (R.filter fun a => a ∈ σ.val.support) = R.filter fun a => a ∈ τ.val.support :=
      congrArg Subtype.val heq
    have hσ (a : α) (ha : a ∈ σ.val.support) : σ.val a = ρ a :=
      ((hρ σ.val σ.property).2 a).resolve_left (Perm.mem_support.mp ha)
    have hτ (a : α) (ha : a ∈ τ.val.support) : τ.val a = ρ a :=
      ((hρ τ.val τ.property).2 a).resolve_left (Perm.mem_support.mp ha)
    apply Subtype.ext
    apply Equiv.ext
    intro a
    by_cases ha : a ∈ ρ.support
    · obtain ⟨b, hbR, hcycle⟩ := rep a ha
      have hb : b ∈ σ.val.support ↔ b ∈ τ.val.support := by
        have v := Finset.ext_iff.mp hφ b
        simpa [hbR] using v
      have hac := (support_constant_on_cycles ρ σ.val hσ hcycle).trans
        (hb.trans (support_constant_on_cycles ρ τ.val hτ hcycle).symm)
      by_cases hm : a ∈ σ.val.support
      · exact (hσ a hm).trans (hτ a (hac.mp hm)).symm
      · have hn := mt hac.mpr hm
        have hs0 : σ.val a = a := by simpa [Perm.mem_support] using hm
        have ht0 : τ.val a = a := by simpa [Perm.mem_support] using hn
        exact hs0.trans ht0.symm
    · have hm := mt (fun h => (hρ σ.val σ.property).1 h) ha
      have hn := mt (fun h => (hρ τ.val τ.property).1 h) ha
      have hs0 : σ.val a = a := by simpa [Perm.mem_support] using hm
      have ht0 : τ.val a = a := by simpa [Perm.mem_support] using hn
      exact hs0.trans ht0.symm
  calc
    _ ≤ Fintype.card {S // S ∈ R.powerset} := Fintype.card_le_of_injective f hf
    _ = 2 ^ R.card := by rw [Fintype.card_coe, Finset.card_powerset]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hcR


/-- The same bound holds without the identity assumption, by choosing
any allowed permutation as the reference and relabeling the columns. -/
theorem card_le_pow_half_of_rows [LinearOrder α] (A : α → Finset α)
    (hcard : ∀ a, (A a).card ≤ 2) :
    Fintype.card {σ : Perm α // Admissible A σ} ≤ 2 ^ (Fintype.card α / 2) := by
  classical
  by_cases h : Nonempty {σ : Perm α // Admissible A σ}
  · obtain ⟨ref, href⟩ := Classical.choice h
    let B (a : α) := (A a).map ref.symm.toEmbedding
    have hid (a : α) : a ∈ B a :=
      Finset.mem_map.mpr ⟨ref a, href a, ref.symm_apply_apply a⟩
    have hB (a : α) : (B a).card ≤ 2 := by
      simpa only [B, Finset.card_map] using hcard a
    let f (σ : {σ : Perm α // Admissible A σ}) : {τ : Perm α // Admissible B τ} :=
      ⟨σ.val.trans ref.symm, fun a => Finset.mem_map.mpr ⟨σ.val a, σ.property a, rfl⟩⟩
    have hf : Function.Injective f := by
      intro σ τ he
      apply Subtype.ext
      apply Equiv.ext
      intro a
      apply ref.symm.injective
      exact congrArg (fun t => t.val a) he
    exact (Fintype.card_le_of_injective f hf).trans (card_le_pow_half B hid hB)
  · have hz : Fintype.card {σ : Perm α // Admissible A σ} = 0 :=
      Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp h)
    rw [hz]
    exact Nat.zero_le _

theorem doubling_recurrence_lower (c : ℕ → ℕ) (h0 : c 0 = 1) (h1 : c 1 = 2)
    (hrec : ∀ k, c (k + 2) = 3 * c (k + 1) ^ 2 - 2 * c k ^ 4) (k : ℕ) :
    2 ^ (2 ^ k) ≤ c (k + 1) := by
  have hs (j : ℕ) : c j ^ 2 ≤ c (j + 1) := by
    induction j with
    | zero => simp [h0, h1]
    | succ j ih =>
      change c (j + 1) ^ 2 ≤ c (j + 2)
      have hp : c j ^ 4 ≤ c (j + 1) ^ 2 := by
        calc
          c j ^ 4 = (c j ^ 2) ^ 2 := by ring
          _ ≤ c (j + 1) ^ 2 := Nat.pow_le_pow_left ih 2
      rw [hrec]
      omega
  induction k with
  | zero => simp [h1]
  | succ k ih =>
    calc
      2 ^ (2 ^ (k + 1)) = (2 ^ (2 ^ k)) ^ 2 := by rw [pow_succ (2 : ℕ) k, pow_mul]
      _ ≤ c (k + 1) ^ 2 := Nat.pow_le_pow_left ih 2
      _ ≤ c (k + 2) := hs (k + 1)

end BinaryAdmissible


open Classical StableMarriage

/-- Every row has at most three attainable partners and some row has three. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ p : Profile (2 ^ k),
    (∀ m, (Finset.univ.filter fun w => ∃ μ : Matching (2 ^ k), IsStable p μ ∧ μ m = w).card ≤ 3) →
    (∃ m, (Finset.univ.filter fun w => ∃ μ : Matching (2 ^ k), IsStable p μ ∧ μ m = w).card = 3) →
    numStableMatchings p ≤ IrvingLeather.irvingLeatherCount k

/-- At least one row has four or more attainable partners. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ p : Profile (2 ^ k),
    (∃ m, 4 ≤ (Finset.univ.filter fun w => ∃ μ : Matching (2 ^ k), IsStable p μ ∧ μ m = w).card) →
    numStableMatchings p ≤ IrvingLeather.irvingLeatherCount k

theorem main : H1 → H2 → OMA.R_IrvingLeather_irving_leather_pow_two_R1.H3 := by
  intro h1 h2 k hk p
  classical
  let A (m : Fin (2 ^ k)) : Finset (Fin (2 ^ k)) :=
    Finset.univ.filter fun w => ∃ μ : Matching (2 ^ k), IsStable p μ ∧ μ m = w
  by_cases hA : ∀ m, (A m).card ≤ 2
  · have hle := BinaryAdmissible.card_le_pow_half_of_rows A hA
    let map (μ : {μ : Matching (2 ^ k) // IsStable p μ}) :=
      (⟨μ.val, fun m => Finset.mem_filter.mpr ⟨Finset.mem_univ _, μ.val, μ.property, rfl⟩⟩ :
        {ν : Equiv.Perm (Fin (2 ^ k)) // BinaryAdmissible.Admissible A ν})
    have hinj : Function.Injective map := by
      intro a b eq
      apply Subtype.ext
      exact congrArg (fun ν : {ν : Equiv.Perm (Fin (2 ^ k)) // BinaryAdmissible.Admissible A ν} => ν.val) eq
    have hnum : numStableMatchings p ≤ 2 ^ (Fintype.card (Fin (2 ^ k)) / 2) :=
      (Fintype.card_le_of_injective map hinj).trans hle
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 1 := ⟨k - 1, by omega⟩
    have hb := BinaryAdmissible.doubling_recurrence_lower IrvingLeather.irvingLeatherCount
      rfl rfl (fun _ => rfl) j
    have he : 2 ^ (j + 1) / 2 = 2 ^ j := by
      rw [pow_succ (2 : ℕ) j, Nat.mul_div_cancel _ (by decide : 0 < 2)]
    have hnum' : numStableMatchings p ≤ 2 ^ (2 ^ j) := by
      simpa only [Fintype.card_fin, he] using hnum
    exact hnum'.trans hb
  · by_cases hB : ∀ m, (A m).card ≤ 3
    · push Not at hA
      obtain ⟨m, hm⟩ := hA
      have hupper := hB m
      have hdegree : (A m).card = 3 := by omega
      exact h1 k hk p hB ⟨m, hdegree⟩
    · push Not at hB
      obtain ⟨m, hm⟩ := hB
      exact h2 k hk p ⟨m, hm⟩

end OMA.R_IrvingLeather_irving_leather_pow_two_R1_H3_R2
