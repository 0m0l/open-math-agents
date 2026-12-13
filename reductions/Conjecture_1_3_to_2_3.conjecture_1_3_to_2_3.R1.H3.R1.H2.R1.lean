import OMAReductions.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R1_H3_R1

-- Reduction Conjecture_1_3_to_2_3.conjecture_1_3_to_2_3.R1.H3.R1.H2.R1 of step Conjecture_1_3_to_2_3.conjecture_1_3_to_2_3.R1.H3.R1.H2
-- Credit: @danwahl

/-!
# Chain-Insertion Reduction for Rigid Fat Posets (1/3–2/3 Conjecture)

Formalizes the Chain-Insertion Criterion for arbitrary finite posets `P`:
for any vertex `v : P` and any chain `C ⊆ incomp(v)`, with `k = |incomp(v) \ C|` and
`t = |{u : P | u < v ∨ v < u}|`, if `3 * (k + 1) * (t + 1) ≤ |P|`, then `v` forms a
balanced pair in `[1/3, 2/3]` with some element `c ∈ C`.

Proof outline:
1. Deletion/insertion bijection `E(P) ≃ Σ τ ∈ E(P \ {v}), s_legal τ` giving
   `|E(P)| = ∑ τ ∈ E(P \ {v}), (g_d(τ) + 1)` where `g_d(τ)` is the central-gap occupancy.
2. Gap-transfer injection `Φ_{j, r}` shifting `r` units of occupancy from any outside gap `j ≠ d`
   into the central gap `d` while preserving the relative orders of `T = comp(v) \ {v}` and
   `I = incomp(v)`, proving `(t + 1) * |E(P)| ≥ |P| * |E(P \ {v})|`.
3. Per-gap slot bound showing every `C`-gap receives at most `k + 1` legal insertion slots per
   `τ ∈ E(P \ {v})`, so every gap has mass at most `(k + 1) * |E(P \ {v})| ≤ |E(P)| / 3`.
4. Discrete intermediate value argument along the chain `C`.

Eliminates all posets admitting a chain-insertable vertex from `R1.H3.R1.H2` and splits the
remaining posets into `H1` (has a 7-fat minimal element) and `H2` (all minimal elements are 6-thin).
-/

namespace OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R1_H3_R1_H2_R1

open Finset
open scoped Classical

private lemma ext_mem_Icc {α : Type*} [PartialOrder α] {σ : α →o ℕ}
    (hσ : Set.range σ = Set.Icc 1 (Nat.card α)) (a : α) :
    1 ≤ σ a ∧ σ a ≤ Nat.card α := by
  have h : σ a ∈ Set.Icc 1 (Nat.card α) := hσ ▸ ⟨a, rfl⟩
  exact h

private lemma ext_injective {α : Type*} [Finite α] [PartialOrder α] {σ : α →o ℕ}
    (hσ : Set.range σ = Set.Icc 1 (Nat.card α)) : Function.Injective σ := by
  haveI : Fintype α := Fintype.ofFinite α
  have himg : (Finset.univ.image σ : Finset ℕ) = Finset.Icc 1 (Fintype.card α) := by
    ext k
    have := Set.ext_iff.mp hσ k
    simpa [Nat.card_eq_fintype_card] using this
  have hcard : (Finset.univ.image σ : Finset ℕ).card = (Finset.univ : Finset α).card := by
    rw [himg]; simp
  simpa using Finset.card_image_iff.mp hcard

private lemma ext_finite {α : Type*} [Finite α] [PartialOrder α] :
    ({ξ : α →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card α)}).Finite := by
  apply Set.Finite.of_finite_image (f := fun σ : α →o ℕ => (σ : α → ℕ))
  · apply Set.Finite.subset (Set.Finite.pi (fun _ : α => Set.finite_Icc 1 (Nat.card α)))
    rintro _ ⟨σ, hσ, rfl⟩ x _
    exact ext_mem_Icc hσ x
  · intro a _ b _ h
    exact DFunLike.coe_injective h

private lemma ext_nonempty (α : Type*) [Finite α] [PartialOrder α] :
    ({ξ : α →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card α)}).Nonempty := by
  have : Finite (LinearExtension α) := inferInstanceAs (Finite α)
  haveI : Fintype (LinearExtension α) := Fintype.ofFinite (LinearExtension α)
  let e : LinearExtension α ≃o Fin (Fintype.card (LinearExtension α)) :=
    (Fintype.orderIsoFinOfCardEq (LinearExtension α) rfl).symm
  have hc : Nat.card α = Fintype.card (LinearExtension α) := by
    rw [← Nat.card_eq_fintype_card]; rfl
  refine ⟨⟨fun x => (e (toLinearExtension x) : ℕ) + 1, ?_⟩, ?_⟩
  · intro a b hab
    exact Nat.add_le_add_right (Fin.val_fin_le.mpr (e.monotone (toLinearExtension.monotone hab))) 1
  · show Set.range _ = _
    ext k
    simp only [Set.mem_range, Set.mem_Icc, hc]
    constructor
    · rintro ⟨a, rfl⟩
      have := (e (toLinearExtension a)).isLt
      change 1 ≤ (e (toLinearExtension a) : ℕ) + 1 ∧
        (e (toLinearExtension a) : ℕ) + 1 ≤ Fintype.card (LinearExtension α)
      omega
    · rintro ⟨hk1, hk2⟩
      have hlt : k - 1 < Fintype.card (LinearExtension α) := by omega
      refine ⟨(e.symm ⟨k - 1, hlt⟩ : LinearExtension α), ?_⟩
      change (e (e.symm ⟨k - 1, hlt⟩) : ℕ) + 1 = k
      rw [OrderIso.apply_symm_apply]
      dsimp only
      omega

private lemma chain_insertion_balanced {P : Type} [Finite P] [PartialOrder P]
    (v : P) (C : Set P)
    (hC_inc : ∀ c ∈ C, ¬ v ≤ c ∧ ¬ c ≤ v)
    (hC_chain : ∀ a ∈ C, ∀ b ∈ C, a ≤ b ∨ b ≤ a)
    (hcrit : 3 * (Set.ncard ({y : P | ¬ v ≤ y ∧ ¬ y ≤ v} \ C) + 1) *
      (Set.ncard {y : P | y < v ∨ v < y} + 1) ≤ Nat.card P)
    (Eset : Set (P →o ℕ))
    (hEset : ∀ σ, σ ∈ Eset ↔ Set.range σ = Set.Icc 1 (Nat.card P)) :
    ∃ x y : P, ({σ ∈ Eset | σ x < σ y}.ncard / Eset.ncard : ℚ) ∈ Set.Icc (1 / 3) (2 / 3) := by
  haveI : Fintype P := Fintype.ofFinite P
  have hEeq : Eset = {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)} := Set.ext hEset
  subst hEeq
  let n : ℕ := Nat.card P
  have hn_ft : n = Fintype.card P := Nat.card_eq_fintype_card
  let Q := {u : P // u ≠ v}
  haveI : Fintype Q := Fintype.ofFinite Q
  let q : ℕ := Nat.card Q
  have hnq : n = q + 1 := by
    rw [hn_ft, show q = Fintype.card Q from Nat.card_eq_fintype_card]
    have h1 : Fintype.card Q = (Finset.univ.erase v).card := by
      rw [Fintype.card_subtype]
      congr 1
      ext x
      simp [Finset.mem_erase]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
    have hpos : 0 < Fintype.card P := Fintype.card_pos_iff.mpr ⟨v⟩
    omega
  have hfinP : ({ξ : P →o ℕ | Set.range ξ = Set.Icc 1 n}).Finite := ext_finite
  have hfinQ : ({ξ : Q →o ℕ | Set.range ξ = Set.Icc 1 q}).Finite := ext_finite
  let E := hfinP.toFinset
  let EQ := hfinQ.toFinset
  have hmemE : ∀ σ, σ ∈ E ↔ Set.range σ = Set.Icc 1 n := fun σ => by simp [E]
  have hmemEQ : ∀ τ, τ ∈ EQ ↔ Set.range τ = Set.Icc 1 q := fun τ => by simp [EQ]
  have hEcard : ({ξ : P →o ℕ | Set.range ξ = Set.Icc 1 n}).ncard = E.card :=
    Set.ncard_eq_toFinset_card _ hfinP
  have hEpos : 0 < E.card := by
    rw [← hEcard]
    exact (Set.ncard_pos hfinP).mpr (ext_nonempty P)
  -- Partition Q into Pred, Succ, T = Pred ∪ Succ, I = Tᶜ
  let Pred : Finset Q := Finset.univ.filter fun u : Q => u.1 < v
  let Succ : Finset Q := Finset.univ.filter fun u : Q => v < u.1
  let T : Finset Q := Finset.univ.filter fun u : Q => u.1 < v ∨ v < u.1
  let I : Finset Q := Finset.univ.filter fun u : Q => ¬ v ≤ u.1 ∧ ¬ u.1 ≤ v
  have hTI_disj : Disjoint T I := by
    rw [Finset.disjoint_left]
    intro u hT hI
    have h1 := (Finset.mem_filter.mp hT).2
    have h2 := (Finset.mem_filter.mp hI).2
    rcases h1 with hlt | hgt
    · exact h2.2 hlt.le
    · exact h2.1 hgt.le
  have hTI_union : T ∪ I = Finset.univ := by
    ext u
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, T, I, Finset.mem_filter, true_and]
    by_cases h1 : u.1 ≤ v
    · exact Or.inl (Or.inl (lt_of_le_of_ne h1 u.2))
    · by_cases h2 : v ≤ u.1
      · exact Or.inl (Or.inr (lt_of_le_of_ne h2 u.2.symm))
      · exact Or.inr ⟨h2, h1⟩
  have hTI_card : T.card + I.card = q := by
    rw [← Finset.card_union_of_disjoint hTI_disj, hTI_union, Finset.card_univ, ← Nat.card_eq_fintype_card]
  have ht_eq : Set.ncard {y : P | y < v ∨ v < y} = T.card := by
    have hsub : {y : P | y < v ∨ v < y} = Subtype.val '' (T : Set Q) := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_image, Finset.mem_coe, T, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · intro hy
        have hne : y ≠ v := by rintro rfl; rcases hy with h | h <;> exact lt_irrefl _ h
        exact ⟨⟨y, hne⟩, hy, rfl⟩
      · rintro ⟨⟨y, _⟩, hy, rfl⟩
        exact hy
    rw [hsub, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
  let IC : Finset Q := I.filter fun u : Q => u.1 ∉ C
  have hk_eq : Set.ncard ({y : P | ¬ v ≤ y ∧ ¬ y ≤ v} \ C) = IC.card := by
    have hsub : {y : P | ¬ v ≤ y ∧ ¬ y ≤ v} \ C = Subtype.val '' (IC : Set Q) := by
      ext y
      simp only [Set.mem_diff, Set.mem_setOf_eq, Set.mem_image, Finset.mem_coe, IC, I,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨h1, h2⟩, hyC⟩
        have hne : y ≠ v := fun h => h1 (h ▸ le_rfl)
        exact ⟨⟨y, hne⟩, ⟨⟨h1, h2⟩, hyC⟩, rfl⟩
      · rintro ⟨⟨y, _⟩, ⟨⟨h1, h2⟩, hyC⟩, rfl⟩
        exact ⟨⟨h1, h2⟩, hyC⟩
    rw [hsub, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
  let t : ℕ := T.card
  let k : ℕ := IC.card
  have hcrit' : 3 * (k + 1) * (t + 1) ≤ n := by
    dsimp only [k, t, n]; rw [← hk_eq, ← ht_eq]; exact hcrit
  -- Step 1: Legal insertion slots s_legal τ and bijection E ≃ EQ.sigma s_legal
  let s_legal : (Q →o ℕ) → Finset ℕ := fun τ =>
    (Finset.Icc 1 n).filter fun r => (∀ u : Q, u.1 < v → τ u < r) ∧ (∀ u : Q, v < u.1 → r ≤ τ u)
  let del : (P →o ℕ) → (Q →o ℕ) := fun σ =>
    ⟨fun u => if σ u.1 < σ v then σ u.1 else σ u.1 - 1, by
      intro u₁ u₂ hu
      have hle : σ u₁.1 ≤ σ u₂.1 := σ.monotone hu
      dsimp only
      split_ifs with h1 h2 h2
      · exact hle
      · omega
      · omega
      · omega⟩
  have hdel_mem : ∀ σ ∈ E, del σ ∈ EQ ∧ σ v ∈ s_legal (del σ) := by
    intro σ hσ
    have hσr := (hmemE σ).mp hσ
    have hinj := ext_injective hσr
    have hv_icc := ext_mem_Icc hσr v
    have hdel_range : Set.range (del σ) = Set.Icc 1 q := by
      ext m
      simp only [Set.mem_range, Set.mem_Icc]
      constructor
      · rintro ⟨u, rfl⟩
        have hu_icc := ext_mem_Icc hσr u.1
        have hne : σ u.1 ≠ σ v := fun h => u.2 (hinj h)
        change 1 ≤ (if σ u.1 < σ v then σ u.1 else σ u.1 - 1) ∧
          (if σ u.1 < σ v then σ u.1 else σ u.1 - 1) ≤ q
        split_ifs <;> omega
      · rintro ⟨hm1, hmq⟩
        by_cases hlt : m < σ v
        · have hmem : m ∈ Set.range σ := by rw [hσr]; exact ⟨hm1, by omega⟩
          rcases hmem with ⟨x, hx⟩
          have hne : x ≠ v := fun h => by rw [h] at hx; omega
          refine ⟨⟨x, hne⟩, ?_⟩
          change (if σ x < σ v then σ x else σ x - 1) = m
          rw [if_pos (by omega), hx]
        · have hmem : m + 1 ∈ Set.range σ := by rw [hσr]; exact ⟨by omega, by omega⟩
          rcases hmem with ⟨x, hx⟩
          have hne : x ≠ v := fun h => by rw [h] at hx; omega
          refine ⟨⟨x, hne⟩, ?_⟩
          change (if σ x < σ v then σ x else σ x - 1) = m
          rw [if_neg (by omega)]; omega
    refine ⟨(hmemEQ _).mpr hdel_range, ?_⟩
    simp only [s_legal, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨hv_icc, fun u hu => ?_, fun u hu => ?_⟩
    · have hlt : σ u.1 < σ v := lt_of_le_of_ne (σ.monotone hu.le) (fun h => u.2 (hinj h))
      change (if σ u.1 < σ v then σ u.1 else σ u.1 - 1) < σ v
      rw [if_pos hlt]; exact hlt
    · have hgt : σ v < σ u.1 := lt_of_le_of_ne (σ.monotone hu.le) (fun h => u.2.symm (hinj h))
      change σ v ≤ (if σ u.1 < σ v then σ u.1 else σ u.1 - 1)
      rw [if_neg (not_lt_of_gt hgt)]; omega
  let ins : (Q →o ℕ) → ℕ → P → ℕ := fun τ r x =>
    if hx : x = v then r else if τ ⟨x, hx⟩ < r then τ ⟨x, hx⟩ else τ ⟨x, hx⟩ + 1
  have hins_mono : ∀ τ ∈ EQ, ∀ r ∈ s_legal τ, Monotone (ins τ r) := by
    intro τ _ r hr x y hxy
    have hr' := (Finset.mem_filter.mp hr).2
    dsimp only [ins]
    by_cases hx : x = v <;> by_cases hy : y = v
    · simp [hx, hy]
    · subst x
      have hlt : v < y := lt_of_le_of_ne hxy (Ne.symm hy)
      have hle := hr'.2 ⟨y, hy⟩ hlt
      simp only [↓reduceDIte, hy, not_lt_of_ge hle, ↓reduceIte]
      omega
    · subst y
      have hlt : x < v := lt_of_le_of_ne hxy hx
      have hlt' := hr'.1 ⟨x, hx⟩ hlt
      simp only [hx, ↓reduceDIte, hlt', ↓reduceIte]
      omega
    · simp only [hx, hy, ↓reduceDIte]
      have hle : τ ⟨x, hx⟩ ≤ τ ⟨y, hy⟩ := τ.monotone hxy
      split_ifs <;> omega
  have hins_range : ∀ τ ∈ EQ, ∀ r ∈ s_legal τ, Set.range (ins τ r) = Set.Icc 1 n := by
    intro τ hτ r hr
    have hτr := (hmemEQ τ).mp hτ
    have hr_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1
    ext m
    simp only [Set.mem_range, Set.mem_Icc]
    constructor
    · rintro ⟨x, rfl⟩
      dsimp only [ins]
      by_cases hx : x = v
      · simp only [hx, ↓reduceDIte]; exact hr_icc
      · simp only [hx, ↓reduceDIte]
        have hu := ext_mem_Icc hτr ⟨x, hx⟩
        split_ifs <;> omega
    · rintro ⟨hm1, hmn⟩
      by_cases hmr : m = r
      · exact ⟨v, by simp [ins, hmr]⟩
      · by_cases hlt : m < r
        · have hmem : m ∈ Set.range τ := by rw [hτr]; exact ⟨hm1, by omega⟩
          rcases hmem with ⟨⟨u, hu_ne⟩, hu⟩
          refine ⟨u, ?_⟩
          simp only [ins, hu_ne, ↓reduceDIte, hu, hlt, ↓reduceIte]
        · have hmem : m - 1 ∈ Set.range τ := by rw [hτr]; exact ⟨by omega, by omega⟩
          rcases hmem with ⟨⟨u, hu_ne⟩, hu⟩
          refine ⟨u, ?_⟩
          simp only [ins, hu_ne, ↓reduceDIte, hu, show ¬ m - 1 < r by omega, ↓reduceIte]
          omega
  have hdel_ins : ∀ τ (hτ : τ ∈ EQ) r (hr : r ∈ s_legal τ),
      del ⟨ins τ r, hins_mono τ hτ r hr⟩ = τ ∧ ins τ r v = r := by
    intro τ _ r _
    refine ⟨?_, by simp [ins]⟩
    ext ⟨u, hu⟩
    change (if ins τ r u < ins τ r v then ins τ r u else ins τ r u - 1) = τ ⟨u, hu⟩
    simp only [ins, hu, ↓reduceDIte]
    split_ifs <;> omega
  have hins_del : ∀ σ ∈ E, ∀ x : P, ins (del σ) (σ v) x = σ x := by
    intro σ hσ x
    have hinj := ext_injective ((hmemE σ).mp hσ)
    dsimp only [ins]
    by_cases hx : x = v
    · simp [hx]
    · simp only [hx, ↓reduceDIte]
      have hne : σ x ≠ σ v := fun h => hx (hinj h)
      change (if (if σ x < σ v then σ x else σ x - 1) < σ v then
        (if σ x < σ v then σ x else σ x - 1) else (if σ x < σ v then σ x else σ x - 1) + 1) = σ x
      by_cases hlt : σ x < σ v
      · simp [hlt]
      · have hgt : σ v < σ x := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
        simp only [hlt, ↓reduceIte]
        split_ifs <;> omega
  have hE_eq_sum : E.card = ∑ τ ∈ EQ, (s_legal τ).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun σ _ => ⟨del σ, σ v⟩) ?_ ?_ ?_
    · intro σ hσ
      have h := hdel_mem σ hσ
      exact Finset.mem_sigma.mpr h
    · intro σ₁ h₁ σ₂ h₂ heq
      have hdel_eq : del σ₁ = del σ₂ := congrArg Sigma.fst heq
      have hv_eq : σ₁ v = σ₂ v := congrArg Sigma.snd heq
      ext x
      rw [← hins_del σ₁ h₁ x, ← hins_del σ₂ h₂ x, hdel_eq, hv_eq]
    · intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨hτ, hr⟩
      refine ⟨⟨ins p.1 p.2, hins_mono p.1 hτ p.2 hr⟩, (hmemE _).mpr (hins_range p.1 hτ p.2 hr), ?_⟩
      have h := hdel_ins p.1 hτ p.2 hr
      exact Sigma.ext h.1 (heq_of_eq h.2)
  -- Step 2: Central gap g_d(τ) + 1 = (s_legal τ).card, and gap-transfer injection
  let d : ℕ := Pred.card
  have hd_le_t : d ≤ t := Finset.card_le_card (fun u hu =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (Finset.mem_filter.mp hu).2⟩)
  let gap : (Q →o ℕ) → Q → ℕ := fun τ u => (T.filter fun x => τ x < τ u).card
  let g : (Q →o ℕ) → ℕ → ℕ := fun τ j => (I.filter fun u => gap τ u = j).card
  have hgap_le_t : ∀ τ u, gap τ u ≤ t := fun τ u => Finset.card_le_card (Finset.filter_subset _ T)
  have hPred_lt_Succ : ∀ τ ∈ EQ, ∀ p ∈ Pred, ∀ w ∈ Succ, τ p < τ w := by
    intro τ hτ p hp w hw
    have hpv : p.1 < v := (Finset.mem_filter.mp hp).2
    have hvw : v < w.1 := (Finset.mem_filter.mp hw).2
    have hpw : p < w := Subtype.mk_lt_mk.mpr (lt_trans hpv hvw)
    exact lt_of_le_of_ne (τ.monotone hpw.le) (fun h => hpw.ne (ext_injective ((hmemEQ τ).mp hτ) h))
  have hs_legal_card : ∀ τ ∈ EQ, (s_legal τ).card = g τ d + 1 := by
    intro τ hτ
    have hτr := (hmemEQ τ).mp hτ
    have hinj := ext_injective hτr
    let a : ℕ := Pred.sup τ
    let b : ℕ := if h : Succ.Nonempty then Succ.inf' h τ else q + 1
    have ha_le : ∀ p ∈ Pred, τ p ≤ a := fun p hp => Finset.le_sup (f := τ) hp
    have hb_le : ∀ w ∈ Succ, b ≤ τ w := by
      intro w hw
      dsimp only [b]
      rw [dif_pos ⟨w, hw⟩]
      exact Finset.inf'_le τ hw
    have hab : a < b := by
      by_cases hP : Pred.Nonempty
      · obtain ⟨p, hp, hpa⟩ := Finset.exists_mem_eq_sup Pred hP τ
        rw [show a = τ p from hpa]
        by_cases hS : Succ.Nonempty
        · dsimp only [b]; rw [dif_pos hS]
          exact (Finset.lt_inf'_iff hS).mpr fun w hw => hPred_lt_Succ τ hτ p hp w hw
        · dsimp only [b]; rw [dif_neg hS]
          have := ext_mem_Icc hτr p; omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hP
        have ha0 : a = 0 := by simp [a, hP]
        rw [ha0]
        by_cases hS : Succ.Nonempty
        · dsimp only [b]; rw [dif_pos hS]
          exact (Finset.lt_inf'_iff hS).mpr fun w _ => (ext_mem_Icc hτr w).1
        · dsimp only [b]; rw [dif_neg hS]; omega
    have hb_le_n : b ≤ n := by
      dsimp only [b]
      split_ifs with hS
      · rcases hS with ⟨w, hw⟩
        have h1 : Succ.inf' ⟨w, hw⟩ τ ≤ τ w := Finset.inf'_le τ hw
        have h2 := ext_mem_Icc hτr w
        omega
      · omega
    have hs_eq_Ioc : s_legal τ = Finset.Ioc a b := by
      ext r
      simp only [s_legal, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨_, _⟩, h1, h2⟩
        refine ⟨?_, ?_⟩
        · by_cases hP : Pred.Nonempty
          · obtain ⟨p, hp, hpa⟩ := Finset.exists_mem_eq_sup Pred hP τ
            rw [show a = τ p from hpa]
            exact h1 p (Finset.mem_filter.mp hp).2
          · rw [Finset.not_nonempty_iff_eq_empty] at hP
            have : a = 0 := by simp [a, hP]
            omega
        · by_cases hS : Succ.Nonempty
          · dsimp only [b]; rw [dif_pos hS]
            exact (Finset.le_inf'_iff hS τ).mpr fun w hw => h2 w (Finset.mem_filter.mp hw).2
          · dsimp only [b]; rw [dif_neg hS]; omega
      · rintro ⟨har, hrb⟩
        exact ⟨⟨by omega, by omega⟩,
          fun p hp => lt_of_le_of_lt (ha_le p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)) har,
          fun w hw => le_trans hrb (hb_le w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩))⟩
    rw [hs_eq_Ioc, Nat.card_Ioc]
    have hgd_eq : g τ d = (Finset.Ioo a b).card := by
      dsimp only [g]
      refine Finset.card_bij (fun u _ => τ u) ?_ ?_ ?_
      · intro u hu
        have huI : u ∈ I := (Finset.mem_filter.mp hu).1
        have hgap : gap τ u = d := (Finset.mem_filter.mp hu).2
        have hPred_sub : Pred ⊆ T.filter fun x => τ x < τ u := by
          by_contra hnsub
          rw [Finset.not_subset] at hnsub
          obtain ⟨p₀, hp₀, hp₀_nmem⟩ := hnsub
          have hp₀_ge : τ u ≤ τ p₀ := not_lt.mp fun hlt =>
            hp₀_nmem (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (Finset.mem_filter.mp hp₀).2⟩, hlt⟩)
          have hsub_erase : (T.filter fun x => τ x < τ u) ⊆ Pred.erase p₀ := by
            intro x hx
            have hxT : x ∈ T := (Finset.mem_filter.mp hx).1
            have hxu : τ x < τ u := (Finset.mem_filter.mp hx).2
            rcases (Finset.mem_filter.mp hxT).2 with hlt | hgt
            · refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
              intro hxeq; rw [hxeq] at hxu; omega
            · have := hPred_lt_Succ τ hτ p₀ hp₀ x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
              omega
          have hcard := Finset.card_le_card hsub_erase
          rw [Finset.card_erase_of_mem hp₀] at hcard
          have hpos : 0 < Pred.card := Finset.card_pos.mpr ⟨p₀, hp₀⟩
          dsimp only [gap, d] at hgap
          omega
        have hfilt_eq : (T.filter fun x => τ x < τ u) = Pred :=
          (Finset.eq_of_subset_of_card_le hPred_sub (by dsimp only [gap, d] at hgap; omega)).symm
        refine Finset.mem_Ioo.mpr ⟨?_, ?_⟩
        · by_cases hP : Pred.Nonempty
          · obtain ⟨p, hp, hpa⟩ := Finset.exists_mem_eq_sup Pred hP τ
            rw [show a = τ p from hpa]
            have : p ∈ T.filter fun x => τ x < τ u := hfilt_eq ▸ hp
            exact (Finset.mem_filter.mp this).2
          · rw [Finset.not_nonempty_iff_eq_empty] at hP
            have : a = 0 := by simp [a, hP]
            have := ext_mem_Icc hτr u
            omega
        · by_cases hS : Succ.Nonempty
          · dsimp only [b]; rw [dif_pos hS]
            refine (Finset.lt_inf'_iff hS).mpr fun w hw => ?_
            by_contra hge
            push Not at hge
            have hne : w ≠ u := by
              intro h; rw [h] at hw
              exact (Finset.mem_filter.mp huI).2.1 (Finset.mem_filter.mp hw).2.le
            have hlt : τ w < τ u := lt_of_le_of_ne hge (fun h => hne (hinj h))
            have hw_in : w ∈ T.filter fun x => τ x < τ u :=
              Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Finset.mem_filter.mp hw).2⟩, hlt⟩
            rw [hfilt_eq] at hw_in
            exact lt_asymm (Finset.mem_filter.mp hw_in).2 (Finset.mem_filter.mp hw).2
          · dsimp only [b]; rw [dif_neg hS]
            have := ext_mem_Icc hτr u; omega
      · intro u₁ _ u₂ _ heq; exact hinj heq
      · intro m hm
        rcases Finset.mem_Ioo.mp hm with ⟨ham, hmb⟩
        have hm_range : m ∈ Set.range τ := by rw [hτr]; exact ⟨by omega, by omega⟩
        rcases hm_range with ⟨u, rfl⟩
        have huI : u ∈ I := by
          have h1 : u ∉ T := by
            intro huT
            rcases (Finset.mem_filter.mp huT).2 with hlt | hgt
            · have := ha_le u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩); omega
            · have := hb_le u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩); omega
          have := hTI_union
          have hu_uni : u ∈ T ∪ I := by rw [hTI_union]; exact Finset.mem_univ u
          exact (Finset.mem_union.mp hu_uni).resolve_left h1
        have hfilt_eq : (T.filter fun x => τ x < τ u) = Pred := by
          ext x
          simp only [Finset.mem_filter, T, Pred, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hlt | hgt, hxu⟩
            · exact hlt
            · have := hb_le x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩); omega
          · intro hlt
            exact ⟨Or.inl hlt, lt_of_le_of_lt (ha_le x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)) ham⟩
        exact ⟨u, Finset.mem_filter.mpr ⟨huI, by dsimp only [gap, d]; rw [hfilt_eq]⟩, rfl⟩
    rw [hgd_eq, Nat.card_Ioo]
    omega
  -- Gap-transfer injection: for every j ≤ t, ∑ τ ∈ EQ, g τ j ≤ ∑ τ ∈ EQ, g τ d
  let idxT : (Q →o ℕ) → Q → ℕ := fun τ x => (T.filter fun y => τ y < τ x).card
  let idxI : (Q →o ℕ) → Q → ℕ := fun τ u => (I.filter fun w => τ w < τ u).card
  have hrank_decomp : ∀ τ ∈ EQ, ∀ x : Q,
      (T.filter fun y => τ y < τ x).card + (I.filter fun w => τ w < τ x).card = τ x - 1 := by
    intro τ hτ x
    have hτr := (hmemEQ τ).mp hτ
    have hinj := ext_injective hτr
    have hdisj : Disjoint (T.filter fun y => τ y < τ x) (I.filter fun w => τ w < τ x) :=
      Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hTI_disj
    rw [← Finset.card_union_of_disjoint hdisj, ← Finset.filter_union, hTI_union]
    have himg : ((Finset.univ.filter fun y : Q => τ y < τ x).image τ) = Finset.Ico 1 (τ x) := by
      ext m
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨(ext_mem_Icc hτr y).1, hy⟩
      · rintro ⟨hm1, hmx⟩
        have hmem : m ∈ Set.range τ := by
          rw [hτr]; exact ⟨hm1, le_trans (le_of_lt hmx) (ext_mem_Icc hτr x).2⟩
        rcases hmem with ⟨y, rfl⟩; exact ⟨y, hmx, rfl⟩
    rw [← Finset.card_image_of_injective _ hinj, himg, Nat.card_Ico]
  have hPred_iff_idxT : ∀ τ ∈ EQ, ∀ x ∈ T, x ∈ Pred ↔ idxT τ x < d := by
    intro τ hτ x hxT
    have hinj := ext_injective ((hmemEQ τ).mp hτ)
    constructor
    · intro hxP
      have hsub : (T.filter fun y => τ y < τ x) ⊆ Pred.erase x := by
        intro y hy
        have hyT : y ∈ T := (Finset.mem_filter.mp hy).1
        have hyx : τ y < τ x := (Finset.mem_filter.mp hy).2
        rcases (Finset.mem_filter.mp hyT).2 with hlt | hgt
        · exact Finset.mem_erase.mpr ⟨fun h => by rw [h] at hyx; exact lt_irrefl _ hyx,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
        · have := hPred_lt_Succ τ hτ x hxP y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
          omega
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hxP] at hle
      have hpos : 0 < Pred.card := Finset.card_pos.mpr ⟨x, hxP⟩
      dsimp only [idxT, d]; omega
    · intro hlt
      by_contra hxP
      have hxS : x ∈ Succ := by
        rcases (Finset.mem_filter.mp hxT).2 with h1 | h2
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩ : x ∈ Pred) hxP
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
      have hsub : Pred ⊆ T.filter fun y => τ y < τ x := fun p hp =>
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (Finset.mem_filter.mp hp).2⟩,
          hPred_lt_Succ τ hτ p hp x hxS⟩
      have := Finset.card_le_card hsub
      dsimp only [idxT, d] at hlt; omega
  have hgap_sum_le : ∀ j ≤ t, ∑ τ ∈ EQ, g τ j ≤ ∑ τ ∈ EQ, g τ d := by
    intro j hj
    by_cases hjd : j = d
    · rw [hjd]
    · -- Express sum as sum over r in Icc 1 I.card of #{τ | r ≤ g τ j}
      have hsum_layer : ∀ m : ℕ, ∑ τ ∈ EQ, g τ m =
          ∑ r ∈ Finset.Icc 1 I.card, (EQ.filter fun τ => r ≤ g τ m).card := by
        intro m
        have h1 : ∀ τ ∈ EQ, g τ m = ∑ r ∈ Finset.Icc 1 I.card, if r ≤ g τ m then 1 else 0 := by
          intro τ _
          have hle : g τ m ≤ I.card := Finset.card_le_card (Finset.filter_subset _ I)
          rw [Finset.sum_boole, Nat.cast_id]
          have hfilt : (Finset.Icc 1 I.card).filter (fun r => r ≤ g τ m) = Finset.Icc 1 (g τ m) := by
            ext r; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
          rw [hfilt, Nat.card_Icc]; omega
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_boole, Nat.cast_id]
      rw [hsum_layer j, hsum_layer d]
      refine Finset.sum_le_sum fun r hr => ?_
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      -- Helper to rebuild a linear extension from shifted T-ranks newT
      have hbuild : ∀ (τ : Q →o ℕ) (hτ : τ ∈ EQ) (newT : Q → ℕ)
          (hnew_icc : ∀ x ∈ T, 1 ≤ newT x ∧ newT x ≤ q)
          (hnew_ord : ∀ x ∈ T, ∀ y ∈ T, τ x < τ y → newT x < newT y)
          (hnew_TI : ∀ x ∈ T, ∀ u ∈ I,
            (u < x → idxI τ u < newT x - 1 - idxT τ x) ∧
            (x < u → newT x - 1 - idxT τ x ≤ idxI τ u)),
          ∃ τ' ∈ EQ,
            (∀ x ∈ T, τ' x = newT x) ∧
            (∀ u ∈ I, idxI τ' u = idxI τ u) ∧
            (∀ x ∈ T, idxT τ' x = idxT τ x) := by
        intro τ hτ newT hnew_icc hnew_ord hnew_TI
        have hτr := (hmemEQ τ).mp hτ
        have hinj := ext_injective hτr
        have hnew_inj : Set.InjOn newT (T : Set Q) := by
          intro x hx y hy hxy
          by_contra hne
          rcases lt_or_gt_of_ne (fun h => hne (hinj h)) with hlt | hgt
          · exact (hnew_ord x hx y hy hlt).ne hxy
          · exact (hnew_ord y hy x hx hgt).ne hxy.symm
        let Timg : Finset ℕ := T.image newT
        have hTimg_sub : Timg ⊆ Finset.Icc 1 q := by
          intro m hm
          rcases Finset.mem_image.mp hm with ⟨x, hx, rfl⟩
          exact Finset.mem_Icc.mpr (hnew_icc x hx)
        have hTimg_card : Timg.card = T.card := Finset.card_image_of_injOn hnew_inj
        let SI : Finset ℕ := Finset.Icc 1 q \ Timg
        have hSI_card : SI.card = I.card := by
          rw [Finset.card_sdiff_of_subset hTimg_sub, Nat.card_Icc, hTimg_card]
          omega
        let isoI : Fin I.card ≃o SI := SI.orderIsoOfFin hSI_card
        have hidxI_lt : ∀ u ∈ I, idxI τ u < I.card := fun u hu =>
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ I,
            fun h => by
              have : u ∈ I.filter fun w => τ w < τ u := h.symm ▸ hu
              exact lt_irrefl _ (Finset.mem_filter.mp this).2⟩)
        let f : Q → ℕ := fun u =>
          if hu : u ∈ T then newT u else (isoI ⟨idxI τ u, hidxI_lt u ((Finset.mem_union.mp (hTI_union.symm ▸ Finset.mem_univ u)).resolve_left hu)⟩ : ℕ)
        have hf_I_lt_iff : ∀ u (huI : u ∈ I), ∀ x (hxT : x ∈ T),
            f u < newT x ↔ idxI τ u < newT x - 1 - idxT τ x := by
          intro u huI x hxT
          have huT : u ∉ T := Finset.disjoint_right.mp hTI_disj huI
          have hfu : f u = (isoI ⟨idxI τ u, hidxI_lt u huI⟩ : ℕ) := by simp [f, huT]
          rw [hfu]
          have hcnt : (SI.filter fun m => m < newT x).card = newT x - 1 - idxT τ x := by
            have hTlt : (Timg.filter fun m => m < newT x).card = idxT τ x := by
              dsimp only [idxT, Timg]
              refine Finset.card_bij (fun m _ => Classical.choose (Finset.mem_image.mp (Finset.mem_filter.mp ‹_›).1)) ?_ ?_ ?_
              · intro m hm
                have hm1 := Finset.mem_image.mp (Finset.mem_filter.mp hm).1
                have hyT : Classical.choose hm1 ∈ T := (Classical.choose_spec hm1).1
                have hyeq : newT (Classical.choose hm1) = m := (Classical.choose_spec hm1).2
                have hmlt : newT (Classical.choose hm1) < newT x := hyeq.symm ▸ (Finset.mem_filter.mp hm).2
                refine Finset.mem_filter.mpr ⟨hyT, ?_⟩
                by_contra hge
                rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
                · have := hinj heq; rw [this] at hmlt; exact lt_irrefl _ hmlt
                · exact lt_asymm hmlt (hnew_ord x hxT _ hyT hgt)
              · intro m₁ h₁ m₂ h₂ heq
                have h1 := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp h₁).1)
                have h2 := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp h₂).1)
                rw [← h1.2, ← h2.2, heq]
              · intro y hy
                have hyT : y ∈ T := (Finset.mem_filter.mp hy).1
                have hyx : τ y < τ x := (Finset.mem_filter.mp hy).2
                have hm_in : newT y ∈ Timg.filter fun m => m < newT x :=
                  Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem newT hyT, hnew_ord y hyT x hxT hyx⟩
                refine ⟨newT y, hm_in, ?_⟩
                have hspec := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hm_in).1)
                exact hnew_inj hspec.1 hyT hspec.2
            have hdisj : Disjoint (SI.filter fun m => m < newT x) (Timg.filter fun m => m < newT x) :=
              Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) Finset.sdiff_disjoint
            have hunion : (SI.filter fun m => m < newT x) ∪ (Timg.filter fun m => m < newT x) =
                Finset.Ico 1 (newT x) := by
              ext m
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico, SI, Finset.mem_sdiff,
                Finset.mem_Icc]
              have hx_le := (hnew_icc x hxT).2
              constructor
              · rintro (⟨⟨⟨hm1, _⟩, _⟩, hmx⟩ | ⟨hmT, hmx⟩)
                · exact ⟨hm1, hmx⟩
                · exact ⟨(Finset.mem_Icc.mp (hTimg_sub hmT)).1, hmx⟩
              · rintro ⟨hm1, hmx⟩
                by_cases hmT : m ∈ Timg
                · exact Or.inr ⟨hmT, hmx⟩
                · exact Or.inl ⟨⟨⟨hm1, by omega⟩, hmT⟩, hmx⟩
            have hsum := Finset.card_union_of_disjoint hdisj
            rw [hunion, Nat.card_Ico, hTlt] at hsum
            omega
          rw [← hcnt]
          have hcard_lt : ((SI.filter fun m => m < newT x).card) =
              (Finset.univ.filter fun a : Fin I.card => (isoI a : ℕ) < newT x).card := by
            refine Finset.card_bij (fun m hm => isoI.symm ⟨m, (Finset.mem_filter.mp hm).1⟩) ?_ ?_ ?_
            · intro m hm
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              have hval : (isoI (isoI.symm ⟨m, (Finset.mem_filter.mp hm).1⟩) : ℕ) = m :=
                congrArg Subtype.val (OrderIso.apply_symm_apply isoI _)
              rw [hval]; exact (Finset.mem_filter.mp hm).2
            · intro m₁ h₁ m₂ h₂ heq
              have := congrArg (fun a => (isoI a : ℕ)) heq
              simpa using this
            · intro a ha
              refine ⟨(isoI a : ℕ), Finset.mem_filter.mpr ⟨(isoI a).2, (Finset.mem_filter.mp ha).2⟩, ?_⟩
              exact OrderIso.symm_apply_apply isoI a
          rw [hcard_lt]
          constructor
          · intro hlt
            have hsub : (Finset.univ.filter fun a : Fin I.card => a < ⟨idxI τ u, hidxI_lt u huI⟩) ⊆
                (Finset.univ.filter fun a : Fin I.card => (isoI a : ℕ) < newT x) := by
              intro a ha
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              have ha_lt : a < ⟨idxI τ u, hidxI_lt u huI⟩ := (Finset.mem_filter.mp ha).2
              exact lt_trans (Subtype.mk_lt_mk.mp (isoI.strictMono ha_lt)) hlt
            have hlt_card : (Finset.univ.filter fun a : Fin I.card => a < ⟨idxI τ u, hidxI_lt u huI⟩).card <
                (Finset.univ.filter fun a : Fin I.card => (isoI a : ℕ) < newT x).card := by
              refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => ?_⟩)
              have hmem : (⟨idxI τ u, hidxI_lt u huI⟩ : Fin I.card) ∈
                  Finset.univ.filter fun a : Fin I.card => (isoI a : ℕ) < newT x :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
              rw [← h] at hmem
              exact lt_irrefl _ (Finset.mem_filter.mp hmem).2
            have hfin_card : (Finset.univ.filter fun a : Fin I.card => a < ⟨idxI τ u, hidxI_lt u huI⟩).card = idxI τ u := by
              have h1 : (Finset.univ.filter fun a : Fin I.card => a < ⟨idxI τ u, hidxI_lt u huI⟩).image Fin.val =
                  Finset.range (idxI τ u) := by
                ext m
                simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
                constructor
                · rintro ⟨a, ha, rfl⟩; exact ha
                · intro hm; exact ⟨⟨m, lt_trans hm (hidxI_lt u huI)⟩, hm, rfl⟩
              rw [← Finset.card_image_of_injective _ Fin.val_injective, h1, Finset.card_range]
            omega
          · intro hlt
            by_contra hge
            push Not at hge
            have hsub : (Finset.univ.filter fun a : Fin I.card => (isoI a : ℕ) < newT x) ⊆
                (Finset.univ.filter fun a : Fin I.card => a < ⟨idxI τ u, hidxI_lt u huI⟩) := by
              intro a ha
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              have ha_lt : (isoI a : ℕ) < (isoI ⟨idxI τ u, hidxI_lt u huI⟩ : ℕ) :=
                lt_of_lt_of_le (Finset.mem_filter.mp ha).2 hge
              exact isoI.strictMono.lt_iff_lt.mp (Subtype.mk_lt_mk.mpr ha_lt)
            have hle := Finset.card_le_card hsub
            have hfin_card : (Finset.univ.filter fun a : Fin I.card => a < ⟨idxI τ u, hidxI_lt u huI⟩).card = idxI τ u := by
              have h1 : (Finset.univ.filter fun a : Fin I.card => a < ⟨idxI τ u, hidxI_lt u huI⟩).image Fin.val =
                  Finset.range (idxI τ u) := by
                ext m
                simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
                constructor
                · rintro ⟨a, ha, rfl⟩; exact ha
                · intro hm; exact ⟨⟨m, lt_trans hm (hidxI_lt u huI)⟩, hm, rfl⟩
              rw [← Finset.card_image_of_injective _ Fin.val_injective, h1, Finset.card_range]
            omega
        have hf_I_ord : ∀ u ∈ I, ∀ w ∈ I, τ u < τ w → f u < f w := by
          intro u hu w hw huw
          have huT : u ∉ T := Finset.disjoint_right.mp hTI_disj hu
          have hwT : w ∉ T := Finset.disjoint_right.mp hTI_disj hw
          simp only [f, huT, hwT, ↓reduceDIte]
          have hsub : (I.filter fun z => τ z < τ u) ⊂ (I.filter fun z => τ z < τ w) :=
            Finset.ssubset_iff_subset_ne.mpr
              ⟨fun z hz => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, lt_trans (Finset.mem_filter.mp hz).2 huw⟩,
               fun h => by
                 have : u ∈ I.filter fun z => τ z < τ w := Finset.mem_filter.mpr ⟨hu, huw⟩
                 rw [← h] at this
                 exact lt_irrefl _ (Finset.mem_filter.mp this).2⟩
          exact Subtype.mk_lt_mk.mp (isoI.strictMono (Fin.mk_lt_mk.mpr (Finset.card_lt_card hsub)))
        have hf_mono : Monotone f := by
          intro a b hab
          rcases eq_or_lt_of_le hab with rfl | hlt
          · exact le_rfl
          · by_cases haT : a ∈ T <;> by_cases hbT : b ∈ T
            · simp only [f, haT, hbT, ↓reduceDIte]
              exact le_of_lt (hnew_ord a haT b hbT (lt_of_le_of_ne (τ.monotone hab) (fun h => hlt.ne (hinj h))))
            · have hbI : b ∈ I := (Finset.mem_union.mp (hTI_union.symm ▸ Finset.mem_univ b)).resolve_left hbT
              simp only [f, haT, ↓reduceDIte]
              have hge := (hnew_TI a haT b hbI).2 hlt
              have hnotlt : ¬ f b < newT a := by rw [hf_I_lt_iff b hbI a haT]; omega
              exact not_lt.mp hnotlt
            · have haI : a ∈ I := (Finset.mem_union.mp (hTI_union.symm ▸ Finset.mem_univ a)).resolve_left haT
              simp only [f, hbT, ↓reduceDIte]
              exact le_of_lt ((hf_I_lt_iff a haI b hbT).mpr ((hnew_TI b hbT a haI).1 hlt))
            · have haI : a ∈ I := (Finset.mem_union.mp (hTI_union.symm ▸ Finset.mem_univ a)).resolve_left haT
              have hbI : b ∈ I := (Finset.mem_union.mp (hTI_union.symm ▸ Finset.mem_univ b)).resolve_left hbT
              exact le_of_lt (hf_I_ord a haI b hbI (lt_of_le_of_ne (τ.monotone hab) (fun h => hlt.ne (hinj h))))
        have hf_range : Set.range f = Set.Icc 1 q := by
          ext m
          simp only [Set.mem_range, Set.mem_Icc]
          constructor
          · rintro ⟨u, rfl⟩
            by_cases huT : u ∈ T
            · simp only [f, huT, ↓reduceDIte]; exact hnew_icc u huT
            · simp only [f, huT, ↓reduceDIte]
              exact Finset.mem_Icc.mp (Finset.mem_sdiff.mp (isoI _).2).1
          · rintro ⟨hm1, hmq⟩
            by_cases hmT : m ∈ Timg
            · rcases Finset.mem_image.mp hmT with ⟨x, hxT, rfl⟩
              exact ⟨x, by simp [f, hxT]⟩
            · have hmSI : m ∈ SI := Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hmq⟩, hmT⟩
              let idx : Fin I.card := isoI.symm ⟨m, hmSI⟩
              -- Find the unique u ∈ I with idxI τ u = idx.val
              have hex_u : ∃ u ∈ I, idxI τ u = idx.val := by
                have himg_idx : I.image (idxI τ) = Finset.range I.card := by
                  refine Finset.eq_of_subset_of_card_le
                    (fun a ha => by
                      rcases Finset.mem_image.mp ha with ⟨u, huI, rfl⟩
                      exact Finset.mem_range.mpr (hidxI_lt u huI))
                    ?_
                  rw [Finset.card_range, Finset.card_image_of_injOn]
                  intro u₁ hu₁ u₂ hu₂ heq
                  by_contra hne
                  rcases lt_or_gt_of_ne (fun h => hne (hinj h)) with hlt | hgt
                  · have h1 := hf_I_ord u₁ hu₁ u₂ hu₂ hlt
                    have hT1 : u₁ ∉ T := Finset.disjoint_right.mp hTI_disj hu₁
                    have hT2 : u₂ ∉ T := Finset.disjoint_right.mp hTI_disj hu₂
                    simp only [f, hT1, hT2, ↓reduceDIte, heq] at h1
                    exact lt_irrefl _ h1
                  · have h1 := hf_I_ord u₂ hu₂ u₁ hu₁ hgt
                    have hT1 : u₁ ∉ T := Finset.disjoint_right.mp hTI_disj hu₁
                    have hT2 : u₂ ∉ T := Finset.disjoint_right.mp hTI_disj hu₂
                    simp only [f, hT1, hT2, ↓reduceDIte, heq] at h1
                    exact lt_irrefl _ h1
                have hmem_img : idx.val ∈ I.image (idxI τ) := himg_idx.symm ▸ Finset.mem_range.mpr idx.isLt
                exact Finset.mem_image.mp hmem_img
              rcases hex_u with ⟨u, huI, hidx_eq⟩
              have huT : u ∉ T := Finset.disjoint_right.mp hTI_disj huI
              refine ⟨u, ?_⟩
              simp only [f, huT, ↓reduceDIte]
              have hfin_eq : (⟨idxI τ u, hidxI_lt u huI⟩ : Fin I.card) = idx := Fin.ext hidx_eq
              rw [hfin_eq]
              exact congrArg Subtype.val (OrderIso.apply_symm_apply isoI ⟨m, hmSI⟩)
        let τ' : Q →o ℕ := ⟨f, hf_mono⟩
        refine ⟨τ', (hmemEQ τ').mpr hf_range, fun x hxT => by simp [τ', f, hxT], ?_, ?_⟩
        · intro u huI
          dsimp only [idxI]
          congr 1; ext w
          simp only [Finset.mem_filter]
          refine and_congr_right fun hwI => ⟨fun hlt => ?_, fun hlt => hf_I_ord w hwI u huI hlt⟩
          by_contra hge
          rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
          · have := hinj heq; rw [this] at hlt; exact lt_irrefl _ hlt
          · exact lt_asymm hlt (hf_I_ord u huI w hwI hgt)
        · intro x hxT
          dsimp only [idxT]
          congr 1; ext y
          simp only [Finset.mem_filter]
          refine and_congr_right fun hyT => ?_
          change f y < f x ↔ τ y < τ x
          simp only [f, hyT, hxT, ↓reduceDIte]
          constructor
          · intro hlt
            by_contra hge
            rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
            · have := hinj heq; rw [this] at hlt; exact lt_irrefl _ hlt
            · exact lt_asymm hlt (hnew_ord x hxT y hyT hgt)
          · exact hnew_ord y hyT x hxT
      -- Now split into j < d vs d < j
      rcases lt_or_gt_of_ne hjd with hlt_d | hgt_d
      · -- Case j < d: shift T-elements with j ≤ idxT τ x < d LEFT by r
        have hex_map : ∀ τ ∈ EQ.filter fun τ => r ≤ g τ j,
            ∃ τ' ∈ EQ.filter fun τ' => r ≤ g τ' d,
              (∀ x ∈ T, τ' x = if j ≤ idxT τ x ∧ idxT τ x < d then τ x - r else τ x) ∧
              (∀ u ∈ I, idxI τ' u = idxI τ u) ∧
              (∀ x ∈ T, idxT τ' x = idxT τ x) := by
          intro τ hτf
          have hτ : τ ∈ EQ := (Finset.mem_filter.mp hτf).1
          have hrg : r ≤ g τ j := (Finset.mem_filter.mp hτf).2
          have hτr := (hmemEQ τ).mp hτ
          have hinj := ext_injective hτr
          let newT : Q → ℕ := fun x => if j ≤ idxT τ x ∧ idxT τ x < d then τ x - r else τ x
          -- Helper: for any x ∈ T with j ≤ idxT τ x, all elements of I with gap = j precede x
          have hgapj_lt : ∀ x ∈ T, j ≤ idxT τ x → ∀ u ∈ I, gap τ u = j → τ u < τ x := by
            intro x hxT hjx u huI hgu
            by_contra hge
            have hxu : τ x < τ u := lt_of_le_of_ne (not_lt.mp hge) (fun h =>
              Finset.disjoint_left.mp hTI_disj hxT (hinj h ▸ huI))
            have hsub : (T.filter fun y => τ y < τ x) ⊂ (T.filter fun y => τ y < τ u) :=
              Finset.ssubset_iff_subset_ne.mpr
                ⟨fun y hy => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1, lt_trans (Finset.mem_filter.mp hy).2 hxu⟩,
                 fun h => by
                   have : x ∈ T.filter fun y => τ y < τ u := Finset.mem_filter.mpr ⟨hxT, hxu⟩
                   rw [← h] at this; exact lt_irrefl _ (Finset.mem_filter.mp this).2⟩
            have := Finset.card_lt_card hsub
            dsimp only [idxT, gap] at hjx hgu; omega
          have hgapj_gt : ∀ x ∈ T, idxT τ x < j → ∀ u ∈ I, gap τ u = j → τ x < τ u := by
            intro x hxT hxj u huI hgu
            by_contra hge
            have hux : τ u < τ x := lt_of_le_of_ne (not_lt.mp hge) (fun h =>
              Finset.disjoint_left.mp hTI_disj hxT (hinj h.symm ▸ huI))
            have hsub : (T.filter fun y => τ y < τ u) ⊆ (T.filter fun y => τ y < τ x) :=
              fun y hy => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1, lt_trans (Finset.mem_filter.mp hy).2 hux⟩
            have := Finset.card_le_card hsub
            dsimp only [idxT, gap] at hxj hgu; omega
          have hnew_icc : ∀ x ∈ T, 1 ≤ newT x ∧ newT x ≤ q := by
            intro x hxT
            have hx_icc := ext_mem_Icc hτr x
            dsimp only [newT]
            split_ifs with hc
            · have hsub : (I.filter fun u => gap τ u = j) ⊆ (I.filter fun u => τ u < τ x) :=
                fun u hu => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1,
                  hgapj_lt x hxT hc.1 u (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hu).2⟩
              have hle1 : r ≤ (I.filter fun u => τ u < τ x).card := le_trans hrg (Finset.card_le_card hsub)
              have hdec := hrank_decomp τ hτ x
              omega
            · exact hx_icc
          have hnew_ord : ∀ x ∈ T, ∀ y ∈ T, τ x < τ y → newT x < newT y := by
            intro x hxT y hyT hxy
            have hidx_lt : idxT τ x < idxT τ y := by
              have hsub : (T.filter fun z => τ z < τ x) ⊂ (T.filter fun z => τ z < τ y) :=
                Finset.ssubset_iff_subset_ne.mpr
                  ⟨fun z hz => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, lt_trans (Finset.mem_filter.mp hz).2 hxy⟩,
                   fun h => by
                     have : x ∈ T.filter fun z => τ z < τ y := Finset.mem_filter.mpr ⟨hxT, hxy⟩
                     rw [← h] at this; exact lt_irrefl _ (Finset.mem_filter.mp this).2⟩
              exact Finset.card_lt_card hsub
            dsimp only [newT]
            split_ifs with h1 h2 h2
            · have h1x := (hnew_icc x hxT).1
              dsimp only [newT] at h1x
              rw [if_pos h1] at h1x
              omega
            · omega
            · -- x < j ≤ y < d: all elements of I with gap = j lie strictly between τ x and τ y!
              have hxj : idxT τ x < j := by omega
              have hsub : (I.filter fun u => gap τ u = j).image τ ⊆ Finset.Ioo (τ x) (τ y) := by
                intro m hm
                rcases Finset.mem_image.mp hm with ⟨u, hu, rfl⟩
                exact Finset.mem_Ioo.mpr ⟨hgapj_gt x hxT hxj u (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hu).2,
                  hgapj_lt y hyT h2.1 u (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hu).2⟩
              have hle := Finset.card_le_card hsub
              rw [Finset.card_image_of_injective _ hinj, Nat.card_Ioo] at hle
              dsimp only [g] at hrg
              omega
            · exact hxy
          have hnew_TI : ∀ x ∈ T, ∀ u ∈ I,
              (u < x → idxI τ u < newT x - 1 - idxT τ x) ∧
              (x < u → newT x - 1 - idxT τ x ≤ idxI τ u) := by
            intro x hxT u huI
            have hdec := hrank_decomp τ hτ x
            have hnew_le : newT x ≤ τ x := by dsimp only [newT]; split_ifs <;> omega
            constructor
            · intro hux
              -- If u < x, then x cannot be in Pred (else u < x < v contradicts u ∈ I)
              have hx_nP : x ∉ Pred := by
                intro hxP
                have huv : u.1 < v := lt_trans hux (Finset.mem_filter.mp hxP).2
                exact (Finset.mem_filter.mp huI).2.2 huv.le
              have hx_ge_d : d ≤ idxT τ x := not_lt.mp (fun h => hx_nP ((hPred_iff_idxT τ hτ x hxT).mpr h))
              have hnew_eq : newT x = τ x := by dsimp only [newT]; rw [if_neg (by omega)]
              rw [hnew_eq]
              have hux_lt : τ u < τ x := lt_of_le_of_ne (τ.monotone hux.le) (fun h => hux.ne (hinj h))
              have hsub : (I.filter fun w => τ w < τ u) ⊂ (I.filter fun w => τ w < τ x) :=
                Finset.ssubset_iff_subset_ne.mpr
                  ⟨fun w hw => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, lt_trans (Finset.mem_filter.mp hw).2 hux_lt⟩,
                   fun h => by
                     have : u ∈ I.filter fun w => τ w < τ x := Finset.mem_filter.mpr ⟨huI, hux_lt⟩
                     rw [← h] at this; exact lt_irrefl _ (Finset.mem_filter.mp this).2⟩
              have := Finset.card_lt_card hsub
              dsimp only [idxI, idxT] at *; omega
            · intro hxu
              have hxu_lt : τ x < τ u := lt_of_le_of_ne (τ.monotone hxu.le) (fun h => hxu.ne (hinj h))
              have hsub : (I.filter fun w => τ w < τ x) ⊆ (I.filter fun w => τ w < τ u) :=
                fun w hw => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, lt_trans (Finset.mem_filter.mp hw).2 hxu_lt⟩
              have := Finset.card_le_card hsub
              dsimp only [idxI, idxT] at *; omega
          obtain ⟨τ', hτ'EQ, hτ'T, hτ'idxI, hτ'idxT⟩ := hbuild τ hτ newT hnew_icc hnew_ord hnew_TI
          -- Show r ≤ g τ' d: every x ∈ T with idxT < d shifted left by r, while idxT ≥ d stayed!
          have hrg' : r ≤ g τ' d := by
            have hτ'r := (hmemEQ τ').mp hτ'EQ
            have hinj' := ext_injective hτ'r
            -- Count elements of I before any x ∈ T with idxT = d-1 vs idxT = d:
            -- More directly: for u ∈ I, gap τ' u = d ↔
            --   (∀ x ∈ T, idxT τ x < d → τ' x < τ' u) ∧ (∀ x ∈ T, d ≤ idxT τ x → τ' u < τ' x)
            -- Let L := (T.filter fun x => idxT τ x < d).sup τ' (0 if d = 0),
            --     R := if h : (T.filter fun x => d ≤ idxT τ x).Nonempty then inf' else q + 1.
            -- Actually, just use the ranks! In τ', Pred has max rank a' = a - r (if d > 0) and Succ has min rank b' = b!
            -- Wait: even cleaner: since j < d, d ≥ 1, so Pred is nonempty!
            have hd_pos : 0 < d := by omega
            have hP_ne : Pred.Nonempty := Finset.card_pos.mp hd_pos
            obtain ⟨pmax, hpmax, hpmax_eq⟩ := Finset.exists_mem_eq_sup Pred hP_ne τ
            have hpmaxT : pmax ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (Finset.mem_filter.mp hpmax).2⟩
            have hpmax_idx : idxT τ pmax = d - 1 := by
              have h1 : idxT τ pmax < d := (hPred_iff_idxT τ hτ pmax hpmaxT).mp hpmax
              have hsub : Pred.erase pmax ⊆ T.filter fun y => τ y < τ pmax := by
                intro y hy
                have hyP : y ∈ Pred := Finset.mem_of_mem_erase hy
                have hyne : y ≠ pmax := Finset.ne_of_mem_erase hy
                have hle : τ y ≤ τ pmax := by rw [← hpmax_eq]; exact Finset.le_sup (f := τ) hyP
                exact Finset.mem_filter.mpr
                  ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (Finset.mem_filter.mp hyP).2⟩,
                   lt_of_le_of_ne hle (fun h => hyne (hinj h))⟩
              have hcard := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem hpmax] at hcard
              dsimp only [idxT, d] at *; omega
            -- In τ', τ' pmax = τ pmax - r!
            have hpmax_shift : τ' pmax = τ pmax - r := by
              rw [hτ'T pmax hpmaxT]; dsimp only [newT]; rw [if_pos (by omega)]
            -- Every m ∈ Finset.Ioc (τ' pmax) (τ pmax) is NOT in T.image τ' and maps to u ∈ I with gap τ' u = d!
            have hIoc_sub : Finset.Ioc (τ' pmax) (τ pmax) ⊆ (I.filter fun u => gap τ' u = d).image τ' := by
              intro m hm
              rcases Finset.mem_Ioc.mp hm with ⟨hm1, hm2⟩
              have hm_icc := ext_mem_Icc hτr pmax
              have hm_range : m ∈ Set.range τ' := by rw [hτ'r]; exact ⟨by omega, by omega⟩
              rcases hm_range with ⟨u, rfl⟩
              have huI : u ∈ I := by
                have huT : u ∉ T := by
                  intro huT
                  by_cases huP : u ∈ Pred
                  · have hidx_u : idxT τ u < d := (hPred_iff_idxT τ hτ u huT).mp huP
                    have hle : τ u ≤ τ pmax := by rw [← hpmax_eq]; exact Finset.le_sup (f := τ) huP
                    have hle' : τ' u ≤ τ' pmax := by
                      rcases eq_or_lt_of_le hle with heq | hlt
                      · rw [hinj heq]
                      · exact le_of_lt (by rw [hτ'T u huT, hτ'T pmax hpmaxT]; exact hnew_ord u huT pmax hpmaxT hlt)
                    omega
                  · have huS : u ∈ Succ := by
                      rcases (Finset.mem_filter.mp huT).2 with h1 | h2
                      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩ : u ∈ Pred) huP
                      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
                    have hlt := hPred_lt_Succ τ hτ pmax hpmax u huS
                    have hidx_u : d ≤ idxT τ u := not_lt.mp fun h => huP ((hPred_iff_idxT τ hτ u huT).mpr h)
                    have hu_eq : τ' u = τ u := by rw [hτ'T u huT]; dsimp only [newT]; rw [if_neg (by omega)]
                    omega
                exact (Finset.mem_union.mp (hTI_union.symm ▸ Finset.mem_univ u)).resolve_left huT
              refine Finset.mem_image_of_mem τ' (Finset.mem_filter.mpr ⟨huI, ?_⟩)
              have hfilt : (T.filter fun y => τ' y < τ' u) = Pred := by
                ext y
                simp only [Finset.mem_filter, T, Pred, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨h1 | h2, hyu⟩
                  · exact h1
                  · have hyT : y ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h2⟩
                    have hyS : y ∈ Succ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
                    have hy_nP : y ∉ Pred := fun hp => lt_asymm (Finset.mem_filter.mp hp).2 h2
                    have hidx_y : d ≤ idxT τ y := not_lt.mp fun h => hy_nP ((hPred_iff_idxT τ hτ y hyT).mpr h)
                    have hy_eq : τ' y = τ y := by rw [hτ'T y hyT]; dsimp only [newT]; rw [if_neg (by omega)]
                    have hlt := hPred_lt_Succ τ hτ pmax hpmax y hyS
                    omega
                · intro hyP
                  refine ⟨Or.inl hyP, ?_⟩
                  have hyP' : y ∈ Pred := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyP⟩
                  have hyT : y ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hyP⟩
                  have hle : τ y ≤ τ pmax := by rw [← hpmax_eq]; exact Finset.le_sup (f := τ) hyP'
                  have hle' : τ' y ≤ τ' pmax := by
                    rcases eq_or_lt_of_le hle with heq | hlt
                    · rw [hinj heq]
                    · exact le_of_lt (by rw [hτ'T y hyT, hτ'T pmax hpmaxT]; exact hnew_ord y hyT pmax hpmaxT hlt)
                  omega
              dsimp only [gap, d]; rw [hfilt]
            have hle := Finset.card_le_card hIoc_sub
            rw [Nat.card_Ioc, Finset.card_image_of_injective _ hinj'] at hle
            have h1 := (hnew_icc pmax hpmaxT).1
            dsimp only [newT] at h1
            rw [if_pos (by omega)] at h1
            dsimp only [g]; omega
          exact ⟨τ', Finset.mem_filter.mpr ⟨hτ'EQ, hrg'⟩, hτ'T, hτ'idxI, hτ'idxT⟩
        choose Φ hΦ_mem hΦ_T hΦ_idxI hΦ_idxT using hex_map
        refine Finset.card_le_card_of_injOn (fun τ => if h : τ ∈ EQ.filter fun τ => r ≤ g τ j then Φ τ h else τ)
          (fun τ hτ => by
            have hτ' : τ ∈ EQ.filter fun τ => r ≤ g τ j := Finset.mem_coe.mp hτ
            simp only [hτ', ↓reduceDIte]
            exact Finset.mem_coe.mpr (hΦ_mem τ hτ')) ?_
        intro τ₁ h₁' τ₂ h₂' heq
        have h₁ : τ₁ ∈ EQ.filter fun τ => r ≤ g τ j := Finset.mem_coe.mp h₁'
        have h₂ : τ₂ ∈ EQ.filter fun τ => r ≤ g τ j := Finset.mem_coe.mp h₂'
        dsimp only at heq
        simp only [h₁, h₂, ↓reduceDIte] at heq
        have hτ₁ : τ₁ ∈ EQ := (Finset.mem_filter.mp h₁).1
        have hτ₂ : τ₂ ∈ EQ := (Finset.mem_filter.mp h₂).1
        have hT_eq : ∀ x ∈ T, τ₁ x = τ₂ x := by
          intro x hxT
          have h1 := hΦ_T τ₁ h₁ x hxT
          have h2 := hΦ_T τ₂ h₂ x hxT
          have hidx : idxT τ₁ x = idxT τ₂ x := by
            rw [← hΦ_idxT τ₁ h₁ x hxT, ← hΦ_idxT τ₂ h₂ x hxT, heq]
          rw [heq] at h1
          have h12 : (if j ≤ idxT τ₁ x ∧ idxT τ₁ x < d then τ₁ x - r else τ₁ x) =
              (if j ≤ idxT τ₂ x ∧ idxT τ₂ x < d then τ₂ x - r else τ₂ x) := h1.symm.trans h2
          rw [hidx] at h12
          split_ifs at h12 with hc
          · have hrg1 : r ≤ g τ₁ j := (Finset.mem_filter.mp h₁).2
            have hrg2 : r ≤ g τ₂ j := (Finset.mem_filter.mp h₂).2
            -- Both τ₁ x ≥ r + 1 and τ₂ x ≥ r + 1
            have hpos1 : 1 ≤ Φ τ₁ h₁ x := (ext_mem_Icc ((hmemEQ _).mp (Finset.mem_filter.mp (hΦ_mem τ₁ h₁)).1) x).1
            have hpos2 : 1 ≤ Φ τ₂ h₂ x := (ext_mem_Icc ((hmemEQ _).mp (Finset.mem_filter.mp (hΦ_mem τ₂ h₂)).1) x).1
            rw [hΦ_T τ₁ h₁ x hxT, hidx, if_pos hc] at hpos1
            rw [hΦ_T τ₂ h₂ x hxT, if_pos hc] at hpos2
            omega
          · exact h12
        -- Equal on T and equal idxI on I implies equal everywhere!
        have hI_eq : ∀ u ∈ I, τ₁ u = τ₂ u := by
          intro u huI
          -- τ₁ and τ₂ have the same T-values, hence the same remaining ranks SI = Icc 1 q \ T.image τ₁
          have hidx_eq : idxI τ₁ u = idxI τ₂ u := by
            rw [← hΦ_idxI τ₁ h₁ u huI, ← hΦ_idxI τ₂ h₂ u huI, heq]
          have h1 := hrank_decomp τ₁ hτ₁ u
          have h2 := hrank_decomp τ₂ hτ₂ u
          -- Actually prove τ₁ u = τ₂ u by contradiction: if τ₁ u < τ₂ u, count elements < τ₁ u in both!
          by_contra hne
          have h_same_below : ∀ m : ℕ, (I.filter fun w => τ₁ w < m).card = (I.filter fun w => τ₂ w < m).card := by
            intro m
            have hcnt : ∀ τ ∈ EQ, (T.filter fun y => τ y < m).card + (I.filter fun w => τ w < m).card = min (m - 1) q := by
              intro τ hτ
              have hdisj : Disjoint (T.filter fun y => τ y < m) (I.filter fun w => τ w < m) :=
                Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hTI_disj
              rw [← Finset.card_union_of_disjoint hdisj, ← Finset.filter_union, hTI_union]
              have himg : ((Finset.univ.filter fun y : Q => τ y < m).image τ) = Finset.Ico 1 (min m (q + 1)) := by
                ext k
                simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
                constructor
                · rintro ⟨y, hy, rfl⟩
                  have := ext_mem_Icc ((hmemEQ τ).mp hτ) y
                  omega
                · rintro ⟨hk1, hkm⟩
                  have hmem : k ∈ Set.range τ := by rw [(hmemEQ τ).mp hτ]; exact ⟨hk1, by omega⟩
                  rcases hmem with ⟨y, rfl⟩; exact ⟨y, by omega, rfl⟩
              rw [← Finset.card_image_of_injective _ (ext_injective ((hmemEQ τ).mp hτ)), himg, Nat.card_Ico]
              omega
            have hTfilt : (T.filter fun y => τ₁ y < m) = (T.filter fun y => τ₂ y < m) := by
              ext y; simp only [Finset.mem_filter]
              exact and_congr_right fun hyT => by rw [hT_eq y hyT]
            have hc1 := hcnt τ₁ hτ₁
            have hc2 := hcnt τ₂ hτ₂
            rw [hTfilt] at hc1; omega
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hu_in_I2 : ∃ w ∈ I, τ₂ w = τ₁ u := by
              have hmem : τ₁ u ∈ Set.range τ₂ := by
                rw [(hmemEQ τ₂).mp hτ₂]; exact ext_mem_Icc ((hmemEQ τ₁).mp hτ₁) u
              rcases hmem with ⟨w, hw⟩
              have hwI : w ∈ I := by
                by_contra hwI
                have hwT : w ∈ T := (Finset.mem_union.mp (hTI_union.symm ▸ Finset.mem_univ w)).resolve_right hwI
                rw [← hT_eq w hwT] at hw
                exact Finset.disjoint_left.mp hTI_disj hwT (ext_injective ((hmemEQ τ₁).mp hτ₁) hw ▸ huI)
              exact ⟨w, hwI, hw⟩
            rcases hu_in_I2 with ⟨w, hwI, hweq⟩
            have hstrict : (I.filter fun z => τ₂ z < τ₁ u).card < (I.filter fun z => τ₂ z < τ₂ u).card := by
              refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                ⟨fun z hz => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, lt_trans (Finset.mem_filter.mp hz).2 hlt⟩,
                 fun h => by
                   have : w ∈ I.filter fun z => τ₂ z < τ₂ u := Finset.mem_filter.mpr ⟨hwI, hweq.symm ▸ hlt⟩
                   rw [← h] at this; exact lt_irrefl _ (hweq ▸ (Finset.mem_filter.mp this).2)⟩)
            have hsb := h_same_below (τ₁ u)
            dsimp only [idxI] at hidx_eq; omega
          · have hu_in_I1 : ∃ w ∈ I, τ₁ w = τ₂ u := by
              have hmem : τ₂ u ∈ Set.range τ₁ := by
                rw [(hmemEQ τ₁).mp hτ₁]; exact ext_mem_Icc ((hmemEQ τ₂).mp hτ₂) u
              rcases hmem with ⟨w, hw⟩
              have hwI : w ∈ I := by
                by_contra hwI
                have hwT : w ∈ T := (Finset.mem_union.mp (hTI_union.symm ▸ Finset.mem_univ w)).resolve_right hwI
                rw [hT_eq w hwT] at hw
                exact Finset.disjoint_left.mp hTI_disj hwT (ext_injective ((hmemEQ τ₂).mp hτ₂) hw ▸ huI)
              exact ⟨w, hwI, hw⟩
            rcases hu_in_I1 with ⟨w, hwI, hweq⟩
            have hstrict : (I.filter fun z => τ₁ z < τ₂ u).card < (I.filter fun z => τ₁ z < τ₁ u).card := by
              refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                ⟨fun z hz => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, lt_trans (Finset.mem_filter.mp hz).2 hgt⟩,
                 fun h => by
                   have : w ∈ I.filter fun z => τ₁ z < τ₁ u := Finset.mem_filter.mpr ⟨hwI, hweq.symm ▸ hgt⟩
                   rw [← h] at this; exact lt_irrefl _ (hweq ▸ (Finset.mem_filter.mp this).2)⟩)
            have hsb := h_same_below (τ₂ u)
            dsimp only [idxI] at hidx_eq; omega
        ext u
        by_cases huT : u ∈ T
        · exact hT_eq u huT
        · exact hI_eq u ((Finset.mem_union.mp (hTI_union.symm ▸ Finset.mem_univ u)).resolve_left huT)
      · -- Case d < j: shift T-elements with d ≤ idxT τ x < j RIGHT by r
        have hex_map : ∀ τ ∈ EQ.filter fun τ => r ≤ g τ j,
            ∃ τ' ∈ EQ.filter fun τ' => r ≤ g τ' d,
              (∀ x ∈ T, τ' x = if d ≤ idxT τ x ∧ idxT τ x < j then τ x + r else τ x) ∧
              (∀ u ∈ I, idxI τ' u = idxI τ u) ∧
              (∀ x ∈ T, idxT τ' x = idxT τ x) := by
          intro τ hτf
          have hτ : τ ∈ EQ := (Finset.mem_filter.mp hτf).1
          have hrg : r ≤ g τ j := (Finset.mem_filter.mp hτf).2
          have hτr := (hmemEQ τ).mp hτ
          have hinj := ext_injective hτr
          let newT : Q → ℕ := fun x => if d ≤ idxT τ x ∧ idxT τ x < j then τ x + r else τ x
          have hgapj_lt : ∀ x ∈ T, j ≤ idxT τ x → ∀ u ∈ I, gap τ u = j → τ u < τ x := by
            intro x hxT hjx u huI hgu
            by_contra hge
            have hxu : τ x < τ u := lt_of_le_of_ne (not_lt.mp hge) (fun h =>
              Finset.disjoint_left.mp hTI_disj hxT (hinj h ▸ huI))
            have hsub : (T.filter fun y => τ y < τ x) ⊂ (T.filter fun y => τ y < τ u) :=
              Finset.ssubset_iff_subset_ne.mpr
                ⟨fun y hy => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1, lt_trans (Finset.mem_filter.mp hy).2 hxu⟩,
                 fun h => by
                   have : x ∈ T.filter fun y => τ y < τ u := Finset.mem_filter.mpr ⟨hxT, hxu⟩
                   rw [← h] at this; exact lt_irrefl _ (Finset.mem_filter.mp this).2⟩
            have := Finset.card_lt_card hsub
            dsimp only [idxT, gap] at hjx hgu; omega
          have hgapj_gt : ∀ x ∈ T, idxT τ x < j → ∀ u ∈ I, gap τ u = j → τ x < τ u := by
            intro x hxT hxj u huI hgu
            by_contra hge
            have hux : τ u < τ x := lt_of_le_of_ne (not_lt.mp hge) (fun h =>
              Finset.disjoint_left.mp hTI_disj hxT (hinj h.symm ▸ huI))
            have hsub : (T.filter fun y => τ y < τ u) ⊆ (T.filter fun y => τ y < τ x) :=
              fun y hy => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1, lt_trans (Finset.mem_filter.mp hy).2 hux⟩
            have := Finset.card_le_card hsub
            dsimp only [idxT, gap] at hxj hgu; omega
          have hnew_icc : ∀ x ∈ T, 1 ≤ newT x ∧ newT x ≤ q := by
            intro x hxT
            have hx_icc := ext_mem_Icc hτr x
            dsimp only [newT]
            split_ifs with hc
            · have hsub : (I.filter fun u => gap τ u = j).image τ ⊆ Finset.Ioc (τ x) q := by
                intro m hm
                rcases Finset.mem_image.mp hm with ⟨u, hu, rfl⟩
                exact Finset.mem_Ioc.mpr ⟨hgapj_gt x hxT hc.2 u (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hu).2,
                  (ext_mem_Icc hτr u).2⟩
              have hle := Finset.card_le_card hsub
              rw [Finset.card_image_of_injective _ hinj, Nat.card_Ioc] at hle
              dsimp only [g] at hrg
              omega
            · exact hx_icc
          have hnew_ord : ∀ x ∈ T, ∀ y ∈ T, τ x < τ y → newT x < newT y := by
            intro x hxT y hyT hxy
            have hidx_lt : idxT τ x < idxT τ y := by
              have hsub : (T.filter fun z => τ z < τ x) ⊂ (T.filter fun z => τ z < τ y) :=
                Finset.ssubset_iff_subset_ne.mpr
                  ⟨fun z hz => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, lt_trans (Finset.mem_filter.mp hz).2 hxy⟩,
                   fun h => by
                     have : x ∈ T.filter fun z => τ z < τ y := Finset.mem_filter.mpr ⟨hxT, hxy⟩
                     rw [← h] at this; exact lt_irrefl _ (Finset.mem_filter.mp this).2⟩
              exact Finset.card_lt_card hsub
            dsimp only [newT]
            split_ifs with h1 h2 h2
            · omega
            · -- d ≤ x < j ≤ y: all elements of I with gap = j lie strictly between τ x and τ y!
              have hyj : j ≤ idxT τ y := by omega
              have hsub : (I.filter fun u => gap τ u = j).image τ ⊆ Finset.Ioo (τ x) (τ y) := by
                intro m hm
                rcases Finset.mem_image.mp hm with ⟨u, hu, rfl⟩
                exact Finset.mem_Ioo.mpr ⟨hgapj_gt x hxT h1.2 u (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hu).2,
                  hgapj_lt y hyT hyj u (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hu).2⟩
              have hle := Finset.card_le_card hsub
              rw [Finset.card_image_of_injective _ hinj, Nat.card_Ioo] at hle
              dsimp only [g] at hrg
              omega
            · omega
            · exact hxy
          have hnew_TI : ∀ x ∈ T, ∀ u ∈ I,
              (u < x → idxI τ u < newT x - 1 - idxT τ x) ∧
              (x < u → newT x - 1 - idxT τ x ≤ idxI τ u) := by
            intro x hxT u huI
            have hdec := hrank_decomp τ hτ x
            have hnew_ge : τ x ≤ newT x := by dsimp only [newT]; split_ifs <;> omega
            constructor
            · intro hux
              have hux_lt : τ u < τ x := lt_of_le_of_ne (τ.monotone hux.le) (fun h => hux.ne (hinj h))
              have hsub : (I.filter fun w => τ w < τ u) ⊂ (I.filter fun w => τ w < τ x) :=
                Finset.ssubset_iff_subset_ne.mpr
                  ⟨fun w hw => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, lt_trans (Finset.mem_filter.mp hw).2 hux_lt⟩,
                   fun h => by
                     have : u ∈ I.filter fun w => τ w < τ x := Finset.mem_filter.mpr ⟨huI, hux_lt⟩
                     rw [← h] at this; exact lt_irrefl _ (Finset.mem_filter.mp this).2⟩
              have := Finset.card_lt_card hsub
              dsimp only [idxI, idxT] at *; omega
            · intro hxu
              -- If x < u, then x cannot be in Succ (else v < x < u contradicts u ∈ I)
              have hxP : x ∈ Pred := by
                rcases (Finset.mem_filter.mp hxT).2 with h1 | h2
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
                · exact absurd (lt_trans h2 hxu).le (Finset.mem_filter.mp huI).2.1
              have hx_lt_d : idxT τ x < d := (hPred_iff_idxT τ hτ x hxT).mp hxP
              have hnew_eq : newT x = τ x := by dsimp only [newT]; rw [if_neg (by omega)]
              rw [hnew_eq]
              have hxu_lt : τ x < τ u := lt_of_le_of_ne (τ.monotone hxu.le) (fun h => hxu.ne (hinj h))
              have hsub : (I.filter fun w => τ w < τ x) ⊆ (I.filter fun w => τ w < τ u) :=
                fun w hw => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, lt_trans (Finset.mem_filter.mp hw).2 hxu_lt⟩
              have := Finset.card_le_card hsub
              dsimp only [idxI, idxT] at *; omega
          obtain ⟨τ', hτ'EQ, hτ'T, hτ'idxI, hτ'idxT⟩ := hbuild τ hτ newT hnew_icc hnew_ord hnew_TI
          have hrg' : r ≤ g τ' d := by
            have hτ'r := (hmemEQ τ').mp hτ'EQ
            have hinj' := ext_injective hτ'r
            -- Since d < j ≤ t, Succ is nonempty! Take smin = min_τ Succ.
            have hS_ne : Succ.Nonempty := by
              by_contra h
              rw [Finset.not_nonempty_iff_eq_empty] at h
              have hTeq : T = Pred := by
                ext x; simp only [T, Pred, Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · rintro (h1 | h2)
                  · exact h1
                  · have : x ∈ Succ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
                    rw [h] at this; exact (Finset.notMem_empty _ this).elim
                · exact Or.inl
              have htd : t = d := congrArg Finset.card hTeq
              omega
            obtain ⟨smin, hsmin, hsmin_eq⟩ := Finset.exists_mem_eq_inf' hS_ne τ
            have hsminT : smin ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Finset.mem_filter.mp hsmin).2⟩
            have hsmin_idx : idxT τ smin = d := by
              have hfilt : (T.filter fun y => τ y < τ smin) = Pred := by
                ext y
                simp only [Finset.mem_filter, T, Pred, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨h1 | h2, hys⟩
                  · exact h1
                  · have hyS : y ∈ Succ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
                    have hle : τ smin ≤ τ y := by rw [← hsmin_eq]; exact Finset.inf'_le τ hyS
                    omega
                · intro h1
                  exact ⟨Or.inl h1, hPred_lt_Succ τ hτ y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩) smin hsmin⟩
              dsimp only [idxT, d]; rw [hfilt]
            have hsmin_shift : τ' smin = τ smin + r := by
              rw [hτ'T smin hsminT]; dsimp only [newT]; rw [if_pos (by omega)]
            have hIco_sub : Finset.Ico (τ smin) (τ' smin) ⊆ (I.filter fun u => gap τ' u = d).image τ' := by
              intro m hm
              rcases Finset.mem_Ico.mp hm with ⟨hm1, hm2⟩
              have hm_icc := ext_mem_Icc hτr smin
              have hsmin_icc' := ext_mem_Icc hτ'r smin
              have hm_range : m ∈ Set.range τ' := by rw [hτ'r]; exact ⟨by omega, by omega⟩
              rcases hm_range with ⟨u, rfl⟩
              have huI : u ∈ I := by
                have huT : u ∉ T := by
                  intro huT
                  by_cases huP : u ∈ Pred
                  · have hidx_u : idxT τ u < d := (hPred_iff_idxT τ hτ u huT).mp huP
                    have hu_eq : τ' u = τ u := by rw [hτ'T u huT]; dsimp only [newT]; rw [if_neg (by omega)]
                    have hlt := hPred_lt_Succ τ hτ u huP smin hsmin
                    omega
                  · have huS : u ∈ Succ := by
                      rcases (Finset.mem_filter.mp huT).2 with h1 | h2
                      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩ : u ∈ Pred) huP
                      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
                    have hle : τ smin ≤ τ u := by rw [← hsmin_eq]; exact Finset.inf'_le τ huS
                    have hle' : τ' smin ≤ τ' u := by
                      rcases eq_or_lt_of_le hle with heq | hlt
                      · rw [hinj heq]
                      · exact le_of_lt (by rw [hτ'T smin hsminT, hτ'T u huT]; exact hnew_ord smin hsminT u huT hlt)
                    omega
                exact (Finset.mem_union.mp (hTI_union.symm ▸ Finset.mem_univ u)).resolve_left huT
              refine Finset.mem_image_of_mem τ' (Finset.mem_filter.mpr ⟨huI, ?_⟩)
              have hfilt : (T.filter fun y => τ' y < τ' u) = Pred := by
                ext y
                simp only [Finset.mem_filter, T, Pred, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨h1 | h2, hyu⟩
                  · exact h1
                  · have hyS : y ∈ Succ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
                    have hyT : y ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h2⟩
                    have hle : τ smin ≤ τ y := by rw [← hsmin_eq]; exact Finset.inf'_le τ hyS
                    have hle' : τ' smin ≤ τ' y := by
                      rcases eq_or_lt_of_le hle with heq | hlt
                      · rw [hinj heq]
                      · exact le_of_lt (by rw [hτ'T smin hsminT, hτ'T y hyT]; exact hnew_ord smin hsminT y hyT hlt)
                    omega
                · intro h1
                  refine ⟨Or.inl h1, ?_⟩
                  have hyP : y ∈ Pred := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
                  have hyT : y ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h1⟩
                  have hidx_y : idxT τ y < d := (hPred_iff_idxT τ hτ y hyT).mp hyP
                  have hy_eq : τ' y = τ y := by rw [hτ'T y hyT]; dsimp only [newT]; rw [if_neg (by omega)]
                  have hlt := hPred_lt_Succ τ hτ y hyP smin hsmin
                  omega
              dsimp only [gap, d]; rw [hfilt]
            have hle := Finset.card_le_card hIco_sub
            rw [Nat.card_Ico, Finset.card_image_of_injective _ hinj'] at hle
            dsimp only [g]; omega
          exact ⟨τ', Finset.mem_filter.mpr ⟨hτ'EQ, hrg'⟩, hτ'T, hτ'idxI, hτ'idxT⟩
        choose Φ hΦ_mem hΦ_T hΦ_idxI hΦ_idxT using hex_map
        refine Finset.card_le_card_of_injOn (fun τ => if h : τ ∈ EQ.filter fun τ => r ≤ g τ j then Φ τ h else τ)
          (fun τ hτ => by
            have hτ' : τ ∈ EQ.filter fun τ => r ≤ g τ j := Finset.mem_coe.mp hτ
            simp only [hτ', ↓reduceDIte]
            exact Finset.mem_coe.mpr (hΦ_mem τ hτ')) ?_
        intro τ₁ h₁' τ₂ h₂' heq
        have h₁ : τ₁ ∈ EQ.filter fun τ => r ≤ g τ j := Finset.mem_coe.mp h₁'
        have h₂ : τ₂ ∈ EQ.filter fun τ => r ≤ g τ j := Finset.mem_coe.mp h₂'
        dsimp only at heq
        simp only [h₁, h₂, ↓reduceDIte] at heq
        have hτ₁ : τ₁ ∈ EQ := (Finset.mem_filter.mp h₁).1
        have hτ₂ : τ₂ ∈ EQ := (Finset.mem_filter.mp h₂).1
        have hT_eq : ∀ x ∈ T, τ₁ x = τ₂ x := by
          intro x hxT
          have h1 := hΦ_T τ₁ h₁ x hxT
          have h2 := hΦ_T τ₂ h₂ x hxT
          have hidx : idxT τ₁ x = idxT τ₂ x := by
            rw [← hΦ_idxT τ₁ h₁ x hxT, ← hΦ_idxT τ₂ h₂ x hxT, heq]
          rw [heq] at h1
          have h12 : (if d ≤ idxT τ₁ x ∧ idxT τ₁ x < j then τ₁ x + r else τ₁ x) =
              (if d ≤ idxT τ₂ x ∧ idxT τ₂ x < j then τ₂ x + r else τ₂ x) := h1.symm.trans h2
          rw [hidx] at h12
          split_ifs at h12 <;> omega
        have hI_eq : ∀ u ∈ I, τ₁ u = τ₂ u := by
          intro u huI
          have hidx_eq : idxI τ₁ u = idxI τ₂ u := by
            rw [← hΦ_idxI τ₁ h₁ u huI, ← hΦ_idxI τ₂ h₂ u huI, heq]
          by_contra hne
          have h_same_below : ∀ m : ℕ, (I.filter fun w => τ₁ w < m).card = (I.filter fun w => τ₂ w < m).card := by
            intro m
            have hcnt : ∀ τ ∈ EQ, (T.filter fun y => τ y < m).card + (I.filter fun w => τ w < m).card = min (m - 1) q := by
              intro τ hτ
              have hdisj : Disjoint (T.filter fun y => τ y < m) (I.filter fun w => τ w < m) :=
                Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hTI_disj
              rw [← Finset.card_union_of_disjoint hdisj, ← Finset.filter_union, hTI_union]
              have himg : ((Finset.univ.filter fun y : Q => τ y < m).image τ) = Finset.Ico 1 (min m (q + 1)) := by
                ext k
                simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
                constructor
                · rintro ⟨y, hy, rfl⟩
                  have := ext_mem_Icc ((hmemEQ τ).mp hτ) y
                  omega
                · rintro ⟨hk1, hkm⟩
                  have hmem : k ∈ Set.range τ := by rw [(hmemEQ τ).mp hτ]; exact ⟨hk1, by omega⟩
                  rcases hmem with ⟨y, rfl⟩; exact ⟨y, by omega, rfl⟩
              rw [← Finset.card_image_of_injective _ (ext_injective ((hmemEQ τ).mp hτ)), himg, Nat.card_Ico]
              omega
            have hTfilt : (T.filter fun y => τ₁ y < m) = (T.filter fun y => τ₂ y < m) := by
              ext y; simp only [Finset.mem_filter]
              exact and_congr_right fun hyT => by rw [hT_eq y hyT]
            have hc1 := hcnt τ₁ hτ₁
            have hc2 := hcnt τ₂ hτ₂
            rw [hTfilt] at hc1; omega
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hu_in_I2 : ∃ w ∈ I, τ₂ w = τ₁ u := by
              have hmem : τ₁ u ∈ Set.range τ₂ := by
                rw [(hmemEQ τ₂).mp hτ₂]; exact ext_mem_Icc ((hmemEQ τ₁).mp hτ₁) u
              rcases hmem with ⟨w, hw⟩
              have hwI : w ∈ I := by
                by_contra hwI
                have hwT : w ∈ T := (Finset.mem_union.mp (hTI_union.symm ▸ Finset.mem_univ w)).resolve_right hwI
                rw [← hT_eq w hwT] at hw
                exact Finset.disjoint_left.mp hTI_disj hwT (ext_injective ((hmemEQ τ₁).mp hτ₁) hw ▸ huI)
              exact ⟨w, hwI, hw⟩
            rcases hu_in_I2 with ⟨w, hwI, hweq⟩
            have hstrict : (I.filter fun z => τ₂ z < τ₁ u).card < (I.filter fun z => τ₂ z < τ₂ u).card := by
              refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                ⟨fun z hz => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, lt_trans (Finset.mem_filter.mp hz).2 hlt⟩,
                 fun h => by
                   have : w ∈ I.filter fun z => τ₂ z < τ₂ u := Finset.mem_filter.mpr ⟨hwI, hweq.symm ▸ hlt⟩
                   rw [← h] at this; exact lt_irrefl _ (hweq ▸ (Finset.mem_filter.mp this).2)⟩)
            have hsb := h_same_below (τ₁ u)
            dsimp only [idxI] at hidx_eq; omega
          · have hu_in_I1 : ∃ w ∈ I, τ₁ w = τ₂ u := by
              have hmem : τ₂ u ∈ Set.range τ₁ := by
                rw [(hmemEQ τ₁).mp hτ₁]; exact ext_mem_Icc ((hmemEQ τ₂).mp hτ₂) u
              rcases hmem with ⟨w, hw⟩
              have hwI : w ∈ I := by
                by_contra hwI
                have hwT : w ∈ T := (Finset.mem_union.mp (hTI_union.symm ▸ Finset.mem_univ w)).resolve_right hwI
                rw [hT_eq w hwT] at hw
                exact Finset.disjoint_left.mp hTI_disj hwT (ext_injective ((hmemEQ τ₂).mp hτ₂) hw ▸ huI)
              exact ⟨w, hwI, hw⟩
            rcases hu_in_I1 with ⟨w, hwI, hweq⟩
            have hstrict : (I.filter fun z => τ₁ z < τ₂ u).card < (I.filter fun z => τ₁ z < τ₁ u).card := by
              refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                ⟨fun z hz => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, lt_trans (Finset.mem_filter.mp hz).2 hgt⟩,
                 fun h => by
                   have : w ∈ I.filter fun z => τ₁ z < τ₁ u := Finset.mem_filter.mpr ⟨hwI, hweq.symm ▸ hgt⟩
                   rw [← h] at this; exact lt_irrefl _ (hweq ▸ (Finset.mem_filter.mp this).2)⟩)
            have hsb := h_same_below (τ₂ u)
            dsimp only [idxI] at hidx_eq; omega
        ext u
        by_cases huT : u ∈ T
        · exact hT_eq u huT
        · exact hI_eq u ((Finset.mem_union.mp (hTI_union.symm ▸ Finset.mem_univ u)).resolve_left huT)
  -- Combine gap dominance to get n * |EQ| ≤ (t + 1) * |E|
  have hE_ratio : n * EQ.card ≤ (t + 1) * E.card := by
    have hI_sum : I.card * EQ.card ≤ (t + 1) * ∑ τ ∈ EQ, g τ d := by
      have h1 : ∀ τ ∈ EQ, ∑ j ∈ Finset.range (t + 1), g τ j = I.card := by
        intro τ _
        dsimp only [g]
        rw [← Finset.card_biUnion]
        · congr 1; ext u
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
          constructor
          · rintro ⟨_, _, hu, _⟩; exact hu
          · intro hu; exact ⟨gap τ u, Nat.lt_succ_of_le (hgap_le_t τ u), hu, rfl⟩
        · intro j₁ _ j₂ _ hne
          exact Finset.disjoint_left.mpr fun u h1 h2 =>
            hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      calc I.card * EQ.card
          = ∑ τ ∈ EQ, I.card := by simp [mul_comm]
        _ = ∑ τ ∈ EQ, ∑ j ∈ Finset.range (t + 1), g τ j := (Finset.sum_congr rfl h1).symm
        _ = ∑ j ∈ Finset.range (t + 1), ∑ τ ∈ EQ, g τ j := Finset.sum_comm
        _ ≤ ∑ _j ∈ Finset.range (t + 1), ∑ τ ∈ EQ, g τ d :=
            Finset.sum_le_sum fun j hj => hgap_sum_le j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
        _ = (t + 1) * ∑ τ ∈ EQ, g τ d := by simp
    have hE_eq : E.card = (∑ τ ∈ EQ, g τ d) + EQ.card := by
      rw [hE_eq_sum, Finset.sum_congr rfl hs_legal_card, Finset.sum_add_distrib]
      simp
    have hn_decomp : n = I.card + (t + 1) := by dsimp only [t]; omega
    rw [hn_decomp, add_mul, hE_eq, mul_add]
    omega
  -- Step 3: Sort C as a strictly monotone sequence c : Fin m → P and bound each C-gap by (k + 1) * |EQ|
  let Cfin : Finset P := Finset.univ.filter fun x : P => x ∈ C
  let m : ℕ := Cfin.card
  have hm_pos : 0 < m := by
    by_contra hm0
    have hCemp : Cfin = ∅ := Finset.card_eq_zero.mp (by omega)
    have hk_all : k = I.card := by
      dsimp only [k, IC]
      congr 1; ext u
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro _ huC
      have : u.1 ∈ Cfin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huC⟩
      rw [hCemp] at this; exact Finset.notMem_empty _ this
    have h1 : n ≤ (k + 1) * (t + 1) := by
      have : n = k + t + 1 := by dsimp only [t]; omega
      nlinarith
    have hn_pos : 0 < n := by omega
    have h3 : 3 * n ≤ 3 * ((k + 1) * (t + 1)) := Nat.mul_le_mul_left 3 h1
    linarith
  letI : LinearOrder Cfin :=
    { toPartialOrder := inferInstance
      le_total := fun a b => hC_chain a.1 (Finset.mem_filter.mp a.2).2 b.1 (Finset.mem_filter.mp b.2).2
      toDecidableLE := Classical.decRel _ }
  have hCcard_ft : Fintype.card Cfin = m := Fintype.card_coe Cfin
  let isoC : Fin m ≃o Cfin := Fintype.orderIsoFinOfCardEq Cfin hCcard_ft
  let c : Fin m → P := fun i => (isoC i).1
  have hc_mem : ∀ i : Fin m, c i ∈ C := fun i => (Finset.mem_filter.mp (isoC i).2).2
  have hc_mono : StrictMono c := fun i j hij => isoC.strictMono hij
  have hc_surj : ∀ x ∈ C, ∃ i : Fin m, c i = x := by
    intro x hx
    have hxC : x ∈ Cfin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
    exact ⟨isoC.symm ⟨x, hxC⟩, congrArg Subtype.val (OrderIso.apply_symm_apply isoC ⟨x, hxC⟩)⟩
  -- General slot bound for any gap subset S_r ⊆ s_legal τ
  have hslot_bound : ∀ (τ : Q →o ℕ) (hτ : τ ∈ EQ) (Sr : Finset ℕ)
      (hsub : Sr ⊆ s_legal τ)
      (hgap_noC : ∀ r₁ ∈ Sr, ∀ r₂ ∈ Sr, r₁ < r₂ → ∀ u : Q, τ u = r₁ → u.1 ∉ C),
      Sr.card ≤ k + 1 := by
    intro τ hτ Sr hsub hgap_noC
    by_cases hne : Sr.Nonempty
    · let rmax := Sr.max' hne
      have hrmax_mem : rmax ∈ Sr := Finset.max'_mem Sr hne
      have herase_sub : Sr.erase rmax ⊆ IC.image τ := by
        intro r₁ hr₁
        have hr₁_mem : r₁ ∈ Sr := Finset.mem_of_mem_erase hr₁
        have hr₁_ne : r₁ ≠ rmax := Finset.ne_of_mem_erase hr₁
        have hr₁_lt : r₁ < rmax := lt_of_le_of_ne (Finset.le_max' Sr r₁ hr₁_mem) hr₁_ne
        have h1_leg := Finset.mem_filter.mp (hsub hr₁_mem)
        have h2_leg := Finset.mem_filter.mp (hsub hrmax_mem)
        have hr₁_icc := Finset.mem_Icc.mp h1_leg.1
        have hr₂_icc := Finset.mem_Icc.mp h2_leg.1
        have hr₁_range : r₁ ∈ Set.range τ := by rw [(hmemEQ τ).mp hτ]; exact ⟨hr₁_icc.1, by omega⟩
        rcases hr₁_range with ⟨u, hu⟩
        have huI : u ∈ I := by
          have huT : u ∉ T := by
            intro huT
            rcases (Finset.mem_filter.mp huT).2 with hlt | hgt
            · have := h1_leg.2.1 u hlt; omega
            · have := h2_leg.2.2 u hgt; omega
          exact (Finset.mem_union.mp (hTI_union.symm ▸ Finset.mem_univ u)).resolve_left huT
        have huC : u.1 ∉ C := hgap_noC r₁ hr₁_mem rmax hrmax_mem hr₁_lt u hu
        exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨huI, huC⟩, hu⟩
      have hle := Finset.card_le_card herase_sub
      rw [Finset.card_erase_of_mem hrmax_mem, Finset.card_image_of_injective _ (ext_injective ((hmemEQ τ).mp hτ))] at hle
      dsimp only [k]; omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  -- Define cumulative counts F 0 = 0, F (i+1) = #{σ ∈ E | σ v < σ (c i)} for i < m, F (m+1) = E.card
  let F : ℕ → ℕ := fun i =>
    if i = 0 then 0
    else if hi : i ≤ m then (E.filter fun σ => σ v < σ (c ⟨i - 1, by omega⟩)).card
    else E.card
  have hF0 : F 0 = 0 := by simp [F]
  have hFm1 : F (m + 1) = E.card := by simp [F, Nat.not_succ_le_self]
  have hF_step : ∀ i ≤ m, F i ≤ F (i + 1) ∧ F (i + 1) - F i ≤ (k + 1) * EQ.card := by
    intro i hi
    -- Express the difference as the card of a subset G_i ⊆ E
    let Gi : Finset (P →o ℕ) :=
      if hi0 : i = 0 then E.filter fun σ => σ v < σ (c ⟨0, hm_pos⟩)
      else if him : i < m then E.filter fun σ => σ (c ⟨i - 1, by omega⟩) < σ v ∧ σ v < σ (c ⟨i, him⟩)
      else E.filter fun σ => σ (c ⟨m - 1, by omega⟩) < σ v
    have hF_diff : F i + Gi.card = F (i + 1) := by
      by_cases hi0 : i = 0
      · subst hi0
        have h1 : F 1 = (E.filter fun σ => σ v < σ (c ⟨0, hm_pos⟩)).card := by
          simp [F, Nat.succ_le_iff.mpr hm_pos]
        simp [F, Gi, h1]
      · by_cases him : i < m
        · have hFi : F i = (E.filter fun σ => σ v < σ (c ⟨i - 1, by omega⟩)).card := by
            simp [F, hi0, le_of_lt him]
          have hFi1 : F (i + 1) = (E.filter fun σ => σ v < σ (c ⟨i, him⟩)).card := by
            simp [F, him]
          have hGi : Gi = E.filter fun σ => σ (c ⟨i - 1, by omega⟩) < σ v ∧ σ v < σ (c ⟨i, him⟩) := by
            simp [Gi, hi0, him]
          rw [hFi, hFi1, hGi]
          have hdisj : Disjoint (E.filter fun σ => σ v < σ (c ⟨i - 1, by omega⟩))
              (E.filter fun σ => σ (c ⟨i - 1, by omega⟩) < σ v ∧ σ v < σ (c ⟨i, him⟩)) :=
            Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2.1
          rw [← Finset.card_union_of_disjoint hdisj]
          congr 1; ext σ
          simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨hσ, hlt⟩ | ⟨hσ, _, hlt⟩)
            · exact ⟨hσ, lt_of_lt_of_le hlt (σ.monotone (hc_mono (Fin.mk_lt_mk.mpr (by omega))).le)⟩
            · exact ⟨hσ, hlt⟩
          · rintro ⟨hσ, hlt⟩
            have hne : σ v ≠ σ (c ⟨i - 1, by omega⟩) := fun h =>
              (hC_inc _ (hc_mem _)).1 (le_of_eq (ext_injective ((hmemE σ).mp hσ) h))
            rcases lt_or_gt_of_ne hne with h1 | h2
            · exact Or.inl ⟨hσ, h1⟩
            · exact Or.inr ⟨hσ, h2, hlt⟩
        · have him_eq : i = m := by omega
          subst him_eq
          have hFi : F m = (E.filter fun σ => σ v < σ (c ⟨m - 1, by omega⟩)).card := by
            simp [F, hi0]
          have hGi : Gi = E.filter fun σ => σ (c ⟨m - 1, by omega⟩) < σ v := by
            simp [Gi, hi0]
          rw [hFi, hFm1, hGi]
          have hdisj : Disjoint (E.filter fun σ => σ v < σ (c ⟨m - 1, by omega⟩))
              (E.filter fun σ => σ (c ⟨m - 1, by omega⟩) < σ v) :=
            Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2
          rw [← Finset.card_union_of_disjoint hdisj]
          congr 1; ext σ
          simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨hσ, _⟩ | ⟨hσ, _⟩) <;> exact hσ
          · intro hσ
            have hne : σ v ≠ σ (c ⟨m - 1, by omega⟩) := fun h =>
              (hC_inc _ (hc_mem _)).1 (le_of_eq (ext_injective ((hmemE σ).mp hσ) h))
            rcases lt_or_gt_of_ne hne with h1 | h2
            · exact Or.inl ⟨hσ, h1⟩
            · exact Or.inr ⟨hσ, h2⟩
    refine ⟨by omega, ?_⟩
    rw [show F (i + 1) - F i = Gi.card by omega]
    -- Count Gi by fibers over τ ∈ EQ
    let cQ : Fin m → Q := fun l => ⟨c l, fun h => (hC_inc _ (hc_mem l)).2 (le_of_eq h)⟩
    let fiber : (Q →o ℕ) → Finset ℕ := fun τ =>
      (s_legal τ).filter fun r =>
        if hi0 : i = 0 then r ≤ τ (cQ ⟨0, hm_pos⟩)
        else if him : i < m then
          τ (cQ ⟨i - 1, by omega⟩) < r ∧ r ≤ τ (cQ ⟨i, him⟩)
        else τ (cQ ⟨m - 1, by omega⟩) < r
    have hGi_card : Gi.card ≤ ∑ τ ∈ EQ, (fiber τ).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_le_card_of_injOn (fun σ => ⟨del σ, σ v⟩) ?_ ?_
      · intro σ hσGi'
        have hσGi : σ ∈ Gi := Finset.mem_coe.mp hσGi'
        have hσE : σ ∈ E := by
          dsimp only [Gi] at hσGi
          split_ifs at hσGi <;> exact (Finset.mem_filter.mp hσGi).1
        have hdm := hdel_mem σ hσE
        refine Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨hdm.1, Finset.mem_filter.mpr ⟨hdm.2, ?_⟩⟩)
        have hcmp : ∀ (j : Fin m),
            (σ v < σ (c j) ↔ σ v ≤ del σ (cQ j)) ∧
            (σ (c j) < σ v ↔ del σ (cQ j) < σ v) := by
          intro j
          have hne : σ (c j) ≠ σ v := fun h =>
            (hC_inc _ (hc_mem j)).2 (le_of_eq (ext_injective ((hmemE σ).mp hσE) h))
          change (σ v < σ (c j) ↔ σ v ≤ (if σ (c j) < σ v then σ (c j) else σ (c j) - 1)) ∧
            (σ (c j) < σ v ↔ (if σ (c j) < σ v then σ (c j) else σ (c j) - 1) < σ v)
          by_cases hlt : σ (c j) < σ v
          · simp [hlt]; omega
          · simp [hlt]; omega
        dsimp only [Gi] at hσGi
        split_ifs with hi0 him
        · rw [dif_pos hi0] at hσGi
          exact (hcmp ⟨0, hm_pos⟩).1.mp (Finset.mem_filter.mp hσGi).2
        · rw [dif_neg hi0, dif_pos him] at hσGi
          have h := (Finset.mem_filter.mp hσGi).2
          exact ⟨(hcmp ⟨i - 1, by omega⟩).2.mp h.1, (hcmp ⟨i, him⟩).1.mp h.2⟩
        · rw [dif_neg hi0, dif_neg him] at hσGi
          exact (hcmp ⟨m - 1, by omega⟩).2.mp (Finset.mem_filter.mp hσGi).2
      · intro σ₁ h₁' σ₂ h₂' heq
        have h₁ : σ₁ ∈ Gi := Finset.mem_coe.mp h₁'
        have h₂ : σ₂ ∈ Gi := Finset.mem_coe.mp h₂'
        have hσ₁ : σ₁ ∈ E := by dsimp only [Gi] at h₁; split_ifs at h₁ <;> exact (Finset.mem_filter.mp h₁).1
        have hσ₂ : σ₂ ∈ E := by dsimp only [Gi] at h₂; split_ifs at h₂ <;> exact (Finset.mem_filter.mp h₂).1
        dsimp only at heq
        have hdel_eq : del σ₁ = del σ₂ := congrArg Sigma.fst heq
        have hv_eq : σ₁ v = σ₂ v := congrArg Sigma.snd heq
        ext x
        rw [← hins_del σ₁ hσ₁ x, ← hins_del σ₂ hσ₂ x, hdel_eq, hv_eq]
    refine le_trans hGi_card ?_
    calc ∑ τ ∈ EQ, (fiber τ).card
        ≤ ∑ _τ ∈ EQ, (k + 1) := by
          refine Finset.sum_le_sum fun τ hτ => hslot_bound τ hτ (fiber τ) (Finset.filter_subset _ _) ?_
          intro r₁ hr₁ r₂ hr₂ hlt u hu huC
          rcases hc_surj u.1 huC with ⟨j, hj⟩
          have hf1 := (Finset.mem_filter.mp hr₁).2
          have hf2 := (Finset.mem_filter.mp hr₂).2
          have hu_eq : u = cQ j := Subtype.ext hj.symm
          rw [hu_eq] at hu
          by_cases hi0 : i = 0
          · simp only [hi0, ↓reduceDIte] at hf1 hf2
            have hle : cQ ⟨0, hm_pos⟩ ≤ cQ j := hc_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le j.val))
            have := τ.monotone hle
            omega
          · by_cases him : i < m
            · simp only [hi0, him, ↓reduceDIte] at hf1 hf2
              by_cases hj_le : j.val ≤ i - 1
              · have hle : cQ j ≤ cQ ⟨i - 1, by omega⟩ := hc_mono.monotone (Fin.mk_le_mk.mpr hj_le)
                have := τ.monotone hle
                omega
              · have hle : cQ ⟨i, him⟩ ≤ cQ j := hc_mono.monotone (Fin.mk_le_mk.mpr (by omega))
                have := τ.monotone hle
                omega
            · simp only [hi0, him, ↓reduceDIte] at hf1 hf2
              have hle : cQ j ≤ cQ ⟨m - 1, by omega⟩ := hc_mono.monotone (Fin.mk_le_mk.mpr (by omega))
              have := τ.monotone hle
              omega
      _ = (k + 1) * EQ.card := by simp [mul_comm]
  -- Each step satisfies 3 * (F (i + 1) - F i) ≤ E.card
  have hstep_third : ∀ i ≤ m, 3 * (F (i + 1) - F i) ≤ E.card := by
    intro i hi
    have h1 := (hF_step i hi).2
    have h2 : 3 * (k + 1) * (t + 1) * EQ.card ≤ n * EQ.card := Nat.mul_le_mul_right EQ.card hcrit'
    have h3 : (t + 1) * (3 * (F (i + 1) - F i)) ≤ (t + 1) * E.card := by
      calc (t + 1) * (3 * (F (i + 1) - F i))
          = 3 * (t + 1) * (F (i + 1) - F i) := by ring
        _ ≤ 3 * (t + 1) * ((k + 1) * EQ.card) := Nat.mul_le_mul_left _ h1
        _ = 3 * (k + 1) * (t + 1) * EQ.card := by ring
        _ ≤ n * EQ.card := h2
        _ ≤ (t + 1) * E.card := hE_ratio
    exact Nat.le_of_mul_le_mul_left h3 (Nat.succ_pos t)
  -- Step 4: Discrete IVT along F 0 = 0 .. F (m + 1) = E.card
  have hex_j : ∃ j : ℕ, 1 ≤ j ∧ j ≤ m ∧ E.card ≤ 3 * F j ∧ 3 * F j ≤ 2 * E.card := by
    have hex_ge : ∃ j : ℕ, E.card ≤ 3 * F j := ⟨m + 1, by rw [hFm1]; omega⟩
    let j := Nat.find hex_ge
    have hj_ge : E.card ≤ 3 * F j := Nat.find_spec hex_ge
    have hj_ne0 : j ≠ 0 := by intro h; rw [h, hF0] at hj_ge; omega
    have hj_lt : 3 * F (j - 1) < E.card := not_le.mp (Nat.find_min hex_ge (by omega))
    have hj_le_m1 : j ≤ m + 1 := Nat.find_min' hex_ge (by rw [hFm1]; omega)
    have hstep := hstep_third (j - 1) (by omega)
    have hmono := (hF_step (j - 1) (by omega)).1
    rw [show j - 1 + 1 = j by omega] at hstep hmono
    have hj_hi : 3 * F j ≤ 2 * E.card := by omega
    have hj_le_m : j ≤ m := by
      by_contra hgt
      have hjm1 : j = m + 1 := by omega
      rw [hjm1, hFm1] at hj_hi
      omega
    exact ⟨j, by omega, hj_le_m, hj_ge, hj_hi⟩
  rcases hex_j with ⟨j, hj1, hjm, hlo, hhi⟩
  refine ⟨v, c ⟨j - 1, by omega⟩, ?_⟩
  have hFj_eq : F j = (E.filter fun σ => σ v < σ (c ⟨j - 1, by omega⟩)).card := by
    simp [F, show j ≠ 0 by omega, hjm]
  have hAcard : ({σ ∈ {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 n} | σ v < σ (c ⟨j - 1, by omega⟩)}).ncard = F j := by
    rw [hFj_eq]
    have hsub : {σ ∈ {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 n} | σ v < σ (c ⟨j - 1, by omega⟩)} =
        ((E.filter fun σ => σ v < σ (c ⟨j - 1, by omega⟩)) : Set (P →o ℕ)) := by
      ext σ; simp [E]
    rw [hsub, Set.ncard_coe_finset]
  rw [hAcard, hEcard]
  have hEq_pos : (0 : ℚ) < (E.card : ℚ) := by exact_mod_cast hEpos
  constructor
  · rw [le_div_iff₀ hEq_pos]
    have : (E.card : ℚ) ≤ 3 * (F j : ℚ) := by exact_mod_cast hlo
    linarith
  · rw [div_le_iff₀ hEq_pos]
    have : 3 * (F j : ℚ) ≤ 2 * (E.card : ℚ) := by exact_mod_cast hhi
    linarith

def H1 : Prop := ∀ (P : Type) [Finite P] [PartialOrder P] [DecidableEq P]
    (not_total : ¬ Std.Total (α := P) (· ≤ ·))
    (three : ∃ a b c : P, ¬ a ≤ b ∧ ¬ b ≤ a ∧ ¬ a ≤ c ∧ ¬ c ≤ a ∧ ¬ b ≤ c ∧ ¬ c ≤ b)
    (fat_min : ∃ m : P, (∀ y : P, ¬ y < m) ∧ 7 ≤ Set.ncard {y : P | ¬ m ≤ y ∧ ¬ y ≤ m})
    (rigid : ∀ (e : P ≃o P) (x : P), e x = x)
    (no_chain_insert : ∀ (v : P) (C : Set P),
      (∀ c ∈ C, ¬ v ≤ c ∧ ¬ c ≤ v) → (∀ a ∈ C, ∀ b ∈ C, a ≤ b ∨ b ≤ a) →
      Nat.card P < 3 * (Set.ncard ({y : P | ¬ v ≤ y ∧ ¬ y ≤ v} \ C) + 1) *
        (Set.ncard {y : P | y < v ∨ v < y} + 1))
    (E : Set (P →o ℕ)) (hE : ∀ f, f ∈ E ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (few_exchanges : ∀ x y : P, x ≠ y → 3 * {f ∈ E |
      Monotone ((f : P → ℕ) ∘ Equiv.swap x y)}.ncard < 2 * E.ncard),
    ∃ x y : P, ({f ∈ E | f x < f y}.ncard / E.ncard : ℚ) ∈ Set.Icc (1/3) (2/3)

def H2 : Prop := ∀ (P : Type) [Finite P] [PartialOrder P] [DecidableEq P]
    (not_total : ¬ Std.Total (α := P) (· ≤ ·))
    (three : ∃ a b c : P, ¬ a ≤ b ∧ ¬ b ≤ a ∧ ¬ a ≤ c ∧ ¬ c ≤ a ∧ ¬ b ≤ c ∧ ¬ c ≤ b)
    (fat : ∃ x : P, 7 ≤ Set.ncard {y : P | ¬ x ≤ y ∧ ¬ y ≤ x})
    (thin_min : ∀ m : P, (∀ y : P, ¬ y < m) → Set.ncard {y : P | ¬ m ≤ y ∧ ¬ y ≤ m} ≤ 6)
    (rigid : ∀ (e : P ≃o P) (x : P), e x = x)
    (no_chain_insert : ∀ (v : P) (C : Set P),
      (∀ c ∈ C, ¬ v ≤ c ∧ ¬ c ≤ v) → (∀ a ∈ C, ∀ b ∈ C, a ≤ b ∨ b ≤ a) →
      Nat.card P < 3 * (Set.ncard ({y : P | ¬ v ≤ y ∧ ¬ y ≤ v} \ C) + 1) *
        (Set.ncard {y : P | y < v ∨ v < y} + 1))
    (E : Set (P →o ℕ)) (hE : ∀ f, f ∈ E ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (few_exchanges : ∀ x y : P, x ≠ y → 3 * {f ∈ E |
      Monotone ((f : P → ℕ) ∘ Equiv.swap x y)}.ncard < 2 * E.ncard),
    ∃ x y : P, ({f ∈ E | f x < f y}.ncard / E.ncard : ℚ) ∈ Set.Icc (1/3) (2/3)

theorem main : H1 → H2 → OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R1_H3_R1.H2 := by
  intro h1 h2 P _ _ _ not_total three fat rigid E hE few_exchanges
  by_cases hci : ∃ (v : P) (C : Set P),
      (∀ c ∈ C, ¬ v ≤ c ∧ ¬ c ≤ v) ∧ (∀ a ∈ C, ∀ b ∈ C, a ≤ b ∨ b ≤ a) ∧
      3 * (Set.ncard ({y : P | ¬ v ≤ y ∧ ¬ y ≤ v} \ C) + 1) *
        (Set.ncard {y : P | y < v ∨ v < y} + 1) ≤ Nat.card P
  · rcases hci with ⟨v, C, hC_inc, hC_chain, hcrit⟩
    exact chain_insertion_balanced v C hC_inc hC_chain hcrit E hE
  · have hno_ci : ∀ (v : P) (C : Set P),
        (∀ c ∈ C, ¬ v ≤ c ∧ ¬ c ≤ v) → (∀ a ∈ C, ∀ b ∈ C, a ≤ b ∨ b ≤ a) →
        Nat.card P < 3 * (Set.ncard ({y : P | ¬ v ≤ y ∧ ¬ y ≤ v} \ C) + 1) *
          (Set.ncard {y : P | y < v ∨ v < y} + 1) := by
      intro v C h1' h2'
      by_contra hle
      exact hci ⟨v, C, h1', h2', not_lt.mp hle⟩
    by_cases hfm : ∃ m : P, (∀ y : P, ¬ y < m) ∧ 7 ≤ Set.ncard {y : P | ¬ m ≤ y ∧ ¬ y ≤ m}
    · exact h1 P not_total three hfm rigid hno_ci E hE few_exchanges
    · have htm : ∀ m : P, (∀ y : P, ¬ y < m) → Set.ncard {y : P | ¬ m ≤ y ∧ ¬ y ≤ m} ≤ 6 := by
        intro m hm
        by_contra hgt
        exact hfm ⟨m, hm, by omega⟩
      exact h2 P not_total three fat htm rigid hno_ci E hE few_exchanges

end OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R1_H3_R1_H2_R1
