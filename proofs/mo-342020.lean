import OMAStatements.S_mo_342020

section Part1Section

/-!
# Part 1 of `mo-342020`: Longest Element and Bruhat Order Foundations on `S_n`

Proves for all `n : ℕ` and `x, y, z : Equiv.Perm (Fin n)`:
- `longestPerm n * longestPerm n = 1`
- `coxeterLen (longestPerm n * x) + coxeterLen x = n * (n - 1) / 2`
- `BruhatLe x y ↔ BruhatLe (longestPerm n * y) (longestPerm n * x)`
- `BruhatLe` reflexivity, transitivity, and antisymmetry.
-/

namespace OMA.S_mo_342020.Part1

private lemma longestPerm_mul_self (n : ℕ) :
    longestPerm n * longestPerm n = 1 := by
  ext i
  simp [longestPerm]
  omega

private lemma card_lt_pairs (n : ℕ) :
    (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).card = n * (n - 1) / 2 := by
  let Slt := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)
  let Sgt := Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1)
  let Sdiag := Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)
  have hcard_eq : Slt.card = Sgt.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [Slt, Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      cases p₁; cases p₂
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · intro q hq
      refine ⟨(q.2, q.1), ?_, ?_⟩
      · simp only [Slt, Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        exact hq
      · simp
  have hdiag : Sdiag.card = n := by
    have hbij : Sdiag.card = (Finset.univ : Finset (Fin n)).card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [Sdiag, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        exact Prod.ext h (hp₁.symm.trans (h.trans hp₂))
      · intro i _
        refine ⟨(i, i), ?_, rfl⟩
        simp [Sdiag]
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hdisj1 : Disjoint Slt Sgt := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Slt, Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    exact lt_asymm hp1 hp2
  have hdisj2 : Disjoint (Slt ∪ Sgt) Sdiag := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Slt, Sgt, Sdiag, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp1 hp2
    rcases hp1 with h | h <;> exact ne_of_lt h (by simp [hp2])
  have hunion : (Slt ∪ Sgt) ∪ Sdiag = Finset.univ := by
    ext p
    simp only [Slt, Sgt, Sdiag, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have htot : (Slt ∪ Sgt ∪ Sdiag).card = n * n := by
    rw [hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
    ← hcard_eq, hdiag] at htot
  cases n with
  | zero =>
    change Slt.card = 0
    omega
  | succ m =>
    have hmul : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := Nat.mul_succ (m + 1) m
    change Slt.card = (m + 1) * m / 2
    omega

private lemma coxeterLen_longest_add {n : ℕ} (x : Equiv.Perm (Fin n)) :
    coxeterLen (longestPerm n * x) + coxeterLen x = n * (n - 1) / 2 := by
  unfold coxeterLen
  let A := Finset.univ.filter
    (fun p : Fin n × Fin n => p.1 < p.2 ∧ (longestPerm n * x) p.2 < (longestPerm n * x) p.1)
  let B := Finset.univ.filter
    (fun p : Fin n × Fin n => p.1 < p.2 ∧ x p.2 < x p.1)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply,
      longestPerm, Equiv.coe_fn_mk, Fin.lt_def] at hpA hpB
    omega
  have hunion : A ∪ B = Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2) := by
    ext p
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.Perm.mul_apply, longestPerm, Equiv.coe_fn_mk, Fin.lt_def]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hlt
      have hne : (x p.1).val ≠ (x p.2).val := by
        intro heq
        have hpeq : p.1 = p.2 := x.injective (Fin.ext heq)
        exact ne_of_lt hlt (congrArg Fin.val hpeq)
      by_cases hcmp : (x p.2).val < (x p.1).val
      · exact Or.inr ⟨hlt, hcmp⟩
      · exact Or.inl ⟨hlt, by omega⟩
  change A.card + B.card = n * (n - 1) / 2
  rw [← Finset.card_union_of_disjoint hdisj, hunion]
  exact card_lt_pairs n

private lemma bruhatLe_longest_imp {n : ℕ} {x y : Equiv.Perm (Fin n)} (h : BruhatLe x y) :
    BruhatLe (longestPerm n * y) (longestPerm n * x) := by
  intro i j
  by_cases hj : j.val + 1 = n
  · have htop : ∀ w : Equiv.Perm (Fin n),
        Finset.univ.filter (fun a : Fin n => a ≤ i ∧ w a ≤ j) =
        Finset.univ.filter (fun a : Fin n => a ≤ i) := by
      intro w
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp, Fin.le_def]
      intro _
      omega
    rw [htop (longestPerm n * x), htop (longestPerm n * y)]
  · let j' : Fin n := ⟨n - 2 - j.val, by omega⟩
    have hcomp : ∀ w : Equiv.Perm (Fin n),
        (Finset.univ.filter (fun a : Fin n => a ≤ i ∧ (longestPerm n * w) a ≤ j)).card +
        (Finset.univ.filter (fun a : Fin n => a ≤ i ∧ w a ≤ j')).card =
        (Finset.univ.filter (fun a : Fin n => a ≤ i)).card := by
      intro w
      let U := Finset.univ.filter (fun a : Fin n => a ≤ i ∧ (longestPerm n * w) a ≤ j)
      let V := Finset.univ.filter (fun a : Fin n => a ≤ i ∧ w a ≤ j')
      have hdisj : Disjoint U V := by
        rw [Finset.disjoint_left]
        intro a haU haV
        simp only [U, V, j', Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply,
          longestPerm, Equiv.coe_fn_mk, Fin.le_def] at haU haV
        omega
      have hunion : U ∪ V = Finset.univ.filter (fun a : Fin n => a ≤ i) := by
        ext a
        simp only [U, V, j', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.Perm.mul_apply, longestPerm, Equiv.coe_fn_mk, Fin.le_def]
        constructor
        · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
        · intro ha
          by_cases hwa : (w a).val ≤ n - 2 - j.val
          · exact Or.inr ⟨ha, hwa⟩
          · exact Or.inl ⟨ha, by omega⟩
      change U.card + V.card = (Finset.univ.filter (fun a : Fin n => a ≤ i)).card
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hx := hcomp x
    have hy := hcomp y
    have hxy := h i j'
    omega

private lemma bruhatLe_longest_iff {n : ℕ} (x y : Equiv.Perm (Fin n)) :
    BruhatLe x y ↔ BruhatLe (longestPerm n * y) (longestPerm n * x) := by
  constructor
  · exact bruhatLe_longest_imp
  · intro h
    have h2 := bruhatLe_longest_imp h
    rw [← mul_assoc, longestPerm_mul_self, one_mul,
      ← mul_assoc, longestPerm_mul_self, one_mul] at h2
    exact h2

private lemma bruhatLe_antisymm {n : ℕ} {x y : Equiv.Perm (Fin n)}
    (hxy : BruhatLe x y) (hyx : BruhatLe y x) : x = y := by
  have hEq : ∀ i j : Fin n,
      (Finset.univ.filter (fun a : Fin n => a ≤ i ∧ x a ≤ j)).card =
      (Finset.univ.filter (fun a : Fin n => a ≤ i ∧ y a ≤ j)).card :=
    fun i j => Nat.le_antisymm (hyx i j) (hxy i j)
  have hiff : ∀ i j : Fin n, x i ≤ j ↔ y i ≤ j := by
    intro i j
    by_cases hi : i.val = 0
    · have hsingle : ∀ w : Equiv.Perm (Fin n),
          (Finset.univ.filter (fun a : Fin n => a ≤ i ∧ w a ≤ j)).card =
          if w i ≤ j then 1 else 0 := by
        intro w
        by_cases hw : w i ≤ j
        · rw [if_pos hw]
          have hset : Finset.univ.filter (fun a : Fin n => a ≤ i ∧ w a ≤ j) = {i} := by
            ext a
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · rintro ⟨ha, _⟩
              exact Fin.ext (by
                have : a.val ≤ i.val := ha
                omega)
            · rintro rfl
              exact ⟨le_rfl, hw⟩
          rw [hset, Finset.card_singleton]
        · rw [if_neg hw]
          have hset : Finset.univ.filter (fun a : Fin n => a ≤ i ∧ w a ≤ j) = ∅ := by
            ext a
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, not_and]
            intro ha
            have haeq : a = i := Fin.ext (by
              have : a.val ≤ i.val := ha
              omega)
            rw [haeq]
            exact hw
          rw [hset, Finset.card_empty]
      have h0 := hEq i j
      rw [hsingle x, hsingle y] at h0
      by_cases hx : x i ≤ j <;> by_cases hy : y i ≤ j <;> simp [hx, hy] at h0 ⊢
    · let i' : Fin n := ⟨i.val - 1, by omega⟩
      have hstep : ∀ w : Equiv.Perm (Fin n),
          (Finset.univ.filter (fun a : Fin n => a ≤ i ∧ w a ≤ j)).card =
          (Finset.univ.filter (fun a : Fin n => a ≤ i' ∧ w a ≤ j)).card +
            if w i ≤ j then 1 else 0 := by
        intro w
        let P := Finset.univ.filter (fun a : Fin n => a ≤ i' ∧ w a ≤ j)
        by_cases hw : w i ≤ j
        · rw [if_pos hw]
          have hni : i ∉ P := by
            simp only [P, i', Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, not_and]
            intro hle
            omega
          have hins : Finset.univ.filter (fun a : Fin n => a ≤ i ∧ w a ≤ j) = insert i P := by
            ext a
            simp only [P, i', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.le_def]
            constructor
            · rintro ⟨ha, hwa⟩
              by_cases hai : a = i
              · exact Or.inl hai
              · right
                have hne : a.val ≠ i.val := fun hv => hai (Fin.ext hv)
                exact ⟨by omega, hwa⟩
            · rintro (rfl | ⟨ha, hwa⟩)
              · exact ⟨le_rfl, hw⟩
              · exact ⟨by omega, hwa⟩
          rw [hins, Finset.card_insert_of_notMem hni]
        · rw [if_neg hw, Nat.add_zero]
          have heqset : Finset.univ.filter (fun a : Fin n => a ≤ i ∧ w a ≤ j) = P := by
            ext a
            simp only [P, i', Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
            constructor
            · rintro ⟨ha, hwa⟩
              have hne : a.val ≠ i.val := by
                intro hv
                exact hw (Fin.ext hv ▸ hwa)
              exact ⟨by omega, hwa⟩
            · rintro ⟨ha, hwa⟩
              exact ⟨by omega, hwa⟩
          rw [heqset]
      have h1 := hEq i j
      have h2 := hEq i' j
      rw [hstep x, hstep y, h2] at h1
      by_cases hx : x i ≤ j <;> by_cases hy : y i ≤ j <;> simp [hx, hy] at h1 ⊢
  ext i
  exact Nat.le_antisymm ((hiff i (y i)).2 le_rfl) ((hiff i (x i)).1 le_rfl)

theorem part1_longest_bruhat_foundations :
    ∀ (n : ℕ) (x y z : Equiv.Perm (Fin n)),
      longestPerm n * longestPerm n = 1 ∧
      coxeterLen (longestPerm n * x) + coxeterLen x = n * (n - 1) / 2 ∧
      (BruhatLe x y ↔ BruhatLe (longestPerm n * y) (longestPerm n * x)) ∧
      BruhatLe x x ∧
      (BruhatLe x y → BruhatLe y z → BruhatLe x z) ∧
      (BruhatLe x y → BruhatLe y x → x = y) := by
  intro n x y z
  refine ⟨longestPerm_mul_self n, coxeterLen_longest_add x, bruhatLe_longest_iff x y,
    fun _ _ => le_rfl, fun hxy hyz i j => le_trans (hyz i j) (hxy i j), bruhatLe_antisymm⟩

end OMA.S_mo_342020.Part1

end Part1Section

section Part2Section

namespace OMA.S_mo_342020.Part2

open OMA.S_mo_342020

private def bruhatRank {n : ℕ} (w : Equiv.Perm (Fin n)) (i j : Fin n) : ℕ :=
  (Finset.univ.filter (fun a : Fin n => a ≤ i ∧ w a ≤ j)).card

private lemma bruhatLe_refl {n : ℕ} (x : Equiv.Perm (Fin n)) : BruhatLe x x :=
  fun _ _ => le_rfl

private lemma bruhatLe_trans {n : ℕ} {x y z : Equiv.Perm (Fin n)}
    (hxy : BruhatLe x y) (hyz : BruhatLe y z) : BruhatLe x z :=
  fun i j => le_trans (hyz i j) (hxy i j)

private lemma bruhatRank_zero {n : ℕ} (w : Equiv.Perm (Fin n)) (a j : Fin n) (ha0 : a.val = 0) :
    bruhatRank w a j = if w a ≤ j then 1 else 0 := by
  unfold bruhatRank
  have hfa : Finset.univ.filter (fun b : Fin n => b ≤ a ∧ w b ≤ j) =
      if w a ≤ j then {a} else ∅ := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hba : b ≤ a ↔ b = a := by
      constructor
      · intro hle
        exact Fin.ext (by
          have : b.val ≤ a.val := hle
          omega)
      · intro heq; exact heq ▸ le_rfl
    by_cases hwa : w a ≤ j
    · simp only [hwa, ↓reduceIte, Finset.mem_singleton]
      constructor
      · intro ⟨h1, _⟩; exact hba.1 h1
      · intro h1; exact ⟨hba.2 h1, h1 ▸ hwa⟩
    · simp only [hwa, ↓reduceIte, Finset.notMem_empty, iff_false]
      intro ⟨h1, h2⟩
      exact hwa ((hba.1 h1) ▸ h2)
  rw [hfa]
  by_cases hwa : w a ≤ j <;> simp [hwa]

private lemma bruhatRank_pos {n : ℕ} (w : Equiv.Perm (Fin n)) (a j : Fin n) (ha0 : a.val ≠ 0) :
    bruhatRank w a j =
      bruhatRank w ⟨a.val - 1, by omega⟩ j + if w a ≤ j then 1 else 0 := by
  set a' : Fin n := ⟨a.val - 1, by omega⟩
  unfold bruhatRank
  by_cases hwa : w a ≤ j
  · simp only [hwa, ↓reduceIte]
    have hnot : a ∉ Finset.univ.filter (fun b : Fin n => b ≤ a' ∧ w b ≤ j) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
      intro hle _
      have : a.val ≤ a'.val := hle
      change a.val ≤ a.val - 1 at this
      omega
    have heq : Finset.univ.filter (fun b : Fin n => b ≤ a ∧ w b ≤ j) =
        insert a (Finset.univ.filter (fun b : Fin n => b ≤ a' ∧ w b ≤ j)) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro ⟨hba, hwb⟩
        by_cases hEq : b = a
        · exact Or.inl hEq
        · right
          refine ⟨?_, hwb⟩
          have h1 : b.val ≤ a.val := hba
          have h2 : b.val ≠ a.val := fun h => hEq (Fin.ext h)
          change b.val ≤ a.val - 1
          omega
      · rintro (rfl | ⟨hba', hwb⟩)
        · exact ⟨le_rfl, hwa⟩
        · refine ⟨?_, hwb⟩
          have h1 : b.val ≤ a.val - 1 := hba'
          change b.val ≤ a.val
          omega
    rw [heq, Finset.card_insert_of_notMem hnot]
  · simp only [hwa, ↓reduceIte, add_zero]
    congr 1
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro ⟨hba, hwb⟩
      have hne : b ≠ a := fun h => hwa (h ▸ hwb)
      refine ⟨?_, hwb⟩
      have h1 : b.val ≤ a.val := hba
      have h2 : b.val ≠ a.val := fun h => hne (Fin.ext h)
      change b.val ≤ a.val - 1
      omega
    · intro ⟨hba', hwb⟩
      refine ⟨?_, hwb⟩
      have h1 : b.val ≤ a.val - 1 := hba'
      change b.val ≤ a.val
      omega

private lemma bruhatLe_antisymm {n : ℕ} {x y : Equiv.Perm (Fin n)}
    (hxy : BruhatLe x y) (hyx : BruhatLe y x) : x = y := by
  have hrank : ∀ i j : Fin n, bruhatRank x i j = bruhatRank y i j :=
    fun i j => le_antisymm (hyx i j) (hxy i j)
  ext a
  have hind : ∀ j : Fin n, (x a ≤ j) ↔ (y a ≤ j) := by
    intro j
    have hif : (if x a ≤ j then (1 : ℕ) else 0) = (if y a ≤ j then 1 else 0) := by
      by_cases ha0 : a.val = 0
      · rw [← bruhatRank_zero x a j ha0, ← bruhatRank_zero y a j ha0, hrank a j]
      · have hx := bruhatRank_pos x a j ha0
        have hy := bruhatRank_pos y a j ha0
        have h1 := hrank a j
        have h2 := hrank ⟨a.val - 1, by omega⟩ j
        omega
    by_cases hxa : x a ≤ j <;> by_cases hya : y a ≤ j <;> simp [hxa, hya] at hif ⊢
  have h1 : y a ≤ x a := (hind (x a)).1 le_rfl
  have h2 : x a ≤ y a := (hind (y a)).2 le_rfl
  exact congrArg Fin.val (le_antisymm h2 h1)

private noncomputable def bruhatInterval {n : ℕ}
    (x z : Equiv.Perm (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  let := Classical.decRel (BruhatLe (n := n))
  Finset.univ.filter (fun y => BruhatLe x y ∧ BruhatLe y z)

private lemma mem_bruhatInterval {n : ℕ} {x y z : Equiv.Perm (Fin n)} :
    y ∈ bruhatInterval x z ↔ BruhatLe x y ∧ BruhatLe y z := by
  let := Classical.decRel (BruhatLe (n := n))
  unfold bruhatInterval
  simp

private lemma bruhatInterval_card_pos {n : ℕ} {x z : Equiv.Perm (Fin n)}
    (hxz : BruhatLe x z) : 0 < (bruhatInterval x z).card :=
  Finset.card_pos.2 ⟨x, mem_bruhatInterval.2 ⟨bruhatLe_refl x, hxz⟩⟩

private lemma bruhatInterval_card_lt_left {n : ℕ} {x y z : Equiv.Perm (Fin n)}
    (hxy : BruhatLe x y) (hyz : BruhatLe y z) (hne : y ≠ x) :
    (bruhatInterval y z).card < (bruhatInterval x z).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro w hw
    rw [mem_bruhatInterval] at hw ⊢
    exact ⟨bruhatLe_trans hxy hw.1, hw.2⟩
  · intro heq
    have hx : x ∈ bruhatInterval x z := mem_bruhatInterval.2 ⟨bruhatLe_refl x, bruhatLe_trans hxy hyz⟩
    rw [← heq, mem_bruhatInterval] at hx
    exact hne (bruhatLe_antisymm hx.1 hxy)

private lemma bruhatInterval_card_lt_right {n : ℕ} {x y z : Equiv.Perm (Fin n)}
    (hxy : BruhatLe x y) (hyz : BruhatLe y z) (hne : y ≠ z) :
    (bruhatInterval x y).card < (bruhatInterval x z).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro w hw
    rw [mem_bruhatInterval] at hw ⊢
    exact ⟨hw.1, bruhatLe_trans hw.2 hyz⟩
  · intro heq
    have hz : z ∈ bruhatInterval x z := mem_bruhatInterval.2 ⟨bruhatLe_trans hxy hyz, bruhatLe_refl z⟩
    rw [← heq, mem_bruhatInterval] at hz
    exact hne (bruhatLe_antisymm hyz hz.2)

private noncomputable def klInvRightAux {n : ℕ}
    (P : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Polynomial ℤ) :
    ℕ → Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Polynomial ℤ
  | 0, _, _ => 0
  | k + 1, x, z =>
    let := Classical.decRel (BruhatLe (n := n))
    if ¬ BruhatLe x z then 0
    else if x = z then 1
    else - ∑ y ∈ (bruhatInterval x z).erase x,
      ((-1 : Polynomial ℤ) ^ (coxeterLen y - coxeterLen x)) * P x y * klInvRightAux P k y z

private lemma klInvRightAux_eq {n : ℕ}
    (P : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Polynomial ℤ) :
    ∀ k₁ k₂ x z, (bruhatInterval x z).card ≤ k₁ → (bruhatInterval x z).card ≤ k₂ →
      klInvRightAux P k₁ x z = klInvRightAux P k₂ x z := by
  intro k₁
  induction k₁ with
  | zero =>
    intro k₂ x z hk₁ _
    have hnot : ¬ BruhatLe x z := by
      intro hxz
      have hpos := bruhatInterval_card_pos hxz
      omega
    cases k₂ with
    | zero => rfl
    | succ k₂' => simp [klInvRightAux, hnot]
  | succ k₁' ih =>
    intro k₂ x z hk₁ hk₂
    by_cases hxz : BruhatLe x z
    · have hpos := bruhatInterval_card_pos hxz
      cases k₂ with
      | zero => omega
      | succ k₂' =>
        simp only [klInvRightAux, hxz, not_true_eq_false, ↓reduceIte]
        by_cases heq : x = z
        · simp [heq]
        · simp only [heq, ↓reduceIte]
          congr 1
          apply Finset.sum_congr rfl
          intro y hy
          rw [Finset.mem_erase, mem_bruhatInterval] at hy
          have hlt := bruhatInterval_card_lt_left hy.2.1 hy.2.2 hy.1
          rw [ih k₂' y z (by omega) (by omega)]
    · cases k₂ with
      | zero => simp [klInvRightAux, hxz]
      | succ k₂' => simp [klInvRightAux, hxz]

private noncomputable def klInvRight {n : ℕ}
    (P : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Polynomial ℤ)
    (x z : Equiv.Perm (Fin n)) : Polynomial ℤ :=
  klInvRightAux P (bruhatInterval x z).card x z

private lemma klInvRight_isKLInversion {n : ℕ}
    (P : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Polynomial ℤ)
    (hP_diag : ∀ x, P x x = 1) :
    IsKLInversion P (klInvRight P) := by
  let := Classical.decRel (BruhatLe (n := n))
  refine ⟨?_, ?_⟩
  · intro x z hnot
    have hcard : (bruhatInterval x z).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro y hy
      rw [mem_bruhatInterval] at hy
      exact hnot (bruhatLe_trans hy.1 hy.2)
    unfold klInvRight
    rw [hcard]
    rfl
  · intro x z hxz
    have hpos := bruhatInterval_card_pos hxz
    obtain ⟨k, hk⟩ : ∃ k, (bruhatInterval x z).card = k + 1 :=
      ⟨(bruhatInterval x z).card - 1, by omega⟩
    have hx_mem : x ∈ bruhatInterval x z := mem_bruhatInterval.2 ⟨bruhatLe_refl x, hxz⟩
    change ∑ y ∈ bruhatInterval x z,
        ((-1 : Polynomial ℤ) ^ (coxeterLen y - coxeterLen x)) * P x y * klInvRight P y z =
        if x = z then 1 else 0
    rw [← Finset.add_sum_erase _ _ hx_mem]
    simp only [Nat.sub_self, pow_zero, one_mul, hP_diag x]
    have hval : klInvRight P x z = klInvRightAux P (k + 1) x z := by
      unfold klInvRight
      rw [hk]
    rw [hval]
    simp only [klInvRightAux, hxz, not_true_eq_false, ↓reduceIte]
    by_cases heq : x = z
    · subst heq
      simp only [↓reduceIte]
      have hempty : (bruhatInterval x x).erase x = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro y hy
        rw [Finset.mem_erase, mem_bruhatInterval] at hy
        exact hy.1 (bruhatLe_antisymm hy.2.2 hy.2.1)
      rw [hempty, Finset.sum_empty, add_zero]
    · simp only [heq, ↓reduceIte]
      have hsum :
          (∑ y ∈ (bruhatInterval x z).erase x,
            ((-1 : Polynomial ℤ) ^ (coxeterLen y - coxeterLen x)) * P x y * klInvRight P y z) =
          (∑ y ∈ (bruhatInterval x z).erase x,
            ((-1 : Polynomial ℤ) ^ (coxeterLen y - coxeterLen x)) * P x y *
              klInvRightAux P k y z) := by
        apply Finset.sum_congr rfl
        intro y hy
        rw [Finset.mem_erase, mem_bruhatInterval] at hy
        have hlt := bruhatInterval_card_lt_left hy.2.1 hy.2.2 hy.1
        unfold klInvRight
        rw [klInvRightAux_eq P (bruhatInterval y z).card k y z le_rfl (by omega)]
      rw [hsum, neg_add_cancel]

private lemma klInversion_unique {n : ℕ}
    (P Q₁ Q₂ : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Polynomial ℤ)
    (hP_diag : ∀ x, P x x = 1)
    (hQ₁ : IsKLInversion P Q₁) (hQ₂ : IsKLInversion P Q₂) :
    ∀ x z, Q₁ x z = Q₂ x z := by
  suffices ∀ m : ℕ, ∀ x z : Equiv.Perm (Fin n),
      (bruhatInterval x z).card = m → Q₁ x z = Q₂ x z from
    fun x z => this (bruhatInterval x z).card x z rfl
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro x z hm
    by_cases hxz : BruhatLe x z
    · have h1 := hQ₁.2 x z hxz
      have h2 := hQ₂.2 x z hxz
      have hx_mem : x ∈ bruhatInterval x z := mem_bruhatInterval.2 ⟨bruhatLe_refl x, hxz⟩
      change ∑ y ∈ bruhatInterval x z,
          ((-1 : Polynomial ℤ) ^ (coxeterLen y - coxeterLen x)) * P x y * Q₁ y z =
          if x = z then 1 else 0 at h1
      change ∑ y ∈ bruhatInterval x z,
          ((-1 : Polynomial ℤ) ^ (coxeterLen y - coxeterLen x)) * P x y * Q₂ y z =
          if x = z then 1 else 0 at h2
      rw [← Finset.add_sum_erase _ _ hx_mem] at h1 h2
      simp only [Nat.sub_self, pow_zero, one_mul, hP_diag x] at h1 h2
      have htail :
          (∑ y ∈ (bruhatInterval x z).erase x,
            ((-1 : Polynomial ℤ) ^ (coxeterLen y - coxeterLen x)) * P x y * Q₁ y z) =
          (∑ y ∈ (bruhatInterval x z).erase x,
            ((-1 : Polynomial ℤ) ^ (coxeterLen y - coxeterLen x)) * P x y * Q₂ y z) := by
        apply Finset.sum_congr rfl
        intro y hy
        rw [Finset.mem_erase, mem_bruhatInterval] at hy
        have hlt : (bruhatInterval y z).card < m :=
          hm ▸ bruhatInterval_card_lt_left hy.2.1 hy.2.2 hy.1
        rw [ih (bruhatInterval y z).card hlt y z rfl]
      rw [htail] at h1
      have hEq : Q₁ x z + ∑ y ∈ (bruhatInterval x z).erase x,
          ((-1 : Polynomial ℤ) ^ (coxeterLen y - coxeterLen x)) * P x y * Q₂ y z =
          Q₂ x z + ∑ y ∈ (bruhatInterval x z).erase x,
          ((-1 : Polynomial ℤ) ^ (coxeterLen y - coxeterLen x)) * P x y * Q₂ y z :=
        h1.trans h2.symm
      exact add_right_cancel hEq
    · rw [hQ₁.1 x z hxz, hQ₂.1 x z hxz]

private noncomputable def signedP {n : ℕ}
    (P : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Polynomial ℤ)
    (x y : Equiv.Perm (Fin n)) : Polynomial ℤ :=
  let := Classical.decRel (BruhatLe (n := n))
  if BruhatLe x y then ((-1 : Polynomial ℤ) ^ (coxeterLen y - coxeterLen x)) * P x y else 0

private noncomputable def klInvLeftAux {n : ℕ}
    (P : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Polynomial ℤ) :
    ℕ → Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Polynomial ℤ
  | 0, _, _ => 0
  | k + 1, x, z =>
    let := Classical.decRel (BruhatLe (n := n))
    if ¬ BruhatLe x z then 0
    else if x = z then 1
    else - ∑ y ∈ (bruhatInterval x z).erase z, klInvLeftAux P k x y * signedP P y z

private lemma klInvLeftAux_eq {n : ℕ}
    (P : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Polynomial ℤ) :
    ∀ k₁ k₂ x z, (bruhatInterval x z).card ≤ k₁ → (bruhatInterval x z).card ≤ k₂ →
      klInvLeftAux P k₁ x z = klInvLeftAux P k₂ x z := by
  intro k₁
  induction k₁ with
  | zero =>
    intro k₂ x z hk₁ _
    have hnot : ¬ BruhatLe x z := by
      intro hxz
      have hpos := bruhatInterval_card_pos hxz
      omega
    cases k₂ with
    | zero => rfl
    | succ k₂' => simp [klInvLeftAux, hnot]
  | succ k₁' ih =>
    intro k₂ x z hk₁ hk₂
    by_cases hxz : BruhatLe x z
    · have hpos := bruhatInterval_card_pos hxz
      cases k₂ with
      | zero => omega
      | succ k₂' =>
        simp only [klInvLeftAux, hxz, not_true_eq_false, ↓reduceIte]
        by_cases heq : x = z
        · simp [heq]
        · simp only [heq, ↓reduceIte]
          congr 1
          apply Finset.sum_congr rfl
          intro y hy
          rw [Finset.mem_erase, mem_bruhatInterval] at hy
          have hlt := bruhatInterval_card_lt_right hy.2.1 hy.2.2 hy.1
          rw [ih k₂' x y (by omega) (by omega)]
    · cases k₂ with
      | zero => simp [klInvLeftAux, hxz]
      | succ k₂' => simp [klInvLeftAux, hxz]

private noncomputable def klInvLeft {n : ℕ}
    (P : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Polynomial ℤ)
    (x z : Equiv.Perm (Fin n)) : Polynomial ℤ :=
  klInvLeftAux P (bruhatInterval x z).card x z

private lemma klInvLeft_zero_of_not_bruhat {n : ℕ}
    (P : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Polynomial ℤ)
    {x z : Equiv.Perm (Fin n)} (hnot : ¬ BruhatLe x z) :
    klInvLeft P x z = 0 := by
  have hcard : (bruhatInterval x z).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro y hy
    rw [mem_bruhatInterval] at hy
    exact hnot (bruhatLe_trans hy.1 hy.2)
  unfold klInvLeft
  rw [hcard]
  rfl

private lemma klInvLeft_mul_signedP {n : ℕ}
    (P : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Polynomial ℤ)
    (hP_diag : ∀ x, P x x = 1) (x z : Equiv.Perm (Fin n)) :
    ∑ y : Equiv.Perm (Fin n), klInvLeft P x y * signedP P y z = if x = z then 1 else 0 := by
  by_cases hxz : BruhatLe x z
  · have hfilt :
        (∑ y : Equiv.Perm (Fin n), klInvLeft P x y * signedP P y z) =
        (∑ y ∈ bruhatInterval x z, klInvLeft P x y * signedP P y z) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro y _ hy
      rw [mem_bruhatInterval, not_and_or] at hy
      rcases hy with hxy | hyz
      · rw [klInvLeft_zero_of_not_bruhat P hxy, zero_mul]
      · simp [signedP, hyz]
    rw [hfilt]
    have hpos := bruhatInterval_card_pos hxz
    obtain ⟨k, hk⟩ : ∃ k, (bruhatInterval x z).card = k + 1 :=
      ⟨(bruhatInterval x z).card - 1, by omega⟩
    have hz_mem : z ∈ bruhatInterval x z := mem_bruhatInterval.2 ⟨hxz, bruhatLe_refl z⟩
    rw [← Finset.add_sum_erase _ _ hz_mem]
    have hAzz : signedP P z z = 1 := by
      simp [signedP, bruhatLe_refl z, hP_diag z]
    rw [hAzz, mul_one]
    have hval : klInvLeft P x z = klInvLeftAux P (k + 1) x z := by
      unfold klInvLeft
      rw [hk]
    rw [hval]
    simp only [klInvLeftAux, hxz, not_true_eq_false, ↓reduceIte]
    by_cases heq : x = z
    · subst heq
      simp only [↓reduceIte]
      have hempty : (bruhatInterval x x).erase x = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro y hy
        rw [Finset.mem_erase, mem_bruhatInterval] at hy
        exact hy.1 (bruhatLe_antisymm hy.2.2 hy.2.1)
      rw [hempty, Finset.sum_empty, add_zero]
    · simp only [heq, ↓reduceIte]
      have hsum :
          (∑ y ∈ (bruhatInterval x z).erase z, klInvLeft P x y * signedP P y z) =
          (∑ y ∈ (bruhatInterval x z).erase z, klInvLeftAux P k x y * signedP P y z) := by
        apply Finset.sum_congr rfl
        intro y hy
        rw [Finset.mem_erase, mem_bruhatInterval] at hy
        have hlt := bruhatInterval_card_lt_right hy.2.1 hy.2.2 hy.1
        unfold klInvLeft
        rw [klInvLeftAux_eq P (bruhatInterval x y).card k x y le_rfl (by omega)]
      rw [hsum, neg_add_cancel]
  · have hne : x ≠ z := fun h => hxz (h ▸ bruhatLe_refl z)
    simp only [hne, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro y _
    by_cases hxy : BruhatLe x y
    · have hyz : ¬ BruhatLe y z := fun hyz => hxz (bruhatLe_trans hxy hyz)
      simp [signedP, hyz]
    · rw [klInvLeft_zero_of_not_bruhat P hxy, zero_mul]

private lemma signedP_mul_Q {n : ℕ}
    (P Q : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Polynomial ℤ)
    (hQ : IsKLInversion P Q) (x z : Equiv.Perm (Fin n)) :
    ∑ y : Equiv.Perm (Fin n), signedP P x y * Q y z = if x = z then 1 else 0 := by
  by_cases hxz : BruhatLe x z
  · have hfilt :
        (∑ y : Equiv.Perm (Fin n), signedP P x y * Q y z) =
        (∑ y ∈ bruhatInterval x z,
          ((-1 : Polynomial ℤ) ^ (coxeterLen y - coxeterLen x)) * P x y * Q y z) := by
      calc
        (∑ y : Equiv.Perm (Fin n), signedP P x y * Q y z)
            = ∑ y ∈ bruhatInterval x z, signedP P x y * Q y z := by
                symm
                apply Finset.sum_subset (Finset.subset_univ _)
                intro y _ hy
                rw [mem_bruhatInterval, not_and_or] at hy
                rcases hy with hxy | hyz
                · simp [signedP, hxy]
                · rw [hQ.1 y z hyz, mul_zero]
        _ = ∑ y ∈ bruhatInterval x z,
              ((-1 : Polynomial ℤ) ^ (coxeterLen y - coxeterLen x)) * P x y * Q y z := by
                apply Finset.sum_congr rfl
                intro y hy
                rw [mem_bruhatInterval] at hy
                simp [signedP, hy.1]
    rw [hfilt]
    exact hQ.2 x z hxz
  · have hne : x ≠ z := fun h => hxz (h ▸ bruhatLe_refl z)
    simp only [hne, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro y _
    by_cases hxy : BruhatLe x y
    · have hyz : ¬ BruhatLe y z := fun hyz => hxz (bruhatLe_trans hxy hyz)
      rw [hQ.1 y z hyz, mul_zero]
    · simp [signedP, hxy]

private lemma klInversion_left_right_symm {n : ℕ}
    (P Q : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Polynomial ℤ)
    (hP_diag : ∀ x, P x x = 1) (hQ : IsKLInversion P Q) :
    let := Classical.decRel (BruhatLe (n := n))
    ∀ x z, BruhatLe x z →
      ∑ y ∈ Finset.univ.filter (fun y => BruhatLe x y ∧ BruhatLe y z),
        ((-1 : Polynomial ℤ) ^ (coxeterLen z - coxeterLen y)) * Q x y * P y z =
          if x = z then 1 else 0 := by
  have hLQ : ∀ x z, klInvLeft P x z = Q x z := by
    intro x z
    calc
      klInvLeft P x z
          = ∑ w : Equiv.Perm (Fin n), klInvLeft P x w * (if w = z then 1 else 0) := by
              rw [Finset.sum_eq_single z]
              · simp
              · intro w _ hw; simp [hw]
              · intro h; exact absurd (Finset.mem_univ z) h
      _ = ∑ w : Equiv.Perm (Fin n),
            klInvLeft P x w * (∑ y : Equiv.Perm (Fin n), signedP P w y * Q y z) := by
              apply Finset.sum_congr rfl
              intro w _
              rw [signedP_mul_Q P Q hQ w z]
      _ = ∑ w : Equiv.Perm (Fin n),
            ∑ y : Equiv.Perm (Fin n), (klInvLeft P x w * signedP P w y) * Q y z := by
              apply Finset.sum_congr rfl
              intro w _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro y _
              rw [mul_assoc]
      _ = ∑ y : Equiv.Perm (Fin n),
            ∑ w : Equiv.Perm (Fin n), (klInvLeft P x w * signedP P w y) * Q y z :=
              Finset.sum_comm
      _ = ∑ y : Equiv.Perm (Fin n),
            (∑ w : Equiv.Perm (Fin n), klInvLeft P x w * signedP P w y) * Q y z := by
              apply Finset.sum_congr rfl
              intro y _
              rw [Finset.sum_mul]
      _ = ∑ y : Equiv.Perm (Fin n), (if x = y then 1 else 0) * Q y z := by
              apply Finset.sum_congr rfl
              intro y _
              rw [klInvLeft_mul_signedP P hP_diag x y]
      _ = Q x z := by
              rw [Finset.sum_eq_single x]
              · simp
              · intro y _ hy; simp [Ne.symm hy]
              · intro h; exact absurd (Finset.mem_univ x) h
  change ∀ x z, BruhatLe x z →
    ∑ y ∈ bruhatInterval x z,
      ((-1 : Polynomial ℤ) ^ (coxeterLen z - coxeterLen y)) * Q x y * P y z =
        if x = z then 1 else 0
  intro x z _
  have hfull := klInvLeft_mul_signedP P hP_diag x z
  have hfilt :
      (∑ y : Equiv.Perm (Fin n), klInvLeft P x y * signedP P y z) =
      (∑ y ∈ bruhatInterval x z,
        ((-1 : Polynomial ℤ) ^ (coxeterLen z - coxeterLen y)) * Q x y * P y z) := by
    calc
      (∑ y : Equiv.Perm (Fin n), klInvLeft P x y * signedP P y z)
          = ∑ y ∈ bruhatInterval x z, klInvLeft P x y * signedP P y z := by
              symm
              apply Finset.sum_subset (Finset.subset_univ _)
              intro y _ hy
              rw [mem_bruhatInterval, not_and_or] at hy
              rcases hy with hxy | hyz
              · rw [klInvLeft_zero_of_not_bruhat P hxy, zero_mul]
              · simp [signedP, hyz]
      _ = ∑ y ∈ bruhatInterval x z,
            ((-1 : Polynomial ℤ) ^ (coxeterLen z - coxeterLen y)) * Q x y * P y z := by
              apply Finset.sum_congr rfl
              intro y hy
              rw [mem_bruhatInterval] at hy
              rw [hLQ x y]
              simp only [signedP, hy.2, ↓reduceIte]
              ring
  rw [← hfilt]
  exact hfull

private lemma longestPerm_mul_self (n : ℕ) : longestPerm n * longestPerm n = 1 := by
  ext i
  simp only [Equiv.Perm.mul_apply, longestPerm, Equiv.coe_fn_mk, Equiv.Perm.one_apply]
  omega

private lemma bruhatLe_longestPerm_of_bruhatLe {n : ℕ} {x y : Equiv.Perm (Fin n)}
    (hxy : BruhatLe x y) : BruhatLe (longestPerm n * y) (longestPerm n * x) := by
  intro i j
  set U := Finset.univ.filter (fun a : Fin n => a ≤ i)
  have hsplit : ∀ w : Equiv.Perm (Fin n),
      (Finset.univ.filter (fun a : Fin n => a ≤ i ∧ (longestPerm n * w) a ≤ j)).card +
      (Finset.univ.filter (fun a : Fin n => a ≤ i ∧ j < (longestPerm n * w) a)).card =
      U.card := by
    intro w
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext a
      simp only [U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
      · intro h1
        rcases le_or_gt ((longestPerm n * w) a) j with hle | hgt
        · exact Or.inl ⟨h1, hle⟩
        · exact Or.inr ⟨h1, hgt⟩
    · rw [Finset.disjoint_left]
      intro a h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact not_lt.mpr h1.2 h2.2
  have hcomp :
      (Finset.univ.filter (fun a : Fin n => a ≤ i ∧ j < (longestPerm n * y) a)).card ≤
      (Finset.univ.filter (fun a : Fin n => a ≤ i ∧ j < (longestPerm n * x) a)).card := by
    by_cases hj : j.val = n - 1
    · have hempty : ∀ w : Equiv.Perm (Fin n),
          Finset.univ.filter (fun a : Fin n => a ≤ i ∧ j < (longestPerm n * w) a) = ∅ := by
        intro w
        rw [Finset.eq_empty_iff_forall_notMem]
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
          Equiv.Perm.mul_apply, longestPerm, Equiv.coe_fn_mk] at ha
        omega
      rw [hempty y, hempty x]
    · set j' : Fin n := ⟨n - 2 - j.val, by omega⟩
      have hconv : ∀ w : Equiv.Perm (Fin n),
          Finset.univ.filter (fun a : Fin n => a ≤ i ∧ j < (longestPerm n * w) a) =
          Finset.univ.filter (fun a : Fin n => a ≤ i ∧ w a ≤ j') := by
        intro w
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def,
          Equiv.Perm.mul_apply, longestPerm, Equiv.coe_fn_mk]
        change a ≤ i ∧ j.val < n - 1 - (w a).val ↔ a ≤ i ∧ (w a).val ≤ n - 2 - j.val
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
      rw [hconv y, hconv x]
      exact hxy i j'
  have hx := hsplit x
  have hy := hsplit y
  omega

private lemma bruhatLe_longestPerm_iff {n : ℕ} (x y : Equiv.Perm (Fin n)) :
    BruhatLe x y ↔ BruhatLe (longestPerm n * y) (longestPerm n * x) := by
  constructor
  · exact bruhatLe_longestPerm_of_bruhatLe
  · intro h
    have h' := bruhatLe_longestPerm_of_bruhatLe h
    simpa [← mul_assoc, longestPerm_mul_self] using h'

theorem part2_kl_inversion_and_duality :
    ∀ (n : ℕ) (P : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Polynomial ℤ),
      (∀ x, P x x = 1) →
      (∀ x y, ¬ BruhatLe x y → P x y = 0) →
      (∃ Q, IsKLInversion P Q) ∧
      (∀ Q₁ Q₂, IsKLInversion P Q₁ → IsKLInversion P Q₂ → ∀ x z, Q₁ x z = Q₂ x z) ∧
      (∀ Q, IsKLInversion P Q →
        letI := Classical.decRel (BruhatLe (n := n))
        ∀ x z, BruhatLe x z →
          ∑ y ∈ Finset.univ.filter (fun y => BruhatLe x y ∧ BruhatLe y z),
            ((-1 : Polynomial ℤ) ^ (coxeterLen z - coxeterLen y)) * Q x y * P y z =
              if x = z then 1 else 0) ∧
      (∀ Q : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Polynomial ℤ,
        (∀ x w, Q x w = P (longestPerm n * w) (longestPerm n * x)) →
        ((∀ x y z, BruhatLe x y → BruhatLe y z → ∀ i, (P y z).coeff i ≤ (P x z).coeff i) ↔
         (∀ x y z, BruhatLe x y → BruhatLe y z → ∀ i, (Q x y).coeff i ≤ (Q x z).coeff i))) := by
  intro n P hP_diag _
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨klInvRight P, klInvRight_isKLInversion P hP_diag⟩
  · intro Q₁ Q₂ hQ₁ hQ₂
    exact klInversion_unique P Q₁ Q₂ hP_diag hQ₁ hQ₂
  · intro Q hQ
    exact klInversion_left_right_symm P Q hP_diag hQ
  · intro Q hQ
    constructor
    · intro hPmono x y z hxy hyz i
      rw [hQ x y, hQ x z]
      exact hPmono (longestPerm n * z) (longestPerm n * y) (longestPerm n * x)
        ((bruhatLe_longestPerm_iff y z).1 hyz)
        ((bruhatLe_longestPerm_iff x y).1 hxy) i
    · intro hQmono x y z hxy hyz i
      have hx' : longestPerm n * (longestPerm n * x) = x := by
        rw [← mul_assoc, longestPerm_mul_self, one_mul]
      have hy' : longestPerm n * (longestPerm n * y) = y := by
        rw [← mul_assoc, longestPerm_mul_self, one_mul]
      have hz' : longestPerm n * (longestPerm n * z) = z := by
        rw [← mul_assoc, longestPerm_mul_self, one_mul]
      have h1 := hQmono (longestPerm n * z) (longestPerm n * y) (longestPerm n * x)
        ((bruhatLe_longestPerm_iff y z).1 hyz)
        ((bruhatLe_longestPerm_iff x y).1 hxy) i
      rw [hQ, hQ, hx', hy', hz'] at h1
      exact h1

end OMA.S_mo_342020.Part2

end Part2Section

section Part3Section

namespace OMA.S_mo_342020.Part3

open OMA.S_mo_342020

private lemma eq_one_of_strictMono {n : ℕ} (w : Equiv.Perm (Fin n))
    (hmono : ∀ i j : Fin n, i < j → w i < w j) : w = 1 := by
  have hlb : ∀ i : ℕ, (hi : i < n) → i ≤ (w ⟨i, hi⟩).val := by
    intro i
    induction i with
    | zero =>
      intro hi
      exact Nat.zero_le _
    | succ j ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 : (w ⟨j, by omega⟩).val < (w ⟨j + 1, hi⟩).val :=
        hmono ⟨j, by omega⟩ ⟨j + 1, hi⟩ (by change j < j + 1; omega)
      omega
  have hub : ∀ d i : ℕ, (hi : i < n) → n - 1 - i = d → (w ⟨i, hi⟩).val ≤ i := by
    intro d
    induction d with
    | zero =>
      intro i hi hd
      have hlt := (w ⟨i, hi⟩).isLt
      omega
    | succ d ih =>
      intro i hi hd
      have h1 := ih (i + 1) (by omega) (by omega)
      have h2 : (w ⟨i, hi⟩).val < (w ⟨i + 1, by omega⟩).val :=
        hmono ⟨i, hi⟩ ⟨i + 1, by omega⟩ (by change i < i + 1; omega)
      omega
  ext i
  have h1 := hlb i.val i.isLt
  have h2 := hub (n - 1 - i.val) i.val i.isLt rfl
  have heq : (⟨i.val, i.isLt⟩ : Fin n) = i := Fin.ext rfl
  rw [heq] at h1 h2
  dsimp only [Equiv.Perm.coe_one, id_eq]
  omega

private lemma eq_one_of_coxeterLen_zero {n : ℕ} (w : Equiv.Perm (Fin n))
    (h0 : coxeterLen w = 0) : w = 1 := by
  apply eq_one_of_strictMono
  intro i j hij
  by_contra hnot
  have hlt : w j < w i := lt_of_le_of_ne (not_lt.mp hnot) (fun h => ne_of_lt hij (w.injective h.symm))
  have hmem : (i, j) ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ w p.2 < w p.1) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hij, hlt⟩
  have hpos : 0 < coxeterLen w := Finset.card_pos.mpr ⟨(i, j), hmem⟩
  omega

private lemma exists_left_descent_of_coxeterLen_pos {n : ℕ} (y : Equiv.Perm (Fin n))
    (hpos : 0 < coxeterLen y) :
    ∃ s : Fin (n - 1), coxeterLen (simpleRefl s * y) < coxeterLen y := by
  have hy_ne : y ≠ 1 := by
    intro h
    subst h
    have h0 : coxeterLen (1 : Equiv.Perm (Fin n)) = 0 := by
      unfold coxeterLen
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ h
      exact not_lt_of_gt h.1 h.2
    omega
  have hsymm_ne : y.symm ≠ 1 := by
    intro h
    apply hy_ne
    apply Equiv.ext
    intro i
    have hi := congrArg (fun f : Equiv.Perm (Fin n) => f (y i)) h
    simpa using hi.symm
  have hex : ∃ s : Fin (n - 1), y.symm ⟨s.val + 1, by omega⟩ < y.symm ⟨s.val, by omega⟩ := by
    by_contra hnot
    push Not at hnot
    have hstep : ∀ i : ℕ, (hi : i + 1 < n) →
        y.symm ⟨i, by omega⟩ < y.symm ⟨i + 1, hi⟩ := by
      intro i hi
      have hle := hnot ⟨i, by omega⟩
      exact lt_of_le_of_ne hle (fun h => by
        have hinj := congrArg Fin.val (y.symm.injective h)
        dsimp only at hinj
        omega)
    have hmono : ∀ i j : Fin n, i < j → y.symm i < y.symm j := by
      intro i j hij
      have hdist : ∀ d : ℕ, ∀ a : ℕ, (ha : a + d + 1 < n) →
          y.symm ⟨a, by omega⟩ < y.symm ⟨a + d + 1, ha⟩ := by
        intro d
        induction d with
        | zero =>
          intro a ha
          exact hstep a ha
        | succ d ih =>
          intro a ha
          exact lt_trans (ih a (by omega)) (hstep (a + d + 1) ha)
      have := hdist (j.val - i.val - 1) i.val (by omega)
      have hi_eq : (⟨i.val, by omega⟩ : Fin n) = i := Fin.ext rfl
      have hj_eq : (⟨i.val + (j.val - i.val - 1) + 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
      rwa [hi_eq, hj_eq] at this
    exact hsymm_ne (eq_one_of_strictMono y.symm hmono)
  obtain ⟨s, hs⟩ := hex
  refine ⟨s, ?_⟩
  let a : Fin n := ⟨s.val, by omega⟩
  let b : Fin n := ⟨s.val + 1, by omega⟩
  let τ : Equiv.Perm (Fin n) := simpleRefl s
  let u : Fin n := y.symm b
  let v : Fin n := y.symm a
  have hτ_def : τ = Equiv.swap a b := rfl
  have hab : a < b := by change s.val < s.val + 1; omega
  have huv : u < v := hs
  have hyu : y u = b := y.apply_symm_apply b
  have hyv : y v = a := y.apply_symm_apply a
  have hτ_a : τ a = b := by rw [hτ_def]; exact Equiv.swap_apply_left a b
  have hτ_b : τ b = a := by rw [hτ_def]; exact Equiv.swap_apply_right a b
  have hτ_other : ∀ i : Fin n, i ≠ a → i ≠ b → τ i = i := by
    intro i ha hb
    rw [hτ_def]
    exact Equiv.swap_apply_of_ne_of_ne ha hb
  have hτ_lt_iff : ∀ x₁ x₂ : Fin n, (x₁, x₂) ≠ (a, b) → (x₁, x₂) ≠ (b, a) →
      (τ x₁ < τ x₂ ↔ x₁ < x₂) := by
    intro x₁ x₂ h1 h2
    by_cases hx1a : x₁ = a
    · subst hx1a
      have hx2b : x₂ ≠ b := fun h => h1 (Prod.ext rfl h)
      by_cases hx2a : x₂ = a
      · subst hx2a; simp
      · rw [hτ_a, hτ_other x₂ hx2a hx2b]
        change s.val + 1 < x₂.val ↔ s.val < x₂.val
        have hne1 : x₂.val ≠ s.val := fun h => hx2a (Fin.ext h)
        have hne2 : x₂.val ≠ s.val + 1 := fun h => hx2b (Fin.ext h)
        omega
    · by_cases hx1b : x₁ = b
      · subst hx1b
        have hx2a : x₂ ≠ a := fun h => h2 (Prod.ext rfl h)
        by_cases hx2b : x₂ = b
        · subst hx2b; simp
        · rw [hτ_b, hτ_other x₂ hx2a hx2b]
          change s.val < x₂.val ↔ s.val + 1 < x₂.val
          have hne1 : x₂.val ≠ s.val := fun h => hx2a (Fin.ext h)
          have hne2 : x₂.val ≠ s.val + 1 := fun h => hx2b (Fin.ext h)
          omega
      · rw [hτ_other x₁ hx1a hx1b]
        by_cases hx2a : x₂ = a
        · subst hx2a
          rw [hτ_a]
          change x₁.val < s.val + 1 ↔ x₁.val < s.val
          have hne1 : x₁.val ≠ s.val := fun h => hx1a (Fin.ext h)
          have hne2 : x₁.val ≠ s.val + 1 := fun h => hx1b (Fin.ext h)
          omega
        · by_cases hx2b : x₂ = b
          · subst hx2b
            rw [hτ_b]
            change x₁.val < s.val ↔ x₁.val < s.val + 1
            have hne1 : x₁.val ≠ s.val := fun h => hx1a (Fin.ext h)
            have hne2 : x₁.val ≠ s.val + 1 := fun h => hx1b (Fin.ext h)
            omega
          · rw [hτ_other x₂ hx2a hx2b]
  have hmem : (u, v) ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ y p.2 < y p.1) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨huv, by rw [hyv, hyu]; exact hab⟩
  have heq :
      Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ (τ * y) p.2 < (τ * y) p.1) =
      (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ y p.2 < y p.1)).erase (u, v) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · intro hp
      have hne_uv : p ≠ (u, v) := by
        intro h
        subst h
        have hlt : τ (y v) < τ (y u) := hp.2
        rw [hyv, hyu, hτ_a, hτ_b] at hlt
        exact not_lt_of_gt hab hlt
      have hne1 : (y p.2, y p.1) ≠ (a, b) := by
        intro h
        have hp2 : p.2 = v := y.injective ((congrArg Prod.fst h).trans hyv.symm)
        have hp1 : p.1 = u := y.injective ((congrArg Prod.snd h).trans hyu.symm)
        exact hne_uv (Prod.ext hp1 hp2)
      have hne2 : (y p.2, y p.1) ≠ (b, a) := by
        intro h
        have hp2 : p.2 = u := y.injective ((congrArg Prod.fst h).trans hyu.symm)
        have hp1 : p.1 = v := y.injective ((congrArg Prod.snd h).trans hyv.symm)
        have : v < u := by rw [← hp1, ← hp2]; exact hp.1
        exact not_lt_of_gt huv this
      exact ⟨hne_uv, hp.1, (hτ_lt_iff (y p.2) (y p.1) hne1 hne2).mp hp.2⟩
    · rintro ⟨hne_uv, hp1, hp2⟩
      have hne1 : (y p.2, y p.1) ≠ (a, b) := by
        intro h
        have h2 : p.2 = v := y.injective ((congrArg Prod.fst h).trans hyv.symm)
        have h1 : p.1 = u := y.injective ((congrArg Prod.snd h).trans hyu.symm)
        exact hne_uv (Prod.ext h1 h2)
      have hne2 : (y p.2, y p.1) ≠ (b, a) := by
        intro h
        have h2 : p.2 = u := y.injective ((congrArg Prod.fst h).trans hyu.symm)
        have h1 : p.1 = v := y.injective ((congrArg Prod.snd h).trans hyv.symm)
        have : v < u := by rw [← h1, ← h2]; exact hp1
        exact not_lt_of_gt huv this
      exact ⟨hp1, (hτ_lt_iff (y p.2) (y p.1) hne1 hne2).mpr hp2⟩
  have hcard : coxeterLen (simpleRefl s * y) + 1 = coxeterLen y := by
    unfold coxeterLen
    rw [heq, Finset.card_erase_add_one hmem]
  omega

private lemma barBasis_unique {n : ℕ}
    (B₁ B₂ : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Polynomial ℤ)
    (h1 : IsBarBasis B₁) (h2 : IsBarBasis B₂) :
    ∀ y x, B₁ y x = B₂ y x := by
  have hrec : ∀ m : ℕ, ∀ y : Equiv.Perm (Fin n), coxeterLen y = m → ∀ x, B₁ y x = B₂ y x := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro y hlen x
      by_cases hm : m = 0
      · subst hm
        have hy1 : y = 1 := eq_one_of_coxeterLen_zero y hlen
        subst hy1
        rw [h1.1 x, h2.1 x]
      · have hpos : 0 < coxeterLen y := by omega
        obtain ⟨s, hs⟩ := exists_left_descent_of_coxeterLen_pos y hpos
        rw [h1.2 y s hs x, h2.2 y s hs x]
        unfold heckeTilde
        have hsub : ∀ z, B₁ (simpleRefl s * y) z = B₂ (simpleRefl s * y) z :=
          ih (coxeterLen (simpleRefl s * y)) (by omega) (simpleRefl s * y) rfl
        dsimp only
        split_ifs
        · exact hsub _
        · rw [hsub _, hsub _]
  intro y x
  exact hrec (coxeterLen y) y rfl x

private lemma polyRev_sub (d : ℕ) (p₁ p₂ : Polynomial ℤ) :
    polyRev d (p₁ - p₂) = polyRev d p₁ - polyRev d p₂ := by
  unfold polyRev
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.coeff_sub, map_sub, sub_mul]

private lemma polyRev_zero (d : ℕ) : polyRev d 0 = 0 := by
  unfold polyRev
  simp

private lemma coeff_polyRev_mul_eq_zero {m k : ℕ} (p q : Polynomial ℤ)
    (hp : ∀ d : ℕ, m ≤ 2 * d → p.coeff d = 0) (hk : 2 * k < m) :
    (polyRev m p * q).coeff k = 0 := by
  unfold polyRev
  rw [Finset.sum_mul, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [Finset.mem_range] at hj
  by_cases h2j : m ≤ 2 * j
  · rw [hp j h2j, map_zero, zero_mul, zero_mul, Polynomial.coeff_zero]
  · rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    have hlt : k < m - j := by omega
    rw [if_neg (not_le.mpr hlt), mul_zero]

private lemma klPoly_unique {n : ℕ}
    (B P₁ P₂ : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Polynomial ℤ)
    (hBdiag : ∀ x, B x x = 1)
    (hBlower : ∀ z x, coxeterLen z < coxeterLen x → B z x = 0)
    (h1 : IsKLPoly B P₁) (h2 : IsKLPoly B P₂) :
    ∀ x y, P₁ x y = P₂ x y := by
  intro x y
  have hrec : ∀ d : ℕ, ∀ x : Equiv.Perm (Fin n),
      coxeterLen y - coxeterLen x = d → P₁ x y = P₂ x y := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro x hdx
      by_cases hxy : x = y
      · subst hxy
        rw [(h1 x).1, (h2 x).1]
      · by_cases hle : coxeterLen y ≤ coxeterLen x
        · rw [(h1 y).2.1 x hxy hle, (h2 y).2.1 x hxy hle]
        · have hlt : coxeterLen x < coxeterLen y := not_le.mp hle
          have hbar1 := (h1 y).2.2.2 x
          have hbar2 := (h2 y).2.2.2 x
          have hdiff : P₁ x y - P₂ x y =
              ∑ z : Equiv.Perm (Fin n),
                polyRev (coxeterLen y - coxeterLen z) (P₁ z y - P₂ z y) * B z x := by
            rw [← hbar1, ← hbar2, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [← sub_mul, polyRev_sub]
          have hzero : P₁ x y - P₂ x y = 0 := by
            ext k
            rw [Polynomial.coeff_zero]
            by_cases hk : coxeterLen y - coxeterLen x ≤ 2 * k
            · rw [Polynomial.coeff_sub, (h1 y).2.2.1 x hlt k hk, (h2 y).2.2.1 x hlt k hk, sub_self]
            · have hk_lt : 2 * k < coxeterLen y - coxeterLen x := not_le.mp hk
              rw [hdiff, ← Finset.add_sum_erase _ _ (Finset.mem_univ x), hBdiag x,
                Polynomial.coeff_add, Polynomial.finsetSum_coeff]
              have hdiag_coeff :
                  (polyRev (coxeterLen y - coxeterLen x) (P₁ x y - P₂ x y) * 1).coeff k = 0 := by
                refine coeff_polyRev_mul_eq_zero (P₁ x y - P₂ x y) 1 ?_ hk_lt
                intro r hr
                rw [Polynomial.coeff_sub, (h1 y).2.2.1 x hlt r hr, (h2 y).2.2.1 x hlt r hr, sub_self]
              have hrest_coeff :
                  ∑ z ∈ Finset.univ.erase x,
                    (polyRev (coxeterLen y - coxeterLen z) (P₁ z y - P₂ z y) * B z x).coeff k = 0 := by
                refine Finset.sum_eq_zero fun z _ => ?_
                by_cases hzlt : coxeterLen z < coxeterLen x
                · rw [hBlower z x hzlt, mul_zero, Polynomial.coeff_zero]
                · by_cases hzeq : coxeterLen z = coxeterLen x
                  · rw [hzeq]
                    have hz_lt_y : coxeterLen z < coxeterLen y := by omega
                    refine coeff_polyRev_mul_eq_zero (P₁ z y - P₂ z y) (B z x) ?_ hk_lt
                    intro r hr
                    rw [Polynomial.coeff_sub,
                      (h1 y).2.2.1 z hz_lt_y r (by omega),
                      (h2 y).2.2.1 z hz_lt_y r (by omega), sub_self]
                  · have hzgt : coxeterLen x < coxeterLen z := by omega
                    have hdz : coxeterLen y - coxeterLen z < d := by omega
                    rw [ih (coxeterLen y - coxeterLen z) hdz z rfl, sub_self, polyRev_zero,
                      zero_mul, Polynomial.coeff_zero]
              rw [hdiag_coeff, hrest_coeff, add_zero]
          exact sub_eq_zero.mp hzero
  exact hrec (coxeterLen y - coxeterLen x) x rfl

private lemma bruhatLe_refl {n : ℕ} (x : Equiv.Perm (Fin n)) : BruhatLe x x :=
  fun _ _ => le_refl _

private lemma bruhatLe_trans {n : ℕ} {x y z : Equiv.Perm (Fin n)}
    (hxy : BruhatLe x y) (hyz : BruhatLe y z) : BruhatLe x z :=
  fun i j => le_trans (hyz i j) (hxy i j)

private lemma bruhatLe_antisymm {n : ℕ} {x y : Equiv.Perm (Fin n)}
    (hxy : BruhatLe x y) (hyx : BruhatLe y x) : x = y := by
  have hrank : ∀ i j : Fin n,
      (Finset.univ.filter (fun a : Fin n => a ≤ i ∧ x a ≤ j)).card =
      (Finset.univ.filter (fun a : Fin n => a ≤ i ∧ y a ≤ j)).card :=
    fun i j => le_antisymm (hyx i j) (hxy i j)
  have hle_iff : ∀ i j : Fin n, x i ≤ j ↔ y i ≤ j := by
    intro i j
    by_cases hi0 : i.val = 0
    · have hfilt : ∀ w : Equiv.Perm (Fin n),
          Finset.univ.filter (fun a : Fin n => a ≤ i ∧ w a ≤ j) =
          if w i ≤ j then {i} else ∅ := by
        intro w
        ext a
        by_cases hw : w i ≤ j
        · rw [if_pos hw]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro ha
            apply Fin.ext
            have : a.val ≤ i.val := ha.1
            omega
          · rintro rfl
            exact ⟨le_refl _, hw⟩
        · rw [if_neg hw]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro ha
          have hai : a = i := Fin.ext (by have : a.val ≤ i.val := ha.1; omega)
          rw [hai] at ha
          exact hw ha.2
      have hcard := hrank i j
      rw [hfilt x, hfilt y] at hcard
      by_cases hx : x i ≤ j <;> by_cases hy : y i ≤ j <;> simp [hx, hy] at hcard ⊢
    · let i' : Fin n := ⟨i.val - 1, by have := i.isLt; omega⟩
      have hsplit : ∀ w : Equiv.Perm (Fin n),
          (Finset.univ.filter (fun a : Fin n => a ≤ i ∧ w a ≤ j)).card =
          (Finset.univ.filter (fun a : Fin n => a ≤ i' ∧ w a ≤ j)).card +
            (if w i ≤ j then 1 else 0) := by
        intro w
        have hunion :
            Finset.univ.filter (fun a : Fin n => a ≤ i ∧ w a ≤ j) =
            Finset.univ.filter (fun a : Fin n => a ≤ i' ∧ w a ≤ j) ∪
            (if w i ≤ j then {i} else ∅) := by
          ext a
          by_cases hw : w i ≤ j
          · rw [if_pos hw]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_singleton]
            constructor
            · rintro ⟨hai, haw⟩
              by_cases hae : a = i
              · exact Or.inr hae
              · left
                refine ⟨?_, haw⟩
                change a.val ≤ i.val - 1
                have h1 : a.val ≤ i.val := hai
                have h2 : a.val ≠ i.val := fun h => hae (Fin.ext h)
                omega
            · rintro (⟨hai', haw⟩ | rfl)
              · refine ⟨?_, haw⟩
                change a.val ≤ i.val
                have h1 : a.val ≤ i.val - 1 := hai'
                omega
              · exact ⟨le_refl _, hw⟩
          · rw [if_neg hw]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.union_empty]
            constructor
            · rintro ⟨hai, haw⟩
              refine ⟨?_, haw⟩
              have hae : a ≠ i := fun h => hw (h ▸ haw)
              change a.val ≤ i.val - 1
              have h1 : a.val ≤ i.val := hai
              have h2 : a.val ≠ i.val := fun h => hae (Fin.ext h)
              omega
            · rintro ⟨hai', haw⟩
              refine ⟨?_, haw⟩
              change a.val ≤ i.val
              have h1 : a.val ≤ i.val - 1 := hai'
              omega
        have hdisj : Disjoint
            (Finset.univ.filter (fun a : Fin n => a ≤ i' ∧ w a ≤ j))
            (if w i ≤ j then {i} else ∅) := by
          by_cases hw : w i ≤ j
          · rw [if_pos hw, Finset.disjoint_singleton_right]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            intro h
            have h1 : i.val ≤ i.val - 1 := h.1
            omega
          · rw [if_neg hw]
            exact Finset.disjoint_empty_right _
        rw [hunion, Finset.card_union_of_disjoint hdisj]
        by_cases hw : w i ≤ j <;> simp [hw]
      have h1 := hrank i j
      have h2 := hrank i' j
      rw [hsplit x, hsplit y, h2] at h1
      by_cases hx : x i ≤ j <;> by_cases hy : y i ≤ j <;> simp [hx, hy] at h1 ⊢
  ext i
  exact congrArg Fin.val (le_antisymm ((hle_iff i (y i)).mpr (le_refl _))
    ((hle_iff i (x i)).mp (le_refl _)))

private def bruhatWeight {n : ℕ} (x : Equiv.Perm (Fin n)) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin n, (Finset.univ.filter (fun a : Fin n => a ≤ i ∧ x a ≤ j)).card

private lemma bruhatWeight_lt_of_bruhatLe_ne {n : ℕ} {x z : Equiv.Perm (Fin n)}
    (hxz : BruhatLe x z) (hne : z ≠ x) : bruhatWeight z < bruhatWeight x := by
  have hle : bruhatWeight z ≤ bruhatWeight x := by
    unfold bruhatWeight
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hxz i j
  refine lt_of_le_of_ne hle ?_
  intro heq
  apply hne
  have hzx : BruhatLe z x := by
    intro i j
    have hrow : ∀ i' ∈ (Finset.univ : Finset (Fin n)),
        ∑ j' : Fin n, (Finset.univ.filter (fun a : Fin n => a ≤ i' ∧ z a ≤ j')).card =
        ∑ j' : Fin n, (Finset.univ.filter (fun a : Fin n => a ≤ i' ∧ x a ≤ j')).card :=
      (Finset.sum_eq_sum_iff_of_le (fun i' _ =>
        Finset.sum_le_sum fun j' _ => hxz i' j')).mp heq
    have hcell : ∀ j' ∈ (Finset.univ : Finset (Fin n)),
        (Finset.univ.filter (fun a : Fin n => a ≤ i ∧ z a ≤ j')).card =
        (Finset.univ.filter (fun a : Fin n => a ≤ i ∧ x a ≤ j')).card :=
      (Finset.sum_eq_sum_iff_of_le (fun j' _ => hxz i j')).mp (hrow i (Finset.mem_univ i))
    exact le_of_eq (hcell j (Finset.mem_univ j)).symm
  exact bruhatLe_antisymm hzx hxz

private lemma klPoly_bruhat_support {n : ℕ}
    (B P : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Polynomial ℤ)
    (hBdiag : ∀ x, B x x = 1)
    (hBsupp : ∀ z x, B z x ≠ 0 → BruhatLe x z)
    (hP : IsKLPoly B P) :
    ∀ x y, P x y ≠ 0 → BruhatLe x y := by
  intro x y hne
  by_contra hnot
  apply hne
  have hrec : ∀ w : ℕ, ∀ x : Equiv.Perm (Fin n),
      bruhatWeight x = w → ¬ BruhatLe x y → P x y = 0 := by
    intro w
    induction w using Nat.strong_induction_on with
    | h w ih =>
      intro x hwx hnotxy
      have hxy : x ≠ y := fun h => hnotxy (h ▸ bruhatLe_refl y)
      by_cases hle : coxeterLen y ≤ coxeterLen x
      · exact (hP y).2.1 x hxy hle
      · have hlt : coxeterLen x < coxeterLen y := not_le.mp hle
        have hbar := (hP y).2.2.2 x
        have hcollapse : polyRev (coxeterLen y - coxeterLen x) (P x y) = P x y := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), hBdiag x, mul_one] at hbar
          have hrest : ∑ z ∈ Finset.univ.erase x,
              polyRev (coxeterLen y - coxeterLen z) (P z y) * B z x = 0 := by
            refine Finset.sum_eq_zero fun z hz => ?_
            have hzx_ne : z ≠ x := (Finset.mem_erase.mp hz).1
            by_cases hB0 : B z x = 0
            · rw [hB0, mul_zero]
            · have hxz : BruhatLe x z := hBsupp z x hB0
              have hnotzy : ¬ BruhatLe z y := fun hzy => hnotxy (bruhatLe_trans hxz hzy)
              have hwz : bruhatWeight z < w := by
                rw [← hwx]
                exact bruhatWeight_lt_of_bruhatLe_ne hxz hzx_ne
              rw [ih (bruhatWeight z) hwz z rfl hnotzy, polyRev_zero, zero_mul]
          rw [hrest, add_zero] at hbar
          exact hbar
        ext k
        rw [Polynomial.coeff_zero]
        by_cases hk : coxeterLen y - coxeterLen x ≤ 2 * k
        · exact (hP y).2.2.1 x hlt k hk
        · have hk_lt : 2 * k < coxeterLen y - coxeterLen x := not_le.mp hk
          rw [← hcollapse, ← mul_one (polyRev (coxeterLen y - coxeterLen x) (P x y))]
          exact coeff_polyRev_mul_eq_zero (P x y) 1 (fun d hd => (hP y).2.2.1 x hlt d hd) hk_lt
  exact hrec (bruhatWeight x) x rfl hnot

theorem part3_bar_basis_kl_uniqueness_support :
    ∀ (n : ℕ),
      (∀ B₁ B₂ : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Polynomial ℤ,
        IsBarBasis B₁ → IsBarBasis B₂ → ∀ y x, B₁ y x = B₂ y x) ∧
      (∀ B P₁ P₂ : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Polynomial ℤ,
        (∀ x, B x x = 1) →
        (∀ z x, coxeterLen z < coxeterLen x → B z x = 0) →
        IsKLPoly B P₁ → IsKLPoly B P₂ → ∀ x y, P₁ x y = P₂ x y) ∧
      (∀ B P : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Polynomial ℤ,
        (∀ x, B x x = 1) →
        (∀ z x, B z x ≠ 0 → BruhatLe x z) →
        IsKLPoly B P → ∀ x y, P x y ≠ 0 → BruhatLe x y) := by
  intro n
  exact ⟨barBasis_unique, klPoly_unique, klPoly_bruhat_support⟩

end OMA.S_mo_342020.Part3

end Part3Section

section Part4Section

namespace OMA.S_mo_342020.Part4

open OMA.S_mo_342020

private instance instDecidableBruhatLe3 (x y : Equiv.Perm (Fin 3)) :
    Decidable (BruhatLe x y) := by
  unfold BruhatLe
  infer_instance

private abbrev Vec4 := ℤ × ℤ × ℤ × ℤ

private def vecZero : Vec4 := (0, 0, 0, 0)

private def vecOne : Vec4 := (1, 0, 0, 0)

private def vecAdd (u v : Vec4) : Vec4 :=
  (u.1 + v.1, u.2.1 + v.2.1, u.2.2.1 + v.2.2.1, u.2.2.2 + v.2.2.2)

private def vecMulX (u : Vec4) : Vec4 :=
  (0, u.1, u.2.1, u.2.2.1)

private def vecMulOneSubX (u : Vec4) : Vec4 :=
  (u.1, u.2.1 - u.1, u.2.2.1 - u.2.1, u.2.2.2 - u.2.2.1)

private def vecShift (k : ℕ) (u : Vec4) : Vec4 :=
  match k with
  | 0 => u
  | 1 => (0, u.1, u.2.1, u.2.2.1)
  | 2 => (0, 0, u.1, u.2.1)
  | 3 => (0, 0, 0, u.1)
  | _ => vecZero

private noncomputable def toPoly (u : Vec4) : Polynomial ℤ :=
  Polynomial.C u.1 +
  Polynomial.C u.2.1 * Polynomial.X +
  Polynomial.C u.2.2.1 * Polynomial.X ^ 2 +
  Polynomial.C u.2.2.2 * Polynomial.X ^ 3

private lemma toPoly_zero : toPoly vecZero = 0 := by
  simp [toPoly, vecZero]

private lemma toPoly_one : toPoly vecOne = 1 := by
  simp [toPoly, vecOne]

private lemma toPoly_add (u v : Vec4) :
    toPoly (vecAdd u v) = toPoly u + toPoly v := by
  rcases u with ⟨a0, a1, a2, a3⟩
  rcases v with ⟨b0, b1, b2, b3⟩
  simp only [toPoly, vecAdd, map_add, add_mul]
  ac_rfl

private lemma toPoly_mulX (u : Vec4) (hu : u.2.2.2 = 0) :
    toPoly (vecMulX u) = Polynomial.X * toPoly u := by
  rcases u with ⟨a0, a1, a2, a3⟩
  dsimp only at hu
  subst hu
  simp only [toPoly, vecMulX, map_zero, zero_mul, add_zero, zero_add, mul_add]
  have h1 : Polynomial.X * Polynomial.C a0 = Polynomial.C a0 * Polynomial.X := mul_comm _ _
  have h2 : Polynomial.X * (Polynomial.C a1 * Polynomial.X) = Polynomial.C a1 * Polynomial.X ^ 2 := by
    rw [pow_two, ← mul_assoc, mul_comm Polynomial.X (Polynomial.C a1), mul_assoc]
  have h3 : Polynomial.X * (Polynomial.C a2 * Polynomial.X ^ 2) =
      Polynomial.C a2 * Polynomial.X ^ 3 := by
    rw [← mul_assoc, mul_comm Polynomial.X (Polynomial.C a2), mul_assoc, ← pow_succ']
  rw [h1, h2, h3]

private lemma toPoly_mulOneSubX (u : Vec4) (hu : u.2.2.2 = 0) :
    toPoly (vecMulOneSubX u) = (1 - Polynomial.X) * toPoly u := by
  rcases u with ⟨a0, a1, a2, a3⟩
  dsimp only at hu
  subst hu
  have hX := toPoly_mulX (a0, a1, a2, 0) rfl
  rw [sub_mul, one_mul, ← hX]
  simp only [toPoly, vecMulOneSubX, vecMulX, map_zero, zero_mul, add_zero, zero_add,
    sub_eq_add_neg, map_add, map_neg, add_mul, neg_mul, neg_add]
  ac_rfl

private lemma toPoly_shift (k : ℕ) (u : Vec4)
    (hk : (k = 1 → u.2.2.2 = 0) ∧ (k = 2 → u.2.2.1 = 0 ∧ u.2.2.2 = 0) ∧
          (k = 3 → u.2.1 = 0 ∧ u.2.2.1 = 0 ∧ u.2.2.2 = 0) ∧ k ≤ 3) :
    toPoly (vecShift k u) = Polynomial.X ^ k * toPoly u := by
  rcases hk with ⟨hk1, hk2, hk3, hle⟩
  rcases u with ⟨a0, a1, a2, a3⟩
  dsimp only at hk1 hk2 hk3
  match k with
  | 0 => simp [vecShift]
  | 1 =>
    have h3 := hk1 rfl
    subst h3
    simpa [vecShift, vecMulX, pow_one] using toPoly_mulX (a0, a1, a2, 0) rfl
  | 2 =>
    rcases hk2 rfl with ⟨h2, h3⟩
    subst h2; subst h3
    simp only [toPoly, vecShift, map_zero, zero_mul, add_zero, zero_add, mul_add]
    have h0 : Polynomial.X ^ 2 * Polynomial.C a0 = Polynomial.C a0 * Polynomial.X ^ 2 :=
      mul_comm _ _
    have h1 : Polynomial.X ^ 2 * (Polynomial.C a1 * Polynomial.X) =
        Polynomial.C a1 * Polynomial.X ^ 3 := by
      rw [← mul_assoc, mul_comm (Polynomial.X ^ 2) (Polynomial.C a1), mul_assoc, ← pow_succ]
    rw [h0, h1]
  | 3 =>
    rcases hk3 rfl with ⟨h1, h2, h3⟩
    subst h1; subst h2; subst h3
    simp only [toPoly, vecShift, map_zero, zero_mul, add_zero, zero_add, mul_comm]
  | k + 4 => omega

private def s3Elems : List (Equiv.Perm (Fin 3)) :=
  [1,
   simpleRefl (0 : Fin 2),
   simpleRefl (1 : Fin 2),
   simpleRefl (0 : Fin 2) * simpleRefl (1 : Fin 2),
   simpleRefl (1 : Fin 2) * simpleRefl (0 : Fin 2),
   longestPerm 3]

private lemma s3Elems_nodup : s3Elems.Nodup := by
  decide

private lemma s3Elems_mem (z : Equiv.Perm (Fin 3)) : z ∈ s3Elems := by
  have h01 : z 0 ≠ z 1 := fun h => by have := z.injective h; omega
  have h02 : z 0 ≠ z 2 := fun h => by have := z.injective h; omega
  have h12 : z 1 ≠ z 2 := fun h => by have := z.injective h; omega
  have hz : ∀ w : Equiv.Perm (Fin 3),
      (z 0 = w 0 ∧ z 1 = w 1 ∧ z 2 = w 2) → z = w := by
    intro w ⟨e0, e1, e2⟩
    ext i
    fin_cases i
    · exact congrArg Fin.val e0
    · exact congrArg Fin.val e1
    · exact congrArg Fin.val e2
  have h0 := (z 0).isLt
  have h1 := (z 1).isLt
  have h2 := (z 2).isLt
  have h01' : (z 0).val ≠ (z 1).val := fun h => h01 (Fin.ext h)
  have h02' : (z 0).val ≠ (z 2).val := fun h => h02 (Fin.ext h)
  have h12' : (z 1).val ≠ (z 2).val := fun h => h12 (Fin.ext h)
  have hcases :
      ((z 0).val = 0 ∧ (z 1).val = 1 ∧ (z 2).val = 2) ∨
      ((z 0).val = 1 ∧ (z 1).val = 0 ∧ (z 2).val = 2) ∨
      ((z 0).val = 0 ∧ (z 1).val = 2 ∧ (z 2).val = 1) ∨
      ((z 0).val = 1 ∧ (z 1).val = 2 ∧ (z 2).val = 0) ∨
      ((z 0).val = 2 ∧ (z 1).val = 0 ∧ (z 2).val = 1) ∨
      ((z 0).val = 2 ∧ (z 1).val = 1 ∧ (z 2).val = 0) := by
    omega
  rcases hcases with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
  · have : z = 1 := hz 1 ⟨Fin.ext a, Fin.ext b, Fin.ext c⟩
    rw [this]; simp [s3Elems]
  · have : z = simpleRefl (0 : Fin 2) :=
      hz (simpleRefl (0 : Fin 2)) ⟨Fin.ext a, Fin.ext b, Fin.ext c⟩
    rw [this]; simp [s3Elems]
  · have : z = simpleRefl (1 : Fin 2) :=
      hz (simpleRefl (1 : Fin 2)) ⟨Fin.ext a, Fin.ext b, Fin.ext c⟩
    rw [this]; simp [s3Elems]
  · have : z = simpleRefl (0 : Fin 2) * simpleRefl (1 : Fin 2) :=
      hz (simpleRefl (0 : Fin 2) * simpleRefl (1 : Fin 2)) ⟨Fin.ext a, Fin.ext b, Fin.ext c⟩
    rw [this]; simp [s3Elems]
  · have : z = simpleRefl (1 : Fin 2) * simpleRefl (0 : Fin 2) :=
      hz (simpleRefl (1 : Fin 2) * simpleRefl (0 : Fin 2)) ⟨Fin.ext a, Fin.ext b, Fin.ext c⟩
    rw [this]; simp [s3Elems]
  · have : z = longestPerm 3 := hz (longestPerm 3) ⟨Fin.ext a, Fin.ext b, Fin.ext c⟩
    rw [this]; simp [s3Elems]

private def s3BCoeff (y x : Equiv.Perm (Fin 3)) : Vec4 :=
  if BruhatLe x y then
    match coxeterLen y - coxeterLen x with
    | 0 => (1, 0, 0, 0)
    | 1 => (1, -1, 0, 0)
    | 2 => (1, -2, 1, 0)
    | _ => (1, -2, 2, -1)
  else vecZero

private def vecHeckeTilde (s : Fin 2) (v : Equiv.Perm (Fin 3) → Vec4)
    (x : Equiv.Perm (Fin 3)) : Vec4 :=
  let sx := simpleRefl s * x
  if coxeterLen sx < coxeterLen x then
    v sx
  else
    vecAdd (vecMulX (v sx)) (vecMulOneSubX (v x))

private noncomputable def s3B (y x : Equiv.Perm (Fin 3)) : Polynomial ℤ :=
  toPoly (s3BCoeff y x)

private noncomputable def s3P (x y : Equiv.Perm (Fin 3)) : Polynomial ℤ :=
  if BruhatLe x y then 1 else 0

private lemma toPoly_vecHeckeTilde (s : Fin 2) (v : Equiv.Perm (Fin 3) → Vec4)
    (x : Equiv.Perm (Fin 3))
    (h1 : (v (simpleRefl s * x)).2.2.2 = 0) (h2 : (v x).2.2.2 = 0) :
    toPoly (vecHeckeTilde s v x) = heckeTilde s (fun z => toPoly (v z)) x := by
  unfold vecHeckeTilde heckeTilde
  dsimp only
  split_ifs
  · rfl
  · rw [toPoly_add, toPoly_mulX _ h1, toPoly_mulOneSubX _ h2]

private lemma s3B_base_coeff_list :
    ∀ x ∈ s3Elems, s3BCoeff 1 x = if x = 1 then vecOne else vecZero := by
  decide

private lemma s3B_step_coeff_list :
    ∀ y ∈ s3Elems, ∀ s : Fin 2,
      coxeterLen (simpleRefl s * y) < coxeterLen y →
      ∀ x ∈ s3Elems,
        (s3BCoeff (simpleRefl s * y) (simpleRefl s * x)).2.2.2 = 0 ∧
        (s3BCoeff (simpleRefl s * y) x).2.2.2 = 0 ∧
        s3BCoeff y x = vecHeckeTilde s (s3BCoeff (simpleRefl s * y)) x := by
  decide

private lemma isBarBasis_s3B : IsBarBasis s3B := by
  refine ⟨?_, ?_⟩
  · intro x
    unfold s3B
    rw [s3B_base_coeff_list x (s3Elems_mem x)]
    split_ifs
    · exact toPoly_one
    · exact toPoly_zero
  · intro y s hlt x
    rcases s3B_step_coeff_list y (s3Elems_mem y) s hlt x (s3Elems_mem x) with ⟨h1, h2, h3⟩
    unfold s3B
    rw [h3]
    exact toPoly_vecHeckeTilde s (s3BCoeff (simpleRefl s * y)) x h1 h2

private lemma polyRev_one (d : ℕ) : polyRev d 1 = Polynomial.X ^ d := by
  unfold polyRev
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    simp [Polynomial.coeff_one, hk]
  · intro h0
    exfalso
    exact h0 (Finset.mem_range.mpr (Nat.zero_lt_succ d))

private lemma polyRev_zero (d : ℕ) : polyRev d 0 = 0 := by
  unfold polyRev
  simp

private def vecSum (l : List Vec4) : Vec4 :=
  l.foldr vecAdd vecZero

private lemma toPoly_vecSum (l : List Vec4) :
    toPoly (vecSum l) = (l.map toPoly).sum := by
  induction l with
  | nil => exact toPoly_zero
  | cons a t ih =>
    simp only [vecSum, List.foldr_cons, List.map_cons, List.sum_cons]
    rw [toPoly_add]
    change toPoly a + toPoly (vecSum t) = _
    rw [ih]

private lemma s3_bruhat_refl_list : ∀ y ∈ s3Elems, BruhatLe y y := by
  decide

private lemma s3_not_bruhat_of_len_le_list :
    ∀ x ∈ s3Elems, ∀ y ∈ s3Elems, x ≠ y → coxeterLen y ≤ coxeterLen x → ¬ BruhatLe x y := by
  decide

private lemma s3_shift_side_list :
    ∀ y ∈ s3Elems, ∀ x ∈ s3Elems, ∀ z ∈ s3Elems, BruhatLe z y →
      let k := coxeterLen y - coxeterLen z
      let u := s3BCoeff z x
      (k = 1 → u.2.2.2 = 0) ∧
      (k = 2 → u.2.2.1 = 0 ∧ u.2.2.2 = 0) ∧
      (k = 3 → u.2.1 = 0 ∧ u.2.2.1 = 0 ∧ u.2.2.2 = 0) ∧
      k ≤ 3 := by
  decide

private lemma s3_sum_eq_list {M : Type*} [AddCommMonoid M] (f : Equiv.Perm (Fin 3) → M) :
    ∑ z : Equiv.Perm (Fin 3), f z = (s3Elems.map f).sum := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) = s3Elems.toFinset := by
    ext z
    simp [s3Elems_mem z]
  rw [huniv, List.sum_toFinset _ s3Elems_nodup]

private lemma s3_kl_bar_inv_vec_list :
    ∀ y ∈ s3Elems, ∀ x ∈ s3Elems,
      vecSum (s3Elems.map fun z =>
        if BruhatLe z y then vecShift (coxeterLen y - coxeterLen z) (s3BCoeff z x)
        else vecZero) =
      if BruhatLe x y then vecOne else vecZero := by
  decide

private lemma isKLPoly_s3P : IsKLPoly s3B s3P := by
  intro y
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [s3P, s3_bruhat_refl_list y (s3Elems_mem y)]
  · intro x hne hle
    simp [s3P, s3_not_bruhat_of_len_le_list x (s3Elems_mem x) y (s3Elems_mem y) hne hle]
  · intro x hlt d hd
    have hd0 : d ≠ 0 := by omega
    unfold s3P
    split_ifs
    · simp [Polynomial.coeff_one, hd0]
    · simp
  · intro x
    rw [s3_sum_eq_list]
    have hmap :
        s3Elems.map (fun z => polyRev (coxeterLen y - coxeterLen z) (s3P z y) * s3B z x) =
        (s3Elems.map fun z =>
          if BruhatLe z y then vecShift (coxeterLen y - coxeterLen z) (s3BCoeff z x)
          else vecZero).map toPoly := by
      rw [List.map_map]
      apply List.map_congr_left
      intro z hz
      dsimp only [Function.comp_apply]
      unfold s3P s3B
      by_cases hzy : BruhatLe z y
      · rw [if_pos hzy, if_pos hzy, polyRev_one,
          toPoly_shift _ _ (s3_shift_side_list y (s3Elems_mem y) x (s3Elems_mem x) z hz hzy)]
      · rw [if_neg hzy, if_neg hzy, polyRev_zero, zero_mul, toPoly_zero]
    rw [hmap, ← toPoly_vecSum, s3_kl_bar_inv_vec_list y (s3Elems_mem y) x (s3Elems_mem x)]
    unfold s3P
    split_ifs
    · exact toPoly_one
    · exact toPoly_zero

private lemma s3_inv_int_sum_list :
    ∀ x ∈ s3Elems, ∀ z ∈ s3Elems, BruhatLe x z →
      (s3Elems.map fun y =>
        if BruhatLe x y ∧ BruhatLe y z then
          ((-1 : ℤ) ^ (coxeterLen y - coxeterLen x))
        else 0).sum = if x = z then 1 else 0 := by
  decide

private lemma isKLInversion_s3P : IsKLInversion s3P s3P := by
  refine ⟨?_, ?_⟩
  · intro x z hnot
    simp [s3P, hnot]
  · intro x z hxz
    have hfilt :
        @Finset.filter (Equiv.Perm (Fin 3)) (fun y => BruhatLe x y ∧ BruhatLe y z)
          (fun y => @instDecidableAnd _ _ (Classical.decRel BruhatLe x y)
            (Classical.decRel BruhatLe y z)) Finset.univ =
        Finset.univ.filter (fun y => BruhatLe x y ∧ BruhatLe y z) :=
      Finset.filter_congr_decidable _ _ _
    rw [hfilt, Finset.sum_filter]
    have hterm :
        ∑ y : Equiv.Perm (Fin 3),
          (if BruhatLe x y ∧ BruhatLe y z then
            ((-1 : Polynomial ℤ) ^ (coxeterLen y - coxeterLen x)) * s3P x y * s3P y z
          else 0) =
        Polynomial.C (∑ y : Equiv.Perm (Fin 3),
          if BruhatLe x y ∧ BruhatLe y z then
            ((-1 : ℤ) ^ (coxeterLen y - coxeterLen x))
          else 0) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : BruhatLe x y ∧ BruhatLe y z
      · rcases hy with ⟨hxy, hyz⟩
        simp only [hxy, hyz, and_self, ↓reduceIte, s3P, mul_one, map_pow, map_neg, map_one]
      · simp only [hy, ↓reduceIte, map_zero]
    rw [hterm, s3_sum_eq_list, s3_inv_int_sum_list x (s3Elems_mem x) z (s3Elems_mem z) hxz]
    split_ifs <;> simp

private lemma s3_duality_bruhat_list :
    ∀ x ∈ s3Elems, ∀ w ∈ s3Elems,
      BruhatLe x w ↔ BruhatLe (longestPerm 3 * w) (longestPerm 3 * x) := by
  decide

private lemma s3_bruhat_trans_list :
    ∀ x ∈ s3Elems, ∀ y ∈ s3Elems, ∀ z ∈ s3Elems,
      BruhatLe x y → BruhatLe y z → BruhatLe x z := by
  decide

theorem part4_s3_complete_theory :
    ∃ B P Q : Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) → Polynomial ℤ,
      IsBarBasis B ∧ IsKLPoly B P ∧ IsKLInversion P Q ∧
      (∀ x w, Q x w = P (longestPerm 3 * w) (longestPerm 3 * x)) ∧
      (∀ x y, (BruhatLe x y → P x y = 1 ∧ Q x y = 1) ∧
              (¬ BruhatLe x y → P x y = 0 ∧ Q x y = 0)) ∧
      (∀ x y z, BruhatLe x y → BruhatLe y z → ∀ i,
        (P y z).coeff i ≤ (P x z).coeff i ∧ (Q x y).coeff i ≤ (Q x z).coeff i) := by
  refine ⟨s3B, s3P, s3P, isBarBasis_s3B, isKLPoly_s3P, isKLInversion_s3P, ?_, ?_, ?_⟩
  · intro x w
    unfold s3P
    have hiff := s3_duality_bruhat_list x (s3Elems_mem x) w (s3Elems_mem w)
    by_cases h : BruhatLe x w
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
  · intro x y
    unfold s3P
    exact ⟨fun h => ⟨if_pos h, if_pos h⟩, fun h => ⟨if_neg h, if_neg h⟩⟩
  · intro x y z hxy hyz i
    have hxz := s3_bruhat_trans_list x (s3Elems_mem x) y (s3Elems_mem y) z (s3Elems_mem z) hxy hyz
    simp [s3P, hxy, hyz, hxz]

end OMA.S_mo_342020.Part4

end Part4Section

section Part5Section

namespace OMA.S_mo_342020.Part5

open OMA.S_mo_342020

private abbrev Poly6 := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ

private def pZero : Poly6 := (0, 0, 0, 0, 0, 0, 0)
private def pOne : Poly6 := (1, 0, 0, 0, 0, 0, 0)
private def pXP1 : Poly6 := (1, 1, 0, 0, 0, 0, 0)

private def pEq (a b : Poly6) : Bool :=
  a.1 == b.1 && a.2.1 == b.2.1 && a.2.2.1 == b.2.2.1 && a.2.2.2.1 == b.2.2.2.1 &&
  a.2.2.2.2.1 == b.2.2.2.2.1 && a.2.2.2.2.2.1 == b.2.2.2.2.2.1 && a.2.2.2.2.2.2 == b.2.2.2.2.2.2

private lemma eq_of_pEq {a b : Poly6} (h : pEq a b = true) : a = b := by
  rcases a with ⟨a0, a1, a2, a3, a4, a5, a6⟩
  rcases b with ⟨b0, b1, b2, b3, b4, b5, b6⟩
  simp only [pEq, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  subst h0; subst h1; subst h2; subst h3; subst h4; subst h5; subst h6
  rfl

private def pAdd (a b : Poly6) : Poly6 :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2.1 + b.2.2.2.1,
   a.2.2.2.2.1 + b.2.2.2.2.1, a.2.2.2.2.2.1 + b.2.2.2.2.2.1, a.2.2.2.2.2.2 + b.2.2.2.2.2.2)

private def pHecke (a b : Poly6) : Poly6 :=
  (b.1, a.1 + b.2.1 - b.1, a.2.1 + b.2.2.1 - b.2.1, a.2.2.1 + b.2.2.2.1 - b.2.2.1,
   a.2.2.2.1 + b.2.2.2.2.1 - b.2.2.2.1, a.2.2.2.2.1 + b.2.2.2.2.2.1 - b.2.2.2.2.1,
   a.2.2.2.2.2.1 - b.2.2.2.2.2.1)

private def pShift (d : ℕ) (a : Poly6) : Poly6 :=
  match d with
  | 0 => a
  | 1 => (0, a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2.1)
  | 2 => (0, 0, a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1)
  | 3 => (0, 0, 0, a.1, a.2.1, a.2.2.1, a.2.2.2.1)
  | 4 => (0, 0, 0, 0, a.1, a.2.1, a.2.2.1)
  | 5 => (0, 0, 0, 0, 0, a.1, a.2.1)
  | 6 => (0, 0, 0, 0, 0, 0, a.1)
  | _ => pZero

private def topZero (d : ℕ) (a : Poly6) : Bool :=
  match d with
  | 0 => true
  | 1 => a.2.2.2.2.2.2 == 0
  | 2 => a.2.2.2.2.2.1 == 0 && a.2.2.2.2.2.2 == 0
  | 3 => a.2.2.2.2.1 == 0 && a.2.2.2.2.2.1 == 0 && a.2.2.2.2.2.2 == 0
  | 4 => a.2.2.2.1 == 0 && a.2.2.2.2.1 == 0 && a.2.2.2.2.2.1 == 0 && a.2.2.2.2.2.2 == 0
  | 5 => a.2.2.1 == 0 && a.2.2.2.1 == 0 && a.2.2.2.2.1 == 0 && a.2.2.2.2.2.1 == 0 && a.2.2.2.2.2.2 == 0
  | 6 => a.2.1 == 0 && a.2.2.1 == 0 && a.2.2.2.1 == 0 && a.2.2.2.2.1 == 0 && a.2.2.2.2.2.1 == 0 && a.2.2.2.2.2.2 == 0
  | _ => false

private noncomputable def toPoly (a : Poly6) : Polynomial ℤ :=
  Polynomial.C a.1 +
  Polynomial.C a.2.1 * Polynomial.X +
  Polynomial.C a.2.2.1 * Polynomial.X ^ 2 +
  Polynomial.C a.2.2.2.1 * Polynomial.X ^ 3 +
  Polynomial.C a.2.2.2.2.1 * Polynomial.X ^ 4 +
  Polynomial.C a.2.2.2.2.2.1 * Polynomial.X ^ 5 +
  Polynomial.C a.2.2.2.2.2.2 * Polynomial.X ^ 6

private lemma toPoly_pZero : toPoly pZero = 0 := by
  simp only [toPoly, pZero, map_zero, zero_mul, add_zero]

private lemma toPoly_pOne : toPoly pOne = 1 := by
  simp only [toPoly, pOne, map_one, map_zero, zero_mul, add_zero]

private lemma toPoly_pXP1 : toPoly pXP1 = Polynomial.X + 1 := by
  simp only [toPoly, pXP1, map_one, map_zero, one_mul, zero_mul, add_zero]
  ring

private lemma toPoly_pAdd (a b : Poly6) : toPoly (pAdd a b) = toPoly a + toPoly b := by
  simp only [toPoly, pAdd, map_add]
  ring

private lemma toPoly_pHecke (a b : Poly6) (ha : a.2.2.2.2.2.2 = 0) (hb : b.2.2.2.2.2.2 = 0) :
    toPoly (pHecke a b) = Polynomial.X * toPoly a + (1 - Polynomial.X) * toPoly b := by
  simp only [toPoly, pHecke, ha, hb, map_add, map_sub, map_zero, zero_mul, add_zero]
  ring

private lemma toPoly_pShift (d : ℕ) (a : Poly6) (h : topZero d a = true) :
    toPoly (pShift d a) = Polynomial.X ^ d * toPoly a := by
  match d with
  | 0 => simp only [pShift, pow_zero, one_mul]
  | 1 =>
    simp only [topZero, beq_iff_eq] at h
    simp only [toPoly, pShift, h, map_zero, zero_mul, add_zero, zero_add]; ring
  | 2 =>
    simp only [topZero, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨h5, h6⟩
    simp only [toPoly, pShift, h5, h6, map_zero, zero_mul, add_zero, zero_add]; ring
  | 3 =>
    simp only [topZero, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨h4, h5⟩, h6⟩
    simp only [toPoly, pShift, h4, h5, h6, map_zero, zero_mul, add_zero, zero_add]; ring
  | 4 =>
    simp only [topZero, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨h3, h4⟩, h5⟩, h6⟩
    simp only [toPoly, pShift, h3, h4, h5, h6, map_zero, zero_mul, add_zero, zero_add]; ring
  | 5 =>
    simp only [topZero, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨h2, h3⟩, h4⟩, h5⟩, h6⟩
    simp only [toPoly, pShift, h2, h3, h4, h5, h6, map_zero, zero_mul, add_zero, zero_add]; ring
  | 6 =>
    simp only [topZero, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    simp only [toPoly, pShift, h1, h2, h3, h4, h5, h6, map_zero, zero_mul, add_zero, zero_add]; ring
  | _ + 7 => simp only [topZero, Bool.false_eq_true] at h

private lemma topZero_pred (d : ℕ) (a : Poly6) (h : topZero d a = true) :
    topZero (d - 1) a = true := by
  match d with
  | 0 => rfl
  | 1 => rfl
  | 2 => simp only [topZero, Bool.and_eq_true] at h ⊢; exact h.2
  | 3 => simp only [topZero, Bool.and_eq_true] at h ⊢; exact ⟨h.1.2, h.2⟩
  | 4 => simp only [topZero, Bool.and_eq_true] at h ⊢; exact ⟨⟨h.1.1.2, h.1.2⟩, h.2⟩
  | 5 => simp only [topZero, Bool.and_eq_true] at h ⊢; exact ⟨⟨⟨h.1.1.1.2, h.1.1.2⟩, h.1.2⟩, h.2⟩
  | 6 => simp only [topZero, Bool.and_eq_true] at h ⊢; exact ⟨⟨⟨⟨h.1.1.1.1.2, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩
  | _ + 7 => simp only [topZero, Bool.false_eq_true] at h

private def tupleOfIdx (k : Fin 24) : Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
  match k.val with
  | 0 => (⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩)
  | 1 => (⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩, ⟨2, by omega⟩)
  | 2 => (⟨0, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩)
  | 3 => (⟨0, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨1, by omega⟩)
  | 4 => (⟨0, by omega⟩, ⟨3, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩)
  | 5 => (⟨0, by omega⟩, ⟨3, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩)
  | 6 => (⟨1, by omega⟩, ⟨0, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩)
  | 7 => (⟨1, by omega⟩, ⟨0, by omega⟩, ⟨3, by omega⟩, ⟨2, by omega⟩)
  | 8 => (⟨1, by omega⟩, ⟨2, by omega⟩, ⟨0, by omega⟩, ⟨3, by omega⟩)
  | 9 => (⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨0, by omega⟩)
  | 10 => (⟨1, by omega⟩, ⟨3, by omega⟩, ⟨0, by omega⟩, ⟨2, by omega⟩)
  | 11 => (⟨1, by omega⟩, ⟨3, by omega⟩, ⟨2, by omega⟩, ⟨0, by omega⟩)
  | 12 => (⟨2, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩)
  | 13 => (⟨2, by omega⟩, ⟨0, by omega⟩, ⟨3, by omega⟩, ⟨1, by omega⟩)
  | 14 => (⟨2, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩, ⟨3, by omega⟩)
  | 15 => (⟨2, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩, ⟨0, by omega⟩)
  | 16 => (⟨2, by omega⟩, ⟨3, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩)
  | 17 => (⟨2, by omega⟩, ⟨3, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩)
  | 18 => (⟨3, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩)
  | 19 => (⟨3, by omega⟩, ⟨0, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩)
  | 20 => (⟨3, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩, ⟨2, by omega⟩)
  | 21 => (⟨3, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨0, by omega⟩)
  | 22 => (⟨3, by omega⟩, ⟨2, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩)
  | 23 => (⟨3, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩)
  | _ => (⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩)

private def idxOfTuple (a b c d : Fin 4) : Fin 24 :=
  match a.val, b.val, c.val, d.val with
  | 0, 1, 2, 3 => ⟨0, by omega⟩
  | 0, 1, 3, 2 => ⟨1, by omega⟩
  | 0, 2, 1, 3 => ⟨2, by omega⟩
  | 0, 2, 3, 1 => ⟨3, by omega⟩
  | 0, 3, 1, 2 => ⟨4, by omega⟩
  | 0, 3, 2, 1 => ⟨5, by omega⟩
  | 1, 0, 2, 3 => ⟨6, by omega⟩
  | 1, 0, 3, 2 => ⟨7, by omega⟩
  | 1, 2, 0, 3 => ⟨8, by omega⟩
  | 1, 2, 3, 0 => ⟨9, by omega⟩
  | 1, 3, 0, 2 => ⟨10, by omega⟩
  | 1, 3, 2, 0 => ⟨11, by omega⟩
  | 2, 0, 1, 3 => ⟨12, by omega⟩
  | 2, 0, 3, 1 => ⟨13, by omega⟩
  | 2, 1, 0, 3 => ⟨14, by omega⟩
  | 2, 1, 3, 0 => ⟨15, by omega⟩
  | 2, 3, 0, 1 => ⟨16, by omega⟩
  | 2, 3, 1, 0 => ⟨17, by omega⟩
  | 3, 0, 1, 2 => ⟨18, by omega⟩
  | 3, 0, 2, 1 => ⟨19, by omega⟩
  | 3, 1, 0, 2 => ⟨20, by omega⟩
  | 3, 1, 2, 0 => ⟨21, by omega⟩
  | 3, 2, 0, 1 => ⟨22, by omega⟩
  | 3, 2, 1, 0 => ⟨23, by omega⟩
  | _, _, _, _ => ⟨0, by omega⟩

private def applyTuple (t : Fin 4 × Fin 4 × Fin 4 × Fin 4) (i : Fin 4) : Fin 4 :=
  match i.val with
  | 0 => t.1
  | 1 => t.2.1
  | 2 => t.2.2.1
  | _ => t.2.2.2

private def invIdx (k : Fin 24) : Fin 24 :=
  match k.val with
  | 0 => ⟨0, by omega⟩
  | 1 => ⟨1, by omega⟩
  | 2 => ⟨2, by omega⟩
  | 3 => ⟨4, by omega⟩
  | 4 => ⟨3, by omega⟩
  | 5 => ⟨5, by omega⟩
  | 6 => ⟨6, by omega⟩
  | 7 => ⟨7, by omega⟩
  | 8 => ⟨12, by omega⟩
  | 9 => ⟨18, by omega⟩
  | 10 => ⟨13, by omega⟩
  | 11 => ⟨19, by omega⟩
  | 12 => ⟨8, by omega⟩
  | 13 => ⟨10, by omega⟩
  | 14 => ⟨14, by omega⟩
  | 15 => ⟨20, by omega⟩
  | 16 => ⟨16, by omega⟩
  | 17 => ⟨22, by omega⟩
  | 18 => ⟨9, by omega⟩
  | 19 => ⟨11, by omega⟩
  | 20 => ⟨15, by omega⟩
  | 21 => ⟨21, by omega⟩
  | 22 => ⟨17, by omega⟩
  | 23 => ⟨23, by omega⟩
  | _ => ⟨0, by omega⟩

private lemma applyTuple_left_inv : ∀ k : Fin 24, ∀ i : Fin 4,
    applyTuple (tupleOfIdx (invIdx k)) (applyTuple (tupleOfIdx k) i) = i := by decide

private lemma applyTuple_right_inv : ∀ k : Fin 24, ∀ i : Fin 4,
    applyTuple (tupleOfIdx k) (applyTuple (tupleOfIdx (invIdx k)) i) = i := by decide

private def permOfIdx (k : Fin 24) : Equiv.Perm (Fin 4) where
  toFun := applyTuple (tupleOfIdx k)
  invFun := applyTuple (tupleOfIdx (invIdx k))
  left_inv := applyTuple_left_inv k
  right_inv := applyTuple_right_inv k

private def idxOfPerm (p : Equiv.Perm (Fin 4)) : Fin 24 :=
  idxOfTuple (p ⟨0, by omega⟩) (p ⟨1, by omega⟩) (p ⟨2, by omega⟩) (p ⟨3, by omega⟩)

private lemma tupleOfIdx_idxOfTuple :
    ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      tupleOfIdx (idxOfTuple a b c d) = (a, b, c, d) := by decide

private lemma permOfIdx_idxOfPerm (p : Equiv.Perm (Fin 4)) : permOfIdx (idxOfPerm p) = p := by
  have hne : ∀ i j : Fin 4, i.val ≠ j.val → p i ≠ p j := fun i j hij h =>
    hij (congrArg Fin.val (p.injective h))
  have ht := tupleOfIdx_idxOfTuple (p ⟨0, by omega⟩) (p ⟨1, by omega⟩)
    (p ⟨2, by omega⟩) (p ⟨3, by omega⟩)
    (hne _ _ (by show (0 : ℕ) ≠ 1; omega)) (hne _ _ (by show (0 : ℕ) ≠ 2; omega))
    (hne _ _ (by show (0 : ℕ) ≠ 3; omega)) (hne _ _ (by show (1 : ℕ) ≠ 2; omega))
    (hne _ _ (by show (1 : ℕ) ≠ 3; omega)) (hne _ _ (by show (2 : ℕ) ≠ 3; omega))
  ext i
  change (applyTuple (tupleOfIdx (idxOfPerm p)) i).val = (p i).val
  unfold idxOfPerm
  rw [ht]
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

private lemma idxOfPerm_permOfIdx : ∀ k : Fin 24, idxOfPerm (permOfIdx k) = k := by decide

private def equivS4 : Equiv.Perm (Fin 4) ≃ Fin 24 where
  toFun := idxOfPerm
  invFun := permOfIdx
  left_inv := permOfIdx_idxOfPerm
  right_inv := idxOfPerm_permOfIdx

private def len24 (k : Fin 24) : ℕ :=
  match k.val with
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | 4 => 2
  | 5 => 3
  | 6 => 1
  | 7 => 2
  | 8 => 2
  | 9 => 3
  | 10 => 3
  | 11 => 4
  | 12 => 2
  | 13 => 3
  | 14 => 3
  | 15 => 4
  | 16 => 4
  | 17 => 5
  | 18 => 3
  | 19 => 4
  | 20 => 4
  | 21 => 5
  | 22 => 5
  | 23 => 6
  | _ => 0

private lemma coxeterLen_permOfIdx : ∀ k : Fin 24, coxeterLen (permOfIdx k) = len24 k := by
  decide

private def leftMul24 (s : Fin 3) (k : Fin 24) : Fin 24 :=
  let t := tupleOfIdx k
  let sw (u : Fin 4) : Fin 4 :=
    if u.val = s.val then ⟨s.val + 1, by omega⟩
    else if u.val = s.val + 1 then ⟨s.val, by omega⟩
    else u
  idxOfTuple (sw t.1) (sw t.2.1) (sw t.2.2.1) (sw t.2.2.2)

private lemma simpleRefl_mul_permOfIdx : ∀ (s : Fin 3) (k : Fin 24),
    simpleRefl s * permOfIdx k = permOfIdx (leftMul24 s k) := by
  intro s k
  ext i
  revert s k i
  decide

private def rank24 (k : Fin 24) (i j : Fin 4) : ℕ :=
  let t := tupleOfIdx k
  (if (⟨0, by omega⟩ : Fin 4) ≤ i ∧ t.1 ≤ j then 1 else 0) +
  (if (⟨1, by omega⟩ : Fin 4) ≤ i ∧ t.2.1 ≤ j then 1 else 0) +
  (if (⟨2, by omega⟩ : Fin 4) ≤ i ∧ t.2.2.1 ≤ j then 1 else 0) +
  (if (⟨3, by omega⟩ : Fin 4) ≤ i ∧ t.2.2.2 ≤ j then 1 else 0)

private lemma rank_eq_rank24 (k : Fin 24) (i j : Fin 4) :
    (Finset.univ.filter (fun a : Fin 4 => a ≤ i ∧ permOfIdx k a ≤ j)).card = rank24 k i j := by
  revert k i j
  decide

private def bruhat24 (x y : Fin 24) : Bool :=
  (List.finRange 4).all fun i => (List.finRange 4).all fun j => decide (rank24 y i j ≤ rank24 x i j)

private lemma bruhatLe_permOfIdx (x y : Fin 24) :
    BruhatLe (permOfIdx x) (permOfIdx y) ↔ bruhat24 x y = true := by
  unfold BruhatLe bruhat24
  simp only [rank_eq_rank24, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq]

private def isSingular24 (x y : Fin 24) : Bool :=
  (y.val == 16 && (x.val == 0 || x.val == 2)) ||
  (y.val == 21 && (x.val == 0 || x.val == 1 || x.val == 6 || x.val == 7))

private lemma klPolyS4_permOfIdx (x y : Fin 24) :
    klPolyS4 (permOfIdx x) (permOfIdx y) =
      if isSingular24 x y = true then Polynomial.X + 1
      else if bruhat24 x y = true then 1 else 0 := by
  unfold klPolyS4
  have hsing :
      (((((permOfIdx y ⟨0, by omega⟩).val = 2 ∧ (permOfIdx y ⟨1, by omega⟩).val = 3 ∧
         (permOfIdx y ⟨2, by omega⟩).val = 0 ∧ (permOfIdx y ⟨3, by omega⟩).val = 1 ∧
         (((permOfIdx x ⟨0, by omega⟩).val = 0 ∧ (permOfIdx x ⟨1, by omega⟩).val = 1 ∧
           (permOfIdx x ⟨2, by omega⟩).val = 2 ∧ (permOfIdx x ⟨3, by omega⟩).val = 3) ∨
          ((permOfIdx x ⟨0, by omega⟩).val = 0 ∧ (permOfIdx x ⟨1, by omega⟩).val = 2 ∧
           (permOfIdx x ⟨2, by omega⟩).val = 1 ∧ (permOfIdx x ⟨3, by omega⟩).val = 3))) ∨
        ((permOfIdx y ⟨0, by omega⟩).val = 3 ∧ (permOfIdx y ⟨1, by omega⟩).val = 1 ∧
         (permOfIdx y ⟨2, by omega⟩).val = 2 ∧ (permOfIdx y ⟨3, by omega⟩).val = 0 ∧
         (((permOfIdx x ⟨0, by omega⟩).val = 0 ∧ (permOfIdx x ⟨1, by omega⟩).val = 1 ∧
           (permOfIdx x ⟨2, by omega⟩).val = 2 ∧ (permOfIdx x ⟨3, by omega⟩).val = 3) ∨
          ((permOfIdx x ⟨0, by omega⟩).val = 0 ∧ (permOfIdx x ⟨1, by omega⟩).val = 1 ∧
           (permOfIdx x ⟨2, by omega⟩).val = 3 ∧ (permOfIdx x ⟨3, by omega⟩).val = 2) ∨
          ((permOfIdx x ⟨0, by omega⟩).val = 1 ∧ (permOfIdx x ⟨1, by omega⟩).val = 0 ∧
           (permOfIdx x ⟨2, by omega⟩).val = 2 ∧ (permOfIdx x ⟨3, by omega⟩).val = 3) ∨
          ((permOfIdx x ⟨0, by omega⟩).val = 1 ∧ (permOfIdx x ⟨1, by omega⟩).val = 0 ∧
           (permOfIdx x ⟨2, by omega⟩).val = 3 ∧ (permOfIdx x ⟨3, by omega⟩).val = 2))))) ↔
        isSingular24 x y = true) := by
    revert x y; decide
  simp only [hsing, bruhatLe_permOfIdx]

private def barRow24 (y x : Fin 24) : Poly6 :=
  match y.val, x.val with
  | 0, 0 => (1, 0, 0, 0, 0, 0, 0)
  | 1, 0 => (1, -1, 0, 0, 0, 0, 0)
  | 1, 1 => (1, 0, 0, 0, 0, 0, 0)
  | 2, 0 => (1, -1, 0, 0, 0, 0, 0)
  | 2, 2 => (1, 0, 0, 0, 0, 0, 0)
  | 3, 0 => (1, -2, 1, 0, 0, 0, 0)
  | 3, 1 => (1, -1, 0, 0, 0, 0, 0)
  | 3, 2 => (1, -1, 0, 0, 0, 0, 0)
  | 3, 3 => (1, 0, 0, 0, 0, 0, 0)
  | 4, 0 => (1, -2, 1, 0, 0, 0, 0)
  | 4, 1 => (1, -1, 0, 0, 0, 0, 0)
  | 4, 2 => (1, -1, 0, 0, 0, 0, 0)
  | 4, 4 => (1, 0, 0, 0, 0, 0, 0)
  | 5, 0 => (1, -2, 2, -1, 0, 0, 0)
  | 5, 1 => (1, -2, 1, 0, 0, 0, 0)
  | 5, 2 => (1, -2, 1, 0, 0, 0, 0)
  | 5, 3 => (1, -1, 0, 0, 0, 0, 0)
  | 5, 4 => (1, -1, 0, 0, 0, 0, 0)
  | 5, 5 => (1, 0, 0, 0, 0, 0, 0)
  | 6, 0 => (1, -1, 0, 0, 0, 0, 0)
  | 6, 6 => (1, 0, 0, 0, 0, 0, 0)
  | 7, 0 => (1, -2, 1, 0, 0, 0, 0)
  | 7, 1 => (1, -1, 0, 0, 0, 0, 0)
  | 7, 6 => (1, -1, 0, 0, 0, 0, 0)
  | 7, 7 => (1, 0, 0, 0, 0, 0, 0)
  | 8, 0 => (1, -2, 1, 0, 0, 0, 0)
  | 8, 2 => (1, -1, 0, 0, 0, 0, 0)
  | 8, 6 => (1, -1, 0, 0, 0, 0, 0)
  | 8, 8 => (1, 0, 0, 0, 0, 0, 0)
  | 9, 0 => (1, -3, 3, -1, 0, 0, 0)
  | 9, 1 => (1, -2, 1, 0, 0, 0, 0)
  | 9, 2 => (1, -2, 1, 0, 0, 0, 0)
  | 9, 3 => (1, -1, 0, 0, 0, 0, 0)
  | 9, 6 => (1, -2, 1, 0, 0, 0, 0)
  | 9, 7 => (1, -1, 0, 0, 0, 0, 0)
  | 9, 8 => (1, -1, 0, 0, 0, 0, 0)
  | 9, 9 => (1, 0, 0, 0, 0, 0, 0)
  | 10, 0 => (1, -3, 3, -1, 0, 0, 0)
  | 10, 1 => (1, -2, 1, 0, 0, 0, 0)
  | 10, 2 => (1, -2, 1, 0, 0, 0, 0)
  | 10, 4 => (1, -1, 0, 0, 0, 0, 0)
  | 10, 6 => (1, -2, 1, 0, 0, 0, 0)
  | 10, 7 => (1, -1, 0, 0, 0, 0, 0)
  | 10, 8 => (1, -1, 0, 0, 0, 0, 0)
  | 10, 10 => (1, 0, 0, 0, 0, 0, 0)
  | 11, 0 => (1, -3, 4, -3, 1, 0, 0)
  | 11, 1 => (1, -3, 3, -1, 0, 0, 0)
  | 11, 2 => (1, -3, 3, -1, 0, 0, 0)
  | 11, 3 => (1, -2, 1, 0, 0, 0, 0)
  | 11, 4 => (1, -2, 1, 0, 0, 0, 0)
  | 11, 5 => (1, -1, 0, 0, 0, 0, 0)
  | 11, 6 => (1, -2, 2, -1, 0, 0, 0)
  | 11, 7 => (1, -2, 1, 0, 0, 0, 0)
  | 11, 8 => (1, -2, 1, 0, 0, 0, 0)
  | 11, 9 => (1, -1, 0, 0, 0, 0, 0)
  | 11, 10 => (1, -1, 0, 0, 0, 0, 0)
  | 11, 11 => (1, 0, 0, 0, 0, 0, 0)
  | 12, 0 => (1, -2, 1, 0, 0, 0, 0)
  | 12, 2 => (1, -1, 0, 0, 0, 0, 0)
  | 12, 6 => (1, -1, 0, 0, 0, 0, 0)
  | 12, 12 => (1, 0, 0, 0, 0, 0, 0)
  | 13, 0 => (1, -3, 3, -1, 0, 0, 0)
  | 13, 1 => (1, -2, 1, 0, 0, 0, 0)
  | 13, 2 => (1, -2, 1, 0, 0, 0, 0)
  | 13, 3 => (1, -1, 0, 0, 0, 0, 0)
  | 13, 6 => (1, -2, 1, 0, 0, 0, 0)
  | 13, 7 => (1, -1, 0, 0, 0, 0, 0)
  | 13, 12 => (1, -1, 0, 0, 0, 0, 0)
  | 13, 13 => (1, 0, 0, 0, 0, 0, 0)
  | 14, 0 => (1, -2, 2, -1, 0, 0, 0)
  | 14, 2 => (1, -2, 1, 0, 0, 0, 0)
  | 14, 6 => (1, -2, 1, 0, 0, 0, 0)
  | 14, 8 => (1, -1, 0, 0, 0, 0, 0)
  | 14, 12 => (1, -1, 0, 0, 0, 0, 0)
  | 14, 14 => (1, 0, 0, 0, 0, 0, 0)
  | 15, 0 => (1, -3, 4, -3, 1, 0, 0)
  | 15, 1 => (1, -2, 2, -1, 0, 0, 0)
  | 15, 2 => (1, -3, 3, -1, 0, 0, 0)
  | 15, 3 => (1, -2, 1, 0, 0, 0, 0)
  | 15, 6 => (1, -3, 3, -1, 0, 0, 0)
  | 15, 7 => (1, -2, 1, 0, 0, 0, 0)
  | 15, 8 => (1, -2, 1, 0, 0, 0, 0)
  | 15, 9 => (1, -1, 0, 0, 0, 0, 0)
  | 15, 12 => (1, -2, 1, 0, 0, 0, 0)
  | 15, 13 => (1, -1, 0, 0, 0, 0, 0)
  | 15, 14 => (1, -1, 0, 0, 0, 0, 0)
  | 15, 15 => (1, 0, 0, 0, 0, 0, 0)
  | 16, 0 => (1, -3, 4, -3, 1, 0, 0)
  | 16, 1 => (1, -3, 3, -1, 0, 0, 0)
  | 16, 2 => (1, -3, 3, -1, 0, 0, 0)
  | 16, 3 => (1, -2, 1, 0, 0, 0, 0)
  | 16, 4 => (1, -2, 1, 0, 0, 0, 0)
  | 16, 5 => (1, -1, 0, 0, 0, 0, 0)
  | 16, 6 => (1, -3, 3, -1, 0, 0, 0)
  | 16, 7 => (1, -2, 1, 0, 0, 0, 0)
  | 16, 8 => (1, -2, 1, 0, 0, 0, 0)
  | 16, 10 => (1, -1, 0, 0, 0, 0, 0)
  | 16, 12 => (1, -2, 1, 0, 0, 0, 0)
  | 16, 13 => (1, -1, 0, 0, 0, 0, 0)
  | 16, 14 => (1, -1, 0, 0, 0, 0, 0)
  | 16, 16 => (1, 0, 0, 0, 0, 0, 0)
  | 17, 0 => (1, -3, 4, -4, 3, -1, 0)
  | 17, 1 => (1, -3, 4, -3, 1, 0, 0)
  | 17, 2 => (1, -3, 4, -3, 1, 0, 0)
  | 17, 3 => (1, -3, 3, -1, 0, 0, 0)
  | 17, 4 => (1, -2, 2, -1, 0, 0, 0)
  | 17, 5 => (1, -2, 1, 0, 0, 0, 0)
  | 17, 6 => (1, -3, 4, -3, 1, 0, 0)
  | 17, 7 => (1, -3, 3, -1, 0, 0, 0)
  | 17, 8 => (1, -3, 3, -1, 0, 0, 0)
  | 17, 9 => (1, -2, 1, 0, 0, 0, 0)
  | 17, 10 => (1, -2, 1, 0, 0, 0, 0)
  | 17, 11 => (1, -1, 0, 0, 0, 0, 0)
  | 17, 12 => (1, -2, 2, -1, 0, 0, 0)
  | 17, 13 => (1, -2, 1, 0, 0, 0, 0)
  | 17, 14 => (1, -2, 1, 0, 0, 0, 0)
  | 17, 15 => (1, -1, 0, 0, 0, 0, 0)
  | 17, 16 => (1, -1, 0, 0, 0, 0, 0)
  | 17, 17 => (1, 0, 0, 0, 0, 0, 0)
  | 18, 0 => (1, -3, 3, -1, 0, 0, 0)
  | 18, 1 => (1, -2, 1, 0, 0, 0, 0)
  | 18, 2 => (1, -2, 1, 0, 0, 0, 0)
  | 18, 4 => (1, -1, 0, 0, 0, 0, 0)
  | 18, 6 => (1, -2, 1, 0, 0, 0, 0)
  | 18, 7 => (1, -1, 0, 0, 0, 0, 0)
  | 18, 12 => (1, -1, 0, 0, 0, 0, 0)
  | 18, 18 => (1, 0, 0, 0, 0, 0, 0)
  | 19, 0 => (1, -3, 4, -3, 1, 0, 0)
  | 19, 1 => (1, -3, 3, -1, 0, 0, 0)
  | 19, 2 => (1, -3, 3, -1, 0, 0, 0)
  | 19, 3 => (1, -2, 1, 0, 0, 0, 0)
  | 19, 4 => (1, -2, 1, 0, 0, 0, 0)
  | 19, 5 => (1, -1, 0, 0, 0, 0, 0)
  | 19, 6 => (1, -2, 2, -1, 0, 0, 0)
  | 19, 7 => (1, -2, 1, 0, 0, 0, 0)
  | 19, 12 => (1, -2, 1, 0, 0, 0, 0)
  | 19, 13 => (1, -1, 0, 0, 0, 0, 0)
  | 19, 18 => (1, -1, 0, 0, 0, 0, 0)
  | 19, 19 => (1, 0, 0, 0, 0, 0, 0)
  | 20, 0 => (1, -3, 4, -3, 1, 0, 0)
  | 20, 1 => (1, -2, 2, -1, 0, 0, 0)
  | 20, 2 => (1, -3, 3, -1, 0, 0, 0)
  | 20, 4 => (1, -2, 1, 0, 0, 0, 0)
  | 20, 6 => (1, -3, 3, -1, 0, 0, 0)
  | 20, 7 => (1, -2, 1, 0, 0, 0, 0)
  | 20, 8 => (1, -2, 1, 0, 0, 0, 0)
  | 20, 10 => (1, -1, 0, 0, 0, 0, 0)
  | 20, 12 => (1, -2, 1, 0, 0, 0, 0)
  | 20, 14 => (1, -1, 0, 0, 0, 0, 0)
  | 20, 18 => (1, -1, 0, 0, 0, 0, 0)
  | 20, 20 => (1, 0, 0, 0, 0, 0, 0)
  | 21, 0 => (1, -3, 5, -5, 3, -1, 0)
  | 21, 1 => (1, -3, 4, -3, 1, 0, 0)
  | 21, 2 => (1, -4, 6, -4, 1, 0, 0)
  | 21, 3 => (1, -3, 3, -1, 0, 0, 0)
  | 21, 4 => (1, -3, 3, -1, 0, 0, 0)
  | 21, 5 => (1, -2, 1, 0, 0, 0, 0)
  | 21, 6 => (1, -3, 4, -3, 1, 0, 0)
  | 21, 7 => (1, -3, 3, -1, 0, 0, 0)
  | 21, 8 => (1, -3, 3, -1, 0, 0, 0)
  | 21, 9 => (1, -2, 1, 0, 0, 0, 0)
  | 21, 10 => (1, -2, 1, 0, 0, 0, 0)
  | 21, 11 => (1, -1, 0, 0, 0, 0, 0)
  | 21, 12 => (1, -3, 3, -1, 0, 0, 0)
  | 21, 13 => (1, -2, 1, 0, 0, 0, 0)
  | 21, 14 => (1, -2, 1, 0, 0, 0, 0)
  | 21, 15 => (1, -1, 0, 0, 0, 0, 0)
  | 21, 18 => (1, -2, 1, 0, 0, 0, 0)
  | 21, 19 => (1, -1, 0, 0, 0, 0, 0)
  | 21, 20 => (1, -1, 0, 0, 0, 0, 0)
  | 21, 21 => (1, 0, 0, 0, 0, 0, 0)
  | 22, 0 => (1, -3, 4, -4, 3, -1, 0)
  | 22, 1 => (1, -3, 4, -3, 1, 0, 0)
  | 22, 2 => (1, -3, 4, -3, 1, 0, 0)
  | 22, 3 => (1, -2, 2, -1, 0, 0, 0)
  | 22, 4 => (1, -3, 3, -1, 0, 0, 0)
  | 22, 5 => (1, -2, 1, 0, 0, 0, 0)
  | 22, 6 => (1, -3, 4, -3, 1, 0, 0)
  | 22, 7 => (1, -3, 3, -1, 0, 0, 0)
  | 22, 8 => (1, -2, 2, -1, 0, 0, 0)
  | 22, 10 => (1, -2, 1, 0, 0, 0, 0)
  | 22, 12 => (1, -3, 3, -1, 0, 0, 0)
  | 22, 13 => (1, -2, 1, 0, 0, 0, 0)
  | 22, 14 => (1, -2, 1, 0, 0, 0, 0)
  | 22, 16 => (1, -1, 0, 0, 0, 0, 0)
  | 22, 18 => (1, -2, 1, 0, 0, 0, 0)
  | 22, 19 => (1, -1, 0, 0, 0, 0, 0)
  | 22, 20 => (1, -1, 0, 0, 0, 0, 0)
  | 22, 22 => (1, 0, 0, 0, 0, 0, 0)
  | 23, 0 => (1, -3, 4, -4, 4, -3, 1)
  | 23, 1 => (1, -3, 4, -4, 3, -1, 0)
  | 23, 2 => (1, -3, 5, -5, 3, -1, 0)
  | 23, 3 => (1, -3, 4, -3, 1, 0, 0)
  | 23, 4 => (1, -3, 4, -3, 1, 0, 0)
  | 23, 5 => (1, -3, 3, -1, 0, 0, 0)
  | 23, 6 => (1, -3, 4, -4, 3, -1, 0)
  | 23, 7 => (1, -3, 4, -3, 1, 0, 0)
  | 23, 8 => (1, -3, 4, -3, 1, 0, 0)
  | 23, 9 => (1, -2, 2, -1, 0, 0, 0)
  | 23, 10 => (1, -3, 3, -1, 0, 0, 0)
  | 23, 11 => (1, -2, 1, 0, 0, 0, 0)
  | 23, 12 => (1, -3, 4, -3, 1, 0, 0)
  | 23, 13 => (1, -3, 3, -1, 0, 0, 0)
  | 23, 14 => (1, -3, 3, -1, 0, 0, 0)
  | 23, 15 => (1, -2, 1, 0, 0, 0, 0)
  | 23, 16 => (1, -2, 1, 0, 0, 0, 0)
  | 23, 17 => (1, -1, 0, 0, 0, 0, 0)
  | 23, 18 => (1, -2, 2, -1, 0, 0, 0)
  | 23, 19 => (1, -2, 1, 0, 0, 0, 0)
  | 23, 20 => (1, -2, 1, 0, 0, 0, 0)
  | 23, 21 => (1, -1, 0, 0, 0, 0, 0)
  | 23, 22 => (1, -1, 0, 0, 0, 0, 0)
  | 23, 23 => (1, 0, 0, 0, 0, 0, 0)
  | _, _ => pZero

private def heckeStep24 (s : Fin 3) (v : Fin 24 → Poly6) (x : Fin 24) : Poly6 :=
  let sx := leftMul24 s x
  if len24 sx < len24 x then v sx else pHecke (v sx) (v x)

private lemma barRow24_one_b : ∀ x : Fin 24,
    pEq (barRow24 ⟨0, by omega⟩ x) (if x = ⟨0, by omega⟩ then pOne else pZero) = true := by decide

private lemma barRow24_one (x : Fin 24) :
    barRow24 ⟨0, by omega⟩ x = if x = ⟨0, by omega⟩ then pOne else pZero :=
  eq_of_pEq (barRow24_one_b x)

private lemma barRow24_topZero_hecke : ∀ (y : Fin 24) (s : Fin 3),
    len24 (leftMul24 s y) < len24 y →
    ∀ x : Fin 24, (barRow24 (leftMul24 s y) x).2.2.2.2.2.2 = 0 := by decide

private lemma barRow24_hecke_b : ∀ (y : Fin 24) (s : Fin 3),
    len24 (leftMul24 s y) < len24 y →
    ∀ x : Fin 24, pEq (barRow24 y x) (heckeStep24 s (barRow24 (leftMul24 s y)) x) = true := by decide

private lemma barRow24_hecke (y : Fin 24) (s : Fin 3) (h : len24 (leftMul24 s y) < len24 y)
    (x : Fin 24) : barRow24 y x = heckeStep24 s (barRow24 (leftMul24 s y)) x :=
  eq_of_pEq (barRow24_hecke_b y s h x)

private lemma permOfIdx_zero : permOfIdx ⟨0, by omega⟩ = (1 : Equiv.Perm (Fin 4)) := by
  ext i
  revert i
  decide

private noncomputable def barS4 (y x : Equiv.Perm (Fin 4)) : Polynomial ℤ :=
  toPoly (barRow24 (idxOfPerm y) (idxOfPerm x))

private lemma barS4_isBarBasis : IsBarBasis barS4 := by
  refine ⟨?_, ?_⟩
  · intro x
    unfold barS4
    have h1 : idxOfPerm (1 : Equiv.Perm (Fin 4)) = ⟨0, by omega⟩ := by decide
    rw [h1, barRow24_one]
    by_cases hx : x = 1
    · subst hx; rw [if_pos rfl, if_pos h1, toPoly_pOne]
    · have hne : idxOfPerm x ≠ ⟨0, by omega⟩ := fun h => by
        have := congrArg permOfIdx h
        rw [permOfIdx_idxOfPerm] at this
        exact hx (this.trans permOfIdx_zero)
      rw [if_neg hx, if_neg hne, toPoly_pZero]
  · intro y s hlen x
    have hy : y = permOfIdx (idxOfPerm y) := (permOfIdx_idxOfPerm y).symm
    have hx : x = permOfIdx (idxOfPerm x) := (permOfIdx_idxOfPerm x).symm
    rw [hy] at hlen ⊢
    rw [hx]
    set ky := idxOfPerm y
    set kx := idxOfPerm x
    rw [simpleRefl_mul_permOfIdx, coxeterLen_permOfIdx, coxeterLen_permOfIdx] at hlen
    unfold barS4 heckeTilde
    dsimp only
    rw [simpleRefl_mul_permOfIdx, simpleRefl_mul_permOfIdx,
      coxeterLen_permOfIdx, coxeterLen_permOfIdx,
      idxOfPerm_permOfIdx, idxOfPerm_permOfIdx, idxOfPerm_permOfIdx, idxOfPerm_permOfIdx]
    rw [barRow24_hecke ky s hlen kx]
    unfold heckeStep24
    by_cases hlt : len24 (leftMul24 s kx) < len24 kx
    · rw [if_pos hlt, if_pos hlt]
    · rw [if_neg hlt, if_neg hlt]
      exact toPoly_pHecke _ _ (barRow24_topZero_hecke ky s hlen (leftMul24 s kx))
        (barRow24_topZero_hecke ky s hlen kx)

private lemma polyRev_zero (d : ℕ) : polyRev d 0 = 0 := by
  simp only [polyRev, Polynomial.coeff_zero, map_zero, zero_mul, Finset.sum_const_zero]

private lemma polyRev_one (d : ℕ) : polyRev d 1 = Polynomial.X ^ d := by
  unfold polyRev
  rw [Finset.sum_eq_single 0]
  · simp only [Polynomial.coeff_one_zero, map_one, one_mul, Nat.sub_zero]
  · intro k _ hk; simp only [Polynomial.coeff_one, if_neg hk, map_zero, zero_mul]
  · intro h0; exact False.elim (h0 (Finset.mem_range.mpr (Nat.zero_lt_succ d)))

private lemma polyRev_add (d : ℕ) (p q : Polynomial ℤ) :
    polyRev d (p + q) = polyRev d p + polyRev d q := by
  unfold polyRev
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Polynomial.coeff_add, map_add, add_mul]

private lemma polyRev_X (d : ℕ) (hd : 1 ≤ d) : polyRev d Polynomial.X = Polynomial.X ^ (d - 1) := by
  unfold polyRev
  rw [Finset.sum_eq_single 1]
  · simp only [Polynomial.coeff_X_one, map_one, one_mul]
  · intro k _ hk; simp only [Polynomial.coeff_X, if_neg hk.symm, map_zero, zero_mul]
  · intro h1; exact False.elim (h1 (Finset.mem_range.mpr (by omega)))

private def klTerm24 (y z x : Fin 24) : Poly6 :=
  if isSingular24 z y then
    pAdd (pShift (len24 y - len24 z) (barRow24 z x))
         (pShift (len24 y - len24 z - 1) (barRow24 z x))
  else if bruhat24 z y then
    pShift (len24 y - len24 z) (barRow24 z x)
  else pZero

private def klTarget24 (x y : Fin 24) : Poly6 :=
  if isSingular24 x y then pXP1 else if bruhat24 x y then pOne else pZero

private def sum24 (f : Fin 24 → Poly6) : Poly6 :=
  (List.finRange 24).foldl (fun acc z => pAdd acc (f z)) pZero

private lemma toPoly_foldl_pAdd (l : List (Fin 24)) (f : Fin 24 → Poly6) (init : Poly6) :
    toPoly (l.foldl (fun acc z => pAdd acc (f z)) init) =
      toPoly init + (l.map (fun z => toPoly (f z))).sum := by
  induction l generalizing init with
  | nil => simp only [List.foldl_nil, List.map_nil, List.sum_nil, add_zero]
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, toPoly_pAdd]
    ring

private lemma toPoly_sum24 (f : Fin 24 → Poly6) :
    toPoly (sum24 f) = ∑ z : Fin 24, toPoly (f z) := by
  unfold sum24
  rw [toPoly_foldl_pAdd, toPoly_pZero, zero_add]
  have hnodup : (List.finRange 24).Nodup := List.nodup_finRange 24
  have huniv : (Finset.univ : Finset (Fin 24)) = ⟨↑(List.finRange 24), hnodup⟩ := by
    ext z
    exact ⟨fun _ => List.mem_finRange z, fun _ => Finset.mem_univ z⟩
  rw [huniv]
  rfl

private lemma barRow24_topZero_bruhat : ∀ (y z x : Fin 24),
    bruhat24 z y = true → topZero (len24 y - len24 z) (barRow24 z x) = true := by decide

private lemma singular_imp_bruhat_and_len : ∀ (z y : Fin 24),
    isSingular24 z y = true → bruhat24 z y = true ∧ 3 ≤ len24 y - len24 z := by decide

private lemma kl_sum_check_b : ∀ (y x : Fin 24),
    pEq (sum24 (fun z => klTerm24 y z x)) (klTarget24 x y) = true := by decide

private lemma kl_sum_check (y x : Fin 24) :
    sum24 (fun z => klTerm24 y z x) = klTarget24 x y :=
  eq_of_pEq (kl_sum_check_b y x)

private lemma bruhat24_refl : ∀ y : Fin 24, bruhat24 y y = true := by decide
private lemma singular_irrefl : ∀ y : Fin 24, isSingular24 y y = false := by decide
private lemma bruhat24_false_of_ne_len_le : ∀ x y : Fin 24,
    x ≠ y → len24 y ≤ len24 x → bruhat24 x y = false ∧ isSingular24 x y = false := by decide

private lemma klPolyS4_isKLPoly : IsKLPoly barS4 klPolyS4 := by
  intro y
  have hy : y = permOfIdx (idxOfPerm y) := (permOfIdx_idxOfPerm y).symm
  rw [hy]
  set ky := idxOfPerm y
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [klPolyS4_permOfIdx, singular_irrefl, bruhat24_refl]; rfl
  · intro x hne hlen
    have hx : x = permOfIdx (idxOfPerm x) := (permOfIdx_idxOfPerm x).symm
    rw [hx] at hne hlen ⊢
    set kx := idxOfPerm x
    have hkne : kx ≠ ky := fun h => hne (congrArg permOfIdx h)
    rw [coxeterLen_permOfIdx, coxeterLen_permOfIdx] at hlen
    have ⟨hb, hs⟩ := bruhat24_false_of_ne_len_le kx ky hkne hlen
    rw [klPolyS4_permOfIdx, hs, hb]; rfl
  · intro x hlt d hd
    have hx : x = permOfIdx (idxOfPerm x) := (permOfIdx_idxOfPerm x).symm
    rw [hx] at hlt hd ⊢
    set kx := idxOfPerm x
    rw [coxeterLen_permOfIdx, coxeterLen_permOfIdx] at hlt hd
    rw [klPolyS4_permOfIdx]
    by_cases hs : isSingular24 kx ky = true
    · rw [if_pos hs]
      have hlen3 := (singular_imp_bruhat_and_len kx ky hs).2
      rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_one,
        if_neg (by omega), if_neg (by omega), add_zero]
    · rw [if_neg hs]
      by_cases hb : bruhat24 kx ky = true
      · rw [if_pos hb, Polynomial.coeff_one, if_neg (by omega)]
      · rw [if_neg hb, Polynomial.coeff_zero]
  · intro x
    have hx : x = permOfIdx (idxOfPerm x) := (permOfIdx_idxOfPerm x).symm
    rw [hx]
    set kx := idxOfPerm x
    rw [Fintype.sum_equiv equivS4
      (fun z => polyRev (coxeterLen (permOfIdx ky) - coxeterLen z) (klPolyS4 z (permOfIdx ky)) * barS4 z (permOfIdx kx))
      (fun kz => polyRev (coxeterLen (permOfIdx ky) - coxeterLen (permOfIdx kz)) (klPolyS4 (permOfIdx kz) (permOfIdx ky)) * barS4 (permOfIdx kz) (permOfIdx kx))
      (fun z => by simp only [equivS4, Equiv.coe_fn_mk, permOfIdx_idxOfPerm])]
    have hterm : ∀ kz : Fin 24,
        polyRev (coxeterLen (permOfIdx ky) - coxeterLen (permOfIdx kz))
          (klPolyS4 (permOfIdx kz) (permOfIdx ky)) * barS4 (permOfIdx kz) (permOfIdx kx) =
        toPoly (klTerm24 ky kz kx) := by
      intro kz
      unfold barS4 klTerm24
      rw [coxeterLen_permOfIdx, coxeterLen_permOfIdx, klPolyS4_permOfIdx,
        idxOfPerm_permOfIdx, idxOfPerm_permOfIdx]
      by_cases hs : isSingular24 kz ky = true
      · have ⟨hb, hlen3⟩ := singular_imp_bruhat_and_len kz ky hs
        have htz := barRow24_topZero_bruhat ky kz kx hb
        rw [if_pos hs, if_pos hs, polyRev_add, polyRev_X _ (by omega), polyRev_one,
          toPoly_pAdd, toPoly_pShift _ _ htz, toPoly_pShift _ _ (topZero_pred _ _ htz)]
        ring
      · rw [if_neg hs, if_neg hs]
        by_cases hb : bruhat24 kz ky = true
        · have htz := barRow24_topZero_bruhat ky kz kx hb
          rw [if_pos hb, if_pos hb, polyRev_one, toPoly_pShift _ _ htz]
        · rw [if_neg hb, if_neg hb, polyRev_zero, zero_mul, toPoly_pZero]
    simp_rw [hterm]
    rw [← toPoly_sum24, kl_sum_check ky kx]
    unfold klTarget24
    rw [klPolyS4_permOfIdx]
    by_cases hs : isSingular24 kx ky = true
    · rw [if_pos hs, if_pos hs, toPoly_pXP1]
    · rw [if_neg hs, if_neg hs]
      by_cases hb : bruhat24 kx ky = true
      · rw [if_pos hb, if_pos hb, toPoly_pOne]
      · rw [if_neg hb, if_neg hb, toPoly_pZero]

private lemma singular_downward_closed : ∀ x y z : Fin 24,
    bruhat24 x y = true → isSingular24 y z = true → isSingular24 x z = true := by decide

private lemma bruhat24_trans : ∀ x y z : Fin 24,
    bruhat24 x y = true → bruhat24 y z = true → bruhat24 x z = true := by decide

theorem part5_s4_kl_poly_monotonicity :
    (∃ B : Equiv.Perm (Fin 4) → Equiv.Perm (Fin 4) → Polynomial ℤ,
        IsBarBasis B ∧ IsKLPoly B klPolyS4) ∧
    (∀ x y : Equiv.Perm (Fin 4), ∀ i : ℕ, 0 ≤ (klPolyS4 x y).coeff i) ∧
    (∀ x y z : Equiv.Perm (Fin 4), BruhatLe x y → BruhatLe y z → ∀ i : ℕ,
        (klPolyS4 y z).coeff i ≤ (klPolyS4 x z).coeff i) := by
  refine ⟨⟨barS4, barS4_isBarBasis, klPolyS4_isKLPoly⟩, ?_, ?_⟩
  · intro x y i
    rw [← permOfIdx_idxOfPerm x, ← permOfIdx_idxOfPerm y, klPolyS4_permOfIdx]
    split_ifs
    · rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_one]
      split_ifs <;> norm_num
    · rw [Polynomial.coeff_one]; split_ifs <;> norm_num
    · rw [Polynomial.coeff_zero]
  · intro x y z hxy hyz i
    rw [← permOfIdx_idxOfPerm x, ← permOfIdx_idxOfPerm y] at hxy
    rw [← permOfIdx_idxOfPerm y, ← permOfIdx_idxOfPerm z] at hyz
    rw [← permOfIdx_idxOfPerm x, ← permOfIdx_idxOfPerm y, ← permOfIdx_idxOfPerm z]
    set kx := idxOfPerm x
    set ky := idxOfPerm y
    set kz := idxOfPerm z
    rw [bruhatLe_permOfIdx] at hxy hyz
    have hxz : bruhat24 kx kz = true := bruhat24_trans kx ky kz hxy hyz
    rw [klPolyS4_permOfIdx ky kz, klPolyS4_permOfIdx kx kz]
    by_cases hsy : isSingular24 ky kz = true
    · have hsx : isSingular24 kx kz = true := singular_downward_closed kx ky kz hxy hsy
      rw [if_pos hsy, if_pos hsx]
    · rw [if_neg hsy, if_pos hyz]
      by_cases hsx : isSingular24 kx kz = true
      · rw [if_pos hsx, Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_one]
        split_ifs <;> norm_num
      · rw [if_neg hsx, if_pos hxz]

end OMA.S_mo_342020.Part5

end Part5Section

section Part6Section

/-!
# Flagship `mo-342020` — Part 6: `S_4` Inverse KL Polynomials, Monotonicity & Sharpness

This standalone module proves `part6_s4_inv_kl_monotonicity_sharpness`: for the dual matrix
`Q4 x w = klPolyS4 (longestPerm 4 * w) (longestPerm 4 * x)` on `S_4`, verifies exact
Kazhdan–Lusztig inversion `IsKLInversion klPolyS4 Q4`, coefficient non-negativity,
coefficientwise monotonicity in the second argument `Q4^i_{x, y} ≤ Q4^i_{x, z}` for all
`x ≤ y ≤ z`, and exhibits the sharpness counterexample showing monotonicity fails in the
first argument (`Q4 1 z = 1`, `Q4 y z = X + 1`).
-/

namespace OMA.S_mo_342020.Part6

open OMA.S_mo_342020

private instance instDecidableBruhatLe {n : ℕ} (x y : Equiv.Perm (Fin n)) :
    Decidable (BruhatLe x y) := by
  unfold BruhatLe
  infer_instance

private def IsSingS4 (x y : Equiv.Perm (Fin 4)) : Prop :=
  let x0 := (x ⟨0, by omega⟩).val
  let x1 := (x ⟨1, by omega⟩).val
  let x2 := (x ⟨2, by omega⟩).val
  let x3 := (x ⟨3, by omega⟩).val
  let y0 := (y ⟨0, by omega⟩).val
  let y1 := (y ⟨1, by omega⟩).val
  let y2 := (y ⟨2, by omega⟩).val
  let y3 := (y ⟨3, by omega⟩).val
  (y0 = 2 ∧ y1 = 3 ∧ y2 = 0 ∧ y3 = 1 ∧
    ((x0 = 0 ∧ x1 = 1 ∧ x2 = 2 ∧ x3 = 3) ∨ (x0 = 0 ∧ x1 = 2 ∧ x2 = 1 ∧ x3 = 3))) ∨
  (y0 = 3 ∧ y1 = 1 ∧ y2 = 2 ∧ y3 = 0 ∧
    ((x0 = 0 ∧ x1 = 1 ∧ x2 = 2 ∧ x3 = 3) ∨ (x0 = 0 ∧ x1 = 1 ∧ x2 = 3 ∧ x3 = 2) ∨
     (x0 = 1 ∧ x1 = 0 ∧ x2 = 2 ∧ x3 = 3) ∨ (x0 = 1 ∧ x1 = 0 ∧ x2 = 3 ∧ x3 = 2)))

private instance instDecidableIsSingS4 (x y : Equiv.Perm (Fin 4)) :
    Decidable (IsSingS4 x y) := by
  unfold IsSingS4
  infer_instance

private def klC0 (x y : Equiv.Perm (Fin 4)) : ℤ :=
  if IsSingS4 x y ∨ BruhatLe x y then 1 else 0

private def klC1 (x y : Equiv.Perm (Fin 4)) : ℤ :=
  if IsSingS4 x y then 1 else 0

private def qC0 (x w : Equiv.Perm (Fin 4)) : ℤ :=
  klC0 (longestPerm 4 * w) (longestPerm 4 * x)

private def qC1 (x w : Equiv.Perm (Fin 4)) : ℤ :=
  klC1 (longestPerm 4 * w) (longestPerm 4 * x)

private lemma klPolyS4_eq (x y : Equiv.Perm (Fin 4)) :
    klPolyS4 x y = Polynomial.C (klC0 x y) + Polynomial.C (klC1 x y) * Polynomial.X := by
  unfold klPolyS4 klC0 klC1
  dsimp only
  by_cases hs : IsSingS4 x y
  · rw [if_pos (Or.inl hs), if_pos hs]
    unfold IsSingS4 at hs
    dsimp only at hs
    rw [if_pos hs]
    simp [add_comm]
  · rw [if_neg hs]
    have hns : ¬ IsSingS4 x y := hs
    unfold IsSingS4 at hs
    dsimp only at hs
    rw [if_neg hs]
    by_cases hb : BruhatLe x y
    · rw [if_pos hb, if_pos (Or.inr hb)]
      simp
    · rw [if_neg hb, if_neg (not_or.mpr ⟨hns, hb⟩)]
      simp

private lemma bruhat_trans {x y z : Equiv.Perm (Fin 4)}
    (hxy : BruhatLe x y) (hyz : BruhatLe y z) : BruhatLe x z :=
  fun i j => le_trans (hyz i j) (hxy i j)

private lemma bruhat_longest_iff :
    ∀ x y : Equiv.Perm (Fin 4),
      BruhatLe x y ↔ BruhatLe (longestPerm 4 * y) (longestPerm 4 * x) := by
  decide

private lemma sing_imp_bruhat :
    ∀ x y : Equiv.Perm (Fin 4), IsSingS4 x y → BruhatLe x y := by
  decide

private lemma sing_downward_closed :
    ∀ b c a : Equiv.Perm (Fin 4), IsSingS4 b c → BruhatLe a b → IsSingS4 a c := by
  decide

private lemma inv_sum_c0 :
    ∀ x z : Equiv.Perm (Fin 4), BruhatLe x z →
      ∑ y ∈ Finset.univ.filter (fun y => BruhatLe x y ∧ BruhatLe y z),
        ((-1 : ℤ) ^ (coxeterLen y - coxeterLen x)) * klC0 x y * qC0 y z =
          if x = z then 1 else 0 := by
  decide

private lemma inv_sum_c1 :
    ∀ x z : Equiv.Perm (Fin 4), BruhatLe x z →
      ∑ y ∈ Finset.univ.filter (fun y => BruhatLe x y ∧ BruhatLe y z),
        ((-1 : ℤ) ^ (coxeterLen y - coxeterLen x)) *
          (klC0 x y * qC1 y z + klC1 x y * qC0 y z) = 0 := by
  decide

private lemma inv_sum_c2 :
    ∀ x z : Equiv.Perm (Fin 4), BruhatLe x z →
      ∑ y ∈ Finset.univ.filter (fun y => BruhatLe x y ∧ BruhatLe y z),
        ((-1 : ℤ) ^ (coxeterLen y - coxeterLen x)) * klC1 x y * qC1 y z = 0 := by
  decide

private lemma kl_inversion_s4 :
    IsKLInversion klPolyS4 (fun x w => klPolyS4 (longestPerm 4 * w) (longestPerm 4 * x)) := by
  constructor
  · intro x z hxz
    dsimp only
    have hrev : ¬ BruhatLe (longestPerm 4 * z) (longestPerm 4 * x) :=
      mt (bruhat_longest_iff x z).mpr hxz
    have hns : ¬ IsSingS4 (longestPerm 4 * z) (longestPerm 4 * x) :=
      fun hs => hrev (sing_imp_bruhat _ _ hs)
    rw [klPolyS4_eq]
    simp [klC0, klC1, hrev, hns]
  · intro x z hxz
    dsimp only
    have hterm : ∀ y : Equiv.Perm (Fin 4),
        ((-1 : Polynomial ℤ) ^ (coxeterLen y - coxeterLen x)) *
          klPolyS4 x y * klPolyS4 (longestPerm 4 * z) (longestPerm 4 * y) =
        Polynomial.C (((-1 : ℤ) ^ (coxeterLen y - coxeterLen x)) * klC0 x y * qC0 y z) +
        Polynomial.C (((-1 : ℤ) ^ (coxeterLen y - coxeterLen x)) *
          (klC0 x y * qC1 y z + klC1 x y * qC0 y z)) * Polynomial.X +
        Polynomial.C (((-1 : ℤ) ^ (coxeterLen y - coxeterLen x)) * klC1 x y * qC1 y z) *
          Polynomial.X ^ 2 := by
      intro y
      rw [klPolyS4_eq x y, klPolyS4_eq (longestPerm 4 * z) (longestPerm 4 * y)]
      change ((-1 : Polynomial ℤ) ^ (coxeterLen y - coxeterLen x)) *
          (Polynomial.C (klC0 x y) + Polynomial.C (klC1 x y) * Polynomial.X) *
          (Polynomial.C (qC0 y z) + Polynomial.C (qC1 y z) * Polynomial.X) = _
      have hsgn : ((-1 : Polynomial ℤ) ^ (coxeterLen y - coxeterLen x)) =
          Polynomial.C ((-1 : ℤ) ^ (coxeterLen y - coxeterLen x)) := by
        rw [map_pow, map_neg, map_one]
      rw [hsgn]
      simp only [map_mul, map_add]
      ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    simp only [← map_sum]
    have hc0 : (∑ y ∈ @Finset.filter (Equiv.Perm (Fin 4))
        (fun y => BruhatLe x y ∧ BruhatLe y z)
        (fun y => @instDecidableAnd _ _ (Classical.decRel _ x y) (Classical.decRel _ y z))
        Finset.univ,
        ((-1 : ℤ) ^ (coxeterLen y - coxeterLen x)) * klC0 x y * qC0 y z) =
        if x = z then 1 else 0 := by
      convert inv_sum_c0 x z hxz
    have hc1 : (∑ y ∈ @Finset.filter (Equiv.Perm (Fin 4))
        (fun y => BruhatLe x y ∧ BruhatLe y z)
        (fun y => @instDecidableAnd _ _ (Classical.decRel _ x y) (Classical.decRel _ y z))
        Finset.univ,
        ((-1 : ℤ) ^ (coxeterLen y - coxeterLen x)) *
          (klC0 x y * qC1 y z + klC1 x y * qC0 y z)) = 0 := by
      convert inv_sum_c1 x z hxz
    have hc2 : (∑ y ∈ @Finset.filter (Equiv.Perm (Fin 4))
        (fun y => BruhatLe x y ∧ BruhatLe y z)
        (fun y => @instDecidableAnd _ _ (Classical.decRel _ x y) (Classical.decRel _ y z))
        Finset.univ,
        ((-1 : ℤ) ^ (coxeterLen y - coxeterLen x)) * klC1 x y * qC1 y z) = 0 := by
      convert inv_sum_c2 x z hxz
    rw [hc0, hc1, hc2]
    split_ifs <;> simp

private lemma q4_coeff_nonneg (x y : Equiv.Perm (Fin 4)) (i : ℕ) :
    0 ≤ (klPolyS4 (longestPerm 4 * y) (longestPerm 4 * x)).coeff i := by
  rw [klPolyS4_eq]
  change 0 ≤ (Polynomial.C (qC0 x y) + Polynomial.C (qC1 x y) * Polynomial.X).coeff i
  rcases i with _ | _ | k
  · simp only [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_zero, mul_zero, add_zero]
    unfold qC0 klC0
    split_ifs <;> omega
  · simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.coeff_mul_X,
      Polynomial.coeff_C_zero, zero_add]
    unfold qC1 klC1
    split_ifs <;> omega
  · simp only [Polynomial.coeff_add, Polynomial.coeff_mul_X, Polynomial.coeff_C_succ,
      add_zero, le_refl]

private lemma q4_mono (x y z : Equiv.Perm (Fin 4))
    (hxy : BruhatLe x y) (hyz : BruhatLe y z) (i : ℕ) :
    (klPolyS4 (longestPerm 4 * y) (longestPerm 4 * x)).coeff i ≤
    (klPolyS4 (longestPerm 4 * z) (longestPerm 4 * x)).coeff i := by
  rw [klPolyS4_eq, klPolyS4_eq]
  change (Polynomial.C (qC0 x y) + Polynomial.C (qC1 x y) * Polynomial.X).coeff i ≤
         (Polynomial.C (qC0 x z) + Polynomial.C (qC1 x z) * Polynomial.X).coeff i
  have hxz : BruhatLe x z := bruhat_trans hxy hyz
  have hxz_rev : BruhatLe (longestPerm 4 * z) (longestPerm 4 * x) :=
    (bruhat_longest_iff x z).mp hxz
  have hyz_rev : BruhatLe (longestPerm 4 * z) (longestPerm 4 * y) :=
    (bruhat_longest_iff y z).mp hyz
  rcases i with _ | _ | k
  · simp only [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_zero, mul_zero, add_zero]
    unfold qC0 klC0
    have h1 : IsSingS4 (longestPerm 4 * z) (longestPerm 4 * x) ∨
        BruhatLe (longestPerm 4 * z) (longestPerm 4 * x) := Or.inr hxz_rev
    rw [if_pos h1]
    split_ifs <;> omega
  · simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.coeff_mul_X,
      Polynomial.coeff_C_zero, zero_add]
    unfold qC1 klC1
    by_cases hs : IsSingS4 (longestPerm 4 * y) (longestPerm 4 * x)
    · have hs' : IsSingS4 (longestPerm 4 * z) (longestPerm 4 * x) :=
        sing_downward_closed _ _ _ hs hyz_rev
      rw [if_pos hs, if_pos hs']
    · rw [if_neg hs]
      split_ifs <;> omega
  · simp only [Polynomial.coeff_add, Polynomial.coeff_mul_X, Polynomial.coeff_C_succ,
      add_zero, le_refl]

private def sharpY : Equiv.Perm (Fin 4) := simpleRefl ⟨1, by omega⟩

private def sharpZ : Equiv.Perm (Fin 4) :=
  simpleRefl ⟨1, by omega⟩ * simpleRefl ⟨0, by omega⟩ *
  simpleRefl ⟨2, by omega⟩ * simpleRefl ⟨1, by omega⟩

private lemma sharp_q1z :
    klPolyS4 (longestPerm 4 * sharpZ) (longestPerm 4 * 1) = 1 := by
  rw [klPolyS4_eq]
  have h0 : klC0 (longestPerm 4 * sharpZ) (longestPerm 4 * 1) = 1 := by decide
  have h1 : klC1 (longestPerm 4 * sharpZ) (longestPerm 4 * 1) = 0 := by decide
  rw [h0, h1]
  simp

private lemma sharp_qyz :
    klPolyS4 (longestPerm 4 * sharpZ) (longestPerm 4 * sharpY) = Polynomial.X + 1 := by
  rw [klPolyS4_eq]
  have h0 : klC0 (longestPerm 4 * sharpZ) (longestPerm 4 * sharpY) = 1 := by decide
  have h1 : klC1 (longestPerm 4 * sharpZ) (longestPerm 4 * sharpY) = 1 := by decide
  rw [h0, h1]
  simp [add_comm]

theorem part6_s4_inv_kl_monotonicity_sharpness :
    let Q4 : Equiv.Perm (Fin 4) → Equiv.Perm (Fin 4) → Polynomial ℤ :=
      fun x w => klPolyS4 (longestPerm 4 * w) (longestPerm 4 * x);
    IsKLInversion klPolyS4 Q4 ∧
    (∀ x y : Equiv.Perm (Fin 4), ∀ i : ℕ, 0 ≤ (Q4 x y).coeff i) ∧
    (∀ x y z : Equiv.Perm (Fin 4), BruhatLe x y → BruhatLe y z → ∀ i : ℕ,
      (Q4 x y).coeff i ≤ (Q4 x z).coeff i) ∧
    (∃ y z : Equiv.Perm (Fin 4), BruhatLe 1 y ∧ BruhatLe y z ∧
      Q4 1 z = 1 ∧ Q4 y z = Polynomial.X + 1 ∧
      (Q4 1 z).coeff 1 < (Q4 y z).coeff 1) := by
  dsimp only
  refine ⟨kl_inversion_s4, q4_coeff_nonneg, q4_mono, ?_⟩
  refine ⟨sharpY, sharpZ, by decide, by decide, sharp_q1z, sharp_qyz, ?_⟩
  rw [sharp_q1z, sharp_qyz]
  simp [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_one]

end OMA.S_mo_342020.Part6

end Part6Section

section Part7Section

namespace OMA.S_mo_342020.Part7

/-!
## Part 7: Infinite Affine Weyl Group `Ã_1 = D_∞` Complete Theory & Monotonicity
-/

private noncomputable def altSum (d : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range d, (-Polynomial.X) ^ j

private noncomputable def barPoly : ℕ → Polynomial ℤ
  | 0 => 1
  | d + 1 => (1 - Polynomial.X) * altSum (d + 1)

private lemma altSum_succ (d : ℕ) :
    altSum (d + 1) = altSum d + (-Polynomial.X) ^ d := by
  simp [altSum, Finset.sum_range_succ]

private lemma altSum_succ' (d : ℕ) :
    altSum (d + 1) = 1 - Polynomial.X * altSum d := by
  induction d with
  | zero =>
    simp [altSum]
  | succ d ih =>
    calc altSum (d + 2)
        = altSum (d + 1) + (-Polynomial.X) ^ (d + 1) := altSum_succ (d + 1)
      _ = (1 - Polynomial.X * altSum d) + (-Polynomial.X) ^ (d + 1) := by rw [ih]
      _ = 1 - Polynomial.X * (altSum d + (-Polynomial.X) ^ d) := by ring
      _ = 1 - Polynomial.X * altSum (d + 1) := by rw [altSum_succ d]

private lemma barPoly_one : barPoly 1 = 1 - Polynomial.X := by
  simp [barPoly, altSum]

private lemma barPoly_two : barPoly 2 = (1 - Polynomial.X) * barPoly 1 := by
  simp only [barPoly, altSum, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  ring

private lemma barPoly_hecke_step (k : ℕ) :
    Polynomial.X * barPoly (k + 1) + (1 - Polynomial.X) * barPoly (k + 2) = barPoly (k + 3) := by
  rw [barPoly, barPoly, barPoly, altSum_succ (k + 2), altSum_succ (k + 1)]
  ring

private lemma barPoly_telescope_step (k : ℕ) :
    Polynomial.X * barPoly (k + 1) + barPoly (k + 2) = 1 - Polynomial.X := by
  rw [barPoly, barPoly, altSum_succ' (k + 1)]
  ring

private noncomputable def affB (y x : Option (ℕ × Bool)) : Polynomial ℤ :=
  if x = y ∨ affA1Len x < affA1Len y then
    barPoly (affA1Len y - affA1Len x)
  else 0

private noncomputable def affP (x y : Option (ℕ × Bool)) : Polynomial ℤ :=
  if x = y ∨ affA1Len x < affA1Len y then 1 else 0

private lemma affA1_leftMul_lt_iff (s : Bool) (y : Option (ℕ × Bool)) :
    affA1Len (affA1LeftMul s y) < affA1Len y ↔ ∃ k : ℕ, y = some (k, s) := by
  cases y with
  | none =>
    simp [affA1LeftMul, affA1Len]
  | some p =>
    rcases p with ⟨k, b⟩
    cases k with
    | zero =>
      by_cases hbs : b = s
      · subst hbs
        simp [affA1LeftMul, affA1Len]
      · simp [affA1LeftMul, affA1Len, hbs]
    | succ k =>
      by_cases hbs : b = s
      · subst hbs
        simp [affA1LeftMul, affA1Len]
      · simp [affA1LeftMul, affA1Len, hbs]

private lemma affA1_leftMul_eq_of_not_lt (s : Bool) (x : Option (ℕ × Bool))
    (h : ¬ affA1Len (affA1LeftMul s x) < affA1Len x) :
    affA1LeftMul s x = some (affA1Len x, s) := by
  cases x with
  | none =>
    rfl
  | some p =>
    rcases p with ⟨k, b⟩
    have hne : b ≠ s := by
      intro hbs
      exact h ((affA1_leftMul_lt_iff s (some (k, b))).mpr ⟨k, by rw [hbs]⟩)
    cases k with
    | zero =>
      simp [affA1LeftMul, affA1Len, hne]
    | succ k =>
      simp [affA1LeftMul, affA1Len, hne]

private lemma affA1_leftMul_len_of_lt (s : Bool) (x : Option (ℕ × Bool))
    (h : affA1Len (affA1LeftMul s x) < affA1Len x) :
    affA1Len (affA1LeftMul s x) + 1 = affA1Len x := by
  rcases (affA1_leftMul_lt_iff s x).mp h with ⟨k, rfl⟩
  cases k with
  | zero => simp [affA1LeftMul, affA1Len]
  | succ k => simp [affA1LeftMul, affA1Len]

private lemma affA1_leftMul_ne_of_lt_not_lt (s : Bool) (y x : Option (ℕ × Bool))
    (hy : affA1Len (affA1LeftMul s y) < affA1Len y)
    (hx : ¬ affA1Len (affA1LeftMul s x) < affA1Len x) :
    affA1LeftMul s x ≠ affA1LeftMul s y := by
  rw [affA1_leftMul_eq_of_not_lt s x hx]
  rcases (affA1_leftMul_lt_iff s y).mp hy with ⟨k, rfl⟩
  cases k with
  | zero =>
    simp [affA1LeftMul]
  | succ k =>
    simp [affA1LeftMul]

private lemma affA1_leftMul_inj_on_lt (s : Bool) (x y : Option (ℕ × Bool))
    (hx : affA1Len (affA1LeftMul s x) < affA1Len x)
    (hy : affA1Len (affA1LeftMul s y) < affA1Len y)
    (heq : affA1Len x = affA1Len y) :
    x = y := by
  rcases (affA1_leftMul_lt_iff s x).mp hx with ⟨kx, rfl⟩
  rcases (affA1_leftMul_lt_iff s y).mp hy with ⟨ky, rfl⟩
  simp only [affA1Len, Nat.add_right_cancel_iff] at heq
  rw [heq]

private lemma affA1_eq_leftMul_of_len_eq_not_lt (s : Bool) (y x : Option (ℕ × Bool))
    (hy : affA1Len (affA1LeftMul s y) < affA1Len y)
    (hx : ¬ affA1Len (affA1LeftMul s x) < affA1Len x)
    (hlen : affA1Len x = affA1Len (affA1LeftMul s y)) :
    x = affA1LeftMul s y := by
  rcases (affA1_leftMul_lt_iff s y).mp hy with ⟨k, rfl⟩
  cases k with
  | zero =>
    simp only [affA1LeftMul, ↓reduceIte, affA1Len] at hlen ⊢
    cases x with
    | none => rfl
    | some p => simp at hlen
  | succ k =>
    simp only [affA1LeftMul, ↓reduceIte, affA1Len] at hlen ⊢
    cases x with
    | none => simp at hlen
    | some p =>
      rcases p with ⟨kx, bx⟩
      simp only [Nat.add_right_cancel_iff] at hlen
      subst hlen
      have hne : bx ≠ s := by
        intro hbs
        exact hx ((affA1_leftMul_lt_iff s (some (kx, bx))).mpr ⟨kx, by rw [hbs]⟩)
      cases bx <;> cases s <;> simp at hne ⊢

private lemma affB_isBarBasis : IsAffA1BarBasis affB := by
  refine ⟨?_, ?_⟩
  · intro x
    simp [affB, affA1Len, barPoly]
  · intro y s hy x
    have hly : affA1Len (affA1LeftMul s y) + 1 = affA1Len y := affA1_leftMul_len_of_lt s y hy
    unfold affA1HeckeTilde
    by_cases hx : affA1Len (affA1LeftMul s x) < affA1Len x
    · simp only [hx, ↓reduceIte]
      have hlx : affA1Len (affA1LeftMul s x) + 1 = affA1Len x := affA1_leftMul_len_of_lt s x hx
      by_cases hxy : x = y
      · subst hxy
        simp [affB, barPoly]
      · have hne_len : affA1Len x ≠ affA1Len y := fun h =>
          hxy (affA1_leftMul_inj_on_lt s x y hx hy h)
        by_cases hlt : affA1Len x < affA1Len y
        · have hlt' : affA1Len (affA1LeftMul s x) < affA1Len (affA1LeftMul s y) := by omega
          have hdiff : affA1Len y - affA1Len x = affA1Len (affA1LeftMul s y) - affA1Len (affA1LeftMul s x) := by
            omega
          simp [affB, hlt, hlt', hdiff]
        · have hgt : affA1Len y < affA1Len x := by omega
          have hgt' : affA1Len (affA1LeftMul s y) < affA1Len (affA1LeftMul s x) := by omega
          have hne' : affA1LeftMul s x ≠ affA1LeftMul s y := fun h => by
            have := congrArg affA1Len h
            omega
          have hnot1 : ¬ (x = y ∨ affA1Len x < affA1Len y) := by
            rintro (h | h)
            · exact hxy h
            · omega
          have hnot2 : ¬ (affA1LeftMul s x = affA1LeftMul s y ∨
              affA1Len (affA1LeftMul s x) < affA1Len (affA1LeftMul s y)) := by
            rintro (h | h)
            · exact hne' h
            · omega
          simp [affB, hnot1, hnot2]
    · simp only [hx, ↓reduceIte]
      have hlx : affA1Len (affA1LeftMul s x) = affA1Len x + 1 := by
        rw [affA1_leftMul_eq_of_not_lt s x hx]
        simp [affA1Len]
      have hne_sx_sy : affA1LeftMul s x ≠ affA1LeftMul s y :=
        affA1_leftMul_ne_of_lt_not_lt s y x hy hx
      by_cases hge : affA1Len y ≤ affA1Len x
      · have hne_xy : x ≠ y := by
          intro hxy
          subst hxy
          exact hx hy
        have hnot1 : ¬ (x = y ∨ affA1Len x < affA1Len y) := by
          rintro (h | h)
          · exact hne_xy h
          · omega
        have hnot2 : ¬ (affA1LeftMul s x = affA1LeftMul s y ∨
            affA1Len (affA1LeftMul s x) < affA1Len (affA1LeftMul s y)) := by
          rintro (h | h)
          · exact hne_sx_sy h
          · omega
        have hnot3 : ¬ (x = affA1LeftMul s y ∨ affA1Len x < affA1Len (affA1LeftMul s y)) := by
          rintro (h | h)
          · have := congrArg affA1Len h
            omega
          · omega
        simp [affB, hnot1, hnot2, hnot3]
      · have hlt : affA1Len x < affA1Len y := by omega
        by_cases heq1 : affA1Len x = affA1Len (affA1LeftMul s y)
        · have hx_eq : x = affA1LeftMul s y :=
            affA1_eq_leftMul_of_len_eq_not_lt s y x hy hx heq1
          have hnot2 : ¬ (affA1LeftMul s x = affA1LeftMul s y ∨
              affA1Len (affA1LeftMul s x) < affA1Len (affA1LeftMul s y)) := by
            rintro (h | h)
            · exact hne_sx_sy h
            · omega
          have hdiff : affA1Len y - affA1Len x = 1 := by omega
          simp only [affB, hlt, or_true, ↓reduceIte, hnot2, hdiff, barPoly_one]
          rw [hx_eq]
          simp [barPoly]
        · have hlt2 : affA1Len x < affA1Len (affA1LeftMul s y) := by omega
          by_cases heq2 : affA1Len x + 1 = affA1Len (affA1LeftMul s y)
          · have hnot2 : ¬ (affA1LeftMul s x = affA1LeftMul s y ∨
                affA1Len (affA1LeftMul s x) < affA1Len (affA1LeftMul s y)) := by
              rintro (h | h)
              · exact hne_sx_sy h
              · omega
            have hd1 : affA1Len y - affA1Len x = 2 := by omega
            have hd2 : affA1Len (affA1LeftMul s y) - affA1Len x = 1 := by omega
            simp [affB, hlt, hlt2, hnot2, hd1, hd2, barPoly_two]
          · have hlt3 : affA1Len (affA1LeftMul s x) < affA1Len (affA1LeftMul s y) := by omega
            set k := affA1Len (affA1LeftMul s y) - affA1Len (affA1LeftMul s x) - 1
            have hd1 : affA1Len y - affA1Len x = k + 3 := by omega
            have hd2 : affA1Len (affA1LeftMul s y) - affA1Len x = k + 2 := by omega
            have hd3 : affA1Len (affA1LeftMul s y) - affA1Len (affA1LeftMul s x) = k + 1 := by omega
            simp only [affB, hlt, hlt2, hlt3, or_true, ↓reduceIte, hd1, hd2, hd3]
            exact (barPoly_hecke_step k).symm

private lemma polyRev_one (d : ℕ) : polyRev d 1 = Polynomial.X ^ d := by
  unfold polyRev
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    simp [Polynomial.coeff_one, hk]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ d)) h

private lemma affA1Interval_sum_of_len (x y : Option (ℕ × Bool))
    (hlt : affA1Len x < affA1Len y)
    (f : Option (ℕ × Bool) → Polynomial ℤ) (g : ℕ → Polynomial ℤ)
    (hfg : ∀ z ∈ affA1Interval x y, f z = g (affA1Len z)) :
    ∑ z ∈ affA1Interval x y, f z =
      g (affA1Len x) + g (affA1Len y) +
        ∑ m ∈ Finset.Ioo (affA1Len x) (affA1Len y), 2 * g m := by
  have hne : x ≠ y := fun h => by subst h; exact Nat.lt_irrefl _ hlt
  have heq_int : affA1Interval x y =
      insert x (insert y
        ((Finset.Ioo (affA1Len x) (affA1Len y)).biUnion fun m =>
          {some (m - 1, false), some (m - 1, true)})) := by
    simp [affA1Interval, hne, hlt]
  have hsum_fg : ∑ z ∈ affA1Interval x y, f z = ∑ z ∈ affA1Interval x y, g (affA1Len z) :=
    Finset.sum_congr rfl hfg
  rw [hsum_fg, heq_int]
  set mid := (Finset.Ioo (affA1Len x) (affA1Len y)).biUnion fun m =>
    ({some (m - 1, false), some (m - 1, true)} : Finset (Option (ℕ × Bool)))
  have hx_not_mid : x ∉ mid := by
    simp only [mid, Finset.mem_biUnion, Finset.mem_Ioo, Finset.mem_insert, Finset.mem_singleton]
    rintro ⟨m, ⟨hxm, _⟩, rfl | rfl⟩ <;> simp [affA1Len] at hxm <;> omega
  have hy_not_mid : y ∉ mid := by
    simp only [mid, Finset.mem_biUnion, Finset.mem_Ioo, Finset.mem_insert, Finset.mem_singleton]
    rintro ⟨m, ⟨hxm, hmy⟩, rfl | rfl⟩ <;> simp [affA1Len] at hxm hmy <;> omega
  have hx_not_ins : x ∉ insert y mid := by
    simp [Finset.mem_insert, hne, hx_not_mid]
  rw [Finset.sum_insert hx_not_ins, Finset.sum_insert hy_not_mid]
  have hmid : ∑ z ∈ mid, g (affA1Len z) =
      ∑ m ∈ Finset.Ioo (affA1Len x) (affA1Len y), 2 * g m := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl ?_
      intro m hm
      rw [Finset.mem_Ioo] at hm
      have hne_ft : (some (m - 1, false) : Option (ℕ × Bool)) ≠ some (m - 1, true) := by
        simp
      rw [Finset.sum_insert (by simp [hne_ft]), Finset.sum_singleton]
      have hlm : m - 1 + 1 = m := by omega
      simp [affA1Len, hlm]
      ring
    · intro m₁ hm₁ m₂ hm₂ hne_m
      rw [Finset.mem_coe, Finset.mem_Ioo] at hm₁ hm₂
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz₁ hz₂
      rcases hz₁ with rfl | rfl <;> rcases hz₂ with h | h
      all_goals
        injection h with h'
        injection h' with hm _
        omega
  rw [hmid]
  ring

private lemma finset_Ioo_succ (a d : ℕ) :
    Finset.Ioo a (a + d + 2) = insert (a + d + 1) (Finset.Ioo a (a + d + 1)) := by
  ext m
  simp only [Finset.mem_Ioo, Finset.mem_insert]
  omega

private lemma sum_bar_aux (a d : ℕ) :
    Polynomial.X ^ (d + 1) + barPoly (d + 1) +
      ∑ m ∈ Finset.Ioo a (a + d + 1),
        2 * (Polynomial.X ^ (a + d + 1 - m) * barPoly (m - a)) = 1 := by
  induction d with
  | zero =>
    have hempty : Finset.Ioo a (a + 0 + 1) = ∅ := by
      ext m
      simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]
      omega
    rw [hempty, Finset.sum_empty, barPoly_one]
    ring
  | succ d ih =>
    have hmem : a + d + 1 ∉ Finset.Ioo a (a + d + 1) := by
      simp [Finset.mem_Ioo]
    have hsplit : Finset.Ioo a (a + (d + 1) + 1) =
        insert (a + d + 1) (Finset.Ioo a (a + d + 1)) := by
      simpa [Nat.add_assoc] using finset_Ioo_succ a d
    rw [hsplit, Finset.sum_insert hmem]
    have hpull :
        ∑ m ∈ Finset.Ioo a (a + d + 1),
          2 * (Polynomial.X ^ (a + (d + 1) + 1 - m) * barPoly (m - a)) =
        Polynomial.X *
          ∑ m ∈ Finset.Ioo a (a + d + 1),
            2 * (Polynomial.X ^ (a + d + 1 - m) * barPoly (m - a)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro m hm
      rw [Finset.mem_Ioo] at hm
      have hexp : a + (d + 1) + 1 - m = (a + d + 1 - m) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    rw [hpull]
    have hsub1 : a + (d + 1) + 1 - (a + d + 1) = 1 := by omega
    have hsub2 : a + d + 1 - a = d + 1 := by omega
    rw [hsub1, hsub2]
    have hsum_eq :
        ∑ m ∈ Finset.Ioo a (a + d + 1),
          2 * (Polynomial.X ^ (a + d + 1 - m) * barPoly (m - a)) =
        1 - Polynomial.X ^ (d + 1) - barPoly (d + 1) := by
      rw [← ih]
      ring
    rw [hsum_eq]
    have htel : barPoly (d + 2) = 1 - Polynomial.X - Polynomial.X * barPoly (d + 1) := by
      rw [← barPoly_telescope_step d]
      ring
    rw [htel]
    ring

private lemma affP_isKLPoly : IsAffA1KLPoly affB affP := by
  intro y
  refine ⟨by simp [affP], ?_, ?_, ?_⟩
  · intro x hnot
    simp only [affA1BruhatLe] at hnot
    simp [affP, hnot]
  · intro x hlt d hd
    have hd_pos : d ≠ 0 := by omega
    simp [affP, hlt, Polynomial.coeff_one, hd_pos]
  · intro x hxy
    rcases hxy with rfl | hlt
    · simp [affA1Interval, affP, affB, polyRev_one, barPoly]
    · have hne : x ≠ y := fun h => by subst h; exact Nat.lt_irrefl _ hlt
      have hPxy : affP x y = 1 := by simp [affP, hlt]
      rw [hPxy]
      have hfg : ∀ z ∈ affA1Interval x y,
          polyRev (affA1Len y - affA1Len z) (affP z y) * affB z x =
            Polynomial.X ^ (affA1Len y - affA1Len z) * barPoly (affA1Len z - affA1Len x) := by
        intro z hz
        simp only [affA1Interval, hne, ↓reduceIte, hlt, Finset.mem_insert,
          Finset.mem_biUnion, Finset.mem_Ioo, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | ⟨m, ⟨hxm, hmy⟩, rfl | rfl⟩
        · simp [affP, affB, hlt, polyRev_one, barPoly]
        · simp [affP, affB, hlt, polyRev_one]
        · have hlm : affA1Len (some (m - 1, false)) = m := by simp [affA1Len]; omega
          simp [affP, affB, hlm, hxm, hmy, polyRev_one]
        · have hlm : affA1Len (some (m - 1, true)) = m := by simp [affA1Len]; omega
          simp [affP, affB, hlm, hxm, hmy, polyRev_one]
      rw [affA1Interval_sum_of_len x y hlt _
        (fun m => Polynomial.X ^ (affA1Len y - m) * barPoly (m - affA1Len x)) hfg]
      set a := affA1Len x
      set d := affA1Len y - affA1Len x - 1
      have hly : affA1Len y = a + d + 1 := by omega
      rw [hly]
      have h1 : a + d + 1 - a = d + 1 := by omega
      have h2 : a + d + 1 - (a + d + 1) = 0 := by omega
      have h3 : a - a = 0 := by omega
      rw [h1, h2, h3]
      simp only [barPoly, pow_zero, mul_one, one_mul]
      exact sum_bar_aux a d

private lemma sum_inv_aux (a d : ℕ) :
    (1 : Polynomial ℤ) + (-1 : Polynomial ℤ) ^ (d + 1) +
      ∑ m ∈ Finset.Ioo a (a + d + 1), 2 * (-1 : Polynomial ℤ) ^ (m - a) = 0 := by
  induction d with
  | zero =>
    have hempty : Finset.Ioo a (a + 0 + 1) = ∅ := by
      ext m
      simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]
      omega
    rw [hempty, Finset.sum_empty]
    ring
  | succ d ih =>
    have hmem : a + d + 1 ∉ Finset.Ioo a (a + d + 1) := by
      simp [Finset.mem_Ioo]
    have hsplit : Finset.Ioo a (a + (d + 1) + 1) =
        insert (a + d + 1) (Finset.Ioo a (a + d + 1)) := by
      simpa [Nat.add_assoc] using finset_Ioo_succ a d
    rw [hsplit, Finset.sum_insert hmem]
    have hsub : a + d + 1 - a = d + 1 := by omega
    rw [hsub]
    have hsum_eq :
        ∑ m ∈ Finset.Ioo a (a + d + 1), 2 * (-1 : Polynomial ℤ) ^ (m - a) =
        -((1 : Polynomial ℤ) + (-1 : Polynomial ℤ) ^ (d + 1)) :=
      eq_neg_of_add_eq_zero_right ih
    rw [hsum_eq]
    ring

private lemma affP_isKLInversion : IsAffA1KLInversion affP affP := by
  refine ⟨?_, ?_⟩
  · intro x z hnot
    simp only [affA1BruhatLe] at hnot
    simp [affP, hnot]
  · intro x z hxz
    rcases hxz with rfl | hlt
    · simp [affA1Interval, affP]
    · have hne : x ≠ z := fun h => by subst h; exact Nat.lt_irrefl _ hlt
      simp only [hne, ↓reduceIte]
      have hfg : ∀ y ∈ affA1Interval x z,
          ((-1 : Polynomial ℤ) ^ (affA1Len y - affA1Len x)) * affP x y * affP y z =
            (-1 : Polynomial ℤ) ^ (affA1Len y - affA1Len x) := by
        intro y hy
        simp only [affA1Interval, hne, ↓reduceIte, hlt, Finset.mem_insert,
          Finset.mem_biUnion, Finset.mem_Ioo, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | ⟨m, ⟨hxm, hmz⟩, rfl | rfl⟩
        · simp [affP, hlt]
        · simp [affP, hlt]
        · have hlm : affA1Len (some (m - 1, false)) = m := by simp [affA1Len]; omega
          simp [affP, hlm, hxm, hmz]
        · have hlm : affA1Len (some (m - 1, true)) = m := by simp [affA1Len]; omega
          simp [affP, hlm, hxm, hmz]
      rw [affA1Interval_sum_of_len x z hlt _
        (fun m => (-1 : Polynomial ℤ) ^ (m - affA1Len x)) hfg]
      set a := affA1Len x
      set d := affA1Len z - affA1Len x - 1
      have hlz : affA1Len z = a + d + 1 := by omega
      rw [hlz]
      have h1 : a - a = 0 := by omega
      have h2 : a + d + 1 - a = d + 1 := by omega
      rw [h1, h2, pow_zero]
      exact sum_inv_aux a d

private lemma affA1BruhatLe_trans {x y z : Option (ℕ × Bool)}
    (hxy : affA1BruhatLe x y) (hyz : affA1BruhatLe y z) :
    affA1BruhatLe x z := by
  rcases hxy with rfl | h1
  · exact hyz
  · rcases hyz with rfl | h2
    · exact Or.inr h1
    · exact Or.inr (Nat.lt_trans h1 h2)

theorem part7_affine_a1_infinite_monotonicity :
    Infinite (Option (ℕ × Bool)) ∧
    (∃ B P Q : Option (ℕ × Bool) → Option (ℕ × Bool) → Polynomial ℤ,
      IsAffA1BarBasis B ∧ IsAffA1KLPoly B P ∧ IsAffA1KLInversion P Q ∧
      (∀ x y z, affA1BruhatLe x y → affA1BruhatLe y z → ∀ i : ℕ,
        0 ≤ (Q x z).coeff i ∧
        (Q x y).coeff i ≤ (Q x z).coeff i ∧
        (P y z).coeff i ≤ (P x z).coeff i)) := by
  refine ⟨Infinite.of_injective (fun n : ℕ => some (n, false)) (fun _ _ h => by
    injection h with h'
    injection h'), affB, affP, affP, affB_isBarBasis, affP_isKLPoly, affP_isKLInversion, ?_⟩
  intro x y z hxy hyz i
  have hxz : affA1BruhatLe x z := affA1BruhatLe_trans hxy hyz
  have hPxz : affP x z = 1 := if_pos hxz
  have hPxy : affP x y = 1 := if_pos hxy
  have hPyz : affP y z = 1 := if_pos hyz
  rw [hPxz, hPxy, hPyz]
  refine ⟨?_, le_refl _, le_refl _⟩
  cases i with
  | zero => simp [Polynomial.coeff_one]
  | succ i => simp [Polynomial.coeff_one]

end OMA.S_mo_342020.Part7

end Part7Section

theorem OMA.solution : type_of% @OMA.S_mo_342020.main := by
  exact ⟨OMA.S_mo_342020.Part1.part1_longest_bruhat_foundations,
         OMA.S_mo_342020.Part2.part2_kl_inversion_and_duality,
         OMA.S_mo_342020.Part3.part3_bar_basis_kl_uniqueness_support,
         OMA.S_mo_342020.Part4.part4_s3_complete_theory,
         OMA.S_mo_342020.Part5.part5_s4_kl_poly_monotonicity,
         OMA.S_mo_342020.Part6.part6_s4_inv_kl_monotonicity_sharpness,
         OMA.S_mo_342020.Part7.part7_affine_a1_infinite_monotonicity⟩
