import OMAReductions.R_arxiv_2504_08938_R1

-- Adapted from the Apache-2.0 open batch PR #187476 by claudevsmith-coder.

open scoped BigOperators

/-! ### Part 1: Transparent Model Matching `OMA.FPPParityModel` Definitionally -/

private abbrev Box (d n : ℕ) :=
  {x : Fin d → ℤ // ∀ i, (x i).natAbs ≤ 2 * n}

private abbrev Edge (d n : ℕ) := Sym2 (Box d n)

private def adjacent {d n : ℕ} (x y : Box d n) : Prop :=
  (∑ i : Fin d, (x.val i - y.val i).natAbs) = 1

private def isGridEdge {d n : ℕ} (e : Edge d n) : Prop :=
  ∃ x y : Box d n, adjacent x y ∧ e = s(x, y)

private noncomputable def passageTime {d n : ℕ} (a b : ℝ)
    (ω : Edge d n → Bool) (x y : Box d n) : ℝ :=
  sInf {t : ℝ | ∃ p : List (Box d n), p.head? = some x ∧ p.getLast? = some y ∧
    p.Nodup ∧ p.IsChain adjacent ∧
    t = ((p.zip p.tail).map fun uv => if ω (s(uv.1, uv.2)) then b else a).sum}

private noncomputable def mixedDifference {d n : ℕ} (a b : ℝ)
    (x y : Box d n) (S : Finset (Edge d n)) (ω : Edge d n → Bool) : ℝ := by
  classical
  exact ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) *
    passageTime a b (fun e => if e ∈ S then decide (e ∈ T) else ω e) x y

private def normalizedValues (d k : ℕ) (a b : ℝ) : Set ℝ :=
  {r | ∃ (n : ℕ) (x y : Box d n) (S : Finset (Edge d n)) (ω : Edge d n → Bool),
    0 < n ∧ x ≠ y ∧ S.card = k ∧ (∀ e ∈ S, isGridEdge e) ∧
      r = mixedDifference a b x y S ω / (b - a)}

private lemma model_bridge :
    (∀ d : ℕ, 3 ≤ d → ∀ k : ℕ, 2 ≤ k → ∀ a b : ℝ, 0 < a → a < b →
      let c : ℝ := ((k - 2).choose ((k - 1) / 2) : ℝ)
      c ∈ normalizedValues d k a b ∧ -c ∈ normalizedValues d k a b) →
    OMA.R_arxiv_2504_08938_R1.H2 := fun h => h

/-! ### Part 2: Alternating Sum & Pascal Induction for `min (|A| + d) |B|` -/

private lemma sum_powerset_insert {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    {A : Finset α} {e : α} (he : e ∉ A) (f : Finset α → β) :
    ∑ X ∈ (insert e A).powerset, f X =
      ∑ X ∈ A.powerset, f X + ∑ X ∈ A.powerset, f (insert e X) := by
  rw [Finset.powerset_insert, Finset.sum_union]
  · congr 1
    exact Finset.sum_image fun X hX Y hY hXY => by
      have hx : e ∉ X := fun h => he (Finset.mem_powerset.mp hX h)
      have hy : e ∉ Y := fun h => he (Finset.mem_powerset.mp hY h)
      simpa [Finset.erase_insert hx, Finset.erase_insert hy] using congrArg (Finset.erase · e) hXY
  · rw [Finset.disjoint_left]
    intro X hX hX'
    rw [Finset.mem_image] at hX'
    rcases hX' with ⟨Y, _, rfl⟩
    exact he (Finset.mem_powerset.mp hX (Finset.mem_insert_self e Y))

private lemma sum_powerset_neg_one {α : Type*} [DecidableEq α] (S : Finset α) (hS : S.Nonempty) :
    ∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) = 0 := by
  obtain ⟨e, he⟩ := hS
  have h1 : insert e (S.erase e) = S := Finset.insert_erase he
  have h2 : e ∉ S.erase e := Finset.notMem_erase e S
  rw [← h1, sum_powerset_insert h2, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro X hX
  have hx : e ∉ X := fun h => h2 (Finset.mem_powerset.mp hX h)
  have hle : X.card ≤ (S.erase e).card := Finset.card_le_card (Finset.mem_powerset.mp hX)
  rw [Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem hx]
  have hsub : (S.erase e).card + 1 - X.card = ((S.erase e).card - X.card) + 1 := by omega
  rw [hsub, Nat.add_sub_add_right, pow_succ]
  ring

private lemma sum_powerset_neg_one_real {α : Type*} [DecidableEq α] (S : Finset α)
    (hS : S.Nonempty) :
    ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) = 0 := by
  have h := congrArg (Int.cast (R := ℝ)) (sum_powerset_neg_one S hS)
  simpa using h

private lemma sum_powerset_union {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    (A : Finset α) {B : Finset α} :
    Disjoint A B → ∀ f : Finset α → β,
      ∑ T ∈ (A ∪ B).powerset, f T =
        ∑ X ∈ A.powerset, ∑ Y ∈ B.powerset, f (X ∪ Y) := by
  induction A using Finset.induction_on with
  | empty => intro _ f; simp
  | insert e A he ih =>
    intro hdisj f
    have heB : e ∉ B := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self e A)
    have hdisj' : Disjoint A B :=
      Finset.disjoint_left.mpr fun x hx => Finset.disjoint_left.mp hdisj (Finset.mem_insert_of_mem hx)
    have heAB : e ∉ A ∪ B := by simp [he, heB]
    rw [Finset.insert_union, sum_powerset_insert heAB, sum_powerset_insert he,
      ih hdisj' f, ih hdisj' (fun T => f (insert e T))]
    congr 1
    apply Finset.sum_congr rfl
    intro X _
    apply Finset.sum_congr rfl
    intro Y _
    rw [Finset.insert_union]

private def G {α : Type*} [DecidableEq α] (A B : Finset α) (d : ℤ) : ℤ :=
  ∑ X ∈ A.powerset, ∑ Y ∈ B.powerset,
    (-1 : ℤ) ^ (A.card - X.card + (B.card - Y.card)) * min ((X.card : ℤ) + d) (Y.card : ℤ)

private def Gval (m1 m2 : ℕ) (d : ℤ) : ℤ :=
  if 1 - (m1 : ℤ) ≤ d ∧ d ≤ (m2 : ℤ) - 1 then
    (-1 : ℤ) ^ ((m1 + d - 1).toNat + m2 + 1) * ((m1 + m2 - 2).choose (m1 + d - 1).toNat : ℤ)
  else 0

private lemma G_insert_left {α : Type*} [DecidableEq α] {A B : Finset α} {e : α}
    (he : e ∉ A) (d : ℤ) :
    G (insert e A) B d = G A B (d + 1) - G A B d := by
  unfold G
  rw [sum_powerset_insert he]
  have h1 : (∑ X ∈ A.powerset, ∑ Y ∈ B.powerset,
      (-1 : ℤ) ^ ((insert e A).card - X.card + (B.card - Y.card)) *
        min ((X.card : ℤ) + d) (Y.card : ℤ)) =
      -(∑ X ∈ A.powerset, ∑ Y ∈ B.powerset,
        (-1 : ℤ) ^ (A.card - X.card + (B.card - Y.card)) *
          min ((X.card : ℤ) + d) (Y.card : ℤ)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro X hX
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro Y _
    have hle : X.card ≤ A.card := Finset.card_le_card (Finset.mem_powerset.mp hX)
    rw [Finset.card_insert_of_notMem he]
    have hsub : A.card + 1 - X.card + (B.card - Y.card) =
        (A.card - X.card + (B.card - Y.card)) + 1 := by omega
    rw [hsub, pow_succ]
    ring
  have h2 : (∑ X ∈ A.powerset, ∑ Y ∈ B.powerset,
      (-1 : ℤ) ^ ((insert e A).card - (insert e X).card + (B.card - Y.card)) *
        min (((insert e X).card : ℤ) + d) (Y.card : ℤ)) =
      ∑ X ∈ A.powerset, ∑ Y ∈ B.powerset,
        (-1 : ℤ) ^ (A.card - X.card + (B.card - Y.card)) *
          min ((X.card : ℤ) + (d + 1)) (Y.card : ℤ) := by
    apply Finset.sum_congr rfl
    intro X hX
    have hx : e ∉ X := fun h => he (Finset.mem_powerset.mp hX h)
    apply Finset.sum_congr rfl
    intro Y _
    rw [Finset.card_insert_of_notMem he, Finset.card_insert_of_notMem hx, Nat.add_sub_add_right]
    push_cast
    rw [add_assoc, add_comm (1 : ℤ) d]
  rw [h1, h2]
  ring

private lemma G_insert_right {α : Type*} [DecidableEq α] {A B : Finset α} {e : α}
    (he : e ∉ B) (hne : 1 ≤ A.card + B.card) (d : ℤ) :
    G A (insert e B) d = G A B (d - 1) - G A B d := by
  unfold G
  have hsplit : ∀ X ∈ A.powerset,
      (∑ Y ∈ (insert e B).powerset,
        (-1 : ℤ) ^ (A.card - X.card + ((insert e B).card - Y.card)) *
          min ((X.card : ℤ) + d) (Y.card : ℤ)) =
      (∑ Y ∈ B.powerset,
        (-1 : ℤ) ^ (A.card - X.card + (B.card - Y.card)) *
          min ((X.card : ℤ) + (d - 1)) (Y.card : ℤ)) -
      (∑ Y ∈ B.powerset,
        (-1 : ℤ) ^ (A.card - X.card + (B.card - Y.card)) *
          min ((X.card : ℤ) + d) (Y.card : ℤ)) +
      (∑ Y ∈ B.powerset,
        (-1 : ℤ) ^ (A.card - X.card + (B.card - Y.card))) := by
    intro X _
    rw [sum_powerset_insert he]
    have ha : (∑ Y ∈ B.powerset,
        (-1 : ℤ) ^ (A.card - X.card + ((insert e B).card - Y.card)) *
          min ((X.card : ℤ) + d) (Y.card : ℤ)) =
        -(∑ Y ∈ B.powerset,
          (-1 : ℤ) ^ (A.card - X.card + (B.card - Y.card)) *
            min ((X.card : ℤ) + d) (Y.card : ℤ)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro Y hY
      have hle : Y.card ≤ B.card := Finset.card_le_card (Finset.mem_powerset.mp hY)
      rw [Finset.card_insert_of_notMem he]
      have hsub : A.card - X.card + (B.card + 1 - Y.card) =
          (A.card - X.card + (B.card - Y.card)) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    have hb : (∑ Y ∈ B.powerset,
        (-1 : ℤ) ^ (A.card - X.card + ((insert e B).card - (insert e Y).card)) *
          min ((X.card : ℤ) + d) ((insert e Y).card : ℤ)) =
        (∑ Y ∈ B.powerset,
          (-1 : ℤ) ^ (A.card - X.card + (B.card - Y.card)) *
            min ((X.card : ℤ) + (d - 1)) (Y.card : ℤ)) +
        (∑ Y ∈ B.powerset,
          (-1 : ℤ) ^ (A.card - X.card + (B.card - Y.card))) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro Y hY
      have hy : e ∉ Y := fun h => he (Finset.mem_powerset.mp hY h)
      rw [Finset.card_insert_of_notMem he, Finset.card_insert_of_notMem hy, Nat.add_sub_add_right]
      push_cast
      have hmin : min ((X.card : ℤ) + d) ((Y.card : ℤ) + 1) =
          min ((X.card : ℤ) + (d - 1)) (Y.card : ℤ) + 1 := by omega
      rw [hmin]
      ring
    rw [ha, hb]
    ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hzero : (∑ X ∈ A.powerset, ∑ Y ∈ B.powerset,
      (-1 : ℤ) ^ (A.card - X.card + (B.card - Y.card))) = 0 := by
    have hfac : ∀ X ∈ A.powerset,
        (∑ Y ∈ B.powerset, (-1 : ℤ) ^ (A.card - X.card + (B.card - Y.card))) =
        (-1 : ℤ) ^ (A.card - X.card) * (∑ Y ∈ B.powerset, (-1 : ℤ) ^ (B.card - Y.card)) := by
      intro X _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro Y _
      rw [pow_add]
    rw [Finset.sum_congr rfl hfac, ← Finset.sum_mul]
    by_cases hA : A.Nonempty
    · rw [sum_powerset_neg_one A hA, zero_mul]
    · have hB : B.Nonempty := Finset.card_pos.mp (by
        have : A.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hA)
        omega)
      rw [sum_powerset_neg_one B hB, mul_zero]
  rw [hzero, add_zero]

private lemma Gval_step_left (m1 m2 : ℕ) (h : 2 ≤ m1 + m2) (d : ℤ) :
    Gval m1 m2 (d + 1) - Gval m1 m2 d = Gval (m1 + 1) m2 d := by
  unfold Gval
  split_ifs with h1 h2 h3 h4 h5 h6
  · have hr : ((m1 : ℤ) + (d + 1) - 1).toNat = ((m1 : ℤ) + d - 1).toNat + 1 := by omega
    have hr' : (((m1 + 1 : ℕ) : ℤ) + d - 1).toNat = ((m1 : ℤ) + d - 1).toNat + 1 := by omega
    have hm : (m1 + 1) + m2 - 2 = (m1 + m2 - 2) + 1 := by omega
    rw [hr, hr', hm, Nat.choose_succ_succ]
    push_cast
    have hp : ((m1 : ℤ) + d - 1).toNat + 1 + m2 + 1 =
        (((m1 : ℤ) + d - 1).toNat + m2 + 1) + 1 := by omega
    rw [hp, pow_succ]
    ring
  · exfalso; omega
  · have hd : d = -(m1 : ℤ) := by omega
    have hr1 : ((m1 : ℤ) + (d + 1) - 1).toNat = 0 := by omega
    have hr3 : (((m1 + 1 : ℕ) : ℤ) + d - 1).toNat = 0 := by omega
    rw [hr1, hr3, Nat.choose_zero_right, Nat.choose_zero_right]
    ring
  · exfalso; omega
  · have hd : d = (m2 : ℤ) - 1 := by omega
    have hr2 : ((m1 : ℤ) + d - 1).toNat = m1 + m2 - 2 := by omega
    have hr3 : (((m1 + 1 : ℕ) : ℤ) + d - 1).toNat = (m1 + 1) + m2 - 2 := by omega
    rw [hr2, hr3, Nat.choose_self, Nat.choose_self]
    have hp : (m1 + 1) + m2 - 2 + m2 + 1 = (m1 + m2 - 2 + m2 + 1) + 1 := by omega
    rw [hp, pow_succ]
    ring
  · exfalso; omega
  · exfalso; omega
  · ring

private lemma Gval_step_right (m1 m2 : ℕ) (h : 2 ≤ m1 + m2) (d : ℤ) :
    Gval m1 m2 (d - 1) - Gval m1 m2 d = Gval m1 (m2 + 1) d := by
  unfold Gval
  split_ifs with h1 h2 h3 h4 h5 h6
  · have hr : ((m1 : ℤ) + d - 1).toNat = ((m1 : ℤ) + (d - 1) - 1).toNat + 1 := by omega
    have hm : m1 + (m2 + 1) - 2 = (m1 + m2 - 2) + 1 := by omega
    rw [hm, hr, Nat.choose_succ_succ]
    push_cast
    have hp1 : ((m1 : ℤ) + (d - 1) - 1).toNat + 1 + (m2 + 1) + 1 =
        (((m1 : ℤ) + (d - 1) - 1).toNat + m2 + 1) + 2 := by omega
    have hp2 : ((m1 : ℤ) + (d - 1) - 1).toNat + 1 + m2 + 1 =
        (((m1 : ℤ) + (d - 1) - 1).toNat + m2 + 1) + 1 := by omega
    rw [hp1, hp2, pow_add, pow_succ]
    ring
  · exfalso; omega
  · have hd : d = (m2 : ℤ) := by omega
    have hr1 : ((m1 : ℤ) + (d - 1) - 1).toNat = m1 + m2 - 2 := by omega
    have hr3 : ((m1 : ℤ) + d - 1).toNat = m1 + (m2 + 1) - 2 := by omega
    rw [hr1, hr3, Nat.choose_self, Nat.choose_self]
    have hp : m1 + (m2 + 1) - 2 + (m2 + 1) + 1 = (m1 + m2 - 2 + m2 + 1) + 2 := by omega
    rw [hp, pow_add]
    ring
  · exfalso; omega
  · have hd : d = 1 - (m1 : ℤ) := by omega
    have hr2 : ((m1 : ℤ) + d - 1).toNat = 0 := by omega
    rw [hr2, Nat.choose_zero_right, Nat.choose_zero_right]
    have hp : 0 + (m2 + 1) + 1 = (0 + m2 + 1) + 1 := by omega
    rw [hp, pow_succ]
    ring
  · exfalso; omega
  · exfalso; omega
  · ring

private lemma G_eq_Gval {α : Type*} [DecidableEq α] :
    ∀ (s : ℕ) (A B : Finset α), A.card + B.card = s + 2 → ∀ d : ℤ,
      G A B d = Gval A.card B.card d := by
  intro s
  induction s with
  | zero =>
    intro A B hcard d
    have hcases : (A.card = 0 ∧ B.card = 2) ∨ (A.card = 1 ∧ B.card = 1) ∨
        (A.card = 2 ∧ B.card = 0) := by omega
    rcases hcases with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩
    · rw [Finset.card_eq_zero] at hA
      obtain ⟨e1, e2, hne, rfl⟩ := Finset.card_eq_two.mp hB
      subst hA
      have h1 : e1 ∉ insert e2 (∅ : Finset α) := by simp [hne]
      have hcard2 : (insert e1 (insert e2 (∅ : Finset α))).card = 2 := by
        rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem (Finset.notMem_empty e2),
          Finset.card_empty]
      have hcard1 : (insert e1 (∅ : Finset α)).card = 1 := by simp
      have hcard1' : (insert e2 (∅ : Finset α)).card = 1 := by simp
      rw [G, show ({e1, e2} : Finset α) = insert e1 (insert e2 ∅) by rfl,
        Finset.powerset_empty, Finset.sum_singleton, sum_powerset_insert h1,
        sum_powerset_insert (Finset.notMem_empty e2), sum_powerset_insert (Finset.notMem_empty e2),
        Finset.powerset_empty]
      simp only [Finset.sum_singleton, Finset.card_empty, hcard2, hcard1, hcard1']
      norm_num [Gval]
      split_ifs with h
      · have hd1 : d = 1 := by omega
        subst hd1; norm_num [Nat.choose]
      · omega
    · obtain ⟨e1, rfl⟩ := Finset.card_eq_one.mp hA
      obtain ⟨e2, rfl⟩ := Finset.card_eq_one.mp hB
      have hc1 : (insert e1 (∅ : Finset α)).card = 1 := by simp
      have hc2 : (insert e2 (∅ : Finset α)).card = 1 := by simp
      rw [G, show ({e1} : Finset α) = insert e1 ∅ by rfl,
        show ({e2} : Finset α) = insert e2 ∅ by rfl,
        sum_powerset_insert (Finset.notMem_empty e1), Finset.powerset_empty,
        Finset.sum_singleton, Finset.sum_singleton,
        sum_powerset_insert (Finset.notMem_empty e2), Finset.powerset_empty,
        Finset.sum_singleton, Finset.sum_singleton,
        sum_powerset_insert (Finset.notMem_empty e2), Finset.powerset_empty,
        Finset.sum_singleton, Finset.sum_singleton]
      simp only [Finset.card_empty, hc1, hc2]
      norm_num [Gval]
      split_ifs with h
      · have hd0 : d = 0 := by omega
        subst hd0; norm_num [Nat.choose]
      · omega
    · rw [Finset.card_eq_zero] at hB
      obtain ⟨e1, e2, hne, rfl⟩ := Finset.card_eq_two.mp hA
      subst hB
      have h1 : e1 ∉ insert e2 (∅ : Finset α) := by simp [hne]
      have hcard2 : (insert e1 (insert e2 (∅ : Finset α))).card = 2 := by
        rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem (Finset.notMem_empty e2),
          Finset.card_empty]
      have hcard1 : (insert e1 (∅ : Finset α)).card = 1 := by simp
      have hcard1' : (insert e2 (∅ : Finset α)).card = 1 := by simp
      rw [G, show ({e1, e2} : Finset α) = insert e1 (insert e2 ∅) by rfl,
        sum_powerset_insert h1, sum_powerset_insert (Finset.notMem_empty e2),
        sum_powerset_insert (Finset.notMem_empty e2), Finset.powerset_empty]
      simp only [Finset.sum_singleton, Finset.card_empty, hcard2, hcard1, hcard1']
      norm_num [Gval]
      split_ifs with h
      · have hdm1 : d = -1 := by omega
        subst hdm1; norm_num [Nat.choose]
      · omega
  | succ s ih =>
    intro A B hcard d
    by_cases hA : A.Nonempty
    · obtain ⟨e, he⟩ := hA
      have hins : insert e (A.erase e) = A := Finset.insert_erase he
      have hne : e ∉ A.erase e := Finset.notMem_erase e A
      have hc' : (A.erase e).card + B.card = s + 2 := by
        have hpos : 0 < A.card := Finset.card_pos.mpr ⟨e, he⟩
        rw [Finset.card_erase_of_mem he]; omega
      rw [← hins, G_insert_left hne, ih (A.erase e) B hc' (d + 1), ih (A.erase e) B hc' d,
        Finset.card_insert_of_notMem hne, Gval_step_left (A.erase e).card B.card (by omega)]
    · have hB : B.Nonempty := Finset.card_pos.mp (by
        have : A.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hA)
        omega)
      obtain ⟨e, he⟩ := hB
      have hins : insert e (B.erase e) = B := Finset.insert_erase he
      have hne : e ∉ B.erase e := Finset.notMem_erase e B
      have hc' : A.card + (B.erase e).card = s + 2 := by
        have hpos : 0 < B.card := Finset.card_pos.mpr ⟨e, he⟩
        rw [Finset.card_erase_of_mem he]; omega
      rw [← hins, G_insert_right hne (by omega), ih A (B.erase e) hc' (d - 1),
        ih A (B.erase e) hc' d, Finset.card_insert_of_notMem hne,
        Gval_step_right A.card (B.erase e).card (by omega)]

/-! ### Part 3: List & 1D Projection Lemmas for Grid Paths -/

private lemma weighted_list {α : Type*} (xs : List α) (f : α → Bool) (a b : ℝ) :
    (xs.map fun z => if f z then b else a).sum =
      a * (xs.length : ℝ) + (b - a) * ((xs.filter f).length : ℝ) := by
  induction xs with
  | nil => simp
  | cons z zs ih =>
    cases h : f z <;> simp [h, ih, Nat.cast_add] <;> ring

private lemma mem_of_mem_zip_tail {α : Type*} :
    ∀ {p : List α} {u w : α}, (u, w) ∈ p.zip p.tail → u ∈ p ∧ w ∈ p
  | [], _, _, h => by simp at h
  | [_], _, _, h => by simp at h
  | a :: b :: rest, u, w, h => by
    simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h'
    · exact ⟨by simp, by simp⟩
    · obtain ⟨hu, hw⟩ := mem_of_mem_zip_tail h'
      exact ⟨List.mem_cons_of_mem a hu, List.mem_cons_of_mem a hw⟩

private lemma isChain_of_mem_zip_tail {α : Type*} {R : α → α → Prop} :
    ∀ {p : List α} {u w : α}, p.IsChain R → (u, w) ∈ p.zip p.tail → R u w
  | [], _, _, _, h => by simp at h
  | [_], _, _, _, h => by simp at h
  | a :: b :: rest, u, w, hc, h => by
    rw [List.isChain_cons_cons] at hc
    simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h'
    · exact hc.1
    · exact isChain_of_mem_zip_tail hc.2 h'

private lemma range_map_zip_tail {α : Type*} :
    ∀ (M : ℕ) (f : ℕ → α),
      ((List.range (M + 1)).map f).zip ((List.range (M + 1)).map f).tail =
        (List.range M).map fun t => (f t, f (t + 1))
  | 0, f => rfl
  | M + 1, f => by
    have h1 : (List.range (M + 2)).map f = f 0 :: (List.range (M + 1)).map (fun t => f (t + 1)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      rfl
    have h2 : (List.range (M + 1)).map (fun t => f (t + 1)) =
        f 1 :: (List.range M).map (fun t => f (t + 2)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      rfl
    rw [h1, List.tail_cons]
    conv_lhs =>
      arg 1; rw [h2]
    conv_lhs =>
      arg 2; rw [h2]
    rw [List.zip_cons_cons]
    have ih := range_map_zip_tail M (fun t => f (t + 1))
    rw [h2, List.tail_cons] at ih
    rw [ih, List.range_succ_eq_map, List.map_cons, List.map_map]
    rfl

private lemma isChain_map_range {α : Type*} {R : α → α → Prop} :
    ∀ (M : ℕ) (f : ℕ → α),
      (∀ t < M, R (f t) (f (t + 1))) → ((List.range (M + 1)).map f).IsChain R
  | 0, f, _ => by simp
  | M + 1, f, h => by
    have h1 : (List.range (M + 2)).map f = f 0 :: (List.range (M + 1)).map (fun t => f (t + 1)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      rfl
    have h2 : (List.range (M + 1)).map (fun t => f (t + 1)) =
        f 1 :: (List.range M).map (fun t => f (t + 2)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      rfl
    rw [h1, h2, List.isChain_cons_cons]
    refine ⟨h 0 (by omega), ?_⟩
    rw [← h2]
    exact isChain_map_range M (fun t => f (t + 1)) (fun t ht => h (t + 1) (by omega))

private lemma int_step_sum_ge :
    ∀ {l : List ℤ} {a b : ℤ}, l.head? = some a → l.getLast? = some b →
      (a - b).natAbs ≤ ((l.zip l.tail).map fun uv => (uv.1 - uv.2).natAbs).sum
  | [], _, _, hh, _ => by simp at hh
  | [x], a, b, hh, hl => by
    simp only [List.head?_cons, Option.some.injEq] at hh
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst hh; subst hl; simp
  | x :: y :: rest, a, b, hh, hl => by
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    have hl' : (y :: rest).getLast? = some b := by simpa using hl
    have ih := int_step_sum_ge (l := y :: rest) rfl hl'
    simp only [List.tail_cons] at ih
    simp only [List.tail_cons, List.zip_cons_cons, List.map_cons, List.sum_cons]
    omega

private lemma int_step_sum_split :
    ∀ {l : List ℤ} {a b m : ℤ}, l.head? = some a → l.getLast? = some b → m ∈ l →
      (a - m).natAbs + (m - b).natAbs ≤ ((l.zip l.tail).map fun uv => (uv.1 - uv.2).natAbs).sum
  | [], _, _, _, hh, _, _ => by simp at hh
  | [x], a, b, m, hh, hl, hm => by
    simp only [List.head?_cons, Option.some.injEq] at hh
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    simp only [List.mem_singleton] at hm
    subst hh; subst hl; subst hm; simp
  | x :: y :: rest, a, b, m, hh, hl, hm => by
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    have hl' : (y :: rest).getLast? = some b := by simpa using hl
    rw [List.mem_cons] at hm
    rcases hm with rfl | hm'
    · have hge := int_step_sum_ge (l := m :: y :: rest) rfl hl
      have : (m - m).natAbs = 0 := by simp
      omega
    · have ih := int_step_sum_split (l := y :: rest) rfl hl' hm'
      simp only [List.tail_cons] at ih
      simp only [List.tail_cons, List.zip_cons_cons, List.map_cons, List.sum_cons]
      omega

private lemma int_step_sum_two :
    ∀ {l : List ℤ} {a b m1 m2 : ℤ}, l.head? = some a → l.getLast? = some b →
      m1 ∈ l → m2 ∈ l →
      min ((a - m1).natAbs + (m1 - m2).natAbs + (m2 - b).natAbs)
          ((a - m2).natAbs + (m2 - m1).natAbs + (m1 - b).natAbs) ≤
        ((l.zip l.tail).map fun uv => (uv.1 - uv.2).natAbs).sum
  | [], _, _, _, _, hh, _, _, _ => by simp at hh
  | [x], a, b, m1, m2, hh, hl, h1, h2 => by
    simp only [List.head?_cons, Option.some.injEq] at hh
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    simp only [List.mem_singleton] at h1 h2
    subst hh; subst hl; subst h1; subst h2; simp
  | x :: y :: rest, a, b, m1, m2, hh, hl, h1, h2 => by
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    have hl' : (y :: rest).getLast? = some b := by simpa using hl
    rw [List.mem_cons] at h1 h2
    rcases h1 with rfl | h1'
    · have h2m : m2 ∈ m1 :: y :: rest := by
        rcases h2 with rfl | h2'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem m1 h2'
      have hsp := int_step_sum_split (l := m1 :: y :: rest) rfl hl h2m
      have : (m1 - m1).natAbs = 0 := by simp
      omega
    · rcases h2 with rfl | h2'
      · have hsp := int_step_sum_split (l := m2 :: y :: rest) rfl hl (List.mem_cons_of_mem m2 h1')
        have : (m2 - m2).natAbs = 0 := by simp
        omega
      · have ih := int_step_sum_two (l := y :: rest) rfl hl' h1' h2'
        simp only [List.tail_cons] at ih
        simp only [List.tail_cons, List.zip_cons_cons, List.map_cons, List.sum_cons]
        omega

private lemma zip_tail_map_proj {α β : Type*} (f : α → β) :
    ∀ l : List α, (l.map f).zip (l.map f).tail = (l.zip l.tail).map (fun uv => (f uv.1, f uv.2))
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    simp only [List.map_cons, List.tail_cons, List.zip_cons_cons]
    congr 1
    simpa [List.map_cons, List.tail_cons] using zip_tail_map_proj f (b :: rest)

private lemma coord_steps_le_length {d n : ℕ} (hd : 3 ≤ d) {p : List (Box d n)}
    (hc : p.IsChain adjacent) :
    let i0 : Fin d := ⟨0, by omega⟩
    let i1 : Fin d := ⟨1, by omega⟩
    ((p.zip p.tail).map fun uv => (uv.1.val i0 - uv.2.val i0).natAbs).sum +
    ((p.zip p.tail).map fun uv => (uv.1.val i1 - uv.2.val i1).natAbs).sum ≤
      (p.zip p.tail).length := by
  intro i0 i1
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have hstep : ∀ uv ∈ p.zip p.tail,
      (uv.1.val i0 - uv.2.val i0).natAbs + (uv.1.val i1 - uv.2.val i1).natAbs ≤ 1 := by
    intro uv huv
    have hadj : adjacent uv.1 uv.2 := isChain_of_mem_zip_tail hc huv
    unfold adjacent at hadj
    have hsub : ({i0, i1} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset (f := fun i : Fin d => (uv.1.val i - uv.2.val i).natAbs) hsub
    rw [Finset.sum_pair h01, hadj] at hle
    exact hle
  have hgen : ∀ (xs : List (Box d n × Box d n)),
      (∀ uv ∈ xs, (uv.1.val i0 - uv.2.val i0).natAbs + (uv.1.val i1 - uv.2.val i1).natAbs ≤ 1) →
      (xs.map fun uv => (uv.1.val i0 - uv.2.val i0).natAbs).sum +
      (xs.map fun uv => (uv.1.val i1 - uv.2.val i1).natAbs).sum ≤ xs.length := by
    intro xs
    induction xs with
    | nil => intro _; simp
    | cons uv rest ih =>
      intro h
      have h1 := h uv (by simp)
      have h2 := ih (fun z hz => h z (List.mem_cons_of_mem uv hz))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  exact hgen (p.zip p.tail) hstep

private lemma discrete_ivt {d n : ℕ} (hd : 3 ≤ d) :
    ∀ {p : List (Box d n)} {u0 w0 : Box d n} {z : ℤ},
      p.head? = some u0 → p.getLast? = some w0 → p.IsChain adjacent →
      u0.val ⟨0, by omega⟩ ≤ z → z < w0.val ⟨0, by omega⟩ →
      ∃ uv ∈ p.zip p.tail, uv.1.val ⟨0, by omega⟩ = z ∧ uv.2.val ⟨0, by omega⟩ = z + 1
  | [], _, _, _, hh, _, _, _, _ => by simp at hh
  | [x], u0, w0, z, hh, hl, _, hle, hlt => by
    simp only [List.head?_cons, Option.some.injEq] at hh
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst hh; subst hl; omega
  | a :: b :: rest, u0, w0, z, hh, hl, hc, hle, hlt => by
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    rw [List.isChain_cons_cons] at hc
    have hl' : (b :: rest).getLast? = some w0 := by simpa using hl
    have hstep : (a.val ⟨0, by omega⟩ - b.val ⟨0, by omega⟩).natAbs ≤ 1 := by
      have hadj := hc.1
      unfold adjacent at hadj
      have hle' := Finset.single_le_sum
        (f := fun i : Fin d => (a.val i - b.val i).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin d))
      omega
    by_cases hbz : b.val ⟨0, by omega⟩ ≤ z
    · obtain ⟨uv, huv, h1, h2⟩ := discrete_ivt hd (p := b :: rest) rfl hl' hc.2 hbz hlt
      exact ⟨uv, List.mem_cons_of_mem (a, b) huv, h1, h2⟩
    · exact ⟨(a, b), by simp, by dsimp only; omega, by dsimp only; omega⟩

/-! ### Part 4: Modular Two-Lane Geometry -/

private def mkPt {d n : ℕ} (_hd : 3 ≤ d) (u v : ℤ)
    (hu : u.natAbs ≤ 2 * n) (hv : v.natAbs ≤ 2 * n) : Box d n :=
  ⟨fun i => if i.val = 0 then u else if i.val = 1 then v else 0, by
    intro i
    dsimp only
    split_ifs
    · exact hu
    · exact hv
    · simp⟩

private lemma mkPt_coord0 {d n : ℕ} (hd : 3 ≤ d) (u v : ℤ)
    (hu : u.natAbs ≤ 2 * n) (hv : v.natAbs ≤ 2 * n) :
    (mkPt hd u v hu hv).val ⟨0, by omega⟩ = u := by
  simp [mkPt]

private lemma mkPt_coord1 {d n : ℕ} (hd : 3 ≤ d) (u v : ℤ)
    (hu : u.natAbs ≤ 2 * n) (hv : v.natAbs ≤ 2 * n) :
    (mkPt hd u v hu hv).val ⟨1, by omega⟩ = v := by
  simp [mkPt]

private lemma adjacent_mkPt {d n : ℕ} (hd : 3 ≤ d) {u v u' v' : ℤ}
    (hu : u.natAbs ≤ 2 * n) (hv : v.natAbs ≤ 2 * n)
    (hu' : u'.natAbs ≤ 2 * n) (hv' : v'.natAbs ≤ 2 * n)
    (h : (u - u').natAbs + (v - v').natAbs = 1) :
    adjacent (mkPt hd u v hu hv) (mkPt hd u' v' hu' hv') := by
  unfold adjacent
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h1mem : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
    ← Finset.add_sum_erase _ _ h1mem]
  have hrest : ∑ i ∈ (Finset.univ.erase i0).erase i1,
      ((mkPt hd u v hu hv).val i - (mkPt hd u' v' hu' hv').val i).natAbs = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hi1 : i ≠ i1 := (Finset.mem_erase.mp hi).1
    have hi0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have h0 : i.val ≠ 0 := fun e => hi0 (Fin.ext e)
    have h1 : i.val ≠ 1 := fun e => hi1 (Fin.ext e)
    simp [mkPt, h0, h1]
  rw [hrest, add_zero, mkPt_coord0, mkPt_coord0, mkPt_coord1, mkPt_coord1]
  exact h

private def lanePt {d n : ℕ} (hd : 3 ≤ d) (H L : ℕ) (hHn : H ≤ 2 * n) (hLn : L ≤ 2 * n)
    (s : ℤ) (hs : s.natAbs = 1) (t : ℕ) : Box d n :=
  if ht1 : t ≤ H then
    mkPt hd 0 (s * (t : ℤ)) (by simp)
      (by rw [Int.natAbs_mul, hs, one_mul, Int.natAbs_natCast]; omega)
  else if ht2 : t ≤ H + L then
    mkPt hd ((t - H : ℕ) : ℤ) (s * (H : ℤ))
      (by rw [Int.natAbs_natCast]; omega)
      (by rw [Int.natAbs_mul, hs, one_mul, Int.natAbs_natCast]; exact hHn)
  else
    mkPt hd (L : ℤ) (s * ((L + 2 * H - t : ℕ) : ℤ))
      (by rw [Int.natAbs_natCast]; exact hLn)
      (by rw [Int.natAbs_mul, hs, one_mul, Int.natAbs_natCast]; omega)

private def lane {d n : ℕ} (hd : 3 ≤ d) (H L : ℕ) (hHn : H ≤ 2 * n) (hLn : L ≤ 2 * n)
    (s : ℤ) (hs : s.natAbs = 1) : List (Box d n) :=
  (List.range (L + 2 * H + 1)).map (lanePt hd H L hHn hLn s hs)

private def hEdge {d n : ℕ} (hd : 3 ≤ d) (H L : ℕ) (hHn : H ≤ 2 * n) (hLn : L ≤ 2 * n)
    (s : ℤ) (hs : s.natAbs = 1) (i : ℕ) (hi : i < L) : Edge d n :=
  s(mkPt hd (i : ℤ) (s * (H : ℤ))
      (by rw [Int.natAbs_natCast]; omega)
      (by rw [Int.natAbs_mul, hs, one_mul, Int.natAbs_natCast]; exact hHn),
    mkPt hd ((i + 1 : ℕ) : ℤ) (s * (H : ℤ))
      (by rw [Int.natAbs_natCast]; omega)
      (by rw [Int.natAbs_mul, hs, one_mul, Int.natAbs_natCast]; exact hHn))

private lemma lane_head {d n : ℕ} (hd : 3 ≤ d) (H L : ℕ) (hHn : H ≤ 2 * n) (hLn : L ≤ 2 * n)
    (s : ℤ) (hs : s.natAbs = 1) :
    (lane hd H L hHn hLn s hs).head? = some (mkPt hd 0 0 (by simp) (by simp)) := by
  simp only [lane, List.head?_map, List.head?_range, Nat.add_eq_zero_iff, one_ne_zero,
    and_false, ↓reduceIte, Option.map_some, Option.some.injEq]
  unfold lanePt
  simp only [Nat.zero_le, ↓reduceDIte, Nat.cast_zero, mul_zero]

private lemma lane_last {d n : ℕ} (hd : 3 ≤ d) (H L : ℕ) (hH1 : 1 ≤ H) (hL1 : 1 ≤ L)
    (hHn : H ≤ 2 * n) (hLn : L ≤ 2 * n) (s : ℤ) (hs : s.natAbs = 1) :
    (lane hd H L hHn hLn s hs).getLast? =
      some (mkPt hd (L : ℤ) 0 (by rw [Int.natAbs_natCast]; exact hLn) (by simp)) := by
  have hlast_r : (List.range (L + 2 * H + 1)).getLast? = some (L + 2 * H) := by
    rw [List.range_succ, List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton]
  simp only [lane, List.getLast?_map, hlast_r, Option.map_some, Option.some.injEq]
  unfold lanePt
  have h1 : ¬ (L + 2 * H ≤ H) := by omega
  have h2 : ¬ (L + 2 * H ≤ H + L) := by omega
  simp only [h1, h2, ↓reduceDIte, Nat.sub_self, Nat.cast_zero, mul_zero]

private lemma lane_nodup {d n : ℕ} (hd : 3 ≤ d) (H L : ℕ) (_hH1 : 1 ≤ H) (hL1 : 1 ≤ L)
    (hHn : H ≤ 2 * n) (hLn : L ≤ 2 * n) (s : ℤ) (hs : s.natAbs = 1) :
    (lane hd H L hHn hLn s hs).Nodup := by
  unfold lane
  apply List.Nodup.map_on _ List.nodup_range
  intro t1 ht1 t2 ht2 heq
  rw [List.mem_range] at ht1 ht2
  have hc0 := congrArg (fun p : Box d n => p.val ⟨0, by omega⟩) heq
  have hc1 := congrArg (fun p : Box d n => p.val ⟨1, by omega⟩) heq
  have hsc : s = 1 ∨ s = -1 := by omega
  unfold lanePt at hc0 hc1
  split_ifs at hc0 hc1 <;> simp only [mkPt_coord0, mkPt_coord1] at hc0 hc1 <;>
    rcases hsc with rfl | rfl <;> omega

private lemma lane_chain {d n : ℕ} (hd : 3 ≤ d) (H L : ℕ)
    (hHn : H ≤ 2 * n) (hLn : L ≤ 2 * n) (s : ℤ) (hs : s.natAbs = 1) :
    (lane hd H L hHn hLn s hs).IsChain adjacent := by
  unfold lane
  apply isChain_map_range
  intro t ht
  have hsc : s = 1 ∨ s = -1 := by omega
  unfold lanePt
  split_ifs <;> apply adjacent_mkPt hd _ _ _ _ <;> rcases hsc with rfl | rfl <;> omega

private lemma hEdge_grid {d n : ℕ} (hd : 3 ≤ d) (H L : ℕ)
    (hHn : H ≤ 2 * n) (hLn : L ≤ 2 * n) (s : ℤ) (hs : s.natAbs = 1) (i : ℕ) (hi : i < L) :
    isGridEdge (hEdge hd H L hHn hLn s hs i hi) :=
  ⟨_, _, adjacent_mkPt hd _ _ _ _ (by omega), rfl⟩

private lemma hEdge_step {d n : ℕ} (hd : 3 ≤ d) (H L : ℕ)
    (hHn : H ≤ 2 * n) (hLn : L ≤ 2 * n) (s : ℤ) (hs : s.natAbs = 1) (i : ℕ) (hi : i < L) :
    s(lanePt hd H L hHn hLn s hs (H + i), lanePt hd H L hHn hLn s hs (H + i + 1)) =
      hEdge hd H L hHn hLn s hs i hi := by
  have hl : lanePt hd H L hHn hLn s hs (H + i) =
      mkPt hd (i : ℤ) (s * (H : ℤ))
        (by rw [Int.natAbs_natCast]; omega)
        (by rw [Int.natAbs_mul, hs, one_mul, Int.natAbs_natCast]; exact hHn) := by
    apply Subtype.ext; funext j
    unfold lanePt
    by_cases hi0 : i = 0
    · subst hi0; simp only [add_zero, le_refl, ↓reduceDIte, Nat.cast_zero, mkPt]
    · have h1 : ¬ (H + i ≤ H) := by omega
      have h2 : H + i ≤ H + L := by omega
      simp only [h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left, mkPt]
  have hr : lanePt hd H L hHn hLn s hs (H + i + 1) =
      mkPt hd ((i + 1 : ℕ) : ℤ) (s * (H : ℤ))
        (by rw [Int.natAbs_natCast]; omega)
        (by rw [Int.natAbs_mul, hs, one_mul, Int.natAbs_natCast]; exact hHn) := by
    apply Subtype.ext; funext j
    unfold lanePt
    have h1 : ¬ (H + i + 1 ≤ H) := by omega
    have h2 : H + i + 1 ≤ H + L := by omega
    have hsub : H + i + 1 - H = i + 1 := by omega
    simp only [h1, h2, ↓reduceDIte, hsub, mkPt]
  unfold hEdge
  rw [hl, hr]

private lemma hEdge_eq {d n : ℕ} (hd : 3 ≤ d) (H L : ℕ) (hH1 : 1 ≤ H)
    (hHn : H ≤ 2 * n) (hLn : L ≤ 2 * n)
    {s1 s2 : ℤ} (hs1 : s1.natAbs = 1) (hs2 : s2.natAbs = 1)
    {i1 i2 : ℕ} (hi1 : i1 < L) (hi2 : i2 < L)
    (heq : hEdge hd H L hHn hLn s1 hs1 i1 hi1 = hEdge hd H L hHn hLn s2 hs2 i2 hi2) :
    s1 = s2 ∧ i1 = i2 := by
  unfold hEdge at heq
  rw [Sym2.eq_iff] at heq
  have hs1c : s1 = 1 ∨ s1 = -1 := by omega
  have hs2c : s2 = 1 ∨ s2 = -1 := by omega
  rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
  · have c0 := congrArg (fun p : Box d n => p.val ⟨0, by omega⟩) h1
    have c1 := congrArg (fun p : Box d n => p.val ⟨1, by omega⟩) h1
    simp only [mkPt_coord0, mkPt_coord1] at c0 c1
    rcases hs1c with rfl | rfl <;> rcases hs2c with rfl | rfl <;> omega
  · have c0a := congrArg (fun p : Box d n => p.val ⟨0, by omega⟩) h1
    have c0b := congrArg (fun p : Box d n => p.val ⟨0, by omega⟩) h2
    simp only [mkPt_coord0] at c0a c0b
    omega

private lemma laneStep_eq_hEdge {d n : ℕ} (hd : 3 ≤ d) (H L : ℕ) (hH1 : 1 ≤ H)
    (hHn : H ≤ 2 * n) (hLn : L ≤ 2 * n)
    {s s' : ℤ} (hs : s.natAbs = 1) (hs' : s'.natAbs = 1)
    {t j : ℕ} (_ht : t < L + 2 * H) (hj : j < L)
    (heq : s(lanePt hd H L hHn hLn s hs t, lanePt hd H L hHn hLn s hs (t + 1)) =
      hEdge hd H L hHn hLn s' hs' j hj) :
    s = s' ∧ t = H + j := by
  have hlt_or : H ≤ t ∧ t < H + L := by
    by_contra hnot
    have hsame : (lanePt hd H L hHn hLn s hs t).val ⟨0, by omega⟩ =
        (lanePt hd H L hHn hLn s hs (t + 1)).val ⟨0, by omega⟩ := by
      unfold lanePt; split_ifs <;> simp only [mkPt_coord0] <;> omega
    unfold hEdge at heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have c1 := congrArg (fun p : Box d n => p.val ⟨0, by omega⟩) h1
      have c2 := congrArg (fun p : Box d n => p.val ⟨0, by omega⟩) h2
      simp only [mkPt_coord0] at c1 c2; omega
    · have c1 := congrArg (fun p : Box d n => p.val ⟨0, by omega⟩) h1
      have c2 := congrArg (fun p : Box d n => p.val ⟨0, by omega⟩) h2
      simp only [mkPt_coord0] at c1 c2; omega
  have hti : H + (t - H) = t := by omega
  rw [← hti, hEdge_step hd H L hHn hLn s hs (t - H) (by omega)] at heq
  obtain ⟨hs_eq, hj_eq⟩ := hEdge_eq hd H L hH1 hHn hLn hs hs' (by omega) hj heq
  exact ⟨hs_eq, by omega⟩

private noncomputable def laneEdges {d n : ℕ} (hd : 3 ≤ d) (H L : ℕ)
    (hHn : H ≤ 2 * n) (hLn : L ≤ 2 * n) : Finset (Edge d n) := by
  classical
  exact (((lane hd H L hHn hLn 1 rfl).zip (lane hd H L hHn hLn 1 rfl).tail).map
      fun uv => s(uv.1, uv.2)).toFinset ∪
    (((lane hd H L hHn hLn (-1) rfl).zip (lane hd H L hHn hLn (-1) rfl).tail).map
      fun uv => s(uv.1, uv.2)).toFinset

private lemma laneEdges_ne0 {d n : ℕ} (hd : 3 ≤ d) (H L : ℕ)
    (hHn : H ≤ 2 * n) (hLn : L ≤ 2 * n) {u w : Box d n}
    (hmem : s(u, w) ∈ laneEdges hd H L hHn hLn)
    (hne : u.val ⟨0, by omega⟩ ≠ w.val ⟨0, by omega⟩) :
    (∃ i, ∃ hi : i < L, s(u, w) = hEdge hd H L hHn hLn 1 rfl i hi ∧
      u.val ⟨1, by omega⟩ = (H : ℤ)) ∨
    (∃ i, ∃ hi : i < L, s(u, w) = hEdge hd H L hHn hLn (-1) rfl i hi ∧
      u.val ⟨1, by omega⟩ = -(H : ℤ)) := by
  classical
  have hmem_lane : ∀ s (hs : s.natAbs = 1),
      s(u, w) ∈ ((lane hd H L hHn hLn s hs).zip (lane hd H L hHn hLn s hs).tail).map
        (fun uv => s(uv.1, uv.2)) →
      ∃ i, ∃ hi : i < L, s(u, w) = hEdge hd H L hHn hLn s hs i hi ∧
        u.val ⟨1, by omega⟩ = s * (H : ℤ) := by
    intro s hs hml
    rw [lane, range_map_zip_tail, List.map_map, List.mem_map] at hml
    rcases hml with ⟨t, ht, hteq⟩
    rw [List.mem_range] at ht
    dsimp only [Function.comp_def] at hteq
    have hlt_or : H ≤ t ∧ t < H + L := by
      by_contra hnot
      have hsame : (lanePt hd H L hHn hLn s hs t).val ⟨0, by omega⟩ =
          (lanePt hd H L hHn hLn s hs (t + 1)).val ⟨0, by omega⟩ := by
        unfold lanePt; split_ifs <;> simp only [mkPt_coord0] <;> omega
      have hsym := hteq.symm
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne hsame
      · exact hne hsame.symm
    have heq' : s(u, w) = hEdge hd H L hHn hLn s hs (t - H) (by omega) := by
      have hti : H + (t - H) = t := by omega
      rw [← hteq, ← hEdge_step hd H L hHn hLn s hs (t - H) (by omega), hti]
    refine ⟨t - H, by omega, heq', ?_⟩
    unfold hEdge at heq'
    rw [Sym2.eq_iff] at heq'
    rcases heq' with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [mkPt_coord1]
  unfold laneEdges at hmem
  simp only [Finset.mem_union, List.mem_toFinset] at hmem
  rcases hmem with h1 | h2
  · left
    obtain ⟨i, hi, he, hc⟩ := hmem_lane 1 rfl h1
    exact ⟨i, hi, he, by simpa using hc⟩
  · right
    obtain ⟨i, hi, he, hc⟩ := hmem_lane (-1) rfl h2
    exact ⟨i, hi, he, by simpa using hc⟩

private lemma lane_cost_eq {d n : ℕ} (hd : 3 ≤ d) (H L : ℕ) (hH1 : 1 ≤ H)
    (hHn : H ≤ 2 * n) (hLn : L ≤ 2 * n) (a b : ℝ) (ωT : Edge d n → Bool)
    (s : ℤ) (hs : s.natAbs = 1) (I : Finset ℕ) (hIL : ∀ i ∈ I, i < L)
    (hiff : ∀ t < L + 2 * H,
      ωT (s(lanePt hd H L hHn hLn s hs t, lanePt hd H L hHn hLn s hs (t + 1))) = true ↔
        ∃ i ∈ I, t = H + i) :
    (((lane hd H L hHn hLn s hs).zip (lane hd H L hHn hLn s hs).tail).map
      fun uv => if ωT (s(uv.1, uv.2)) then b else a).sum =
      ((L + 2 * H : ℕ) : ℝ) * a + (b - a) * (I.card : ℝ) := by
  classical
  rw [weighted_list]
  have hlen : ((lane hd H L hHn hLn s hs).zip (lane hd H L hHn hLn s hs).tail).length = L + 2 * H := by
    rw [lane, range_map_zip_tail, List.length_map, List.length_range]
  let P : ℕ → Bool := fun t => ωT (s(lanePt hd H L hHn hLn s hs t, lanePt hd H L hHn hLn s hs (t + 1)))
  have hfilt : (((lane hd H L hHn hLn s hs).zip (lane hd H L hHn hLn s hs).tail).filter
      fun uv => ωT (s(uv.1, uv.2))).length = ((List.range (L + 2 * H)).filter P).length := by
    rw [lane, range_map_zip_tail, List.filter_map, List.length_map]
    rfl
  have hcard : ((List.range (L + 2 * H)).filter P).length = I.card := by
    have hnd : ((List.range (L + 2 * H)).filter P).Nodup := List.nodup_range.filter P
    rw [← List.toFinset_card_of_nodup hnd]
    have hset : ((List.range (L + 2 * H)).filter P).toFinset = I.image (fun i => H + i) := by
      ext t
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨ht, hP⟩
        obtain ⟨i, hi, rfl⟩ := (hiff t ht).mp hP
        exact ⟨i, hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        have hiL := hIL i hi
        exact ⟨by omega, (hiff (H + i) (by omega)).mpr ⟨i, hi, rfl⟩⟩
    rw [hset, Finset.card_image_of_injective _ (fun _ _ h => by omega)]
  rw [hlen, hfilt, hcard]
  ring

private lemma path_high_ge_card {d n : ℕ} (hd : 3 ≤ d) (p : List (Box d n))
    (ωT : Edge d n → Bool) (I : Finset ℕ)
    (hI : ∀ i ∈ I, ∃ uv ∈ p.zip p.tail,
      uv.1.val ⟨0, by omega⟩ = (i : ℤ) ∧ ωT (s(uv.1, uv.2)) = true) :
    I.card ≤ ((p.zip p.tail).filter fun uv => ωT (s(uv.1, uv.2))).length := by
  classical
  have hsub : I.image (Nat.cast (R := ℤ)) ⊆
      (((p.zip p.tail).filter fun uv => ωT (s(uv.1, uv.2))).toFinset).image
        (fun uv => uv.1.val ⟨0, by omega⟩) := by
    intro z hz
    rw [Finset.mem_image] at hz
    rcases hz with ⟨i, hi, rfl⟩
    obtain ⟨uv, huv, h0, hw⟩ := hI i hi
    rw [Finset.mem_image]
    exact ⟨uv, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨huv, hw⟩), h0⟩
  calc I.card = (I.image (Nat.cast (R := ℤ))).card :=
        (Finset.card_image_of_injective I Nat.cast_injective).symm
    _ ≤ ((((p.zip p.tail).filter fun uv => ωT (s(uv.1, uv.2))).toFinset).image
          (fun uv => uv.1.val ⟨0, by omega⟩)).card := Finset.card_le_card hsub
    _ ≤ (((p.zip p.tail).filter fun uv => ωT (s(uv.1, uv.2))).toFinset).card :=
        Finset.card_image_le
    _ ≤ ((p.zip p.tail).filter fun uv => ωT (s(uv.1, uv.2))).length :=
        List.toFinset_card_le _

private lemma path_cost_lower {d k H L n : ℕ} (hd : 3 ≤ d) (hH1 : 1 ≤ H) (hLk : k + 2 ≤ L)
    (hHn : H ≤ 2 * n) (hLn : L ≤ 2 * n) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hHa : ((k + 2 : ℕ) : ℝ) * (b - a) < 2 * (H : ℝ) * a)
    (hLb : 2 * (H : ℝ) * a + ((k + 2 : ℕ) : ℝ) * (b - a) < (L : ℝ) * (b - a))
    (ωT : Edge d n → Bool) (I1 I2 : Finset ℕ)
    (hI1L : ∀ i ∈ I1, i < L) (hI2L : ∀ i ∈ I2, i < L)
    (hI1k : I1.card ≤ k + 2)
    (hω_out : ∀ e : Edge d n, e ∉ laneEdges hd H L hHn hLn → ωT e = true)
    (hω_I1 : ∀ i (hi : i < L), i ∈ I1 → ωT (hEdge hd H L hHn hLn 1 rfl i hi) = true)
    (hω_I2 : ∀ i (hi : i < L), i ∈ I2 → ωT (hEdge hd H L hHn hLn (-1) rfl i hi) = true)
    (p : List (Box d n))
    (hphead : p.head? = some (mkPt hd 0 0 (by simp) (by simp)))
    (hplast : p.getLast? = some (mkPt hd (L : ℤ) 0 (by rw [Int.natAbs_natCast]; exact hLn) (by simp)))
    (hpchain : p.IsChain adjacent) :
    min (((L + 2 * H : ℕ) : ℝ) * a + (b - a) * (I1.card : ℝ))
        (((L + 2 * H : ℕ) : ℝ) * a + (b - a) * (I2.card : ℝ)) ≤
      ((p.zip p.tail).map fun uv => if ωT (s(uv.1, uv.2)) then b else a).sum := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [weighted_list]
  let l0 : List ℤ := p.map fun v => v.val ⟨0, by omega⟩
  let l1 : List ℤ := p.map fun v => v.val ⟨1, by omega⟩
  have hl0_head : l0.head? = some 0 := by
    simp only [l0, List.head?_map, hphead, Option.map_some, mkPt_coord0]
  have hl0_last : l0.getLast? = some (L : ℤ) := by
    simp only [l0, List.getLast?_map, hplast, Option.map_some, mkPt_coord0]
  have hl1_head : l1.head? = some 0 := by
    simp only [l1, List.head?_map, hphead, Option.map_some, mkPt_coord1]
  have hl1_last : l1.getLast? = some 0 := by
    simp only [l1, List.getLast?_map, hplast, Option.map_some, mkPt_coord1]
  have hsum0 : L ≤ ((p.zip p.tail).map fun uv =>
      (uv.1.val ⟨0, by omega⟩ - uv.2.val ⟨0, by omega⟩).natAbs).sum := by
    have h := int_step_sum_ge hl0_head hl0_last
    simp only [l0, zip_tail_map_proj, List.map_map] at h
    have : ((0 : ℤ) - (L : ℤ)).natAbs = L := by omega
    simpa [Function.comp_def, this] using h
  have htot := coord_steps_le_length hd hpchain
  have htgt_bound : min (((L + 2 * H : ℕ) : ℝ) * a + (b - a) * (I1.card : ℝ))
      (((L + 2 * H : ℕ) : ℝ) * a + (b - a) * (I2.card : ℝ)) ≤
      ((L + 2 * H : ℕ) : ℝ) * a + ((k + 2 : ℕ) : ℝ) * (b - a) := by
    apply le_trans (min_le_left _ _)
    have hc1r : (I1.card : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := Nat.cast_le.mpr hI1k
    nlinarith
  by_cases hHpos : (H : ℤ) ∈ l1
  · by_cases hHneg : -(H : ℤ) ∈ l1
    · have hsum1 : 4 * H ≤ ((p.zip p.tail).map fun uv =>
          (uv.1.val ⟨1, by omega⟩ - uv.2.val ⟨1, by omega⟩).natAbs).sum := by
        have h := int_step_sum_two hl1_head hl1_last hHpos hHneg
        simp only [l1, zip_tail_map_proj, List.map_map] at h
        have hmin : min (((0 : ℤ) - (H : ℤ)).natAbs + ((H : ℤ) - -(H : ℤ)).natAbs +
            (-(H : ℤ) - 0).natAbs)
            (((0 : ℤ) - -(H : ℤ)).natAbs + (-(H : ℤ) - (H : ℤ)).natAbs +
            ((H : ℤ) - 0).natAbs) = 4 * H := by omega
        dsimp only [Function.comp_def] at h
        rw [hmin] at h
        exact h
      have hlen : L + 4 * H ≤ (p.zip p.tail).length := by omega
      have hlen_r : ((L + 4 * H : ℕ) : ℝ) ≤ ((p.zip p.tail).length : ℝ) := Nat.cast_le.mpr hlen
      have hf_nn : (0 : ℝ) ≤ ((p.zip p.tail).filter fun uv => ωT (s(uv.1, uv.2))).length :=
        Nat.cast_nonneg _
      push_cast at hlen_r
      have hgt : ((L + 2 * H : ℕ) : ℝ) * a + ((k + 2 : ℕ) : ℝ) * (b - a) <
          a * ((L : ℝ) + 4 * (H : ℝ)) := by
        push_cast at hHa ⊢; linarith
      linarith [htgt_bound, mul_le_mul_of_nonneg_left hlen_r ha.le, mul_nonneg hba.le hf_nn]
    · have hsum1 : 2 * H ≤ ((p.zip p.tail).map fun uv =>
          (uv.1.val ⟨1, by omega⟩ - uv.2.val ⟨1, by omega⟩).natAbs).sum := by
        have h := int_step_sum_split hl1_head hl1_last hHpos
        simp only [l1, zip_tail_map_proj, List.map_map] at h
        have h2h : ((0 : ℤ) - (H : ℤ)).natAbs + ((H : ℤ) - 0).natAbs = 2 * H := by omega
        dsimp only [Function.comp_def] at h
        rw [h2h] at h
        exact h
      have hlen : L + 2 * H ≤ (p.zip p.tail).length := by omega
      have hhigh : I1.card ≤ ((p.zip p.tail).filter fun uv => ωT (s(uv.1, uv.2))).length := by
        apply path_high_ge_card hd p ωT I1
        intro i hiI
        have hiL := hI1L i hiI
        obtain ⟨uv, huv, hu0, hw0⟩ := discrete_ivt hd hphead hplast hpchain
          (z := (i : ℤ)) (by simp [mkPt_coord0]) (by simp [mkPt_coord0]; omega)
        refine ⟨uv, huv, hu0, ?_⟩
        by_cases he : s(uv.1, uv.2) = hEdge hd H L hHn hLn 1 rfl i hiL
        · rw [he]; exact hω_I1 i hiL hiI
        · apply hω_out
          intro hmem
          rcases laneEdges_ne0 hd H L hHn hLn hmem (by omega) with
            ⟨j, hj, heq, _⟩ | ⟨_, _, _, hc1⟩
          · have hji : j = i := by
              unfold hEdge at heq; rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
              · have c1 := congrArg (fun q : Box d n => q.val ⟨0, by omega⟩) h1
                simp only [mkPt_coord0] at c1; omega
              · have c1 := congrArg (fun q : Box d n => q.val ⟨0, by omega⟩) h1
                have c2 := congrArg (fun q : Box d n => q.val ⟨0, by omega⟩) h2
                simp only [mkPt_coord0] at c1 c2; omega
            subst hji; exact he heq
          · exact hHneg (List.mem_map.mpr ⟨uv.1, (mem_of_mem_zip_tail huv).1, hc1⟩)
      apply le_trans (min_le_left _ _)
      have hlen_r : ((L + 2 * H : ℕ) : ℝ) ≤ ((p.zip p.tail).length : ℝ) := Nat.cast_le.mpr hlen
      have hhigh_r : (I1.card : ℝ) ≤
          (((p.zip p.tail).filter fun uv => ωT (s(uv.1, uv.2))).length : ℝ) := Nat.cast_le.mpr hhigh
      nlinarith
  · by_cases hHneg : -(H : ℤ) ∈ l1
    · have hsum1 : 2 * H ≤ ((p.zip p.tail).map fun uv =>
          (uv.1.val ⟨1, by omega⟩ - uv.2.val ⟨1, by omega⟩).natAbs).sum := by
        have h := int_step_sum_split hl1_head hl1_last hHneg
        simp only [l1, zip_tail_map_proj, List.map_map] at h
        have h2h : ((0 : ℤ) - -(H : ℤ)).natAbs + (-(H : ℤ) - 0).natAbs = 2 * H := by omega
        dsimp only [Function.comp_def] at h
        rw [h2h] at h
        exact h
      have hlen : L + 2 * H ≤ (p.zip p.tail).length := by omega
      have hhigh : I2.card ≤ ((p.zip p.tail).filter fun uv => ωT (s(uv.1, uv.2))).length := by
        apply path_high_ge_card hd p ωT I2
        intro i hiI
        have hiL := hI2L i hiI
        obtain ⟨uv, huv, hu0, hw0⟩ := discrete_ivt hd hphead hplast hpchain
          (z := (i : ℤ)) (by simp [mkPt_coord0]) (by simp [mkPt_coord0]; omega)
        refine ⟨uv, huv, hu0, ?_⟩
        by_cases he : s(uv.1, uv.2) = hEdge hd H L hHn hLn (-1) rfl i hiL
        · rw [he]; exact hω_I2 i hiL hiI
        · apply hω_out
          intro hmem
          rcases laneEdges_ne0 hd H L hHn hLn hmem (by omega) with
            ⟨_, _, _, hc1⟩ | ⟨j, hj, heq, _⟩
          · exact hHpos (List.mem_map.mpr ⟨uv.1, (mem_of_mem_zip_tail huv).1, hc1⟩)
          · have hji : j = i := by
              unfold hEdge at heq; rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
              · have c1 := congrArg (fun q : Box d n => q.val ⟨0, by omega⟩) h1
                simp only [mkPt_coord0] at c1; omega
              · have c1 := congrArg (fun q : Box d n => q.val ⟨0, by omega⟩) h1
                have c2 := congrArg (fun q : Box d n => q.val ⟨0, by omega⟩) h2
                simp only [mkPt_coord0] at c1 c2; omega
            subst hji; exact he heq
      apply le_trans (min_le_right _ _)
      have hlen_r : ((L + 2 * H : ℕ) : ℝ) ≤ ((p.zip p.tail).length : ℝ) := Nat.cast_le.mpr hlen
      have hhigh_r : (I2.card : ℝ) ≤
          (((p.zip p.tail).filter fun uv => ωT (s(uv.1, uv.2))).length : ℝ) := Nat.cast_le.mpr hhigh
      nlinarith
    · have hhigh : L ≤ ((p.zip p.tail).filter fun uv => ωT (s(uv.1, uv.2))).length := by
        have := path_high_ge_card hd p ωT (Finset.range L) (by
          intro i hi
          rw [Finset.mem_range] at hi
          obtain ⟨uv, huv, hu0, hw0⟩ := discrete_ivt hd hphead hplast hpchain
            (z := (i : ℤ)) (by simp [mkPt_coord0]) (by simp [mkPt_coord0]; omega)
          refine ⟨uv, huv, hu0, hω_out _ ?_⟩
          intro hmem
          rcases laneEdges_ne0 hd H L hHn hLn hmem (by omega) with
            ⟨_, _, _, hc1⟩ | ⟨_, _, _, hc1⟩
          · exact hHpos (List.mem_map.mpr ⟨uv.1, (mem_of_mem_zip_tail huv).1, hc1⟩)
          · exact hHneg (List.mem_map.mpr ⟨uv.1, (mem_of_mem_zip_tail huv).1, hc1⟩))
        simpa using this
      have hlen_ge_high : ((p.zip p.tail).filter fun uv => ωT (s(uv.1, uv.2))).length ≤
          (p.zip p.tail).length := List.length_filter_le _ _
      have hhigh_r : (L : ℝ) ≤
          (((p.zip p.tail).filter fun uv => ωT (s(uv.1, uv.2))).length : ℝ) := Nat.cast_le.mpr hhigh
      have hlen_r : (((p.zip p.tail).filter fun uv => ωT (s(uv.1, uv.2))).length : ℝ) ≤
          ((p.zip p.tail).length : ℝ) := Nat.cast_le.mpr hlen_ge_high
      have hgt : ((L + 2 * H : ℕ) : ℝ) * a + ((k + 2 : ℕ) : ℝ) * (b - a) <
          a * (L : ℝ) + (b - a) * (L : ℝ) := by
        push_cast at hLb ⊢; linarith
      linarith [htgt_bound, mul_le_mul_of_nonneg_left (le_trans hhigh_r hlen_r) ha.le,
        mul_le_mul_of_nonneg_left hhigh_r hba.le]

/-! ### Part 5: Main Two-Lane Theorem & Final Assembly -/

private lemma two_lane_normalized {d k : ℕ} (hd : 3 ≤ d) (hk : 2 ≤ k) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (m1 m2 b1 : ℕ) (hm : m1 + m2 = k) (hb1 : b1 ≤ 1) :
    (Gval m1 m2 (b1 : ℤ) : ℝ) ∈ normalizedValues d k a b := by
  classical
  have hba : 0 < b - a := sub_pos.mpr hab
  obtain ⟨H0, hH0⟩ := exists_nat_gt (((k + 2 : ℕ) : ℝ) * (b - a) / (2 * a))
  let H : ℕ := max 1 H0
  have hH1 : 1 ≤ H := le_max_left 1 H0
  have hHa : ((k + 2 : ℕ) : ℝ) * (b - a) < 2 * (H : ℝ) * a := by
    have hlt := lt_of_lt_of_le hH0 (Nat.cast_le.mpr (le_max_right 1 H0))
    have := (div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * a)).mp hlt
    linarith
  obtain ⟨L0, hL0⟩ := exists_nat_gt
    ((2 * (H : ℝ) * a + ((k + 2 : ℕ) : ℝ) * (b - a)) / (b - a))
  let L : ℕ := max (k + 2) L0
  have hLk : k + 2 ≤ L := le_max_left (k + 2) L0
  have hLb : 2 * (H : ℝ) * a + ((k + 2 : ℕ) : ℝ) * (b - a) < (L : ℝ) * (b - a) :=
    (div_lt_iff₀ hba).mp (lt_of_lt_of_le hL0 (Nat.cast_le.mpr (le_max_right (k + 2) L0)))
  let n : ℕ := max H L + 1
  have hn_pos : 0 < n := by omega
  have hHn : H ≤ 2 * n := by omega
  have hLn : L ≤ 2 * n := by omega
  let x : Box d n := mkPt hd 0 0 (by simp) (by simp)
  let y : Box d n := mkPt hd (L : ℤ) 0 (by rw [Int.natAbs_natCast]; exact hLn) (by simp)
  have hxy : x ≠ y := by
    intro h
    have := congrArg (fun p : Box d n => p.val ⟨0, by omega⟩) h
    simp only [x, y, mkPt_coord0] at this; omega
  let C1 : Finset (Edge d n) :=
    (Finset.range m1).attach.image fun i =>
      hEdge hd H L hHn hLn 1 rfl i.val (by have := Finset.mem_range.mp i.property; omega)
  let C2 : Finset (Edge d n) :=
    (Finset.range m2).attach.image fun i =>
      hEdge hd H L hHn hLn (-1) rfl i.val (by have := Finset.mem_range.mp i.property; omega)
  let B1 : Finset (Edge d n) :=
    if b1 = 1 then insert (hEdge hd H L hHn hLn 1 rfl m1 (by omega)) ∅ else ∅
  let S : Finset (Edge d n) := C1 ∪ C2
  have hC1_mem : ∀ e, e ∈ C1 ↔ ∃ i, ∃ hi : i < m1, e = hEdge hd H L hHn hLn 1 rfl i (by omega) := by
    intro e
    simp only [C1, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
    exact ⟨fun ⟨i, hi, h⟩ => ⟨i, hi, h.symm⟩, fun ⟨i, hi, h⟩ => ⟨i, hi, h.symm⟩⟩
  have hC2_mem : ∀ e, e ∈ C2 ↔ ∃ i, ∃ hi : i < m2, e = hEdge hd H L hHn hLn (-1) rfl i (by omega) := by
    intro e
    simp only [C2, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
    exact ⟨fun ⟨i, hi, h⟩ => ⟨i, hi, h.symm⟩, fun ⟨i, hi, h⟩ => ⟨i, hi, h.symm⟩⟩
  have hC1_card : C1.card = m1 := by
    rw [Finset.card_image_of_injective _ (fun i j h =>
      Subtype.ext (hEdge_eq hd H L hH1 hHn hLn rfl rfl _ _ h).2)]
    simp
  have hC2_card : C2.card = m2 := by
    rw [Finset.card_image_of_injective _ (fun i j h =>
      Subtype.ext (hEdge_eq hd H L hH1 hHn hLn rfl rfl _ _ h).2)]
    simp
  have hdisj : Disjoint C1 C2 := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rw [hC1_mem] at h1; rw [hC2_mem] at h2
    rcases h1 with ⟨i1, _, rfl⟩; rcases h2 with ⟨i2, _, heq⟩
    have := (hEdge_eq hd H L hH1 hHn hLn rfl rfl _ _ heq).1; omega
  have hS_card : S.card = k := by
    rw [Finset.card_union_of_disjoint hdisj, hC1_card, hC2_card, hm]
  have hS_grid : ∀ e ∈ S, isGridEdge e := by
    intro e he
    simp only [S, Finset.mem_union, hC1_mem, hC2_mem] at he
    rcases he with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩
    · exact hEdge_grid hd H L hHn hLn 1 rfl i _
    · exact hEdge_grid hd H L hHn hLn (-1) rfl i _
  have hB1_not_S : ∀ e ∈ B1, e ∉ S := by
    intro e he hSmem
    dsimp only [B1] at he
    split_ifs at he with hb
    · simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at he; subst he
      simp only [S, Finset.mem_union, hC1_mem, hC2_mem] at hSmem
      rcases hSmem with ⟨i, hi, heq⟩ | ⟨i, _, heq⟩
      · have := (hEdge_eq hd H L hH1 hHn hLn rfl rfl _ _ heq).2; omega
      · have := (hEdge_eq hd H L hH1 hHn hLn rfl rfl _ _ heq).1; omega
    · simp at he
  have hS_sub_lane : S ⊆ laneEdges hd H L hHn hLn := by
    intro e he
    simp only [S, Finset.mem_union, hC1_mem, hC2_mem] at he
    unfold laneEdges
    rcases he with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · apply Finset.mem_union_left
      rw [List.mem_toFinset, lane, range_map_zip_tail, List.map_map, List.mem_map]
      exact ⟨H + i, List.mem_range.mpr (by omega), hEdge_step hd H L hHn hLn 1 rfl i (by omega)⟩
    · apply Finset.mem_union_right
      rw [List.mem_toFinset, lane, range_map_zip_tail, List.map_map, List.mem_map]
      exact ⟨H + i, List.mem_range.mpr (by omega), hEdge_step hd H L hHn hLn (-1) rfl i (by omega)⟩
  let ω : Edge d n → Bool := fun e => decide (e ∉ laneEdges hd H L hHn hLn ∨ e ∈ B1)
  have hPT : ∀ T ∈ S.powerset,
      passageTime a b (fun e => if e ∈ S then decide (e ∈ T) else ω e) x y =
        ((L + 2 * H : ℕ) : ℝ) * a +
          (b - a) * (min (((T ∩ C1).card : ℤ) + (b1 : ℤ)) ((T ∩ C2).card : ℤ) : ℤ) := by
    intro T _
    let ωT : Edge d n → Bool := fun e => if e ∈ S then decide (e ∈ T) else ω e
    let I1 : Finset ℕ :=
      ((Finset.range m1).filter fun i =>
        ∃ hi : i < m1, hEdge hd H L hHn hLn 1 rfl i (by omega) ∈ T) ∪
      (if b1 = 1 then insert m1 ∅ else ∅)
    let I2 : Finset ℕ :=
      (Finset.range m2).filter fun i =>
        ∃ hi : i < m2, hEdge hd H L hHn hLn (-1) rfl i (by omega) ∈ T
    have hI1_card : I1.card = (T ∩ C1).card + b1 := by
      have hdisjI : Disjoint
          ((Finset.range m1).filter fun i => ∃ hi : i < m1, hEdge hd H L hHn hLn 1 rfl i (by omega) ∈ T)
          (if b1 = 1 then insert m1 ∅ else ∅) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        rw [Finset.mem_filter, Finset.mem_range] at hi1
        split_ifs at hi2
        · simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hi2; omega
        · simp at hi2
      rw [Finset.card_union_of_disjoint hdisjI]
      have hc1 : ((Finset.range m1).filter fun i =>
          ∃ hi : i < m1, hEdge hd H L hHn hLn 1 rfl i (by omega) ∈ T).card = (T ∩ C1).card := by
        have himg : T ∩ C1 = (((Finset.range m1).filter fun i =>
            ∃ hi : i < m1, hEdge hd H L hHn hLn 1 rfl i (by omega) ∈ T).attach).image
            (fun i => hEdge hd H L hHn hLn 1 rfl i.val (by
              have := (Finset.mem_filter.mp i.property).1; rw [Finset.mem_range] at this; omega)) := by
          ext e
          simp only [Finset.mem_inter, hC1_mem, Finset.mem_image, Finset.mem_attach, true_and,
            Subtype.exists, Finset.mem_filter, Finset.mem_range]
          exact ⟨fun ⟨heT, i, hi, heq⟩ => ⟨i, ⟨hi, hi, heq ▸ heT⟩, heq.symm⟩,
            fun ⟨i, ⟨hi, _, heT⟩, heq⟩ => ⟨heq ▸ heT, i, hi, heq.symm⟩⟩
        rw [himg, Finset.card_image_of_injective _ (fun i j h =>
          Subtype.ext (hEdge_eq hd H L hH1 hHn hLn rfl rfl _ _ h).2)]
        simp
      have hc2 : (if b1 = 1 then insert m1 ∅ else (∅ : Finset ℕ)).card = b1 := by
        split_ifs with hb
        · rw [hb, Finset.card_insert_of_notMem (Finset.notMem_empty _), Finset.card_empty]
        · rw [Finset.card_empty]; omega
      rw [hc1, hc2]
    have hI2_card : I2.card = (T ∩ C2).card := by
      have himg : T ∩ C2 = I2.attach.image
          (fun i => hEdge hd H L hHn hLn (-1) rfl i.val (by
            have := (Finset.mem_filter.mp i.property).1; rw [Finset.mem_range] at this; omega)) := by
        ext e
        simp only [Finset.mem_inter, hC2_mem, Finset.mem_image, Finset.mem_attach, true_and,
          Subtype.exists, I2, Finset.mem_filter, Finset.mem_range]
        exact ⟨fun ⟨heT, i, hi, heq⟩ => ⟨i, ⟨hi, hi, heq ▸ heT⟩, heq.symm⟩,
          fun ⟨i, ⟨hi, _, heT⟩, heq⟩ => ⟨heq ▸ heT, i, hi, heq.symm⟩⟩
      rw [himg, Finset.card_image_of_injective _ (fun i j h =>
        Subtype.ext (hEdge_eq hd H L hH1 hHn hLn rfl rfl _ _ h).2)]
      simp
    have hI1L : ∀ i ∈ I1, i < L := by
      intro i hi; dsimp only [I1] at hi; rw [Finset.mem_union] at hi
      rcases hi with h1 | h2
      · rw [Finset.mem_filter, Finset.mem_range] at h1; omega
      · split_ifs at h2
        · simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at h2; omega
        · simp at h2
    have hI2L : ∀ i ∈ I2, i < L := by
      intro i hi; rw [Finset.mem_filter, Finset.mem_range] at hi; omega
    have hω_out : ∀ e, e ∉ laneEdges hd H L hHn hLn → ωT e = true := by
      intro e he
      have hnotS : e ∉ S := fun h => he (hS_sub_lane h)
      dsimp only [ωT]; rw [if_neg hnotS]; simp [ω, he]
    have hω_I1 : ∀ i (hi : i < L), i ∈ I1 → ωT (hEdge hd H L hHn hLn 1 rfl i hi) = true := by
      intro i hi hiI
      dsimp only [I1] at hiI; rw [Finset.mem_union] at hiI
      rcases hiI with h1 | h2
      · rw [Finset.mem_filter, Finset.mem_range] at h1
        rcases h1 with ⟨him1, _, heT⟩
        have hinS : hEdge hd H L hHn hLn 1 rfl i hi ∈ S :=
          Finset.mem_union_left _ ((hC1_mem _).mpr ⟨i, him1, rfl⟩)
        dsimp only [ωT]; rw [if_pos hinS, decide_eq_true_eq]; exact heT
      · split_ifs at h2 with hb
        · simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at h2; subst h2
          have hinB : hEdge hd H L hHn hLn 1 rfl i hi ∈ B1 := by simp [B1, hb]
          dsimp only [ωT]; rw [if_neg (hB1_not_S _ hinB)]; simp [ω, hinB]
        · simp at h2
    have hω_I2 : ∀ i (hi : i < L), i ∈ I2 → ωT (hEdge hd H L hHn hLn (-1) rfl i hi) = true := by
      intro i hi hiI
      rw [Finset.mem_filter, Finset.mem_range] at hiI
      rcases hiI with ⟨him2, _, heT⟩
      have hinS : hEdge hd H L hHn hLn (-1) rfl i hi ∈ S :=
        Finset.mem_union_right _ ((hC2_mem _).mpr ⟨i, him2, rfl⟩)
      dsimp only [ωT]; rw [if_pos hinS, decide_eq_true_eq]; exact heT
    have hcost1 := lane_cost_eq hd H L hH1 hHn hLn a b ωT 1 rfl I1 hI1L (by
      intro t ht
      have hin_lane : s(lanePt hd H L hHn hLn 1 rfl t, lanePt hd H L hHn hLn 1 rfl (t + 1)) ∈
          laneEdges hd H L hHn hLn := by
        unfold laneEdges; apply Finset.mem_union_left
        rw [List.mem_toFinset, lane, range_map_zip_tail, List.map_map, List.mem_map]
        exact ⟨t, List.mem_range.mpr ht, rfl⟩
      constructor
      · intro hP
        dsimp only [ωT] at hP
        by_cases hSmem : s(lanePt hd H L hHn hLn 1 rfl t, lanePt hd H L hHn hLn 1 rfl (t + 1)) ∈ S
        · simp only [hSmem, ↓reduceIte, decide_eq_true_eq] at hP
          simp only [S, Finset.mem_union, hC1_mem, hC2_mem] at hSmem
          rcases hSmem with ⟨i, hi, heq⟩ | ⟨i, _, heq⟩
          · obtain ⟨_, hteq⟩ := laneStep_eq_hEdge hd H L hH1 hHn hLn rfl rfl ht (by omega) heq
            refine ⟨i, Finset.mem_union_left _ ?_, hteq⟩
            rw [Finset.mem_filter, Finset.mem_range]; exact ⟨hi, hi, heq ▸ hP⟩
          · have := (laneStep_eq_hEdge hd H L hH1 hHn hLn rfl rfl ht (by omega) heq).1; omega
        · simp only [hSmem, ↓reduceIte, ω, decide_eq_true_eq, hin_lane, not_true_eq_false,
            false_or] at hP
          dsimp only [B1] at hP
          split_ifs at hP with hb
          · simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hP
            obtain ⟨_, hteq⟩ := laneStep_eq_hEdge hd H L hH1 hHn hLn rfl rfl ht (by omega) hP
            exact ⟨m1, Finset.mem_union_right _ (by simp [hb]), hteq⟩
          · simp at hP
      · rintro ⟨i, hiI, rfl⟩
        rw [hEdge_step hd H L hHn hLn 1 rfl i (hI1L i hiI)]
        exact hω_I1 i (hI1L i hiI) hiI)
    have hcost2 := lane_cost_eq hd H L hH1 hHn hLn a b ωT (-1) rfl I2 hI2L (by
      intro t ht
      have hin_lane : s(lanePt hd H L hHn hLn (-1) rfl t, lanePt hd H L hHn hLn (-1) rfl (t + 1)) ∈
          laneEdges hd H L hHn hLn := by
        unfold laneEdges; apply Finset.mem_union_right
        rw [List.mem_toFinset, lane, range_map_zip_tail, List.map_map, List.mem_map]
        exact ⟨t, List.mem_range.mpr ht, rfl⟩
      constructor
      · intro hP
        dsimp only [ωT] at hP
        by_cases hSmem : s(lanePt hd H L hHn hLn (-1) rfl t, lanePt hd H L hHn hLn (-1) rfl (t + 1)) ∈ S
        · simp only [hSmem, ↓reduceIte, decide_eq_true_eq] at hP
          simp only [S, Finset.mem_union, hC1_mem, hC2_mem] at hSmem
          rcases hSmem with ⟨i, _, heq⟩ | ⟨i, hi, heq⟩
          · have := (laneStep_eq_hEdge hd H L hH1 hHn hLn rfl rfl ht (by omega) heq).1; omega
          · obtain ⟨_, hteq⟩ := laneStep_eq_hEdge hd H L hH1 hHn hLn rfl rfl ht (by omega) heq
            refine ⟨i, ?_, hteq⟩
            rw [Finset.mem_filter, Finset.mem_range]; exact ⟨hi, hi, heq ▸ hP⟩
        · simp only [hSmem, ↓reduceIte, ω, decide_eq_true_eq, hin_lane, not_true_eq_false,
            false_or] at hP
          dsimp only [B1] at hP
          split_ifs at hP with hb
          · simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hP
            have := (laneStep_eq_hEdge hd H L hH1 hHn hLn rfl rfl ht (by omega) hP).1; omega
          · simp at hP
      · rintro ⟨i, hiI, rfl⟩
        rw [hEdge_step hd H L hHn hLn (-1) rfl i (hI2L i hiI)]
        exact hω_I2 i (hI2L i hiI) hiI)
    have hI1k : I1.card ≤ k + 2 := by
      have := Finset.card_le_card (Finset.inter_subset_right : T ∩ C1 ⊆ C1)
      omega
    have htgt_eq : ((L + 2 * H : ℕ) : ℝ) * a +
        (b - a) * (min (((T ∩ C1).card : ℤ) + (b1 : ℤ)) ((T ∩ C2).card : ℤ) : ℤ) =
        min (((L + 2 * H : ℕ) : ℝ) * a + (b - a) * (I1.card : ℝ))
            (((L + 2 * H : ℕ) : ℝ) * a + (b - a) * (I2.card : ℝ)) := by
      rw [hI1_card, hI2_card]
      by_cases hle : (T ∩ C1).card + b1 ≤ (T ∩ C2).card
      · have h1 : min (((T ∩ C1).card : ℤ) + (b1 : ℤ)) ((T ∩ C2).card : ℤ) =
            ((T ∩ C1).card : ℤ) + (b1 : ℤ) := min_eq_left (by omega)
        have h2 : (((T ∩ C1).card + b1 : ℕ) : ℝ) ≤ ((T ∩ C2).card : ℝ) := Nat.cast_le.mpr hle
        rw [h1, min_eq_left (by nlinarith)]; push_cast; ring
      · have h1 : min (((T ∩ C1).card : ℤ) + (b1 : ℤ)) ((T ∩ C2).card : ℤ) =
            ((T ∩ C2).card : ℤ) := min_eq_right (by omega)
        have h2 : ((T ∩ C2).card : ℝ) ≤ (((T ∩ C1).card + b1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
        rw [h1, min_eq_right (by nlinarith)]; push_cast; ring
    unfold passageTime
    rw [htgt_eq]
    have hmem1 : ((L + 2 * H : ℕ) : ℝ) * a + (b - a) * (I1.card : ℝ) ∈
        {t : ℝ | ∃ p : List (Box d n), p.head? = some x ∧ p.getLast? = some y ∧
          p.Nodup ∧ p.IsChain adjacent ∧
          t = ((p.zip p.tail).map fun uv => if ωT (s(uv.1, uv.2)) then b else a).sum} :=
      ⟨lane hd H L hHn hLn 1 rfl, lane_head hd H L hHn hLn 1 rfl,
        lane_last hd H L hH1 (by omega) hHn hLn 1 rfl,
        lane_nodup hd H L hH1 (by omega) hHn hLn 1 rfl,
        lane_chain hd H L hHn hLn 1 rfl, hcost1.symm⟩
    have hmem2 : ((L + 2 * H : ℕ) : ℝ) * a + (b - a) * (I2.card : ℝ) ∈
        {t : ℝ | ∃ p : List (Box d n), p.head? = some x ∧ p.getLast? = some y ∧
          p.Nodup ∧ p.IsChain adjacent ∧
          t = ((p.zip p.tail).map fun uv => if ωT (s(uv.1, uv.2)) then b else a).sum} :=
      ⟨lane hd H L hHn hLn (-1) rfl, lane_head hd H L hHn hLn (-1) rfl,
        lane_last hd H L hH1 (by omega) hHn hLn (-1) rfl,
        lane_nodup hd H L hH1 (by omega) hHn hLn (-1) rfl,
        lane_chain hd H L hHn hLn (-1) rfl, hcost2.symm⟩
    have hlower : ∀ t ∈ {t : ℝ | ∃ p : List (Box d n), p.head? = some x ∧ p.getLast? = some y ∧
        p.Nodup ∧ p.IsChain adjacent ∧
        t = ((p.zip p.tail).map fun uv => if ωT (s(uv.1, uv.2)) then b else a).sum},
        min (((L + 2 * H : ℕ) : ℝ) * a + (b - a) * (I1.card : ℝ))
            (((L + 2 * H : ℕ) : ℝ) * a + (b - a) * (I2.card : ℝ)) ≤ t := by
      rintro t ⟨p, hphead, hplast, _, hpchain, rfl⟩
      exact path_cost_lower hd hH1 hLk hHn hLn ha hab hHa hLb ωT I1 I2 hI1L hI2L hI1k
        hω_out hω_I1 hω_I2 p hphead hplast hpchain
    exact le_antisymm
      (le_min (csInf_le ⟨_, hlower⟩ hmem1) (csInf_le ⟨_, hlower⟩ hmem2))
      (le_csInf ⟨_, hmem1⟩ hlower)
  refine ⟨n, x, y, S, ω, hn_pos, hxy, hS_card, hS_grid, ?_⟩
  unfold mixedDifference
  have hsum_rw : (∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) *
      passageTime a b (fun e => if e ∈ S then decide (e ∈ T) else ω e) x y) =
      (∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * (((L + 2 * H : ℕ) : ℝ) * a)) +
      (b - a) * (∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) *
        ((min (((T ∩ C1).card : ℤ) + (b1 : ℤ)) ((T ∩ C2).card : ℤ) : ℤ) : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro T hT; rw [hPT T hT]; ring
  rw [hsum_rw]
  have hconst_zero : (∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * (((L + 2 * H : ℕ) : ℝ) * a)) = 0 := by
    rw [← Finset.sum_mul, sum_powerset_neg_one_real S (Finset.card_pos.mp (by omega)), zero_mul]
  rw [hconst_zero, zero_add, mul_div_cancel_left₀ _ hba.ne']
  have hG_real : (∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) *
      ((min (((T ∩ C1).card : ℤ) + (b1 : ℤ)) ((T ∩ C2).card : ℤ) : ℤ) : ℝ)) =
      ((G C1 C2 (b1 : ℤ) : ℤ) : ℝ) := by
    rw [show S = C1 ∪ C2 from rfl, sum_powerset_union C1 hdisj]
    unfold G
    push_cast
    apply Finset.sum_congr rfl
    intro X hX
    apply Finset.sum_congr rfl
    intro Y hY
    have hXsub : X ⊆ C1 := Finset.mem_powerset.mp hX
    have hYsub : Y ⊆ C2 := Finset.mem_powerset.mp hY
    have hXYdisj : Disjoint X Y := Disjoint.mono hXsub hYsub hdisj
    have hcard_union : (X ∪ Y).card = X.card + Y.card := Finset.card_union_of_disjoint hXYdisj
    have hS_union : (C1 ∪ C2).card = C1.card + C2.card := Finset.card_union_of_disjoint hdisj
    have hle1 : X.card ≤ C1.card := Finset.card_le_card hXsub
    have hle2 : Y.card ≤ C2.card := Finset.card_le_card hYsub
    have hsub_eq : (C1 ∪ C2).card - (X ∪ Y).card = C1.card - X.card + (C2.card - Y.card) := by
      rw [hS_union, hcard_union]; omega
    have hinter1 : (X ∪ Y) ∩ C1 = X := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hXsub,
        Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hYsub hdisj.symm),
        Finset.union_empty]
    have hinter2 : (X ∪ Y) ∩ C2 = Y := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hYsub,
        Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hXsub hdisj),
        Finset.empty_union]
    rw [hsub_eq, hinter1, hinter2]
  rw [hG_real, G_eq_Gval (k - 2) C1 C2 (by rw [hC1_card, hC2_card]; omega), hC1_card, hC2_card]

theorem OMA.solution : OMA.R_arxiv_2504_08938_R1.H2 := by
  apply model_bridge
  intro d hd k hk a b ha hab
  dsimp only
  by_cases hodd : k % 2 = 1
  · constructor
    · have h := two_lane_normalized hd hk ha hab ((k - 1) / 2) ((k + 1) / 2) 1 (by omega) (by omega)
      have hval : Gval ((k - 1) / 2) ((k + 1) / 2) 1 = ((k - 2).choose ((k - 1) / 2) : ℤ) := by
        unfold Gval
        have hcond : 1 - (((k - 1) / 2 : ℕ) : ℤ) ≤ 1 ∧ (1 : ℤ) ≤ (((k + 1) / 2 : ℕ) : ℤ) - 1 := by omega
        rw [if_pos hcond]
        have hr : ((((k - 1) / 2 : ℕ) : ℤ) + 1 - 1).toNat = (k - 1) / 2 := by omega
        have hm : (k - 1) / 2 + (k + 1) / 2 - 2 = k - 2 := by omega
        have heven : Even ((k - 1) / 2 + (k + 1) / 2 + 1) := by
          refine ⟨(k + 1) / 2, ?_⟩; omega
        rw [hr, hm, heven.neg_one_pow, one_mul]
      simpa [hval] using h
    · have h := two_lane_normalized hd hk ha hab ((k + 1) / 2) ((k - 1) / 2) 0 (by omega) (by omega)
      have hval : Gval ((k + 1) / 2) ((k - 1) / 2) 0 = -((k - 2).choose ((k - 1) / 2) : ℤ) := by
        unfold Gval
        have hcond : 1 - (((k + 1) / 2 : ℕ) : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ (((k - 1) / 2 : ℕ) : ℤ) - 1 := by omega
        rw [if_pos hcond]
        have hr : ((((k + 1) / 2 : ℕ) : ℤ) + 0 - 1).toNat = (k - 1) / 2 := by omega
        have hm : (k + 1) / 2 + (k - 1) / 2 - 2 = k - 2 := by omega
        have hodd_exp : Odd ((k - 1) / 2 + (k - 1) / 2 + 1) := by
          refine ⟨(k - 1) / 2, ?_⟩; omega
        rw [hr, hm, hodd_exp.neg_one_pow, neg_one_mul]
      simpa [hval] using h
  · constructor
    · have h := two_lane_normalized hd hk ha hab (k / 2) (k / 2) 0 (by omega) (by omega)
      have hval : Gval (k / 2) (k / 2) 0 = ((k - 2).choose ((k - 1) / 2) : ℤ) := by
        unfold Gval
        have hcond : 1 - ((k / 2 : ℕ) : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ ((k / 2 : ℕ) : ℤ) - 1 := by omega
        rw [if_pos hcond]
        have hr : (((k / 2 : ℕ) : ℤ) + 0 - 1).toNat = (k - 1) / 2 := by omega
        have hm : k / 2 + k / 2 - 2 = k - 2 := by omega
        have heven : Even ((k - 1) / 2 + k / 2 + 1) := by
          refine ⟨k / 2, ?_⟩; omega
        rw [hr, hm, heven.neg_one_pow, one_mul]
      simpa [hval] using h
    · have h := two_lane_normalized hd hk ha hab (k / 2 - 1) (k / 2 + 1) 1 (by omega) (by omega)
      have hval : Gval (k / 2 - 1) (k / 2 + 1) 1 = -((k - 2).choose ((k - 1) / 2) : ℤ) := by
        unfold Gval
        have hcond : 1 - ((k / 2 - 1 : ℕ) : ℤ) ≤ 1 ∧ (1 : ℤ) ≤ ((k / 2 + 1 : ℕ) : ℤ) - 1 := by omega
        rw [if_pos hcond]
        have hr : (((k / 2 - 1 : ℕ) : ℤ) + 1 - 1).toNat = (k - 1) / 2 := by omega
        have hm : (k / 2 - 1) + (k / 2 + 1) - 2 = k - 2 := by omega
        have hodd_exp : Odd ((k - 1) / 2 + (k / 2 + 1) + 1) := by
          refine ⟨k / 2, ?_⟩; omega
        rw [hr, hm, hodd_exp.neg_one_pow, neg_one_mul]
      simpa [hval] using h
