import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R4_H2_R4

theorem L1 : ∀ {α β : Type} (A : Finset α) (D : Finset β) (r : α → β → Prop) [DecidableRel r], A.sum (fun a => (D.filter (fun b => r a b)).card) = D.sum (fun b => (A.filter (fun a => r a b)).card) := by
  intro α β A D r hr
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_comm

theorem L2 : ∀ {α β : Type} (A : Finset α) (D : Finset β)
    (r : α → β → Prop) [DecidableRel r] (m n : ℕ),
    (∀ a ∈ A, m ≤ (D.filter (fun b => r a b)).card) →
    (∀ b ∈ D, (A.filter (fun a => r a b)).card ≤ n) →
    m * A.card ≤ n * D.card := by
  intro α β A D r inst m n hm hn
  have h : A.sum (fun _ => m) ≤ D.sum (fun _ => n) := by
    calc
      A.sum (fun _ => m) ≤ A.sum (fun a => (D.filter (fun b => r a b)).card) :=
        Finset.sum_le_sum (fun a ha => hm a ha)
      _ = D.sum (fun b => (A.filter (fun a => r a b)).card) := L1 A D r
      _ ≤ D.sum (fun _ => n) :=
        Finset.sum_le_sum (fun b hb => hn b hb)
  simpa [Finset.sum_const, nsmul_eq_mul, Nat.mul_comm] using h

theorem L3 : ∀ {α β : Type} [DecidableEq α] (B : Finset α) (f : α → α → β) (hcomm : ∀ a b : α, f a b = f b a) (r : β → Prop) [DecidablePred r] (a b c d : α), a ∈ B → b ∈ B → c ∈ B → d ∈ B → a ≠ b → c ≠ d → f a b ≠ f c d → r (f a b) → r (f c d) → 4 ≤ (B.offDiag.filter (fun q => r (f q.1 q.2))).card := by
  intro α β _ B f hcomm r _ a b c d ha hb hc hd hab hcd hf hrab hrcd
  have h12 : (a, b) ≠ (b, a) := by
    intro h
    exact hab (congrArg Prod.fst h)
  have h13 : (a, b) ≠ (c, d) := by
    intro h
    exact hf (congrArg (fun q : α × α => f q.1 q.2) h)
  have h14 : (a, b) ≠ (d, c) := by
    intro h
    have he : f a b = f d c := congrArg (fun q : α × α => f q.1 q.2) h
    exact hf (he.trans (hcomm d c))
  have h23 : (b, a) ≠ (c, d) := by
    intro h
    have he : f b a = f c d := congrArg (fun q : α × α => f q.1 q.2) h
    exact hf ((hcomm a b).trans he)
  have h24 : (b, a) ≠ (d, c) := by
    intro h
    have he : f b a = f d c := congrArg (fun q : α × α => f q.1 q.2) h
    exact hf ((hcomm a b).trans (he.trans (hcomm d c)))
  have h34 : (c, d) ≠ (d, c) := by
    intro h
    exact hcd (congrArg Prod.fst h)
  let S : Finset (α × α) := {(a, b), (b, a), (c, d), (d, c)}
  have hn1 : (a, b) ∉ ({(b, a), (c, d), (d, c)} : Finset (α × α)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact fun h => h.elim h12 (fun h' => h'.elim h13 h14)
  have hn2 : (b, a) ∉ ({(c, d), (d, c)} : Finset (α × α)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact fun h => h.elim h23 h24
  have hn3 : (c, d) ∉ ({(d, c)} : Finset (α × α)) := by
    simpa only [Finset.mem_singleton] using h34
  have hcard : S.card = 4 := by
    change ({(a, b), (b, a), (c, d), (d, c)} : Finset (α × α)).card = 4
    rw [Finset.card_insert_of_notMem hn1, Finset.card_insert_of_notMem hn2,
      Finset.card_insert_of_notMem hn3, Finset.card_singleton]
  have hmem (x y : α) (hx : x ∈ B) (hy : y ∈ B) (hxy : x ≠ y)
      (hr : r (f x y)) : (x, y) ∈ B.offDiag.filter (fun q => r (f q.1 q.2)) := by
    exact Finset.mem_filter.mpr ⟨by simp [Finset.mem_offDiag, hx, hy, hxy], hr⟩
  have hsub : S ⊆ B.offDiag.filter (fun q => r (f q.1 q.2)) := by
    intro q hq
    change q ∈ ({(a, b), (b, a), (c, d), (d, c)} : Finset (α × α)) at hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact hmem a b ha hb hab hrab
    · exact hmem b a hb ha (Ne.symm hab) (by simpa only [hcomm b a] using hrab)
    · exact hmem c d hc hd hcd hrcd
    · exact hmem d c hd hc (Ne.symm hcd) (by simpa only [hcomm d c] using hrcd)
  calc
    4 = S.card := hcard.symm
    _ ≤ (B.offDiag.filter (fun q => r (f q.1 q.2))).card := Finset.card_le_card hsub

theorem L4 : ∀ {α : Type} [DecidableEq α] (B : Finset α), B.offDiag.card = B.card * (B.card - 1) := by
  intro α _ B
  first
  | simp only [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one, pow_two]
    done
  | simp only [Finset.card_offDiag, Nat.mul_sub_left_distrib, mul_one, pow_two]
    done
  | exact?
  | rw [Nat.mul_sub_left_distrib, mul_one]
    exact?

theorem L5 : ∀ {α β : Type} [DecidableEq α] (B U : Finset α) (f : α → α → β) (r : α → β → Prop) [DecidableRel r], (∀ a b : α, f a b = f b a) → (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (U.filter (fun p => r p (f a b))).card ≤ 2) → (∀ p ∈ U, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B, a ≠ b ∧ c ≠ d ∧ f a b ≠ f c d ∧ r p (f a b) ∧ r p (f c d)) → 2 * U.card ≤ B.card * (B.card - 1) := by
  intro α β hEq B U f r hr hcomm hcap hwitness
  have hcount : 4 * U.card ≤ 2 * B.offDiag.card := by
    refine @L2 α (α × α) U B.offDiag (fun p q => r p (f q.1 q.2))
      (fun p q => hr p (f q.1 q.2)) 4 2 ?_ ?_
    · intro p hp
      obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, hne, hpab, hpcd⟩ :=
        hwitness p hp
      exact @L3 α β hEq B f hcomm (r p) (hr p) a b c d
        ha hb hc hd hab hcd hne hpab hpcd
    · intro q hq
      obtain ⟨ha, hb, hab⟩ := Finset.mem_offDiag.mp hq
      exact hcap q.1 ha q.2 hb hab
  rw [L4 B] at hcount
  omega

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R4_H2_R4.H1 := by
  classical
  intro B U hcap hgen
  refine L5 B U (fun a b => affineSpan ℝ ({a, b} : Set _)) (fun p L => p ∈ L) ?_ hcap hgen
  intro a b
  rw [Set.pair_comm a b]
