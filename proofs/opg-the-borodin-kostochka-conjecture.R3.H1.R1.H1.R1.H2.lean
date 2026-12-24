import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H1_R1

namespace OrePotential

open scoped Classical

private noncomputable def count {α : Type} (p : α → Prop) : ℕ :=
  Nat.card {a // p a}

private noncomputable def pairs {α β : Type} (p : α → β → Prop) : ℕ :=
  count (fun ab : α × β => p ab.1 ab.2)

private theorem count_congr {α β : Type} (e : α ≃ β) {p : α → Prop} {q : β → Prop}
    (h : ∀ a, p a ↔ q (e a)) : count p = count q :=
  Nat.card_congr (e.subtypeEquiv h)

private theorem count_sum {α β : Type} [Finite α] [Finite β] (p : α ⊕ β → Prop) :
    count p = count (p ∘ Sum.inl) + count (p ∘ Sum.inr) := by
  unfold count
  rw [← Nat.card_sum]
  exact Nat.card_congr Equiv.subtypeSum

private theorem count_split {α : Type} [Finite α] (p q : α → Prop) :
    count p = count (fun a => p a ∧ q a) + count (fun a => p a ∧ ¬ q a) := by
  classical
  unfold count
  rw [← Nat.card_congr (Equiv.sumCompl (fun a : {a // p a} => q a)), Nat.card_sum]
  congr 1
  · exact Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter p q)
  · exact Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter p (fun a => ¬ q a))

private theorem count_empty {α : Type} {p : α → Prop} (h : ∀ a, ¬ p a) : count p = 0 := by
  have : IsEmpty {a // p a} := ⟨fun a => h a a.property⟩
  change Nat.card {a // p a} = 0
  rw [Nat.card_congr (Equiv.equivEmpty {a // p a}), Nat.card_eq_fintype_card, Fintype.card_empty]

private theorem count_positive {α : Type} [Finite α] {p : α → Prop} (h : ∃ a, p a) :
    0 < count p := by
  obtain ⟨a, ha⟩ := h
  exact Finite.card_pos_iff.mpr ⟨⟨a, ha⟩⟩

private theorem count_const {α : Type} (P : Prop) :
    count (fun _ : α => P) = if P then Nat.card α else 0 := by
  classical
  by_cases h : P
  · rw [if_pos h]
    exact Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => h))
  · rw [if_neg h]
    exact count_empty (fun _ => h)

private theorem pairs_left {α β γ : Type} [Finite α] [Finite β] [Finite γ] (p : α ⊕ β → γ → Prop) :
    pairs p = pairs (fun a c => p (.inl a) c) + pairs (fun b c => p (.inr b) c) := by
  unfold pairs
  let q : (α × γ) ⊕ (β × γ) → Prop := fun ab =>
    match ab with
    | .inl ac => p (.inl ac.1) ac.2
    | .inr bc => p (.inr bc.1) bc.2
  calc
    _ = count q := count_congr (Equiv.sumProdDistrib α β γ) (by
      rintro ⟨a | b, c⟩ <;> rfl)
    _ = _ := count_sum q

private theorem pairs_right {α β γ : Type} [Finite α] [Finite β] [Finite γ] (p : α → β ⊕ γ → Prop) :
    pairs p = pairs (fun a b => p a (.inl b)) + pairs (fun a c => p a (.inr c)) := by
  unfold pairs
  let q : (α × β) ⊕ (α × γ) → Prop := fun ab =>
    match ab with
    | .inl ab => p ab.1 (.inl ab.2)
    | .inr ac => p ac.1 (.inr ac.2)
  calc
    _ = count q := count_congr (Equiv.prodSumDistrib α β γ) (by
      rintro ⟨a, b | c⟩ <;> rfl)
    _ = _ := count_sum q

private theorem pairs_cut {α β γ : Type} [Finite α] [Finite β] (e : α ⊕ β ≃ γ) (p : γ → γ → Prop)
    (hs : ∀ u v, p u v ↔ p v u) :
    pairs p = pairs (fun a b => p (e (.inl a)) (e (.inl b))) +
      pairs (fun a b => p (e (.inr a)) (e (.inr b))) +
      2 * pairs (fun a b => p (e (.inl a)) (e (.inr b))) := by
  have h := count_congr (Equiv.prodCongr e e)
    (p := fun uv => p (e uv.1) (e uv.2)) (q := fun uv => p uv.1 uv.2) (fun _ => Iff.rfl)
  change pairs (fun u v => p (e u) (e v)) = pairs p at h
  rw [← h, pairs_left, pairs_right, pairs_right]
  have hswap := count_congr (Equiv.prodComm β α)
    (p := fun uv => p (e (.inr uv.1)) (e (.inl uv.2)))
    (q := fun uv => p (e (.inl uv.1)) (e (.inr uv.2))) (fun uv => hs _ _)
  change pairs (fun a b => p (e (.inr a)) (e (.inl b))) =
    pairs (fun a b => p (e (.inl a)) (e (.inr b))) at hswap
  omega

private theorem pairs_assigned {α β : Type} (f : β → α) (p : β → Prop) :
    pairs (fun a b => a = f b ∧ p b) = count p :=
  Nat.card_congr
    { toFun := fun ab => ⟨ab.val.2, ab.property.2⟩
      invFun := fun b => ⟨(f b, b), rfl, b.property⟩
      left_inv := by rintro ⟨⟨a, b⟩, hab, _⟩; exact Subtype.ext (Prod.ext hab.symm rfl)
      right_inv := fun _ => rfl }

private theorem pairs_deleted {α : Type} (G : SimpleGraph α) (U : Set α)
    {x y : α} (hxy : G.Adj x y) :
    pairs (fun u v => u ∈ U ∧ v ∈ U ∧ G.Adj u v ∧ s(u, v) = s(x, y)) =
      if x ∈ U ∧ y ∈ U then 2 else 0 := by
  classical
  have h := count_congr (Equiv.refl (α × α))
    (p := fun uv => uv.1 ∈ U ∧ uv.2 ∈ U ∧ G.Adj uv.1 uv.2 ∧ s(uv.1, uv.2) = s(x, y))
    (q := fun uv => (uv = (x, y) ∨ uv = (y, x)) ∧ (x ∈ U ∧ y ∈ U)) (by
      rintro ⟨u, v⟩
      simp only [Equiv.refl_apply, Sym2.eq_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨hu, hv, _, h | h⟩
        · obtain ⟨rfl, rfl⟩ := h
          exact ⟨Or.inl ⟨rfl, rfl⟩, hu, hv⟩
        · obtain ⟨rfl, rfl⟩ := h
          exact ⟨Or.inr ⟨rfl, rfl⟩, hv, hu⟩
      · rintro ⟨h | h, hx, hy⟩
        · obtain ⟨rfl, rfl⟩ := h
          exact ⟨hx, hy, hxy, Or.inl ⟨rfl, rfl⟩⟩
        · obtain ⟨rfl, rfl⟩ := h
          exact ⟨hy, hx, hxy.symm, Or.inr ⟨rfl, rfl⟩⟩)
  unfold pairs
  rw [h]
  by_cases hU : x ∈ U ∧ y ∈ U
  · rw [if_pos hU]
    have hp : count (fun uv : α × α => (uv = (x, y) ∨ uv = (y, x)) ∧
        (x ∈ U ∧ y ∈ U)) = Nat.card Bool := by
      refine Nat.card_congr (Equiv.ofBijective (fun b : Bool =>
        ⟨if b then (x, y) else (y, x), (by cases b <;> simp), hU⟩) ⟨?_, ?_⟩).symm
      · intro a b hab
        cases a <;> cases b <;> simp_all [Subtype.ext_iff, hxy.ne, hxy.ne.symm]
      · rintro ⟨uv, huv | huv, _⟩
        · exact ⟨true, Subtype.ext huv.symm⟩
        · exact ⟨false, Subtype.ext huv.symm⟩
    rw [hp, Nat.card_eq_fintype_card]
    rfl
  · rw [if_neg hU]
    exact count_empty (fun _ ha => hU ha.2)

private noncomputable def restricted {α : Type} (G : SimpleGraph α) (U : Set α)
    (u v : α) : Prop :=
  u ∈ U ∧ v ∈ U ∧ G.Adj u v

private theorem restricted_symm {α : Type} (G : SimpleGraph α) (U : Set α) (u v : α) :
    restricted G U u v ↔ restricted G U v u :=
  ⟨fun h => ⟨h.2.1, h.1, h.2.2.symm⟩, fun h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩

private noncomputable def potential {α : Type} (G : SimpleGraph α) (U : Set α) : ℤ :=
  18 * (count (· ∈ U) : ℤ) - 4 * (pairs (restricted G U) : ℤ)

private theorem potential_eq {α : Type} [Finite α] (G : SimpleGraph α) (U : Set α) :
    potential G U = 18 * (U.ncard : ℤ) - 8 * ((G.induce U).edgeSet.ncard : ℤ) := by
  classical
  let := Fintype.ofFinite U
  have hD : pairs (restricted G U) = Nat.card (G.induce U).Dart :=
    Nat.card_congr
      { toFun := fun uv => ⟨(⟨uv.val.1, uv.property.1⟩, ⟨uv.val.2, uv.property.2.1⟩),
          uv.property.2.2⟩
        invFun := fun d => ⟨(d.fst, d.snd), d.fst.property, d.snd.property, d.adj⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hE : pairs (restricted G U) = 2 * (G.induce U).edgeSet.ncard := by
    rw [hD, Nat.card_eq_fintype_card, (G.induce U).dart_card_eq_twice_card_edges]
    rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hV : count (· ∈ U) = U.ncard := (Nat.card_coe_set_eq U)
  unfold potential
  rw [hV, hE]
  push_cast
  ring

private theorem potential_full {α : Type} [Fintype α] (G : SimpleGraph α) :
    potential G Set.univ = 18 * (Fintype.card α : ℤ) - 8 * (G.edgeSet.ncard : ℤ) := by
  classical
  rw [potential_eq, Set.ncard_univ, Nat.card_eq_fintype_card]
  have e : G.induce (Set.univ : Set α) ≃g G :=
    ⟨Equiv.Set.univ α, fun {_ _} => Iff.rfl⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq (s := G.edgeSet),
    Nat.card_congr e.mapEdgeSet]

private theorem potential_empty {α : Type} (G : SimpleGraph α) : potential G ∅ = 0 := by
  have hV : count (· ∈ (∅ : Set α)) = 0 := count_empty (fun _ h => h)
  have hE : pairs (restricted G ∅) = 0 := count_empty (fun _ h => h.1)
  rw [potential, hV, hE]
  norm_num

/-- The right side partition consists of the split vertex and its complement. -/
private noncomputable def splitVertex {N : Type} (z : N) : Unit ⊕ {n : N // n ≠ z} ≃ N :=
  (Equiv.sumCongr
    (show Unit ≃ {n : N // n = z} from
      { toFun := fun _ => ⟨z, rfl⟩
        invFun := fun _ => ()
        left_inv := fun u => by cases u; rfl
        right_inv := fun n => Subtype.ext n.property.symm })
    (Equiv.refl _)).trans (Equiv.sumCompl (· = z))

private theorem potential_lower {α : Type} (G : SimpleGraph α)
    (hFull : potential G Set.univ = 10)
    (hProper : ∀ U : Set α, U.Nonempty → U ≠ Set.univ → 18 ≤ potential G U)
    (U : Set α) : 0 ≤ potential G U := by
  by_cases hU : U.Nonempty
  · by_cases h : U = Set.univ
    · rw [h, hFull]; decide
    · exact le_trans (by decide) (hProper U hU h)
  · rw [Set.not_nonempty_iff_eq_empty.mp hU, potential_empty]

private theorem accounting {M N W : Type} [Finite M] [Finite N] [Finite W]
    (A : SimpleGraph M) (B : SimpleGraph N) (K : SimpleGraph W)
    (x y : M) (z : N) (S : Set N) (e : M ⊕ {n : N // n ≠ z} ≃ W)
    (hxy : A.Adj x y)
    (hLeft : ∀ m m', K.Adj (e (.inl m)) (e (.inl m')) ↔ A.Adj m m' ∧ s(m, m') ≠ s(x, y))
    (hRight : ∀ n n', K.Adj (e (.inr n)) (e (.inr n')) ↔ B.Adj n n')
    (hCross : ∀ m n, K.Adj (e (.inl m)) (e (.inr n)) ↔
      B.Adj z n ∧ (m = x ∧ ↑n ∈ S ∨ m = y ∧ ↑n ∉ S))
    (R : Set W) :
    let U : Set M := {m | e (.inl m) ∈ R}
    let d (n : {n : N // n ≠ z}) := e (.inr n) ∈ R
    let keepZ := x ∈ U ∨ y ∈ U
    let T : Set N := {n | if h : n ≠ z then d ⟨n, h⟩ else keepZ}
    let assigned (n : N) := if n ∈ S then x else y
    let missing := count (fun n : {n : N // n ≠ z} => (d n ∧ B.Adj z n) ∧ assigned n ∉ U)
    potential K R = potential A U + potential B T +
      (if x ∈ U ∧ y ∈ U then 8 else 0) - (if keepZ then 18 else 0) +
      (if keepZ then 8 * (missing : ℤ) else 0) := by
  classical
  dsimp only
  let U : Set M := {m | e (.inl m) ∈ R}
  let d (n : {n : N // n ≠ z}) := e (.inr n) ∈ R
  let keepZ := x ∈ U ∨ y ∈ U
  let T : Set N := {n | if h : n ≠ z then d ⟨n, h⟩ else keepZ}
  let assigned (n : N) := if n ∈ S then x else y
  let neighbor (n : {n : N // n ≠ z}) := d n ∧ B.Adj z n
  let crosses := count (fun n => neighbor n ∧ assigned n ∈ U)
  let missing := count (fun n => neighbor n ∧ assigned n ∉ U)
  let rightPairs := pairs (fun n n' : {n : N // n ≠ z} => d n ∧ d n' ∧ B.Adj n n')
  change potential K R = potential A U + potential B T +
    (if x ∈ U ∧ y ∈ U then 8 else 0) - (if keepZ then 18 else 0) +
    (if keepZ then 8 * (missing : ℤ) else 0)
  have hZ : z ∈ T ↔ keepZ := by simp [T]
  have hT (n : {n : N // n ≠ z}) : (n : N) ∈ T ↔ d n := by
    simp [T, n.property]
  have hKVertices : count (· ∈ R) = count (· ∈ U) + count d := by
    rw [← count_congr e (p := fun a => e a ∈ R) (fun _ => Iff.rfl), count_sum]
    rfl
  have hBVertices : count (· ∈ T) = (if keepZ then 1 else 0) + count d := by
    have h := count_congr (splitVertex z) (p := fun a => splitVertex z a ∈ T)
      (fun _ => Iff.rfl)
    rw [← h, count_sum]
    have hl : count ((fun a => splitVertex z a ∈ T) ∘ Sum.inl) = count (fun _ : Unit => keepZ) :=
      count_congr (Equiv.refl _) (fun _ => hZ)
    have hr : count ((fun a => splitVertex z a ∈ T) ∘ Sum.inr) = count d :=
      count_congr (Equiv.refl _) (fun n => hT n)
    rw [hl, hr, count_const]
    simp
  have hKLeft : pairs (fun u v => restricted K R (e (.inl u)) (e (.inl v))) +
      (if x ∈ U ∧ y ∈ U then 2 else 0) = pairs (restricted A U) := by
    have h := count_split (fun uv : M × M => restricted A U uv.1 uv.2)
      (fun uv => s(uv.1, uv.2) = s(x, y))
    change pairs (restricted A U) =
      pairs (fun u v => restricted A U u v ∧ s(u, v) = s(x, y)) +
      pairs (fun u v => restricted A U u v ∧ s(u, v) ≠ s(x, y)) at h
    have he : pairs (fun u v => restricted A U u v ∧ s(u, v) ≠ s(x, y)) =
        pairs (fun u v => restricted K R (e (.inl u)) (e (.inl v))) := by
      apply count_congr (Equiv.refl _)
      rintro ⟨u, v⟩
      exact (and_assoc.trans (and_congr_right' and_assoc)).trans
        (and_congr_right' (and_congr_right' (hLeft u v).symm))
    rw [he] at h
    have hd := pairs_deleted A U hxy
    change pairs (fun u v => u ∈ U ∧ v ∈ U ∧ A.Adj u v ∧ s(u, v) = s(x, y)) =
      (if x ∈ U ∧ y ∈ U then 2 else 0) at hd
    have hd' : pairs (fun u v => restricted A U u v ∧ s(u, v) = s(x, y)) =
        (if x ∈ U ∧ y ∈ U then 2 else 0) := by
      rw [← hd]
      apply count_congr (Equiv.refl _)
      rintro ⟨u, v⟩
      exact and_assoc.trans (and_congr_right' and_assoc)
    omega
  have hKRight : pairs (fun n n' => restricted K R (e (.inr n)) (e (.inr n'))) =
      rightPairs := by
    apply count_congr (Equiv.refl _)
    rintro ⟨n, n'⟩
    exact and_congr_right' (and_congr_right' (hRight n n'))
  have hKCross : pairs (fun m n => restricted K R (e (.inl m)) (e (.inr n))) =
      crosses := by
    change _ = count (fun n : {n : N // n ≠ z} => neighbor n ∧ assigned n ∈ U)
    rw [← pairs_assigned (fun n : {n : N // n ≠ z} => assigned n)]
    apply count_congr (Equiv.refl _)
    rintro ⟨m, n⟩
    change (m ∈ U ∧ d n ∧ K.Adj (e (.inl m)) (e (.inr n))) ↔
      (m = assigned n ∧ (neighbor n ∧ assigned n ∈ U))
    rw [hCross]
    by_cases hn : (n : N) ∈ S
    · simp only [assigned, if_pos hn, hn, and_true, not_true_eq_false, and_false, or_false, neighbor]
      constructor
      · rintro ⟨hm, hd, hz, rfl⟩
        exact ⟨rfl, ⟨hd, hz⟩, hm⟩
      · rintro ⟨rfl, ⟨hd, hz⟩, hm⟩
        exact ⟨hm, hd, hz, rfl⟩
    · simp only [assigned, if_neg hn, hn, and_false, not_false_eq_true, and_true, false_or, neighbor]
      constructor
      · rintro ⟨hm, hd, hz, rfl⟩
        exact ⟨rfl, ⟨hd, hz⟩, hm⟩
      · rintro ⟨rfl, ⟨hd, hz⟩, hm⟩
        exact ⟨hm, hd, hz, rfl⟩
  have hBBoth : pairs (fun u v : Unit => restricted B T (splitVertex z (.inl u))
      (splitVertex z (.inl v))) = 0 := count_empty (fun _ h => B.irrefl h.2.2)
  have hBRight : pairs (fun n n' => restricted B T (splitVertex z (.inr n))
      (splitVertex z (.inr n'))) = rightPairs := by
    apply count_congr (Equiv.refl _)
    rintro ⟨n, n'⟩
    exact and_congr (hT n) (and_congr (hT n') Iff.rfl)
  have hBCross : pairs (fun u : Unit => fun n => restricted B T (splitVertex z (.inl u))
      (splitVertex z (.inr n))) = if keepZ then count neighbor else 0 := by
    by_cases hz : keepZ
    · rw [if_pos hz]
      rw [← pairs_assigned (fun _ : {n : N // n ≠ z} => ())]
      apply count_congr (Equiv.refl _)
      rintro ⟨⟨⟩, n⟩
      change (z ∈ T ∧ (n : N) ∈ T ∧ B.Adj z n) ↔ (() = () ∧ neighbor n)
      simp [hZ, hz, hT, neighbor]
    · rw [if_neg hz]
      exact count_empty (fun _ hab => hz (hZ.mp hab.1))
  have hKEdges := pairs_cut e (restricted K R) (restricted_symm K R)
  rw [hKRight, hKCross] at hKEdges
  have hBEdges := pairs_cut (splitVertex z) (restricted B T) (restricted_symm B T)
  rw [hBBoth, hBRight, hBCross] at hBEdges
  have hPartition : count neighbor = crosses + missing :=
    count_split neighbor (fun n => assigned n ∈ U)
  have hNoCross : ¬ keepZ → crosses = 0 := by
    intro hz
    apply count_empty
    intro n hn
    by_cases hs : (n : N) ∈ S
    · exact hz (Or.inl (by simpa [assigned, hs] using hn.2))
    · exact hz (Or.inr (by simpa [assigned, hs] using hn.2))
  unfold potential
  by_cases hz : keepZ
  · simp only [if_pos hz] at hBVertices hBEdges ⊢
    by_cases hxyU : x ∈ U ∧ y ∈ U
    · rw [if_pos hxyU] at hKLeft ⊢
      omega
    · rw [if_neg hxyU] at hKLeft ⊢
      omega
  · have hxyU : ¬ (x ∈ U ∧ y ∈ U) := fun h => hz (Or.inl h.1)
    simp only [if_neg hz] at hBVertices hBEdges ⊢
    rw [if_neg hxyU] at hKLeft ⊢
    have hc := hNoCross hz
    omega

end OrePotential

open OrePotential

set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H1_R1.H2 := by
  classical
  intro M N W _ _ _ A B K x y z S e hA hB hxy hS hSc hLeft hRight hCross
  have hAFull : potential A Set.univ = 10 := by
    rw [potential_full]
    have h := hA.1
    omega
  have hBFull : potential B Set.univ = 10 := by
    rw [potential_full]
    have h := hB.1
    omega
  have hAProper (U : Set M) (hU : U.Nonempty) (hP : U ≠ Set.univ) : 18 ≤ potential A U := by
    rw [potential_eq]
    exact hA.2 U hU hP
  have hBProper (T : Set N) (hT : T.Nonempty) (hP : T ≠ Set.univ) : 18 ≤ potential B T := by
    rw [potential_eq]
    exact hB.2 T hT hP
  let assigned (n : N) := if n ∈ S then x else y
  have hAccount := accounting A B K x y z S e hxy hLeft hRight hCross
  refine ⟨?_, ?_⟩
  · suffices h : potential K Set.univ = 10 by
      rw [potential_full] at h
      omega
    have h := hAccount (Set.univ : Set W)
    dsimp only at h
    have hU : {m : M | e (.inl m) ∈ (Set.univ : Set W)} = Set.univ := rfl
    simp only [hU] at h
    have hT : {n : N | if hn : n ≠ z then e (.inr ⟨n, hn⟩) ∈ (Set.univ : Set W)
        else x ∈ (Set.univ : Set M) ∨ y ∈ (Set.univ : Set M)} = Set.univ := by
      ext n
      by_cases hn : n = z <;> simp [hn]
    simp only [hT] at h
    have hm : count (fun n : {n : N // n ≠ z} => (e (.inr n) ∈ (Set.univ : Set W) ∧
        B.Adj z n) ∧ (if (n : N) ∈ S then x else y) ∉ (Set.univ : Set M)) = 0 :=
      count_empty (fun _ hn => hn.2 (Set.mem_univ _))
    simp only [hm] at h
    simpa [hAFull, hBFull] using h
  · intro R hR hRProper
    rw [← potential_eq]
    let U : Set M := {m | e (.inl m) ∈ R}
    let keepZ := x ∈ U ∨ y ∈ U
    let T : Set N := {n | if h : n ≠ z then e (.inr ⟨n, h⟩) ∈ R else keepZ}
    let missing := count (fun n : {n : N // n ≠ z} => (e (.inr n) ∈ R ∧ B.Adj z n) ∧ assigned n ∉ U)
    have h : potential K R = potential A U + potential B T +
        (if x ∈ U ∧ y ∈ U then 8 else 0) - (if keepZ then 18 else 0) +
        (if keepZ then 8 * (missing : ℤ) else 0) := hAccount R
    have hZ : z ∈ T ↔ keepZ := by simp [T]
    have hT (n : {n : N // n ≠ z}) : (n : N) ∈ T ↔ e (.inr n) ∈ R := by
      simp [T, n.property]
    have hMissing (n : N) (hn : B.Adj z n) (ha : assigned n ∉ U)
        (hFull : T = Set.univ) : 0 < missing := by
      have hne : n ≠ z := hn.ne.symm
      exact count_positive ⟨⟨n, hne⟩, ⟨(hT ⟨n, hne⟩).mp (hFull ▸ Set.mem_univ n), hn⟩, ha⟩
    have hAlower := potential_lower A hAFull hAProper U
    have hBlower := potential_lower B hBFull hBProper T
    by_cases hz : keepZ
    · have hTne : T.Nonempty := ⟨z, hZ.mpr hz⟩
      simp only [if_pos hz] at h
      by_cases hBoth : x ∈ U ∧ y ∈ U
      · rw [if_pos hBoth] at h
        by_cases hFull : T = Set.univ
        · have hUP : U ≠ Set.univ := by
            intro hU
            apply hRProper
            apply Set.eq_univ_of_forall
            intro w
            obtain ⟨m | n, rfl⟩ := e.surjective w
            · change m ∈ U
              rw [hU]
              exact Set.mem_univ m
            · exact (hT n).mp (hFull ▸ Set.mem_univ (n : N))
          have hu := hAProper U ⟨x, hBoth.1⟩ hUP
          rw [hFull, hBFull] at h
          omega
        · have ht := hBProper T hTne hFull
          have hu : 10 ≤ potential A U := by
            by_cases hU : U = Set.univ
            · rw [hU, hAFull]
            · exact le_trans (by decide) (hAProper U ⟨x, hBoth.1⟩ hU)
          omega
      · rw [if_neg hBoth] at h
        have hUP : U ≠ Set.univ := fun hU => hBoth ⟨hU ▸ Set.mem_univ x, hU ▸ Set.mem_univ y⟩
        have hUne : U.Nonempty := hz.elim (fun hx => ⟨x, hx⟩) (fun hy => ⟨y, hy⟩)
        have hu := hAProper U hUne hUP
        by_cases hFull : T = Set.univ
        · have hm : 0 < missing := by
            by_cases hx : x ∈ U
            · obtain ⟨n, hnS, hn⟩ := hSc
              exact hMissing n hn (by simpa [assigned, hnS] using fun hy => hBoth ⟨hx, hy⟩) hFull
            · obtain ⟨n, hnS, hn⟩ := hS
              exact hMissing n hn (by simpa [assigned, hnS] using hx) hFull
          rw [hFull, hBFull] at h
          omega
        · have ht := hBProper T hTne hFull
          omega
    · have hBoth : ¬ (x ∈ U ∧ y ∈ U) := fun hu => hz (Or.inl hu.1)
      simp only [if_neg hz, if_neg hBoth] at h
      have hUP : U ≠ Set.univ := fun hU => hz (Or.inl (hU ▸ Set.mem_univ x))
      have hTP : T ≠ Set.univ := fun hT' => hz (hZ.mp (hT' ▸ Set.mem_univ z))
      obtain ⟨w, hw⟩ := hR
      obtain ⟨m | n, rfl⟩ := e.surjective w
      · have hu := hAProper U ⟨m, hw⟩ hUP
        omega
      · have ht := hBProper T ⟨n, (hT n).mpr hw⟩ hTP
        omega
